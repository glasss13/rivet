#[cfg(not(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu")))]
compile_error!("rivet-check currently requires x86-64 Linux with glibc");

mod native;
mod process;

use anyhow::{Context, Result, ensure};
use clap::Parser;
use native::{Mapping, Snapshot};
use serde::{Deserialize, Serialize};
use std::{
    ffi::OsString,
    io::{BufWriter, IsTerminal, Read, Write},
    path::Path,
    process::{Command, ExitCode, Stdio},
};

#[derive(Clone, Copy, PartialEq, Eq, clap::ValueEnum)]
enum Stdout {
    File,
    Pipe,
}

#[derive(Parser)]
#[command(about = "Compare Rivet's interpreter with native x86-64 execution")]
struct Arguments {
    #[arg(long, default_value_t = 10_000)]
    max_steps: usize,
    /// Address-space limit (RLIMIT_AS) in bytes applied to the checked program after exec.
    #[arg(long)]
    rlimit_as: Option<u64>,
    /// Capture the program's stdout in a regular file or through a pipe.
    #[arg(long, value_enum, default_value = "file")]
    stdout: Stdout,
    /// Snapshot one path per --file. Relative paths allow creation, truncation,
    /// and appending in a private directory. Absolute paths are read-only.
    #[arg(long, value_name = "PATH")]
    file: Vec<OsString>,
    /// Static x86-64 ELF executable to check, followed by any arguments for it.
    #[arg(required = true, trailing_var_arg = true, value_name = "PROGRAM")]
    command: Vec<OsString>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Request<'a> {
    mappings: &'a [Mapping],
    start_break: u64,
    tid: u64,
    inputs: &'a process::Inputs,
}

#[derive(Deserialize)]
struct Mismatch {
    step: usize,
    before: Snapshot,
    observed: Snapshot,
    model: Snapshot,
    decoded: bool,
    memory: Option<u64>,
}

#[derive(Deserialize)]
struct Outcome {
    mismatch: Option<Mismatch>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    named: Vec<Option<Vec<u8>>>,
}

fn evaluate(
    model: &Path,
    request: &Request,
    trace: impl FnOnce(&mut dyn Write) -> Result<(usize, native::Status)>,
) -> Result<(usize, native::Status, Outcome)> {
    let mut process = Command::new(model)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .with_context(|| format!("starting Lean model {}", model.display()))?;
    let mut input = BufWriter::new(process.stdin.take().unwrap());
    serde_json::to_writer(&mut input, request)?;
    writeln!(input)?;
    let run = trace(&mut input);
    let sent = input.flush();
    drop(input);
    let output = process.wait_with_output()?;
    let (steps, status) = run?;
    ensure!(
        output.status.success(),
        "model exited with {}",
        output.status
    );
    sent.context("sending the trace to the Lean model")?;
    let outcome = serde_json::from_slice(&output.stdout).context("invalid model response")?;
    Ok((steps, status, outcome))
}

fn run(args: Arguments) -> Result<u8> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let model = root.join(".lake/build/bin/model");
    ensure!(
        Command::new("lake")
            .args(["build", "model"])
            .stdin(Stdio::null())
            .current_dir(root)
            .status()
            .with_context(|| format!("starting lake build model in {}", root.display()))?
            .success(),
        "Lean model build failed"
    );

    let mut stdin = vec![];
    if !std::io::stdin().is_terminal() {
        std::io::stdin()
            .read_to_end(&mut stdin)
            .context("reading standard input")?;
    }
    let inputs = process::Inputs::snapshot(stdin, &args.file, args.stdout == Stdout::Pipe)?;
    let (program, program_args) = args.command.split_first().unwrap();
    Ok(
        match process::check(
            &model,
            Path::new(program),
            program_args,
            &inputs,
            args.max_steps,
            args.rlimit_as,
        )? {
            Ok(outcome) => {
                println!("PASS: {outcome}");
                0
            }
            Err(reason) => {
                eprintln!("{reason}");
                1
            }
        },
    )
}

fn main() -> ExitCode {
    let code = match run(Arguments::parse()) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("HARNESS ERROR: {error:#}");
            2
        }
    };
    ExitCode::from(code)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::os::unix::ffi::OsStrExt;

    #[test]
    fn program_starts_trailing_args() {
        let a = Arguments::try_parse_from(["rivet-check", "./prog", "--help"]).unwrap();
        assert_eq!(a.command, ["./prog", "--help"]);

        let a = Arguments::try_parse_from(["rivet-check", "./prog", "--max-steps", "x"]).unwrap();
        assert_eq!(a.max_steps, 10_000);
        assert_eq!(a.command, ["./prog", "--max-steps", "x"]);

        let a = Arguments::try_parse_from(["rivet-check", "--max-steps", "5", "./prog", "--help"])
            .unwrap();
        assert_eq!(a.max_steps, 5);
        assert_eq!(a.command, ["./prog", "--help"]);

        let raw = std::ffi::OsStr::from_bytes(b"--\xff");
        let a = Arguments::try_parse_from([
            OsString::from("rivet-check"),
            OsString::from("./prog"),
            raw.to_os_string(),
        ])
        .unwrap();
        assert_eq!(a.command[1], raw);
    }
}
