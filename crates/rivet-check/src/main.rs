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
    io::{IsTerminal, Read},
    path::Path,
    process::{Command, ExitCode, Stdio},
    time::Duration,
};
use subprocess::{Exec, Redirection};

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
    /// Snapshot one path per --file. Relative paths allow creation and truncation
    /// in a private directory. Absolute paths are read-only.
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
    start: &'a Snapshot,
    steps: &'a [Snapshot],
    maps: &'a [(usize, Vec<Mapping>)],
    inputs: &'a process::Inputs,
}

#[derive(Deserialize)]
struct Mismatch {
    step: usize,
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
    mappings: &[Mapping],
    start_break: u64,
    tid: u64,
    native: &[Snapshot],
    maps: &[(usize, Vec<Mapping>)],
    inputs: &process::Inputs,
) -> Result<Outcome> {
    let request = Request {
        mappings,
        start_break,
        tid,
        start: &native[0],
        steps: &native[1..],
        maps,
        inputs,
    };
    let job = Exec::cmd(model)
        .stdin(serde_json::to_vec(&request)?)
        .stdout(Redirection::Pipe)
        .start()
        .with_context(|| format!("starting Lean model {}", model.display()))?;

    let process = job.processes[0].clone();
    // The model reads back every writable byte after every step.
    let deadline = Duration::from_secs(5) + Duration::from_millis(10) * native.len() as u32;
    let capture = job.capture_timeout(deadline);
    if capture.is_err() {
        let _ = process.kill();
    }
    let capture =
        capture.with_context(|| format!("evaluating Lean model ({deadline:?} deadline)"))?;
    ensure!(
        capture.exit_status.success(),
        "model exited with {}",
        capture.exit_status
    );
    serde_json::from_slice(&capture.stdout).context("invalid model response")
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
