mod emit;

use anyhow::{Context, Result};
use clap::Parser;
use std::{fs, path::PathBuf};

#[derive(Parser)]
#[command(about = "Import a static x86-64 ELF executable into Rivet")]
struct Arguments {
    input: PathBuf,
    #[arg(long)]
    output: PathBuf,
    /// Lean namespace; defaults to the input filename stem.
    #[arg(long)]
    namespace: Option<String>,
}

fn main() -> Result<()> {
    let args = Arguments::parse();
    let bytes =
        fs::read(&args.input).with_context(|| format!("reading {}", args.input.display()))?;
    let layout = rivet_import::layout(&bytes)
        .with_context(|| format!("importing {}", args.input.display()))?;
    let namespace = args
        .namespace
        .as_deref()
        .or_else(|| args.input.file_stem()?.to_str())
        .with_context(|| {
            format!(
                "{} has no UTF-8 stem, specify --namespace",
                args.input.display()
            )
        })?;
    let source = emit::module(&bytes, &layout, namespace)?;
    fs::write(&args.output, source)
        .with_context(|| format!("writing {}", args.output.display()))?;
    Ok(())
}
