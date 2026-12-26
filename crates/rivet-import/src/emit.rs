use anyhow::{Result, ensure};
use rivet_import::Layout;
use std::fmt::Write;

pub fn module(bytes: &[u8], layout: &Layout, namespace: &str) -> Result<String> {
    for (index, part) in namespace.split('.').enumerate() {
        ensure!(
            !part.is_empty() && !part.chars().any(|c| c == '«' || c == '»' || c.is_control()),
            "invalid Lean namespace component {} ({part:?}) in {namespace:?}. Use --namespace with nonempty names without guillemets or control characters",
            index + 1
        );
    }
    let namespace = namespace
        .split('.')
        .map(|part| format!("«{part}»"))
        .collect::<Vec<_>>()
        .join(".");
    let mut source = format!(
        "module\npublic import Rivet\n@[expose] public noncomputable section\nnamespace {namespace}\n"
    );
    let mut pages = Vec::new();
    for (i, page) in bytes.chunks(4096).enumerate() {
        let name = format!("page_{i}");
        write!(source, "\ndef {name} : Nat := 0x")?;
        for byte in page.iter().rev() {
            write!(source, "{byte:02x}")?;
        }
        writeln!(source)?;
        pages.push(name);
    }
    writeln!(
        source,
        "\ndef file : Rivet.Exe := {{ size := {}, pages := [{}] }}",
        bytes.len(),
        pages.join(", ")
    )?;
    let mut names = Vec::new();
    for s in &layout.segments {
        let map_start = s.map_start();
        let suffix = format!("{:x}", map_start);
        let name = format!("segment_{suffix}");
        writeln!(
            source,
            "\nabbrev {name} : Rivet.Segment :=\n  {{ vaddr := {:#x}, memsz := {}, offset := {}, filesz := {},\n    writable := {}, executable := {} }}",
            s.vaddr, s.memsz, s.offset, s.filesz, s.writable, s.executable
        )?;
        writeln!(
            source,
            "abbrev region_{suffix} : Rivet.Region := Rivet.Internal.Region.root {:#x}#64 {}",
            map_start,
            s.map_size()
        )?;
        writeln!(
            source,
            "abbrev bytes_{suffix} : Rivet.Region := region_{suffix}.at {:#x}#64 {}",
            s.vaddr, s.memsz
        )?;
        names.push(name);
    }
    writeln!(
        source,
        "\ndef layout : Rivet.Layout := {{ entry := {:#x}, segments := [{}] }}",
        layout.entry,
        names.join(", ")
    )?;
    writeln!(
        source,
        "theorem layout_ok : file.layout = some layout := by decide +kernel"
    )?;
    writeln!(
        source,
        "def code : Rivet.Code := Rivet.Exe.code file layout\n\nend {namespace}"
    )?;
    Ok(source)
}
