//! A real program under real Linux: `Rivet.Starts` at its entry, then every instruction.
use crate::{
    evaluate,
    native::{self, Access, Action, Mapping, Status, TracedChild},
};
use anyhow::{Context, Result};
use iced_x86::{Decoder, DecoderOptions, Mnemonic};
use nix::{sys::ptrace, unistd::Pid};
use serde::Deserialize;
use std::{
    ffi::{CString, OsString},
    fs::{self, File},
    ops::Range,
    os::unix::{ffi::OsStrExt, fs::FileExt},
    path::Path,
    process::{Command, Stdio},
};

// `Rivet.Layout`, as Lean's `Exe.layout` reads it from the file.
#[derive(Deserialize)]
struct Layout {
    entry: u64,
    segments: Vec<Segment>,
}
#[derive(Deserialize)]
struct Segment {
    vaddr: u64,
    memsz: u64,
    offset: u64,
    filesz: u64,
    writable: bool,
    executable: bool,
}

// A finding ends the check: what Linux did is not what Rivet says.
macro_rules! require {
    ($condition:expr, $($message:tt)+) => {
        if !$condition {
            return Ok(Err(format!($($message)+)));
        }
    };
}

type KernelRanges = Vec<(Range<u64>, Option<String>)>;

fn range_covered(
    tracked: &[Mapping],
    start: u64,
    length: u128,
    ok: impl Fn(Access) -> bool,
) -> bool {
    if length == 0 {
        return true;
    }
    let end = (start as u128).saturating_add(length);
    if end > (1u128 << 64) {
        return false;
    }
    let mut cursor = start as u128;
    for mapping in tracked {
        let m_start = mapping.base as u128;
        let m_end = m_start + mapping.bytes.len() as u128;
        if m_end <= cursor {
            continue;
        }
        if m_start > cursor || !ok(mapping.access) {
            return false;
        }
        cursor = m_end;
        if cursor >= end {
            return true;
        }
    }
    false
}

// Mirrors the fault cases of `stepOp` in `Rivet/Interpreter/Machine.lean`, plus checker size caps.
fn unsupported_syscall(registers: &[u64; 16], tracked: &[Mapping]) -> Option<&'static str> {
    let [rax, _, _, rdx, rsi, rdi, _, _, _, r9, r10, ..] = *registers;
    match rax {
        0 => (!range_covered(tracked, rsi, rdx as u128, |a| a == Access::ReadWrite))
            .then_some(" (unwritable buffer)"),
        1 => (!range_covered(tracked, rsi, rdx as u128, |a| {
            matches!(a, Access::ReadOnly | Access::ReadExec | Access::ReadWrite)
        }))
        .then_some(" (unreadable buffer)"),
        9 => {
            if r10 != 0x22 || !matches!(rdx, 0 | 1 | 3) {
                return Some(" (unsupported mmap flags or protection)");
            }
            let size = (rsi as u128).div_ceil(4096) * 4096;
            if rsi > 0
                && (r9 & 4095) == 0
                && size > native::MAX_OBSERVED_BYTES as u128
                && size <= (1u128 << 63)
            {
                return Some(" (range exceeds checker limit)");
            }
            None
        }
        10 => {
            if !matches!(rdx, 0 | 1 | 3) {
                return Some(" (unsupported mprotect range or protection)");
            }
            if rdi % 4096 == 0 && rsi > 0 {
                let size = (rsi as u128).div_ceil(4096) * 4096;
                if size != 4096
                    || !range_covered(tracked, rdi, 4096, |a| {
                        matches!(a, Access::ProtNone | Access::ReadOnly | Access::ReadWrite)
                    })
                {
                    return Some(" (unsupported mprotect range or protection)");
                }
            }
            None
        }
        11 => {
            let size = (rsi as u128).div_ceil(4096) * 4096;
            if rdi % 4096 == 0 && size > 0 && (rdi as u128) + size <= (1u128 << 63) {
                let start = rdi as u128;
                let end = start + size;
                if tracked.iter().any(|m| {
                    m.access == Access::ReadExec
                        && (m.base as u128) < end
                        && start < (m.base as u128) + m.bytes.len() as u128
                }) {
                    return Some(" (executable range in munmap)");
                }
                if size > native::MAX_OBSERVED_BYTES as u128 {
                    return Some(" (range exceeds checker limit)");
                }
            }
            None
        }
        231 => None,
        _ => Some(""),
    }
}

fn starts(
    layout: &Layout,
    file: &[u8],
    args: &[&[u8]],
    pid: Pid,
) -> Result<Result<(Vec<Mapping>, KernelRanges), String>> {
    let registers = ptrace::getregs(pid)?;
    let memory = File::open(format!("/proc/{pid}/mem"))?;
    let read = |base: u64, length: u64| {
        let mut bytes = vec![0; length as usize];
        memory.read_exact_at(&mut bytes, base).map(|()| bytes)
    };
    let maps = native::maps(pid)?;

    require!(
        registers.rip == layout.entry,
        "status: rip is {:#x}, the entry is {:#x}",
        registers.rip,
        layout.entry
    );
    let mut mappings = vec![];
    for segment in &layout.segments {
        let base = segment.vaddr / 4096 * 4096;
        let length = (segment.vaddr % 4096 + segment.memsz).div_ceil(4096) * 4096;
        let (access, expected) = match (segment.writable, segment.executable) {
            (true, _) => (Access::ReadWrite, "rw-"),
            (false, true) => (Access::ReadExec, "r-x"),
            (false, false) => (Access::ReadOnly, "r--"),
        };
        for page in (base..base + length).step_by(4096) {
            let found = maps
                .iter()
                .find(|entry| entry.range.contains(&page))
                .map_or("unmapped", |entry| entry.permissions.as_str());
            require!(
                found == expected,
                "access: the page at {page:#x} is {found}, its segment says {expected}"
            );
        }
        require!(
            segment
                .offset
                .checked_add(segment.filesz)
                .is_some_and(|end| end as usize <= file.len()),
            "same: segment at {:#x} extends past end of file",
            segment.vaddr
        );
        let bytes = read(base, length)?;
        for index in 0..segment.memsz {
            let address = segment.vaddr + index;
            let loaded = bytes[(address - base) as usize];
            let expected = if index < segment.filesz {
                file[(segment.offset + index) as usize]
            } else {
                0
            };
            require!(
                loaded == expected,
                "same: the byte at {address:#x} is {loaded:#04x}, the file says {expected:#04x}"
            );
        }
        mappings.push(Mapping {
            base,
            access,
            bytes,
        });
    }

    let rsp = registers.rsp;
    let Some(stack_entry) = maps.iter().find(|entry| entry.range.contains(&rsp)) else {
        return Ok(Err(format!("argvFits: nothing is mapped at rsp, {rsp:#x}")));
    };
    let stack = &stack_entry.range;
    let permissions = stack_entry.permissions.as_str();
    require!(
        mappings.iter().all(|segment| stack.end <= segment.base
            || segment.base + segment.bytes.len() as u64 <= stack.start),
        "apart: the stack at {stack:#x?} overlaps a segment"
    );
    require!(
        permissions == "rw-",
        "stackWrites: the stack is {permissions}"
    );
    require!(
        stack.start % 4096 == 0 && stack.end % 4096 == 0,
        "stackPages: the stack is {stack:#x?}"
    );
    let bytes = read(stack.start, stack.end - stack.start)?;
    let argc = args.len() as u64;
    require!(
        argc < (1 << 31),
        "argcBound: argc is {argc}, expected < 2^31"
    );
    let Some(table_end) = rsp
        .checked_add(8 * (argc + 2))
        .filter(|&end| end <= stack.end)
    else {
        return Ok(Err(format!(
            "argvFits: argc, {argc} pointers and NULL at rsp {rsp:#x} pass the stack's end, {:#x}",
            stack.end
        )));
    };
    let offset = |address: u64| (address - stack.start) as usize;
    let word = |address: u64| u64::from_le_bytes(bytes[offset(address)..][..8].try_into().unwrap());
    require!(
        word(rsp) == argc,
        "argc: [rsp] is {}, expected {argc}",
        word(rsp)
    );
    let null = word(rsp + 8 * (argc + 1));
    require!(null == 0, "argvNull: argv[{argc}] is {null:#x}");
    for (i, arg) in args.iter().enumerate() {
        let ptr = word(rsp + 8 * (i as u64 + 1));
        require!(
            ptr >= table_end
                && ptr
                    .checked_add(arg.len() as u64 + 1)
                    .is_some_and(|end| end <= stack.end),
            "argv: argv[{i}] is {ptr:#x}, not on the stack above the argv table"
        );
        let string = &bytes[offset(ptr)..][..arg.len() + 1];
        require!(
            string[..arg.len()] == **arg && string[arg.len()] == 0,
            "argv: argv[{i}] at {ptr:#x} is {:?}, expected {:?} and a NUL",
            String::from_utf8_lossy(string),
            String::from_utf8_lossy(arg)
        );
    }
    require!(rsp % 16 == 0, "aligned: rsp is {rsp:#x}");
    mappings.push(Mapping {
        base: stack.start,
        access: Access::ReadWrite,
        bytes,
    });
    let kernel = maps
        .into_iter()
        .filter(|entry| {
            mappings.iter().all(|mapping| {
                entry.range.end <= mapping.base
                    || mapping.base + mapping.bytes.len() as u64 <= entry.range.start
            })
        })
        .map(|entry| (entry.range, entry.name))
        .collect();
    Ok(Ok((mappings, kernel)))
}

/// `Ok` says what agreed; `Err` is the first thing that did not.
pub fn check(
    model: &Path,
    path: &Path,
    args: &[OsString],
    stdin: &[u8],
    max_steps: usize,
    rlimit_as: Option<u64>,
) -> Result<Result<String, String>> {
    let file = fs::read(path)?;
    let layout = Command::new(model)
        .arg(path)
        .stderr(Stdio::inherit())
        .output()?;
    let layout: Option<Layout> =
        serde_json::from_slice(&layout.stdout).context("reading the layout from Lean")?;
    let Some(layout) = layout else {
        return Ok(Err(format!(
            "UNSUPPORTED: Exe.layout rejects {}",
            path.display()
        )));
    };
    let program = CString::new(path.as_os_str().as_bytes())?;
    let args = args
        .iter()
        .map(|arg| CString::new(arg.as_bytes()))
        .collect::<Result<Vec<_>, _>>()?;
    let expected_args: Vec<_> = std::iter::once(program.as_bytes())
        .chain(args.iter().map(|arg| arg.as_bytes()))
        .collect();
    let mut child = TracedChild::start(&program, &args, stdin)?;
    let (mappings, kernel) = match starts(&layout, &file, &expected_args, child.pid)? {
        Ok(memory) => memory,
        Err(reason) => return Ok(Err(format!("MISMATCH: Starts.{reason}"))),
    };
    if let Some(limit) = rlimit_as {
        child.set_rlimit_as(limit)?;
    }
    let exec_bytes = |address: u64| {
        mappings
            .iter()
            .filter(|mapping| mapping.access == Access::ReadExec)
            .find_map(|mapping| {
                mapping
                    .bytes
                    .get(address.checked_sub(mapping.base)? as usize..)
            })
    };
    let mut stopped: Option<String> = None;
    let mut step_index = 0usize;
    let native = child.trace(&mappings, &kernel, max_steps, |snapshot, tracked| {
        step_index += 1;
        let Status::Running { address } = snapshot.status else {
            return Ok(Action::Stop);
        };
        if let Some(bytes) = exec_bytes(address) {
            let decoded = Decoder::with_ip(64, bytes, address, DecoderOptions::NONE).decode();
            match decoded.mnemonic() {
                Mnemonic::Int | Mnemonic::Sysenter => {
                    stopped = Some(format!(
                        "UNSUPPORTED: step {step_index}: instruction `{decoded}` at {address:#x}"
                    ));
                    return Ok(Action::Stop);
                }
                Mnemonic::Syscall => {
                    let rax = snapshot.registers[0];
                    if !bytes.starts_with(&[0x0f, 0x05]) {
                        stopped = Some(format!(
                            "UNSUPPORTED: step {step_index}: syscall {rax} at {address:#x}"
                        ));
                        return Ok(Action::Stop);
                    }
                    if let Some(reason) = unsupported_syscall(&snapshot.registers, tracked) {
                        stopped = Some(format!(
                            "UNSUPPORTED: step {step_index}: syscall {rax}{reason} at {address:#x}"
                        ));
                        return Ok(Action::Stop);
                    }
                    if matches!(rax, 9..=11) {
                        return Ok(Action::Remap);
                    }
                }
                _ => {}
            }
        } else if kernel.iter().any(|(range, _)| range.contains(&address)) {
            stopped = Some(format!(
                "UNSUPPORTED: step {step_index}: jump into kernel mapping at {address:#x}"
            ));
            return Ok(Action::Stop);
        }
        Ok(Action::Step)
    })?;
    let (stdout, stderr) = child.finish()?;
    let outcome = evaluate(model, &mappings, &native, stdin)?;
    let Some(mismatch) = outcome.mismatch else {
        for (descriptor, linux, model) in [
            ("1 (stdout)", stdout, outcome.stdout),
            ("2 (stderr)", stderr, outcome.stderr),
        ] {
            if linux != model {
                let same = linux.iter().zip(&model).take_while(|(a, b)| a == b).count();
                return Ok(Err(format!(
                    "MISMATCH: files {descriptor}: Linux wrote {} bytes, model {}; they differ from byte {same}",
                    linux.len(),
                    model.len()
                )));
            }
        }
        if let Some(reason) = stopped {
            return Ok(Err(reason));
        }
        let steps = native.len() - 1;
        return Ok(match native[steps].status {
            Status::Running { .. } => Err(format!(
                "INCOMPLETE: Starts holds; {steps} steps agree (--max-steps {max_steps})"
            )),
            ref end => Ok(format!(
                "Starts holds; {steps} steps agree, ending in {end:?}"
            )),
        });
    };

    let step = mismatch.step;
    let Status::Running { address } = native[step - 1].status else {
        unreachable!("tracing stops at the first state that is not running")
    };
    let instruction = exec_bytes(address)
        .map(|bytes| Decoder::with_ip(64, bytes, address, DecoderOptions::NONE).decode());
    let (linux, model) = (
        serde_json::to_value(&native[step])?,
        serde_json::to_value(&mismatch.model)?,
    );
    let differences: String = linux
        .as_object()
        .into_iter()
        .flatten()
        .filter(|(field, value)| model[field.as_str()] != **value)
        .map(|(field, value)| {
            format!(
                "\n  {field}: Linux {value}, model {}",
                model[field.as_str()]
            )
        })
        .collect();
    Ok(Err(match instruction {
        Some(instruction) if !mismatch.decoded => {
            format!("UNSUPPORTED: step {step}: instruction `{instruction}` at {address:#x}")
        }
        _ => format!(
            "MISMATCH: step {step} at {address:#x}{}{differences}",
            instruction.map_or(String::new(), |instruction| format!(" (`{instruction}`)")),
        ),
    }))
}
