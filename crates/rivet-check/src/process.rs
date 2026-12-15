//! A real program under real Linux: `Rivet.Starts` at its entry, then every instruction.
use crate::{
    evaluate,
    native::{self, Access, Action, Mapping, Status, TracedChild},
};
use anyhow::{Context, Result, ensure};
use iced_x86::{Decoder, DecoderOptions, Mnemonic};
use nix::{sys::ptrace, unistd::Pid};
use serde::{Deserialize, Serialize};
use std::{
    collections::HashMap,
    ffi::{CString, OsString},
    fs::{self, File},
    io::ErrorKind,
    os::unix::{
        ffi::OsStrExt,
        fs::{FileExt, MetadataExt},
    },
    path::{Path, PathBuf},
    process::{Command, Stdio},
};

#[derive(Serialize)]
struct Bytes(#[serde(serialize_with = "native::hex")] Vec<u8>);

#[derive(Serialize)]
pub struct Inputs {
    stdin: Bytes,
    names: Vec<(Bytes, Option<usize>)>,
    contents: Vec<Bytes>,
}

impl Inputs {
    pub fn snapshot(stdin: Vec<u8>, paths: &[PathBuf]) -> Result<Self> {
        let mut names = Vec::new();
        let mut contents = Vec::new();
        let mut ids = HashMap::new();
        for path in paths {
            let name = Bytes(path.as_os_str().as_bytes().to_vec());
            let metadata = match path.metadata() {
                Ok(m) => m,
                Err(e) if e.kind() == ErrorKind::NotFound => {
                    names.push((name, None));
                    continue;
                }
                Err(e) => return Err(e).with_context(|| format!("inspecting {}", path.display())),
            };
            ensure!(
                metadata.is_file(),
                "{} is not a regular file",
                path.display()
            );
            // Two names for one inode share one snapshot.
            let id = *ids
                .entry((metadata.dev(), metadata.ino()))
                .or_insert(contents.len());
            if id == contents.len() {
                contents.push(Bytes(
                    fs::read(path).with_context(|| format!("reading {}", path.display()))?,
                ));
            }
            names.push((name, Some(id)));
        }
        Ok(Self {
            stdin: Bytes(stdin),
            names,
            contents,
        })
    }

    fn listed(&self, memory: &File, pointer: u64) -> bool {
        let mut buffer = [0; 4096];
        self.names.iter().any(|(Bytes(name), _)| {
            let n = name.len();
            n < buffer.len()
                && memory.read_exact_at(&mut buffer[..=n], pointer).is_ok()
                && buffer[n] == 0
                && buffer[..n] == **name
        })
    }
}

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

/// Every field of `Rivet.Starts` against the child stopped at its entry. Returns the memory
/// `Starts` describes, each segment's pages and the stack, and where the program break starts.
fn starts(
    layout: &Layout,
    file: &[u8],
    args: &[&[u8]],
    env: &[&[u8]],
    pid: Pid,
) -> Result<Result<(Vec<Mapping>, u64), String>> {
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
                .find(|(range, _)| range.contains(&page))
                .map_or("unmapped", |(_, permissions)| permissions);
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
    let Some((stack, permissions)) = maps.iter().find(|(range, _)| range.contains(&rsp)) else {
        return Ok(Err(format!(
            "tableFits: nothing is mapped at rsp, {rsp:#x}"
        )));
    };
    require!(
        mappings.iter().all(|segment| stack.end <= segment.base
            || segment.base + segment.bytes.len() as u64 <= stack.start),
        "apart: the stack at {stack:#x?} overlaps a segment"
    );
    require!(
        permissions == "rw-",
        "stackWritable: the stack is {permissions}, expected rw-"
    );
    require!(
        stack.start % 4096 == 0 && stack.end % 4096 == 0,
        "stackPages: the stack is {stack:#x?}"
    );
    let bytes = read(stack.start, stack.end - stack.start)?;
    let argc = args.len() as u64;
    let envc = env.len() as u64;
    require!(
        argc < (1 << 31),
        "argcBound: argc is {argc}, expected < 2^31"
    );
    let Some(auxv_base) = rsp
        .checked_add(8 * (argc + envc + 3))
        .filter(|&base| base.checked_add(16).is_some_and(|end| end <= stack.end))
    else {
        return Ok(Err(format!(
            "tableFits: argc, {argc} argv and {envc} envp pointers, their NULLs, and auxv's terminator at rsp {rsp:#x} pass the stack's end, {:#x}",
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
    let null = word(rsp + 8 * (argc + envc + 2));
    require!(null == 0, "envpNull: envp[{envc}] is {null:#x}");
    for (name, table, strings) in [("argv", rsp + 8, args), ("envp", rsp + 8 * (argc + 2), env)] {
        for (i, string) in strings.iter().enumerate() {
            let ptr = word(table + 8 * i as u64);
            require!(
                ptr >= auxv_base
                    && ptr
                        .checked_add(string.len() as u64 + 1)
                        .is_some_and(|end| end <= stack.end),
                "{name}: {name}[{i}] is {ptr:#x}, not on the stack above the pointer tables"
            );
            let found = &bytes[offset(ptr)..][..string.len() + 1];
            let diff = found
                .iter()
                .zip(string.iter().chain(&[0]))
                .position(|(a, b)| a != b);
            require!(
                diff.is_none(),
                "{name}: {name}[{i}] at {ptr:#x} differs at byte {}",
                diff.unwrap()
            );
        }
    }
    let mut auxv = vec![];
    let table_end = loop {
        let pair = auxv_base + 16 * auxv.len() as u64;
        require!(
            pair + 16 <= stack.end,
            "auxv.fits: entry {} at {pair:#x} passes the stack's end, {:#x}",
            auxv.len(),
            stack.end
        );
        let (key, value) = (word(pair), word(pair + 8));
        if key == 0 {
            require!(
                value == 0,
                "auxv.nullValue: the terminating entry's value is {value:#x}"
            );
            break pair + 16;
        }
        require!(
            !auxv.iter().any(|&(seen, _)| seen == key),
            "auxv.distinct: duplicate key {key}"
        );
        auxv.push((key, value));
    };
    let auxv_value = |key: u64| {
        auxv.iter()
            .rev()
            .find(|entry| entry.0 == key)
            .map_or(0, |entry| entry.1)
    };
    require!(
        !auxv.iter().any(|&(key, _)| key == 33),
        "auxv.noVdso: AT_SYSINFO_EHDR is {:#x}",
        auxv_value(33)
    );
    let phoff = u64::from_le_bytes(file[32..40].try_into().unwrap());
    let phnum = u16::from_le_bytes(file[56..58].try_into().unwrap()) as u64;
    if let Some((first, rest)) = layout.segments.split_first()
        && first.offset <= phoff
        && phoff + 56 * phnum <= first.offset + first.filesz
        && !rest
            .iter()
            .any(|segment| segment.offset <= phoff && phoff < segment.offset + segment.filesz)
    {
        let phdr = first.vaddr.wrapping_sub(first.offset).wrapping_add(phoff);
        require!(
            auxv_value(3) == phdr,
            "auxv.phdr: AT_PHDR is {:#x}, expected {phdr:#x}",
            auxv_value(3)
        );
    }
    require!(
        auxv_value(4) == 56,
        "auxv.phent: AT_PHENT is {}, expected 56",
        auxv_value(4)
    );
    require!(
        auxv_value(5) == phnum,
        "auxv.phnum: AT_PHNUM is {}, expected {phnum}",
        auxv_value(5)
    );
    require!(
        auxv_value(6) == 4096,
        "auxv.pagesz: AT_PAGESZ is {}, expected 4096",
        auxv_value(6)
    );
    require!(
        auxv_value(11) == auxv_value(12) && auxv_value(13) == auxv_value(14) && auxv_value(23) == 0,
        "auxv.unprivileged: AT_UID {}, AT_EUID {}, AT_GID {}, AT_EGID {}, AT_SECURE {}",
        auxv_value(11),
        auxv_value(12),
        auxv_value(13),
        auxv_value(14),
        auxv_value(23)
    );
    let random = auxv_value(25);
    require!(
        random >= table_end && random.checked_add(16).is_some_and(|end| end <= stack.end),
        "auxv.random: AT_RANDOM is {random:#x}, not 16 bytes on the stack above auxv"
    );
    let execfn = auxv_value(31);
    require!(
        execfn >= table_end && execfn < stack.end && bytes[offset(execfn)..].contains(&0),
        "auxv.execfn: AT_EXECFN is {execfn:#x}, not a string on the stack above auxv"
    );
    require!(rsp % 16 == 0, "aligned: rsp is {rsp:#x}");
    // `start_brk` is field 47 of `/proc/pid/stat`, the 45th after the command, which ends at the
    // last `)` and may hold spaces and parentheses itself.
    let stat = fs::read_to_string(format!("/proc/{pid}/stat"))?;
    let start_break: u64 = stat
        .rsplit_once(')')
        .and_then(|(_, fields)| fields.split_whitespace().nth(44))
        .context("unreadable /proc stat")?
        .parse()?;
    require!(
        4096 <= start_break && start_break.is_multiple_of(4096) && start_break <= 1 << 63,
        "breakStart: the program break starts at {start_break:#x}"
    );
    let tid = pid.as_raw();
    require!(1 <= tid, "tid: the thread id is {tid}");
    mappings.push(Mapping {
        base: stack.start,
        access: Access::ReadWrite,
        bytes,
    });
    Ok(Ok((mappings, start_break)))
}

/// `Ok` says what agreed; `Err` is the first thing that did not.
pub fn check(
    model: &Path,
    path: &Path,
    args: &[OsString],
    inputs: &Inputs,
    max_steps: usize,
    rlimit_as: Option<u64>,
) -> Result<Result<String, String>> {
    let file = fs::read(path).with_context(|| format!("reading {}", path.display()))?;
    let layout = Command::new(model)
        .arg(path)
        .stderr(Stdio::inherit())
        .output()
        .with_context(|| {
            format!(
                "starting {} to read the layout of {}",
                model.display(),
                path.display()
            )
        })?;
    ensure!(
        layout.status.success(),
        "Lean layout process for {} failed ({})",
        path.display(),
        layout.status
    );
    let layout: Option<Layout> = serde_json::from_slice(&layout.stdout)
        .with_context(|| format!("invalid Lean layout response for {}", path.display()))?;
    let Some(layout) = layout else {
        // Lean decides acceptance. Consult the importer only to explain a rejection.
        let reason = match rivet_import::layout(&file) {
            Err(error) => format!("the importer reports {error}"),
            Ok(_) => "the importer accepted the same file".to_owned(),
        };
        return Ok(Err(format!(
            "UNSUPPORTED: Exe.layout rejects {} ({reason})",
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
    let env = std::env::vars_os()
        .map(|(key, value)| CString::new([key.as_bytes(), b"=", value.as_bytes()].concat()))
        .collect::<Result<Vec<_>, _>>()?;
    let expected_env: Vec<_> = env.iter().map(|variable| variable.as_bytes()).collect();
    let mut child = TracedChild::start(&program, &args, &env, &inputs.stdin.0)
        .with_context(|| format!("starting {}", path.display()))?;
    // Linux maps a vDSO and names it in auxv as AT_SYSINFO_EHDR (33). `Starts` describes a launch
    // without one, as under `vdso=0`, so the entry becomes AT_IGNORE (1) and libc makes the syscall.
    let stack = File::options()
        .read(true)
        .write(true)
        .open(format!("/proc/{}/mem", child.pid))?;
    let mut pair = ptrace::getregs(child.pid)?.rsp + 8 * (args.len() + env.len() + 4) as u64;
    loop {
        let mut key = [0; 8];
        stack.read_exact_at(&mut key, pair)?;
        match u64::from_le_bytes(key) {
            0 => break,
            33 => stack.write_all_at(&1u64.to_le_bytes(), pair)?,
            _ => (),
        }
        pair += 16;
    }
    let (mappings, start_break) =
        match starts(&layout, &file, &expected_args, &expected_env, child.pid)? {
            Ok(started) => started,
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
    let mut stopped_syscall: Option<(usize, u64, u64)> = None;
    let mut step_index = 0usize;
    let (native, maps) = child.trace(&mappings, max_steps, |snapshot| {
        step_index += 1;
        let Status::Running { address } = snapshot.status else {
            return Ok(Action::Stop);
        };
        if let Some(bytes) = exec_bytes(address) {
            let decoded = Decoder::with_ip(64, bytes, address, DecoderOptions::NONE).decode();
            if decoded.mnemonic() == Mnemonic::Syscall {
                let [rax, _, _, rdx, rsi, rdi, _, _, _, _, r10, ..] = snapshot.registers;
                let allowed = bytes.starts_with(&[0x0f, 0x05])
                    && match rax {
                        0 | 1 | 3 | 218 | 231 => true,
                        2 => matches!(rsi as u32, 0 | 0x8000) && inputs.listed(&stack, rdi),
                        8 => rdx as u32 <= 2,
                        9 => {
                            matches!(r10, 0x22 | 0x32)
                                && matches!(rdx, 0 | 1 | 3)
                                && rsi <= native::MAX_OBSERVED_BYTES
                        }
                        10 => matches!(rdx, 0 | 1 | 3),
                        11 => rsi <= native::MAX_OBSERVED_BYTES,
                        12 => true,
                        16 => rsi as u32 == 0x5413,
                        19 | 20 => rdx <= 1024,
                        158 => rdi == 0x1002 && rsi < 0x7ffffffff000,
                        204 => rdi == 0,
                        228 => rdi as u32 <= 7,
                        _ => false,
                    };
                if !allowed {
                    stopped_syscall = Some((step_index, rax, address));
                    return Ok(Action::Stop);
                }
                if matches!(rax, 9..=12) {
                    return Ok(Action::Remap);
                }
            }
        }
        Ok(Action::Step)
    })?;
    let tid = child.pid.as_raw() as u64;
    let (stdout, stderr) = child.finish()?;
    let outcome = evaluate(model, &mappings, start_break, tid, &native, &maps, inputs)?;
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
        if let Some((step, rax, address)) = stopped_syscall {
            let hint = if rax == 2 {
                " (open requires O_RDONLY and an exact path supplied with --file PATH)"
            } else {
                ""
            };
            return Ok(Err(format!(
                "UNSUPPORTED: step {step}: syscall {rax} at {address:#x}{hint}"
            )));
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
    let [rax, ..] = native[step - 1].registers;
    let Status::Running { address } = native[step - 1].status else {
        unreachable!("tracing stops at the first state that is not running")
    };
    let instruction = exec_bytes(address)
        .map(|bytes| Decoder::with_ip(64, bytes, address, DecoderOptions::NONE).decode());
    let alone = mismatch.model.status == Status::Fault && native[step].status != Status::Fault;
    let (linux, model) = (
        serde_json::to_value(&native[step])?,
        serde_json::to_value(&mismatch.model)?,
    );
    let mut differences: String = linux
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
    if let Some(address) = mismatch.memory {
        differences.push_str(&format!("\n  memory: differs at {address:#x}"));
    }
    Ok(Err(match instruction {
        Some(instruction) if alone && instruction.mnemonic() == Mnemonic::Syscall => {
            format!("UNSUPPORTED: step {step}: syscall {rax} at {address:#x}")
        }
        Some(instruction) if !mismatch.decoded => {
            format!("UNSUPPORTED: step {step}: instruction `{instruction}` at {address:#x}")
        }
        _ => format!(
            "MISMATCH: step {step} at {address:#x}{}{differences}",
            instruction.map_or(String::new(), |instruction| format!(" (`{instruction}`)")),
        ),
    }))
}
