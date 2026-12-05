//! Linux/x86-64 execution only. Expected instruction behavior lives in Rivet.
use anyhow::{Context, Result, bail, ensure};
use nix::{
    errno::Errno,
    libc,
    sys::{
        ptrace,
        signal::{Signal, kill},
        wait::{WaitPidFlag, WaitStatus, waitpid},
    },
    unistd::{ForkResult, Pid, fork, getpid, getppid},
};
use serde::{Deserialize, Deserializer, Serialize, Serializer, de::Error};
use std::{
    ffi::{CStr, CString},
    fmt::Write,
    fs::{self, File},
    io::{self, Read, Seek},
    ops::Range,
    os::{
        fd::{AsRawFd, FromRawFd},
        unix::fs::FileExt,
    },
    thread,
    time::{Duration, Instant},
};

// Named as `Rivet.Access` names them.
#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub enum Access {
    Unmapped,
    ProtNone,
    ReadOnly,
    ReadExec,
    ReadWrite,
}
impl Access {
    /// The access `/proc/<pid>/maps` permissions name, if Rivet models it.
    pub fn from_permissions(permissions: &str) -> Option<Self> {
        match permissions {
            "---" => Some(Self::ProtNone),
            "r--" => Some(Self::ReadOnly),
            "r-x" => Some(Self::ReadExec),
            "rw-" => Some(Self::ReadWrite),
            _ => None,
        }
    }
}
// A range of memory as it is mapped before the first instruction.
#[derive(Clone, Serialize)]
pub struct Mapping {
    pub base: u64,
    pub access: Access,
    #[serde(serialize_with = "hex")]
    pub bytes: Vec<u8>,
}
// Pages whose access a step changed, and what they now hold unless unmapped.
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Remap {
    pub base: u64,
    pub length: u64,
    pub access: Access,
    #[serde(serialize_with = "hex", deserialize_with = "unhex")]
    pub bytes: Vec<u8>,
}
pub(crate) fn hex<S: Serializer>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error> {
    let mut text = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        write!(text, "{byte:02x}").unwrap();
    }
    serializer.serialize_str(&text)
}
fn unhex<'de, D: Deserializer<'de>>(deserializer: D) -> Result<Vec<u8>, D::Error> {
    let text = String::deserialize(deserializer)?;
    (0..text.len())
        .step_by(2)
        .map(|index| {
            text.get(index..index + 2)
                .and_then(|digits| u8::from_str_radix(digits, 16).ok())
                .ok_or_else(|| D::Error::custom("invalid hex"))
        })
        .collect()
}

pub const MAX_OBSERVED_BYTES: u64 = 16 * 1024 * 1024;

pub struct MapEntry {
    pub range: Range<u64>,
    pub permissions: String,
    pub name: Option<String>,
}

pub fn maps(pid: Pid) -> Result<Vec<MapEntry>> {
    let raw = fs::read(format!("/proc/{pid}/maps"))?;
    raw.split(|&byte| byte == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| {
            let line = std::str::from_utf8(line).ok()?;
            let mut fields = line.split_whitespace();
            let range = fields.next()?;
            let permissions = fields.next()?;
            if permissions.len() < 3 {
                return None;
            }
            let _offset = fields.next()?;
            let _dev = fields.next()?;
            let _inode = fields.next()?;
            let name = fields.next().map(str::to_owned);
            let (start, end) = range.split_once('-')?;
            let address = |text| u64::from_str_radix(text, 16).ok();
            Some(MapEntry {
                range: address(start)?..address(end)?,
                permissions: permissions[..3].to_owned(),
                name,
            })
        })
        .collect::<Option<_>>()
        .context("unreadable /proc maps")
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase", rename_all_fields = "camelCase")]
pub enum Status {
    Running { address: u64 },
    Exited { code: u8 },
    Fault,
    Signal { number: i32, address: u64 },
}
// A machine state as Linux and the model both report it. `writes` are the writable bytes the
// last step changed: with the mappings, that is all of memory.
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Snapshot {
    pub registers: [u64; 16],
    pub xmm_registers: [[u32; 4]; 16],
    pub sign_flag: bool,
    pub zero_flag: bool,
    pub carry_flag: bool,
    pub overflow_flag: bool,
    pub status: Status,
    pub writes: Vec<(u64, u8)>,
    pub remaps: Vec<Remap>,
}

#[derive(PartialEq, Eq)]
pub enum Action {
    Step,
    // Step over `mmap`, `mprotect` or `munmap`, then see what they changed.
    Remap,
    Stop,
}

// Four little-endian 32-bit words per XMM register, matching Linux's register set.
fn xmm_values(registers: &libc::user_fpregs_struct) -> [[u32; 4]; 16] {
    registers.xmm_space.as_chunks::<4>().0.try_into().unwrap()
}

fn register_values(registers: &libc::user_regs_struct) -> [u64; 16] {
    [
        registers.rax,
        registers.rbx,
        registers.rcx,
        registers.rdx,
        registers.rsi,
        registers.rdi,
        registers.rbp,
        registers.rsp,
        registers.r8,
        registers.r9,
        registers.r10,
        registers.r11,
        registers.r12,
        registers.r13,
        registers.r14,
        registers.r15,
    ]
}

fn memfd(name: &CStr) -> io::Result<File> {
    let fd = unsafe { libc::memfd_create(name.as_ptr(), libc::MFD_CLOEXEC) };
    if fd < 0 {
        return Err(io::Error::last_os_error());
    }
    // SAFETY: `fd` is a fresh owned file descriptor returned by `memfd_create`.
    Ok(unsafe { File::from_raw_fd(fd) })
}

/// Owns the traced child, including cleanup on any early return.
pub struct TracedChild {
    pub pid: Pid,
    // Whether waitpid has collected the child's exit status.
    reaped: bool,
    stdout: File,
    stderr: File,
}
type Writes = Vec<(u64, u8)>;

impl TracedChild {
    /// Stop at the ELF entry point after Linux loads the program, reading `stdin` from a
    /// read-only descriptor 0 and with no descriptors beyond 0, 1 and 2.
    pub fn start(program: &CStr, args: &[CString], stdin: &[u8]) -> Result<Self> {
        let parent = getpid();
        let arguments: Vec<_> = std::iter::once(program.as_ptr())
            .chain(args.iter().map(|arg| arg.as_ptr()))
            .chain([std::ptr::null()])
            .collect();
        let mem = memfd(c"stdin")?;
        mem.write_all_at(stdin, 0)?;
        // Reopen read-only: a writable fd 0 would let `write(0, ...)` overwrite unread input,
        // which the model keeps separate from `written`.
        let input = File::open(format!("/proc/self/fd/{}", mem.as_raw_fd()))?;
        let stdout = memfd(c"stdout")?;
        let stderr = memfd(c"stderr")?;
        drop(mem);
        // SAFETY: the child only makes async-signal-safe syscalls, then stops/execs/exits.
        let pid = match unsafe { fork()? } {
            ForkResult::Parent { child } => child,
            ForkResult::Child => unsafe {
                let redirect = |src: i32, dst: i32| {
                    if src == dst {
                        libc::fcntl(dst, libc::F_SETFD, 0) < 0
                    } else {
                        libc::dup2(src, dst) < 0
                    }
                };
                if nix::sys::prctl::set_pdeathsig(Signal::SIGKILL).is_err()
                    || getppid() != parent
                    || redirect(input.as_raw_fd(), 0)
                    || redirect(stdout.as_raw_fd(), 1)
                    || redirect(stderr.as_raw_fd(), 2)
                    || libc::syscall(libc::SYS_close_range, 3, libc::c_uint::MAX, 0) < 0
                    || ptrace::traceme().is_err()
                {
                    libc::_exit(120);
                }
                libc::execv(program.as_ptr(), arguments.as_ptr());
                libc::_exit(121);
            },
        };
        drop(input);
        let mut child = Self {
            pid,
            reaped: false,
            stdout,
            stderr,
        };
        ensure!(
            child.wait()? == WaitStatus::Stopped(pid, Signal::SIGTRAP),
            "child did not enter tracing stop; check the program and ptrace permissions"
        );
        ptrace::setoptions(pid, ptrace::Options::PTRACE_O_EXITKILL)?;
        Ok(child)
    }

    /// Lower the soft `RLIMIT_AS` to `limit` bytes, or as far as the hard limit allows. Applied after
    /// `exec`, which would fail under a small enough limit.
    pub fn set_rlimit_as(&self, limit: u64) -> io::Result<()> {
        let mut old = libc::rlimit {
            rlim_cur: 0,
            rlim_max: 0,
        };
        if unsafe {
            libc::prlimit(
                self.pid.as_raw(),
                libc::RLIMIT_AS,
                std::ptr::null(),
                &mut old,
            )
        } < 0
        {
            return Err(io::Error::last_os_error());
        }
        let new = libc::rlimit {
            rlim_cur: limit.min(old.rlim_max),
            rlim_max: old.rlim_max,
        };
        if unsafe {
            libc::prlimit(
                self.pid.as_raw(),
                libc::RLIMIT_AS,
                &new,
                std::ptr::null_mut(),
            )
        } < 0
        {
            return Err(io::Error::last_os_error());
        }
        Ok(())
    }

    fn wait(&mut self) -> Result<WaitStatus> {
        let deadline = Instant::now() + Duration::from_secs(2);
        loop {
            match waitpid(self.pid, Some(WaitPidFlag::WNOHANG)) {
                Ok(WaitStatus::StillAlive) => (),
                Ok(status) => {
                    self.reaped =
                        matches!(status, WaitStatus::Exited(..) | WaitStatus::Signaled(..));
                    return Ok(status);
                }
                Err(Errno::EINTR) => continue,
                Err(error) => {
                    self.reaped = error == Errno::ECHILD;
                    return Err(error.into());
                }
            }
            ensure!(Instant::now() < deadline, "native instruction timed out");
            thread::yield_now();
        }
    }

    fn snapshot(
        &self,
        signal: Signal,
        initial: bool,
        writes: Vec<(u64, u8)>,
        remaps: Vec<Remap>,
    ) -> Result<Snapshot> {
        let registers = ptrace::getregs(self.pid)?;
        let floating_point = ptrace::getregset::<ptrace::regset::NT_PRFPREG>(self.pid)?;
        let status = match signal {
            Signal::SIGTRAP => {
                // Stepping over a real `syscall` stops with TRAP_BRKPT on this kernel; reject
                // `int3` (SI_KERNEL) and delivered SIGTRAP (SI_USER).
                let step_trap = initial
                    || matches!(
                        ptrace::getsiginfo(self.pid)?.si_code,
                        libc::TRAP_TRACE | libc::TRAP_BRKPT
                    );
                if step_trap {
                    Status::Running {
                        address: registers.rip,
                    }
                } else {
                    Status::Signal {
                        number: signal as i32,
                        address: registers.rip,
                    }
                }
            }
            Signal::SIGSEGV | Signal::SIGBUS => Status::Fault,
            _ => Status::Signal {
                number: signal as i32,
                address: registers.rip,
            },
        };
        Ok(Snapshot {
            registers: register_values(&registers),
            xmm_registers: xmm_values(&floating_point),
            sign_flag: registers.eflags & (1 << 7) != 0,
            zero_flag: registers.eflags & (1 << 6) != 0,
            carry_flag: registers.eflags & 1 != 0,
            overflow_flag: registers.eflags & (1 << 11) != 0,
            status,
            writes,
            remaps,
        })
    }

    fn remap(
        &self,
        memory: &File,
        tracked: &mut Vec<Mapping>,
        ignored: &[(Range<u64>, Option<String>)],
    ) -> Result<(Writes, Vec<Remap>)> {
        let mut now = vec![];
        for entry in maps(self.pid)? {
            if ignored.iter().any(|(kernel, name)| {
                kernel.start <= entry.range.start
                    && entry.range.end <= kernel.end
                    && entry.name == *name
            }) {
                continue;
            }
            let Some(access) = Access::from_permissions(&entry.permissions) else {
                bail!(
                    "{:#x?} is mapped {}, which Rivet does not model",
                    entry.range,
                    entry.permissions
                );
            };
            now.push((entry.range, access));
        }
        now.sort_by_key(|(range, _)| range.start);
        let mut bounds: Vec<u64> = tracked
            .iter()
            .flat_map(|mapping| [mapping.base, mapping.base + mapping.bytes.len() as u64])
            .chain(now.iter().flat_map(|(range, _)| [range.start, range.end]))
            .collect();
        bounds.sort_unstable();
        bounds.dedup();
        let mut writes: Vec<(u64, u8)> = vec![];
        let mut remaps: Vec<Remap> = vec![];
        let mut mapped: Vec<Mapping> = vec![];
        let mut observed_bytes = 0u64;
        let (mut ti, mut ni) = (0usize, 0usize);
        for window in bounds.windows(2) {
            let (start, end) = (window[0], window[1]);
            while ti < tracked.len() && tracked[ti].base + tracked[ti].bytes.len() as u64 <= start {
                ti += 1;
            }
            let before = tracked.get(ti).filter(|mapping| mapping.base <= start);
            while ni < now.len() && now[ni].0.end <= start {
                ni += 1;
            }
            let access = now
                .get(ni)
                .filter(|(range, _)| range.start <= start)
                .map_or(Access::Unmapped, |&(_, access)| access);
            let bytes = match before {
                Some(mapping) if mapping.access == access => {
                    let old = &mapping.bytes
                        [(start - mapping.base) as usize..(end - mapping.base) as usize];
                    if access == Access::ReadWrite {
                        let mut read = vec![0; old.len()];
                        memory.read_exact_at(&mut read, start)?;
                        if old != read {
                            for (offset, (prev, curr)) in old.iter().zip(&read).enumerate() {
                                if prev != curr {
                                    writes.push((start + offset as u64, *curr));
                                }
                            }
                        }
                        read
                    } else {
                        old.to_vec()
                    }
                }
                None if access == Access::Unmapped => continue,
                _ => {
                    let mut bytes = vec![];
                    if access != Access::Unmapped {
                        observed_bytes = observed_bytes.saturating_add(end - start);
                        ensure!(
                            observed_bytes <= MAX_OBSERVED_BYTES,
                            "remap of {observed_bytes} bytes exceeds {MAX_OBSERVED_BYTES}-byte checker limit"
                        );
                        bytes.resize((end - start) as usize, 0);
                        memory.read_exact_at(&mut bytes, start)?;
                    }
                    match remaps.last_mut() {
                        Some(last) if last.base + last.length == start && last.access == access => {
                            last.length += end - start;
                            last.bytes.extend(&bytes);
                        }
                        _ => remaps.push(Remap {
                            base: start,
                            length: end - start,
                            access,
                            bytes: bytes.clone(),
                        }),
                    }
                    bytes
                }
            };
            if access == Access::Unmapped {
                continue;
            }
            match mapped.last_mut() {
                Some(last)
                    if last.base + last.bytes.len() as u64 == start && last.access == access =>
                {
                    last.bytes.extend(bytes);
                }
                _ => mapped.push(Mapping {
                    base: start,
                    access,
                    bytes,
                }),
            }
        }
        *tracked = mapped;
        Ok((writes, remaps))
    }

    pub fn trace(
        &mut self,
        mappings: &[Mapping],
        ignored: &[(Range<u64>, Option<String>)],
        steps: usize,
        mut next: impl FnMut(&Snapshot, &[Mapping]) -> Result<Action>,
    ) -> Result<Vec<Snapshot>> {
        let memory = File::open(format!("/proc/{}/mem", self.pid))?;
        let mut tracked = mappings.to_vec();
        tracked.sort_by_key(|mapping| mapping.base);
        let mut snapshots = vec![self.snapshot(Signal::SIGTRAP, true, vec![], vec![])?];
        for _ in 0..steps {
            let last = snapshots.last().unwrap();
            if !matches!(last.status, Status::Running { .. }) {
                break;
            }
            let action = next(last, &tracked)?;
            if action == Action::Stop {
                break;
            }
            ptrace::step(self.pid, None)?;
            let next = match self.wait()? {
                // `exit_group` ends the child inside the step, leaving no state to read.
                WaitStatus::Exited(_, code) => Snapshot {
                    status: Status::Exited { code: code as u8 },
                    writes: vec![],
                    remaps: vec![],
                    ..last.clone()
                },
                WaitStatus::Stopped(_, Signal::SIGTRAP) if action == Action::Remap => {
                    let (writes, remaps) = self.remap(&memory, &mut tracked, ignored)?;
                    self.snapshot(Signal::SIGTRAP, false, writes, remaps)?
                }
                WaitStatus::Stopped(_, signal) => {
                    let mut writes = vec![];
                    for mapping in tracked
                        .iter_mut()
                        .filter(|mapping| mapping.access == Access::ReadWrite)
                    {
                        let mut read = vec![0; mapping.bytes.len()];
                        memory.read_exact_at(&mut read, mapping.base)?;
                        if mapping.bytes == read {
                            continue;
                        }
                        for (offset, (old, new)) in mapping.bytes.iter().zip(&read).enumerate() {
                            if old != new {
                                writes.push((mapping.base + offset as u64, *new));
                            }
                        }
                        mapping.bytes = read;
                    }
                    self.snapshot(signal, false, writes, vec![])?
                }
                status => bail!("unexpected wait status {status:?}"),
            };
            snapshots.push(next);
        }
        Ok(snapshots)
    }

    /// Everything the child wrote to descriptors 1 and 2, ending it first if it is still running.
    pub fn finish(mut self) -> Result<(Vec<u8>, Vec<u8>)> {
        self.end();
        let read = |file: &mut File| -> io::Result<Vec<u8>> {
            file.rewind()?;
            let mut bytes = vec![];
            file.read_to_end(&mut bytes)?;
            Ok(bytes)
        };
        Ok((read(&mut self.stdout)?, read(&mut self.stderr)?))
    }

    fn end(&mut self) {
        if !self.reaped {
            let _ = kill(self.pid, Signal::SIGKILL);
            while waitpid(self.pid, None) == Err(Errno::EINTR) {}
            self.reaped = true;
        }
    }
}

impl Drop for TracedChild {
    fn drop(&mut self) {
        self.end();
    }
}
