use anyhow::{Result, bail, ensure};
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
use serde::{Deserialize, Serialize, Serializer};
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

#[derive(Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "camelCase")]
pub enum Access {
    ProtNone,
    ReadOnly,
    ReadExec,
    ReadWrite,
}
#[derive(Serialize)]
pub struct Mapping {
    pub base: u64,
    pub access: Access,
    #[serde(serialize_with = "hex")]
    pub bytes: Vec<u8>,
}

pub(crate) fn hex<S: Serializer>(bytes: &[u8], serializer: S) -> Result<S::Ok, S::Error> {
    let mut text = String::with_capacity(2 * bytes.len());
    for byte in bytes {
        write!(text, "{byte:02x}").unwrap();
    }
    serializer.serialize_str(&text)
}

pub const MAX_OBSERVED_BYTES: u64 = 8 * 1024 * 1024;

pub fn maps(pid: Pid) -> Result<Vec<(Range<u64>, String)>> {
    let raw = fs::read(format!("/proc/{pid}/maps"))?;
    let mut entries = vec![];
    // Each line is `start-end permissions offset device inode [path]`.
    for line in String::from_utf8_lossy(&raw).lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        if matches!(
            fields.get(5),
            Some(&("[vdso]" | "[vvar]" | "[vvar_vclock]" | "[vsyscall]"))
        ) {
            continue;
        }
        let (start, end) = fields[0].split_once('-').unwrap();
        let address = |text| u64::from_str_radix(text, 16).unwrap();
        entries.push((address(start)..address(end), fields[1][..3].to_owned()));
    }
    Ok(entries)
}

#[derive(Clone, Debug, Serialize, Deserialize, PartialEq, Eq)]
#[serde(rename_all = "lowercase", rename_all_fields = "camelCase")]
pub enum Status {
    Running { address: u64 },
    Exited { code: u8 },
    Fault,
    Signal { number: i32, address: u64 },
}
// Between remaps, `writes` records only the bytes changed by the last instruction.
#[derive(Clone, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
pub struct Snapshot {
    pub registers: [u64; 17],
    pub xmm_registers: [[u32; 4]; 16],
    pub sign_flag: bool,
    pub zero_flag: bool,
    pub carry_flag: bool,
    pub overflow_flag: bool,
    pub status: Status,
    pub writes: Vec<(u64, u8)>,
}

#[derive(PartialEq, Eq)]
pub enum Action {
    Step,
    Remap,
    Stop,
}

// Four little-endian 32-bit words per XMM register, matching Linux's register set.
fn xmm_values(registers: &libc::user_fpregs_struct) -> [[u32; 4]; 16] {
    registers.xmm_space.as_chunks::<4>().0.try_into().unwrap()
}

fn register_values(registers: &libc::user_regs_struct) -> [u64; 17] {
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
        registers.fs_base,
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

pub struct TracedChild {
    pub pid: Pid,
    reaped: bool,
    stdout: File,
    drain: Option<thread::JoinHandle<io::Result<u64>>>,
    stderr: File,
}
impl TracedChild {
    /// Stop at the ELF entry point with read-only stdin and only the three standard descriptors.
    pub fn start(
        program: &CStr,
        args: &[CString],
        env: &[CString],
        stdin: &[u8],
        pipe_stdout: bool,
        directory: Option<&CStr>,
    ) -> Result<Self> {
        let parent = getpid();
        let arguments: Vec<_> = args
            .iter()
            .map(|arg| arg.as_ptr())
            .chain([std::ptr::null()])
            .collect();
        let environment: Vec<_> = env
            .iter()
            .map(|variable| variable.as_ptr())
            .chain([std::ptr::null()])
            .collect();
        let mem = memfd(c"stdin")?;
        mem.write_all_at(stdin, 0)?;
        let input = File::open(format!("/proc/self/fd/{}", mem.as_raw_fd()))?;
        let stdout = memfd(c"stdout")?;
        let stderr = memfd(c"stderr")?;
        let pipe = pipe_stdout.then(io::pipe).transpose()?;
        let output = pipe
            .as_ref()
            .map_or(stdout.as_raw_fd(), |(_, writer)| writer.as_raw_fd());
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
                    || redirect(output, 1)
                    || redirect(stderr.as_raw_fd(), 2)
                    || libc::syscall(libc::SYS_close_range, 3, libc::c_uint::MAX, 0) < 0
                    || directory.is_some_and(|dir| libc::chdir(dir.as_ptr()) < 0)
                    || ptrace::traceme().is_err()
                {
                    libc::_exit(120);
                }
                libc::execve(program.as_ptr(), arguments.as_ptr(), environment.as_ptr());
                libc::_exit(121);
            },
        };
        drop(input);
        let mut child = Self {
            pid,
            reaped: false,
            stdout,
            drain: None,
            stderr,
        };
        ensure!(
            child.wait()? == WaitStatus::Stopped(pid, Signal::SIGTRAP),
            "child did not enter tracing stop; check the program and ptrace permissions"
        );
        ptrace::setoptions(pid, ptrace::Options::PTRACE_O_EXITKILL)?;
        if let Some((mut reader, writer)) = pipe {
            drop(writer);
            let mut capture = child.stdout.try_clone()?;
            child.drain =
                Some(thread::Builder::new().spawn(move || io::copy(&mut reader, &mut capture))?);
        }
        Ok(child)
    }

    pub fn set_rlimit_as(&self, limit: u64) -> Result<()> {
        let new = libc::rlimit {
            rlim_cur: limit,
            rlim_max: limit,
        };
        // SAFETY: valid pid, resource, and pointer to `rlimit`.
        Errno::result(unsafe {
            libc::prlimit(
                self.pid.as_raw(),
                libc::RLIMIT_AS,
                &new,
                std::ptr::null_mut(),
            )
        })?;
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

    fn snapshot(&self, signal: Signal, initial: bool, writes: Vec<(u64, u8)>) -> Result<Snapshot> {
        let registers = ptrace::getregs(self.pid)?;
        let floating_point = ptrace::getregset::<ptrace::regset::NT_PRFPREG>(self.pid)?;
        let status = match signal {
            // Stepping over a real `syscall` stops with TRAP_BRKPT on this kernel; reject
            // `int3` (SI_KERNEL) and delivered SIGTRAP (SI_USER).
            Signal::SIGTRAP
                if initial
                    || matches!(
                        ptrace::getsiginfo(self.pid)?.si_code,
                        libc::TRAP_TRACE | libc::TRAP_BRKPT
                    ) =>
            {
                Status::Running {
                    address: registers.rip,
                }
            }
            Signal::SIGSEGV | Signal::SIGBUS | Signal::SIGFPE => Status::Fault,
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
        })
    }

    fn mapped(&self, memory: &File) -> Result<Vec<Mapping>> {
        maps(self.pid)?
            .into_iter()
            .map(|(range, permissions)| {
                let access = match permissions.as_str() {
                    "---" => Access::ProtNone,
                    "r--" => Access::ReadOnly,
                    "r-x" => Access::ReadExec,
                    "rw-" => Access::ReadWrite,
                    _ => bail!("{range:#x?} is mapped {permissions}, which Rivet does not model"),
                };
                let mut bytes = vec![0; (range.end - range.start) as usize];
                memory.read_exact_at(&mut bytes, range.start)?;
                Ok(Mapping {
                    base: range.start,
                    access,
                    bytes,
                })
            })
            .collect()
    }

    /// Include the initial state and a full memory map after each remap.
    pub fn trace(
        &mut self,
        mappings: &[Mapping],
        steps: usize,
        output: &mut dyn io::Write,
        mut next: impl FnMut(&Snapshot) -> Result<Action>,
    ) -> Result<(usize, Status)> {
        let memory = File::open(format!("/proc/{}/mem", self.pid))?;
        let mut writable: Vec<_> = mappings
            .iter()
            .filter(|mapping| mapping.access == Access::ReadWrite)
            .map(|mapping| (mapping.base, mapping.bytes.clone()))
            .collect();
        let pagemap = File::open(format!("/proc/{}/pagemap", self.pid))?;
        let clear = File::options()
            .write(true)
            .open(format!("/proc/{}/clear_refs", self.pid))?;
        const PAGE: usize = 4096;
        const SOFT_DIRTY: u64 = 1 << 55;
        let mut entries = Vec::new();
        let mut clear_dirty = true;
        let mut last = self.snapshot(Signal::SIGTRAP, true, vec![])?;
        serde_json::to_writer(&mut *output, &last)?;
        writeln!(output)?;
        let mut count = 0;
        for _ in 0..steps {
            if !matches!(last.status, Status::Running { .. }) {
                break;
            }
            let action = next(&last)?;
            if action == Action::Stop {
                break;
            }
            if clear_dirty {
                // Writing 4 clears Linux's soft-dirty bits. Clean steps leave them clear.
                clear.write_all_at(b"4", 0)?;
                clear_dirty = false;
            }
            ptrace::step(self.pid, None)?;
            let mut remap = None;
            last = match self.wait()? {
                // `exit_group` ends the child inside the step, leaving no state to read.
                WaitStatus::Exited(_, code) => Snapshot {
                    status: Status::Exited { code: code as u8 },
                    writes: vec![],
                    ..last
                },
                WaitStatus::Stopped(_, Signal::SIGTRAP) if action == Action::Remap => {
                    clear_dirty = true;
                    let current = self.mapped(&memory)?;
                    writable = current
                        .iter()
                        .filter(|mapping| mapping.access == Access::ReadWrite)
                        .map(|mapping| (mapping.base, mapping.bytes.clone()))
                        .collect();
                    remap = Some(current);
                    self.snapshot(Signal::SIGTRAP, false, vec![])?
                }
                WaitStatus::Stopped(_, signal) => {
                    let mut writes = vec![];
                    for (base, bytes) in &mut writable {
                        let size = bytes.len() / PAGE * 8;
                        if entries.len() < size {
                            entries.resize(size, 0);
                        }
                        pagemap.read_exact_at(&mut entries[..size], *base / PAGE as u64 * 8)?;
                        for (index, entry) in entries[..size].as_chunks::<8>().0.iter().enumerate()
                        {
                            if u64::from_ne_bytes(*entry) & SOFT_DIRTY == 0 {
                                continue;
                            }
                            clear_dirty = true;
                            let address = *base + (index * PAGE) as u64;
                            let old = &mut bytes[index * PAGE..][..PAGE];
                            let mut read = [0; PAGE];
                            memory.read_exact_at(&mut read, address)?;
                            for (offset, (before, after)) in old.iter().zip(&read).enumerate() {
                                if before != after {
                                    writes.push((address + offset as u64, *after));
                                }
                            }
                            old.copy_from_slice(&read);
                        }
                    }
                    self.snapshot(signal, false, writes)?
                }
                status => bail!("unexpected wait status {status:?}"),
            };
            serde_json::to_writer(&mut *output, &(&last, remap))?;
            writeln!(output)?;
            count += 1;
        }
        Ok((count, last.status))
    }

    /// Stop the child if needed and return (stdout, stderr).
    pub fn finish(mut self) -> Result<(Vec<u8>, Vec<u8>)> {
        self.end();
        if let Some(drain) = self.drain.take() {
            drain.join().unwrap()?;
        }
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
