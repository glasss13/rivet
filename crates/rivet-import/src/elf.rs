use anyhow::{Result, ensure};

pub struct Segment {
    pub vaddr: u64,
    pub memsz: u64,
    pub offset: u64,
    pub filesz: u64,
    pub writable: bool,
    pub executable: bool,
}

impl Segment {
    pub fn map_start(&self) -> u64 {
        self.vaddr - (self.vaddr % 4096)
    }

    pub fn page_offset(&self) -> u64 {
        self.vaddr % 4096
    }

    pub fn map_size(&self) -> u128 {
        (u128::from(self.page_offset()) + u128::from(self.memsz)).next_multiple_of(4096)
    }
}

pub struct Layout {
    pub entry: u64,
    pub segments: Vec<Segment>,
}

pub fn layout(bytes: &[u8]) -> Result<Layout> {
    ensure!(
        bytes.len() >= 64,
        "truncated ELF header ({} bytes, expected at least 64)",
        bytes.len()
    );
    let u16_at = |i: usize| u16::from_le_bytes(bytes[i..i + 2].try_into().unwrap());
    let u32_at = |i: usize| u32::from_le_bytes(bytes[i..i + 4].try_into().unwrap());
    let u64_at = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    ensure!(&bytes[..4] == b"\x7fELF", "missing ELF magic");
    ensure!(
        bytes[4] == 2 && bytes[5] == 1 && bytes[6] == 1 && u32_at(20) == 1,
        "expected little-endian ELF64 version 1 (class {}, encoding {}, versions {}/{})",
        bytes[4],
        bytes[5],
        bytes[6],
        u32_at(20)
    );
    ensure!(
        u16_at(16) == 2,
        "expected a fixed-address executable (ELF type 2), got type {}",
        u16_at(16)
    );
    ensure!(
        u16_at(18) == 62,
        "expected x86-64 (ELF machine 62), got machine {}",
        u16_at(18)
    );
    let entry = u64_at(24);
    let table = u64_at(32);
    let count = usize::from(u16_at(56));
    ensure!(
        u16_at(54) == 56 && count * 56 <= 4096,
        "program header size {}, count {count} (expected 56 bytes each and at most 4096 bytes total)",
        u16_at(54)
    );
    ensure!(
        u128::from(table) + (count * 56) as u128 <= bytes.len() as u128,
        "program header table at {table:#x} with {count} entries exceeds file length {:#x}",
        bytes.len()
    );
    let mut segments = Vec::new();
    let mut floor = 4096u128;
    let mut stack = false;
    let mut entry_mapped = false;
    for index in 0..count {
        let i = table as usize + index * 56;
        let flags = u32_at(i + 4);
        let writable = flags & 2 != 0;
        let executable = flags & 1 != 0;
        match u32_at(i) {
            kind @ (2 | 3) => anyhow::bail!(
                "program header {index} (type {kind}) requires unsupported dynamic loading"
            ),
            0x6474e551 => {
                ensure!(
                    !executable,
                    "program header {index} requests an executable GNU stack"
                );
                stack = true;
            }
            1 => {
                let offset = u64_at(i + 8);
                let vaddr = u64_at(i + 16);
                let filesz = u64_at(i + 32);
                let memsz = u64_at(i + 40);
                let page_offset = vaddr % 4096;
                let map_start = vaddr - page_offset;
                let map_size = (u128::from(page_offset) + u128::from(memsz)).next_multiple_of(4096);
                ensure!(
                    flags & 4 != 0 && !(writable && executable),
                    "program header {index}, PT_LOAD at {vaddr:#x} has flags {flags:#x}. Require readable pages without simultaneous write and execute permissions"
                );
                ensure!(
                    memsz > 0 && (filesz == memsz || (filesz < memsz && writable)),
                    "program header {index}, PT_LOAD at {vaddr:#x} has filesz {filesz}, memsz {memsz}, writable {writable}. Require nonzero memsz ≥ filesz and a writable segment for any zero-filled tail"
                );
                ensure!(
                    u128::from(offset) + u128::from(filesz) <= bytes.len() as u128,
                    "program header {index}, PT_LOAD at {vaddr:#x} has offset {offset:#x} and filesz {filesz:#x}, exceeding file length {:#x}",
                    bytes.len()
                );
                ensure!(
                    offset % 4096 == page_offset,
                    "program header {index}, PT_LOAD at {vaddr:#x} and file offset {offset:#x} differ modulo 4096"
                );
                ensure!(
                    floor <= u128::from(map_start),
                    "program header {index}, PT_LOAD starts at page {map_start:#x}, below the first available page {floor:#x}"
                );
                floor = u128::from(map_start) + map_size;
                ensure!(
                    floor <= 1u128 << 64,
                    "program header {index}, PT_LOAD ending at {floor:#x} overflows the address space"
                );
                entry_mapped |= executable && entry.checked_sub(vaddr).is_some_and(|n| n < filesz);
                segments.push(Segment {
                    vaddr,
                    memsz,
                    offset,
                    filesz,
                    writable,
                    executable,
                });
            }
            _ => {}
        }
    }
    ensure!(stack, "missing PT_GNU_STACK");
    ensure!(
        entry_mapped,
        "entry point {entry:#x} is outside executable file bytes"
    );
    Ok(Layout { entry, segments })
}
