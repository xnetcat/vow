//! The log of a program's allocations, which it writes itself: code for x86-64 that is put into it before it starts.
//!
//! In code that is not optimised, every function begins with `push rbp; mov rbp, rsp; sub rsp, FRAME`. For those that allocate, these instructions make
//! room for a jump to an entry of the log, which notes size and callers, does what the instructions did and jumps back. The callers are
//! found through the chain of `rbp`.
//!
//! In the memory for it come the code, then `LOCK` (one thread writes at a time), `NEXT` (the address of the next record), and the
//! records: the size, the function, the number of callers, and their return addresses. A record counts when `NEXT` is behind it. When there is no room for a
//! long one, the program stops with `int3`; the tracer reads all, sets `NEXT` back, and lets it go on.

use super::trace::{read, Child, Code, Frame, Stacks};

/// Below 2 GB, so that a jump from the code of the program reaches it, and far above that code and what the system puts behind it.
const PLACE: u64 = 0x5000_0000;
const CODE: u64 = 0x4000;
const LOCK: u64 = PLACE + CODE;
const NEXT: u64 = LOCK + 8;
const RECORDS: u64 = LOCK + 64;
const END: u64 = LOCK + (4 << 20);
/// The most callers in a record.
const MOST: u32 = 400;
const RECORD: u64 = 8 * (3 + MOST as u64);
/// The prologue, without the size of the frame.
const PROLOGUE: [u8; 7] = [0x55, 0x48, 0x89, 0xE5, 0x48, 0x81, 0xEC];

pub struct Log {
    pub stacks: Stacks,
    /// Behind the instruction that stops a program with a full log.
    full: u64,
    /// The records before this address were read.
    read: u64,
}

/// The size of a block that an allocation function is asked for, `Some(None)` when that is its parameter.
fn wanted(name: &str) -> Option<Option<u32>> {
    match name {
        "rt.alloc" | "rt.alloc_slow" => Some(None),
        _ => name.strip_prefix("rt.alloc.").and_then(|n| n.parse().ok()).map(Some),
    }
}

/// Code with jumps inside of it.
#[derive(Default)]
struct Asm(Vec<u8>);

impl Asm {
    fn put(&mut self, bytes: &[u8]) -> &mut Asm {
        self.0.extend(bytes);
        self
    }

    fn word(&mut self, n: u64) -> &mut Asm {
        self.put(&(n as u32).to_le_bytes())
    }

    /// The address of the next instruction.
    fn here(&self) -> u64 {
        PLACE + self.0.len() as u64
    }

    /// `opcode`, and how far it is to `to`.
    fn jump(&mut self, opcode: u8, to: u64) -> &mut Asm {
        let from = self.here() + 5;
        self.put(&[opcode]).word(to.wrapping_sub(from))
    }

    /// A short jump back to `to`.
    fn back(&mut self, opcode: u8, to: u64) -> &mut Asm {
        let far = to as i64 - (self.here() as i64 + 2);
        self.put(&[opcode, far as i8 as u8])
    }

    /// A short jump forward; [`Asm::land`] says where to.
    fn forward(&mut self, opcode: u8) -> usize {
        self.put(&[opcode, 0]);
        self.0.len()
    }

    fn land(&mut self, from: usize) {
        self.0[from - 1] = (self.0.len() - from) as u8;
    }
}

/// Writes a record. On the stack: the return address, the function, `rax` as it was, and the return address of the function. `rax` is the size.
/// Gives the address behind the `int3`.
fn common(a: &mut Asm, functions: (u64, u64)) -> u64 {
    a.put(&[0x51, 0x52, 0x56, 0x57]); // push rcx; push rdx; push rsi; push rdi
    let again = a.here();
    a.put(&[0xB9]).word(1); // mov ecx, 1
    a.put(&[0x87, 0x0C, 0x25]).word(LOCK); // xchg [LOCK], ecx
    a.put(&[0x85, 0xC9]); // test ecx, ecx
    let ours = a.forward(0x74); // jz
    a.put(&[0xF3, 0x90]); // pause
    a.back(0xEB, again);
    a.land(ours);
    a.put(&[0x48, 0x8B, 0x3C, 0x25]).word(NEXT); // mov rdi, [NEXT]
    a.put(&[0x48, 0x81, 0xFF]).word(END - RECORD); // cmp rdi, END - RECORD
    let room = a.forward(0x76); // jbe
    a.put(&[0xCC]); // int3
    let full = a.here();
    a.put(&[0x48, 0x8B, 0x3C, 0x25]).word(NEXT); // mov rdi, [NEXT]
    a.land(room);
    a.put(&[0x48, 0x89, 0x07]); // mov [rdi], rax
    a.put(&[0x48, 0x8B, 0x44, 0x24, 0x28]); // mov rax, [rsp + 40]
    a.put(&[0x48, 0x89, 0x47, 0x08]); // mov [rdi + 8], rax
    a.put(&[0x48, 0x8B, 0x44, 0x24, 0x38]); // mov rax, [rsp + 56]
    a.put(&[0x48, 0x89, 0x47, 0x18]); // mov [rdi + 24], rax
    a.put(&[0xB9]).word(1); // mov ecx, 1
    a.put(&[0x48, 0x89, 0xEE]); // mov rsi, rbp
    let next = a.here();
    a.put(&[0x48, 0x85, 0xF6]); // test rsi, rsi
    let none = a.forward(0x74); // jz
    a.put(&[0x48, 0x8B, 0x46, 0x08]); // mov rax, [rsi + 8]
                                      // What called the first function of a thread is no function, and above it there may be nothing.
    a.put(&[0x48, 0x89, 0xC2]); // mov rdx, rax
    a.put(&[0x48, 0x81, 0xEA]).word(functions.0); // sub rdx, the start of the functions
    a.put(&[0x48, 0x81, 0xFA]).word(functions.1 - functions.0); // cmp rdx, their length
    let outside = a.forward(0x73); // jae
    a.put(&[0x48, 0x89, 0x44, 0xCF, 0x18]); // mov [rdi + 8 * rcx + 24], rax
    a.put(&[0xFF, 0xC1]); // inc ecx
    a.put(&[0x81, 0xF9]).word(u64::from(MOST)); // cmp ecx, MOST
    let deep = a.forward(0x73); // jae
    a.put(&[0x48, 0x8B, 0x16]); // mov rdx, [rsi]
    a.put(&[0x48, 0x39, 0xF2]); // cmp rdx, rsi
    a.put(&[0x48, 0x89, 0xD6]); // mov rsi, rdx
    a.back(0x77, next); // ja
    [none, outside, deep].into_iter().for_each(|from| a.land(from));
    a.put(&[0x48, 0x89, 0x4F, 0x10]); // mov [rdi + 16], rcx
    a.put(&[0x48, 0x8D, 0x7C, 0xCF, 0x18]); // lea rdi, [rdi + 8 * rcx + 24]
    a.put(&[0x48, 0x89, 0x3C, 0x25]).word(NEXT); // mov [NEXT], rdi
    a.put(&[0x31, 0xC0]); // xor eax, eax
    a.put(&[0x89, 0x04, 0x25]).word(LOCK); // mov [LOCK], eax
    a.put(&[0x5F, 0x5E, 0x5A, 0x59, 0xC3]); // pop rdi; pop rsi; pop rdx; pop rcx; ret
    full
}

impl Log {
    /// Gives the program, which is at its entry point, a log.
    pub fn new(child: &Child, code: &Code) -> std::io::Result<Log> {
        let (Some(first), Some(last)) = (code.symbols.first(), code.symbols.last()) else {
            return Err(std::io::Error::other("the program has no functions"));
        };
        let mut a = Asm::default();
        let full = common(&mut a, (first.address, last.address + last.size));
        let mut jumps = Vec::new();
        for s in code.symbols {
            let Some(size) = wanted(&s.name) else { continue };
            let Some(begin) = code.bytes(s.address, PROLOGUE.len() + 4).filter(|b| b.starts_with(&PROLOGUE)) else {
                return Err(std::io::Error::other(format!("`{}` does not begin as it should", s.name)));
            };
            let mut to = Asm(Vec::new());
            to.put(&[0xE9]).word(a.here().wrapping_sub(s.address + 5)); // jmp
            jumps.push((s.address, to.0));
            a.put(&[0x50]); // push rax
            match size {
                Some(n) => a.put(&[0xB8]).word(u64::from(n)),   // mov eax, n
                None => a.put(&[0x48, 0x8B, 0x44, 0x24, 0x10]), // mov rax, [rsp + 16]
            };
            a.put(&[0x68]).word(s.address); // push
            a.jump(0xE8, PLACE); // call
            a.put(&[0x48, 0x8D, 0x64, 0x24, 0x08, 0x58]); // lea rsp, [rsp + 8]; pop rax
            a.put(begin);
            a.jump(0xE9, s.address + begin.len() as u64); // jmp
        }
        if a.0.len() as u64 > CODE {
            return Err(std::io::Error::other("the program has too many functions that allocate"));
        }
        // mmap(PLACE, .., READ | WRITE, PRIVATE | ANONYMOUS | FIXED_NOREPLACE, -1, 0)
        if child.call(9, [PLACE, END - PLACE, 3, 0x10_0022, u64::MAX, 0])? != PLACE {
            return Err(std::io::Error::other("there is no room for the log"));
        }
        child.write(child.pid, PLACE, &a.0)?;
        child.write(child.pid, NEXT, &RECORDS.to_le_bytes())?;
        child.call(10, [PLACE, CODE, 5, 0, 0, 0])?; // mprotect(.., READ | EXEC)
        for (at, jump) in jumps {
            child.write(child.pid, at, &jump)?;
        }
        Ok(Log { stacks: Stacks::new(), full, read: RECORDS })
    }

    /// Whether a program that stopped before `at` did it because of its log.
    pub fn stopped_at(&self, at: u64) -> bool {
        at == self.full
    }

    /// Reads the records that were not read yet. The thread `tid` is stopped; others may write meanwhile.
    pub fn take(&mut self, tid: i32, code: &Code) {
        let mut next = [0; 8];
        read(tid, NEXT, &mut next);
        let next = u64::from_le_bytes(next);
        if !(self.read..=END).contains(&next) {
            return;
        }
        let mut bytes = vec![0; (next - self.read) as usize];
        if read(tid, self.read, &mut bytes) < bytes.len() {
            return;
        }
        self.read = next;
        let words: Vec<u64> = bytes.as_chunks::<8>().0.iter().map(|b| u64::from_le_bytes(*b)).collect();
        let mut rest = &words[..];
        while let [size, at, n, more @ ..] = rest {
            let Some((callers, others)) = more.split_at_checked(*n as usize) else { return };
            rest = others;
            let frame = |pc: u64| code.function(pc).map_or(Frame::Runtime, Frame::Function);
            // One of these functions calls another for what it cannot do itself.
            if callers.first().and_then(|c| code.function(c - 1)).is_some_and(|i| wanted(&code.symbols[i].name).is_some()) {
                continue;
            }
            let mut stack = vec![frame(*at)];
            stack.extend(callers.iter().map(|c| frame(c - 1)));
            if *n == u64::from(MOST) {
                stack.push(Frame::Deeper);
            }
            let w = self.stacks.entry(stack).or_default();
            w.times += 1;
            w.bytes = w.bytes.saturating_add(*size);
        }
    }

    /// Makes room again, for a program whose thread `tid` stopped because there was none. The others may run: that one has the lock.
    pub fn empty(&mut self, child: &Child, tid: i32) -> std::io::Result<()> {
        self.read = RECORDS;
        child.write(tid, NEXT, &RECORDS.to_le_bytes())
    }
}
