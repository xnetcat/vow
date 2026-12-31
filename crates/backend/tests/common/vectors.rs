//! What the tests of vector loops share: the elements of arrays, and running programs in every
//! way in which their loops can run.

use super::*;
use vow_backend::Vectors;

/// What an array is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Elem {
    U8,
    I8,
    U16,
    I16,
    U32,
    I32,
    I64,
    F32,
    F64,
}

impl Elem {
    pub fn bytes(self) -> i64 {
        match self {
            Elem::U8 | Elem::I8 => 1,
            Elem::U16 | Elem::I16 => 2,
            Elem::U32 | Elem::I32 | Elem::F32 => 4,
            Elem::I64 | Elem::F64 => 8,
        }
    }

    pub fn float(self) -> bool {
        matches!(self, Elem::F32 | Elem::F64)
    }

    pub fn load(self) -> PrimOp {
        match self {
            Elem::U8 => PrimOp::Load8,
            Elem::I8 => PrimOp::Load8S,
            Elem::U16 => PrimOp::Load16U,
            Elem::I16 => PrimOp::Load16,
            Elem::U32 => PrimOp::Load32U,
            Elem::I32 => PrimOp::Load32,
            Elem::I64 => PrimOp::Load64,
            Elem::F32 => PrimOp::FLoad32,
            Elem::F64 => PrimOp::FLoad,
        }
    }

    pub fn store(self) -> PrimOp {
        match self {
            Elem::U8 | Elem::I8 => PrimOp::Store8,
            Elem::U16 | Elem::I16 => PrimOp::Store16,
            Elem::U32 | Elem::I32 => PrimOp::Store32,
            Elem::I64 => PrimOp::Store64,
            Elem::F32 => PrimOp::FStore32,
            Elem::F64 => PrimOp::FStore,
        }
    }
}

/// For x86-64, the native target with vector loops, also on a host that cannot run it: which programs have
/// such loops can be seen everywhere.
pub fn native(p: &Program, vectors: Vectors) -> Vec<u8> {
    let target =
        if matches!(host(), Target::X86_64Macos | Target::X86_64Windows | Target::X86_64FreeBsd) { host() } else { Target::X86_64Linux };
    vow_backend::emit_native(p, &Options { vectors, ..Options::default() }, target).expect("emit")
}

/// The same for ARM64, where all processors have the same vectors.
pub fn neon(p: &Program, vectors: Vectors) -> Vec<u8> {
    vow_backend::emit_native(p, &Options { vectors, ..Options::default() }, Target::Arm64Linux).expect("emit ELF")
}

/// The program as it runs on a processor without AVX2. `None` if it does not ask for it, and on macOS, where a changed
/// file does not fit its signature.
pub fn without_avx2(elf: &[u8]) -> Option<Vec<u8>> {
    // shr ebx, 5 ; and ebx, 1
    let detect = [0xC1, 0xEB, 5, 0x83, 0xE3, 1];
    if host() == Target::X86_64Macos {
        return None;
    }
    let at = elf.windows(6).position(|w| w == detect)?;
    let mut elf = elf.to_vec();
    elf[at + 5] = 0;
    Some(elf)
}

/// Whether this processor runs programs for AVX2 alone.
pub fn has_avx2() -> bool {
    #[cfg(target_arch = "x86_64")]
    return std::arch::is_x86_feature_detected!("avx2");
    #[cfg(not(target_arch = "x86_64"))]
    false
}

/// Whether libraries for x86-64 run here.
fn runs_x86() -> bool {
    host() == Target::X86_64Linux
}

/// Runs all programs in all ways. Returns how many have vector loops.
pub fn compare(programs: &[(String, Program)]) -> usize {
    compare_in(programs, false)
}

/// The same, and also runs what has no vector instructions, or would have none without `vectors`.
pub fn compare_all(programs: &[(String, Program)]) -> usize {
    compare_in(programs, true)
}

fn compare_in(programs: &[(String, Program)], all: bool) -> usize {
    type Job = (usize, &'static str, Vec<u8>);
    let wants: Vec<Outcome> = parallel(programs, |(name, p)| {
        vow_backend::validate(p).unwrap_or_else(|e| panic!("{}: invalid: {}", name, e));
        let run = interp_session(p, &[("main", vec![])], None).unwrap_or_else(|e| panic!("{}: interpret: {}", name, e));
        Outcome { output: run.output, exit: run.exits[0] }
    });
    let numbered: Vec<usize> = (0..programs.len()).collect();
    let vectors = AtomicU64::new(0);
    // Each as a library in one of the ways. The code for x86-64 is made everywhere: `segment` in `x86opt.rs` looks at each
    // access to the memory.
    parallel(&numbered, |k| {
        let (name, p) = &programs[*k];
        let ways = [Vectors::Auto, Vectors::Base, if has_avx2() || !runs_x86() { Vectors::Avx2 } else { Vectors::Auto }];
        let options = Options { vectors: ways[k % 3], ..Options::default() };
        let mut library = library::emit(p, options.clone(), Target::X86_64Linux);
        if !runs_x86() {
            // On Windows there are no libraries yet.
            if matches!(host(), Target::X86_64Macos | Target::X86_64Windows | Target::Arm64Windows | Target::X86_64FreeBsd) || k % 16 != 7 {
                return;
            }
            library = library::emit(p, options.clone(), host());
        }
        let Some(library) = library else { return };
        let what = format!("{name} (a library, {:?})", options.vectors);
        let (output, status) = library::run(&library).unwrap_or_else(|e| panic!("{what}: {e}"));
        assert!(output == wants[*k].output, "{what}: {}", first_difference(&output, &wants[*k].output));
        assert_eq!(status, wants[*k].exit.status(), "{what}: status");
    });
    let jobs: Vec<Vec<Job>> = parallel(&numbered, |k| {
        let p = &programs[*k].1;
        let auto = native(p, Vectors::Auto);
        let off = native(p, Vectors::Off);
        let same = auto == off;
        if !same {
            vectors.fetch_add(1, Ordering::Relaxed);
        }
        if host().arm64() {
            let emit = |vectors| vow_backend::emit_native(p, &Options { vectors, ..Options::default() }, host()).expect("emit");
            let none = emit(Vectors::Off);
            let ways = [("ARM64", emit(Vectors::Auto)), ("ARM64, general registers", emit(Vectors::Words))];
            let mut jobs: Vec<Job> = ways.into_iter().filter(|w| w.1 != none).map(|(how, exe)| (*k, how, exe)).collect();
            if all {
                jobs.push((*k, "ARM64, without vectors", none));
            }
            return jobs;
        }
        let mut jobs = if all { vec![(*k, "without vectors", off)] } else { Vec::new() };
        if same {
            return jobs;
        }
        jobs.push((*k, "SSE2 only", native(p, Vectors::Base)));
        if has_avx2() {
            jobs.push((*k, "AVX2 only", native(p, Vectors::Avx2)));
        }
        jobs.extend(without_avx2(&auto).map(|elf| (*k, "AVX2 absent", elf)));
        jobs.push((*k, "AVX2", auto));
        jobs
    });
    let jobs: Vec<Job> = jobs.into_iter().flatten().collect();
    parallel(&jobs, |(k, how, elf)| {
        let (name, want) = (&programs[*k].0, &wants[*k]);
        let (output, status) = run_elf_bounded(elf).unwrap_or_else(|e| panic!("{} ({}): {}", name, how, e));
        assert!(output == want.output, "{} ({}): {}", name, how, first_difference(&output, &want.output));
        assert_eq!(status, want.exit.status(), "{} ({}): exit status", name, how);
    });
    wasm(programs, &wants, Vectors::Auto, all);
    if all {
        wasm(programs, &wants, Vectors::Off, true);
    }
    vectors.into_inner() as usize
}

/// Runs the modules with `vectors`: all of them, or those for which that makes a difference.
pub fn wasm(programs: &[(String, Program)], wants: &[Outcome], vectors: Vectors, all: bool) {
    let modules = parallel(programs, |(name, p)| {
        let emit = |vectors| {
            let options = Options { vectors, ..Options::default() };
            vow_backend::emit_wasm(p, &options).unwrap_or_else(|e| panic!("{}: emit Wasm: {}", name, e))
        };
        let module = emit(vectors);
        let has = module != emit(Vectors::Off);
        (all || has).then_some((module, has))
    });
    let some: Vec<usize> = (0..programs.len()).filter(|k| modules[*k].is_some()).collect();
    let have = modules.iter().flatten().filter(|m| m.1).count();
    let jobs: Vec<(Vec<u8>, Vec<Call>)> = some.iter().filter_map(|k| Some((modules[*k].clone()?.0, vec![("main", vec![])]))).collect();
    if jobs.is_empty() {
        return;
    }
    on_the_race_machine(programs, wants, &some, have);
    parallel(&engines(), |engine| {
        for (k, run) in some.iter().zip(run_wasm_sessions_in(engine, &jobs)) {
            let (name, want) = (&programs[*k].0, &wants[*k]);
            let (_, s) = run.unwrap_or_else(|e| panic!("{} ({}): {}", name, engine, e));
            assert!(s.output == want.output, "{} ({}): {}", name, engine, first_difference(&s.output, &want.output));
            assert_eq!(s.exits[0], want.exit, "{} ({}): exit", name, engine);
        }
    });
}

pub fn first_difference(got: &[u8], want: &[u8]) -> String {
    let at = got.iter().zip(want).position(|(a, b)| a != b).unwrap_or(got.len().min(want.len()));
    let show = |b: &[u8]| String::from_utf8_lossy(&b[at.saturating_sub(30)..b.len().min(at + 30)]).into_owned();
    format!("output of {} and {} bytes, different at {}: {:?} and {:?}", got.len(), want.len(), at, show(got), show(want))
}

/// The same as modules with threads on the machine that finds races, which has its own idea of what each vector instruction
/// does and to which bytes. These programs have one thread; for more there is `par.rs`.
fn on_the_race_machine(programs: &[(String, Program)], wants: &[Outcome], some: &[usize], have: usize) {
    let ran = parallel(some, |k| {
        let (name, mut p) = (&programs[*k].0, programs[*k].1.clone());
        // An operation that only a program with threads has, where it does nothing.
        let main = p.main.0 as usize;
        let f = &mut p.funcs[main];
        f.locals.push(Ty::Unit);
        let body = std::mem::replace(&mut f.body, Expr::Unit);
        f.body = Expr::Let {
            local: LocalId(f.locals.len() as u32 - 1),
            val: Box::new(if_(Expr::Bool(false), prim(PrimOp::Lock, vec![int(8)]), Expr::Unit, Ty::Unit)),
            body: Box::new(body),
        };
        let module = race::Module::new(
            &vow_backend::emit_wasm(&p, &Options { threads: true, ..Options::default() })
                .unwrap_or_else(|e| panic!("{name}: emit Wasm: {e}")),
        );
        let mut m = race::Machine::new(&module, race::Host { pages: 1024, steps: 1 << 32, ..race::Host::default() });
        let end = m.main();
        assert!(m.output == wants[*k].output, "{name} (race machine): {end:?}, {}", first_difference(&m.output, &wants[*k].output));
        let want = match wants[*k].exit {
            Exit::Return(n) => race::End::Returned(n),
            Exit::Abort(n) => race::End::Abort(n),
        };
        assert_eq!(end, want, "{name} (race machine)");
        !m.vectors.is_empty()
    });
    // A loop may be there for more turns than it ever makes, in a few programs in every one.
    assert!(have < 20 || ran.iter().any(|yes| *yes), "none of {have} programs with vectors used them");
}
