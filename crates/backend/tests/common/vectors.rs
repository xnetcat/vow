//! What the tests of vector loops share: the elements of arrays, and running programs in every
//! way in which their loops can run.

use super::*;
use vow_backend::Vectors;

/// What an array is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Elem {
    U8,
    I16,
    I32,
    I64,
    F32,
    F64,
}

impl Elem {
    pub fn bytes(self) -> i64 {
        match self {
            Elem::U8 => 1,
            Elem::I16 => 2,
            Elem::I32 | Elem::F32 => 4,
            Elem::I64 | Elem::F64 => 8,
        }
    }

    pub fn float(self) -> bool {
        matches!(self, Elem::F32 | Elem::F64)
    }

    pub fn load(self) -> PrimOp {
        match self {
            Elem::U8 => PrimOp::Load8,
            Elem::I16 => PrimOp::Load16,
            Elem::I32 => PrimOp::Load32,
            Elem::I64 => PrimOp::Load64,
            Elem::F32 => PrimOp::FLoad32,
            Elem::F64 => PrimOp::FLoad,
        }
    }

    pub fn store(self) -> PrimOp {
        match self {
            Elem::U8 => PrimOp::Store8,
            Elem::I16 => PrimOp::Store16,
            Elem::I32 => PrimOp::Store32,
            Elem::I64 => PrimOp::Store64,
            Elem::F32 => PrimOp::FStore32,
            Elem::F64 => PrimOp::FStore,
        }
    }
}

/// For x86-64, the native target with vector loops, also on a host that cannot run it: which programs have
/// such loops can be seen everywhere.
pub fn native(p: &Program, vectors: Vectors) -> Vec<u8> {
    vow_backend::emit_elf_x86_64(p, &Options { vectors, ..Options::default() }).expect("emit ELF")
}

/// The program as it runs on a processor without AVX2. `None` if it does not ask for it.
pub fn without_avx2(elf: &[u8]) -> Option<Vec<u8>> {
    // shr ebx, 5 ; and ebx, 1
    let detect = [0xC1, 0xEB, 5, 0x83, 0xE3, 1];
    let at = elf.windows(6).position(|w| w == detect)?;
    let mut elf = elf.to_vec();
    elf[at + 5] = 0;
    Some(elf)
}

/// Runs all programs in all ways. Returns how many have vector loops.
pub fn compare(programs: &[(String, Program)]) -> usize {
    type Job = (usize, &'static str, Vec<u8>);
    let wants: Vec<Outcome> = parallel(programs, |(name, p)| {
        vow_backend::validate(p).unwrap_or_else(|e| panic!("{}: invalid: {}", name, e));
        let run = interp_session(p, &[("main", vec![])], None).unwrap_or_else(|e| panic!("{}: interpret: {}", name, e));
        Outcome { output: run.output, exit: run.exits[0] }
    });
    let numbered: Vec<usize> = (0..programs.len()).collect();
    let jobs: Vec<Vec<Job>> = parallel(&numbered, |k| {
        let p = &programs[*k].1;
        let auto = native(p, Vectors::Auto);
        if auto == native(p, Vectors::Off) {
            return Vec::new();
        }
        if host().arm64() {
            // The same loops as scalar code.
            return vec![(*k, "ARM64", emit_executable(p).expect("emit"))];
        }
        let mut jobs = vec![(*k, "SSE2 only", native(p, Vectors::Base))];
        jobs.extend(without_avx2(&auto).map(|elf| (*k, "AVX2 absent", elf)));
        jobs.push((*k, "AVX2", auto));
        jobs
    });
    let vectors = jobs.iter().filter(|j| !j.is_empty()).count();
    let jobs: Vec<Job> = jobs.into_iter().flatten().collect();
    parallel(&jobs, |(k, how, elf)| {
        let (name, want) = (&programs[*k].0, &wants[*k]);
        let (output, status) = run_elf_bounded(elf).unwrap_or_else(|e| panic!("{} ({}): {}", name, how, e));
        assert!(output == want.output, "{} ({}): {}", name, how, first_difference(&output, &want.output));
        assert_eq!(status, want.exit.status(), "{} ({}): exit status", name, how);
    });
    wasm(programs, &wants);
    vectors
}

/// Runs the modules that have vector loops.
pub fn wasm(programs: &[(String, Program)], wants: &[Outcome]) {
    let modules = parallel(programs, |(name, p)| {
        let emit = |vectors| {
            let options = Options { vectors, ..Options::default() };
            vow_backend::emit_wasm(p, &options).unwrap_or_else(|e| panic!("{}: emit Wasm: {}", name, e))
        };
        let auto = emit(Vectors::Auto);
        (auto != emit(Vectors::Off)).then_some(auto)
    });
    let some: Vec<usize> = (0..programs.len()).filter(|k| modules[*k].is_some()).collect();
    let jobs: Vec<(Vec<u8>, Vec<Call>)> = some.iter().filter_map(|k| Some((modules[*k].clone()?, vec![("main", vec![])]))).collect();
    if jobs.is_empty() {
        return;
    }
    on_the_race_machine(programs, wants, &some);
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
fn on_the_race_machine(programs: &[(String, Program)], wants: &[Outcome], some: &[usize]) {
    let ran = parallel(some, |k| {
        let (name, mut p) = (&programs[*k].0, programs[*k].1.clone());
        // An operation that only a program with threads has, where it does nothing.
        let main = p.main.0 as usize;
        let f = &mut p.funcs[main];
        f.locals.push(Ty::Unit);
        let body = std::mem::replace(&mut f.body, Expr::Unit);
        f.body = Expr::Let { local: LocalId(f.locals.len() as u32 - 1), val: Box::new(if_(Expr::Bool(false), prim(PrimOp::Lock, vec![int(8)]), Expr::Unit, Ty::Unit)), body: Box::new(body) };
        let module = race::Module::new(&vow_backend::emit_wasm(&p, &Options { threads: true, ..Options::default() }).unwrap_or_else(|e| panic!("{name}: emit Wasm: {e}")));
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
    // A loop may be there for more turns than it ever makes.
    assert!(ran.iter().any(|yes| *yes), "none of {} programs with vectors used them", ran.len());
}
