//! `vow bench`: every `bench "name" { .. }` of the given files (std/bench.vow), and with `-- CMD` whole programs.
//!
//! The program of a `bench` answers requests, a line with a number of rounds each, that it reads from file 3, on file 4, with the time
//! they took. It is started several times, because where the memory of a process lies and which processor it gets can change
//! its speed more than all noise within it. Each time it first runs without being measured, then for 20 samples of at least 2 ms.
//! There are more processes until the median is known well enough (`stats.rs`) or the time is up.
//!
//! `--save DIR` keeps the executables, and `--against DIR` runs them again, in turns with the new ones: a sample of one, a sample of
//! the other. Times of another day would say more about the machine than about the program.

mod stats;

use std::io::{BufRead, BufReader, IsTerminal, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use vow_core::{Decl, Diag};
use vow_lsp::json::{self, Json, Value};

use self::stats::{Change, Samples, Verdict};
use super::test::{alone, capture, package_files, scratch, spawn_alone, verdict, FAIL, PASS};
use super::Failure;
use crate::host::{self, Numbers, Program, Watch};
use crate::measure::{self, Counter};
use crate::say::{visible_name, Printer};
use crate::{build_test, check_loaded, load, new_checker, render, Checked, Target, FIRST_USER_FILE, NO_HOST};

/// The least time of a sample, so that a look at the clock is nothing beside it.
const SAMPLE: Duration = Duration::from_millis(2);
const SAMPLES: usize = 20;
/// Fewer when a round is slow, but not less.
const LEAST_SAMPLES: usize = 3;
const WARM_UP: Duration = Duration::from_millis(20);
const LEAST_PROCESSES: usize = 5;
/// So many when the comparison is open after fewer: then one that something else held up cannot leave it open (see `stats::compare`).
const ONE_MAY_DIFFER: usize = 8;
/// How often a whole program runs at least.
const LEAST_RUNS: usize = 10;
/// The longest that a program may take for one answer.
const ANSWER: Duration = Duration::from_secs(120);
/// The version of what `--json` prints and `--save` writes.
const FORMAT: i64 = 1;

struct Args {
    files: Vec<String>,
    /// The programs after `--`.
    commands: Vec<Vec<String>>,
    json: bool,
    filter: Option<String>,
    exact: bool,
    /// How exact the median is to be, as a part of it.
    within: f64,
    /// The time for each.
    seconds: f64,
    /// Directories.
    save: Option<PathBuf>,
    against: Option<PathBuf>,
    no_cache: bool,
    no_recheck: bool,
    no_opt: bool,
}

fn parse(argv: &[String]) -> Result<Args, Failure> {
    let mut a = Args {
        files: Vec::new(),
        commands: Vec::new(),
        json: false,
        filter: None,
        exact: false,
        within: 0.01,
        seconds: 3.0,
        save: None,
        against: None,
        no_cache: false,
        no_recheck: false,
        no_opt: false,
    };
    let (options, programs) = argv.split_at(argv.iter().position(|a| a == "--").unwrap_or(argv.len()));
    if let [_, programs @ ..] = programs {
        a.commands = programs.split(|a| a == "--").map(<[String]>::to_vec).collect();
        if a.commands.iter().any(Vec::is_empty) {
            return Err(Failure::Usage("a program is missing after `--`".into()));
        }
    }
    let mut it = options.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().cloned().ok_or_else(|| Failure::Usage(format!("{arg} needs a value")));
        let number = |v: String, min: f64, max: f64| {
            let bad = || Failure::Usage(format!("{arg} needs a number from {min} to {max}, not `{v}`"));
            v.parse::<f64>().ok().filter(|n| (min..=max).contains(n)).ok_or_else(bad)
        };
        match arg.as_str() {
            "--json" => a.json = true,
            "--no-cache" => a.no_cache = true,
            "--no-recheck" => a.no_recheck = true,
            "--no-opt" => a.no_opt = true,
            "--filter" => a.filter = Some(value()?),
            "--exact" => a.exact = true,
            "--within" => a.within = number(value()?, 0.01, 100.0)? / 100.0,
            "--seconds" => a.seconds = number(value()?, 0.01, 86_400.0)?,
            "--save" => a.save = Some(value()?.into()),
            "--against" => a.against = Some(value()?.into()),
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            s => a.files.push(s.to_string()),
        }
    }
    if a.exact && a.filter.is_none() {
        return Err(Failure::Usage(super::test::EXACT_ALONE.into()));
    }
    if !a.commands.is_empty() && !a.files.is_empty() {
        return Err(Failure::Usage("either files with `bench` blocks, or programs after `--`".into()));
    }
    if !a.commands.is_empty() && (a.save.is_some() || a.against.is_some()) {
        return Err(Failure::Usage("--save and --against are for `bench` blocks; programs are compared by `-- OLD -- NEW`".into()));
    }
    Ok(a)
}

/// The samples of a program, and the instructions of a round for each.
#[derive(Default)]
struct Taken {
    samples: Samples,
    counts: Vec<f64>,
}

impl Taken {
    fn instructions(&self) -> Option<f64> {
        middle(self.counts.clone())
    }
}

/// What was found out about one of them.
#[derive(Default)]
struct Row {
    /// The file of a `bench` block.
    file: Option<String>,
    name: String,
    /// Why there is no measurement.
    failure: Option<String>,
    now: Taken,
    /// Of whole programs: the time of all processors in nanoseconds, and the most memory in bytes.
    cpu: Option<f64>,
    memory: Option<f64>,
    /// The program of `--against`, whose samples belong to those of `now` one by one.
    before: Option<Taken>,
    change: Option<Change>,
    /// What to say about it.
    notes: Vec<String>,
}

impl Row {
    fn median(&self) -> f64 {
        stats::median(&self.now.samples)
    }

    /// Half of what the median could be off, as a part of it.
    fn within(&self) -> f64 {
        let (low, high) = stats::interval(&self.now.samples);
        (high - low) / 2.0 / self.median()
    }

    fn compared(&self) -> Option<Change> {
        self.before.as_ref().map(|b| stats::compare(&stats::ratios(&self.now.samples, &b.samples)))
    }

    /// Whether there are enough samples: for a comparison it is the difference that counts.
    fn known(&self, args: &Args) -> bool {
        match self.compared() {
            Some(c) => (c.high - c.low) / 2.0 <= args.within,
            None => self.median() > 0.0 && self.within() <= args.within,
        }
    }
}

/// A process that answers requests.
struct Process<'a> {
    child: Child,
    to: Option<std::io::PipeWriter>,
    replies: Receiver<String>,
    /// What it writes to its standard error, as why it ended.
    said: Option<JoinHandle<String>>,
    watch: &'a Watch,
}

impl<'a> Process<'a> {
    fn start(program: &Program, watch: &'a Watch) -> std::io::Result<Process<'a>> {
        let alone = alone();
        let (requests, to) = std::io::pipe()?;
        let (from, answers) = std::io::pipe()?;
        let mut command = program.command();
        command.stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::piped());
        host::ends_with_us(&mut command);
        let given = host::give(&mut command, requests, answers);
        let mut child = spawn_alone(&mut command)?;
        drop(alone);
        drop(command);
        watch.started(&child);
        let said = child.stderr.take().map(|s| std::thread::spawn(move || capture(s)));
        given.arrive(&mut child)?;
        let (say, replies) = channel();
        std::thread::spawn(move || {
            for line in BufReader::new(from).lines().map_while(Result::ok) {
                if say.send(line).is_err() {
                    break;
                }
            }
        });
        Ok(Process { child, to: Some(to), replies, said, watch })
    }

    /// The next line, or why there is none.
    fn line(&mut self) -> Result<String, String> {
        match self.replies.recv_timeout(ANSWER) {
            Ok(line) => Ok(line),
            Err(RecvTimeoutError::Timeout) => Err(format!("no answer in {} s", ANSWER.as_secs())),
            Err(RecvTimeoutError::Disconnected) => {
                self.to = None;
                let status = self.child.wait().map_err(|e| format!("cannot be waited for: {e}"))?;
                let (code, signal) = host::ended(status);
                let said = self.said.take().and_then(|s| s.join().ok()).unwrap_or_default();
                Err(match verdict(code, signal, &said) {
                    None => NOTHING.into(),
                    Some(why) => why,
                })
            }
        }
    }

    /// The nanoseconds that `rounds` rounds take, of which the first has the number `from`. What they use up is made for so many at a
    /// time as `batch` says.
    fn time(&mut self, rounds: u64, from: u64, batch: u64) -> Result<f64, String> {
        if let Some(to) = &mut self.to {
            // An error means that the process has ended, which the missing answer tells.
            let _ = to.write_all(format!("{rounds} {from} {batch}\n").as_bytes());
        }
        let line = self.line()?;
        line.parse::<u64>().map(|n| n as f64).map_err(|_| TWO.into())
    }

    /// Lets the program do what stands after the measurement, which must not be another one.
    fn finish(&mut self) -> Result<(), String> {
        self.to = None;
        match self.line() {
            Ok(_) => Err(TWO.into()),
            Err(e) if e == NOTHING => Ok(()),
            Err(e) => Err(format!("after the measurement: {e}")),
        }
    }
}

const NOTHING: &str = "it measures nothing: a block that does not call `bench.each` or `bench.fresh` has to be run as a whole";
const TWO: &str = "it measures two things: a block calls `bench.each` or `bench.fresh` once, and not from within another measurement";

impl Drop for Process<'_> {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
        self.watch.ended(&self.child);
    }
}

/// How a program is measured, which its first process finds out.
#[derive(Clone, Copy)]
struct Plan {
    rounds: u64,
    samples: usize,
}

/// The least time between two looks at the clock where the values for the rounds are made in between.
const BATCH: f64 = 4_000.0;
const MOST_AT_ONCE: f64 = 1024.0;

/// A process that is being measured.
struct Running<'a> {
    process: Process<'a>,
    counter: Option<Counter>,
    /// The number of the next round.
    from: u64,
    batch: u64,
    /// The instructions of an answer without a round.
    asking: f64,
}

impl<'a> Running<'a> {
    fn start(program: &Program, watch: &'a Watch) -> Result<Running<'a>, String> {
        let mut process = Process::start(program, watch).map_err(|e| format!("cannot be started: {e}"))?;
        let counter = Counter::new(Some(process.child.id()));
        // What is prepared for each round would be in the count.
        let countable = process.line()? == "e";
        let counter = counter.filter(|_| countable);
        Ok(Running { process, counter, from: 1, batch: 1, asking: f64::MAX })
    }

    /// The time of so many rounds, and their instructions.
    fn time(&mut self, rounds: u64) -> Result<(f64, Option<f64>), String> {
        let before = self.counter.as_ref().and_then(Counter::read);
        let took = self.process.time(rounds, self.from, self.batch)?;
        let after = self.counter.as_ref().and_then(Counter::read);
        self.from += rounds;
        Ok((took, before.zip(after).and_then(|(a, b)| Some(b.since(a)? as f64))))
    }

    /// As many rounds as a sample needs, and as many samples as fit into `left`.
    fn plan(&mut self, left: Duration) -> Result<Plan, String> {
        let mut rounds = 1u64;
        loop {
            // The first ones may be slow, and large.
            self.batch = (rounds / 4).clamp(1, MOST_AT_ONCE as u64);
            let mut took = self.time(rounds)?.0;
            // Something else may have had the processor for a while.
            for _ in 0..2 {
                if took >= SAMPLE.as_nanos() as f64 / 2.0 && took < 1e9 {
                    took = took.min(self.time(rounds)?.0);
                }
            }
            if took >= SAMPLE.as_nanos() as f64 / 2.0 || rounds >= 1 << 40 {
                let one = took.max(1.0) / rounds as f64;
                let rounds = ((SAMPLE.as_nanos() as f64 / one).ceil() as u64).clamp(1, 1 << 41);
                let fit = left.as_nanos() as f64 / LEAST_PROCESSES as f64 / (one * rounds as f64);
                return Ok(Plan { rounds, samples: (fit as usize).clamp(LEAST_SAMPLES, SAMPLES) });
            }
            rounds *= 2;
        }
    }

    fn warm_up(&mut self, plan: Plan) -> Result<(), String> {
        let one = SAMPLE.as_nanos() as f64 / plan.rounds as f64;
        self.batch = (BATCH / one).ceil().clamp(1.0, MOST_AT_ONCE) as u64;
        let begun = Instant::now();
        while begun.elapsed() < WARM_UP {
            self.time(plan.rounds)?;
        }
        for _ in 0..3 {
            self.asking = self.asking.min(self.time(0)?.1.unwrap_or(f64::MAX));
        }
        Ok(())
    }
}

/// Runs one process of each program, in turns, and adds the samples to `taken`. No sample begins after `end`, but for the
/// first few. An error is one of the program with the number.
fn processes(
    programs: &[&Program],
    plans: &mut Vec<Plan>,
    taken: &mut [&mut Taken],
    watch: &Watch,
    end: Instant,
) -> Result<(), (usize, String)> {
    let mut running = Vec::new();
    for (i, program) in programs.iter().enumerate() {
        running.push(Running::start(program, watch).map_err(|e| (i, e))?);
    }
    if plans.len() != programs.len() {
        plans.clear();
        for (i, r) in running.iter_mut().enumerate() {
            let left = end.saturating_duration_since(Instant::now()) / programs.len() as u32;
            plans.push(r.plan(left).map_err(|e| (i, e))?);
        }
        let most = plans.iter().map(|p| p.rounds).max().unwrap_or(1);
        // The same for both, unless one takes far longer.
        if plans.iter().all(|p| p.rounds >= most / 8) {
            plans.iter_mut().for_each(|p| p.rounds = most);
        }
    }
    for (i, r) in running.iter_mut().enumerate() {
        r.warm_up(plans[i]).map_err(|e| (i, e))?;
    }
    let samples = plans.iter().map(|p| p.samples).min().unwrap_or(LEAST_SAMPLES);
    let mut got = vec![Vec::new(); programs.len()];
    for k in 0..samples {
        if k >= LEAST_SAMPLES && Instant::now() >= end {
            break;
        }
        // Who comes first changes.
        for j in 0..running.len() {
            let i = (j + k) % running.len();
            let (took, count) = running[i].time(plans[i].rounds).map_err(|e| (i, e))?;
            got[i].push(took / plans[i].rounds as f64);
            taken[i].counts.extend(count.map(|n| ((n - running[i].asking) / plans[i].rounds as f64).max(0.0)));
        }
    }
    for (i, r) in running.iter_mut().enumerate() {
        r.process.finish().map_err(|e| (i, e))?;
    }
    for (t, g) in taken.iter_mut().zip(got) {
        t.samples.push(g);
    }
    Ok(())
}

fn middle(mut values: Vec<f64>) -> Option<f64> {
    values.sort_by(f64::total_cmp);
    (!values.is_empty()).then(|| stats::quantile(&values, 0.5))
}

/// Measures `program`, and `old` in turns with it.
fn measure(program: &Program, mut old: Option<&Program>, mut row: Row, args: &Args, watch: &Watch) -> Row {
    let end = Instant::now() + Duration::from_secs_f64(args.seconds);
    let mut plans = Vec::new();
    row.before = old.map(|_| Taken::default());
    // A comparison needs so many, however long they take.
    let least = if old.is_some() { LEAST_PROCESSES } else { 1 };
    let open = |row: &Row| row.now.samples.len() < ONE_MAY_DIFFER && row.compared().is_some_and(|c| c.verdict == Verdict::Unclear);
    while row.now.samples.len() < least
        || (Instant::now() < end && !(row.now.samples.len() >= LEAST_PROCESSES && row.known(args)))
        || open(&row)
    {
        let programs: Vec<&Program> = std::iter::once(program).chain(old).collect();
        let mut taken: Vec<&mut Taken> = std::iter::once(&mut row.now).chain(&mut row.before).collect();
        match processes(&programs, &mut plans, &mut taken, watch, end) {
            Ok(()) => {}
            Err((0, e)) => {
                row.failure = Some(e);
                return row;
            }
            Err((_, e)) => {
                row.notes.push(format!("not compared, because of the saved program: {e}"));
                (old, row.before) = (None, None);
            }
        }
    }
    row.change = row.compared();
    row
}

const COSTS_NOTHING: &str = "this costs no more than the loop around it: the work was done once for all rounds, or not at all, or is too \
                             little to see; let it use the number of the round";
/// A round that takes longer, in nanoseconds, is not compared with [`EMPTY`].
const SHORT: f64 = 20.0;
const EMPTY: &str = "import \"std/bench.vow\";\nbench \"empty\" { 0 }\n";

fn build_empty(target: Target, options: &vow_backend::Options, args: &Args, dir: &Path) -> Result<Program, Failure> {
    let fail = |why: String| Failure::Io(format!("cannot measure an empty round: {why}"));
    let loaded = load::load("empty.vow", Some(EMPTY.into()), FIRST_USER_FILE).map_err(|e| fail(e.to_string()))?;
    let checked = check_loaded(new_checker(args.no_cache, !args.no_recheck), &loaded);
    let bytes = build_test(&checked, target, &format!("{}empty\"", vow_syntax::BENCH), (PASS, FAIL), options);
    let bytes = bytes.map_err(|ds| fail(ds.first().map_or(String::new(), |d| d.message.clone())))?;
    let exe = dir.join("empty");
    crate::files::write_file(&exe, &bytes, 0o700).map_err(|e| fail(e.to_string()))?;
    Ok(Program { exe, which: None })
}

/// Whether a round of `program` costs no more than one of `empty`. They run in turns, because how long the loop takes depends on the
/// processor. Where instructions are counted these decide. Of the times it is the shortest: whatever else the machine does makes
/// them longer. A process whose processor shares its core with another busy one takes twice as long from its beginning to its end,
/// and all of `program` may be such: so where only the times say that it costs a little, there are more of both.
fn is_empty(program: &Program, empty: &Program, watch: &Watch) -> Result<bool, String> {
    let (mut ours, mut theirs) = (Taken::default(), Taken::default());
    let mut plans = Vec::new();
    for _ in 0..4 {
        let end = Instant::now() + Duration::from_millis(500);
        for _ in 0..LEAST_PROCESSES {
            processes(&[program, empty], &mut plans, &mut [&mut ours, &mut theirs], watch, end).map_err(|(_, e)| e)?;
        }
        let least = |t: &Taken| stats::sorted(&t.samples).first().copied().unwrap_or(f64::MAX);
        if let Some(sure) = costs_nothing([&ours, &theirs].map(Taken::instructions), [least(&ours), least(&theirs)]) {
            return Ok(sure);
        }
    }
    Ok(false)
}

/// Nothing where the times are too close to tell. One processor cycle more is about twice the time, so the limit lies between.
fn costs_nothing(instructions: [Option<f64>; 2], times: [f64; 2]) -> Option<bool> {
    match instructions {
        [Some(ours), Some(empty)] => Some(ours < empty + 0.5),
        _ if times[0] < 1.5 * times[1] => Some(true),
        _ if times[0] > 4.0 * times[1] => Some(false),
        _ => None,
    }
}

/// What a run took, and how it ended, if not with the status 0.
type Ran = std::io::Result<(measure::Took, Option<String>)>;

fn quiet(command: &[String]) -> Command {
    let mut c = Command::new(&command[0]);
    c.args(&command[1..]).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
    c
}

fn start(command: &[String], counter: Option<&Counter>) -> Ran {
    measure::run(&mut quiet(command), counter)
}

/// Runs the programs in turns with `start`, so that what happens to the machine happens to all of them.
fn programs(args: &Args, mut start: impl FnMut(&[String]) -> Ran) -> Vec<Row> {
    let row = |c: &Vec<String>| Row { name: c.join(" "), ..Row::default() };
    let mut rows: Vec<Row> = args.commands.iter().map(row).collect();
    let end = Instant::now() + Duration::from_secs_f64(args.seconds * rows.len() as f64);
    let mut cpu = vec![Vec::new(); rows.len()];
    // The first run of each reads its files from the disk and does not count.
    let least = if rows.len() > 1 { LEAST_PROCESSES } else { LEAST_SAMPLES };
    for turn in 0.. {
        let enough = || rows.iter().all(|r| r.failure.is_some() || r.known(args));
        let open = || turn <= ONE_MAY_DIFFER && among(&rows).iter().any(|(_, c)| c.verdict == Verdict::Unclear);
        if turn > least && (Instant::now() >= end || (turn > LEAST_RUNS && enough())) && !open() {
            break;
        }
        for j in 0..rows.len() {
            let i = (j + turn) % rows.len();
            if rows[i].failure.is_some() {
                continue;
            }
            match start(&args.commands[i]) {
                Err(e) => rows[i].failure = Some(format!("cannot be started: {e}")),
                Ok((_, Some(e))) => rows[i].failure = Some(e),
                Ok((took, None)) if turn > 0 => {
                    let r = &mut rows[i];
                    r.now.samples.push(vec![took.wall.as_nanos() as f64]);
                    r.now.counts.extend(took.instructions.map(|n| n as f64));
                    r.memory = r.memory.into_iter().chain(took.memory.map(|n| n as f64)).reduce(f64::max);
                    cpu[i].push((took.user + took.system).as_nanos() as f64);
                }
                Ok(_) => {}
            }
        }
    }
    for (r, cpu) in rows.iter_mut().zip(cpu) {
        r.cpu = middle(cpu);
    }
    rows
}

/// The file of `--save` that says what the others are.
const INDEX: &str = "bench.json";

/// Whether `name` is one that `--save` gives to an executable.
fn is_program(name: &str) -> bool {
    name.strip_prefix('b').is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
}

/// The executables in the directory `dir`, by file and name.
type Old = Vec<((String, String), Program)>;

fn read_old(dir: &Path, target: Target) -> Result<Old, Failure> {
    let path = dir.join(INDEX);
    let bad = |what: &str| Failure::Io(format!("{}: {what}: it is not what `vow bench --save` wrote for this system", path.display()));
    let text = std::fs::read_to_string(&path).map_err(|e| Failure::Io(format!("cannot read {}: {e}", path.display())))?;
    let doc = json::parse(&text).map_err(|e| bad(&e))?;
    if doc.get("format").as_int() != Some(FORMAT) || doc.get("target").as_str() != Some(target.name()) {
        return Err(bad("another version or system"));
    }
    let row = |v: &Value| {
        // Nothing outside of the directory is run.
        let program = v.get("program").as_str().filter(|p| is_program(p))?;
        let key = (v.get("file").as_str()?.to_string(), v.get("name").as_str()?.to_string());
        Some((key, Program { exe: std::path::absolute(dir.join(program)).ok()?, which: None }))
    };
    let rows = doc.get("benches").items().iter().filter(|v| v.get("ok").as_bool() == Some(true));
    rows.map(row).collect::<Option<Old>>().ok_or_else(|| bad("a measurement without a program"))
}

/// Makes the directory of `--save`, or empties the one that an earlier run made. Anything else is left alone.
fn new_directory(dir: &Path) -> Result<(), Failure> {
    let fail = |e: std::io::Error| Failure::Io(format!("cannot write {}: {e}", dir.display()));
    match std::fs::read_dir(dir) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => std::fs::create_dir_all(dir).map_err(fail),
        Err(e) => Err(fail(e)),
        Ok(entries) => {
            let names: Vec<_> = entries.collect::<Result<Vec<_>, _>>().map_err(fail)?.iter().map(|e| e.file_name()).collect();
            let ours = |n: &str| n == INDEX || is_program(n);
            if !names.is_empty() && !(names.iter().any(|n| n == INDEX) && names.iter().all(|n| n.to_str().is_some_and(ours))) {
                return Err(Failure::Io(format!("{} has other files in it: --save needs a directory of its own", dir.display())));
            }
            names.iter().try_for_each(|n| std::fs::remove_file(dir.join(n))).map_err(fail)
        }
    }
}

/// Bytes, as a person reads them.
fn memory(n: f64) -> String {
    if n < 1048576.0 {
        format!("{} KiB", decimal(n / 1024.0))
    } else {
        format!("{} MiB", decimal(n / 1048576.0))
    }
}

/// Three digits that mean something.
fn decimal(n: f64) -> String {
    let digits = if n >= 99.95 {
        0
    } else if n >= 9.995 {
        1
    } else {
        2
    };
    format!("{n:.digits$}")
}

fn time(ns: f64) -> String {
    let (n, unit) = match ns {
        n if n < 999.5 => (n, "ns"),
        n if n < 999.5e3 => (n / 1e3, "µs"),
        n if n < 999.5e6 => (n / 1e6, "ms"),
        n => (n / 1e9, "s"),
    };
    format!("{} {unit}", decimal(n))
}

fn count(n: f64) -> String {
    let (n, unit) = match n {
        n if n < 999.5 => (n, ""),
        n if n < 999.5e3 => (n / 1e3, "k"),
        n if n < 999.5e6 => (n / 1e6, "M"),
        n => (n / 1e9, "G"),
    };
    let text = decimal(n);
    format!("{}{unit}", if text.contains('.') { text.trim_end_matches('0').trim_end_matches('.') } else { &text })
}

/// `3.1 % slower (2.0 to 4.2)`, and what else there is to say.
fn change_text(c: &Change) -> String {
    let percent = |r: f64| (r - 1.0) * 100.0;
    let signed = |r: f64| format!("{}{}", if percent(r) < 0.0 { "-" } else { "+" }, decimal(percent(r).abs()));
    let size = decimal(percent(c.ratio).abs());
    match c.verdict {
        Verdict::Slower => format!("slower by {size} % ({} to {} %)", signed(c.low), signed(c.high)),
        Verdict::Faster => format!("faster by {size} % ({} to {} %)", signed(c.low), signed(c.high)),
        Verdict::Same => format!("the same ({} to {} %)", signed(c.low), signed(c.high)),
        Verdict::Unclear => format!("no verdict: between {} and {} %", signed(c.low), signed(c.high)),
    }
}

fn change_json(c: &Change) -> Vec<(&'static str, Json)> {
    vec![
        ("verdict", Json::str(c.verdict.word())),
        ("ratio", Json::Float(c.ratio)),
        ("low", Json::Float(c.low)),
        ("high", Json::Float(c.high)),
    ]
}

/// The row with the number `i`; `saved`: its program is the file `b<i>` beside this.
fn row_json(r: &Row, i: usize, saved: bool) -> Json {
    let float = |n: Option<f64>| n.map_or(Json::Null, Json::Float);
    let file = r.file.clone().map_or(Json::Null, Json::Str);
    let mut out = vec![("file", file), ("name", Json::str(r.name.clone())), ("ok", Json::Bool(r.failure.is_none()))];
    out.push(("reason", r.failure.clone().map_or(Json::Null, Json::Str)));
    if r.failure.is_none() {
        let (sorted, (low, high)) = (stats::sorted(&r.now.samples), stats::interval(&r.now.samples));
        out.extend([
            ("ns", Json::Float(r.median())),
            ("low", Json::Float(low)),
            ("high", Json::Float(high)),
            ("p10", Json::Float(stats::quantile(&sorted, 0.1))),
            ("p90", Json::Float(stats::quantile(&sorted, 0.9))),
            ("instructions", float(r.now.instructions())),
            ("cpu", float(r.cpu)),
            ("memory", float(r.memory)),
        ]);
        let against = r.before.as_ref().zip(r.change.as_ref()).map_or(Json::Null, |(b, change)| {
            let mut out = vec![("ns", Json::Float(stats::median(&b.samples))), ("instructions", float(b.instructions()))];
            out.extend(change_json(change));
            Json::Obj(out)
        });
        out.push(("against", against));
        if saved {
            out.push(("program", Json::Str(format!("b{i}"))));
        }
        out.push(("notes", Json::Arr(r.notes.iter().cloned().map(Json::Str).collect())));
        out.push(("samples", Json::Arr(r.now.samples.iter().map(|p| Json::Arr(p.iter().map(|n| Json::Float(*n)).collect())).collect())));
    }
    Json::Obj(out)
}

/// The lines about the rows, in columns.
fn table(args: &Args, rows: &[Row]) -> Vec<String> {
    let mut cells: Vec<[String; 5]> = Vec::new();
    for r in rows.iter().filter(|r| r.failure.is_none()) {
        let sorted = stats::sorted(&r.now.samples);
        let within = r.within();
        let far = if within > args.within { " !" } else { "" };
        cells.push([
            r.name.clone(),
            time(r.median()),
            format!("±{} %{far}", decimal(within * 100.0)),
            format!("{} .. {}", time(stats::quantile(&sorted, 0.1)), time(stats::quantile(&sorted, 0.9))),
            r.now.instructions().map_or(String::new(), |n| format!("{} instructions", count(n))),
        ]);
    }
    let width = |i: usize| cells.iter().map(|c| c[i].chars().count()).max().unwrap_or(0);
    let widths = [0, 1, 2, 3, 4].map(width);
    let mut cells = cells.into_iter();
    let mut out = Vec::new();
    let mut file = None;
    for r in rows {
        if r.file.is_some() && r.file != file {
            file.clone_from(&r.file);
            out.extend(r.file.clone());
        }
        let gap = if r.file.is_some() { "  " } else { "" };
        let Some([name, median, within, range, count]) = r.failure.is_none().then(|| cells.next()).flatten() else {
            out.push(format!("{gap}FAIL {}: {}", r.name, r.failure.as_deref().unwrap_or_default()));
            continue;
        };
        let [a, b, c, d, e] = widths;
        out.push(format!("{gap}{name:a$}  {median:>b$}  {within:c$}  {range:d$}  {count:>e$}").trim_end().to_string());
        if let Some(cpu) = r.cpu {
            let memory = r.memory.map_or(String::new(), |m| format!(", {}", memory(m)));
            out.push(format!("{gap}  {} of all processors{memory}", time(cpu)));
        }
        if let Some((b, change)) = r.before.as_ref().zip(r.change.as_ref()) {
            let counts = b.instructions().zip(r.now.instructions()).filter(|(a, _)| *a > 0.0);
            let counts = counts.map_or(String::new(), |(a, b)| {
                format!(", {}{:.1} % instructions", if b < a { "-" } else { "+" }, ((b / a - 1.0) * 100.0).abs())
            });
            out.push(format!("{gap}  {}; the saved one takes {}{counts}", change_text(change), time(stats::median(&b.samples))));
        }
        out.extend(r.notes.iter().map(|n| format!("{gap}  {n}")));
    }
    if rows.iter().any(|r| r.failure.is_none() && r.within() > args.within) {
        out.push(format!(
            "! less exact than {} %: the time was up ({} s for each); --seconds gives it more",
            decimal(args.within * 100.0),
            decimal(args.seconds)
        ));
    }
    out
}

/// What the measurements of whole programs say about each other: each against the first.
fn among(rows: &[Row]) -> Vec<(usize, Change)> {
    let [first, others @ ..] = rows else { return Vec::new() };
    if first.failure.is_some() {
        return Vec::new();
    }
    let ok = others.iter().enumerate().filter(|(_, r)| r.failure.is_none());
    ok.map(|(i, r)| (i + 1, stats::compare(&stats::ratios(&r.now.samples, &first.now.samples)))).collect()
}

/// The texts of the `bench` blocks that the first file of `checked` has.
fn benches_of(checked: &Checked) -> Vec<String> {
    let own = checked.user_decls.iter().filter(|d| matches!(d, Decl::Fn(f) if f.params.is_empty()) && d.span().file == FIRST_USER_FILE);
    own.filter_map(|d| Some(d.name().strip_prefix(vow_syntax::BENCH)?.strip_suffix('"')?.to_string())).collect()
}

pub fn bench(argv: &[String]) -> Result<u8, Failure> {
    let mut args = parse(argv)?;
    let mut old = Old::new();
    let mut broken: Vec<(String, Checked, Vec<Diag>)> = Vec::new();
    let mut filtered = 0;
    let mut rows = Vec::new();
    if args.commands.is_empty() {
        if args.files.is_empty() {
            args.files = package_files(&super::project::current_package()?, vow_syntax::declares_benches)?;
        }
        let target = Target::host().ok_or_else(|| Failure::Io(NO_HOST.into()))?;
        if let Some(dir) = &args.against {
            old = read_old(dir, target)?;
        }
        if let Some(dir) = &args.save {
            if args.against.as_ref().is_some_and(|a| std::fs::canonicalize(a).ok() == std::fs::canonicalize(dir).ok()) {
                return Err(Failure::Usage("--save would overwrite the programs of --against".into()));
            }
            new_directory(dir)?;
        }
        let _numbers = Numbers::hold().map_err(|e| Failure::Io(format!("cannot open /dev/null: {e}")))?;
        let dir = scratch()?;
        let options = vow_backend::Options { optimize: !args.no_opt, ..Default::default() };
        let watch = Watch::new();
        let mut empty = None;
        for file in &args.files {
            let loaded = load::load(file, None, FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
            let checked = check_loaded(new_checker(args.no_cache, !args.no_recheck), &loaded);
            if !checked.ok() {
                let diags = checked.diags.clone();
                broken.push((file.clone(), checked, diags));
                continue;
            }
            let mut diags = Vec::new();
            for name in benches_of(&checked) {
                if args.filter.as_ref().is_some_and(|f| if args.exact { name != *f } else { !name.contains(f.as_str()) }) {
                    filtered += 1;
                    continue;
                }
                // Each has an executable of its own: what else is in the file changes nothing about it.
                match build_test(&checked, target, &format!("{}{name}\"", vow_syntax::BENCH), (PASS, FAIL), &options) {
                    Ok(bytes) => {
                        if !args.json && std::io::stderr().is_terminal() {
                            let _ = write!(std::io::stderr(), "\r\x1b[K{} ..\r", visible_name(&name));
                        }
                        let key = (file.clone(), name);
                        let exe = args.save.as_deref().unwrap_or(dir.path()).join(format!("b{}", rows.len()));
                        let fail = |e| Failure::Io(format!("cannot write {}: {e}", exe.display()));
                        crate::files::write_file(&exe, &bytes, 0o700).map_err(fail)?;
                        let exe = std::path::absolute(&exe).map_err(fail)?;
                        let before = saved(&old, &key);
                        let program = Program { exe, which: None };
                        let mut row = measure(&program, before, Row { file: Some(key.0), name: key.1, ..Row::default() }, &args, &watch);
                        if row.failure.is_none() && row.median() < SHORT {
                            if empty.is_none() {
                                empty = Some(build_empty(target, &options, &args, dir.path())?);
                            }
                            match empty.as_ref().map(|e| is_empty(&program, e, &watch)) {
                                Some(Ok(true)) => row.notes.push(COSTS_NOTHING.into()),
                                Some(Err(e)) => row.failure = Some(e),
                                _ => {}
                            }
                        }
                        rows.push(row);
                    }
                    Err(ds) => diags.extend(ds.into_iter().map(|d| d.note(format!("while building the measurement `{name}`")))),
                }
            }
            if !diags.is_empty() {
                broken.push((file.clone(), checked, super::help::ways_around("bench", diags)));
            }
        }
        if !args.json && std::io::stderr().is_terminal() {
            let _ = write!(std::io::stderr(), "\r\x1b[K");
        }
    } else {
        let counter = Counter::new(None);
        rows = programs(&args, |c| start(c, counter.as_ref()));
        for (r, c) in rows.iter_mut().zip(&args.commands).filter(|(r, _)| r.failure.is_none() && r.memory.is_none()) {
            r.memory = measure::peak(&mut quiet(c)).map(|n| n as f64);
        }
    }
    let doc = document(&args, &rows, &broken, filtered);
    if let Some(dir) = &args.save {
        let path = dir.join(INDEX);
        crate::files::write_file(&path, format!("{}\n", doc.encode()).as_bytes(), 0o644)
            .map_err(|e| Failure::Io(format!("cannot write {}: {e}", path.display())))?;
    }
    let slower = rows.iter().any(|r| r.change.is_some_and(|c| c.verdict == Verdict::Slower));
    let ok = broken.is_empty() && rows.iter().all(|r| r.failure.is_none()) && !slower;
    if args.json {
        crate::say!("{}", doc.encode());
        return Ok(u8::from(!ok));
    }
    let mut err = Printer(std::io::stderr().lock());
    for (f, c, diags) in &broken {
        for d in diags {
            let _ = write!(err, "{}", render::human(d, &c.sources, f));
        }
        let _ = write!(err, "{f}: {} error(s), not measured\n{}", diags.len(), super::guide::more(diags));
    }
    drop(err);
    let mut lines = table(&args, &rows);
    for (i, c) in among(&rows).into_iter().filter(|_| !args.commands.is_empty()) {
        lines.push(format!("`{}` is {} than `{}`", rows[i].name, than(&c), rows[0].name));
    }
    let gone = old
        .iter()
        .filter(|(k, _)| args.filter.is_none() && !rows.iter().any(|r| r.file.as_ref().is_some_and(|f| same(&k.0, f)) && r.name == k.1));
    lines.extend(gone.map(|(k, _)| format!("only in the saved ones: {}", k.1)));
    if args.against.is_some() {
        let new = rows.iter().filter(|r| r.file.as_ref().is_some_and(|f| saved(&old, &(f.clone(), r.name.clone())).is_none()));
        lines.extend(new.map(|r| format!("not compared, it is not among the saved ones: {}", r.name)));
    }
    if rows.is_empty() && broken.is_empty() {
        lines.push(if filtered > 0 { format!("no measurement: {filtered} filtered out") } else { "no `bench` block".into() });
    }
    for line in lines {
        crate::say!("{line}");
    }
    Ok(u8::from(!ok))
}

/// Whether both name one file, perhaps from two directories.
fn same(a: &str, b: &str) -> bool {
    Path::new(a).ends_with(b) || Path::new(b).ends_with(a)
}

/// The saved program for a block: of the same file, or of the only one that can be it.
fn saved<'a>(old: &'a [((String, String), Program)], key: &(String, String)) -> Option<&'a Program> {
    if let Some((_, p)) = old.iter().find(|(k, _)| k == key) {
        return Some(p);
    }
    let mut found = old.iter().filter(|(k, _)| k.1 == key.1 && same(&k.0, &key.0));
    found.next().filter(|_| found.next().is_none()).map(|(_, p)| p)
}

/// `1.32 times as slow (1.30 to 1.35)`, in the middle of a sentence.
fn than(c: &Change) -> String {
    match c.verdict {
        Verdict::Slower => format!("{} times slower ({} to {})", decimal(c.ratio), decimal(c.low), decimal(c.high)),
        Verdict::Faster => format!("{} times faster ({} to {})", decimal(1.0 / c.ratio), decimal(1.0 / c.high), decimal(1.0 / c.low)),
        Verdict::Same => format!("no slower and no faster ({} to {} times the time)", decimal(c.low), decimal(c.high)),
        Verdict::Unclear => format!("neither surely slower nor faster ({} to {} times the time)", decimal(c.low), decimal(c.high)),
    }
}

fn document(args: &Args, rows: &[Row], broken: &[(String, Checked, Vec<Diag>)], filtered: usize) -> Json {
    let errors = broken.iter().map(|(f, c, diags)| {
        let diags = diags.iter().map(|d| render::json(d, &c.sources, f)).collect();
        Json::Obj(vec![("file", Json::str(f.clone())), ("diagnostics", Json::Arr(diags))])
    });
    let ok = broken.is_empty() && rows.iter().all(|r| r.failure.is_none());
    let mut out = vec![
        ("format", Json::Num(FORMAT)),
        ("ok", Json::Bool(ok)),
        ("compiler", Json::str(env!("CARGO_PKG_VERSION"))),
        ("target", Target::host().map_or(Json::Null, |t| Json::str(t.name()))),
        ("confidence", Json::Float(stats::CONFIDENCE)),
        ("within", Json::Float(args.within)),
        ("filtered", Json::Num(filtered as i64)),
        ("benches", Json::Arr(rows.iter().enumerate().map(|(i, r)| row_json(r, i, args.save.is_some())).collect())),
    ];
    if !args.commands.is_empty() {
        let first = rows[0].name.clone();
        let one = |(i, c): (usize, Change)| {
            let mut out = vec![("name", Json::str(rows[i].name.clone())), ("than", Json::str(first.clone()))];
            out.extend(change_json(&c));
            Json::Obj(out)
        };
        out.push(("among", Json::Arr(among(rows).into_iter().map(one).collect())));
    }
    out.push(("errors", Json::Arr(errors.collect())));
    Json::Obj(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// When the time is up at once: five runs of each that count, and up to eight while the comparison is open.
    #[test]
    fn one_run_that_was_held_up_does_not_decide() {
        let argv = ["--", "quick", "--", "slow"].map(String::from);
        let mut args = parse(&argv).unwrap_or_else(|_| panic!("the arguments"));
        args.seconds = 0.0;
        // `held`: which runs of the quick one take longer than the slow one. The first of all does not count.
        let told = |slow: u64, held: &[usize]| {
            let mut n = 0;
            let rows = programs(&args, |command| {
                n += usize::from(command[0] == "quick");
                let ms = if command[0] == "slow" { slow } else { [32, 490][usize::from(held.contains(&n))] };
                let (wall, none) = (Duration::from_millis(ms), Duration::ZERO);
                Ok((measure::Took { wall, user: none, system: none, memory: Some(1), instructions: None }, None))
            });
            (rows[0].now.samples.len(), among(&rows)[0].1.verdict)
        };
        assert_eq!(told(330, &[]), (5, Verdict::Slower));
        assert_eq!(told(330, &[1]), (5, Verdict::Slower));
        for held in 2..=6 {
            assert_eq!(told(330, &[held]), (8, Verdict::Slower), "run {held}");
        }
        assert_eq!(told(330, &[2, 4]), (8, Verdict::Unclear));
        assert_eq!(told(32, &[]), (5, Verdict::Same));
    }

    #[test]
    fn numbers_have_three_digits() {
        let shown = [0.123, 5.0, 12.34, 99.96, 999.4, 999.6, 1234.0, 5.5e6, 2.5e9].map(time);
        assert_eq!(shown, ["0.12 ns", "5.00 ns", "12.3 ns", "100 ns", "999 ns", "1.00 µs", "1.23 µs", "5.50 ms", "2.50 s"]);
        assert_eq!([3.0, 12.5, 1000.0, 1.5e6, 2.0e9].map(count), ["3", "12.5", "1k", "1.5M", "2G"]);
        assert_eq!([28672.0, 1048576.0, 3420160.0].map(memory), ["28.0 KiB", "1.00 MiB", "3.26 MiB"]);
    }

    #[test]
    fn programs_are_what_stands_between_two_dashes() {
        let words = |t: &str| t.split(' ').map(String::from).collect::<Vec<_>>();
        let a = parse(&words("--json -- a --json -- b")).ok().expect("arguments");
        assert!(a.json && a.commands == [words("a --json"), words("b")]);
        for bad in ["--", "-- a --", "f.vow -- a", "--within 0", "--within x", "--seconds", "--what"] {
            assert!(matches!(parse(&words(bad)), Err(Failure::Usage(_))), "{bad}");
        }
    }

    /// The processor that takes 0.42 ns for a cycle is no reason to miss it, and what a counter says goes before the times.
    #[test]
    fn a_round_is_compared_with_an_empty_one() {
        let none = [None, None];
        for times in [[0.42, 0.41], [0.29, 0.41], [3.1, 2.9]] {
            assert_eq!(costs_nothing(none, times), Some(true));
        }
        // Twice the time may be a cycle more, or a busy neighbour.
        assert_eq!([costs_nothing(none, [0.82, 0.41]), costs_nothing([None, Some(3.0)], [0.82, 0.41])], [None, None]);
        assert_eq!(costs_nothing(none, [1.7, 0.41]), Some(false));
        assert_eq!(costs_nothing([Some(3.0), Some(3.0)], [0.9, 0.41]), Some(true));
        assert_eq!(costs_nothing([Some(4.0), Some(3.0)], [0.41, 0.41]), Some(false));
    }
}
