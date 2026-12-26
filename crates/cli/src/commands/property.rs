//! Tests with parameters: `vow test` makes values for them, runs the test for each, and looks for
//! the smallest values for which it fails.
//!
//! The program of such a test (`gen.serve` in `std/gen.vow`) answers requests, a line each, that it
//! reads from file 3, on file 4. The choices that values are made from are kept here and not there,
//! so a test that ends its process, or never ends, is made smaller like any other: the next request
//! goes to a new process.

use std::fs::File;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::process::ExitStatusExt;
use std::process::{Child, Stdio};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::test::{capture, spawn, verdict};
use crate::host::{self, Program, Watch};
use crate::shrink::{shrink, Part, Tape};

pub const DEFAULT_CASES: u64 = 200;
/// The longest that one case may take, in seconds.
pub const DEFAULT_SECONDS: u64 = 10;
/// How long to look for smaller values, in seconds.
pub const DEFAULT_SHRINK: u64 = 20;

/// The part of the arguments of `vow test` that is about tests with parameters.
#[derive(Clone, Debug)]
pub struct Settings {
    pub cases: u64,
    pub seed: u64,
    pub shrink: Duration,
    /// For one case.
    pub limit: Duration,
    /// Bytes.
    pub memory: u64,
    /// The choices of the only case to run.
    pub replay: Option<Vec<u64>>,
}

/// What was found out about a test with parameters.
#[derive(Debug, Default)]
pub struct Report {
    /// How many cases had values and were run, up to the first that failed.
    pub cases: u64,
    /// How many had none, because the conditions refused all that were made.
    pub without: u64,
    /// How many values were made again because a condition refused them.
    pub refused: u64,
    pub failed: Option<Failed>,
}

#[derive(Debug, Default)]
pub struct Failed {
    /// The number of the case, from 0; `None` for a replayed one.
    pub case: Option<u64>,
    /// The names of the parameters and the smallest values, as `show` writes them.
    pub values: Vec<(String, String)>,
    /// The choices they are made from.
    pub tape: Option<Vec<u64>>,
    /// How often smaller values were found.
    pub steps: usize,
    /// How many were tried for that, and for how long.
    pub tries: usize,
    pub shrinking: Duration,
    /// Whether there was no time to try everything.
    pub stopped: bool,
    pub notes: Vec<String>,
}

/// The end of a test process, for a program that has one like it or not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Status(i32),
    Signal(i32),
    TimedOut,
    /// It could not be started or asked.
    Lost,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum How {
    /// The test returned `false`.
    False,
    Ended(End),
}

impl How {
    /// The same words as for a test without parameters.
    fn words(self, stderr: &str, limit: Duration) -> String {
        match self {
            How::False => "returned false".into(),
            How::Ended(End::Status(c)) => verdict(Some(c), None, stderr).unwrap_or_else(|| "stopped before the test returned".into()),
            How::Ended(End::Signal(s)) => verdict(None, Some(s), stderr).unwrap_or_default(),
            How::Ended(End::TimedOut) => format!("timed out after {} s", limit.as_secs()),
            How::Ended(End::Lost) => "the test program could not be started".into(),
        }
    }
}

enum Reply {
    /// With how many values were refused before.
    Passed(u64),
    Failed(u64),
    Refused(u64),
    Done,
    Made(Vec<u64>),
    Parts(Vec<Part>),
    Values(Vec<(String, String)>),
}

/// Reads the next reply; `None` when there is no more, or none that makes sense.
fn read_reply(from: &mut impl BufRead) -> Option<Reply> {
    let mut line = String::new();
    if from.read_line(&mut line).ok()? == 0 || !line.ends_with('\n') {
        return None;
    }
    // The program prints a choice with a sign and means the same 64 bits.
    let mut numbers = line.split_ascii_whitespace().skip(1).map(|w| w.parse::<i64>().ok().map(|n| n as u64));
    let first = |n: &mut dyn Iterator<Item = Option<u64>>| n.next().flatten().unwrap_or(0);
    Some(match line.as_bytes()[0] {
        b'p' => Reply::Passed(first(&mut numbers)),
        b'f' => Reply::Failed(first(&mut numbers)),
        b'x' => Reply::Refused(first(&mut numbers)),
        b'd' => Reply::Done,
        b'm' => Reply::Made(numbers.collect::<Option<_>>()?),
        b's' => {
            let all: Vec<u64> = numbers.collect::<Option<_>>()?;
            // A part that has not ended is one of a value that was refused, or of a generator that forgot to.
            let ended = |[what, start, end]: &[u64; 3]| {
                (start <= end && *end != u64::MAX).then_some(Part { what: *what, start: *start as usize, end: *end as usize })
            };
            Reply::Parts(all.as_chunks().0.iter().filter_map(ended).collect())
        }
        b'v' => {
            let mut texts = Vec::new();
            for _ in 0..first(&mut numbers) {
                let mut line = String::new();
                from.read_line(&mut line).ok()?;
                let mut text = Vec::new();
                let size = line.trim_end().parse::<u64>().ok()? + 1;
                from.by_ref().take(size).read_to_end(&mut text).ok()?;
                if text.pop() != Some(b'\n') || text.len() as u64 + 1 != size {
                    return None;
                }
                texts.push(String::from_utf8_lossy(&text).into_owned());
            }
            let mut texts = texts.into_iter();
            Reply::Values(std::iter::from_fn(|| Some((texts.next()?, texts.next()?))).collect())
        }
        _ => return None,
    })
}

/// A running test program.
struct Process<'a> {
    child: Child,
    to: Option<std::io::PipeWriter>,
    replies: Receiver<Reply>,
    /// What it prints, when that is kept.
    output: Option<[JoinHandle<String>; 2]>,
    watch: &'a Watch,
}

impl<'a> Process<'a> {
    fn start(program: &Program, settings: &Settings, keep_output: bool, watch: &'a Watch) -> std::io::Result<Process<'a>> {
        let (requests, to) = std::io::pipe()?;
        let (from, answers) = std::io::pipe()?;
        let mut command = program.command();
        let output = || if keep_output { Stdio::piped() } else { Stdio::null() };
        command.stdin(Stdio::null()).stdout(output()).stderr(output());
        // Its time is measured here, for each case.
        host::limit(&mut command, settings.memory, u64::from(u32::MAX));
        host::give(&mut command, requests, answers);
        let mut child = spawn(&mut command)?;
        // Closes the ends that are the child's.
        drop(command);
        watch.started(child.id());
        let (say, replies) = channel();
        std::thread::spawn(move || {
            let mut from = BufReader::new(from);
            while let Some(r) = read_reply(&mut from) {
                if say.send(r).is_err() {
                    break;
                }
            }
        });
        let streams = child.stdout.take().zip(child.stderr.take());
        let output = streams.map(|(o, e)| [std::thread::spawn(move || capture(o)), std::thread::spawn(move || capture(e))]);
        Ok(Process { child, to: Some(to), replies, output, watch })
    }

    fn ask(&mut self, request: &str) {
        // An error means that the process has ended, which the missing reply will tell.
        if let Some(to) = &mut self.to {
            let _ = to.write_all(request.as_bytes());
        }
    }

    /// The next reply, or how the process ended without one.
    fn reply(&mut self, limit: Duration) -> Result<Reply, End> {
        let start = Instant::now();
        loop {
            let left = limit.saturating_sub(start.elapsed());
            match self.replies.recv_timeout(left.min(Duration::from_millis(50))) {
                Ok(r) => return Ok(r),
                Err(RecvTimeoutError::Disconnected) => return Err(self.end(Duration::from_secs(1))),
                Err(RecvTimeoutError::Timeout) => {
                    if let Ok(Some(status)) = self.child.try_wait() {
                        // Said before it ended. The channel closes behind the last reply, so the time counts only where
                        // something else holds the pipe; a short one takes the wrong case for the one that failed.
                        return self.replies.recv_timeout(Duration::from_secs(5)).map_err(|_| ended(status));
                    }
                    if left.is_zero() {
                        return Err(self.stop(End::TimedOut));
                    }
                }
            }
        }
    }

    /// Waits for the end of the process, which has nothing more to do.
    fn end(&mut self, limit: Duration) -> End {
        self.to = None;
        let start = Instant::now();
        loop {
            match self.child.try_wait() {
                Ok(Some(status)) => return ended(status),
                Ok(None) if start.elapsed() < limit => std::thread::sleep(Duration::from_micros(200)),
                _ => return self.stop(End::TimedOut),
            }
        }
    }

    fn stop(&mut self, why: End) -> End {
        self.to = None;
        let _ = self.child.kill();
        let _ = self.child.wait();
        why
    }

    /// What it has printed, once it has ended.
    fn printed(mut self) -> (String, String) {
        self.end(Duration::from_secs(1));
        let [out, err] = self.output.take().map_or_else(Default::default, |o| o.map(|t| t.join().unwrap_or_default()));
        (out, err)
    }
}

impl Drop for Process<'_> {
    fn drop(&mut self) {
        self.stop(End::Lost);
        self.watch.ended(self.child.id());
    }
}

fn ended(status: std::process::ExitStatus) -> End {
    match (status.code(), status.signal()) {
        (Some(c), _) => End::Status(c),
        (None, Some(s)) => End::Signal(s),
        (None, None) => End::Lost,
    }
}

/// What came of running the values of one tape.
struct Ran {
    /// `None` when they were refused, or when making them did not end well.
    tape: Option<Tape>,
    /// `None` when the test passed.
    how: Option<How>,
}

/// A test, with the process that answers for it, if one runs.
struct Asking<'a> {
    program: &'a Program,
    settings: &'a Settings,
    watch: &'a Watch,
    process: Option<Process<'a>>,
    /// What the last one that ended has printed.
    printed: (String, String),
}

impl<'a> Asking<'a> {
    fn process(&mut self, keep_output: bool) -> Result<&mut Process<'a>, End> {
        if self.process.is_none() {
            self.process = Process::start(self.program, self.settings, keep_output, self.watch).ok();
        }
        self.process.as_mut().ok_or(End::Lost)
    }

    fn reply(&mut self, limit: Duration) -> Result<Reply, End> {
        let r = self.process.as_mut().ok_or(End::Lost)?.reply(limit);
        if r.is_err() {
            self.output();
        }
        r
    }

    /// Ends the process and gives what it has printed; the next request starts another one.
    fn output(&mut self) -> &(String, String) {
        if let Some(p) = self.process.take() {
            self.printed = p.printed();
        }
        &self.printed
    }

    /// Asks for the choices behind a value, which come before anything else about it.
    fn made(&mut self, request: &str, keep_output: bool, limit: Duration) -> Result<Option<Tape>, End> {
        self.process(keep_output)?.ask(request);
        let Reply::Made(choices) = self.reply(limit)? else { return Ok(None) };
        let Reply::Parts(parts) = self.reply(limit)? else { return Err(End::Lost) };
        Ok(Some(Tape { choices, parts }))
    }

    /// Runs the test for one tape.
    fn run(&mut self, choices: &[u64], keep_output: bool, limit: Duration) -> Ran {
        let tape = match self.made(&request('t', choices), keep_output, limit) {
            Ok(Some(t)) => t,
            Ok(None) => return Ran { tape: None, how: None },
            Err(e) => return Ran { tape: None, how: Some(How::Ended(e)) },
        };
        let how = match self.reply(limit) {
            Ok(Reply::Passed(_)) => None,
            Ok(Reply::Failed(_)) => Some(How::False),
            Ok(_) => Some(How::Ended(End::Lost)),
            Err(e) => Some(How::Ended(e)),
        };
        Ran { tape: Some(tape), how }
    }
}

fn request(letter: char, choices: &[u64]) -> String {
    use std::fmt::Write as _;
    let mut line = String::from(letter);
    for c in choices {
        let _ = write!(line, " {}", *c as i64);
    }
    line.push('\n');
    line
}

/// The result of a test: why it failed, what it printed for the smallest values, and the rest.
pub struct Outcome {
    pub failure: Option<String>,
    pub stdout: String,
    pub stderr: String,
    pub report: Report,
}

/// Runs the test that `program` is.
pub fn run(program: &Program, settings: &Settings, watch: &Watch) -> Outcome {
    let mut asking = Asking { program, settings, watch, process: None, printed: Default::default() };
    let mut report = Report::default();
    if let Some(choices) = &settings.replay {
        return replay(&mut asking, choices, report);
    }
    let Settings { seed, cases, limit, .. } = *settings;
    let failed = match asking.process(false) {
        Ok(p) => {
            p.ask(&format!("r {seed} 0 {cases} {cases}\n"));
            loop {
                match asking.reply(limit) {
                    Ok(Reply::Passed(refused)) => {
                        report.cases += 1;
                        report.refused += refused;
                    }
                    Ok(Reply::Refused(refused)) => {
                        report.without += 1;
                        report.refused += refused;
                    }
                    Ok(Reply::Failed(refused)) => {
                        report.refused += refused;
                        break Some(How::False);
                    }
                    Ok(Reply::Done) => break None,
                    Ok(_) => break Some(How::Ended(End::Lost)),
                    Err(e) => break Some(How::Ended(e)),
                }
            }
        }
        Err(e) => Some(How::Ended(e)),
    };
    let Some(how) = failed else {
        let none = "no case was run: the conditions refused every value that was made";
        let failure = (report.cases == 0).then(|| none.to_string());
        return Outcome { failure, stdout: String::new(), stderr: String::new(), report };
    };
    // Answers come in the order of the cases, so the next one is the one that failed.
    let case = report.cases + report.without;
    report.cases += 1;
    fail(asking, how, case, report)
}

/// Looks for the smallest values that fail like case `case` did.
fn fail(mut asking: Asking, how: How, case: u64, mut report: Report) -> Outcome {
    let settings = asking.settings;
    let Settings { seed, cases, limit, .. } = *settings;
    let mut failed = Failed { case: Some(case), ..Failed::default() };
    // A new process: the old one still runs cases, or is gone.
    asking.output();
    let start = match asking.made(&format!("g {seed} {case} {cases}\n"), true, limit) {
        Ok(Some(t)) => t,
        other => {
            let how = other.err().map_or(how, How::Ended);
            let (stdout, stderr) = asking.output().clone();
            failed.notes.push("this happened while the values were made, so they are not known".into());
            report.failed = Some(failed);
            return Outcome { failure: Some(how.words(&stderr, limit)), stdout, stderr, report };
        }
    };
    asking.output();
    let begun = Instant::now();
    // A test that never ends costs the whole limit each time it fails. A shorter one makes for more tries; the
    // result is run with the whole again.
    let short = if how == How::Ended(End::TimedOut) { limit.min(settings.shrink / 80).max(Duration::from_millis(100)) } else { limit };
    let mut tries = |choices: &[u64]| {
        let ran = asking.run(choices, false, short);
        ran.tape.filter(|_| ran.how == Some(how))
    };
    let found = match tries(&start.choices) {
        Some(_) => shrink(start, begun + settings.shrink, &mut tries),
        None => {
            // Not the values alone decide. All that is left is to say so.
            failed.notes.push("the same values did not fail again: the test depends on more than its values".into());
            crate::shrink::Shrunk { best: start, path: Vec::new(), tries: 0, stopped: false }
        }
    };
    failed.steps = found.path.len();
    failed.tries = found.tries;
    failed.stopped = found.stopped;
    failed.shrinking = begun.elapsed();
    // The smallest one once more, in a new process and with its output kept. One that only was slow gives way
    // to one before it.
    let slow = how == How::Ended(End::TimedOut);
    let path = found.path;
    let halfway = [path.len() / 2, path.len() / 4, path.len() / 8].into_iter().filter(|i| slow && *i > 0);
    let before: Vec<Tape> = halfway.chain([0]).filter_map(|i| path.get(i).cloned()).collect();
    let mut last = None;
    for (n, tape) in std::iter::once(found.best).chain(before).enumerate() {
        asking.output();
        let same = asking.run(&tape.choices, true, limit).how == Some(how);
        let printed = asking.output().clone();
        if same && n > 0 {
            failed.notes.push(match slow {
                true => "smaller values are slow too, but end within the limit".into(),
                false => "smaller values failed too, but not each time".into(),
            });
        }
        if same || last.is_none() {
            last = Some((tape, printed, same));
        }
        if same {
            break;
        }
    }
    let Some((tape, (stdout, stderr), same)) = last else {
        return Outcome { failure: Some(how.words("", limit)), stdout: String::new(), stderr: String::new(), report };
    };
    if !same && failed.notes.is_empty() {
        failed.notes.push("the smallest values did not fail each time: the test depends on more than its values".into());
    }
    show(&mut asking, tape.trimmed(), &mut failed);
    failed.tape = Some(tape.trimmed().to_vec());
    report.failed = Some(failed);
    Outcome { failure: Some(how.words(&stderr, limit)), stdout, stderr, report }
}

/// Writes down the values that `choices` make.
fn show(asking: &mut Asking, choices: &[u64], failed: &mut Failed) {
    let limit = asking.settings.limit;
    asking.output();
    let values = match asking.made(&request('v', choices), false, limit) {
        Ok(Some(_)) => match asking.reply(limit) {
            Ok(Reply::Values(v)) => Ok(v),
            Ok(_) => Err(End::Lost),
            Err(e) => Err(e),
        },
        Ok(None) => Err(End::Lost),
        Err(e) => Err(e),
    };
    match values {
        Ok(v) => failed.values = v,
        Err(e) => failed.notes.push(format!("the values cannot be shown: {}", How::Ended(e).words("", limit))),
    }
}

/// `--replay`: the one case that these choices make.
fn replay(asking: &mut Asking, choices: &[u64], mut report: Report) -> Outcome {
    let limit = asking.settings.limit;
    let ran = asking.run(choices, true, limit);
    let (stdout, stderr) = asking.output().clone();
    let mut failed = Failed::default();
    let failure = match (&ran.tape, ran.how) {
        (Some(_), None) => {
            report.cases = 1;
            None
        }
        (None, None) => Some("no value is made from these choices: the test, or a generator, is not the one they are from".into()),
        (made, Some(how)) => {
            if made.is_some() {
                report.cases = 1;
                show(asking, choices, &mut failed);
            } else {
                failed.notes.push("this happened while the values were made, so they are not known".into());
            }
            Some(how.words(&stderr, limit))
        }
    };
    if failure.is_some() {
        failed.tape = Some(choices.to_vec());
        report.failed = Some(failed);
    }
    Outcome { failure, stdout, stderr, report }
}

/// Holds the numbers 3 to 5 in this process, so that no file has them that a child process still needs
/// when it gets its own ([`host::give`], [`host::Program`]).
pub struct Numbers(#[allow(dead_code)] Vec<File>);

impl Numbers {
    pub fn hold() -> std::io::Result<Numbers> {
        use std::os::fd::AsRawFd;
        let mut held = Vec::new();
        loop {
            let f = File::open("/dev/null")?;
            let last = f.as_raw_fd() >= vow_lower::WHICH as i32;
            held.push(f);
            if last {
                return Ok(Numbers(held));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::process::Command;

    /// On a busy machine the end of the process is seen before its last replies are.
    #[test]
    fn replies_that_come_after_the_end() {
        let watch = Watch::new();
        let child = Command::new("sh").args(["-c", "exit 134"]).spawn().expect("sh");
        let (say, replies) = channel();
        std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(400));
            let _ = say.send(Reply::Passed(0));
        });
        let mut process = Process { child, to: None, replies, output: None, watch: &watch };
        let limit = Duration::from_secs(20);
        assert!(matches!(process.reply(limit), Ok(Reply::Passed(0))));
        assert!(matches!(process.reply(limit), Err(End::Status(134))));
    }
}
