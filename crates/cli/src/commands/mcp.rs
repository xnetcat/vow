//! `vow mcp`: the commands that a coding agent needs, as tools of the Model Context Protocol over standard input and output. The library
//! module `std/mcp.vow` speaks the same protocol for programs in Vow; this one is in the compiler because a program in Vow starts no
//! others.
//!
//! Each call runs this executable again with the arguments of the command, so that a check that is cancelled or takes too long can be
//! ended, and one that dies takes nothing with it.

use std::io::{BufRead, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{mpsc, Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

use super::{guide, Failure};
use crate::json::{parse, Json, Value};
use crate::{disk, load};

/// The revision in which each request stands alone, and those that begin with `initialize`, the newest first.
const MODERN: &str = "2026-07-28";
const OLDER: [&str; 4] = ["2025-11-25", "2025-06-18", "2025-03-26", "2024-11-05"];

/// Calls that run at the same time.
const WORKERS: usize = 3;
/// The longest message that is read, and the most of what a command prints that goes to the model.
const LONGEST: u64 = 16 << 20;
const MOST: usize = 100_000;

const ABOUT: &str = "Vow is a programming language whose compiler checks proofs. Before writing any, read `guide` with the topics program and \
types. Write a small part, `check` it, and look up the code of an error with `guide`. `query` tells the type and the goal at a place, and, for a \
module of the library such as std/vec.vow, what is in it.";

struct Tool {
    name: &'static str,
    title: &'static str,
    about: &'static str,
    /// Name, type, what it is, and whether it has to be there.
    takes: &'static [(&'static str, &'static str, &'static str, bool)],
    only_reads: bool,
}

const FILE: (&str, &str, &str, bool) = ("file", "string", "The .vow file, relative to the directory of the server.", true);

const TOOLS: [Tool; 5] = [
    Tool {
        name: "check",
        title: "Check a Vow program",
        about: "Checks a program: types, ownership, proofs, and that each precondition holds. Gives the errors with their places and \
hints, or `ok` with the axioms that were used. The file is the root of the program; what it imports is checked with it.",
        takes: &[FILE],
        only_reads: true,
    },
    Tool {
        name: "query",
        title: "Ask about a place in a Vow program",
        about: "Tells what is at a place: its type, the goal to be proved there, the signature and comment of a name, and what is in scope. \
Without `line` it lists every declaration of the file, without the bodies; use this on a module of the library to see what it has. The file \
need not check.",
        takes: &[
            ("file", "string", "The .vow file, relative to the directory of the server, or a module of the library, such as std/vec.vow.", true),
            ("line", "integer", "The line, from 1.", false),
            ("column", "integer", "The column, from 1; the first character of the line that is no space when it is left out.", false),
        ],
        only_reads: true,
    },
    Tool {
        name: "expand",
        title: "Show what a Vow program leaves out",
        about: "Prints what a file does not say itself: the functions of each `derive`, each declaration without its short forms, what \
`needs` adds to a proc, and what each `?` does with a failure.",
        takes: &[FILE],
        only_reads: true,
    },
    Tool {
        name: "guide",
        title: "Read the guide to Vow",
        about: "Prints parts of the guide to the language, or, for the code of an error such as E2035, a program that has it and its repair. \
Without `topics` it lists the parts, each with when to read it.",
        takes: &[("topics", "array", "Names of parts, or codes of errors.", false)],
        only_reads: true,
    },
    Tool {
        name: "test",
        title: "Run the tests of a Vow program",
        about: "Runs every `proc test.NAME(..) -> Bool` of a file, or of the package that the server is in, each in a process of its own. \
A test with parameters runs with many values, and the smallest that fail are printed.",
        takes: &[
            ("file", "string", "The .vow file with the tests, relative to the directory of the server. All of the package when it is left out.", false),
            ("filter", "string", "Run only the tests with this text in their names.", false),
        ],
        only_reads: false,
    },
];

/// `vow mcp [DIR] [--timeout SECONDS]`.
pub fn mcp(argv: &[String]) -> Result<u8, Failure> {
    let (mut dir, mut seconds) = (None, 600);
    let mut args = argv.iter();
    while let Some(a) = args.next() {
        match a.as_str() {
            "--timeout" => match args.next().and_then(|s| s.parse().ok()) {
                Some(s @ 1..=86400) => seconds = s,
                _ => return Err(Failure::Usage("--timeout expects seconds, from 1 to 86400".into())),
            },
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            _ if dir.is_some() => return Err(Failure::Usage("expected one DIR".into())),
            _ => dir = Some(a.as_str()),
        }
    }
    let named = dir.unwrap_or(".");
    let dir = disk::canonicalize(named).map_err(|e| Failure::Io(format!("cannot open {named}: {e}")))?;
    if !dir.is_dir() {
        return Err(Failure::Usage(format!("{named} is no directory")));
    }
    let vow = std::env::current_exe().map_err(|e| Failure::Io(format!("cannot find this program: {e}")))?;
    serve(&Runner { vow, dir, limit: Duration::from_secs(seconds) }, std::io::stdin().lock(), std::io::stdout());
    Ok(0)
}

/// A call that waits or runs: its `id` as it was written, and whether it is no longer wanted.
type Calls = Mutex<Vec<(String, Arc<AtomicBool>)>>;

struct Job {
    id: Json,
    modern: bool,
    tool: &'static Tool,
    args: Value,
    stop: Arc<AtomicBool>,
}

fn serve(runner: &Runner, mut input: impl BufRead, output: impl Write + Send) {
    let output = Mutex::new(output);
    let calls: Calls = Mutex::new(Vec::new());
    let (sender, jobs) = mpsc::channel::<Job>();
    let jobs = Mutex::new(jobs);
    std::thread::scope(|scope| {
        for _ in 0..WORKERS {
            scope.spawn(|| loop {
                let next = jobs.lock().unwrap_or_else(PoisonError::into_inner).recv();
                let Ok(job) = next else { break };
                let result = runner.call(job.tool, &job.args, &job.stop);
                calls.lock().unwrap_or_else(PoisonError::into_inner).retain(|(_, s)| !Arc::ptr_eq(s, &job.stop));
                // Whoever has cancelled a call wants no answer.
                if !job.stop.load(Ordering::Relaxed) {
                    say(&output, &answer(job.id, job.modern, result, None));
                }
            });
        }
        loop {
            let mut line = Vec::new();
            match input.by_ref().take(LONGEST).read_until(b'\n', &mut line) {
                Ok(1..) if line.last() == Some(&b'\n') || (line.len() as u64) < LONGEST => {}
                // The end, an error, or a line that is no message of this protocol.
                _ => break,
            }
            let Ok(text) = std::str::from_utf8(&line) else {
                say(&output, &mistake(None, -32700, "The message is not UTF-8.", None));
                continue;
            };
            if text.trim().is_empty() {
                continue;
            }
            match hear(text) {
                Heard::Answer(m) => say(&output, &m),
                Heard::Nothing => {}
                Heard::Cancel(id) => {
                    for (_, stop) in calls.lock().unwrap_or_else(PoisonError::into_inner).iter().filter(|(own, _)| *own == id) {
                        stop.store(true, Ordering::Relaxed);
                    }
                }
                Heard::Call { id, modern, tool, args } => {
                    let stop = Arc::new(AtomicBool::new(false));
                    calls.lock().unwrap_or_else(PoisonError::into_inner).push((id.encode(), stop.clone()));
                    let _ = sender.send(Job { id, modern, tool, args, stop });
                }
            }
        }
        // The client has gone: nothing that still runs is wanted.
        for (_, stop) in calls.lock().unwrap_or_else(PoisonError::into_inner).iter() {
            stop.store(true, Ordering::Relaxed);
        }
        drop(sender);
    });
}

fn say(output: &Mutex<impl Write>, m: &Json) {
    let mut line = m.encode();
    line.push('\n');
    let mut out = output.lock().unwrap_or_else(PoisonError::into_inner);
    // A client that reads no more has closed the input too.
    let _ = out.write_all(line.as_bytes()).and_then(|()| out.flush());
}

enum Heard {
    Answer(Json),
    Nothing,
    Cancel(String),
    Call { id: Json, modern: bool, tool: &'static Tool, args: Value },
}

/// The `id` of a request: a text or a whole number.
fn id_of(v: &Value) -> Option<Json> {
    match v {
        Value::Int(n) => Some(Json::Num(*n)),
        Value::Str(s) => Some(Json::Str(s.clone())),
        _ => None,
    }
}

fn is_object(v: &Value) -> bool {
    matches!(v, Value::Obj(_))
}

fn hear(text: &str) -> Heard {
    let m = match parse(text) {
        Ok(m) => m,
        Err(e) => return Heard::Answer(mistake(None, -32700, &e, None)),
    };
    let id = id_of(m.get("id"));
    let method = m.get("method").as_str().unwrap_or_default();
    let has_id = matches!(&m, Value::Obj(fields) if fields.iter().any(|(k, _)| k == "id"));
    if m.get("jsonrpc").as_str() != Some("2.0") || method.is_empty() || (has_id && id.is_none()) {
        return Heard::Answer(mistake(id, -32600, "This is no request.", None));
    }
    let params = m.get("params");
    let Some(id) = id else {
        if method == "notifications/cancelled" {
            return id_of(params.get("requestId")).map_or(Heard::Nothing, |id| Heard::Cancel(id.encode()));
        }
        return Heard::Nothing;
    };
    if !params.is_null() && !is_object(params) {
        return Heard::Answer(mistake(Some(id), -32602, "`params` is no object.", None));
    }
    let meta = params.get("_meta");
    let version = meta.get("io.modelcontextprotocol/protocolVersion").as_str();
    let modern = version.is_some();
    if version.is_some_and(|v| v != MODERN) {
        let data = Json::Obj(vec![("supported", supported()), ("requested", Json::str(version.unwrap_or_default()))]);
        return Heard::Answer(mistake(Some(id), -32022, "Unsupported protocol version", Some(data)));
    }
    if (modern || method == "server/discover") && !(modern && is_object(meta.get("io.modelcontextprotocol/clientCapabilities"))) {
        let why = "`_meta` needs `io.modelcontextprotocol/protocolVersion` and `io.modelcontextprotocol/clientCapabilities`.";
        return Heard::Answer(mistake(Some(id), -32602, why, None));
    }
    let introduced = |mut fields: Vec<(&'static str, Json)>| {
        fields.push(("capabilities", Json::Obj(vec![("tools", Json::Obj(Vec::new()))])));
        fields.push(("instructions", Json::str(ABOUT)));
        fields
    };
    let (result, keep) = match (method, modern) {
        ("server/discover", _) => (introduced(vec![("supportedVersions", supported())]), true),
        ("initialize", false) => {
            let asked = params.get("protocolVersion").as_str().unwrap_or_default();
            let version = OLDER.iter().find(|v| **v == asked).unwrap_or(&OLDER[0]);
            (introduced(vec![("protocolVersion", Json::str(*version)), ("serverInfo", itself())]), false)
        }
        ("ping", false) => (Vec::new(), false),
        ("tools/list", _) if params.get("cursor").is_null() => (vec![("tools", Json::Arr(TOOLS.iter().map(shown).collect()))], true),
        ("tools/list", _) => return Heard::Answer(mistake(Some(id), -32602, "There is no such cursor.", None)),
        ("tools/call", _) => {
            let name = params.get("name").as_str().unwrap_or_default();
            return match TOOLS.iter().find(|t| t.name == name) {
                Some(tool) => Heard::Call { id, modern, tool, args: params.get("arguments").clone() },
                None => Heard::Answer(mistake(Some(id), -32602, &format!("There is no tool `{name}`."), None)),
            };
        }
        _ => return Heard::Answer(mistake(Some(id), -32601, "There is no such method.", None)),
    };
    Heard::Answer(answer(id, modern, result, keep.then_some(3_600_000)))
}

fn supported() -> Json {
    Json::Arr(vec![Json::str(MODERN)])
}

fn itself() -> Json {
    Json::Obj(vec![("name", Json::str("vow")), ("version", Json::str(env!("CARGO_PKG_VERSION")))])
}

fn shown(t: &Tool) -> Json {
    let member = |(name, kind, about, _): &(&str, &'static str, &'static str, bool)| {
        let mut fields = vec![("type", Json::str(*kind)), ("description", Json::str(*about))];
        match *kind {
            "integer" => fields.push(("minimum", Json::Num(1))),
            "array" => fields.push(("items", Json::Obj(vec![("type", Json::str("string"))]))),
            _ => {}
        }
        (name.to_string(), Json::Obj(fields))
    };
    let needed = t.takes.iter().filter(|(.., needed)| *needed).map(|(name, ..)| Json::str(*name)).collect();
    let schema = Json::Obj(vec![
        ("type", Json::str("object")),
        ("properties", Json::Map(t.takes.iter().map(member).collect())),
        ("required", Json::Arr(needed)),
        ("additionalProperties", Json::Bool(false)),
    ]);
    let hints = Json::Obj(vec![("readOnlyHint", Json::Bool(t.only_reads)), ("openWorldHint", Json::Bool(false))]);
    Json::Obj(vec![
        ("name", Json::str(t.name)),
        ("title", Json::str(t.title)),
        ("description", Json::str(t.about)),
        ("inputSchema", schema),
        ("annotations", hints),
    ])
}

/// The answer to a request. `keep`: for how many milliseconds a client need not ask again.
fn answer(id: Json, modern: bool, mut result: Vec<(&'static str, Json)>, keep: Option<i64>) -> Json {
    if modern {
        result.push(("resultType", Json::str("complete")));
        if let Some(ms) = keep {
            result.extend([("ttlMs", Json::Num(ms)), ("cacheScope", Json::str("public"))]);
        }
        result.push(("_meta", Json::Obj(vec![("io.modelcontextprotocol/serverInfo", itself())])));
    }
    Json::Obj(vec![("jsonrpc", Json::str("2.0")), ("id", id), ("result", Json::Obj(result))])
}

fn mistake(id: Option<Json>, code: i64, why: &str, data: Option<Json>) -> Json {
    let mut error = vec![("code", Json::Num(code)), ("message", Json::str(why))];
    error.extend(data.map(|d| ("data", d)));
    let mut m = vec![("jsonrpc", Json::str("2.0"))];
    m.extend(id.map(|id| ("id", id)));
    m.push(("error", Json::Obj(error)));
    Json::Obj(m)
}

struct Runner {
    vow: PathBuf,
    /// The files of calls are in here.
    dir: PathBuf,
    limit: Duration,
}

impl Runner {
    /// What the tool gives, or why it did not work, which the model reads as well.
    fn call(&self, tool: &Tool, args: &Value, stop: &AtomicBool) -> Vec<(&'static str, Json)> {
        let (text, failed) = match self.arguments(tool, args).and_then(|a| self.run(&a, stop)) {
            Ok(text) => (text, false),
            Err(why) => (why, true),
        };
        let mut result = vec![("content", Json::Arr(vec![Json::Obj(vec![("type", Json::str("text")), ("text", Json::Str(text))])]))];
        if failed {
            result.push(("isError", Json::Bool(true)));
        }
        result
    }

    /// The arguments of the command for those of the tool.
    fn arguments(&self, tool: &Tool, args: &Value) -> Result<Vec<String>, String> {
        let given: &[(String, Value)] = match args {
            Value::Obj(fields) => fields,
            Value::Null => &[],
            _ => return Err("The arguments are no object.".into()),
        };
        let names = || tool.takes.iter().map(|(name, ..)| *name).collect::<Vec<_>>().join(", ");
        for (name, value) in given {
            let Some((_, kind, ..)) = tool.takes.iter().find(|(n, ..)| n == name) else {
                return Err(format!("`{}` has no argument `{name}`; it takes {}.", tool.name, names()));
            };
            let right = match *kind {
                "string" => value.as_str().is_some(),
                "integer" => value.as_int().is_some_and(|n| n >= 1),
                _ => matches!(value, Value::Arr(items) if items.iter().all(|i| i.as_str().is_some())),
            };
            if !right && !value.is_null() {
                return Err(format!(
                    "`{name}` has to be {}.",
                    match *kind {
                        "string" => "a text",
                        "integer" => "a whole number from 1",
                        _ => "a list of texts",
                    }
                ));
            }
        }
        let file = args.get("file").as_str().map(|f| self.file(f, tool.name == "query")).transpose()?;
        let mut out = vec![tool.name.to_string()];
        match tool.name {
            "guide" => {
                let topics: Vec<&str> = args.get("topics").items().iter().filter_map(Value::as_str).collect();
                if let Some(bad) = topics.iter().find(|t| t.starts_with('-') || t.is_empty()) {
                    return Err(format!("There is no part `{bad}`.\n{}", guide::list()));
                }
                match topics.as_slice() {
                    [] => out.push("--list".into()),
                    all => out.extend(all.iter().map(|t| t.to_string())),
                }
            }
            "test" => {
                out.extend(file);
                if let Some(f) = args.get("filter").as_str() {
                    // No name has a `-`, and the command could take it for an option.
                    if f.starts_with('-') {
                        return Err(format!("No test has `{f}` in its name."));
                    }
                    out.extend(["--filter".into(), f.into()]);
                }
            }
            _ => {
                let Some(file) = file else { return Err("`file` is missing.".into()) };
                if tool.name == "query" {
                    match args.get("line").as_int() {
                        Some(line) => {
                            let column = args.get("column").as_int().unwrap_or_else(|| self.first_column(&file, line));
                            out.extend([file, "--at".into(), format!("{line}:{column}")]);
                        }
                        None => out.extend([file, "--symbols".into()]),
                    }
                } else {
                    out.push(file);
                }
            }
        }
        Ok(out)
    }

    /// The path of a file that a client may name: a `.vow` file inside the directory of the server, also when it is reached through links.
    /// What the file imports is checked by the command, which has the directory in [`load::ONLY_IN_VAR`].
    fn file(&self, name: &str, library: bool) -> Result<String, String> {
        let path = self.dir.join(name);
        if library && name.starts_with(load::LIBRARY) && !name.contains("..") && !path.exists() {
            return Ok(name.into());
        }
        let outside = || format!("{name} is not in the directory of the server, {}.", self.dir.display());
        if load::on_another_disk(Path::new(name), &self.dir) {
            return Err(outside());
        }
        let whole = disk::canonicalize(&path).map_err(|e| format!("cannot read {name}: {e}"))?;
        let Ok(inside) = whole.strip_prefix(&self.dir) else { return Err(outside()) };
        if inside.extension().is_none_or(|e| e != "vow") || !whole.is_file() {
            return Err(format!("{name} is no .vow file."));
        }
        let Some(inside) = inside.to_str() else { return Err(format!("{name} is not valid UTF-8.")) };
        Ok(if inside.starts_with('-') { format!("./{inside}") } else { inside.into() })
    }

    /// Where the text of a line begins, for a client that names only the line.
    fn first_column(&self, file: &str, line: i64) -> i64 {
        let text = disk::read_to_string(self.dir.join(file)).unwrap_or_default();
        let line = usize::try_from(line - 1).ok().and_then(|n| text.lines().nth(n)).unwrap_or_default();
        line.chars().take_while(|c| c.is_whitespace()).count() as i64 + 1
    }

    /// Runs the command. What it says is right for the client also when it found mistakes (status 1); a wrong use is a failure.
    fn run(&self, args: &[String], stop: &AtomicBool) -> Result<String, String> {
        let mut command = Command::new(&self.vow);
        command
            .args(args)
            .env(load::ONLY_IN_VAR, &self.dir)
            .current_dir(&self.dir)
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped());
        let mut child = command.spawn().map_err(|e| format!("vow cannot be started: {e}"))?;
        let (out, err) = (child.stdout.take(), child.stderr.take());
        let start = Instant::now();
        std::thread::scope(|scope| {
            let out = scope.spawn(move || out.map(kept).unwrap_or_default());
            let err = scope.spawn(move || err.map(kept).unwrap_or_default());
            let mut pause = Duration::from_micros(500);
            let status = loop {
                let why = match child.try_wait() {
                    Ok(Some(status)) => break Ok(status),
                    Ok(None) if stop.load(Ordering::Relaxed) => "cancelled".to_string(),
                    Ok(None) if start.elapsed() >= self.limit => {
                        format!(
                            "`vow {}` was ended after {} s; `--timeout` of `vow mcp` allows more.",
                            args.join(" "),
                            self.limit.as_secs()
                        )
                    }
                    Ok(None) => {
                        std::thread::sleep(pause);
                        pause = (pause * 2).min(Duration::from_millis(20));
                        continue;
                    }
                    Err(e) => format!("cannot wait for vow: {e}"),
                };
                let _ = child.kill();
                let _ = child.wait();
                break Err(why);
            };
            let parts = [out.join().unwrap_or_default(), err.join().unwrap_or_default()];
            let mut text = String::new();
            for (part, more) in parts {
                text.push_str(&part);
                if more > 0 {
                    text.push_str(&format!("\n.. and {more} bytes more: `vow {}` prints all.\n", args.join(" ")));
                }
            }
            let status = status?;
            match status.code() {
                Some(0 | 1) => Ok(text),
                Some(_) => Err(text),
                None => Err(format!("{text}\nvow was ended from outside: {status}")),
            }
        })
    }
}

/// The beginning of what a command prints, up to the end of a line, and how much there is behind it. All of it is read, so that the
/// command can end.
fn kept(mut from: impl Read) -> (String, u64) {
    let mut bytes = Vec::new();
    let _ = from.by_ref().take(MOST as u64 + 1).read_to_end(&mut bytes);
    let rest = std::io::copy(&mut from, &mut std::io::sink()).unwrap_or(0);
    if bytes.len() <= MOST {
        return (String::from_utf8_lossy(&bytes).into_owned(), 0);
    }
    let end = bytes.iter().rposition(|b| *b == b'\n').map_or(MOST, |i| i + 1);
    (String::from_utf8_lossy(&bytes[..end]).into_owned(), (bytes.len() - end) as u64 + rest)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_output_ends_at_a_line() {
        let line = "a line\n";
        let text = line.repeat(MOST / line.len() + 100);
        let (start, more) = kept(text.as_bytes());
        assert!(start.ends_with(line) && start.len() <= MOST + 1);
        assert_eq!(start.len() as u64 + more, text.len() as u64);
        assert_eq!(kept(&b"short"[..]), ("short".into(), 0));
        // One line without an end is cut, also inside a character.
        let (start, more) = kept("ä".repeat(MOST).as_bytes());
        assert_eq!((start.chars().count(), more), (MOST / 2, MOST as u64));
    }

    /// A client can name nothing outside of the directory, and nothing that is no program. Imports: `crates/cli/tests/mcp.rs`.
    #[test]
    fn files_outside() {
        let dir = std::env::temp_dir().join(format!("vow-mcp-{}", std::process::id()));
        let inside = dir.join("inside");
        std::fs::create_dir_all(&inside).expect("dir");
        for f in ["secret.vow", "inside/a.vow", "inside/-b.vow", "inside/notes.txt"] {
            std::fs::write(dir.join(f), "").expect("write");
        }
        #[cfg(unix)]
        std::os::unix::fs::symlink(dir.join("secret.vow"), inside.join("link.vow")).expect("link");
        #[cfg(windows)]
        std::os::windows::fs::symlink_file(dir.join("secret.vow"), inside.join("link.vow")).expect("link");
        let r = Runner { vow: PathBuf::new(), dir: disk::canonicalize(&inside).expect("dir"), limit: Duration::ZERO };
        assert_eq!(r.file("a.vow", false).as_deref(), Ok("a.vow"));
        assert_eq!(r.file("-b.vow", false).as_deref(), Ok("./-b.vow"));
        assert_eq!(r.file(&inside.join("a.vow").to_string_lossy(), false).as_deref(), Ok("a.vow"));
        assert_eq!(r.file("std/vec.vow", true).as_deref(), Ok("std/vec.vow"));
        for f in ["../secret.vow", "link.vow", "notes.txt", ".", "", "gone.vow", "std/vec.vow", "/etc/passwd", "a.vow\0"] {
            assert!(r.file(f, false).is_err(), "{f}");
        }
        assert!(r.file("std/../../secret.vow", true).is_err());
        // Nobody is asked about another machine, whose answer could take long and which would hear who asks.
        #[cfg(windows)]
        for f in ["//192.0.2.1/a/b.vow", r"\\192.0.2.1\a\b.vow", r"\\?\UNC\192.0.2.1\a\b.vow", r"\\.\pipe\b.vow", r"q:\b.vow", "q:b.vow"] {
            let start = Instant::now();
            assert!(r.file(f, false).is_err_and(|e| e.contains("not in the directory")), "{f}");
            assert!(start.elapsed() < Duration::from_millis(500), "{f}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}
