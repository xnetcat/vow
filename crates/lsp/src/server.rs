//! The language server: it speaks LSP 3.17 on standard input and output.
//!
//! One thread reads messages and notes which requests are cancelled. Another answers them, and
//! checks the open files when there is nothing to answer, one declaration at a time. A panic
//! in a request is answered with an error, one in a check is a diagnostic.

use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::io::{BufRead, Write};
use std::ops::Range;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::{Condvar, Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

use vow_core::shown::conditions;
use vow_kernel::sha256;

use crate::complete;
use crate::edits::{merged, Edits};
use crate::engine::{identity, Engine, Step};
use crate::host::{Host, NotFormatted};
use crate::json::{Json, Value};
use crate::lens::{self, Runs};
use crate::lint::{self, Finding};
use crate::names::SiteKind;
use crate::paint::{self, KINDS};
use crate::rename::{self, FileEdits};
use crate::rpc::{self, Incoming};
use crate::session::{Hover, Place, Session, Stop, Stopped, Symbol};
use crate::text::{Encoding, Lines, Place as Position};

/// Bytes of messages that wait. The client waits too when there are more.
const MAX_WAITING: usize = 64 << 20;
/// How long an answer may take while a newer text waits.
const PATIENCE: Duration = Duration::from_millis(100);

/// How long nothing has to come in before what was checked is compared with its text (docs/LANGUAGE.md 9.6).
const PAUSE: Duration = Duration::from_millis(300);
/// The declarations that a search in the workspace returns.
const MAX_FOUND: usize = 1000;
/// In a debug build, a request with this method, the check of a declaration with this name, and
/// with `text WORD` the front end at a file with that word panics. For tests.
const PANIC_VAR: &str = "VOW_TEST_LSP_PANIC";

// Errors of the protocol.
const INVALID_REQUEST: i64 = -32600;
const METHOD_NOT_FOUND: i64 = -32601;
const INVALID_PARAMS: i64 = -32602;
const INTERNAL: i64 = -32603;
const PARSE: i64 = -32700;
const NOT_INITIALIZED: i64 = -32002;
const REQUEST_FAILED: i64 = -32803;
const MODIFIED: i64 = -32801;
const CANCELLED: i64 = -32800;

/// The kind of the action that applies every fix of `vow lint`.
const FIX_ALL: &str = "source.fixAll.vow";

/// What the two threads share.
#[derive(Default)]
struct Shared {
    waiting: Mutex<Waiting>,
    /// Something came in, or was taken out.
    changed: Condvar,
}

#[derive(Default)]
struct Waiting {
    messages: VecDeque<(Incoming, usize)>,
    bytes: usize,
    /// The messages among them that change a text.
    edits: usize,
    /// The requests that the client does not want any more.
    cancelled: HashSet<String>,
    /// The request that is being answered, and since when.
    asked: Option<(String, Instant)>,
    ended: bool,
}

/// Whether this message changes what other requests are about.
fn is_edit(m: &Incoming) -> bool {
    matches!(m, Incoming::Message(v, _) if matches!(v.get("method").as_str(), Some("textDocument/didChange" | "textDocument/didOpen" | "textDocument/didClose")))
}

fn key(id: &Value) -> String {
    match id {
        Value::Int(n) => n.to_string(),
        Value::Str(s) => format!("\"{s}"),
        other => format!("{other:?}"),
    }
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, Waiting> {
        self.waiting.lock().unwrap_or_else(PoisonError::into_inner)
    }

    fn read_all(&self, input: &mut impl BufRead) {
        while let Ok(Some(m)) = rpc::read(input) {
            let size = if let Incoming::Message(v, size) = &m {
                if v.get("method").as_str() == Some("$/cancelRequest") {
                    let id = key(v.at(&["params", "id"]));
                    let mut waiting = self.lock();
                    // Of a request that is done nothing has to be kept.
                    let known = |(m, _): &(Incoming, usize)| matches!(m, Incoming::Message(v, _) if key(v.get("id")) == id);
                    if waiting.messages.iter().any(known) || waiting.cancelled.contains(CURRENT) {
                        waiting.cancelled.insert(id);
                    }
                    continue;
                }
                *size
            } else {
                0
            };
            let mut waiting = self.lock();
            while waiting.bytes + size > MAX_WAITING && !waiting.messages.is_empty() {
                waiting = self.changed.wait(waiting).unwrap_or_else(PoisonError::into_inner);
            }
            waiting.bytes += size;
            waiting.edits += usize::from(is_edit(&m));
            waiting.messages.push_back((m, size));
            self.changed.notify_all();
        }
        self.lock().ended = true;
        self.changed.notify_all();
    }

    /// The next message. `None` when there is none now, or with `wait`, at the end.
    fn next(&self, wait: bool) -> Option<Incoming> {
        let mut waiting = self.lock();
        loop {
            if let Some((m, size)) = waiting.messages.pop_front() {
                waiting.bytes -= size;
                waiting.edits -= usize::from(is_edit(&m));
                self.changed.notify_all();
                return Some(m);
            }
            if !wait || waiting.ended {
                return None;
            }
            waiting = self.changed.wait(waiting).unwrap_or_else(PoisonError::into_inner);
        }
    }

    /// Whether nothing comes in for [`PAUSE`].
    fn pauses(&self) -> bool {
        let (waiting, since) = (self.lock(), Instant::now());
        let quiet = |w: &mut Waiting| w.messages.is_empty() && !w.ended;
        let (waiting, _) = self.changed.wait_timeout_while(waiting, PAUSE, quiet).unwrap_or_else(PoisonError::into_inner);
        waiting.messages.is_empty() && !waiting.ended && since.elapsed() >= PAUSE
    }

    /// Whether what is being done should end: nobody wants the answer any more, or without a request, somebody waits.
    fn wants_something_else(&self) -> bool {
        let waiting = self.lock();
        match &waiting.asked {
            Some((id, start)) => waiting.cancelled.contains(id) || (waiting.edits > 0 && start.elapsed() > PATIENCE),
            None => !waiting.messages.is_empty(),
        }
    }

    fn ended(&self) -> bool {
        let waiting = self.lock();
        waiting.ended && waiting.messages.is_empty()
    }
}

/// Stands in `cancelled` while a request is answered.
const CURRENT: &str = "";

/// What the client can do.
#[derive(Default)]
struct Client {
    encoding: Option<Encoding>,
    markdown: bool,
    nested_symbols: bool,
    versioned_edits: bool,
    label_offsets: bool,
    watches_files: bool,
    // What it asks for with its `initializationOptions`.
    /// Whether it has the commands `vow.run`, `vow.test` and `vow.bench` for the lenses.
    commands: bool,
    /// Whether the arguments that a call leaves out are shown, and not only types.
    arguments: bool,
    lint: bool,
}

struct Open {
    canon: PathBuf,
    version: Option<i64>,
    text: String,
}

/// An error to answer with.
struct Failure(i64, String);

impl From<Stopped> for Failure {
    fn from(_: Stopped) -> Failure {
        // The caller knows why.
        Failure(CANCELLED, String::new())
    }
}

impl From<rename::Refused> for Failure {
    fn from(r: rename::Refused) -> Failure {
        match r {
            rename::Refused::Stopped => Stopped.into(),
            rename::Refused::Because(why) => Failure(REQUEST_FAILED, why),
        }
    }
}

type Answer = Result<Json, Failure>;

/// A diagnostic of a file, for the client and to compare.
type Said = (String, Json);

struct Server<'a, W: Write> {
    session: Session,
    output: W,
    /// The client is gone.
    closed: bool,
    shared: &'a Shared,
    client: Client,
    initialized: bool,
    shut_down: bool,
    /// By URI, as the client writes it.
    open: BTreeMap<String, Open>,
    /// What each root says about each file.
    said: HashMap<PathBuf, BTreeMap<PathBuf, Vec<Said>>>,
    /// The files to lint when there is nothing else to do: those that were opened or saved.
    to_lint: Vec<PathBuf>,
    /// What was found in them, and in which text.
    linted: HashMap<PathBuf, (Rc<str>, Vec<Finding>)>,
    /// The files about which the client was told something.
    told: HashSet<PathBuf>,
    panic_on: Option<String>,
    next_id: i64,
}

/// Runs the server until the client ends it or is gone. Returns the exit status.
pub fn run(host: Box<dyn Host>, input: impl BufRead + Send + 'static, output: impl Write) -> u8 {
    let shared: &'static Shared = Box::leak(Box::default());
    // It ends with the process: nothing can take it out of a read.
    let reader = std::thread::Builder::new().name("input".into()).spawn(move || {
        let mut input = input;
        shared.read_all(&mut input);
    });
    if reader.is_err() {
        return 1;
    }
    // Nothing is started in a folder before the client names it.
    let engine = Engine::new(host, None, true);
    let panic_on = if cfg!(debug_assertions) { std::env::var(PANIC_VAR).ok() } else { None };
    let mut server = Server {
        session: Session::new(engine),
        output,
        closed: false,
        shared,
        client: Client::default(),
        initialized: false,
        shut_down: false,
        open: BTreeMap::new(),
        said: HashMap::new(),
        to_lint: Vec::new(),
        linted: HashMap::new(),
        told: HashSet::new(),
        next_id: 0,
        panic_on,
    };
    server.session.engine.panic_on = server.panic_on.clone();
    server.session.engine.give_up_when(std::sync::Arc::new(|| shared.wants_something_else()));
    server.run()
}

fn obj(fields: Vec<(&'static str, Json)>) -> Json {
    Json::Obj(fields)
}

fn num(n: usize) -> Json {
    Json::Num(i64::try_from(n).unwrap_or(i64::MAX))
}

/// `v` as it came.
fn json(v: &Value) -> Json {
    match v {
        Value::Null | Value::Float(_) => Json::Null,
        Value::Bool(b) => Json::Bool(*b),
        Value::Int(n) => Json::Num(*n),
        Value::Str(s) => Json::str(s.as_str()),
        Value::Arr(items) => Json::Arr(items.iter().map(json).collect()),
        Value::Obj(fields) => Json::Map(fields.iter().map(|(k, v)| (k.clone(), json(v))).collect()),
    }
}

/// The path of a `file:` URI.
pub fn path_of(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    // `file://host/path`: the host is this machine.
    let bytes = &rest.as_bytes()[rest.find('/')?..];
    let host = &rest[..rest.len() - bytes.len()];
    let mut out = Vec::with_capacity(bytes.len());
    let mut i = 0;
    while i < bytes.len() {
        let hex = |i: usize| bytes.get(i).and_then(|b| (*b as char).to_digit(16)).map(|d| d as u8);
        match (bytes[i], hex(i + 1), hex(i + 2)) {
            (b'%', Some(a), Some(b)) => {
                out.push(a * 16 + b);
                i += 3;
            }
            (b, ..) => {
                out.push(b);
                i += 1;
            }
        }
    }
    #[cfg(unix)]
    let path = PathBuf::from(<std::ffi::OsString as std::os::unix::ffi::OsStringExt>::from_vec(out));
    #[cfg(not(unix))]
    let path =
        PathBuf::from(if cfg!(windows) { windows_path(host, &String::from_utf8(out).ok()?) } else { String::from_utf8(out).ok()? });
    #[cfg(unix)]
    let _ = host;
    (!path.as_os_str().as_encoded_bytes().contains(&0)).then_some(path)
}

/// The path on Windows that `/c:/a` of `host` stands for: `C:\a`, or `\\host\a` on another machine. The letter of a disk is
/// written large, as the system does: editors send it either way, and it is the same file.
#[cfg(any(windows, test, not(unix)))]
fn windows_path(host: &str, path: &str) -> String {
    let own = host.is_empty() || host.eq_ignore_ascii_case("localhost");
    match path.as_bytes() {
        [b'/', disk, b':', ..] if own && disk.is_ascii_alphabetic() => {
            format!("{}{}", disk.to_ascii_uppercase() as char, path[2..].replace('/', "\\"))
        }
        _ if own => path.replace('/', "\\"),
        _ => format!(r"\\{host}{}", path.replace('/', "\\")),
    }
}

/// What follows `file://` for a path on Windows, before anything is escaped.
fn of_windows_path(path: &str) -> String {
    let slashes = |p: &str| p.replace('\\', "/");
    if let Some(share) = path.strip_prefix(r"\\?\UNC\") {
        return slashes(share);
    }
    let plain = path.strip_prefix(r"\\?\").unwrap_or(path);
    match plain.strip_prefix(r"\\") {
        Some(share) => slashes(share),
        None => format!("/{}", slashes(plain)),
    }
}

/// The URI of a path.
pub fn uri_of(path: &Path) -> String {
    let mut out = String::from("file://");
    let on_windows = if cfg!(windows) { path.to_str().map(of_windows_path) } else { None };
    let bytes = on_windows.as_ref().map_or(path.as_os_str().as_encoded_bytes(), |p| p.as_bytes());
    for b in bytes {
        if b.is_ascii_alphanumeric() || b"/-._~".contains(b) {
            out.push(*b as char);
        } else {
            out.push_str(&format!("%{b:02X}"));
        }
    }
    out
}

impl<W: Write> Server<'_, W> {
    fn run(&mut self) -> u8 {
        loop {
            while let Some(m) = self.shared.next(false) {
                if let Some(status) = self.message(m) {
                    return status;
                }
                // Before the next message, which can be about another version.
                self.publish_finished();
            }
            if self.closed || self.shared.ended() {
                return u8::from(!self.shut_down);
            }
            match self.session.engine.step() {
                Step::Idle => {
                    if let Some(path) = self.to_lint.pop() {
                        self.lint(path);
                        continue;
                    }
                    if let Some(path) = self.session.engine.uncompared() {
                        if self.shared.pauses() {
                            self.session.engine.compare(&path);
                            self.publish_finished();
                        }
                        continue;
                    }
                    // Wait for the next message.
                    if let Some(m) = self.shared.next(true) {
                        if let Some(status) = self.message(m) {
                            return status;
                        }
                        self.publish_finished();
                    }
                }
                Step::Worked => self.publish_finished(),
            }
        }
    }

    fn send(&mut self, message: Json) {
        if rpc::write(&mut self.output, &message).is_err() {
            self.closed = true;
        }
    }

    fn notify(&mut self, method: &str, params: Json) {
        self.send(obj(vec![("jsonrpc", Json::str("2.0")), ("method", Json::str(method)), ("params", params)]));
    }

    fn error(&mut self, id: Json, failure: Failure) {
        let error = obj(vec![("code", Json::Num(failure.0)), ("message", Json::str(failure.1))]);
        self.send(obj(vec![("jsonrpc", Json::str("2.0")), ("id", id), ("error", error)]));
    }

    /// Handles a message. Returns the exit status when it was the last one.
    fn message(&mut self, m: Incoming) -> Option<u8> {
        let m = match m {
            Incoming::Message(v, _) => v,
            Incoming::Broken(why) => {
                self.error(Json::Null, Failure(PARSE, format!("not a message: {why}")));
                return None;
            }
            Incoming::TooLong(size) => {
                let why = format!("a message of {size} bytes was left out: at most {} are read", rpc::MAX_MESSAGE);
                self.error(Json::Null, Failure(INVALID_REQUEST, why));
                return None;
            }
        };
        let id = m.get("id");
        let Some(method) = m.get("method").as_str() else {
            // An answer to a request of the server needs nothing. Anything else is none.
            let answer = !id.is_null() && matches!(&m, Value::Obj(f) if f.iter().any(|(k, _)| k == "result" || k == "error"));
            if !answer {
                self.error(json(id), Failure(INVALID_REQUEST, "expected an object with a `method`".into()));
            }
            return None;
        };
        let params = m.get("params");
        if id.is_null() {
            if method == "exit" {
                return Some(u8::from(!self.shut_down));
            }
            if self.initialized && !self.shut_down {
                let done = catch_unwind(AssertUnwindSafe(|| self.notification(method, params)));
                if done.is_err() {
                    let text = format!("internal error in `{method}`");
                    self.notify("window/logMessage", obj(vec![("type", Json::Num(1)), ("message", Json::Str(text))]));
                }
            }
            return None;
        }
        let answer = self.request(&key(id), method, params);
        match answer {
            Ok(result) => self.send(obj(vec![("jsonrpc", Json::str("2.0")), ("id", json(id)), ("result", result)])),
            Err(failure) => self.error(json(id), failure),
        }
        None
    }

    fn request(&mut self, id: &str, method: &str, params: &Value) -> Answer {
        if self.shut_down {
            return Err(Failure(INVALID_REQUEST, "the server is shut down".into()));
        }
        if method == "initialize" {
            if self.initialized {
                return Err(Failure(INVALID_REQUEST, "the server is initialized already".into()));
            }
            return Ok(self.initialize(params));
        }
        if !self.initialized {
            return Err(Failure(NOT_INITIALIZED, "expected `initialize` first".into()));
        }
        if method == "shutdown" {
            self.shut_down = true;
            return Ok(Json::Null);
        }
        let shared = self.shared;
        if shared.lock().cancelled.remove(id) {
            return Err(Failure(CANCELLED, "cancelled".into()));
        }
        shared.lock().cancelled.insert(CURRENT.into());
        shared.lock().asked = Some((id.into(), Instant::now()));
        self.session.engine.take_given_up();
        let cancelled = || shared.lock().cancelled.contains(id);
        let stop = || shared.wants_something_else();
        let answer = catch_unwind(AssertUnwindSafe(|| {
            if self.panic_on.as_deref() == Some(method) {
                panic!("asked for by {PANIC_VAR}");
            }
            self.answer(method, params, &stop)
        }));
        let answer = match answer {
            Ok(Ok(_)) if self.session.engine.take_given_up() => Ok(Err(Failure(CANCELLED, String::new()))),
            other => other,
        };
        let answer = match answer {
            Ok(Err(Failure(CANCELLED, _))) if cancelled() => Err(Failure(CANCELLED, "cancelled".into())),
            Ok(Err(Failure(CANCELLED, _))) => Err(Failure(MODIFIED, "the text changed".into())),
            Ok(a) => a,
            Err(_) => Err(Failure(INTERNAL, format!("internal error in `{method}`"))),
        };
        let mut waiting = shared.lock();
        waiting.asked = None;
        waiting.cancelled.remove(CURRENT);
        waiting.cancelled.remove(id);
        // The rest is about requests that wait, or that were answered when it came.
        if waiting.messages.is_empty() {
            waiting.cancelled.clear();
        }
        answer
    }

    fn initialize(&mut self, params: &Value) -> Json {
        self.initialized = true;
        let can = params.get("capabilities");
        let has = |path: &[&str]| can.at(path).as_bool() == Some(true);
        let encodings: Vec<&str> = can.at(&["general", "positionEncodings"]).items().iter().filter_map(Value::as_str).collect();
        // Bytes are what the compiler counts.
        let encoding = [Encoding::Utf8, Encoding::Utf32].into_iter().find(|e| encodings.contains(&e.name())).unwrap_or(Encoding::Utf16);
        let formats = can.at(&["textDocument", "hover", "contentFormat"]).items();
        self.client = Client {
            encoding: Some(encoding),
            markdown: formats.is_empty() || formats.iter().any(|f| f.as_str() == Some("markdown")),
            nested_symbols: has(&["textDocument", "documentSymbol", "hierarchicalDocumentSymbolSupport"]),
            versioned_edits: has(&["workspace", "workspaceEdit", "documentChanges"]),
            label_offsets: has(&["textDocument", "signatureHelp", "signatureInformation", "parameterInformation", "labelOffsetSupport"]),
            watches_files: has(&["workspace", "didChangeWatchedFiles", "dynamicRegistration"]),
            commands: params.at(&["initializationOptions", "commands"]).as_bool() == Some(true),
            arguments: params.at(&["initializationOptions", "hints"]).as_str() == Some("all"),
            lint: params.at(&["initializationOptions", "lint"]).as_bool() != Some(false),
        };
        let folders = params.get("workspaceFolders").items().iter().filter_map(|f| f.get("uri").as_str());
        let mut folders: Vec<PathBuf> = folders.filter_map(path_of).collect();
        if folders.is_empty() {
            let root = params.get("rootUri").as_str().and_then(path_of);
            folders.extend(root.or_else(|| params.get("rootPath").as_str().map(PathBuf::from)));
        }
        self.session.folders = folders.iter().map(|f| identity(f)).collect();
        let cache = self.session.engine.host().cache_dir(self.session.folders.first().map(PathBuf::as_path));
        if let Err(why) = self.session.engine.set_cache(cache.as_deref()) {
            let text = Json::Str(format!("vow: {why}"));
            self.notify("window/logMessage", obj(vec![("type", Json::Num(2)), ("message", text)]));
        }

        let yes = || Json::Bool(true);
        let list = |items: &[&str]| Json::Arr(items.iter().map(|i| Json::str(*i)).collect());
        let rename = has(&["textDocument", "rename", "prepareSupport"]);
        let legend = obj(vec![
            ("tokenTypes", Json::Arr(KINDS.iter().map(|k| Json::str(k.1)).collect())),
            ("tokenModifiers", list(&["declaration"])),
        ]);
        let folders = obj(vec![("supported", yes()), ("changeNotifications", yes())]);
        let sync = vec![("openClose", yes()), ("change", Json::Num(2)), ("save", obj(vec![("includeText", Json::Bool(false))]))];
        let mut capabilities = vec![
            ("positionEncoding", Json::str(encoding.name())),
            ("textDocumentSync", obj(sync)),
            ("hoverProvider", yes()),
            ("definitionProvider", yes()),
            ("referencesProvider", yes()),
            ("documentSymbolProvider", yes()),
            ("workspaceSymbolProvider", yes()),
            ("completionProvider", obj(vec![("triggerCharacters", list(&["."]))])),
            ("signatureHelpProvider", obj(vec![("triggerCharacters", list(&["(", ","]))])),
            ("renameProvider", if rename { obj(vec![("prepareProvider", yes())]) } else { yes() }),
            ("documentFormattingProvider", yes()),
            ("semanticTokensProvider", obj(vec![("legend", legend), ("full", yes()), ("range", yes())])),
            ("codeActionProvider", obj(vec![("codeActionKinds", list(&["quickfix", FIX_ALL]))])),
            ("inlayHintProvider", yes()),
            ("workspace", obj(vec![("workspaceFolders", folders)])),
        ];
        if self.client.commands {
            capabilities.push(("codeLensProvider", obj(Vec::new())));
        }
        let info = obj(vec![("name", Json::str("vow lsp")), ("version", Json::str(env!("CARGO_PKG_VERSION")))]);
        obj(vec![("capabilities", obj(capabilities)), ("serverInfo", info)])
    }

    fn encoding(&self) -> Encoding {
        self.client.encoding.unwrap_or(Encoding::Utf16)
    }

    fn notification(&mut self, method: &str, params: &Value) {
        let uri = params.at(&["textDocument", "uri"]).as_str().unwrap_or_default();
        let version = params.at(&["textDocument", "version"]).as_int();
        match method {
            "initialized" if self.client.watches_files => {
                let watchers = ["**/*.vow", "**/vow.pkg", "**/vow.lock"].map(|g| obj(vec![("globPattern", Json::str(g))]));
                let method = "workspace/didChangeWatchedFiles";
                let options = obj(vec![("watchers", Json::Arr(watchers.into()))]);
                let one = obj(vec![("id", Json::str("files")), ("method", Json::str(method)), ("registerOptions", options)]);
                self.next_id += 1;
                let id = Json::Str(format!("vow-{}", self.next_id));
                let params = obj(vec![("registrations", Json::Arr(vec![one]))]);
                self.send(obj(vec![
                    ("jsonrpc", Json::str("2.0")),
                    ("id", id),
                    ("method", Json::str("client/registerCapability")),
                    ("params", params),
                ]));
            }
            "textDocument/didOpen" => {
                let (Some(path), Some(text)) = (path_of(uri), params.at(&["textDocument", "text"]).as_str()) else { return };
                let canon = identity(&path);
                self.lint_later(&canon);
                self.open.insert(uri.to_string(), Open { canon, version, text: text.to_string() });
                self.text_changed(uri);
            }
            "textDocument/didChange" => {
                let encoding = self.encoding();
                let Some(open) = self.open.get_mut(uri) else { return };
                for change in params.get("contentChanges").items() {
                    let Some(new) = change.get("text").as_str() else { continue };
                    if change.get("range").is_null() {
                        open.text = new.to_string();
                        continue;
                    }
                    let lines = Lines::new(&open.text);
                    let at = |end: &str| offset(&lines, &open.text, change.at(&["range", end]), encoding);
                    if let (Some(a), Some(b)) = (at("start"), at("end")) {
                        open.text.replace_range(a.min(b)..b.max(a), new);
                    }
                }
                open.version = version;
                self.text_changed(uri);
            }
            "textDocument/didSave" => {
                if let Some(canon) = self.open.get(uri).map(|o| o.canon.clone()) {
                    self.session.engine.saved(&canon);
                    self.lint_later(&canon);
                }
            }
            "textDocument/didClose" => {
                let Some(closed) = self.open.remove(uri) else { return };
                // The same file can be open under another name.
                if let Some(other) = self.open.iter().find(|(_, o)| o.canon == closed.canon).map(|(u, _)| u.clone()) {
                    return self.text_changed(&other);
                }
                self.session.engine.close(&closed.canon);
                self.linted.remove(&closed.canon);
                self.to_lint.retain(|p| *p != closed.canon);
                let files: Vec<PathBuf> = self.said.remove(&closed.canon).unwrap_or_default().into_keys().chain([closed.canon]).collect();
                for f in files {
                    self.tell(&f);
                }
            }
            "workspace/didChangeWatchedFiles" => self.session.engine.changed(true),
            "workspace/didChangeWorkspaceFolders" => {
                let paths = |key: &str| -> Vec<PathBuf> {
                    let uris = params.at(&["event", key]).items().iter().filter_map(|f| f.get("uri").as_str());
                    uris.filter_map(path_of).map(|p| identity(&p)).collect()
                };
                let removed = paths("removed");
                self.session.folders.retain(|f| !removed.contains(f));
                self.session.folders.extend(paths("added"));
            }
            _ => {}
        }
    }

    /// Gives the engine the text of `uri`.
    fn text_changed(&mut self, uri: &str) {
        if let Some(o) = self.open.get(uri) {
            let (canon, shown) = (o.canon.clone(), o.canon.to_string_lossy().into_owned());
            self.session.engine.set_text(&canon, &shown, o.text.as_str().into());
            // A new version with the old text: the client waits for its diagnostics all the same.
            if !self.session.engine.is_pending(&canon) {
                self.tell(&canon);
            }
        }
    }

    // ---- diagnostics ----

    fn publish_finished(&mut self) {
        for root in self.session.engine.take_finished() {
            self.publish(&root);
        }
    }

    /// Whether `canon` is a file of the library that [`Self::uri`] wrote. The directory with them can be behind a link.
    fn is_copy(&self, canon: &Path) -> bool {
        self.session.engine.host().library_dir().is_some_and(|d| canon.starts_with(identity(&d)))
    }

    /// Tells the client what the analysis of `root` found.
    fn publish(&mut self, root: &Path) {
        let Some(analysis) = self.session.engine.analysis(root).cloned() else { return };
        // A copy of the library is no program of the user's.
        let library = self.is_copy(root);
        let mut by_file: BTreeMap<PathBuf, Vec<Said>> = BTreeMap::new();
        for d in analysis.diags.iter().filter(|_| !library) {
            let Some(file) = analysis.loaded.files.iter().find(|f| f.file == d.span.file).filter(|f| !f.library) else { continue };
            let Some(path) = self.session.engine.path(file.file).map(Path::to_path_buf) else { continue };
            let (message, notes) = self.session.engine.host().shown(d, Some(&file.text));
            let whole = [&message].into_iter().chain(&notes).map(String::as_str).collect::<Vec<_>>().join("\n");
            let lines = self.session.lines(&file.text);
            let range = d.span.start as usize..d.span.end as usize;
            let data = obj(vec![("message", Json::Str(message)), ("notes", Json::Arr(notes.into_iter().map(Json::Str).collect()))]);
            let said = obj(vec![
                ("range", range_json(&lines, &file.text, &range, self.encoding())),
                ("severity", Json::Num(1)),
                ("code", Json::str(d.code)),
                ("source", Json::str("vow")),
                ("message", Json::Str(whole)),
                ("data", data),
            ]);
            by_file.entry(path).or_default().push((said.encode(), said));
        }
        let mut files: HashSet<PathBuf> = by_file.keys().cloned().collect();
        files.insert(root.to_path_buf());
        files.extend(self.said.insert(root.to_path_buf(), by_file).unwrap_or_default().into_keys());
        let mut files: Vec<PathBuf> = files.into_iter().collect();
        files.sort();
        for f in files {
            self.tell(&f);
        }
    }

    // ---- lint ----

    fn lint_later(&mut self, path: &Path) {
        if self.client.lint {
            self.to_lint.retain(|p| p != path);
            self.to_lint.push(path.to_path_buf());
        }
    }

    /// Lints an open file until a message comes, and then again later. What was found out before is remembered.
    fn lint(&mut self, path: PathBuf) {
        let shared = self.shared;
        let stop = || {
            let waiting = shared.lock();
            waiting.ended || !waiting.messages.is_empty()
        };
        match self.findings(&path, &stop) {
            Ok(_) => self.tell(&path),
            Err(lint::Refused::Stopped) => self.to_lint.push(path),
            Err(lint::Refused::Errors(_)) => {}
        }
    }

    /// What `vow lint` finds in the open file `path` as it is now.
    fn findings(&mut self, path: &Path, stop: Stop) -> Result<&[Finding], lint::Refused> {
        let library = self.is_copy(path);
        let Some(text) = self.session.engine.text(path).filter(|_| !library).cloned() else { return Ok(&[]) };
        if self.linted.get(path).is_none_or(|(of, _)| *of != text) {
            let rules = lint::RULES.iter().filter(|r| !r.asked).map(|r| r.name).collect();
            let files = [path.to_path_buf()];
            let found = catch_unwind(AssertUnwindSafe(|| self.session.lint(&files, &rules, &HashSet::new(), stop, None)));
            let found = found.unwrap_or_else(|_| {
                // Its trials change the text.
                self.session.engine.set_text(path, &path.to_string_lossy(), text.clone());
                Ok(Vec::new())
            });
            // The client has the diagnostics of this text already.
            for other in self.session.engine.take_finished() {
                if other != path {
                    self.publish(&other);
                }
            }
            let found = found?.into_iter().next().unwrap_or_default();
            if found.too_much {
                let text = Json::Str(format!("{}: {}", path.display(), lint::TOO_MUCH));
                self.notify("window/logMessage", obj(vec![("type", Json::Num(2)), ("message", text)]));
            }
            self.linted.insert(path.to_path_buf(), (text, found.findings));
        }
        Ok(self.linted.get(path).map_or(&[], |l| &l.1))
    }

    /// The findings in `file` as diagnostics, if they are about its present text.
    fn told_by_lint(&mut self, file: &Path) -> Vec<Json> {
        let Some(text) = self.session.engine.text(file).cloned() else { return Vec::new() };
        let lines = self.session.lines(&text);
        let encoding = self.encoding();
        let Some((_, found)) = self.linted.get(file).filter(|(of, _)| *of == text) else { return Vec::new() };
        let one = |f: &Finding| {
            let whole = f.help.iter().fold(f.message.clone(), |m, h| format!("{m}\n{h}"));
            let notes = f.help.iter().map(|h| Json::str(h.as_str())).collect();
            let mut said = vec![
                ("range", range_json(&lines, &text, &f.at, encoding)),
                ("severity", Json::Num(2)),
                ("code", Json::str(f.rule)),
                ("source", Json::str("vow lint")),
                ("message", Json::Str(whole)),
                ("data", obj(vec![("message", Json::str(f.message.as_str())), ("notes", Json::Arr(notes))])),
            ];
            if f.rule.starts_with("unused") {
                // Editors show it paler.
                said.push(("tags", Json::Arr(vec![Json::Num(1)])));
            }
            obj(said)
        };
        found.iter().map(one).collect()
    }

    /// Sends what all roots say about `file`. The words of a root that is being checked again
    /// can be about an old text, and count only for itself.
    fn tell(&mut self, file: &Path) {
        let found = self.told_by_lint(file);
        let mut all: Vec<&Said> = Vec::new();
        let roots = self.said.iter().filter(|(root, _)| *root == file || !self.session.engine.is_pending(root));
        let mut roots: Vec<_> = roots.filter_map(|(root, said)| Some((root != file, root, said.get(file)?))).collect();
        roots.sort_by_key(|r| (r.0, r.1));
        for said in roots.into_iter().flat_map(|r| r.2) {
            if all.iter().all(|a| a.0 != said.0) {
                all.push(said);
            }
        }
        let uris: Vec<(String, Option<i64>)> =
            self.open.iter().filter(|(_, o)| o.canon == file).map(|(u, o)| (u.clone(), o.version)).collect();
        let is_open = !uris.is_empty();
        if all.is_empty() && !is_open && !self.told.contains(file) {
            return;
        }
        let list: Vec<Json> = all.into_iter().map(|s| s.1.clone()).chain(found).collect();
        if list.is_empty() {
            self.told.remove(file);
        } else {
            self.told.insert(file.to_path_buf());
        }
        let uris = if is_open { uris } else { vec![(uri_of(file), None)] };
        for (uri, version) in uris {
            let mut params = vec![("uri", Json::Str(uri)), ("diagnostics", Json::Arr(list.clone()))];
            params.extend(version.map(|v| ("version", Json::Num(v))));
            self.notify("textDocument/publishDiagnostics", obj(params));
        }
    }

    // ---- requests ----

    fn answer(&mut self, method: &str, params: &Value, stop: Stop) -> Answer {
        if method == "workspace/symbol" {
            let found = self.session.workspace_symbols(params.get("query").as_str().unwrap_or_default(), MAX_FOUND, stop)?;
            let all = found.into_iter().map(|(s, place)| self.symbol_information(&s, &place));
            return Ok(Json::Arr(all.collect()));
        }
        let known = [
            "textDocument/hover",
            "textDocument/definition",
            "textDocument/references",
            "textDocument/documentSymbol",
            "textDocument/completion",
            "textDocument/signatureHelp",
            "textDocument/prepareRename",
            "textDocument/rename",
            "textDocument/formatting",
            "textDocument/semanticTokens/full",
            "textDocument/semanticTokens/range",
            "textDocument/codeAction",
            "textDocument/inlayHint",
            "textDocument/codeLens",
        ];
        if !known.contains(&method) {
            return Err(Failure(METHOD_NOT_FOUND, format!("`{method}` is not supported")));
        }
        let Some(uri) = params.at(&["textDocument", "uri"]).as_str() else {
            return Err(Failure(INVALID_PARAMS, "expected `textDocument.uri`".into()));
        };
        let Some(open) = self.open.get(uri) else {
            return Err(Failure(INVALID_PARAMS, format!("`{uri}` is not open")));
        };
        let path = open.canon.clone();
        let Some(text) = self.session.engine.text(&path).cloned() else { return Ok(Json::Null) };
        let names = self.session.names(&text);
        let lines = self.session.lines(&text);
        let encoding = self.encoding();
        let range = |r: &Range<usize>| range_json(&lines, &text, r, encoding);
        let at = || {
            let at = offset(&lines, &text, params.get("position"), encoding);
            at.ok_or_else(|| Failure(INVALID_PARAMS, "expected a `position`".into()))
        };
        let markup = |client: &Client, code: &str, comment: &str| {
            let (kind, value) = match (client.markdown, comment) {
                (true, "") => ("markdown", format!("```vow\n{code}\n```")),
                (true, c) => ("markdown", format!("```vow\n{code}\n```\n\n{c}")),
                (false, "") => ("plaintext", code.to_string()),
                (false, c) => ("plaintext", format!("{code}\n\n{c}")),
            };
            obj(vec![("kind", Json::str(kind)), ("value", Json::Str(value))])
        };
        match method {
            "textDocument/hover" => {
                let hover = self.session.hover(&path, at()?, stop)?;
                // A declaration is shown as it is written.
                let code = |h: &Hover| if h.declaration { h.code.clone() } else { conditions(&h.code) };
                Ok(hover.map_or(Json::Null, |h| {
                    obj(vec![("contents", markup(&self.client, &code(&h), &h.comment)), ("range", range(&h.range))])
                }))
            }
            "textDocument/definition" => {
                let places = self.session.definition(&path, at()?, stop)?;
                Ok(Json::Arr(places.iter().filter_map(|p| self.location(p)).collect()))
            }
            "textDocument/references" => {
                let declaration = params.at(&["context", "includeDeclaration"]).as_bool() != Some(false);
                let (places, uncovered) = self.session.references(&path, at()?, declaration, stop)?;
                if let Some(first) = uncovered.first() {
                    // The answer has no place for this.
                    let others = if uncovered.len() == 1 { String::new() } else { format!(" (and {} other files)", uncovered.len() - 1) };
                    let text = format!(
                        "The references in `{}`{others} are not known, because its program does not load: {}",
                        first.file.display(),
                        first.why
                    );
                    self.notify("window/showMessage", obj(vec![("type", Json::Num(2)), ("message", Json::Str(text))]));
                }
                Ok(Json::Arr(places.iter().filter_map(|p| self.location(p)).collect()))
            }
            "textDocument/documentSymbol" => {
                let all = Session::symbols(&names);
                if self.client.nested_symbols {
                    return Ok(Json::Arr(all.iter().map(|s| nested(s, &range)).collect()));
                }
                let all = all.into_iter().flat_map(|mut s| {
                    let children = std::mem::take(&mut s.children);
                    [s].into_iter().chain(children)
                });
                let place = |s: &Symbol| Place { canon: path.clone(), names: names.clone(), range: s.whole.clone() };
                Ok(Json::Arr(all.map(|s| self.symbol_information(&s, &place(&s))).collect()))
            }
            "textDocument/completion" => {
                let Some(found) = self.session.complete(&path, at()?, stop)? else { return Ok(Json::Null) };
                let replaced = range(&found.range);
                let items = found.items.into_iter().enumerate().map(|(i, c)| {
                    let mut item = vec![
                        ("label", Json::str(c.label.as_str())),
                        ("kind", Json::Num(completion_kind(c.kind))),
                        ("sortText", Json::Str(format!("{i:06}"))),
                        ("textEdit", edit_json(replaced.clone(), c.label)),
                    ];
                    if !c.detail.is_empty() {
                        item.push(("detail", Json::Str(c.detail)));
                    }
                    if !c.comment.is_empty() {
                        item.push(("documentation", Json::Str(c.comment)));
                    }
                    obj(item)
                });
                Ok(obj(vec![("isIncomplete", Json::Bool(false)), ("items", Json::Arr(items.collect()))]))
            }
            "textDocument/signatureHelp" => {
                let Some(call) = self.session.call(&path, at()?, stop)? else { return Ok(Json::Null) };
                let label = |r: &Range<usize>| {
                    if self.client.label_offsets {
                        // Always in UTF-16.
                        let units = |end: usize| num(call.label[..end].encode_utf16().count());
                        return Json::Arr(vec![units(r.start), units(r.end)]);
                    }
                    Json::str(&call.label[r.clone()])
                };
                let parameters = call.parameters.iter().map(|r| obj(vec![("label", label(r))])).collect();
                let mut signature = vec![("label", Json::str(call.label.as_str())), ("parameters", Json::Arr(parameters))];
                if !call.comment.is_empty() {
                    signature.push(("documentation", Json::str(call.comment.as_str())));
                }
                Ok(obj(vec![
                    ("signatures", Json::Arr(vec![obj(signature)])),
                    ("activeSignature", Json::Num(0)),
                    ("activeParameter", num(call.active)),
                ]))
            }
            "textDocument/prepareRename" => {
                let found = self.session.prepare_rename(&path, at()?, stop)?;
                Ok(obj(vec![("range", range(&found)), ("placeholder", Json::str(&text[found.clone()]))]))
            }
            "textDocument/rename" => {
                let Some(new) = params.get("newName").as_str() else { return Err(Failure(INVALID_PARAMS, "expected `newName`".into())) };
                let edits = self.session.rename(&path, at()?, new, stop)?;
                Ok(self.workspace_edit(&edits))
            }
            "textDocument/formatting" => {
                let open = |p: &Path| self.session.engine.text(p).map(|t| t.to_string());
                match self.session.engine.host().format(&path.to_string_lossy(), &text, &open) {
                    Ok(new) => Ok(Json::Arr(difference(&text, &new).map(|(r, new)| edit_json(range(&r), new)).into_iter().collect())),
                    // The diagnostics say what is wrong.
                    Err(NotFormatted::Syntax) => Ok(Json::Null),
                    Err(NotFormatted::Refused(why)) => Err(Failure(REQUEST_FAILED, why)),
                }
            }
            "textDocument/semanticTokens/full" | "textDocument/semanticTokens/range" => {
                let part = params.get("range");
                let end = |end: &str| offset(&lines, &text, part.get(end), encoding);
                let within = end("start").unwrap_or(0)..end("end").unwrap_or(text.len());
                let Some(view) = self.session.view(&path) else { return Ok(Json::Null) };
                let words = paint::words(&view);
                let words = words.into_iter().filter(|w| w.0.start < within.end && within.start < w.0.end);
                Ok(obj(vec![("data", Json::Arr(painted(words, &lines, &text, encoding)))]))
            }
            "textDocument/codeLens" => {
                let all = lens::lenses(&names).into_iter().map(|l| {
                    let (title, command) = match l.runs {
                        Runs::Main => ("Run", "vow.run"),
                        Runs::Test => ("Run test", "vow.test"),
                        Runs::Bench => ("Run benchmark", "vow.bench"),
                    };
                    let mut what = vec![("file", Json::str(path.to_string_lossy()))];
                    if l.runs != Runs::Main {
                        what.push(("name", Json::Str(l.name)));
                    }
                    let arguments = Json::Arr(vec![obj(what)]);
                    let command = obj(vec![("title", Json::str(title)), ("command", Json::str(command)), ("arguments", arguments)]);
                    obj(vec![("range", range(&l.at)), ("command", command)])
                });
                Ok(Json::Arr(all.collect()))
            }
            _ => {
                let end = |end: &str| offset(&lines, &text, params.at(&["range", end]), encoding);
                let (Some(a), Some(b)) = (end("start"), end("end")) else {
                    return Err(Failure(INVALID_PARAMS, "expected a `range`".into()));
                };
                let within = a.min(b)..b.max(a);
                if method == "textDocument/inlayHint" {
                    let all = self.session.hints(&path, within, self.client.arguments, stop)?.into_iter().map(|h| {
                        let mut hint = vec![
                            ("position", position_json(&lines, &text, h.at, encoding)),
                            ("label", Json::Str(h.text)),
                            ("kind", Json::Num(if h.argument { 2 } else { 1 })),
                        ];
                        hint.extend(h.whole.map(|w| ("tooltip", Json::Str(w))));
                        obj(hint)
                    });
                    return Ok(Json::Arr(all.collect()));
                }
                let only = params.at(&["context", "only"]).items();
                // `source` asks for `source.fixAll`, too.
                let wants = |kind: &str| {
                    let within = |k: &str| k.is_empty() || kind == k || kind.strip_prefix(k).is_some_and(|rest| rest.starts_with('.'));
                    only.iter().filter_map(Value::as_str).any(within)
                };
                let action = |title: String, kind: &'static str, edits: Edits, me: &Self| {
                    let file = FileEdits { canon: path.clone(), names: names.clone(), edits };
                    let edit = me.workspace_edit(&[file]);
                    obj(vec![("title", Json::Str(title)), ("kind", Json::str(kind)), ("isPreferred", Json::Bool(true)), ("edit", edit)])
                };
                let mut all = Vec::new();
                if only.is_empty() || wants("quickfix") {
                    let actions = self.session.actions(&path, within.clone(), stop)?;
                    all.extend(actions.into_iter().map(|a| action(a.title, "quickfix", a.edits, self)));
                    let found = self.linted.get(&path).filter(|(of, _)| *of == text).map_or(&[][..], |l| &l.1);
                    let here = found.iter().filter(|f| f.at.start <= within.end && within.start <= f.at.end);
                    let fixes = here.filter_map(|f| f.fix.as_ref());
                    all.extend(fixes.map(|f| action(f.title.clone(), "quickfix", merged(&f.edits), self)));
                }
                // Whoever saves with fixes asks for this. It can take some seconds, so nobody else gets it.
                if wants(FIX_ALL) {
                    let edits = match self.findings(&path, stop) {
                        Ok(found) => lint::fix_all(found),
                        Err(lint::Refused::Stopped) => return Err(Stopped.into()),
                        Err(lint::Refused::Errors(_)) => Vec::new(),
                    };
                    if !edits.is_empty() {
                        all.push(action("Fix what `vow lint` finds".into(), FIX_ALL, edits, self));
                    }
                }
                Ok(Json::Arr(all))
            }
        }
    }

    /// The URI and version of a file. One of the library is written to a place where the editor
    /// can read it.
    fn uri(&self, canon: &Path) -> Option<(String, Option<i64>)> {
        if let Some((uri, o)) = self.open.iter().find(|(_, o)| o.canon == canon) {
            return Some((uri.clone(), o.version));
        }
        let host = self.session.engine.host();
        let library = host.prelude().iter().map(|(path, text)| (*path, *text));
        let library = library.chain(host.modules().iter().chain(host.hidden_modules()).map(|(name, text)| (*name, *text)));
        // These paths are none of the disk.
        let name = canon.strip_prefix(LIBRARY).ok();
        let Some(name) = name else { return Some((uri_of(canon), None)) };
        let (_, text) = library.into_iter().find(|(path, _)| Path::new(path.strip_prefix("<std>/").unwrap_or(path)) == name)?;
        let path = host.library_dir()?.join(hex(&sha256(text.as_bytes())[..6])).join(name);
        if std::fs::read(&path).ok().as_deref() != Some(text.as_bytes()) {
            // A module can be in a directory: `std/crypto/ct.vow`.
            std::fs::create_dir_all(path.parent()?).ok()?;
            let new = path.with_extension(format!("{}.new", std::process::id()));
            std::fs::write(&new, text).ok()?;
            std::fs::rename(&new, &path).ok()?;
        }
        Some((uri_of(&identity(&path)), None))
    }

    fn location(&self, place: &Place) -> Option<Json> {
        let lines = Lines::new(&place.names.text);
        let range = range_json(&lines, &place.names.text, &place.range, self.encoding());
        Some(obj(vec![("uri", Json::Str(self.uri(&place.canon)?.0)), ("range", range)]))
    }

    fn symbol_information(&self, s: &Symbol, place: &Place) -> Json {
        let location = self.location(place).unwrap_or(Json::Null);
        obj(vec![("name", Json::str(s.name.as_str())), ("kind", Json::Num(symbol_kind(s))), ("location", location)])
    }

    fn workspace_edit(&self, files: &[FileEdits]) -> Json {
        let mut all = Vec::new();
        for f in files {
            let Some((uri, version)) = self.uri(&f.canon) else { continue };
            let lines = Lines::new(&f.names.text);
            let edits = f.edits.iter().map(|(r, new)| edit_json(range_json(&lines, &f.names.text, r, self.encoding()), new.clone()));
            all.push((uri, version, Json::Arr(edits.collect())));
        }
        if self.client.versioned_edits {
            let changes = all.into_iter().map(|(uri, version, edits)| {
                let document = obj(vec![("uri", Json::Str(uri)), ("version", version.map_or(Json::Null, Json::Num))]);
                obj(vec![("textDocument", document), ("edits", edits)])
            });
            return obj(vec![("documentChanges", Json::Arr(changes.collect()))]);
        }
        obj(vec![("changes", Json::Map(all.into_iter().map(|(uri, _, edits)| (uri, edits)).collect()))])
    }
}

/// The directory of the library in the paths of its files.
const LIBRARY: &str = "<std>";

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The byte at a position of the protocol.
fn offset(lines: &Lines, text: &str, v: &Value, encoding: Encoding) -> Option<usize> {
    let part = |key: &str| usize::try_from(v.get(key).as_int()?).ok();
    Some(lines.offset(text, Position { line: part("line")?, unit: part("character")? }, encoding))
}

fn range_json(lines: &Lines, text: &str, r: &Range<usize>, encoding: Encoding) -> Json {
    let end = |at: usize| position_json(lines, text, at, encoding);
    obj(vec![("start", end(r.start)), ("end", end(r.end))])
}

fn position_json(lines: &Lines, text: &str, at: usize, encoding: Encoding) -> Json {
    let p = lines.place(text, at, encoding);
    obj(vec![("line", num(p.line)), ("character", num(p.unit))])
}

fn edit_json(range: Json, new: String) -> Json {
    obj(vec![("range", range), ("newText", Json::Str(new))])
}

/// The one change that makes `new` of `old`, in whole lines.
fn difference(old: &str, new: &str) -> Option<(Range<usize>, String)> {
    if old == new {
        return None;
    }
    let (a, b): (Vec<&str>, Vec<&str>) = (old.split_inclusive('\n').collect(), new.split_inclusive('\n').collect());
    let start = a.iter().zip(&b).take_while(|(a, b)| a == b).count();
    let end = a[start..].iter().rev().zip(b[start..].iter().rev()).take_while(|(a, b)| a == b).count();
    let size = |lines: &[&str]| lines.iter().map(|l| l.len()).sum::<usize>();
    Some((size(&a[..start])..size(&a[..a.len() - end]), b[start..b.len() - end].concat()))
}

/// The words in the numbers of the protocol: each relative to the one before it, one line each.
fn painted(words: impl Iterator<Item = paint::Word>, lines: &Lines, text: &str, encoding: Encoding) -> Vec<Json> {
    let mut out = Vec::new();
    let mut last = Position { line: 0, unit: 0 };
    for (range, kind, declared) in words {
        let kind = KINDS.iter().position(|k| k.0 == kind).unwrap_or_default();
        let mut start = range.start;
        for piece in text[range].split_inclusive('\n') {
            let at = lines.place(text, start, encoding);
            let end = lines.place(text, start + piece.trim_end_matches(['\r', '\n']).len(), encoding);
            start += piece.len();
            if end.unit <= at.unit || end.line != at.line {
                continue;
            }
            let unit = if at.line == last.line { at.unit - last.unit } else { at.unit };
            out.extend([at.line - last.line, unit, end.unit - at.unit, kind, usize::from(declared)].map(num));
            last = at;
        }
    }
    out
}

fn symbol_kind(s: &Symbol) -> i64 {
    match s.kind {
        // Struct, and enum.
        SiteKind::Type if s.constructors == 1 => 23,
        SiteKind::Type => 10,
        // Interface, and method.
        SiteKind::Service | SiteKind::Interface => 11,
        SiteKind::Operation => 6,
        SiteKind::Fn | SiteKind::Proc | SiteKind::Derived { .. } => 12,
        // Constant.
        SiteKind::Axiom | SiteKind::Const => 14,
        SiteKind::Constructor => 22,
    }
}

fn completion_kind(k: complete::Kind) -> i64 {
    match k {
        complete::Kind::Variable => 6,
        complete::Kind::Field => 5,
        complete::Kind::Module => 9,
        complete::Kind::Site(SiteKind::Type) => 22,
        complete::Kind::Word => 14,
        complete::Kind::Site(SiteKind::Fn | SiteKind::Proc | SiteKind::Derived { .. }) => 3,
        complete::Kind::Site(SiteKind::Axiom | SiteKind::Const) => 21,
        complete::Kind::Site(SiteKind::Constructor) => 20,
        complete::Kind::Site(SiteKind::Service | SiteKind::Interface) => 8,
        complete::Kind::Site(SiteKind::Operation) => 2,
    }
}

fn nested(s: &Symbol, range: &dyn Fn(&Range<usize>) -> Json) -> Json {
    // Below its type a constructor or a derived function needs no more than its own name, nor does
    // an operation below its service.
    let name = if s.kind.is_member() || matches!(s.kind, SiteKind::Derived { .. }) {
        s.name.rsplit('.').next().unwrap_or(&s.name)
    } else {
        &s.name
    };
    let mut out = vec![
        ("name", Json::str(name)),
        ("detail", Json::str(s.signature.as_str())),
        ("kind", Json::Num(symbol_kind(s))),
        ("range", range(&s.whole)),
        ("selectionRange", range(&s.at)),
    ];
    if !s.children.is_empty() {
        out.push(("children", Json::Arr(s.children.iter().map(|c| nested(c, range)).collect())));
    }
    obj(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn paths_of_windows() {
        for (host, path, there) in
            [("", "/c:/a b/c.vow", r"C:\a b\c.vow"), ("localhost", "/C:/", r"C:\"), ("server", "/share/a.vow", r"\\server\share\a.vow")]
        {
            assert_eq!(windows_path(host, path), there);
        }
        for (path, there) in [
            (r"C:\a b\c.vow", "/C:/a b/c.vow"),
            (r"\\?\C:\nul.vow", "/C:/nul.vow"),
            (r"\\server\share\a", "server/share/a"),
            (r"\\?\UNC\server\share\a", "server/share/a"),
        ] {
            assert_eq!(of_windows_path(path), there);
        }
    }

    #[test]
    fn uris_and_paths() {
        #[cfg(windows)]
        let (paths, plus, local) = ([r"C:\a\b.vow", r"C:\a b\ü%41&#.vow", r"C:\"], r"C:\a+b\%zz%4", r"C:\a");
        #[cfg(not(windows))]
        let (paths, plus, local) = (["/a/b.vow", "/a b/ü%41&#?.vow", "/"], "/a+b/%zz%4", "/a");
        let drive = if cfg!(windows) { "/c:" } else { "" };
        for path in paths {
            assert_eq!(path_of(&uri_of(Path::new(path))).as_deref(), Some(Path::new(path)));
        }
        assert_eq!(path_of(&format!("file://{drive}/a%2Bb/%zz%4")), Some(plus.into()));
        assert_eq!(path_of(&format!("file://localhost{drive}/a")), Some(local.into()));
        for bad in ["untitled:a", "file://", "/a", "file:///a%00b"] {
            assert_eq!(path_of(bad), None, "{bad}");
        }
    }

    #[test]
    fn the_difference_of_two_texts() {
        for (old, new) in [("a\nb\nc\n", "a\nx\ny\nc\n"), ("a", "a\n"), ("", "x"), ("a\na\na\n", "a\na\n"), ("x\n", "")] {
            let (range, with) = difference(old, new).expect("they differ");
            assert_eq!(format!("{}{with}{}", &old[..range.start], &old[range.end..]), new);
        }
        assert!(difference("a", "a").is_none());
    }
}
