//! A client of the language server: it starts the real process and speaks the protocol.
#![allow(dead_code)]

use std::collections::{HashMap, VecDeque};
use std::io::{BufReader, Write};
use std::path::Path;
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

use vow_lsp::json::{escape, Value};
use vow_lsp::rpc::{self, Incoming};
use vow_lsp::server::uri_of;
use vow_lsp::text::{Encoding, Lines, Place};

/// How long anything may take. The machine can be busy.
const LIMIT: Duration = Duration::from_secs(900);

pub struct Client {
    child: Child,
    input: Option<ChildStdin>,
    messages: Receiver<Value>,
    waiting: VecDeque<Value>,
    pub encoding: Encoding,
    next_id: i64,
    /// The last request, for messages.
    asked: String,
    /// By URI: the text and its version.
    pub texts: HashMap<String, (String, i64)>,
    /// The last diagnostics of each URI.
    pub said: HashMap<String, (Option<i64>, Vec<Value>)>,
    /// What the server wants to be shown to the user.
    pub shown: Vec<String>,
}

/// What clients can do that support everything.
pub const ALL: &str = r#"{"general":{"positionEncodings":["utf-16"]},"workspace":{"workspaceEdit":{"documentChanges":true},"didChangeWatchedFiles":{"dynamicRegistration":true}},"textDocument":{"hover":{"contentFormat":["markdown"]},"documentSymbol":{"hierarchicalDocumentSymbolSupport":true},"rename":{"prepareSupport":true},"signatureHelp":{"signatureInformation":{"parameterInformation":{"labelOffsetSupport":true}}}}}"#;

pub fn string(s: &str) -> String {
    let mut out = String::new();
    escape(s, &mut out);
    out
}

impl Client {
    /// Starts the process and nothing more.
    pub fn spawn(variables: &[(&str, &str)]) -> Client {
        let mut command = Command::new(env!("CARGO_BIN_EXE_vow"));
        command.arg("lsp").stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null());
        // Every test starts from nothing.
        command.env("VOW_CACHE_DIR", "/dev/null/none").env("XDG_CACHE_HOME", env!("CARGO_TARGET_TMPDIR"));
        command.envs(variables.iter().copied());
        let mut child = command.spawn().expect("vow lsp starts");
        let output = child.stdout.take().expect("its output");
        let (send, messages) = channel();
        std::thread::spawn(move || {
            let mut output = BufReader::new(output);
            while let Ok(Some(m)) = rpc::read(&mut output) {
                let Incoming::Message(m, _) = m else { panic!("the server sent no message: {m:?}") };
                if send.send(m).is_err() {
                    break;
                }
            }
        });
        Client {
            input: child.stdin.take(),
            child,
            messages,
            waiting: VecDeque::new(),
            encoding: Encoding::Utf16,
            next_id: 0,
            asked: String::new(),
            texts: HashMap::new(),
            said: HashMap::new(),
            shown: Vec::new(),
        }
    }

    /// Without what `vow lint` says, which comes when there is nothing else to do.
    pub fn start(folder: &Path, capabilities: &str, variables: &[(&str, &str)]) -> Client {
        Client::start_with(folder, capabilities, r#"{"lint":false}"#, variables)
    }

    pub fn start_with(folder: &Path, capabilities: &str, options: &str, variables: &[(&str, &str)]) -> Client {
        let mut c = Client::spawn(variables);
        let folder = string(&uri_of(folder));
        let params = format!(
            r#"{{"processId":null,"rootUri":{folder},"workspaceFolders":[{{"uri":{folder},"name":"a"}}],"capabilities":{capabilities},"initializationOptions":{options}}}"#
        );
        let answer = c.request("initialize", &params).expect("it starts");
        c.encoding = match answer.at(&["capabilities", "positionEncoding"]).as_str() {
            Some("utf-8") => Encoding::Utf8,
            Some("utf-32") => Encoding::Utf32,
            _ => Encoding::Utf16,
        };
        c.notify("initialized", "{}");
        c
    }

    /// Writes bytes as they are. `false` when the server does not read any more.
    pub fn raw(&mut self, bytes: &[u8]) -> bool {
        self.input.as_mut().is_some_and(|i| i.write_all(bytes).and_then(|()| i.flush()).is_ok())
    }

    pub fn send(&mut self, body: &str) -> bool {
        self.raw(format!("Content-Length: {}\r\n\r\n{body}", body.len()).as_bytes())
    }

    pub fn notify(&mut self, method: &str, params: &str) {
        assert!(self.send(&format!(r#"{{"jsonrpc":"2.0","method":"{method}","params":{params}}}"#)), "the server is gone");
    }

    /// The next message, or `None` when there is none in `time`.
    fn receive(&mut self, time: Duration) -> Option<Value> {
        match self.messages.recv_timeout(time) {
            Ok(m) => {
                if m.get("method").as_str() == Some("textDocument/publishDiagnostics") {
                    let p = m.get("params");
                    let uri = p.get("uri").as_str().expect("a URI").to_string();
                    self.said.insert(uri, (p.get("version").as_int(), p.get("diagnostics").items().to_vec()));
                }
                if m.get("method").as_str() == Some("window/showMessage") {
                    self.shown.extend(m.at(&["params", "message"]).as_str().map(str::to_string));
                }
                Some(m)
            }
            Err(RecvTimeoutError::Timeout) => None,
            Err(RecvTimeoutError::Disconnected) => panic!("the server is gone: {:?}", self.child.wait()),
        }
    }

    /// Asks without waiting for the answer. Returns the id.
    pub fn ask(&mut self, method: &str, params: &str) -> i64 {
        self.next_id += 1;
        let id = self.next_id;
        self.asked = format!("{method} {}", params.chars().take(300).collect::<String>());
        assert!(self.send(&format!(r#"{{"jsonrpc":"2.0","id":{id},"method":"{method}","params":{params}}}"#)), "the server is gone");
        id
    }

    /// The answer to the request `id`.
    pub fn answer(&mut self, id: i64) -> Result<Value, (i64, String)> {
        let start = Instant::now();
        loop {
            let found = self.waiting.iter().position(|m| m.get("id").as_int() == Some(id));
            let m = match found.and_then(|i| self.waiting.remove(i)) {
                Some(m) => m,
                None => {
                    let left = LIMIT.checked_sub(start.elapsed()).unwrap_or_default();
                    let m = self.receive(left).unwrap_or_else(|| panic!("no answer in time: {}", self.asked));
                    // The server asks too, and its ids are its own.
                    if m.get("method").is_null() {
                        self.waiting.push_back(m);
                    }
                    continue;
                }
            };
            let error = m.get("error");
            return match error.get("code").as_int() {
                Some(code) => Err((code, error.get("message").as_str().unwrap_or_default().to_string())),
                None => Ok(m.get("result").clone()),
            };
        }
    }

    pub fn request(&mut self, method: &str, params: &str) -> Result<Value, (i64, String)> {
        let id = self.ask(method, params);
        self.answer(id)
    }

    /// An answer that needs no id: an error about something that was no request.
    pub fn error_without_id(&mut self) -> i64 {
        loop {
            let m = self.receive(LIMIT).expect("an answer in time");
            if let (true, Some(code)) = (m.get("id").is_null(), m.at(&["error", "code"]).as_int()) {
                return code;
            }
        }
    }

    // ---- texts ----

    pub fn open(&mut self, path: &Path, text: &str) -> String {
        let uri = uri_of(path);
        let params = format!(r#"{{"textDocument":{{"uri":{},"languageId":"vow","version":1,"text":{}}}}}"#, string(&uri), string(text));
        self.notify("textDocument/didOpen", &params);
        self.texts.insert(uri.clone(), (text.to_string(), 1));
        uri
    }

    pub fn close(&mut self, uri: &str) {
        self.notify("textDocument/didClose", &format!(r#"{{"textDocument":{{"uri":{}}}}}"#, string(uri)));
        self.texts.remove(uri);
    }

    pub fn place(&self, text: &str, at: usize) -> String {
        let p: Place = Lines::new(text).place(text, at, self.encoding);
        format!(r#"{{"line":{},"character":{}}}"#, p.line, p.unit)
    }

    pub fn range(&self, text: &str, r: &std::ops::Range<usize>) -> String {
        format!(r#"{{"start":{},"end":{}}}"#, self.place(text, r.start), self.place(text, r.end))
    }

    /// The bytes of a range that came from the server.
    pub fn bytes(&self, text: &str, range: &Value) -> std::ops::Range<usize> {
        let lines = Lines::new(text);
        let end = |end: &str| {
            let part = |k: &str| usize::try_from(range.at(&[end, k]).as_int().expect("a number")).expect("a number");
            lines.offset(text, Place { line: part("line"), unit: part("character") }, self.encoding)
        };
        end("start")..end("end")
    }

    /// Changes pieces of the text, one after the other, in one message.
    pub fn change(&mut self, uri: &str, edits: &[(std::ops::Range<usize>, &str)]) {
        let (mut text, version) = self.texts[uri].clone();
        let mut changes = Vec::new();
        for (range, new) in edits {
            changes.push(format!(r#"{{"range":{},"text":{}}}"#, self.range(&text, range), string(new)));
            text.replace_range(range.clone(), new);
        }
        let version = version + 1;
        let params =
            format!(r#"{{"textDocument":{{"uri":{},"version":{version}}},"contentChanges":[{}]}}"#, string(uri), changes.join(","));
        self.notify("textDocument/didChange", &params);
        self.texts.insert(uri.to_string(), (text, version));
    }

    /// Replaces the whole text.
    pub fn set(&mut self, uri: &str, text: &str) {
        let version = self.texts[uri].1 + 1;
        let params =
            format!(r#"{{"textDocument":{{"uri":{},"version":{version}}},"contentChanges":[{{"text":{}}}]}}"#, string(uri), string(text));
        self.notify("textDocument/didChange", &params);
        self.texts.insert(uri.to_string(), (text.to_string(), version));
    }

    /// The diagnostics of the present text of `uri`.
    pub fn diagnostics(&mut self, uri: &str) -> Vec<Value> {
        let start = Instant::now();
        loop {
            if let Some((version, said)) = self.said.get(uri) {
                if *version == Some(self.texts[uri].1) {
                    return said.clone();
                }
            }
            let left = LIMIT.checked_sub(start.elapsed()).expect("diagnostics in time");
            let m = self.receive(left).expect("diagnostics in time");
            if m.get("method").is_null() {
                self.waiting.push_back(m);
            }
        }
    }

    /// The parameters of a request about byte `at` of `uri`, with more fields.
    pub fn at(&self, uri: &str, at: usize, more: &str) -> String {
        format!(r#"{{"textDocument":{{"uri":{}}},"position":{}{more}}}"#, string(uri), self.place(&self.texts[uri].0, at))
    }

    pub fn about(&self, uri: &str, more: &str) -> String {
        format!(r#"{{"textDocument":{{"uri":{}}}{more}}}"#, string(uri))
    }

    /// The new texts after a workspace edit, by URI.
    pub fn edited(&self, edit: &Value) -> HashMap<String, String> {
        let mut out = HashMap::new();
        let mut apply = |uri: &str, edits: &[Value]| {
            let text = match self.texts.get(uri) {
                Some((t, _)) => t.clone(),
                None => std::fs::read_to_string(vow_lsp::server::path_of(uri).expect("a path")).expect("a file"),
            };
            let mut all: Vec<_> =
                edits.iter().map(|e| (self.bytes(&text, e.get("range")), e.get("newText").as_str().expect("a text"))).collect();
            all.sort_by_key(|e| (e.0.start, e.0.end));
            // The protocol: "Text edits ranges must never overlap".
            let apart = |w: &[(std::ops::Range<usize>, &str)]| w[0].0.end <= w[1].0.start && !(w[0].0 == w[1].0 && !w[0].0.is_empty());
            assert!(all.windows(2).all(apart), "changes that overlap: {all:?}");
            let mut new = text.clone();
            for (range, with) in all.into_iter().rev() {
                new.replace_range(range, with);
            }
            out.insert(uri.to_string(), new);
        };
        for change in edit.get("documentChanges").items() {
            apply(change.at(&["textDocument", "uri"]).as_str().expect("a URI"), change.get("edits").items());
        }
        if let Value::Obj(changes) = edit.get("changes") {
            for (uri, edits) in changes {
                apply(uri, edits.items());
            }
        }
        out
    }

    // ---- the end ----

    /// Closes the input and waits for the process. Returns its status.
    pub fn end(mut self) -> Option<i32> {
        self.input = None;
        self.wait()
    }

    pub fn wait(&mut self) -> Option<i32> {
        let start = Instant::now();
        while start.elapsed() < LIMIT {
            if let Some(status) = self.child.try_wait().expect("a status") {
                return status.code();
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        panic!("the server does not end");
    }

    pub fn id(&self) -> u32 {
        self.child.id()
    }

    /// Shuts down as the protocol wants it.
    pub fn shut_down(mut self) {
        assert_eq!(self.request("shutdown", "null"), Ok(Value::Null));
        self.notify("exit", "null");
        assert_eq!(self.wait(), Some(0));
    }
}

impl Drop for Client {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}
