//! What `vow build` adds for a host in JavaScript: the description of a module's exports, and
//! with `--target web` the directory of files that a browser needs (`bundle`).

use std::collections::BTreeSet;
use std::io;
use std::path::Path;

use vow_core::{Decl, Diag, Link, Span};
use vow_lower::{HostType, Interface};

use crate::codes;
use crate::files::write_file;
use crate::json::Json;
use crate::{load, Checked, Target};
use vow_core::sha256::{hex, Sha256};

/// The custom section that describes the exports of a module to `web/vow.js`.
pub const SECTION: &str = "vow";

fn type_name(t: &HostType, borrowed: bool) -> String {
    let name = match t {
        HostType::I64 => "i64",
        HostType::F64 => "f64",
        HostType::Bool => "bool",
        HostType::Unit => "unit",
        HostType::Str => "str",
        HostType::Handle(n) => return format!("{}:{n}", if borrowed { "ref" } else { "own" }),
    };
    name.to_string()
}

/// `interface` as JSON: `{"types": [name of type 0, ..], "exports": [[name, [type of each
/// parameter], type of the result], ..]}`. A handle of type number `n` is `own:n`, or `ref:n`
/// where the function only borrows it. A string that is borrowed is a string to the host.
fn describe(interface: &Interface) -> String {
    let exports = interface.exports.iter().map(|e| {
        let params = e.params.iter().map(|(t, borrowed)| Json::Str(type_name(t, *borrowed))).collect();
        Json::Arr(vec![Json::str(e.name.clone()), Json::Arr(params), Json::Str(type_name(&e.ret, false))])
    });
    Json::Obj(vec![
        ("types", Json::Arr(interface.types.iter().map(|t| Json::str(t.clone())).collect())),
        ("exports", Json::Arr(exports.collect())),
    ])
    .encode()
}

/// Adds the description of its exports to a WebAssembly module, if it has any.
pub fn describe_exports(module: &mut Vec<u8>, interface: &Interface) {
    if interface.exports.is_empty() {
        return;
    }
    let text = describe(interface);
    let mut body = vec![SECTION.len() as u8];
    body.extend(SECTION.as_bytes());
    body.extend(text.as_bytes());
    module.push(0);
    let mut n = body.len();
    while n >= 128 {
        module.push((n % 128) as u8 | 128);
        n /= 128;
    }
    module.push(n as u8);
    module.extend(body);
}

// ----- The directory for a browser -----

/// The loader and the part that runs a page, as they are in `web/`; and for a module with threads what
/// starts them, and the script of their workers.
const LOADER: &str = include_str!("../../../web/vow.js");
const RUNTIME: &str = include_str!("../../../web/vow-ui.js");
const TYPES: &str = include_str!("../../../web/vow.d.ts");
const TEAM: &str = include_str!("../../../web/vow-threads.js");
const WORKER: &str = include_str!("../../../web/vow-worker.js");
const NET: &str = include_str!("../../../web/vow-net.js");

/// The files that load `module` where it is not a page made by `--target web`: `vow.js`, for a module with threads
/// what that needs next to it, and the types of all this for TypeScript. `stem` is the name of the module without `.wasm`.
pub fn loader(module: &[u8], stem: &str, interface: &Interface) -> Vec<(String, String)> {
    let mut files = vec![("vow.js", LOADER), ("vow.d.ts", TYPES)];
    if module.windows(THREADED.len()).any(|w| w == THREADED) {
        files.extend([("vow-threads.js", TEAM), ("vow-worker.js", WORKER), ("vow-net.js", NET)]);
    }
    let mut files: Vec<(String, String)> = files.into_iter().map(|(name, text)| (name.into(), text.into())).collect();
    if !interface.exports.is_empty() {
        files.push((format!("{stem}.d.ts"), typescript(interface)));
    }
    files
}

/// The name of a parameter in TypeScript, where some names of Vow are words of the language.
fn parameter(name: &str) -> String {
    const WORDS: &str = " arguments await break case catch class const continue debugger default delete do else enum eval export extends false \
        finally for function if implements import in instanceof interface let new null package private protected public return static super \
        switch this throw true try typeof var void while with yield ";
    let more = if WORDS.contains(&format!(" {name} ")) { "$" } else { "" };
    format!("{name}{more}")
}

/// The exports of a program as an interface of TypeScript, for `loadVow<Exports>`.
fn typescript(interface: &Interface) -> String {
    let handle = |n: &usize| format!("VowHandle<{}>", Json::str(interface.types[*n].clone()).encode());
    let mut text = String::from(
        "// What the module exports, for TypeScript: `loadVow<Exports>(..)` of vow.js.\n\
         // Written by `vow build --target wasm --loader`, anew each time.\n",
    );
    if !interface.types.is_empty() {
        text.push_str("import type { VowHandle } from \"./vow.js\";\n");
    }
    text.push_str("\nexport interface Exports {\n");
    for e in &interface.exports {
        // Vow lets a later parameter have the name of an earlier one.
        let mut names: Vec<String> = Vec::new();
        for name in e.names.iter().map(|n| parameter(n)) {
            let again = |k: &usize| if *k == 1 { name.clone() } else { format!("{name}{k}") };
            let free = (1..).map(|k| again(&k)).find(|n| !names.contains(n) && (*n == name || !e.names.iter().any(|m| **m == **n)));
            names.extend(free);
        }
        let params: Vec<String> = e
            .params
            .iter()
            .enumerate()
            .map(|(i, (t, borrowed))| {
                let ty = match t {
                    HostType::I64 => "number | bigint".into(),
                    HostType::F64 => "number".into(),
                    HostType::Bool => "boolean".into(),
                    HostType::Unit => "undefined".into(),
                    HostType::Str => "string | Uint8Array".into(),
                    HostType::Handle(n) => handle(n),
                };
                let how = if matches!(t, HostType::Handle(_)) && !borrowed { "/* used up */ " } else { "" };
                format!("{}: {how}{ty}", names[i])
            })
            .collect();
        let ret = match &e.ret {
            HostType::I64 | HostType::F64 => "number".into(),
            HostType::Bool => "boolean".into(),
            HostType::Unit => "undefined".into(),
            HostType::Str => "string".into(),
            HostType::Handle(n) => handle(n),
        };
        text.push_str(&format!("  {}({}): {ret};\n", Json::str(e.name.clone()).encode(), params.join(", ")));
    }
    text.push_str("}\n");
    text
}

/// The name of the custom section that says how the memory of a module is shared.
const THREADED: &[u8] = b"\x0bvow.threads";

/// The part of the loader between these two lines loads `TEAM`.
const THREADS: (&str, &str) = ("// ----- Threads -----\n", "export async function loadVow(");
/// This one is the outside world (`vow.sys`), which most pages do not use.
const SYSTEM: (&str, &str) = ("// ----- The outside world -----\n", THREADS.0);
/// And this one draws the secret of the hash maps (`vow.secret0` ..), for pages with maps.
const SECRET: (&str, &str) = ("// ----- The secret -----\n", SYSTEM.0);
/// The function of the loader that a worker needs, too.
const ABORTED: &str = "export function aborted(";
/// The part of `web/vow-ui.js` for pages of std/ui/dom.vow.
const KIT: (&str, &str) = ("// ----- Pages of std/ui/dom.vow -----\n", MARKS.0);
/// The ones for std/ui/prose.vow and std/ui/files.vow. A program that uses them has the name of the effect among its texts.
const MARKS: (&str, &str) = ("// ----- Marks of std/ui/prose.vow -----\n", FILES.0);
const MARKED: &[u8] = b"prose.mark";
const FILES: (&str, &str) = ("// ----- Files of std/ui/files.vow -----\n", "// ----- A page -----\n");
const CHOOSES: &[u8] = b"files.choose";

/// How `index.html` says who wrote it.
const GENERATOR: &str = "<meta name=\"generator\" content=\"vow build --target web\">";

/// Where in `index.html` the page goes. `std/site.vow` looks for the same text.
pub const ROOT: &str = "<div id=\"app\">";

/// What the author chose about the page besides the program.
#[derive(Default)]
pub struct Site {
    pub title: String,
    /// The language of the page, as in `<html lang>`.
    pub lang: String,
    /// What the addresses in `index.html` start with: "" (next to it) or a path such as "/" when the
    /// same page is shown at several addresses.
    pub base: String,
    /// The style sheet.
    pub style: Option<Vec<u8>>,
    /// A JavaScript module whose exports `imports` and `effects` are given to `mount` of `web/vow-ui.js`.
    pub script: Option<Vec<u8>>,
}

/// The externs that `web/vow-ui.js` implements are imports from this module.
const UI: &str = "vow-ui";

/// The files of the directory that `vow build --target web` writes, by name; `index.html` is the last. Every other
/// name has a hash of the file's content in it, so a browser may keep such a file for ever.
pub fn bundle(checked: &Checked, options: &vow_backend::Options, site: &Site) -> Result<Vec<(String, Vec<u8>)>, Vec<Diag>> {
    Ok(files(page(checked, options, site.script.is_some())?, site))
}

/// The module of a page (std/ui.vow), which its host can always end. `script` says whether something gives the program's own `extern proc`s.
pub fn page(checked: &Checked, options: &vow_backend::Options, script: bool) -> Result<Vec<u8>, Vec<Diag>> {
    if !checked.ok() {
        return Err(checked.diags.clone());
    }
    let interface = vow_lower::interface(checked.checker.env());
    let program = vow_lower::lower_page(checked.given(), options.threads)?;
    let mut problems: Vec<Diag> = page_problem(&interface).into_iter().collect();
    if !script {
        problems.extend(program.imports.iter().filter(|i| i.module != UI).map(|i| no_script(checked, &i.module, &i.name)));
    }
    if !problems.is_empty() {
        return Err(problems);
    }
    let options = vow_backend::Options { stoppable: true, ..options.clone() };
    let mut module = crate::emit_module(checked, &program, Target::Wasm, &options)?;
    describe_exports(&mut module, &interface);
    Ok(module)
}

/// Says what a program for a window has to export, where the file that shows it does not fit it.
pub fn explain_window(checked: &mut Checked, loaded: &load::Loaded) {
    let own = |d: &Diag| loaded.file(d.span.file).is_some_and(|f| f.path == load::WINDOW_FILE);
    if !checked.diags.iter().any(own) {
        return;
    }
    checked.diags.retain(|d| !own(d));
    // Another mistake is reason enough that something is not there.
    if checked.diags.is_empty() {
        let d = Diag::new(codes::E_NO_PAGE, Span::NONE, "the program is not a page that a window can show")
            .note("for a page with the state `S` and the messages `M`, std/ui/dom.vow has the bodies of its three exports:")
            .note("export proc page.start(data: Str, url: Str) -> dom.Page(S, M) { dom.start(data, url, init) }")
            .note("export proc page.step(p: dom.Page(S, M), event: Str) -> dom.Page(S, M) { dom.step(p, event, update, show) }")
            .note("export proc page.stop(p: dom.Page(S, M)) { dom.stop(p, fn(s) => free(s)) }")
            .note("a page that is written in HTML, with std/ui.vow, needs a browser");
        checked.diags.push(d);
    }
}

/// Whether a program without a `main` has the exports of a page.
pub fn is_page(checked: &Checked) -> bool {
    let env = checked.checker.env();
    env.decl("main").is_none() && env.decl("page.start").is_some() && page_problem(&vow_lower::interface(env)).is_none()
}

/// A page needs its three exports (std/ui.vow), with these parameters and results.
fn page_problem(interface: &Interface) -> Option<Diag> {
    let find = |name: &str| interface.exports.iter().find(|e| e.name == name);
    let texts = |params: &[(HostType, bool)]| params.iter().all(|(t, _)| *t == HostType::Str);
    let fits = || {
        let (start, step, stop) = (find("page.start")?, find("page.step")?, find("page.stop")?);
        let HostType::Handle(page) = start.ret else { return None };
        let page = HostType::Handle(page);
        let takes = |params: &[(HostType, bool)]| params.first() == Some(&(page.clone(), false));
        let ok = start.params.len() == 2
            && texts(&start.params)
            && step.params.len() == 2
            && takes(&step.params)
            && texts(&step.params[1..])
            && step.ret == page
            && stop.params.len() == 1
            && takes(&stop.params);
        ok.then_some(())
    };
    if fits().is_some() {
        return None;
    }
    let missing: Vec<String> =
        ["page.start", "page.step", "page.stop"].iter().filter(|n| find(n).is_none()).map(|n| format!("`{n}`")).collect();
    let what = if missing.is_empty() {
        "the exports `page.start`, `page.step` and `page.stop` do not fit together".to_string()
    } else {
        format!("it does not export {}", missing.join(", "))
    };
    Some(
        Diag::new(codes::E_NO_PAGE, Span::NONE, format!("the program is not a web page: {what}"))
            .note("for a page with the state `S` and the messages `M`, std/ui.vow has the bodies of all three:")
            .note("export proc page.start(data: Str, url: Str) -> ui.Page(S, M) { ui.start(S, M, data, url, init) }")
            .note("export proc page.step(p: ui.Page(S, M), event: Str) -> ui.Page(S, M) { ui.step(S, M, p, event, update, view) }")
            .note("export proc page.stop(p: ui.Page(S, M)) -> Unit { ui.stop(S, M, p, free) }"),
    )
}

fn no_script(checked: &Checked, module: &str, name: &str) -> Diag {
    let decl = checked
        .user_decls
        .iter()
        .find(|d| matches!(d, Decl::Extern(e) if matches!(&e.link, Link::Import { module: m, name: n } if **m == *module && **n == *name)));
    let what = decl.map_or_else(|| format!("\"{module}\" \"{name}\""), |d| format!("`{}`", d.name()));
    Diag::new(
        codes::E_UNSUPPORTED_ON_TARGET,
        decl.map_or(Span::NONE, |d| d.span()),
        format!("extern proc {what} is reachable at run time, but nothing implements it in the browser"),
    )
    .note("give its implementation with `--script FILE`: a JavaScript module with `export const imports = {..}`, as web/vow.js describes")
}

fn hashed(name: &str, kind: &str, bytes: &[u8]) -> String {
    let mut h = Sha256::new();
    h.update(bytes);
    format!("{name}.{}.{kind}", &hex(&h.finish())[..16])
}

fn files(module: Vec<u8>, site: &Site) -> Vec<(String, Vec<u8>)> {
    let uses = |name: &[u8]| module.windows(name.len()).any(|w| w == name);
    let used = Used {
        // How the module's list of imports has it. The same bytes elsewhere only make the script longer.
        system: has(&module, "\x03vow\x03sys"),
        // `vow.secret0` and so on, which are globals (3) and nothing else.
        secret: has(&module, "\x03vow\x07secret"),
        kit: has(&module, "\x06vow-ui\x05paint"),
        marks: uses(MARKED),
        files: uses(CHOOSES),
    };
    let worker = has(&module, "\x03vow\x06memory").then(|| {
        let js = worker(used.system).into_bytes();
        (hashed("worker", "js", &js), js)
    });
    let wasm = hashed("app", "wasm", &module);
    let own = site.script.as_ref().map(|s| (hashed("own", "js", s), s.clone()));
    let mut js = String::new();
    if let Some((name, _)) = &own {
        js.push_str(&format!("import * as own from \"./{name}\";\n"));
    }
    js.push_str(&runtime(&used, worker.as_ref().map(|w| &*w.0)));
    // A namespace has the value `undefined` for what the module does not export, which `mount` takes as nothing given.
    let given = if own.is_some() { ", { imports: own.imports, effects: own.effects, patience: own.patience }" } else { "" };
    js.push_str(&format!("mount(document.getElementById(\"app\"), fetch(new URL(\"{wasm}\", import.meta.url)){given});\n"));
    let js = (hashed("app", "js", js.as_bytes()), js.into_bytes());
    let css = site.style.as_ref().map(|s| (hashed("app", "css", s), s.clone()));
    let page = index(site, &wasm, &js.0, css.as_ref().map(|c| c.0.as_str()));
    let mut out = vec![(wasm, module), js];
    out.extend(css);
    out.extend(own);
    out.extend(worker);
    out.push(("index.html".into(), page.into_bytes()));
    out
}

/// The parts of the scripts that a program needs.
struct Used {
    system: bool,
    secret: bool,
    kit: bool,
    marks: bool,
    files: bool,
}

/// `web/vow.js` and `web/vow-ui.js` as one piece without comments, and without the parts that the program does not use. `worker`: the name of the script for the workers of a program with
/// threads; `web/vow-threads.js` is then in the piece, too.
fn runtime(uses: &Used, worker: Option<&str>) -> String {
    let mut loader = LOADER.to_string();
    // The secret first: its part ends where that of the outside world starts, and so on.
    for (used, (from, to), instead) in [
        (uses.secret, SECRET, "const secrets = () => ({});\n"),
        (uses.system, SYSTEM, "const systemCalls = () => undefined;\n"),
        (false, THREADS, if worker.is_some() { "const threads = async () => ({ gather });\n" } else { "const threads = undefined;\n" }),
    ] {
        if !used {
            let (a, b) = (loader.find(from).unwrap_or(0), loader.find(to).unwrap_or(0));
            loader.replace_range(a..b, instead);
        }
    }
    let team = worker.map(|name| TEAM.replace("./vow-worker.js", &format!("./{name}"))).unwrap_or_default();
    let mut ui = RUNTIME.replace("import { loadVow } from \"./vow.js\";\n", "");
    for (used, (from, to), instead) in [
        (uses.kit, KIT, "const ATTRIBUTES = [], kitOf = () => null;\n"),
        (uses.marks, MARKS, "const markOf = undefined;\n"),
        (uses.files, FILES, "const filesOf = () => ({});\n"),
    ] {
        if !used {
            let (a, b) = (ui.find(from).unwrap_or(0), ui.find(to).unwrap_or(0));
            ui.replace_range(a..b, instead);
        }
    }
    smaller(&format!("{loader}\n{team}\n{ui}"))
}

/// `web/vow-worker.js` with what it needs of `web/vow.js`: a file that loads no other.
fn worker(uses_system: bool) -> String {
    let system = match (LOADER.find(SYSTEM.0), LOADER.find(SYSTEM.1)) {
        (Some(a), Some(b)) if uses_system => &LOADER[a..b],
        _ => "const systemCalls = () => undefined;\n",
    };
    let aborted = LOADER.find(ABORTED).map(|a| &LOADER[a..]).unwrap_or_default();
    let aborted = &aborted[..aborted.find("\n}\n").map_or(0, |end| end + 3)];
    smaller(&format!("{system}\n{aborted}\n{}", WORKER.replace("import { aborted, systemCalls } from \"./vow.js\";\n", "")))
}

/// `js` without comments, indentation, empty lines and `export`. It is meant for the files in `web/`, in which
/// every string and pattern ends on the line that it starts on, and `/*` only starts a line.
fn smaller(js: &str) -> String {
    let mut out = String::new();
    let mut comment = false;
    for line in js.lines() {
        let mut line = line.trim();
        if comment || line.starts_with("/*") {
            comment = !line.ends_with("*/");
            continue;
        }
        // A `//` after a space, outside of quotes.
        if let Some(i) = line.find(" // ").filter(|i| ['"', '\'', '`'].iter().all(|q| line[..*i].matches(*q).count() % 2 == 0)) {
            line = line[..i].trim_end();
        }
        if line.is_empty() || line.starts_with("//") {
            continue;
        }
        out.push_str(line.strip_prefix("export ").unwrap_or(line));
        out.push('\n');
    }
    out
}

fn escaped(s: &str) -> String {
    s.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
}

fn index(site: &Site, wasm: &str, js: &str, css: Option<&str>) -> String {
    let base = escaped(&site.base);
    let style = css.map(|c| format!("<link rel=\"stylesheet\" href=\"{base}{c}\">\n")).unwrap_or_default();
    let (lang, title) = (escaped(&site.lang), escaped(&site.title));
    format!(
        "<!doctype html>\n<html lang=\"{lang}\">\n<head>\n<meta charset=\"utf-8\">\n\
         <meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n{GENERATOR}\n<title>{title}</title>\n\
         <link rel=\"icon\" href=\"data:,\">\n{style}\
         <link rel=\"preload\" href=\"{base}{wasm}\" as=\"fetch\" type=\"application/wasm\" crossorigin>\n\
         <script type=\"module\" src=\"{base}{js}\"></script>\n</head>\n<body>\n{ROOT}</div>\n</body>\n</html>\n"
    )
}

/// Whether `name` is one that [`bundle`] gives to a file with a hash.
fn is_hashed_name(name: &str) -> bool {
    let parts: Vec<&str> = name.split('.').collect();
    let [stem, hash, kind] = parts[..] else { return false };
    matches!((stem, kind), ("app", "wasm" | "js" | "css") | ("own" | "worker", "js"))
        && hash.len() == 16
        && hash.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

/// Whether `text` has `part` in it.
fn has(text: &[u8], part: &str) -> bool {
    text.windows(part.len()).any(|w| w == part.as_bytes())
}

/// The contents of the `index.html` in `dir` that an earlier build wrote; `None` when there is none. One that is
/// something else, or that cannot be read and so may be, is an error: it would be overwritten.
fn earlier_page(dir: &Path) -> io::Result<Option<Vec<u8>>> {
    let page = dir.join("index.html");
    let other = || io::Error::other("it has an index.html that `vow build` did not write; choose another -o");
    // The name itself: a link is someone's, wherever it leads.
    match std::fs::symlink_metadata(&page) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(e) => return Err(e),
        Ok(m) if m.is_symlink() => return Err(other()),
        Ok(_) => {}
    }
    match std::fs::read(&page) {
        Ok(old) if has(&old, GENERATOR) => Ok(Some(old)),
        Ok(_) => Err(other()),
        Err(e) => Err(io::Error::new(
            e.kind(),
            format!("it has an index.html that cannot be read ({e}), so it may not be from an earlier `vow build`; choose another -o"),
        )),
    }
}

/// Writes `files` to the directory `dir`, `index.html` after the files that it names, and then removes what an
/// earlier build left there that is no longer needed. Other files stay. An `index.html` that is not from an
/// earlier build, or cannot be read, is an error, and nothing is written.
pub fn write_site(dir: &Path, files: &[(String, Vec<u8>)]) -> io::Result<()> {
    let mut earlier = earlier_page(dir)?.unwrap_or_default();
    std::fs::create_dir_all(dir)?;
    // The names of the earlier build are in its page, and in the script that the page names.
    let mut old = Vec::new();
    for entry in std::fs::read_dir(dir)? {
        let entry = entry?;
        if let Some(name) = entry.file_name().to_str().filter(|n| is_hashed_name(n)) {
            if entry.file_type()?.is_file() {
                old.push(name.to_string());
            }
        }
    }
    for name in &old {
        if name.ends_with(".js") && has(&earlier, name) {
            earlier.extend(std::fs::read(dir.join(name))?);
        }
    }
    for (name, bytes) in files {
        write_file(&dir.join(name), bytes, 0o644)?;
    }
    let new: BTreeSet<&str> = files.iter().map(|(n, _)| n.as_str()).collect();
    for name in old.iter().filter(|n| !new.contains(n.as_str()) && has(&earlier, n)) {
        std::fs::remove_file(dir.join(name))?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// What `smaller`, `runtime` and `worker` take for granted about the files.
    #[test]
    fn the_scripts_have_the_form_that_the_bundle_needs() {
        for js in [LOADER, RUNTIME, TEAM, WORKER] {
            let mut comment = false;
            for line in js.lines().map(str::trim) {
                if comment || line.starts_with("/*") {
                    comment = !line.ends_with("*/");
                    assert_eq!(line.contains("*/"), !comment, "something after a comment: {line}");
                } else if !line.starts_with("//") {
                    assert_eq!(line.matches('`').count() % 2, 0, "a template over several lines: {line}");
                    let quoted = |i: usize| line[..i].matches('"').count() % 2 == 1;
                    assert!(line.find("/*").is_none_or(quoted), "a comment inside of a line: {line}");
                }
            }
            assert!(!comment);
        }
        for (from, to) in [SYSTEM, SECRET, THREADS] {
            assert_eq!((LOADER.matches(from).count(), LOADER.matches(to).count()), (1, 1));
            assert!(LOADER.find(from) < LOADER.find(to));
        }
        let all = [(true, true), (true, false), (false, true), (false, false)]
            .map(|(system, secret)| runtime(&Used { system, secret, kit: true, marks: true, files: true }, None));
        let bare = Used { system: true, secret: true, kit: false, marks: false, files: false };
        let threads = runtime(&bare, Some("worker.0123456789abcdef.js"));
        for all in all.iter().chain([&threads, &worker(true), &worker(false)]) {
            assert!(
                !all.contains("import {") && !all.contains("import(") && !all.lines().any(|l| l.starts_with("export ")),
                "the parts are one module"
            );
            assert!(!all.contains("vow-worker.js\""), "a file that is not there");
        }
        assert_eq!(threads.matches("new URL(\"./worker.0123456789abcdef.js\", import.meta.url)").count(), 2);
        assert!(threads.contains("function gather(") && !all[0].contains("function gather("));
        for part in ["\"files.choose\"", "function kitOf(", "function markOf("] {
            assert!(all[0].contains(part) && !threads.contains(part), "{part}");
        }
        assert!([worker(true), worker(false)].iter().all(|w| w.matches("function aborted(").count() == 1));
        assert!(worker(true).contains("function systemCalls(") && !worker(false).contains("function systemCalls("));
        let draws = |js: &str| js.matches("getRandomValues").count();
        assert_eq!(all.map(|js| draws(&js)), [2, 1, 1, 0], "random numbers for the system and for the secret, each when it is used");
    }

    /// The files that a script names, outside of comments.
    fn names(js: &str) -> Vec<String> {
        let code = smaller(js);
        code.split("\"./").skip(1).filter_map(|rest| rest.split('"').next()).map(String::from).collect()
    }

    /// Wherever the scripts of `web/` are copied to, each finds the others that it loads.
    #[test]
    fn a_script_finds_what_it_loads() {
        let module = b"\x03vow\x06memory\x03vow\x03sys\x0bvow.threads";
        let nothing = Interface::default();
        let copies: Vec<(String, String)> = loader(module, "app", &nothing);
        assert!(names(LOADER).contains(&"vow-net.js".into()) && copies.iter().any(|(name, _)| name == "vow-net.js"));
        // Read when the test runs: the compiler has nothing of the site in it.
        let build =
            std::fs::read_to_string(std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../site/play/build.py")).expect("build.py");
        let list = build.lines().find_map(|l| l.strip_prefix("WEB = [")).expect("the files of the playground");
        let play: Vec<(String, String)> = list
            .split('"')
            .skip(1)
            .step_by(2)
            .map(|name| {
                let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../web").join(name);
                (name.into(), std::fs::read_to_string(path).expect(name))
            })
            .collect();
        let site = Site {
            title: "t".into(),
            lang: "en".into(),
            base: "/".into(),
            style: None,
            script: Some(b"export const imports = {};".to_vec()),
        };
        let page: Vec<(String, String)> =
            files(module.to_vec(), &site).into_iter().map(|(name, bytes)| (name, String::from_utf8_lossy(&bytes).into())).collect();
        // The script stops before it builds anything if a file is missing from its list.
        let list = |change: &str| {
            let code = format!("import sys; sys.path.insert(0, 'site/play'); import build; {change}; build.scripts()");
            let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
            std::process::Command::new("python3").args(["-B", "-c", &code]).current_dir(root).output()
        };
        if let (Ok(whole), Ok(lacks)) = (list("pass"), list("build.WEB.remove('vow-net.js')")) {
            assert!(whole.status.success(), "{}", String::from_utf8_lossy(&whole.stderr));
            let says = String::from_utf8_lossy(&lacks.stderr);
            assert!(!lacks.status.success() && says.contains("vow.js loads vow-net.js"), "{says}");
        }
        for (what, copied) in [("--loader", copies), ("site/play", play), ("--target web", page)] {
            for (name, text) in copied.iter().filter(|(name, _)| name.ends_with(".js")) {
                for other in names(text) {
                    assert!(copied.iter().any(|(there, _)| *there == other), "{what}: {name} loads {other}, which is not copied");
                }
            }
        }
    }

    #[test]
    fn comments_go_and_text_stays() {
        let js = "/* a\n b */\nexport const a = 1; // one\n\n  // two\n  const b = \"x // y\";\n  const c = `// ${a}`; // three\n";
        assert_eq!(smaller(js), "const a = 1;\nconst b = \"x // y\";\nconst c = `// ${a}`;\n");
    }

    #[test]
    fn names_say_what_is_in_the_file() {
        let site = |style: &str| Site { style: Some(style.into()), title: "</title><script>".into(), ..Site::default() };
        let (a, b) = (files(vec![1], &site("a")), files(vec![1], &site("b")));
        assert_eq!((&a[0].0, &a[1].0), (&b[0].0, &b[1].0));
        assert_ne!(a[2].0, b[2].0);
        assert_ne!(files(vec![2], &site("a"))[1].0, a[1].0, "the script names the module");
        assert!(a[..3].iter().all(|(n, _)| is_hashed_name(n)));
        assert!(!is_hashed_name("index.html") && !is_hashed_name("app.js") && !is_hashed_name("app.0123456789ABCDEF.js"));
        let page = String::from_utf8(a[3].1.clone()).unwrap();
        assert!(page.contains("<title>&lt;/title&gt;&lt;script&gt;</title>") && page.contains(ROOT), "{page}");
    }
}
