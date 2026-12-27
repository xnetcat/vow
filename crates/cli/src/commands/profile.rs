//! `vow profile FILE`: in which functions a program spends its time, or, with `--heap`, which of them allocate memory. How it
//! looks at the program is in `trace.rs`; the page that it writes is `profile/page.html`.

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod log;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod trace;

use std::path::PathBuf;
use std::time::Duration;

use super::Failure;

// Elsewhere they are only looked at for mistakes.
#[cfg_attr(not(all(target_os = "linux", target_arch = "x86_64")), allow(dead_code))]
struct Args {
    file: String,
    heap: bool,
    most: Option<Duration>,
    out: Option<PathBuf>,
    json: bool,
    no_cache: bool,
    no_recheck: bool,
    no_opt: bool,
    no_simd: bool,
    program_args: Vec<String>,
}

fn parse(argv: &[String]) -> Result<Args, Failure> {
    let (argv, program_args) = match argv.iter().position(|a| a == "--") {
        Some(i) => (&argv[..i], argv[i + 1..].to_vec()),
        None => (argv, Vec::new()),
    };
    let mut a = Args {
        file: String::new(),
        heap: false,
        most: None,
        out: None,
        json: false,
        no_cache: false,
        no_recheck: false,
        no_opt: false,
        no_simd: false,
        program_args,
    };
    let mut it = argv.iter();
    while let Some(arg) = it.next() {
        let mut value = || it.next().ok_or_else(|| Failure::Usage(format!("missing value for `{arg}`")));
        match arg.as_str() {
            "--heap" => a.heap = true,
            "--json" => a.json = true,
            "--no-cache" => a.no_cache = true,
            "--no-recheck" => a.no_recheck = true,
            "--no-opt" => a.no_opt = true,
            "--no-simd" => a.no_simd = true,
            "-o" => a.out = Some(value()?.into()),
            "--seconds" => {
                let v = value()?;
                let s = v.parse().ok().filter(|s: &f64| *s > 0.0).and_then(|s| Duration::try_from_secs_f64(s).ok());
                a.most = Some(s.ok_or_else(|| Failure::Usage(format!("`{v}` is no number of seconds")))?);
            }
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            s if a.file.is_empty() => a.file = s.to_string(),
            s => return Err(Failure::Usage(format!("unexpected argument `{s}`; what follows `--` is for the program"))),
        }
    }
    if a.file.is_empty() {
        return Err(Failure::Usage("missing FILE".into()));
    }
    Ok(a)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub fn profile(argv: &[String]) -> Result<u8, Failure> {
    let _ = parse(argv)?;
    Err(Failure::Io(
        "`vow profile` runs on Linux on x86-64 only; `vow build --symbols` writes a program for Linux that `perf` can look at".into(),
    ))
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub use here::profile;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod here {
    use std::collections::{BTreeMap, HashMap, HashSet};
    use std::path::{Path, PathBuf};
    use std::process::{Command, Stdio};

    use vow_backend::symbols::Place;

    use super::trace::{self, Code, Frame, Seen, Weight};
    use super::{parse, Args, Failure};
    use crate::commands::{guide, test::verdict};
    use crate::files::{own_place, write_file};
    use crate::json::Json;
    use crate::{build_with_symbols, check_loaded, complain, load, new_checker, render, say, Target, WithSymbols, FIRST_USER_FILE};

    /// The first line of a page: a file that begins with it may be written again.
    const MARK: &str = "<!doctype html><!-- vow profile -->";
    /// So many functions are in the table of the terminal.
    const ROWS: usize = 20;

    /// What a function has, over all places it was called from.
    #[derive(Clone, Default)]
    struct Row {
        name: String,
        place: Option<Place>,
        /// In the function itself, and with what it calls.
        own: Weight,
        all: Weight,
    }

    struct Profile {
        rows: Vec<Row>,
        /// From the outermost function to the innermost: numbers of `rows`.
        stacks: BTreeMap<Vec<usize>, Weight>,
        total: Weight,
    }

    fn add(a: &mut Weight, b: Weight) {
        a.times += b.times;
        a.bytes = a.bytes.saturating_add(b.bytes);
    }

    fn collect(seen: &Seen, built: &WithSymbols, heap: bool) -> Profile {
        let mut p = Profile { rows: Vec::new(), stacks: BTreeMap::new(), total: Weight::default() };
        let mut numbers: HashMap<&str, usize> = HashMap::new();
        for (stack, w) in &seen.stacks {
            let mut frames: Vec<usize> = Vec::with_capacity(stack.len());
            // An allocation belongs to the function that asked for it.
            let first = if heap { stack.iter().position(|f| !allocator(f, built)).unwrap_or(0) } else { 0 };
            for frame in stack[first..].iter().rev() {
                let (name, place) = match frame {
                    Frame::Function(i) => (built.symbols[*i].name.as_str(), built.places[*i].clone()),
                    Frame::Runtime => ("(runtime)", None),
                    Frame::C => ("(C)", None),
                    Frame::Deeper => ("(deeper)", None),
                };
                let n = *numbers.entry(name).or_insert_with(|| {
                    p.rows.push(Row { name: name.into(), place, ..Row::default() });
                    p.rows.len() - 1
                });
                frames.push(n);
            }
            // Once, however deep a function calls itself.
            for n in frames.iter().collect::<HashSet<_>>() {
                add(&mut p.rows[*n].all, *w);
            }
            if let Some(n) = frames.last() {
                add(&mut p.rows[*n].own, *w);
            }
            add(&mut p.total, *w);
            add(p.stacks.entry(frames).or_default(), *w);
        }
        p
    }

    fn allocator(frame: &Frame, built: &WithSymbols) -> bool {
        matches!(frame, Frame::Function(i) if built.symbols[*i].name.starts_with("rt."))
    }

    fn file_of(place: &Option<Place>) -> String {
        place.as_ref().map(|p| format!("{}:{}", p.file, p.line)).unwrap_or_default()
    }

    fn percent(part: u64, of: u64) -> String {
        format!("{:.1} %", 100.0 * part as f64 / of.max(1) as f64)
    }

    fn bytes(n: u64) -> String {
        match n {
            0..10_000 => format!("{n} B"),
            10_000..10_000_000 => format!("{} KB", n / 1000),
            10_000_000..10_000_000_000 => format!("{} MB", n / 1_000_000),
            _ => format!("{} GB", n / 1_000_000_000),
        }
    }

    fn plural(n: u64, what: &str) -> String {
        format!("{n} {what}{}", if n == 1 { "" } else { "s" })
    }

    /// How the program ended.
    fn end(seen: &Seen) -> String {
        match seen.status {
            None => "it was stopped when the time was up".into(),
            Some(2) => "it was stopped with Ctrl-C".into(),
            Some(s) if s & 0x7F == 0 => format!("its exit status is {}", s >> 8 & 0xFF),
            Some(s) => verdict(None, Some(s & 0x7F), "").unwrap_or_default(),
        }
    }

    /// What was looked at, in a sentence.
    fn facts(p: &Profile, seen: &Seen, args: &Args) -> String {
        let (seconds, end) = (seen.wall.as_secs_f64(), end(seen));
        if args.heap {
            return format!("{} in {seconds:.2} s, {} together; {end}", plural(p.total.times, "allocation"), bytes(p.total.bytes));
        }
        let system = match seen.in_system {
            0 => String::new(),
            n => format!(", {} of them in the system", percent(n, p.total.times)),
        };
        format!("{} in {seconds:.2} s{system}; {end}", plural(p.total.times, "sample"))
    }

    fn table(p: &Profile, args: &Args) -> String {
        // What only calls others is of interest when the user wrote it.
        let shown = |r: &&Row| r.own.times > 0 || r.place.is_some();
        let mut out = match args.heap {
            true => format!("{:>12} {:>9} {:>9}  function\n", "allocations", "bytes", "with all"),
            false => format!("{:>8} {:>8}  function\n", "itself", "with all"),
        };
        let width = p.rows.iter().filter(shown).take(ROWS).map(|r| r.name.chars().count()).max().unwrap_or(0).min(48);
        for r in p.rows.iter().filter(shown).take(ROWS) {
            let name = format!("{:width$}  {}", r.name, file_of(&r.place));
            out += &match args.heap {
                true => format!("{:>12} {:>9} {:>9}  {}\n", r.own.times, bytes(r.own.bytes), bytes(r.all.bytes), name.trim_end()),
                false => {
                    let of = p.total.times;
                    format!("{:>8} {:>8}  {}\n", percent(r.own.times, of), percent(r.all.times, of), name.trim_end())
                }
            };
        }
        let more = p.rows.iter().filter(shown).skip(ROWS).count();
        if more > 0 {
            out += &format!("and {} more\n", plural(more as u64, "function"));
        }
        out
    }

    fn document(p: &Profile, seen: &Seen, args: &Args, page: &Path) -> Json {
        let num = |n: u64| Json::Num(i64::try_from(n).unwrap_or(i64::MAX));
        let row = |r: &Row| {
            let mut out = vec![
                ("name", Json::str(r.name.clone())),
                ("file", r.place.as_ref().map_or(Json::Null, |p| Json::str(p.file.clone()))),
                ("line", r.place.as_ref().map_or(Json::Null, |p| Json::Num(i64::from(p.line)))),
                ("self", num(r.own.times)),
                ("total", num(r.all.times)),
            ];
            if args.heap {
                out.extend([("self_bytes", num(r.own.bytes)), ("total_bytes", num(r.all.bytes))]);
            }
            Json::Obj(out)
        };
        let stack = |(frames, w): (&Vec<usize>, &Weight)| {
            let mut out = vec![("frames", Json::Arr(frames.iter().map(|n| Json::Num(*n as i64)).collect())), ("times", num(w.times))];
            if args.heap {
                out.push(("bytes", num(w.bytes)));
            }
            Json::Obj(out)
        };
        let status = seen.status.filter(|s| s & 0x7F == 0).map(|s| s >> 8 & 0xFF);
        let mut out = vec![
            ("ok", Json::Bool(true)),
            ("diagnostics", Json::Arr(Vec::new())),
            ("file", Json::str(args.file.clone())),
            ("kind", Json::str(if args.heap { "heap" } else { "time" })),
            ("seconds", Json::Float(seen.wall.as_secs_f64())),
            ("status", status.map_or(Json::Null, |s| Json::Num(i64::from(s)))),
            ("end", Json::str(end(seen))),
            ("times", num(p.total.times)),
        ];
        match args.heap {
            true => out.push(("bytes", num(p.total.bytes))),
            false => out.extend([("in_system", num(seen.in_system)), ("period_ns", num(trace::PERIOD.as_nanos() as u64))]),
        }
        out.extend([
            ("page", Json::str(page.display().to_string())),
            ("functions", Json::Arr(p.rows.iter().map(row).collect())),
            ("stacks", Json::Arr(p.stacks.iter().map(stack).collect())),
        ]);
        Json::Obj(out)
    }

    fn html(text: &str) -> String {
        text.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;").replace('"', "&quot;")
    }

    fn page(p: &Profile, seen: &Seen, args: &Args, document: &Json) -> String {
        // In a script nothing ends the text but `</`.
        let data = document.encode().replace('<', "\\u003c");
        let name = Path::new(&args.file).file_name().map(|n| n.to_string_lossy().into_owned()).unwrap_or_default();
        let title = if args.heap { format!("What {name} allocates") } else { format!("Where {name} spends its time") };
        let text = include_str!("profile/page.html");
        let mut out = format!("{MARK}\n");
        // Each part stands there once, and what is put in is not looked at again.
        let parts =
            [("{{title}}", html(&title)), ("{{heading}}", html(&title)), ("{{facts}}", html(&facts(p, seen, args))), ("{{data}}", data)];
        let mut rest = text;
        for (mark, value) in parts {
            let (before, after) = rest.split_once(mark).unwrap_or((rest, ""));
            out += before;
            out += &value;
            rest = after;
        }
        out + rest
    }

    /// Where the page goes. A file that is not one of ours is somebody's work.
    fn out_path(args: &Args, sources: &[PathBuf]) -> Result<PathBuf, Failure> {
        let given = args.out.is_some();
        let out = args.out.clone().unwrap_or_else(|| match args.file.as_str() {
            "-" => "profile.html".into(),
            f => Path::new(f).with_extension("profile.html"),
        });
        if !given {
            own_place(&out).map_err(Failure::Io)?;
        }
        let own = std::fs::canonicalize(&out).ok();
        if own.is_some_and(|o| sources.contains(&o)) {
            return Err(Failure::Usage(format!("the page {} is a file of the program; choose another -o", out.display())));
        }
        if !given && out.exists() && !std::fs::read(&out).is_ok_and(|old| old.starts_with(MARK.as_bytes())) {
            return Err(Failure::Io(format!("{} is there already and is not from `vow profile`; choose another with -o", out.display())));
        }
        Ok(out)
    }

    /// The executable, until it is started.
    struct Written(PathBuf);

    impl Drop for Written {
        fn drop(&mut self) {
            let _ = std::fs::remove_file(&self.0);
        }
    }

    pub fn profile(argv: &[String]) -> Result<u8, Failure> {
        let args = parse(argv)?;
        let loaded = load::load(&args.file, None, FIRST_USER_FILE).map_err(|e| {
            Failure::Io(match e {
                load::RootError::NotUtf8 => format!("{} is not valid UTF-8", args.file),
                load::RootError::Io(e) => format!("cannot read {}: {e}", args.file),
            })
        })?;
        let sources: Vec<PathBuf> = loaded.files.iter().map(|f| f.canon.clone()).chain(std::fs::canonicalize(&args.file)).collect();
        let out = out_path(&args, &sources)?;
        let checked = check_loaded(new_checker(args.no_cache, !args.no_recheck), &loaded);
        let vectors = if args.no_simd { vow_backend::Vectors::Off } else { vow_backend::Vectors::Auto };
        let options = vow_backend::Options { optimize: !args.no_opt && !args.heap, vectors, ..Default::default() };
        let built = build_with_symbols(&checked, Target::LinuxX86_64, &options, true);
        let built = match built.map_err(|diags| crate::commands::help::ways_around("profile", diags)) {
            Ok(b) => b,
            Err(diags) if args.json => {
                let diags = diags.iter().map(|d| render::json(d, &checked.sources, &args.file)).collect();
                say!("{}", Json::Obj(vec![("ok", Json::Bool(false)), ("diagnostics", Json::Arr(diags))]).encode());
                return Ok(1);
            }
            Err(diags) => {
                let all: String = diags.iter().map(|d| render::human(d, &checked.sources, &args.file)).collect();
                return Err(Failure::Rejected(format!("{all}{} error(s), not profiled\n{}", diags.len(), guide::more(&diags))));
            }
        };
        let nanos = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let exe = Written(std::env::temp_dir().join(format!("vow-profile-{}-{nanos}", std::process::id())));
        write_file(&exe.0, &built.bytes, 0o700).map_err(|e| Failure::Io(format!("cannot write {}: {e}", exe.0.display())))?;
        let mut command = Command::new(&exe.0);
        command.args(&args.program_args);
        if args.json {
            // What this command prints is the document alone.
            command.stdout(Stdio::from(std::io::stderr()));
        }
        let code = Code::new(&built.symbols, &built.bytes);
        let seen =
            trace::run(&mut command, &code, args.heap, args.most).map_err(|e| Failure::Io(format!("cannot look at {}: {e}", args.file)))?;
        drop(exe);
        let mut p = collect(&seen, &built, args.heap);
        order(&mut p, args.heap);
        let doc = document(&p, &seen, &args, &out);
        write_file(&out, page(&p, &seen, &args, &doc).as_bytes(), 0o644)
            .map_err(|e| Failure::Io(format!("cannot write {}: {e}", out.display())))?;
        if args.json {
            say!("{}", doc.encode());
            return Ok(0);
        }
        // Beside the output of the program, which may go to a file.
        let mut text = facts(&p, &seen, &args) + "\n";
        if p.total.times > 0 {
            text += &table(&p, &args);
        }
        if !args.heap && p.total.times < 20 {
            text += "these are too few to say much: give the program more to do\n";
        }
        complain!("{text}wrote {}", out.display());
        Ok(0)
    }

    /// The functions with the most first.
    fn order(p: &mut Profile, heap: bool) {
        let weight = |w: &Weight| if heap { (w.bytes, w.times) } else { (w.times, 0) };
        let mut by: Vec<usize> = (0..p.rows.len()).collect();
        by.sort_by(|a, b| {
            let (a, b) = (&p.rows[*a], &p.rows[*b]);
            (weight(&b.own), weight(&b.all), &a.name).cmp(&(weight(&a.own), weight(&a.all), &b.name))
        });
        let mut to = vec![0; by.len()];
        by.iter().enumerate().for_each(|(new, old)| to[*old] = new);
        p.rows = by.iter().map(|n| p.rows[*n].clone()).collect();
        p.stacks = std::mem::take(&mut p.stacks).into_iter().map(|(f, w)| (f.into_iter().map(|n| to[n]).collect(), w)).collect();
    }
}
