//! `vow effects FILE [--window] [--json]`: what `main`, every `export` and every test of a program reach of the
//! system, each with a shortest way to it, and how much of that is in each dependency.

use vow_core::shown::written;
use vow_core::{Decl, Name};
use vow_lsp::json::Json;

use super::test::{driver, tests_of};
use super::Failure;
use crate::effects::{shown, Effects, Kinds, Step, Ways};
use crate::{check_tests, load, new_checker, render, say, web, window_host, Checked, Target, FIRST_USER_FILE};

/// `dir/file.vow:3:7`, or nothing for a place that is unknown.
fn place(checked: &Checked, step: &Step) -> Option<(String, usize, usize)> {
    let source = checked.sources.get(step.span.file as usize)?;
    let at = render::position(&source.text, step.span.start as usize);
    Some((source.path.clone(), at.line, at.col))
}

fn ways_json(checked: &Checked, name: &str, ways: &Ways) -> Json {
    let step = |s: &Step| {
        let (file, line, column) = place(checked, s).unwrap_or_default();
        let number = |n: usize| Json::Num(n as i64);
        let mut all = vec![("name", Json::str(s.written())), ("file", Json::str(file)), ("line", number(line)), ("column", number(column))];
        all.extend(s.by.as_ref().map(|by| ("made_by", Json::str(by.as_str()))));
        Json::Obj(all)
    };
    let kinds = ways
        .iter()
        .map(|(k, way)| Json::Obj(vec![("kind", Json::str(k.word())), ("way", Json::Arr(way.iter().map(step).collect()))]))
        .collect();
    Json::Obj(vec![("name", Json::str(&*written(name))), ("reaches", Json::Arr(kinds))])
}

fn ways_text(name: &str, ways: &Ways) -> String {
    let kinds: Vec<_> = ways.keys().copied().collect();
    let mut out = format!("{}: {}\n", written(name), Kinds::of(&kinds).words());
    for (kind, way) in ways {
        out.push_str(&format!("  {}: {}\n", kind.word(), shown(way)));
    }
    out
}

pub fn effects(argv: &[String]) -> Result<u8, Failure> {
    let (mut file, mut json, mut window) = (None, false, false);
    for a in argv {
        match a.as_str() {
            "--json" => json = true,
            "--window" => window = true,
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            _ if file.is_some() => return Err(Failure::Usage(format!("unexpected argument `{a}`"))),
            _ => file = Some(a),
        }
    }
    let file = file.ok_or_else(|| Failure::Usage("missing FILE".into()))?;
    let loaded = if window {
        let host = Target::host().and_then(window_host).ok_or_else(|| Failure::Usage("--window is for macOS and Linux".into()))?;
        load::load_window(file, FIRST_USER_FILE, host, "")
    } else {
        load::load(file, None, FIRST_USER_FILE)
    };
    let loaded = loaded.map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    // With the declarations that run a test with parameters: they give it the services it needs, and
    // make its values.
    let mut checked = check_tests(new_checker(false, true), &loaded);
    if window {
        web::explain_window(&mut checked, &loaded);
    }
    if !checked.ok() {
        if json {
            let diags = checked.diags.iter().map(|d| render::json(d, &checked.sources, file)).collect();
            say!("{}", Json::Obj(vec![("ok", Json::Bool(false)), ("diagnostics", Json::Arr(diags))]).encode());
            return Ok(1);
        }
        return Err(Failure::Rejected(checked.diags.iter().map(|d| render::human(d, &checked.sources, file)).collect()));
    }
    let effects = Effects::new(&checked, &loaded);
    let first = checked.user_decls.iter().flat_map(Decl::fns).filter(|f| f.span.file == FIRST_USER_FILE);
    let (found, _) = tests_of(&checked);
    let drivers: Vec<(&str, String)> = found.iter().filter(|t| t.property).map(|t| (t.name.as_str(), driver(&t.name))).collect();
    let by_hand = |n: &str| drivers.iter().any(|(_, d)| n.rsplit_once('.').is_some_and(|(case, _)| d.strip_suffix(".serve") == Some(case)));
    let tests: Vec<Name> = first.filter(|f| f.name.starts_with("test.") && !by_hand(&f.name)).map(|f| f.name.clone()).collect();
    // The other procs of a file say something only when nothing starts there.
    let all: Vec<Name> = effects.starts(&|_| tests.is_empty()).into_iter().chain(tests.iter().cloned()).collect();
    // `gen.serve` talks to `vow test`, which is no doing of the test.
    let skip = |by: &str, n: &str| n == "gen.serve" && drivers.iter().any(|(_, d)| d == by);
    let with_driver = |n: &Name| {
        let its = drivers.iter().filter(|(test, _)| **test == **n).map(|(_, d)| Name::from(d.as_str()));
        std::iter::once(n.clone()).chain(its).collect::<Vec<_>>()
    };
    // What runs the test has the name of the test here.
    let named = |mut ways: Ways| {
        for first in ways.values_mut().filter_map(|way| way.first_mut()) {
            if let Some((test, _)) = drivers.iter().find(|(_, d)| *d == first.name) {
                first.name = test.to_string();
            }
        }
        ways
    };
    let mut each: Vec<(&str, Ways)> = all.iter().map(|n| (&**n, named(effects.reach(&with_driver(n), &skip).ways()))).collect();
    if let Some(way) = effects.window() {
        each.push((load::WINDOW_START, Ways::from([way])));
    }
    let program = effects.reach(&all.iter().flat_map(with_driver).collect::<Vec<_>>(), &skip);
    let packages: Vec<(String, Ways)> = effects.by_package(&program, &skip).into_iter().map(|(p, ways)| (p, named(ways))).collect();
    if json {
        let list = |of: Vec<(&str, &Ways)>| Json::Arr(of.into_iter().map(|(n, w)| ways_json(&checked, n, w)).collect());
        say!(
            "{}",
            Json::Obj(vec![
                ("ok", Json::Bool(true)),
                ("procs", list(each.iter().map(|(n, w)| (*n, w)).collect())),
                ("packages", list(packages.iter().map(|(n, w)| (n.as_str(), w)).collect())),
            ])
            .encode()
        );
        return Ok(0);
    }
    let mut out = String::new();
    for (name, ways) in &each {
        out.push_str(&ways_text(name, ways));
    }
    for (name, ways) in &packages {
        out.push_str(&ways_text(&format!("package {name}"), ways));
    }
    if out.is_empty() {
        out.push_str("no `main`, `export`, test or other proc\n");
    }
    say!("{}", out.trim_end_matches('\n'));
    Ok(0)
}
