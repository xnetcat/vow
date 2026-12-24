//! `vow effects FILE [--json]`: what `main`, every `export` and every test of a program reach of the
//! system, each with a shortest way to it, and how much of that is in each dependency.

use vow_core::{Decl, Name};
use vow_lsp::json::Json;

use super::Failure;
use crate::effects::{Effects, Kinds, Step, Ways};
use crate::{check_without_limits, load, new_checker, render, say, Checked, FIRST_USER_FILE};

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
        Json::Obj(vec![("name", Json::str(s.name.clone())), ("file", Json::str(file)), ("line", number(line)), ("column", number(column))])
    };
    let kinds = ways
        .iter()
        .map(|(k, way)| Json::Obj(vec![("kind", Json::str(k.word())), ("way", Json::Arr(way.iter().map(step).collect()))]))
        .collect();
    Json::Obj(vec![("name", Json::str(name)), ("reaches", Json::Arr(kinds))])
}

fn ways_text(name: &str, ways: &Ways) -> String {
    let kinds: Vec<_> = ways.keys().copied().collect();
    let mut out = format!("{name}: {}\n", Kinds::of(&kinds).words());
    for (kind, way) in ways {
        let names: Vec<&str> = way.iter().map(|s| s.name.as_str()).collect();
        out.push_str(&format!("  {}: {}\n", kind.word(), names.join(" -> ")));
    }
    out
}

pub fn effects(argv: &[String]) -> Result<u8, Failure> {
    let (mut file, mut json) = (None, false);
    for a in argv {
        match a.as_str() {
            "--json" => json = true,
            s if s.starts_with('-') => return Err(Failure::Usage(format!("unknown option `{s}`"))),
            _ if file.is_some() => return Err(Failure::Usage(format!("unexpected argument `{a}`"))),
            _ => file = Some(a),
        }
    }
    let file = file.ok_or_else(|| Failure::Usage("missing FILE".into()))?;
    let loaded = load::load(file, None, FIRST_USER_FILE).map_err(|e| Failure::Io(format!("cannot read {file}: {e}")))?;
    let checked = check_without_limits(new_checker(false, true), &loaded);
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
    let tests: Vec<Name> = first.filter(|f| f.name.starts_with("test.")).map(|f| f.name.clone()).collect();
    // The other procs of a file say something only when nothing starts there.
    let all: Vec<Name> = effects.starts(&|_| tests.is_empty()).into_iter().chain(tests.iter().cloned()).collect();
    let each: Vec<(&str, Ways)> = all.iter().map(|n| (&**n, effects.reach(std::slice::from_ref(n), &|_| false).ways())).collect();
    let packages = effects.by_package(&effects.reach(&all, &|_| false));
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
