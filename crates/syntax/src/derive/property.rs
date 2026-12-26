//! Tests with parameters: `proc test.sorted(v: vec.Vec(i64), k: i64) -> Bool`.
//!
//! The parameters are like the fields of a constructor. So the program that `vow test` makes of
//! such a test is a type for them, `test.sorted.Case`, with what `derive (gen)` writes for it, and
//! three procs more: `run` calls the test, `show` gives the names and the texts of the values, and
//! `free` drops them. `gen.serve` (std/gen.vow) answers the requests of `vow test` with these.
//! Nothing of this is trusted: it is checked like the test itself.

use super::*;
use vow_core::FnKind;

/// The last part of the name of the type for the parameters of a test.
pub const CASE: &str = "Case";

/// The text for the test `d`, when it is one with parameters.
pub(crate) fn property(d: &ast::Decl, src: &str, globals: &Globals, vis: Vis) -> Option<Result<(String, String), Vec<Diag>>> {
    let ast::Decl::Fn { kind: FnKind::Proc, name, params, ret, needs, .. } = d else { return None };
    if params.is_empty() || !name.name.starts_with("test.") || !matches!(&ret.kind, ExprKind::Name(n) if n == "Bool") {
        return None;
    }
    let data = format!("{}.{CASE}", name.name);
    let mut taken = HashSet::from(["test".to_string()]);
    let mut diags = Vec::new();
    for (i, p) in params.iter().enumerate() {
        // A condition after `where` needs none.
        let nameless = p.name.name == "_" && !(p.mult == Mult::Ghost && is_proof(&p.ty));
        let not = |what: &str| Diag::new(codes::PROPERTY_PARAM, p.span, format!("`{}` cannot be tested: {what}", name.name));
        if nameless || p.name.name != "_" && params[..i].iter().any(|q| q.name.name == p.name.name) {
            diags.push(not("each parameter needs a name of its own").note("a failure is shown with the names"));
        } else if matches!(p.ty.kind, ExprKind::Own | ExprKind::Type(_)) {
            diags.push(not(&format!("`{}` is a type, and none is made at random", p.name.name)).note("test it with a type such as i64"));
        } else if is_function(&p.ty) {
            diags.push(
                not(&format!("`{}` is a function, and none is made at random", p.name.name))
                    .note("make a number, and let it choose between functions"),
            );
        } else if p.mult == Mult::Ghost && !is_proof(&p.ty) {
            diags.push(
                not(&format!("the ghost parameter `{}` is no equation", p.name.name))
                    .note("a ghost parameter is a condition on the values, such as `where 0 <= n`"),
            );
        }
        for t in lexer::lex(0, src.get(p.ty.span.start as usize..p.ty.span.end as usize).unwrap_or(""), &mut Vec::new()) {
            if let Tok::Ident(n) = &t.tok {
                taken.insert(n.to_string());
            }
        }
    }
    if !diags.is_empty() {
        return Some(Err(diags));
    }
    // The conditions without a name get one here, which no parameter and no type has.
    taken.extend(params.iter().map(|p| p.name.name.clone()));
    let mut free = (0..).map(|i| format!("h{i}")).filter(|n| !taken.contains(n));
    let names: Vec<String> =
        params.iter().map(|p| if p.name.name == "_" { free.next().unwrap_or_default() } else { p.name.name.clone() }).collect();
    drop(free);
    let fields = params.iter().zip(&names).map(|(p, name)| Field {
        name,
        ghost: p.mult == Mult::Ghost,
        ty: &p.ty,
        span: p.span,
        json: String::new(),
        omit: false,
        default: None,
    });
    let ctors = vec![Ctor { name: "case", span: name.span, json: String::new(), fields: fields.collect() }];
    if globals.kind(&data).is_some() {
        let message = format!("`{}` cannot be tested: `{data}` is what `vow test` declares for its parameters", name.name);
        return Some(Err(vec![Diag::new(codes::PROPERTY_PARAM, name.span, message).note(format!("give the other `{data}` another name"))]));
    }
    if globals.visible_kind("gen.serve", vis).is_none() {
        let message = format!(
            "`{}` cannot be tested: it has parameters, whose values `std/gen.vow` makes, and this file does not see that",
            name.name
        );
        return Some(Err(vec![Diag::new(codes::DERIVE_FUNCTION, name.span, message).note("add `import \"std/gen.vow\";`")]));
    }
    let fields = HashSet::new();
    let mut g = Gen {
        data: &data,
        refines: false,
        linear: true,
        params: Vec::new(),
        taken,
        ctors: Vec::new(),
        src,
        globals,
        vis,
        fields: &fields,
        op: Op::Gen,
        word: name.span,
        procs: true,
        with: false,
        must_be_proc: false,
        start: None,
        test: Some(&name.name),
        diags: Vec::new(),
    };
    let needs: Vec<&str> = needs.iter().filter_map(|n| src.get(n.span.start as usize..n.span.end as usize)).collect();
    let text = g.program(ctors, params, &needs);
    if !g.diags.is_empty() {
        return Some(Err(g.diags));
    }
    Some(Ok((data, text)))
}

impl Gen<'_> {
    /// `needs`: the services of the test. `serve` is started from outside, so it has the real ones, as a test without parameters does.
    fn program(&mut self, ctors: Vec<Ctor>, params: &[Param], needs: &[&str]) -> String {
        let (case, x) = (self.data.to_string(), self.var("x"));
        let [c] = ctors.as_slice() else { return String::new() };
        let field = |f: &Field| format!("{}{}: {}", if f.ghost { "ghost " } else { "" }, f.name, self.ty(f.ty, &Names::new()));
        let mut out = format!("type {case} : Own {{ case({}) }}\n", c.fields.iter().map(field).collect::<Vec<_>>().join(", "));
        out += &self.make(&ctors);
        let names = self.names(c, "x");
        let values: Vec<String> = c.fields.iter().map(|f| self.field_var("x", f.name)).collect();
        let all = self.pattern(c, "x", |_, _| true);
        let there = self.pattern(c, "x", |_, f| !f.ghost);
        // A value that the test only borrows is dropped here.
        let lent: Vec<String> = (c.fields.iter().zip(params))
            .filter(|(_, p)| p.mult == Mult::Ref)
            .map(|(f, _)| self.one(Op::Free, f, &names, &["x"]).text)
            .filter(|t| !t.is_empty())
            .collect();
        let call = format!("{}({})", self.test.unwrap_or_default(), values.join(", "));
        let run = match lent.is_empty() {
            true => call,
            false => format!("{{ let {x} = {call}; {}; {x} }}", lent.join("; ")),
        };
        let (needs, running) = match needs.is_empty() {
            true => (String::new(), format!("{case}.run")),
            // A proc that needs something is no value by itself.
            false => (format!(" needs {}", needs.join(", ")), format!("proc({x}: {case}) => {case}.run({x})")),
        };
        out += &format!("proc {case}.run({x}: {case}) -> Bool{needs} {{ match {x} {{ {all} => {run} }} }}\n");
        let out_var = self.var("out");
        let mut show = String::new();
        let mut free = Vec::new();
        for f in c.fields.iter().filter(|f| !f.ghost) {
            if is_proof(f.ty) {
                continue;
            }
            self.op = Op::Show;
            let text = self.one(Op::Show, f, &names, &["x"]).text;
            show +=
                &format!("let {out_var} = vec.push(Str, {out_var}, \"{}\"); let {out_var} = vec.push(Str, {out_var}, {text}); ", f.name);
            self.op = Op::Free;
            let text = self.one(Op::Free, f, &names, &["x"]).text;
            if !text.is_empty() {
                free.push(text);
            }
        }
        let drops: String = free.iter().map(|t| format!("{t}; ")).collect();
        out += &format!(
            "proc {case}.show({x}: {case}) -> vec.Vec(Str) {{ match {x} {{ {there} => {{ let {out_var} = vec.new(Str); {show}{drops}{out_var} }} }} }}\n"
        );
        out += &format!("proc {case}.free({x}: {case}) -> Unit {{ match {x} {{ {there} => {{ {drops}Unit.unit }} }} }}\n");
        out + &format!("proc {case}.serve() -> Bool{needs} {{ gen.serve({case}, {case}.gen, {running}, {case}.show, {case}.free) }}\n")
    }
}
