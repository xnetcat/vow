//! What an error about the levels of `std/order.vow` says besides its goal: who would wait for whom, by the names in the call, and what to
//! do. Everything here is text for a declaration that was refused before. It reads the types of the variables at the call as the checker
//! shows them ([`Env::look`]).

use vow_core::{Decl, Diag, FnDecl, Name, Span, Term};
use vow_kernel::codes::{E_AUTO_UNPROVED, E_MISMATCH};
use vow_kernel::{Env, Variable};

use crate::mentions::{mentions, Mention};

/// The calls that wait, with what each waits for.
const WAITS: [(&str, &str); 4] = [
    ("order.send", "until there is room, so until a thread receives from that channel or gives its receiver back"),
    ("order.recv", "until there is a value, so until a thread sends one or gives its sender back"),
    ("order.next", "until there is a question, so until a thread asks one or gives its sender back"),
    ("order.ask", "until the answer is there, so until a thread takes the question and answers it"),
];
/// The calls with which a thread takes ends, or orders those that it has.
const TAKE: [&str; 7] = [
    "order.open",
    "order.open_requests",
    "order.more_senders",
    "order.more_receivers",
    "order.more_askers",
    "order.more_answerers",
    "order.swap",
];
/// The calls that take the ends of the thread that it took last.
const GIVE_BACK: [&str; 8] =
    ["order.close", "order.stop", "order.close_asker", "order.stop_answerer", "order.start", "order.start2", "order.start3", "order.swap"];

/// An end of a channel that a thread holds.
#[derive(Clone, PartialEq)]
struct End {
    name: String,
    /// Whether it is a sender.
    sends: bool,
    /// Whether the channel carries questions.
    asks: bool,
    value: i64,
    room: i64,
    /// The level of the turn from before it was taken.
    back: i64,
}

impl End {
    /// `order.End(order.Out(i64, 4, 3), 4, 0)`.
    fn read(v: &Variable) -> Option<End> {
        let end = arguments(&v.ty.text, "order.End")?;
        let [side, _, back] = &end[..] else { return None };
        let sides = [("order.Out", true, false), ("order.Asks", true, true), ("order.In", false, false), ("order.Answers", false, true)];
        let (sends, asks, of) = sides.into_iter().find_map(|(head, sends, asks)| Some((sends, asks, arguments(side, head)?)))?;
        let [.., value, room] = &of[..] else { return None };
        Some(End { name: v.written.clone(), sends, asks, value: value.parse().ok()?, room: room.parse().ok()?, back: back.parse().ok()? })
    }

    fn owes(&self) -> i64 {
        if self.sends {
            self.value
        } else {
            self.room
        }
    }

    /// The level of the turn after it was taken: `order.above`.
    fn above(&self) -> i64 {
        self.back.max(self.owes()).saturating_add(1)
    }

    /// What others may wait for as long as it is held, and where.
    fn debt(&self) -> String {
        let what = if self.sends { "for a value from" } else { "for room in the channel of" };
        format!("{what} `{}` at level {}", self.name, self.owes())
    }

    /// The call that gives it back.
    fn given_back(&self) -> &'static str {
        match (self.sends, self.asks) {
            (true, false) => "order.close",
            (true, true) => "order.close_asker",
            (false, false) => "order.stop",
            (false, true) => "order.stop_answerer",
        }
    }
}

/// The arguments of `head(a, b(c, d))`, if `text` is that.
fn arguments<'t>(text: &'t str, head: &str) -> Option<Vec<&'t str>> {
    let inner = text.strip_prefix(head)?.strip_prefix('(')?.strip_suffix(')')?;
    let (mut depth, mut from, mut out) = (0, 0, Vec::new());
    for (i, c) in inner.char_indices() {
        match c {
            '(' => depth += 1,
            ')' => depth -= 1,
            ',' if depth == 0 => {
                out.push(inner[from..i].trim());
                from = i + 1;
            }
            _ => {}
        }
    }
    out.push(inner[from..].trim());
    Some(out)
}

/// The level of a turn, or of the turn that a function gives back: the last number in `order.Turn(3)`, `proc(..) -> order.Back(Str, 3)`.
fn level(text: &str) -> Option<i64> {
    let result = text.rfind("-> ").map_or(text, |i| &text[i + 3..]);
    ["order.Turn", "order.Back", "order.Did"].iter().find_map(|head| arguments(result, head)?.last()?.parse().ok())
}

/// The ends that a thread holds whose turn is for the levels from `turn` on, the one taken last in front, down to the turn `until`. A
/// variable stays in scope after it was used, so the levels say which of them are still there. Each variable is one end at most, so this
/// ends whatever the levels are.
fn held(scope: &[Variable], mut turn: i64, until: i64) -> Vec<End> {
    let mut left: Vec<End> = scope.iter().rev().filter_map(End::read).collect();
    let mut out: Vec<End> = Vec::new();
    while turn > until {
        let Some(i) = left.iter().position(|e| e.above() == turn) else { break };
        turn = left[i].back;
        out.push(left.remove(i));
    }
    out
}

fn list(items: Vec<String>) -> String {
    match &items[..] {
        [front @ .., last] if !front.is_empty() => format!("{} and {last}", front.join(", ")),
        _ => items.concat(),
    }
}

fn names(ends: &[End]) -> String {
    list(ends.iter().map(|e| format!("`{}`", e.name)).collect())
}

/// A call of something in `std/order.vow`: its name, where that is, and the arguments that are written.
struct Call<'t> {
    name: &'t Name,
    at: Span,
    args: Vec<&'t Term>,
}

impl Call<'_> {
    /// From the name to the last argument that is written. The smallest term around that is the call.
    fn whole(&self) -> Span {
        self.args.iter().fold(self.at, |s, a| s.to(a.span()))
    }

    /// The variables in scope there.
    fn scope(&self, env: &Env, decl: &Decl) -> Option<Vec<Variable>> {
        Some(env.look(decl, self.whole())?.scope)
    }
}

fn calls(decl: &Decl) -> Vec<Call<'_>> {
    let mut out = Vec::new();
    for f in decl.fns() {
        mentions(f, &mut |m, at| {
            if let Mention::Global(name, args) = m {
                if name.starts_with("order.") {
                    let written = args.iter().filter(|a| !matches!(a, Term::LeftOut { .. } | Term::Auto { .. } | Term::Hole { .. }));
                    out.push(Call { name, at, args: written.copied().collect() });
                }
            }
        });
    }
    out
}

/// The errors `diags` of `decl`, which `env` refused, with what they mean for threads that wait for each other.
pub fn explain_levels(env: &Env, decl: &Decl, diags: Vec<Diag>) -> Vec<Diag> {
    // A program without the library, and the library itself, have nothing of this.
    let without = env.decl(crate::order::RUN).is_none_or(|d| d.span().file == decl.span().file);
    if without || !diags.iter().any(|d| d.code == E_AUTO_UNPROVED || d.code == E_MISMATCH) {
        return diags;
    }
    // The environment knows the name of a declaration that it refused, and looks only at one that it does not have.
    let other = |f: &FnDecl| FnDecl { name: format!("{}%again", f.name).into(), ..f.clone() };
    let decl = &match decl {
        Decl::Fn(f) => Decl::Fn(other(f)),
        Decl::Rec(r) => {
            let mut r = r.clone();
            r.first = other(&r.first);
            r.rest.iter_mut().for_each(|f| *f = other(f));
            Decl::Rec(r)
        }
        _ => return diags,
    };
    let calls = calls(decl);
    let one = |mut d: Diag| {
        match d.code {
            E_AUTO_UNPROVED => {
                if let Some((message, notes)) = waits(env, decl, &calls, d.span) {
                    // That a comparison of two numbers is false says less.
                    d.message = message;
                    d.notes = notes;
                } else if let Some(call) = before(&calls, d.span).filter(|c| TAKE.contains(&&**c.name)) {
                    if d.message.contains("order.fits(") {
                        d.notes.push(format!(
                            "`{}` gives a turn above the level of each end and above the turn from before, and that has to stay below 9223372036854775807",
                            call.name
                        ));
                        d.notes.push(
                            "hint: take lower levels for the channel, or for the lock around it; for a `ghost k` that nobody knows, a condition such as \
                             `where k < 1000000` is enough"
                                .to_string(),
                        );
                    }
                }
            }
            E_MISMATCH => d.notes.extend(out_of_turn(env, decl, &calls, &d).into_iter().flatten()),
            _ => {}
        }
        d
    };
    diags.into_iter().map(one).collect()
}

/// The call whose condition was left out at `at`: the last one that ends before it.
fn before<'c, 't>(calls: &'c [Call<'t>], at: Span) -> Option<&'c Call<'t>> {
    let end = |c: &&Call| c.args.last().map(|a| a.span().end).filter(|e| *e <= at.start && c.at.file == at.file);
    calls.iter().filter(|c| end(c).is_some()).max_by_key(end)
}

/// For a call that would wait below what the thread owes, with its condition left out at `at`: the message, and what it means.
fn waits(env: &Env, decl: &Decl, calls: &[Call], at: Span) -> Option<(String, Vec<String>)> {
    let call = before(calls, at)?;
    let (name, until) = WAITS.iter().find(|(n, _)| *n == &**call.name)?;
    let scope = call.scope(env, decl)?;
    let given: Vec<&Variable> = call.args.iter().filter_map(|a| variable(&scope, a)).collect();
    let x = given.iter().find_map(|v| End::read(v))?;
    let turn = given.iter().filter(|v| v.ty.text.starts_with("order.Turn(")).find_map(|v| level(&v.ty.text))?;
    let (at, which) = if x.sends { (x.room, "room") } else { (x.value, "value") };
    let mut held = held(&scope, turn, i64::MIN);
    let last = held.first() == Some(&x) && *name != "order.ask";
    // What the thread owes for the very end that it waits at does not count, if it took that last.
    let needed = if last { x.back } else { turn };
    if at >= needed {
        // Then something else is wrong with the call.
        return None;
    }
    let under = held.last().map_or(turn, |e| e.back);
    if last {
        held.remove(0);
    }
    held.reverse();
    let message = format!("`{name}({}, ..)` waits at level {at}, and this thread may only wait at a level from {needed} on", x.name);
    let mut debts: Vec<String> = held.iter().map(End::debt).collect();
    if under > 0 {
        debts.insert(0, format!("for what it took before, such as a lock, below level {under}"));
    }
    let raised =
        if under <= at && held.iter().all(|e| e.owes() < at) { "; each end that it takes raises its turn by one at least" } else { "" };
    let mut notes = vec![
        format!("it waits {until}: level {at} is the `{which}` of the channel"),
        format!("meanwhile other threads may wait for this one: {}{raised}", list(debts)),
    ];
    // An end with the same levels is one of the same channel, or as good as that.
    if let Some(o) = held.iter().find(|e| e.sends != x.sends && (e.value, e.room) == (x.value, x.room)) {
        notes.push(format!("`{}` is the other side of the channel: if no other thread has one, this one waits for itself", o.name));
        notes.push(
            "hint: give one of the two sides to a new thread first (`order.start`); `order.pool` sends, works and reads on threads of their own"
                .to_string(),
        );
        return Some((message, notes));
    }
    held.retain(|e| *e != x);
    // It sends to somebody and receives from somebody, which may be the same thread.
    let other_way = held.iter().find(|e| e.sends != x.sends).map(|e| e.name.clone());
    let them = if held.is_empty() { "this one".to_string() } else { names(&held) };
    let raise = format!("hint: `{which} = {needed}` or more for the channel of `{}` is right if", x.name);
    notes.push(match (*name, x.sends) {
        ("order.ask", _) => format!(
            "{raise} the thread that answers never waits for {them}; if it does, the two wait for each other: give {them} back first, or let \
             another thread have it (`order.start`)"
        ),
        (_, sends) => format!(
            "{raise} no thread at its other side waits for {them}; if one does, the two wait for each other: {}, or let another thread have \
             {them} (`order.start`); `order.pool` sends, works and reads on threads of their own",
            if sends { "send with `order.put`, which never waits" } else { "receive with `order.recv_for`, which waits for a limited time" }
        ),
    });
    if let Some(other) = other_way.filter(|_| *name != "order.ask") {
        notes.push(format!(
            "if `{}` and `{other}` lead to the same thread, and the two go back and forth, no levels are right for both: let one ask with `order.ask` \
             and the other one answer (`order.requests`), or `order.call` a server of `order.serve`",
            x.name
        ));
    }
    Some((message, notes))
}

/// The variable in scope that the argument `a` is.
fn variable<'s>(scope: &'s [Variable], a: &Term) -> Option<&'s Variable> {
    let Term::Var { idx, .. } = a else { return None };
    scope.iter().rev().nth(*idx as usize)
}

/// For a turn of another level than the one that is wanted: an end is given back that is not the last one, or a function ends with ends that
/// it still has.
fn out_of_turn(env: &Env, decl: &Decl, calls: &[Call], d: &Diag) -> Option<Vec<String>> {
    let note = |what: &str| d.notes.iter().find_map(|n| level(n.strip_prefix(what)?));
    let (wanted, actual) = (note("expected: ")?, note("actual: ")?);
    let within = |s: Span| s.file == d.span.file && s.start >= d.span.start && s.end <= d.span.end;
    if let Some(call) = calls.iter().find(|c| GIVE_BACK.contains(&&**c.name) && c.args.iter().any(|a| a.span() == d.span)) {
        let scope = call.scope(env, decl)?;
        let given: Vec<End> = call.args.iter().filter_map(|a| End::read(variable(&scope, a)?)).collect();
        let first: Vec<End> = held(&scope, actual, i64::MIN).into_iter().take_while(|e| !given.contains(e)).collect();
        let back: Vec<String> = first.iter().map(|e| format!("`{}({}, ..)`", e.given_back(), e.name)).collect();
        if first.is_empty() || given.is_empty() {
            return None;
        }
        return Some(vec![
            format!("{} {} taken after `{}`, and the end taken last goes first", names(&first), was(&first), given[0].name),
            format!("hint: call {} before this, or change the order of the last two with `order.swap`", list(back)),
        ]);
    }
    let last = calls.iter().filter(|c| within(c.at)).max_by_key(|c| c.at.start)?;
    let left = held(&last.scope(env, decl)?, actual, wanted);
    if left.is_empty() {
        return None;
    }
    let back: Vec<String> = left.iter().map(|e| format!("`{}({}, ..)`", e.given_back(), e.name)).collect();
    Some(vec![
        format!("the turn at the end is one from after {} {} taken: other threads may still wait for that", names(&left), was(&left)),
        format!("hint: give back what the thread still has, with {}, or give it to a new thread with `order.start`", list(back)),
    ])
}

fn was(ends: &[End]) -> &'static str {
    if ends.len() == 1 {
        "was"
    } else {
        "were"
    }
}
