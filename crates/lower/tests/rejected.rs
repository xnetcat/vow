//! Every lowering error of version 1 has a program that triggers it.

mod common;

use common::*;
use vow_lower::codes::*;

const MAIN: &str = "proc main() -> i64 { 0 }\n";

#[test]
fn extern_signatures_outside_the_host_interface() {
    for decl in [
        r#"extern proc bad(s: Str) -> Unit = "env" "bad";"#,
        r#"extern proc bad(ghost n: i64) -> Unit = "env" "bad";"#,
        r#"extern proc bad(u: Unit) -> Unit = "env" "bad";"#,
        r#"extern proc bad() -> Str = "env" "bad";"#,
        r#"extern proc bad(n: i64, ref a: Array(i64, n)) -> Unit = "env" "bad";"#,
        r#"extern proc bad(x: i64) -> Eq(i64, x, x) = "env" "bad";"#,
    ] {
        // Rejected at the declaration even though `main` does not call it.
        let d = lower_err(&format!("{decl}\n{MAIN}"));
        assert!(d.iter().all(|d| d.code == E_EXTERN_SIG), "{decl}: {d:#?}");
        assert_eq!(d.len(), 1, "{decl}");
    }
}

#[test]
fn export_signatures_outside_the_host_interface() {
    for decl in [
        "export fn bad(u: Unit) -> i64 { 0 }",
        "export fn bad(ghost n: i64) -> i64 { 0 }",
        "export fn memory() -> i64 { 0 }",
        "export fn bad(x: i64) -> Eq(i64, x, x) { refl(i64, x) }",
        "type P { mk(a: i64) }\nexport fn bad(p: P) -> i64 { 0 }",
    ] {
        rejects(&format!("{decl}\n{MAIN}"), E_EXPORT_SIG);
    }
    // For Linux, `export` has no effect, so the same programs lower.
    for decl in ["export fn bad(u: Unit) -> i64 { 0 }", "export fn memory() -> i64 { 0 }"] {
        let env = check(&format!("{decl}\n{MAIN}"));
        assert!(vow_lower::lower_for(&env, vow_backend::Target::X86_64Linux).is_ok());
    }
}

#[test]
fn externs_cannot_bind_the_runtime_module() {
    // Printing any memory, or ending the program with any status; also a name the runtime
    // does not have, and an extern that `main` calls.
    for decl in [
        r#"extern proc peek(addr: i64, len: i64) -> Unit = "vow" "print_bytes";"#,
        r#"extern proc die(code: i64) -> Unit = "vow" "abort";"#,
        r#"extern proc out(x: i64) -> Unit = "vow" "print_i64";"#,
        r#"extern proc other(ref s: Str) -> i64 = "vow" "anything";"#,
    ] {
        let d = lower_err(&format!("{decl}\n{MAIN}"));
        assert_eq!(d.iter().map(|d| d.code).collect::<Vec<_>>(), [E_EXTERN_SIG], "{decl}");
        assert!(d[0].message.contains("reserved for the runtime"), "{}", d[0].message);
    }
    rejects("extern proc die(code: i64) -> Unit = \"vow\" \"abort\";\nproc main() -> i64 { die(7); 0 }", E_EXTERN_SIG);
}

#[test]
fn externs_of_one_import_with_different_signatures() {
    let first = r#"extern proc z(a: i64, b: i64) -> Unit = "env" "f";"#;
    for second in [
        // The same two Wasm integers, but an address and a length to the host.
        r#"extern proc a(ref s: Str) -> Unit = "env" "f";"#,
        r#"extern proc a(a: i64) -> Unit = "env" "f";"#,
        r#"extern proc a(a: i64, b: Bool) -> Unit = "env" "f";"#,
        r#"extern proc a(a: i64, b: i64) -> i64 = "env" "f";"#,
    ] {
        let src = format!("{first}\n{second}\n{MAIN}");
        let d = lower_err(&src);
        assert_eq!(d.iter().map(|d| d.code).collect::<Vec<_>>(), [E_EXTERN_SIG], "{second}");
        // Reported at the later declaration, whatever their names, naming the first.
        assert!(d[0].span.start as usize >= first.len(), "{d:?}");
        assert!(d[0].message.contains("`z`"), "{}", d[0].message);
    }
    // Another module or another name is another import.
    let ok = format!("{first}\nextern proc a(a: i64) -> Unit = \"env\" \"g\";\nextern proc b(a: i64) -> Unit = \"env2\" \"f\";\n{MAIN}");
    assert!(vow_lower::lower(&check(&ok)).is_ok());
}

#[test]
fn the_interface_is_checked_without_lowering() {
    // Every violation, in one program whose `main` reaches none of them.
    let src = r#"
extern proc ep(x: i64) -> Eq(Bool, true, false) = "m" "n";
extern proc rt(code: i64) -> Unit = "vow" "abort";
extern proc one(a: i64) -> Unit = "m" "same";
extern proc two(a: Bool) -> Unit = "m" "same";
export fn memory() -> i64 { 0 }
export fn proof(x: i64) -> Eq(i64, x, x) { refl(i64, x) }
export proc hook(f: (x: i64) -> i64) -> i64 { f(1) }
export fn fine(x: i64, b: Bool) -> Bool { b }
extern proc good(ref s: Str) -> Bool = "m" "good";
"#;
    let codes = |d: &[vow_core::Diag]| d.iter().map(|d| d.code).collect::<Vec<_>>();
    let want = [E_EXTERN_SIG, E_EXTERN_SIG, E_EXTERN_SIG, E_EXPORT_SIG, E_EXPORT_SIG, E_EXPORT_SIG];
    // No `main` is needed, and the diagnostics are exactly those of lowering.
    let without_main = vow_lower::check_interface(&check(src));
    assert_eq!(codes(&without_main), want, "{without_main:#?}");
    let env = check(&format!("{src}{MAIN}"));
    let checked = vow_lower::check_interface(&env);
    let Err(lowered) = vow_lower::lower(&env) else { panic!("lowered") };
    // But for the reason why a library for C cannot have it either.
    let parts = |d: &[vow_core::Diag]| d.iter().map(|d| format!("{} {} {:?}", d.code, d.message, d.span)).collect::<Vec<_>>();
    assert_eq!(parts(&checked), parts(&lowered));
    assert!(checked.iter().any(|d| d.message.contains("hook") && d.notes.iter().any(|n| n.contains("in a library for C"))));

    // Nothing else is checked: these are errors of lowering, not of the interface.
    let other = "type Nat { z, s(n: Nat) }\nexport fn f(x: i64) -> i64 { match Nat.z { z => 0, s(n) => 1 } }\nproc main() -> i64 { 0 }";
    assert!(vow_lower::check_interface(&check(other)).is_empty());
    assert!(vow_lower::lower(&check(other)).is_err());
    // A `main` that cannot start a program is wrong for whoever only checks it, too.
    for (main, actual) in [
        ("fn main() -> i64 { 0 }", "fn main with 0 parameter(s) returning i64"),
        ("proc main() -> Bool { true }", "proc main with 0 parameter(s) returning Bool"),
        ("proc main(ghost h: Eq(Bool, true, false)) -> i64 { 1 }", "proc main with 1 parameter(s) returning i64"),
        ("proc main(n: i64) -> Eq(i64, n, n) { refl(i64, n) }", "proc main with 1 parameter(s) returning Eq(i64, n, n)"),
    ] {
        let env = check(main);
        let checked = vow_lower::check_interface(&env);
        assert_eq!(codes(&checked), [E_MAIN_TYPE], "{main}");
        assert_eq!(checked[0].notes, [format!("actual: {actual}")], "{main}");
        let Err(lowered) = vow_lower::lower(&env) else { panic!("lowered") };
        assert_eq!(format!("{checked:?}"), format!("{lowered:?}"));
    }
    let alias = "fn Int() -> Type { i64 }\nproc main() -> Int() { 0 }";
    assert!(vow_lower::check_interface(&check(alias)).is_empty());
    // A type that is only definitionally `i64` is allowed.
    let alias = "fn Int() -> Type { i64 }\nexport fn f(x: Int()) -> Int() { x }\nextern proc e(x: Int()) -> Int() = \"m\" \"e\";";
    assert!(vow_lower::check_interface(&check(alias)).is_empty());
}

#[test]
fn recursive_data_that_is_not_linear() {
    rejects(
        "type Nat { z, s(n: Nat) }\nfn one() -> Nat { Nat.s(Nat.z) }\nproc main() -> i64 { match one() { z => 0, s(n) => 1 } }",
        E_RECURSIVE_DATA,
    );
}

#[test]
fn every_code_is_listed_once() {
    let mut seen = std::collections::HashSet::new();
    for (code, _) in ALL {
        assert!(seen.insert(*code), "{code} listed twice");
    }
    for c in [E_EXTERN_SIG, E_EXPORT_SIG] {
        assert!(seen.contains(c));
    }
}
