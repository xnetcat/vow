//! What the parser and the kernel agree on for `e?` (docs/LANGUAGE.md 6.9), and which function
//! of the library frees a value of which type, for `e?` and for `derive (free)`.
//!
//! The parser writes `let x = e?; rest` as a match on `e` with two arms that no program can
//! write: [`SUCCESS`]`(x) => rest`, and [`FAILURE`]` => ?`, or `=> break(?)` in a loop. The kernel
//! replaces them with one arm for each constructor of the type of `e` before it checks them.

/// The constructor of the arm with the rest of the block.
pub const SUCCESS: &str = "%?";
/// The constructor of the arm that stands for all others. Its body has a hole where the result goes.
pub const FAILURE: &str = "%!";

/// The names of the constructors whose value `e?` is. All others are passed on.
pub const SUCCESSES: [&str; 2] = ["ok", "some"];

/// The function that frees a value of the data type or builtin type `head`: the one whose
/// functions for the elements are `fn`s, and the one that takes procs for them. These are
/// `T.free` and `T.free_with`, where the library has no other names. Whether they exist is for
/// the caller to see.
pub fn free(head: &str) -> (String, String) {
    let one = |n: &str| (n.to_string(), n.to_string());
    let module = head.split('.').next().unwrap_or(head);
    match head {
        "Str" | "Array" | "Bytes" | "I32s" | "I16s" | "F32s" => one(&format!("{head}.drop")),
        "fun.Proc" => one("fun.drop"),
        "fun.Once" => one("fun.drop_once"),
        "chan.Sender" => one("chan.close"),
        "chan.Receiver" => one("chan.finish"),
        "json.Value" | "html.Node" | "site.Site" => one(&format!("{module}.free")),
        "http.Headers" => one("http.drop_headers"),
        "http.Request" => one("http.drop_request"),
        "http.Response" => one("http.drop_response"),
        "tls.Identity" => one("tls.drop_identity"),
        "tls.Live" => one("tls.drop_live"),
        "csv.Row" => one("csv.free_row"),
        "url.Field" => one("url.free_field"),
        "text.List" => one("text.drop_list"),
        "net.Addresses" => one("net.drop_addresses"),
        "shared.Cell" => one("shared.drop"),
        "box.Box" => ("box.free".into(), "box.free_with".into()),
        "arc.Arc" => one("arc.free"),
        "args.Program" => one("args.free"),
        "args.Spec" => one("args.free_spec"),
        "args.Result" => one("args.free_result"),
        "x509.Pool" => one("x509.drop"),
        "x509.Lists" => one("x509.drop_lists"),
        "set.Set" | "intset.Set" | "url.Url" | "bigint.Int" | "decimal.Dec" | "semver.Version" | "regex.Regex" => {
            one(&format!("{module}.free"))
        }
        "vec.Vec" | "list.List" => (format!("{module}.free_all"), format!("{module}.drain")),
        // The first three have no `drain` yet.
        "deque.Deque" | "heap.Heap" | "ordmap.Map" | "map.Map" | "intmap.Map" | "table.Table" => {
            (format!("{module}.free"), format!("{module}.drain"))
        }
        _ => (format!("{head}.free"), format!("{head}.free_with")),
    }
}
