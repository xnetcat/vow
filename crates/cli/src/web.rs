//! What `vow build` adds for a host in JavaScript: the description of a module's exports, and
//! with `--target web` the directory of files that a browser needs (`bundle`).

use vow_lower::{HostType, Interface};

use crate::json::Json;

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
