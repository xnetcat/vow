//! Screens that draw their own pixels: layout, painting and typefaces of `std/ui/`, and pictures of the programs of `examples/ui/`.

mod common;

use common::*;

#[test]
fn boxes_text_and_pixels() {
    let file = root().join("crates/cli/tests/ui/view.vow");
    let res = vow(&["test", file.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    assert!(format!("{}{}", res.stdout, res.stderr).contains("23 passed, 0 failed"), "{}{}", res.stdout, res.stderr);
}

/// What each program shows at its beginning: its name, the width and height of the window, how many pixels of the picture one of the window is, whether it is
/// dark, and the checksum of the picture. The typeface is the one of `std/ui/built.vow`, so that all systems draw the same.
const PICTURES: [(&str, i64, i64, &str, bool, i64); 8] = [
    ("gallery", 1200, 900, "1.0", false, 3201009747),
    ("gallery", 520, 1400, "2.0", true, 8874032),
    ("board", 1200, 700, "1.0", false, 1602929314),
    ("board", 420, 700, "1.5", true, 4219142468),
    ("mail", 1200, 700, "1.0", true, 1888707993),
    ("mail", 520, 700, "2.0", false, 899296261),
    ("settings", 1000, 1200, "1.0", false, 3867797377),
    ("settings", 420, 900, "1.25", true, 2935422542),
];

/// When a picture is to look different from now on, look at the file that the message names, and put the new number into the table.
#[test]
fn the_example_programs_look_as_they_should() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("view-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create work dir");
    let mut wrong = Vec::new();
    for name in ["gallery", "board", "mail", "settings"] {
        let source = std::fs::read_to_string(root().join(format!("examples/ui/{name}.vow"))).expect("read");
        let mut shots = String::new();
        for (i, (_, w, h, scale, dark, _)) in PICTURES.iter().enumerate().filter(|(_, p)| p.0 == name) {
            shots.push_str(&format!("  shot(s.state, {w}, {h}, {scale}, {dark}, {:?});\n", dir.join(format!("{i}.png")).to_str().unwrap()));
        }
        let program = format!(
            "import \"std/fs.vow\";\nimport \"std/gzip.vow\";\nimport \"std/ui/picture.vow\";\nimport \"std/ui/face.vow\";\n{}\n\
             proc shot(ref s: Model, w: i64, h: i64, scale: f64, dark: Bool, path: Str) {{\n  \
               let c = picture.of(s, show, w, h, scale, dark, face.built());\n  let rows = picture.rows(c);\n  print_line(gzip.crc32(rows));\n  Str.drop(rows);\n  \
               let png = picture.png(c);\n  match fs.write(path, png) {{ ok => Unit.unit, error(code) => print_line(code) }};\n  \
               Str.drop(png);\n  Str.drop(path);\n  paint.drop(c)\n}}\n\
             proc main() {{\n  let s = begun();\n{shots}  let ok = stage.end(s, fn(s) => free_model(s));\n}}\n",
            source.replace("proc main() {}\n", "")
        );
        let file = dir.join(format!("{name}.vow"));
        std::fs::write(&file, program).expect("write");
        let res = vow(&["run", file.to_str().unwrap()]);
        assert_eq!(res.status, Some(0), "{name}: {}{}", res.stdout, res.stderr);
        let mut got = res.stdout.lines();
        for (i, (_, w, h, scale, dark, want)) in PICTURES.iter().enumerate().filter(|(_, p)| p.0 == name) {
            let sum: i64 = got.next().and_then(|l| l.trim().parse().ok()).expect("a number");
            if sum != *want {
                let path = dir.join(format!("{i}.png"));
                wrong.push(format!("{name} {w}x{h} at {scale}, dark {dark}: {sum}, not {want}: {}", path.display()));
            }
        }
    }
    assert!(wrong.is_empty(), "these look different:\n{}", wrong.join("\n"));
    let _ = std::fs::remove_dir_all(&dir);
}
