//! Screens that draw their own pixels: layout, painting and typefaces of `std/ui/`, and pictures of the programs of `examples/ui/`.

mod common;

use common::*;

#[test]
fn boxes_text_and_pixels() {
    let file = root().join("crates/cli/tests/ui/view.vow");
    let res = vow(&["test", file.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    assert!(format!("{}{}", res.stdout, res.stderr).contains("25 passed, 0 failed"), "{}{}", res.stdout, res.stderr);
}

#[test]
fn a_window_without_a_system() {
    let file = root().join("crates/cli/tests/ui/shell.vow");
    let res = vow(&["test", file.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    assert!(format!("{}{}", res.stdout, res.stderr).contains("11 passed, 0 failed"), "{}{}", res.stdout, res.stderr);
}

/// Any events in any order: only what changed is drawn again, and the canvas is always what drawing all of it would give. Try more of them with other numbers.
#[test]
fn only_what_changed_is_drawn_and_nothing_is_forgotten() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("events-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create work dir");
    let events = include_str!("ui/events.txt").replace("STEPS", "400").replace("SEED", "5");
    std::thread::scope(|s| {
        for name in ["gallery", "board", "mail", "settings"] {
            let (dir, events) = (&dir, &events);
            s.spawn(move || {
                let source = std::fs::read_to_string(root().join(format!("examples/ui/{name}.vow"))).expect("read");
                let source = source.replace("proc main() {}\n", "").replace("\nexport ", "\n");
                let more = ["ui/shell", "ui/picture", "ui/face", "ui/paint", "ui/view", "ui/layout", "table", "vec"];
                let imports: String =
                    more.iter().map(|m| format!("import \"std/{m}.vow\";\n")).filter(|i| !source.contains(i.trim())).collect();
                let file = dir.join(format!("{name}.vow"));
                std::fs::write(&file, format!("{imports}{source}{events}")).expect("write");
                let res = vow(&["run", file.to_str().unwrap()]);
                assert_eq!(res.status, Some(0), "{name}: {}{}", res.stdout, res.stderr);
            });
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}

/// What each program shows at its beginning: its name, the width and height of the window, how many pixels of the picture one of the window is, whether it is
/// dark, and the checksum of the picture. The typeface is the one of `std/ui/built.vow`, so that all systems draw the same.
const PICTURES: [(&str, i64, i64, &str, bool, i64); 8] = [
    ("gallery", 1200, 900, "1.0", false, 1387133201),
    ("gallery", 520, 1400, "2.0", true, 579103514),
    ("board", 1200, 700, "1.0", false, 1602929314),
    ("board", 420, 700, "1.5", true, 1704965085),
    ("mail", 1200, 700, "1.0", true, 1888707993),
    ("mail", 520, 700, "2.0", false, 899296261),
    ("settings", 1000, 1200, "1.0", false, 221457829),
    ("settings", 420, 900, "1.25", true, 161448560),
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
