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

/// A typeface of TrueType whose letters are all the last sign of `signs`. `table`: `GPOS` or `GSUB` with what is in it.
fn typeface(signs: &[Vec<u8>], table: Option<(&str, Vec<u8>)>) -> Vec<u8> {
    let words = |v: &[u16]| v.iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>();
    let long = |v: &[u32]| v.iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>();
    let count = signs.len() as u16;
    let (mut glyf, mut loca) = (Vec::new(), vec![0]);
    for s in signs {
        glyf.extend(s);
        glyf.resize(glyf.len().next_multiple_of(4), 0);
        loca.push(glyf.len() as u32);
    }
    let last = u32::from(count) - 1;
    let cmap: Vec<u32> = (32..127).flat_map(|c| [c, c, last]).collect();
    let map = [words(&[0, 1, 3, 10, 0, 12, 12, 0]), long(&[16 + 4 * cmap.len() as u32, 0, 95]), long(&cmap)].concat();
    let mut info = vec![0; 27];
    (info[9], info[25]) = (1000, 1);
    let mut across = vec![0; 18];
    (across[2], across[3], across[17]) = (800, 0xFF38, count);
    let mut tables = vec![
        ("cmap", map),
        ("glyf", glyf),
        ("head", words(&info)),
        ("hhea", words(&across)),
        ("hmtx", words(&[600, 0].repeat(signs.len()))),
        ("loca", long(&loca)),
        ("maxp", words(&[1, 0, count])),
    ];
    tables.extend(table);
    let mut file = words(&[1, 0, tables.len() as u16, 0, 0, 0]);
    let mut body = Vec::new();
    for (name, bytes) in &tables {
        file.extend(name.as_bytes());
        file.extend(long(&[0, (12 + 16 * tables.len() + body.len()) as u32, bytes.len() as u32]));
        body.extend(bytes);
        body.resize(body.len().next_multiple_of(4), 0);
    }
    file.extend(body);
    file
}

/// A file that nobody checks may say that a letter is made of itself, or that thousands of tables are to be looked at for each pair of letters:
/// the letters are wrong then, and the program goes on.
#[test]
fn broken_typefaces_keep_nobody_waiting() {
    let words = |v: &[u16]| v.iter().flat_map(|x| x.to_be_bytes()).collect::<Vec<u8>>();
    // A square; and a sign made of `n` times the sign `of`.
    let square = [words(&[1, 50, 0, 500, 700, 3, 0]), vec![1; 4], words(&[50, 450, 0, 0xFE3E, 0, 0, 700, 0])].concat();
    let made = |of: u16, n: usize| {
        let part = |i| [words(&[if i + 1 < n { 0x22 } else { 2 }, of]), vec![0, 0]].concat();
        [words(&[0xFFFF, 0, 0, 600, 700]), (0..n).flat_map(part).collect()].concat()
    };
    // One feature with 60000 lookups, whose tables are wherever the numbers lead.
    let many = |tag: &str| {
        let lookups: Vec<u16> = (0..60000).collect();
        [words(&[1, 0, 0, 10, 10, 1]), tag.as_bytes().to_vec(), words(&[8, 0, 60000]), words(&lookups)].concat()
    };
    let files = [
        ("itself", typeface(&[Vec::new(), made(1, 65)], None)),
        ("steps", typeface(&[Vec::new(), square.clone(), made(1, 65), made(2, 65), made(3, 65), made(4, 65)], None)),
        ("pairs", typeface(&[Vec::new(), square.clone()], Some(("GPOS", many("kern"))))),
        ("joined", typeface(&[Vec::new(), square.clone()], Some(("GSUB", many("liga"))))),
        ("good", typeface(&[Vec::new(), square.clone(), made(1, 3)], None)),
    ];
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("typefaces-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create work dir");
    let program = "import \"std/fs.vow\";\nimport \"std/env.vow\";\nimport \"std/text.vow\";\nimport \"std/vec.vow\";\nimport \"std/ui/paint.vow\";\nimport \"std/ui/truetype.vow\";\n\
        proc main() {\n  let names = match env.args() { ok(l) => text.to_vec(l), error(code) => vec.new(Str) };\n  for i in 0..vec.len(names) {\n    match fs.read(names[i]) {\n      error(code) => print_line(code),\n      ok(s) => match truetype.open(s, 0) {\n\
        none => print_line(\"no typeface\"),\n        some(t) => {\n          let g = truetype.sign(t, 'a');\n\
        let v = vec.push(vec.push(vec.new(i64), g), g);\n          let joined = truetype.join(t, v, 0);\n          let near = truetype.kerning(t, g, g);\n\
        let m = truetype.draw(t, g, 20.0, 0.0, 0.0, false);\n          print_line($\"{g} {joined.many} {near} {m.w} by {m.h}\");\n\
        paint.free_mask(m);\n          vec.drop(v);\n          truetype.free(t)\n        },\n      },\n    }\n  }\n  vec.free_all(names, fn(s) => Str.drop(s))\n}\n";
    let file = dir.join("t.vow");
    std::fs::write(&file, program).expect("write");
    let exe = dir.join("t");
    let res = vow(&["build", file.to_str().unwrap(), "-o", exe.to_str().unwrap()]);
    assert_eq!(res.status, Some(0), "{}{}", res.stdout, res.stderr);
    for (name, bytes) in files {
        let path = dir.join(name);
        std::fs::write(&path, bytes).expect("write");
        let res = run_cmd(std::process::Command::new(&exe).arg(&path), std::time::Duration::from_secs(20));
        assert!(!res.timed_out, "{name}: still busy");
        let want = match name {
            "itself" => "1 0 0 0 by 0\n",
            "good" => "2 0 0 10 by 15\n",
            _ => "",
        };
        assert!(res.status == Some(0) && (want.is_empty() || res.stdout == want), "{name}: {}{}", res.stdout, res.stderr);
    }
    let _ = std::fs::remove_dir_all(&dir);
}
