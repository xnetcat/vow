//! `vow help`, and `vow help CMD` or `vow CMD --help`: the usage of one command, what it does, its options and an example.

use crate::codes::E_MISCOMPILED;
use vow_core::Diag;

/// A command as the help shows it.
pub struct Command {
    pub name: &'static str,
    /// One or more lines, each beginning with two spaces and `vow`.
    usage: &'static str,
    about: &'static str,
    /// Of [`OPTIONS`], in this order.
    options: &'static [&'static str],
    pub example: &'static str,
}

impl Command {
    pub fn about(&self) -> &'static str {
        self.about
    }

    /// Whether its help gives the option `name` a value, as in `--filter TEXT`.
    #[cfg(test)]
    pub fn takes_value(&self, name: &str) -> bool {
        self.options.contains(&name)
            && option(name)
                .trim_start()
                .strip_prefix(name)
                .and_then(|t| t.strip_prefix(' '))
                .is_some_and(|t| t.starts_with(char::is_uppercase))
    }

    /// The options in its usage, each once.
    pub fn words(&self) -> Vec<&'static str> {
        let mut out: Vec<&str> = Vec::new();
        for w in self.usage.split(|c: char| !c.is_ascii_alphanumeric() && c != '-') {
            let name = w.trim_start_matches('-');
            if w.starts_with('-') && !name.is_empty() && !out.contains(&w) {
                out.push(w);
            }
        }
        out.push("--help");
        out
    }
}

/// What each option means, by the names that [`Command::options`] uses.
const OPTIONS: &[(&str, &str)] = &[
    ("--json", "--json        print one JSON document on stdout instead of text"),
    ("--no-cache", "--no-cache    check every declaration, reading and writing no proof cache"),
    ("--no-recheck", "--no-recheck  check with the kernel alone, without the second checker"),
    ("--ends", "--ends        say which `proc`s end, and what is in the way in the others"),
    ("--stack", "--stack       say how much stack each thread needs, and which recursion has no bound"),
    ("--waits", "--waits       say where threads wait for each other without an order, so that they could do it in a circle"),
    ("--most", "--most BYTES  with --stack: more than that, as in 65536 or 64K, is an error"),
    ("--no-opt", "--no-opt      do not optimise the generated code; that for x86-64 is not compared with the program then (E4120)"),
    ("--no-simd", "--no-simd     use no vector instructions: for WebAssembly engines without simd128"),
    ("--no-validate", "--no-validate do not compare the machine code with the program (E4120)"),
    ("--counts", "--counts      also print how much of the machine code and of the passes was compared, and what was not"),
    (
        "--cpu",
        "--cpu C       for x86-64: use the instructions of processor C everywhere, `native` for this machine's or `avx2`.
              Without it a program runs on every processor and looks when it starts whether there is AVX2",
    ),
    ("--target", "--target T    what to build for, on any machine; without it, and for `vow run` and `vow test`, this one"),
    ("-o", "-o OUT        the file to write, or the directory for a page; without it, one named after FILE"),
    (
        "--threads",
        "--threads     for WebAssembly: `par let` uses threads also in a program without `spawn` and channels.
              Such a module shares its memory, which a browser allows only on a page that is served
              with two headers (docs/WEB.md)",
    ),
    ("--small", "--small       for WebAssembly: the smallest module instead of the fastest. Loops over many numbers are much slower"),
    (
        "--stoppable",
        "--stoppable   with --target wasm: the module asks its host now and then whether to go on, so that vow.js can end it
              after some time (`patience`). Pages and modules with threads always do",
    ),
    (
        "--loader",
        "--loader      with --target wasm: also write vow.js beside the module, which runs it in Node, Bun, Deno or a page, and types for TypeScript
              (docs/WEB.md)",
    ),
    (
        "--emit",
        "--emit KIND   not a program, but its `export`s as a library for C, and the header for it (docs/FFI.md):
              obj (an object file), lib (a static library) or shared (a shared library)",
    ),
    (
        "web",
        "--target web  write a directory for a web server: a page written with std/ui.vow as a module, the
              scripts that run it, and index.html, whose title, language (en), style sheet and
              start of all addresses (such as / when it is shown at several) are options;
              --script gives the browser's side of the program's own `extern proc`s",
    ),
    ("--window", "--window      a page written with std/ui.vow in a window of its own instead of a browser (docs/UI.md, \"Windows\")"),
    ("--", "-- ARG...     arguments for the program (`env.args` of std/env.vow)"),
    ("--filter", "--filter TEXT      run only the tests with TEXT in their names"),
    ("--exact", "--exact            run only the one with exactly the name of --filter"),
    ("--timeout", "--timeout SECONDS  stop a test after this time"),
    ("--memory", "--memory MIB       the most memory that a test may take"),
    ("--jobs", "--jobs N           run so many tests at the same time"),
    ("--rerun", "--rerun            run also the tests that passed and have not changed since"),
    ("--cases", "--cases N          make so many values for a test with parameters, not 200"),
    ("--seed", "--seed N           make other values"),
    ("--shrink", "--shrink SECONDS   look for smaller values that fail for at most this time, not 20 seconds"),
    ("--schedules", "--schedules N      run a test with threads in up to N orders of them, and in all when there are no more"),
    ("--order", "--order ORDER      run one test with threads again in the order that a failure printed"),
    ("--replay", "--replay CHOICES   run one case again, with the choices that a failure printed"),
    ("--check", "--check       write nothing; exit with 1 when a file is not in the layout"),
    ("--at", "--at LINE:COL what is at this place: its type, the goal, a name's signature and comment, what is in scope"),
    ("--symbols", "--symbols     every declaration of the file, without the bodies"),
    ("--path", "--path DIR    the package in a directory, relative to this package"),
    ("--git", "--git URL     the package in a git repository, at the commit --rev, given in full"),
    ("--list", "--list        the names of the parts, each with when to read it"),
    ("--watch", "--watch       run again after each change of a file, until Ctrl-C"),
    ("--within", "--within PERCENT   measure until the median is known this well, not to 1 %"),
    ("--seconds", "--seconds S        the most time for each, not 3 s"),
    ("--save", "--save DIR         keep the results and the executables in a new directory"),
    ("--against", "--against DIR      run the executables of an earlier --save in turns with the new ones, and say what is slower"),
    ("--fix", "--fix         change the files, where there is a fix"),
    ("--rule", "--rule NAMES  look only for these, or for `all`"),
    ("--rules", "--rules       the names of the rules, each with what it finds"),
    ("pages", "-o DIR        the directory to write to, not `doc`; one with files that are not from `vow doc` is left alone"),
    ("--markdown", "--markdown    write Markdown and no web pages"),
    ("tries", "--check       write nothing: only check the files and try the examples"),
    ("--run-examples", "--run-examples   run every example, also one that does something outside of its process: only for a project that you trust"),
    ("symbols", "--symbols     for Linux: with the names of the functions and the lines of their declarations, for perf and gdb"),
    ("--heap", "--heap        count what each function allocates; the program is then built without optimisation"),
    ("profiled", "--seconds S   stop the program after this time, for one that does not end by itself (Ctrl-C does it, too)"),
    ("flames", "-o OUT        the page to write; without it, FILE with .profile.html for .vow"),
    ("newer", "--check       change nothing, and exit with 1 when there is a newer release"),
    ("--cli", "--cli         a tool for the command line that reads options, files and its input"),
    ("--lib", "--lib         a library alone, with a test over many values"),
    ("--server", "--server      a web server that answers with JSON, and tests of its answers"),
    ("--page", "--page        a page written with std/ui.vow, and a server that sends it with its first view"),
];

/// Those that the overview explains.
const COMMON: &[&str] =
    &["--json", "--no-cache", "--no-recheck", "--no-opt", "--no-simd", "--no-validate", "--cpu", "--target", "--threads", "web", "--"];

pub const ALL: &[Command] = &[
    Command {
        name: "check",
        usage: "  vow check FILE|URL [--window] [--ends] [--waits] [--stack [--most BYTES] [--no-validate]] [--json] [--watch] [--no-cache] [--no-recheck]",
        about: "Checks a program and builds nothing. FILE is its root file; the files it imports are loaded with it. URL is as for `vow run`.
Exit status: 0 it is right, 1 diagnostics, 2 usage or IO error.",
        options: &["--window", "--ends", "--waits", "--stack", "--most", "--no-validate", "--json", "--watch", "--no-cache", "--no-recheck"],
        example: "vow check prog.vow",
    },
    Command {
        name: "build",
        usage: "  vow build FILE [--target wasm|wasi|wasi2|component|linux-x86_64|linux-arm64|macos-arm64|macos-x86_64|windows-x86_64|windows-arm64|freebsd-x86_64] [-o OUT] [--window] [--json] [--no-cache] [--no-recheck] [--no-opt] [--no-simd] [--no-validate] [--counts] [--cpu native|avx2] [--threads] [--small] [--stoppable] [--loader] [--symbols]
  vow build FILE --emit obj|lib|shared [--target linux-x86_64|linux-arm64|macos-arm64|windows-x86_64|windows-arm64] [-o OUT] [..]
  vow build FILE --target web [-o DIR] [--title TEXT] [--lang TAG] [--style FILE] [--script FILE] [--base PATH] [..]",
        about: "Checks a program and writes an executable, a library for C, a WebAssembly module or a page.
Exit status: 0 written, 1 diagnostics, 2 usage or IO error.",
        options: &["--target", "-o", "--emit", "web", "--window", "--loader", "--threads", "--small", "--stoppable", "symbols", "--no-opt", "--no-simd", "--no-validate", "--counts", "--cpu", "--json", "--no-cache", "--no-recheck"],
        example: "vow build prog.vow -o prog",
    },
    Command {
        name: "run",
        usage: "  vow run FILE|URL [--window] [--no-cache] [--no-recheck] [--no-opt] [--no-simd] [--no-validate] [--cpu native|avx2] [-- ARG...]",
        about: "Checks a program, builds it for this machine and starts it. URL is a program of one file at https://.. and may end in
`#sha256=` and the digest that it must have; what it can reach of the system is said before it starts, as `vow effects` does.
Exit status: that of the program (main's result, low 8 bits), 125 if it does not check or build, 126 if FILE cannot be read or the executable cannot be written or started.",
        options: &["--", "--window", "--no-opt", "--no-simd", "--no-validate", "--cpu", "--no-cache", "--no-recheck"],
        example: "vow run prog.vow -- input.txt",
    },
    Command {
        name: "new",
        usage: "  vow new NAME [--cli|--lib|--server|--page]",
        about: "Makes a package in the new directory NAME that checks, passes its tests and runs: vow.pkg and vow.lock, a library, a
program, tests, .gitignore, and AGENTS.md with CLAUDE.md, which tell coding agents how to work there.",
        options: &["--cli", "--lib", "--server", "--page"],
        example: "vow new app --server",
    },
    Command {
        name: "add",
        usage: "  vow add NAME --path DIR | --git URL --rev COMMIT",
        about: "Adds a dependency to the package that the working directory is in: to vow.pkg and vow.lock.",
        options: &["--path", "--git"],
        example: "vow add geom --path ../geom",
    },
    Command {
        name: "fetch",
        usage: "  vow fetch",
        about: "Gets the dependencies in git and writes vow.lock again, after vow.pkg was changed by hand.",
        options: &[],
        example: "vow fetch",
    },
    Command {
        name: "test",
        usage: "  vow test [FILE...] [--filter TEXT] [--exact] [--json] [--timeout SECONDS] [--memory MIB] [--jobs N]
           [--cases N] [--seed N] [--shrink SECONDS] [--replay CHOICES]
           [--schedules N] [--order ORDER] [--rerun] [--watch] [--no-cache] [--no-recheck] [--no-opt] [--no-validate]",
        about: "Runs every `proc test.NAME(..) -> Bool` of the files, without files those of the package here, each in a process of its
own. `true` passes. One with parameters has to hold for all values: it runs with many, and the smallest that fail are printed.
With --schedules one with threads runs in many orders of them, and the simplest that fails is told step by step.
One that passed and cannot end otherwise is not run again, and the output says what changed for those that are.
Exit status: 0 all passed, 1 one failed or a file does not check,
2 usage or IO error.",
        options: &[
            "--filter", "--exact", "--timeout", "--memory", "--jobs", "--cases", "--seed", "--shrink", "--replay", "--schedules", "--order", "--rerun", "--watch", "--json", "--no-cache", "--no-recheck", "--no-opt", "--no-validate",
        ],
        example: "vow test --filter parse",
    },
    Command {
        name: "bench",
        usage: "  vow bench [FILE...] [--filter TEXT] [--exact] [--within PERCENT] [--seconds S] [--save DIR] [--against DIR] [--json]
           [--no-cache] [--no-recheck] [--no-opt]
  vow bench [--within PERCENT] [--seconds S] [--json] -- CMD.. [-- CMD..]...",
        about: "Measures every `bench \"name\" { .. }` of the files, without files those of the package here, or whole programs, which it runs in
turns. Prints the median, how far it can be off, the range of 80 % of the samples, and the instructions where the system counts them.
Exit status: 0 measured, 1 one failed, is slower than the one of --against, or a file does not check, 2 usage or IO error.",
        options: &["--filter", "--exact", "--within", "--seconds", "--save", "--against", "--json", "--no-cache", "--no-recheck", "--no-opt"],
        example: "vow bench --filter sort --save before",
    },
    Command {
        name: "lint",
        usage: "  vow lint [FILE...] [--fix] [--rule NAME[,NAME]...] [--json] [--watch] [--no-cache]
  vow lint --rules",
        about: "Says what the files, without files those of the package here, can do without: names that nothing uses, conditions that are always
true, copies that a borrow would save. Each fix was tried: with it everything still checks. `// lint: allow NAME: why` above a
declaration or on a line keeps what is meant like that. Exit status: 0 nothing found or all of it fixed, 1 something is left or a
file does not check, 2 usage or IO error.",
        options: &["--fix", "--rule", "--rules", "--json", "--watch", "--no-cache"],
        example: "vow lint --fix",
    },
    Command {
        name: "doc",
        usage: "  vow doc [FILE...] [-o DIR] [--markdown] [--check] [--run-examples] [--json] [--no-cache]",
        about: "Writes the documentation of the files, without files that of the package here: each declaration with its comment, the laws that
are proved about it, what it assumes and what it reaches of the system, with links and a search. FILE may be a module of the library,
such as std/vec.vow, and `std` is all of it. A block ```vow in a comment is an example: it is run, and has to be true.
One that reaches files, the network, the environment, other programs or C is only checked, unless --run-examples is given.
Exit status: 0 written, 1 a file does not check or an example does not hold, 2 usage or IO error.",
        options: &["pages", "--markdown", "tries", "--run-examples", "--json", "--no-cache"],
        example: "vow doc -o out/doc",
    },
    Command {
        name: "profile",
        usage: "  vow profile FILE [--heap] [--seconds S] [-o OUT.html] [--json] [--no-cache] [--no-recheck] [--no-opt] [--no-simd] [-- ARG...]",
        about: "Runs a program and says in which functions it spends its time: a table, and a flame graph as a page without outside
addresses. It looks at the program up to a thousand times a second, and needs no other tool. It runs on Linux on
x86-64 only.
Exit status: 0 it ran, whatever its own status, 1 it does not check, 2 usage or IO error.",
        options: &["--heap", "profiled", "flames", "--json", "--", "--no-cache", "--no-recheck", "--no-opt", "--no-simd"],
        example: "vow profile prog.vow -- input.txt",
    },
    Command {
        name: "fmt",
        usage: "  vow fmt FILE... [--light] [--check]",
        about: "Writes the files in the one layout. With --light also in the short forms of the language, wherever a declaration keeps its
meaning; `vow expand` shows the way back. Exit status: 0 done, 1 a file cannot be parsed (with --light: does not check), or with
--check is not in the layout.",
        options: &["--light", "--check"],
        example: "vow fmt prog.vow",
    },
    Command {
        name: "expand",
        usage: "  vow expand FILE",
        about: "Prints what the file does not say itself: the functions of each `derive`, each declaration without its short forms, what
`needs` adds to a proc, and what each `?` does with a failure.",
        options: &[],
        example: "vow expand prog.vow",
    },
    Command {
        name: "effects",
        usage: "  vow effects FILE [--window] [--json]",
        about: "Says what a program reaches of the system (files, the network, the clock, threads, ..), with a shortest way to each,
and what of it each dependency reaches. `allow` in vow.pkg sets limits that `vow check` and `vow build` enforce.",
        options: &["--window", "--json"],
        example: "vow effects prog.vow",
    },
    Command {
        name: "core",
        usage: "  vow core FILE -o OUT",
        about: "Checks the program and writes its declarations, with all that it imports, as both checkers accepted them: as bytes, for
another checker. docs/internals/self.md describes them, and apps/vcheck reads them.",
        options: &["-o"],
        example: "vow core prog.vow -o prog.core",
    },
    Command {
        name: "query",
        usage: "  vow query FILE --at LINE:COL | --symbols [--json]",
        about: "Answers a question about a file, also about one that does not check. FILE may be a module of the library, such as
std/vec.vow.",
        options: &["--at", "--symbols", "--json"],
        example: "vow query prog.vow --at 7:3",
    },
    Command {
        name: "lsp",
        usage: "  vow lsp",
        about: "The language server, which an editor starts; docs/EDITORS.md says how.",
        options: &[],
        example: "vow lsp",
    },
    Command {
        name: "guide",
        usage: "  vow guide [TOPIC... | CODE... | MODULE... | FUNCTION... | --list]",
        about: "Prints the guide for agents, for this version of the language: all of it, or the parts that are named. For the code of an
error it prints a program that has it, and its repair; for a module of the library, such as `vec`, what a program calls,
with the types; for a function, such as `vec.push`, all that is said about it.",
        options: &["--list"],
        example: "vow guide proofs",
    },
    Command {
        name: "mcp",
        usage: "  vow mcp [DIR] [--timeout SECONDS]",
        about: "Gives a coding agent check, query, expand, guide and test as tools of the Model Context Protocol, over standard input and
output, for the files in DIR; docs/AGENT_SETUP.md says how a client starts it. A call may take 600 seconds, or --timeout.",
        options: &[],
        example: "vow mcp",
    },
    Command {
        name: "update",
        usage: "  vow update [--check]",
        about: "Puts the newest release in the place of this `vow`, and of the tools that `install.sh` put beside it, after comparing the
archives with their SHA-256 sums. Nothing else asks for releases. It needs `curl` and `tar`. A `vow` that cargo or a package manager installed stays as it is.
Exit status: 0 this is the newest or was replaced, 1 with --check when there is a newer one, 2 usage or IO error.",
        options: &["newer"],
        example: "vow update",
    },
    Command {
        name: "completions",
        usage: "  vow completions bash|zsh|fish",
        about: "Prints what the shell needs to complete commands, options and files, for its start file or a file in its directory of
completions, such as ~/.local/share/bash-completion/completions/vow.",
        options: &[],
        example: "vow completions bash",
    },
];

fn option(name: &str) -> &'static str {
    OPTIONS.iter().find(|(n, _)| *n == name).map_or("", |(_, text)| text)
}

/// The usage of all commands.
pub fn overview() -> String {
    let usages: Vec<&str> = ALL.iter().map(|c| c.usage).collect();
    let options: Vec<&str> = COMMON.iter().map(|o| option(o)).collect();
    format!(
        "\
usage:
{}
  vow help COMMAND, or vow COMMAND --help
  vow --version
FILE is the root file; the files it imports are loaded with it. Every declaration is
checked by the kernel and re-checked by an independent second checker, ownership
included; it is accepted only when both accept it.
{}
exit status: 0 ok, 1 diagnostics, 2 usage or IO error. `vow run` exits with the
program's status (main's result, low 8 bits), or 125 if the program does not check or
build, 126 if FILE cannot be read or the executable cannot be written or started",
        usages.join("\n"),
        options.join("\n")
    )
}

/// The help for one command.
pub fn of(name: &str) -> Option<String> {
    let c = ALL.iter().find(|c| c.name == name)?;
    let mut out = format!("usage:\n{}\n{}\n", c.usage, c.about);
    for o in c.options {
        out += option(o);
        out.push('\n');
    }
    Some(format!("{out}example: {}", c.example))
}

/// For a program that the check of the machine code refuses: which options of the command `name` leave the check out.
pub fn ways_around(name: &str, mut diags: Vec<Diag>) -> Vec<Diag> {
    let has = |option: &str| ALL.iter().any(|c| c.name == name && c.options.contains(&option));
    let mut ways = Vec::new();
    if has("--no-validate") {
        ways.push("`--no-validate` leaves this check out");
    }
    if has("--no-opt") {
        ways.push("`--no-opt` compiles it in another way, and for x86-64 without this check");
    }
    if !ways.is_empty() {
        for d in diags.iter_mut().filter(|d| d.code == E_MISCOMPILED) {
            d.notes.push(ways.join("; "));
        }
    }
    diags
}

/// What follows the message about wrong arguments: the usage of the command, or of all when it is none.
pub fn usage(name: &str) -> String {
    match ALL.iter().find(|c| c.name == name) {
        Some(c) => format!("usage:\n{}\n`vow help {name}` says more", c.usage),
        None => overview(),
    }
}

/// The help that the arguments ask for, if they do: `vow help`, `vow help CMD`, `vow CMD .. --help`.
/// What follows `--` is for the program that is run.
pub fn asked<'a>(args: impl Iterator<Item = &'a str>) -> Option<String> {
    let args: Vec<&str> = args.take_while(|a| *a != "--").collect();
    let help = |a: &str| a == "--help" || a == "-h";
    match args.as_slice() {
        ["help"] | ["help", "help"] => Some(overview()),
        [first, ..] if help(first) => Some(overview()),
        ["help", name, ..] => of(name),
        [name, rest @ ..] if rest.iter().any(|a| help(a)) => of(name),
        _ => None,
    }
}
