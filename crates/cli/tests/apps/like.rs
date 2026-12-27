//! Tools beside the programs that they are like, on random work: `ci/apps_test.py` makes it and compares.
use super::*;

/// Where jq 1.7, gawk 5, sed 4.9 or diff 3.10 is missing, the script says so and compares nothing.
#[test]
fn tools_do_on_random_work_what_the_known_ones_do() {
    let top = TempDir::new("like");
    let some: Vec<String> = ["vawk", "vdiff", "vjq", "vsed"].map(String::from).to_vec();
    names::with_tools(&top, &some, |tool, exe| {
        let out = run_cmd(Command::new("python3").arg(root().join("ci/apps_test.py")).arg(tool).arg(exe), Duration::from_secs(300));
        assert_eq!(out.status, Some(0), "{tool}:\n{}{}", out.stdout, out.stderr);
        out.stdout.lines().filter(|l| l.starts_with("skipped")).for_each(|l| println!("{l}"));
    });
}
