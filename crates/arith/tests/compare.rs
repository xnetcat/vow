//! Whatever the solver proved before it learned about products and conditions, it proves
//! now: a comparison with that version (`history/solver.rs`) on random problems of the shape
//! that programs give.
//!
//! `VOW_ARITH_COMPARE` overrides the number of problems.

mod common;
mod history;

use common::shapes::*;
use common::*;
use history::old_proves;
use vow_arith::prove_width_counted;

fn new_proves(w: u32, hyps: &[Fact], goal: &Fact) -> (bool, u64) {
    prove_width_counted(w, hyps, goal)
}

/// The problem without the facts that `lost` does not need.
fn smallest(p: &Problem, lost: &dyn Fn(&[Fact], &Fact) -> bool) -> Vec<Fact> {
    let mut hyps = p.hyps.clone();
    let mut i = 0;
    while i < hyps.len() {
        let mut fewer = hyps.clone();
        fewer.remove(i);
        if lost(&fewer, &p.goal) {
            hyps = fewer;
        } else {
            i += 1;
        }
    }
    hyps
}

#[derive(Default)]
struct Tally {
    problems: u64,
    old: u64,
    new: u64,
    false_goals: u64,
    unsound: Vec<String>,
    lost: Vec<(u64, String)>,
    most_steps: u64,
}

fn lines(hyps: &[Fact], goal: &Fact) -> String {
    let hs: Vec<_> = hyps.iter().map(show).collect();
    format!("{} |- {}", hs.join(", "), show(goal))
}

fn compare(w: u32, from: u64, count: u64) -> Tally {
    let threads = 4;
    let parts: Vec<Tally> = std::thread::scope(|s| {
        let handles: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let mut st = Tally::default();
                    for i in (from + t..from + count).step_by(threads as usize) {
                        let p = Shapes::new(w, (u64::from(w) << 48) ^ i.wrapping_mul(0x2545_F491_4F6C_DD1D)).problem();
                        assert!(p.hyps.iter().all(|h| holds(h, w, &p.model)));
                        let (new, steps) = new_proves(w, &p.hyps, &p.goal);
                        let old = old_proves(w, &p.hyps, &p.goal);
                        st.problems += 1;
                        st.old += u64::from(old);
                        st.new += u64::from(new);
                        st.most_steps = st.most_steps.max(steps);
                        let is_false = !holds(&p.goal, w, &p.model);
                        st.false_goals += u64::from(is_false);
                        if is_false && new {
                            st.unsound.push(format!("problem {i}: {} for {:?}", lines(&p.hyps, &p.goal), p.model));
                        }
                        if old && !new {
                            let lost = |hs: &[Fact], g: &Fact| old_proves(w, hs, g) && !new_proves(w, hs, g).0;
                            st.lost.push((i, lines(&smallest(&p, &lost), &p.goal)));
                        }
                    }
                    st
                })
            })
            .collect();
        handles.into_iter().map(|h| h.join().expect("a comparison panicked")).collect()
    });
    let mut all = Tally::default();
    for p in parts {
        all.problems += p.problems;
        all.old += p.old;
        all.new += p.new;
        all.false_goals += p.false_goals;
        all.most_steps = all.most_steps.max(p.most_steps);
        all.unsound.extend(p.unsound);
        all.lost.extend(p.lost);
    }
    all.lost.sort_by_key(|l| (l.1.len(), l.0));
    all
}

fn count(default: u64) -> u64 {
    std::env::var("VOW_ARITH_COMPARE").ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

#[test]
fn nothing_that_was_proved_is_lost() {
    let from = std::env::var("VOW_ARITH_FROM").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let st = compare(64, from, count(10_000));
    println!(
        "{} problems, {} proved before and {} now, {} false goals refused, {} lost, {} steps at most",
        st.problems,
        st.old,
        st.new,
        st.false_goals,
        st.lost.len(),
        st.most_steps
    );
    assert!(st.unsound.is_empty(), "unsound:\n{}", st.unsound.join("\n"));
    let shown: Vec<_> = st.lost.iter().take(40).map(|(i, l)| format!("problem {i}: {l}")).collect();
    assert!(st.lost.is_empty(), "lost {}:\n{}", st.lost.len(), shown.join("\n"));
}

/// How often a proof is lost when the facts come in another order, the unknowns have other
/// numbers, or facts that do not matter are in scope: never for the first two, and at most
/// for one proof in a thousand for the others, where the steps can run out.
#[test]
fn proofs_survive_changes_that_do_not_matter() {
    let n = count(2_000);
    let from = std::env::var("VOW_ARITH_FROM").ok().and_then(|v| v.parse().ok()).unwrap_or(0);
    let names = ["shuffled", "renamed", "20 facts about others", "20 facts that share", "all"];
    let threads = 4u64;
    let show_lost = std::env::var("VOW_ARITH_SHOW").is_ok();
    let parts: Vec<(u64, [u64; 5], [u64; 5])> = std::thread::scope(|s| {
        let hs: Vec<_> = (0..threads)
            .map(|t| {
                s.spawn(move || {
                    let (mut proved, mut lost, mut steps) = (0, [0; 5], [0; 5]);
                    for i in (from + t..from + n).step_by(threads as usize) {
                        let mut g = Shapes::new(64, i.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 77);
                        let p = g.problem();
                        if !new_proves(64, &p.hyps, &p.goal).0 {
                            continue;
                        }
                        proved += 1;
                        for (k, v) in g.variants(&p).into_iter().enumerate() {
                            let (r, st) = new_proves(64, &v.hyps, &v.goal);
                            steps[k] = steps[k].max(st);
                            if !r {
                                lost[k] += 1;
                                if show_lost && k < 4 {
                                    println!(
                                        "GONE {} {i} steps {st}: {}\n   from {}",
                                        names[k],
                                        text::write(&v.hyps, &v.goal),
                                        lines(&p.hyps, &p.goal)
                                    );
                                }
                            }
                        }
                    }
                    (proved, lost, steps)
                })
            })
            .collect();
        hs.into_iter().map(|h| h.join().expect("panicked")).collect()
    });
    let proved: u64 = parts.iter().map(|p| p.0).sum();
    for (k, name) in names.iter().enumerate() {
        let lost: u64 = parts.iter().map(|p| p.1[k]).sum();
        let steps = parts.iter().map(|p| p.2[k]).max().unwrap_or(0);
        println!("{name}: {lost} of {proved} lost ({:.2}%), {steps} steps at most", 100.0 * lost as f64 / proved.max(1) as f64);
        let allowed = if k < 2 { 0 } else { 1 + proved / 1_000 };
        assert!(lost <= allowed, "{name}: {lost} of {proved} proofs are lost");
    }
    assert!(proved * 4 > n, "only {proved} of {n} problems have a proof");
}

/// Diagnostic: compares the two on the problems of the file `VOW_ARITH_CORPUS`, each as it is
/// and with changes, and prints what is lost.
#[test]
#[ignore]
fn compare_on_a_corpus() {
    let path = std::env::var("VOW_ARITH_CORPUS").expect("VOW_ARITH_CORPUS");
    let text = std::fs::read_to_string(path).expect("the corpus");
    let lines_: Vec<&str> = text.lines().collect();
    let next = std::sync::atomic::AtomicUsize::new(0);
    let out = std::sync::Mutex::new((Vec::<String>::new(), [0u64; 8], 0u64));
    std::thread::scope(|s| {
        for _ in 0..4 {
            s.spawn(|| loop {
                let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                let Some(line) = lines_.get(i) else { break };
                let start = line.find('(').expect("a problem");
                let (hyps, goal) = text::read(&line[start..]);
                let mut rng = Rng::new(i as u64);
                let mut found = Vec::new();
                let (base, base_steps) = new_proves(64, &hyps, &goal);
                let base_old = old_proves(64, &hyps, &goal);
                let mut counts = [0u64; 8];
                let mut steps = base_steps;
                counts[0] += 1;
                counts[1] += u64::from(base);
                counts[2] += u64::from(base_old);
                if base_old && !base {
                    counts[3] += 1;
                    found.push(format!("LOST {}: {}", i + 1, lines(&hyps, &goal)));
                }
                // One fact less.
                for k in 0..hyps.len() {
                    let mut fewer = hyps.clone();
                    fewer.remove(k);
                    let (new, st) = new_proves(64, &fewer, &goal);
                    steps = steps.max(st);
                    if new && !base {
                        counts[4] += 1;
                        found.push(format!("MORE {}: without {} {}", i + 1, show(&hyps[k]), lines(&fewer, &goal)));
                    }
                    if !new && old_proves(64, &fewer, &goal) {
                        counts[5] += 1;
                        found.push(format!("LOST {} without {}: {}", i + 1, k, lines(&fewer, &goal)));
                    }
                }
                let mut hs = hyps.clone();
                for _ in 0..3 {
                    shuffle(&mut rng, &mut hs);
                    let (new, st) = new_proves(64, &hs, &goal);
                    steps = steps.max(st);
                    if new != base {
                        counts[6] += 1;
                        found.push(format!("ORDER {}: {} for {}", i + 1, new, lines(&hs, &goal)));
                    }
                }
                let mut o = out.lock().expect("lock");
                o.0.extend(found);
                o.1.iter_mut().zip(counts).for_each(|(a, b)| *a += b);
                o.2 = o.2.max(steps);
            });
        }
    });
    let (found, n, steps) = out.into_inner().expect("lock");
    for f in &found {
        println!("{f}");
    }
    println!(
        "{} problems: {} proved now, {} before, {} lost; {} proved with a fact less only, {} lost with a fact less, {} by the order; {steps} steps at most",
        n[0], n[1], n[2], n[3], n[4], n[5], n[6]
    );
}

#[test]
#[ignore]
fn one_problem() {
    let (hyps, goal) = text::read(&std::env::var("P").expect("P"));
    println!("{}", lines(&hyps, &goal));
    let w = std::env::var("W").map_or(64, |w| w.parse().expect("a width"));
    println!("new {:?} old {}", new_proves(w, &hyps, &goal), old_proves(w, &hyps, &goal));
}

/// Diagnostic: the steps and the time that the problems of `VOW_ARITH_CORPUS` take, of each with
/// `VOW_ARITH_SHOW`.
#[test]
#[ignore]
fn cost_on_a_corpus() {
    let text = std::fs::read_to_string(std::env::var("VOW_ARITH_CORPUS").expect("VOW_ARITH_CORPUS")).expect("the corpus");
    let problems: Vec<_> = text.lines().map(|l| text::read(&l[l.find('(').expect("a problem")..])).collect();
    let mut sum = [(0u64, 0u64, 0f64, 0f64); 2];
    for (hyps, goal) in &problems {
        let start = std::time::Instant::now();
        let (r, steps) = new_proves(64, hyps, goal);
        let t = start.elapsed().as_secs_f64() * 1000.0;
        if std::env::var("VOW_ARITH_SHOW").is_ok() {
            println!("STEPS {steps} {r} {}", text::write(hyps, goal));
        }
        let s = &mut sum[usize::from(r)];
        *s = (s.0 + 1, s.1 + steps, s.2 + t, s.3.max(t));
    }
    for (name, s) in ["not proved", "proved"].iter().zip(sum) {
        println!("COST {name}: {} problems, {} steps, {:.1} ms, {:.1} ms at most", s.0, s.1, s.2, s.3);
    }
}

/// Diagnostic: the problems of the file `VOW_ARITH_PROVED`, each after its width, that are not
/// proved.
#[test]
#[ignore]
fn all_of_a_file() {
    let text = std::fs::read_to_string(std::env::var("VOW_ARITH_PROVED").expect("VOW_ARITH_PROVED")).expect("the file");
    let (mut all, mut lost) = (0, 0);
    for l in text.lines() {
        let (w, l) = l.split_once(' ').expect("a width");
        let (hyps, goal) = text::read(l);
        let w: u32 = w.parse().expect("a width");
        let (r, steps) = new_proves(w, &hyps, &goal);
        all += 1;
        if !r {
            lost += 1;
            println!("NOT {w} {steps} {l}\n    {}", lines(&hyps, &goal));
        }
    }
    println!("{lost} of {all} not proved");
}
