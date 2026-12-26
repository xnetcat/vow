//! What can be said about times that were measured. The samples of one process have more in common with each other than with those of the next
//! one: where its memory lies, which processor it got. So the samples are kept by process, and what is drawn again to see how
//! far a median could have been off is first a process and then samples of it (a bootstrap in two steps).

/// The samples of each process, in nanoseconds for a round.
pub type Samples = Vec<Vec<f64>>;

/// How sure an interval is.
pub const CONFIDENCE: f64 = 0.95;
const DRAWS: usize = 1000;
/// A smaller difference counts as none, however sure.
pub const SMALL: f64 = 0.02;

/// Numbers that are the same each time, so that the same samples say the same.
struct Rng(u64);

impl Rng {
    fn below(&mut self, n: usize) -> usize {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut x = self.0;
        x = (x ^ (x >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x = (x ^ (x >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        ((u128::from(x ^ (x >> 31)) * n as u128) >> 64) as usize
    }
}

/// The value below which the part `q` of `values` lies. `values` is in order and not empty.
pub fn quantile(values: &[f64], q: f64) -> f64 {
    let at = q * (values.len() - 1) as f64;
    let (low, high) = (values[at.floor() as usize], values[at.ceil() as usize]);
    low + (high - low) * at.fract()
}

pub fn sorted(samples: &Samples) -> Vec<f64> {
    let mut all: Vec<f64> = samples.iter().flatten().copied().collect();
    all.sort_by(f64::total_cmp);
    all
}

pub fn median(samples: &Samples) -> f64 {
    quantile(&sorted(samples), 0.5)
}

/// A median that could have come out.
fn drawn(samples: &Samples, rng: &mut Rng, all: &mut Vec<f64>) -> f64 {
    all.clear();
    for _ in samples {
        let process = &samples[rng.below(samples.len())];
        all.extend((0..process.len()).map(|_| process[rng.below(process.len())]));
    }
    let middle = all.len() / 2;
    *all.select_nth_unstable_by(middle, f64::total_cmp).1
}

/// Between which values what `draw` gives lies, but for the part that [`CONFIDENCE`] leaves.
fn between(mut draw: impl FnMut(&mut Rng) -> f64) -> (f64, f64) {
    let mut rng = Rng(1);
    let mut drawn: Vec<f64> = (0..DRAWS).map(|_| draw(&mut rng)).collect();
    drawn.sort_by(f64::total_cmp);
    let rest = (1.0 - CONFIDENCE) / 2.0;
    (quantile(&drawn, rest), quantile(&drawn, 1.0 - rest))
}

/// Where the median lies.
pub fn interval(samples: &Samples) -> (f64, f64) {
    let mut all = Vec::new();
    between(|rng| drawn(samples, rng, &mut all))
}

/// What two measurements say about each other.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Faster,
    Slower,
    /// The difference is smaller than [`SMALL`].
    Same,
    /// It could be either.
    Unclear,
}

impl Verdict {
    pub fn word(self) -> &'static str {
        match self {
            Verdict::Faster => "faster",
            Verdict::Slower => "slower",
            Verdict::Same => "same",
            Verdict::Unclear => "unclear",
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Change {
    /// The new time divided by the old one: the median, and where that lies.
    pub ratio: f64,
    pub low: f64,
    pub high: f64,
    pub verdict: Verdict,
}

/// The chance that a coin shows the same side at least `most` times in `n` throws, for a side that was chosen before.
fn chance(most: usize, n: usize) -> f64 {
    let (mut ways, mut sum) = (1.0, 0.0);
    for k in 0..=n - most {
        sum += ways;
        ways *= (n - k) as f64 / (k + 1) as f64;
    }
    sum / 2f64.powi(n as i32)
}

/// What the ratios of new to old times say, each of two samples that were taken one after the other. What slowed the machine down
/// at that moment is in both, and so in none of the ratios. The processes have to agree, too, which takes at least five of them: a few
/// samples lie together by chance.
pub fn compare(ratios: &Samples) -> Change {
    let (low, high) = interval(ratios);
    let longer = ratios.iter().filter(|p| median(&vec![p.to_vec()]) > 1.0).count();
    let agree = chance(longer.max(ratios.len() - longer), ratios.len()) < 0.05;
    let verdict = if ratios.len() < 5 || ((low > 1.0 || high < 1.0) && !agree) {
        Verdict::Unclear
    } else if low > 1.0 + SMALL {
        Verdict::Slower
    } else if high < 1.0 / (1.0 + SMALL) {
        Verdict::Faster
    } else if low >= 1.0 / (1.0 + SMALL) && high <= 1.0 + SMALL {
        Verdict::Same
    } else {
        Verdict::Unclear
    };
    Change { ratio: median(ratios), low, high, verdict }
}

/// The ratios of samples that belong together.
pub fn ratios(new: &Samples, old: &Samples) -> Samples {
    new.iter().zip(old).map(|(a, b)| a.iter().zip(b).map(|(a, b)| a / b).collect()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Ten processes with twenty samples each around `mean`: noise of `inner` within a process and `outer` between them.
    fn made(seed: u64, mean: f64, inner: f64, outer: f64) -> Samples {
        let mut rng = Rng(seed);
        let mut noise = move || (0..12).map(|_| rng.below(1_000_000) as f64 / 1e6).sum::<f64>() - 6.0;
        (0..10)
            .map(|_| {
                let shift = noise() * outer;
                (0..20).map(|_| mean * (1.0 + shift + noise() * inner)).collect()
            })
            .collect()
    }

    #[test]
    fn medians_and_quantiles() {
        assert_eq!(median(&vec![vec![3.0, 1.0], vec![2.0]]), 2.0);
        assert_eq!(median(&vec![vec![3.0, 1.0]]), 2.0);
        assert_eq!(quantile(&[1.0, 2.0, 3.0, 4.0, 5.0], 0.25), 2.0);
        assert_eq!(interval(&vec![vec![7.0]]), (7.0, 7.0));
    }

    /// The interval has the true median about as often as it says.
    #[test]
    fn the_interval_holds_what_it_promises() {
        let hits = (0..200)
            .filter(|i| {
                let (low, high) = interval(&made(1000 + i, 100.0, 0.02, 0.01));
                low <= 100.0 && 100.0 <= high
            })
            .count();
        assert!((165..=200).contains(&hits), "{hits} of 200");
    }

    #[test]
    fn a_few_samples_say_nothing() {
        assert_eq!([chance(5, 5), chance(4, 5), chance(0, 3)], [1.0 / 32.0, 6.0 / 32.0, 1.0]);
        let few = |n: usize| compare(&vec![vec![1.5, 1.6, 1.4]; n]).verdict;
        assert_eq!([few(1), few(4), few(5)], [Verdict::Unclear, Verdict::Unclear, Verdict::Slower]);
        let mut one_against = vec![vec![1.5, 1.6, 1.4]; 4];
        one_against.push(vec![0.9, 0.9, 0.9]);
        assert_eq!(compare(&one_against).verdict, Verdict::Unclear);
    }

    /// Two runs of the same are not called different, and a real difference is found, also while the machine becomes slower by
    /// half and other programs take their share of it.
    #[test]
    fn verdicts_know_noise_from_a_change() {
        let say = |a: f64, b: f64, inner: f64, outer: f64| {
            let mut count = [0; 4];
            for i in 0..100 {
                let mut new = made(2 * i + 1, a, inner, outer);
                let mut old = made(2 * i + 2, b, inner, outer);
                for (p, (new, old)) in new.iter_mut().zip(&mut old).enumerate() {
                    let machine = 1.0 + 0.05 * p as f64;
                    new.iter_mut().chain(old).for_each(|n| *n *= machine);
                }
                count[compare(&ratios(&new, &old)).verdict as usize] += 1;
            }
            count
        };
        let [faster, slower, ..] = say(100.0, 100.0, 0.02, 0.02);
        assert!(faster + slower <= 3, "{faster} {slower}");
        assert_eq!(say(110.0, 100.0, 0.02, 0.005)[Verdict::Slower as usize], 100);
        assert_eq!(say(90.0, 100.0, 0.02, 0.005)[Verdict::Faster as usize], 100);
        assert!(say(100.0, 100.0, 0.02, 0.001)[Verdict::Same as usize] >= 95);
        // With so much noise nothing can be said about 5 %.
        assert!(say(105.0, 100.0, 0.02, 0.1)[Verdict::Unclear as usize] >= 85);
    }
}
