// The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
// Prints the total energy before and after, with 9 decimals.
//
// Tuned: the ten distances of a step are computed first, in arrays, so that the square
// roots and divisions are done two at a time. The results are the same bit for bit: every
// pull depends only on the positions before the step.

const STEPS: usize = 5_000_000;
const SOLAR_MASS: f64 = 39.47841760435743;
const YEAR: f64 = 365.24;
const BODIES: usize = 5;
const PAIRS: [(usize, usize); 10] =
    [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)];

struct System {
    pos: [[f64; BODIES]; 3],
    vel: [[f64; BODIES]; 3],
    mass: [f64; BODIES],
}

fn energy(s: &System) -> f64 {
    let mut e = 0.0;
    for i in 0..BODIES {
        let v = s.vel.map(|v| v[i]);
        e += 0.5 * s.mass[i] * (v[0] * v[0] + v[1] * v[1] + v[2] * v[2]);
        for j in i + 1..BODIES {
            let d = s.pos.map(|p| p[i] - p[j]);
            e -= s.mass[i] * s.mass[j] / (d[0] * d[0] + d[1] * d[1] + d[2] * d[2]).sqrt();
        }
    }
    e
}

fn advance(s: &mut System, dt: f64) {
    let mut d = [[0.0; PAIRS.len()]; 3];
    for k in 0..3 {
        for p in 0..PAIRS.len() {
            d[k][p] = s.pos[k][PAIRS[p].0] - s.pos[k][PAIRS[p].1];
        }
    }
    let mut pull = [0.0; PAIRS.len()];
    for p in 0..PAIRS.len() {
        let r = d[0][p] * d[0][p] + d[1][p] * d[1][p] + d[2][p] * d[2][p];
        pull[p] = dt / (r * r.sqrt());
    }
    for k in 0..3 {
        for p in 0..PAIRS.len() {
            let (i, j) = PAIRS[p];
            s.vel[k][i] -= d[k][p] * (s.mass[j] * pull[p]);
            s.vel[k][j] += d[k][p] * (s.mass[i] * pull[p]);
        }
        for i in 0..BODIES {
            s.pos[k][i] += dt * s.vel[k][i];
        }
    }
}

fn main() {
    let mut s = System {
        pos: [
            [0.0, 4.84143144246472090e+00, 8.34336671824457987e+00, 1.28943695621391310e+01, 1.53796971148509165e+01],
            [0.0, -1.16032004402742839e+00, 4.12479856412430479e+00, -1.51111514016986312e+01, -2.59193146099879641e+01],
            [0.0, -1.03622044471123109e-01, -4.03523417114321381e-01, -2.23307578892655734e-01, 1.79258772950371181e-01],
        ],
        vel: [
            [0.0, 1.66007664274403694e-03, -2.76742510726862411e-03, 2.96460137564761618e-03, 2.68067772490389322e-03],
            [0.0, 7.69901118419740425e-03, 4.99852801234917238e-03, 2.37847173959480950e-03, 1.62824170038242295e-03],
            [0.0, -6.90460016972063023e-05, 2.30417297573763929e-05, -2.96589568540237556e-05, -9.51592254519715870e-05],
        ],
        mass: [1.0, 9.54791938424326609e-04, 2.85885980666130812e-04, 4.36624404335156298e-05, 5.15138902046611451e-05],
    };
    s.mass = s.mass.map(|m| m * SOLAR_MASS);
    for vel in &mut s.vel {
        *vel = vel.map(|v| v * YEAR);
        let mut momentum = 0.0;
        for (m, v) in s.mass.iter().zip(&*vel) {
            momentum += m * v;
        }
        vel[0] = -momentum / SOLAR_MASS;
    }
    println!("{:.9}", energy(&s));
    for _ in 0..STEPS {
        advance(&mut s, 0.01);
    }
    println!("{:.9}", energy(&s));
}
