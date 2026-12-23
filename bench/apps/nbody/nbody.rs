// The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
// Prints the total energy before and after, with 9 decimals.

const STEPS: usize = 5_000_000;
const SOLAR_MASS: f64 = 39.47841760435743;
const YEAR: f64 = 365.24;

#[derive(Clone, Copy)]
struct Body {
    x: f64,
    y: f64,
    z: f64,
    vx: f64,
    vy: f64,
    vz: f64,
    mass: f64,
}

const fn body(x: f64, y: f64, z: f64, vx: f64, vy: f64, vz: f64, mass: f64) -> Body {
    Body { x, y, z, vx: vx * YEAR, vy: vy * YEAR, vz: vz * YEAR, mass: mass * SOLAR_MASS }
}

const BODIES: [Body; 5] = [
    body(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0),
    body(
        4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
        1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04,
    ),
    body(
        8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
        -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04,
    ),
    body(
        1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
        2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05,
    ),
    body(
        1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
        2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05,
    ),
];

fn energy(bodies: &[Body; 5]) -> f64 {
    let mut e = 0.0;
    for (i, a) in bodies.iter().enumerate() {
        e += 0.5 * a.mass * (a.vx * a.vx + a.vy * a.vy + a.vz * a.vz);
        for b in &bodies[i + 1..] {
            let (dx, dy, dz) = (a.x - b.x, a.y - b.y, a.z - b.z);
            e -= a.mass * b.mass / (dx * dx + dy * dy + dz * dz).sqrt();
        }
    }
    e
}

/// One step: each pair of bodies pulls on both, then every body moves.
fn advance(bodies: &mut [Body; 5], dt: f64) {
    let mut rest = &mut bodies[..];
    while let Some((a, others)) = rest.split_first_mut() {
        for b in others.iter_mut() {
            let (dx, dy, dz) = (a.x - b.x, a.y - b.y, a.z - b.z);
            let d = dx * dx + dy * dy + dz * dz;
            let pull = dt / (d * d.sqrt());
            let (p, q) = (b.mass * pull, a.mass * pull);
            b.vx += dx * q;
            b.vy += dy * q;
            b.vz += dz * q;
            a.vx -= dx * p;
            a.vy -= dy * p;
            a.vz -= dz * p;
        }
        a.x += dt * a.vx;
        a.y += dt * a.vy;
        a.z += dt * a.vz;
        rest = others;
    }
}

fn main() {
    let mut bodies = BODIES;
    let (mut px, mut py, mut pz) = (0.0, 0.0, 0.0);
    for b in &bodies {
        px += b.mass * b.vx;
        py += b.mass * b.vy;
        pz += b.mass * b.vz;
    }
    bodies[0].vx = -px / SOLAR_MASS;
    bodies[0].vy = -py / SOLAR_MASS;
    bodies[0].vz = -pz / SOLAR_MASS;
    println!("{:.9}", energy(&bodies));
    for _ in 0..STEPS {
        advance(&mut bodies, 0.01);
    }
    println!("{:.9}", energy(&bodies));
}
