// The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
// Prints the total energy before and after, with 9 decimals.
// The optional argument is the number of steps (the harness uses it to check the reduced
// Python run).
"use strict";
const SOLAR_MASS = 39.47841760435743, YEAR = 365.24;

class Body {
  constructor(x, y, z, vx, vy, vz, mass) {
    this.x = x;
    this.y = y;
    this.z = z;
    this.vx = vx * YEAR;
    this.vy = vy * YEAR;
    this.vz = vz * YEAR;
    this.mass = mass * SOLAR_MASS;
  }
}

function energy(bodies) {
  let e = 0;
  for (let i = 0; i < bodies.length; i++) {
    const a = bodies[i];
    e += 0.5 * a.mass * (a.vx * a.vx + a.vy * a.vy + a.vz * a.vz);
    for (let j = i + 1; j < bodies.length; j++) {
      const b = bodies[j];
      const dx = a.x - b.x, dy = a.y - b.y, dz = a.z - b.z;
      e -= (a.mass * b.mass) / Math.sqrt(dx * dx + dy * dy + dz * dz);
    }
  }
  return e;
}

// One step: each pair of bodies pulls on both, then every body moves.
function advance(bodies, dt) {
  const count = bodies.length;
  for (let i = 0; i < count; i++) {
    const a = bodies[i];
    const x = a.x, y = a.y, z = a.z, mass = a.mass;
    let vx = a.vx, vy = a.vy, vz = a.vz;
    for (let j = i + 1; j < count; j++) {
      const b = bodies[j];
      const dx = x - b.x, dy = y - b.y, dz = z - b.z;
      const d = dx * dx + dy * dy + dz * dz;
      const pull = dt / (d * Math.sqrt(d));
      const p = b.mass * pull, q = mass * pull;
      b.vx += dx * q;
      b.vy += dy * q;
      b.vz += dz * q;
      vx -= dx * p;
      vy -= dy * p;
      vz -= dz * p;
    }
    a.vx = vx;
    a.vy = vy;
    a.vz = vz;
    a.x = x + dt * vx;
    a.y = y + dt * vy;
    a.z = z + dt * vz;
  }
}

function main() {
  const bodies = [
    new Body(0, 0, 0, 0, 0, 0, 1),
    new Body(4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
      1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04),
    new Body(8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
      -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04),
    new Body(1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
      2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05),
    new Body(1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
      2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05),
  ];
  let px = 0, py = 0, pz = 0;
  for (const b of bodies) {
    px += b.mass * b.vx;
    py += b.mass * b.vy;
    pz += b.mass * b.vz;
  }
  bodies[0].vx = -px / SOLAR_MASS;
  bodies[0].vy = -py / SOLAR_MASS;
  bodies[0].vz = -pz / SOLAR_MASS;
  console.log(energy(bodies).toFixed(9));
  for (let n = 0, steps = Number(process.argv[2] ?? 5000000); n < steps; n++) advance(bodies, 0.01);
  console.log(energy(bodies).toFixed(9));
}
main();
