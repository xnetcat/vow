// The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
// Prints the total energy before and after, with 9 decimals.
#include <math.h>
#include <stdio.h>

enum { BODIES = 5, STEPS = 5000000 };
static const double SOLAR_MASS = 39.47841760435743, YEAR = 365.24;

struct body {
  double x, y, z, vx, vy, vz, mass;
};

static struct body bodies[BODIES] = {
    {0, 0, 0, 0, 0, 0, 1},
    {4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
     1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04},
    {8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
     -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04},
    {1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
     2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05},
    {1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
     2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05},
};

static double energy(const struct body *b) {
  double e = 0;
  for (int i = 0; i < BODIES; i++) {
    e += 0.5 * b[i].mass * (b[i].vx * b[i].vx + b[i].vy * b[i].vy + b[i].vz * b[i].vz);
    for (int j = i + 1; j < BODIES; j++) {
      double dx = b[i].x - b[j].x, dy = b[i].y - b[j].y, dz = b[i].z - b[j].z;
      e -= b[i].mass * b[j].mass / sqrt(dx * dx + dy * dy + dz * dz);
    }
  }
  return e;
}

// One step: each pair of bodies pulls on both, then every body moves.
static void advance(struct body *b, double dt) {
  for (int i = 0; i < BODIES; i++) {
    double x = b[i].x, y = b[i].y, z = b[i].z, vx = b[i].vx, vy = b[i].vy, vz = b[i].vz, mass = b[i].mass;
    for (int j = i + 1; j < BODIES; j++) {
      double dx = x - b[j].x, dy = y - b[j].y, dz = z - b[j].z;
      double d = dx * dx + dy * dy + dz * dz;
      double pull = dt / (d * sqrt(d));
      double p = b[j].mass * pull, q = mass * pull;
      b[j].vx += dx * q;
      b[j].vy += dy * q;
      b[j].vz += dz * q;
      vx -= dx * p;
      vy -= dy * p;
      vz -= dz * p;
    }
    b[i].vx = vx;
    b[i].vy = vy;
    b[i].vz = vz;
    b[i].x = x + dt * vx;
    b[i].y = y + dt * vy;
    b[i].z = z + dt * vz;
  }
}

int main(void) {
  double px = 0, py = 0, pz = 0;
  for (int i = 0; i < BODIES; i++) {
    struct body *b = &bodies[i];
    b->vx *= YEAR;
    b->vy *= YEAR;
    b->vz *= YEAR;
    b->mass *= SOLAR_MASS;
    px += b->mass * b->vx;
    py += b->mass * b->vy;
    pz += b->mass * b->vz;
  }
  bodies[0].vx = -px / SOLAR_MASS;
  bodies[0].vy = -py / SOLAR_MASS;
  bodies[0].vz = -pz / SOLAR_MASS;
  printf("%.9f\n", energy(bodies));
  for (int n = 0; n < STEPS; n++) advance(bodies, 0.01);
  printf("%.9f\n", energy(bodies));
  return 0;
}
