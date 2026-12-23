// The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
// Prints the total energy before and after, with 9 decimals.
//
// Tuned: the ten distances of a step are computed first, in arrays, so that the square
// roots and divisions are done two at a time. The results are the same bit for bit: every
// pull depends only on the positions before the step.
#include <math.h>
#include <stdio.h>

#pragma STDC FP_CONTRACT OFF

enum { BODIES = 5, PAIRS = 10, STEPS = 5000000 };
static const double SOLAR_MASS = 39.47841760435743, YEAR = 365.24;

static double pos[3][BODIES] = {
    {0, 4.84143144246472090e+00, 8.34336671824457987e+00, 1.28943695621391310e+01, 1.53796971148509165e+01},
    {0, -1.16032004402742839e+00, 4.12479856412430479e+00, -1.51111514016986312e+01, -2.59193146099879641e+01},
    {0, -1.03622044471123109e-01, -4.03523417114321381e-01, -2.23307578892655734e-01, 1.79258772950371181e-01},
};
static double vel[3][BODIES] = {
    {0, 1.66007664274403694e-03, -2.76742510726862411e-03, 2.96460137564761618e-03, 2.68067772490389322e-03},
    {0, 7.69901118419740425e-03, 4.99852801234917238e-03, 2.37847173959480950e-03, 1.62824170038242295e-03},
    {0, -6.90460016972063023e-05, 2.30417297573763929e-05, -2.96589568540237556e-05, -9.51592254519715870e-05},
};
static double mass[BODIES] = {1, 9.54791938424326609e-04, 2.85885980666130812e-04, 4.36624404335156298e-05, 5.15138902046611451e-05};
static const int first[PAIRS] = {0, 0, 0, 0, 1, 1, 1, 2, 2, 3}, second[PAIRS] = {1, 2, 3, 4, 2, 3, 4, 3, 4, 4};

static double energy(void) {
  double e = 0;
  for (int i = 0; i < BODIES; i++) {
    e += 0.5 * mass[i] * (vel[0][i] * vel[0][i] + vel[1][i] * vel[1][i] + vel[2][i] * vel[2][i]);
    for (int j = i + 1; j < BODIES; j++) {
      double dx = pos[0][i] - pos[0][j], dy = pos[1][i] - pos[1][j], dz = pos[2][i] - pos[2][j];
      e -= mass[i] * mass[j] / sqrt(dx * dx + dy * dy + dz * dz);
    }
  }
  return e;
}

static void advance(double dt) {
  double d[3][PAIRS], pull[PAIRS];
  for (int k = 0; k < 3; k++)
    for (int p = 0; p < PAIRS; p++) d[k][p] = pos[k][first[p]] - pos[k][second[p]];
  for (int p = 0; p < PAIRS; p++) {
    double r = d[0][p] * d[0][p] + d[1][p] * d[1][p] + d[2][p] * d[2][p];
    pull[p] = dt / (r * sqrt(r));
  }
  for (int k = 0; k < 3; k++) {
    for (int p = 0; p < PAIRS; p++) {
      int i = first[p], j = second[p];
      vel[k][i] -= d[k][p] * (mass[j] * pull[p]);
      vel[k][j] += d[k][p] * (mass[i] * pull[p]);
    }
    for (int i = 0; i < BODIES; i++) pos[k][i] += dt * vel[k][i];
  }
}

int main(void) {
  for (int i = 0; i < BODIES; i++) mass[i] *= SOLAR_MASS;
  for (int k = 0; k < 3; k++) {
    double momentum = 0;
    for (int i = 0; i < BODIES; i++) {
      vel[k][i] *= YEAR;
      momentum += mass[i] * vel[k][i];
    }
    vel[k][0] = -momentum / SOLAR_MASS;
  }
  printf("%.9f\n", energy());
  for (int n = 0; n < STEPS; n++) advance(0.01);
  printf("%.9f\n", energy());
  return 0;
}
