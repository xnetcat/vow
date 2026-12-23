# The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
# Prints the total energy before and after, with 9 decimals.
# The optional argument is the number of steps (5,000,000 in the other languages).
import sys
from itertools import combinations
from math import sqrt

SOLAR_MASS = 39.47841760435743
YEAR = 365.24


def body(x, y, z, vx, vy, vz, mass):
    return [x, y, z], [vx * YEAR, vy * YEAR, vz * YEAR], mass * SOLAR_MASS


BODIES = [
    body(0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 1.0),
    body(
        4.84143144246472090e00, -1.16032004402742839e00, -1.03622044471123109e-01,
        1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04,
    ),
    body(
        8.34336671824457987e00, 4.12479856412430479e00, -4.03523417114321381e-01,
        -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04,
    ),
    body(
        1.28943695621391310e01, -1.51111514016986312e01, -2.23307578892655734e-01,
        2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05,
    ),
    body(
        1.53796971148509165e01, -2.59193146099879641e01, 1.79258772950371181e-01,
        2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05,
    ),
]


def energy():
    e = 0.0
    for i, ((x, y, z), (vx, vy, vz), m) in enumerate(BODIES):
        e += 0.5 * m * (vx * vx + vy * vy + vz * vz)
        for (x2, y2, z2), _, m2 in BODIES[i + 1 :]:
            dx, dy, dz = x - x2, y - y2, z - z2
            e -= m * m2 / sqrt(dx * dx + dy * dy + dz * dz)
    return e


def simulate(steps, dt):
    # One step: each pair of bodies pulls on both, and every body moves after its last pair.
    # A body's position is only needed by its pairs with later ones, so moving all at the
    # end is the same.
    pairs = list(combinations(BODIES, 2))
    for _ in range(steps):
        for (r1, v1, m1), (r2, v2, m2) in pairs:
            dx = r1[0] - r2[0]
            dy = r1[1] - r2[1]
            dz = r1[2] - r2[2]
            d = dx * dx + dy * dy + dz * dz
            pull = dt / (d * sqrt(d))
            p = m2 * pull
            q = m1 * pull
            v2[0] += dx * q
            v2[1] += dy * q
            v2[2] += dz * q
            v1[0] -= dx * p
            v1[1] -= dy * p
            v1[2] -= dz * p
        for r, (vx, vy, vz), _ in BODIES:
            r[0] += dt * vx
            r[1] += dt * vy
            r[2] += dt * vz


def main():
    for k in range(3):
        momentum = 0.0
        for _, v, m in BODIES:
            momentum += m * v[k]
        BODIES[0][1][k] = -momentum / SOLAR_MASS
    print(f"{energy():.9f}")
    simulate(int(sys.argv[1]) if len(sys.argv) > 1 else 5000000, 0.01)
    print(f"{energy():.9f}")


main()
