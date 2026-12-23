// The Sun and the four gas giants, moved 5,000,000 steps of 0.01 days each.
// Prints the total energy before and after, with 9 decimals.
using System;
using System.Globalization;

sealed class Body {
  public const double SolarMass = 39.47841760435743, Year = 365.24;
  public double X, Y, Z, Vx, Vy, Vz, Mass;

  public Body(double x, double y, double z, double vx, double vy, double vz, double mass) {
    X = x;
    Y = y;
    Z = z;
    Vx = vx * Year;
    Vy = vy * Year;
    Vz = vz * Year;
    Mass = mass * SolarMass;
  }
}

static class Program {
  const int Steps = 5000000;

  static double Energy(Body[] bodies) {
    double e = 0;
    for (int i = 0; i < bodies.Length; i++) {
      var a = bodies[i];
      e += 0.5 * a.Mass * (a.Vx * a.Vx + a.Vy * a.Vy + a.Vz * a.Vz);
      for (int j = i + 1; j < bodies.Length; j++) {
        var b = bodies[j];
        double dx = a.X - b.X, dy = a.Y - b.Y, dz = a.Z - b.Z;
        e -= a.Mass * b.Mass / Math.Sqrt(dx * dx + dy * dy + dz * dz);
      }
    }
    return e;
  }

  // One step: each pair of bodies pulls on both, then every body moves.
  static void Advance(Body[] bodies, double dt) {
    for (int i = 0; i < bodies.Length; i++) {
      var a = bodies[i];
      double x = a.X, y = a.Y, z = a.Z, vx = a.Vx, vy = a.Vy, vz = a.Vz, mass = a.Mass;
      for (int j = i + 1; j < bodies.Length; j++) {
        var b = bodies[j];
        double dx = x - b.X, dy = y - b.Y, dz = z - b.Z;
        double d = dx * dx + dy * dy + dz * dz;
        double pull = dt / (d * Math.Sqrt(d));
        double p = b.Mass * pull, q = mass * pull;
        b.Vx += dx * q;
        b.Vy += dy * q;
        b.Vz += dz * q;
        vx -= dx * p;
        vy -= dy * p;
        vz -= dz * p;
      }
      a.Vx = vx;
      a.Vy = vy;
      a.Vz = vz;
      a.X = x + dt * vx;
      a.Y = y + dt * vy;
      a.Z = z + dt * vz;
    }
  }

  static void Main() {
    var bodies = new[] {
      new Body(0, 0, 0, 0, 0, 0, 1),
      new Body(4.84143144246472090e+00, -1.16032004402742839e+00, -1.03622044471123109e-01,
        1.66007664274403694e-03, 7.69901118419740425e-03, -6.90460016972063023e-05, 9.54791938424326609e-04),
      new Body(8.34336671824457987e+00, 4.12479856412430479e+00, -4.03523417114321381e-01,
        -2.76742510726862411e-03, 4.99852801234917238e-03, 2.30417297573763929e-05, 2.85885980666130812e-04),
      new Body(1.28943695621391310e+01, -1.51111514016986312e+01, -2.23307578892655734e-01,
        2.96460137564761618e-03, 2.37847173959480950e-03, -2.96589568540237556e-05, 4.36624404335156298e-05),
      new Body(1.53796971148509165e+01, -2.59193146099879641e+01, 1.79258772950371181e-01,
        2.68067772490389322e-03, 1.62824170038242295e-03, -9.51592254519715870e-05, 5.15138902046611451e-05),
    };
    double px = 0, py = 0, pz = 0;
    foreach (var b in bodies) {
      px += b.Mass * b.Vx;
      py += b.Mass * b.Vy;
      pz += b.Mass * b.Vz;
    }
    bodies[0].Vx = -px / Body.SolarMass;
    bodies[0].Vy = -py / Body.SolarMass;
    bodies[0].Vz = -pz / Body.SolarMass;
    Console.WriteLine(Energy(bodies).ToString("F9", CultureInfo.InvariantCulture));
    for (int n = 0; n < Steps; n++) Advance(bodies, 0.01);
    Console.WriteLine(Energy(bodies).ToString("F9", CultureInfo.InvariantCulture));
  }
}
