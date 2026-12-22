// Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap).
// Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
// are skipped when they come out.
// Prints four distances, the largest distance and a checksum of all of them.
using System;

static class Program {
  const int W = 1500, Cells = W * W;

  readonly record struct Entry(long D, long V);

  static void Push(Entry[] h, int n, Entry e) {
    int i = n;
    while (i > 0) {
      int up = (i - 1) >>> 1;
      if (e.D >= h[up].D) break;
      h[i] = h[up];
      i = up;
    }
    h[i] = e;
  }

  // Removes the first entry; n is the number of entries left, so the last one is at n.
  static void Pop(Entry[] h, int n) {
    Entry e = h[n];
    int i = 0;
    for (;;) {
      int l = i + i + 1;
      if (l >= n) break;
      if (l + 1 < n && h[l + 1].D < h[l].D) l++;
      if (h[l].D >= e.D) break;
      h[i] = h[l];
      i = l;
    }
    h[i] = e;
  }

  static void Main() {
    var cost = new byte[Cells];
    var dist = new long[Cells];
    var heap = new Entry[4 * Cells + 1];
    long x = 3;
    for (int i = 0; i < cost.Length; i++) {
      x = (x * 1366 + 150889) % 714025;
      cost[i] = (byte)(1 + x / 11 % 9);
      dist[i] = 1000000000;
    }
    dist[0] = 0;
    int n = 1; // the zeroed first entry: distance 0, cell 0
    int settled = 0;

    void Relax(long d, int u) {
      long nd = d + cost[u];
      if (nd < dist[u]) {
        dist[u] = nd;
        Push(heap, n++, new Entry(nd, u));
      }
    }

    while (settled < Cells && n > 0) {
      Entry top = heap[0];
      Pop(heap, --n);
      int v = (int)top.V;
      if (dist[v] < top.D) continue;
      int col = v % W;
      if (col > 0) Relax(top.D, v - 1);
      if (col < W - 1) Relax(top.D, v + 1);
      if (v >= W) Relax(top.D, v - W);
      if (v < Cells - W) Relax(top.D, v + W);
      settled++;
    }

    Console.WriteLine($"{dist[1499]}\n{dist[1125750]}\n{dist[2248500]}\n{dist[2249999]}");
    long max = 0, h = 7;
    foreach (long d in dist) {
      if (max < d) max = d;
      h = (h * 31 + d) % 1000003;
    }
    Console.WriteLine($"{max}\n{h}");
  }
}
