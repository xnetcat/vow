// Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap).
// Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
// are skipped when they come out.
// Prints four distances, the largest distance and a checksum of all of them.

const W: usize = 1500;
const CELLS: usize = W * W;

#[derive(Clone, Copy)]
struct Entry {
    d: i64,
    v: usize,
}

fn push(h: &mut Vec<Entry>, e: Entry) {
    let mut i = h.len();
    h.push(e);
    while i > 0 {
        let up = (i - 1) / 2;
        let p = h[up];
        if e.d >= p.d {
            break;
        }
        h[i] = p;
        i = up;
    }
    h[i] = e;
}

fn pop(h: &mut Vec<Entry>) -> Option<Entry> {
    let e = h.pop()?;
    let Some(&first) = h.first() else {
        return Some(e);
    };
    let n = h.len();
    let mut i = 0;
    loop {
        let mut l = i + i + 1;
        if l >= n {
            break;
        }
        if l + 1 < n && h[l + 1].d < h[l].d {
            l += 1;
        }
        if h[l].d >= e.d {
            break;
        }
        h[i] = h[l];
        i = l;
    }
    h[i] = e;
    Some(first)
}

fn main() {
    let mut x = 3i64;
    let cost: Vec<u8> = (0..CELLS)
        .map(|_| {
            x = (x * 1366 + 150889) % 714025;
            (1 + x / 11 % 9) as u8
        })
        .collect();
    let mut dist = vec![1_000_000_000i64; CELLS];
    dist[0] = 0;
    let mut heap = Vec::with_capacity(4 * CELLS + 1);
    heap.push(Entry { d: 0, v: 0 });
    let mut settled = 0;

    while settled < CELLS {
        let Some(Entry { d, v }) = pop(&mut heap) else {
            break;
        };
        if dist[v] < d {
            continue;
        }
        let col = v % W;
        let mut relax = |u: usize| {
            let nd = d + i64::from(cost[u]);
            if nd < dist[u] {
                dist[u] = nd;
                push(&mut heap, Entry { d: nd, v: u });
            }
        };
        if col > 0 {
            relax(v - 1);
        }
        if col < W - 1 {
            relax(v + 1);
        }
        if v >= W {
            relax(v - W);
        }
        if v < CELLS - W {
            relax(v + W);
        }
        settled += 1;
    }

    println!("{}\n{}\n{}\n{}", dist[1499], dist[1125750], dist[2248500], dist[2249999]);
    let (max, h) = dist.iter().fold((0i64, 7i64), |(max, h), &d| (max.max(d), (h * 31 + d) % 1000003));
    println!("{max}\n{h}");
}
