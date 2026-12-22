// Shortest paths on a 1500x1500 grid from its first cell (Dijkstra, binary heap; tuned port).
// Entering a cell costs 1 to 9. A cell can be in the heap several times; stale entries
// are skipped when they come out.
// Prints four distances, the largest distance and a checksum of all of them.
//
// Tuned: a heap entry is one 64-bit number, the distance above the cell, half the size of
// the plain port's; the smaller child is chosen without a branch (the plain port's branch is
// mispredicted about four times per entry removed); distances have 32 bits.

const W: usize = 1500;
const CELLS: usize = W * W;

#[inline(always)]
fn push(h: &mut Vec<u64>, e: u64) {
    let mut i = h.len();
    h.push(e);
    while i > 0 {
        let up = (i - 1) / 2;
        let p = h[up];
        if e >= p {
            break;
        }
        h[i] = p;
        i = up;
    }
    h[i] = e;
}

fn pop(h: &mut Vec<u64>) -> Option<u64> {
    let e = h.pop()?;
    let h = h.as_mut_slice();
    let Some(&first) = h.first() else {
        return Some(e);
    };
    let n = h.len();
    let mut i = 0;
    let mut l = 1;
    while l + 1 < n {
        l += usize::from(h[l + 1] < h[l]);
        let child = h[l];
        if child >= e {
            break;
        }
        h[i] = child;
        i = l;
        l = 2 * i + 1;
    }
    // The last entry can be an only child.
    if l + 1 == n && h[l] < e {
        h[i] = h[l];
        i = l;
    }
    h[i] = e;
    Some(first)
}

// Offers the way to cell `u` that has length `d` before entering it. Inlined, because clang
// does so for the C port and rustc does not by itself.
#[inline(always)]
fn relax(u: usize, d: u32, cost: &[u8], dist: &mut [u32], heap: &mut Vec<u64>) {
    let nd = d + u32::from(cost[u]);
    if nd < dist[u] {
        dist[u] = nd;
        push(heap, u64::from(nd) << 32 | u as u64);
    }
}

fn main() {
    let mut x = 3u32;
    let cost: Vec<u8> = (0..CELLS)
        .map(|_| {
            x = (x * 1366 + 150889) % 714025;
            (1 + x / 11 % 9) as u8
        })
        .collect();
    let mut dist = vec![1_000_000_000u32; CELLS];
    dist[0] = 0;
    let mut heap = Vec::with_capacity(4 * CELLS + 1);
    heap.push(0);
    let mut settled = 0;

    while settled < CELLS {
        let Some(top) = pop(&mut heap) else {
            break;
        };
        let (d, v) = ((top >> 32) as u32, top as u32 as usize);
        if dist[v] < d {
            continue;
        }
        let col = v as u32 % W as u32;
        if col > 0 {
            relax(v - 1, d, &cost, &mut dist, &mut heap);
        }
        if col < W as u32 - 1 {
            relax(v + 1, d, &cost, &mut dist, &mut heap);
        }
        if v >= W {
            relax(v - W, d, &cost, &mut dist, &mut heap);
        }
        if v < CELLS - W {
            relax(v + W, d, &cost, &mut dist, &mut heap);
        }
        settled += 1;
    }

    println!("{}\n{}\n{}\n{}", dist[1499], dist[1125750], dist[2248500], dist[2249999]);
    let (max, h) = dist.iter().fold((0, 7), |(max, h), &d| (d.max(max), (h * 31 + d) % 1000003));
    println!("{max}\n{h}");
}
