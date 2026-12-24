#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::{art::*, *};
// A picture of the burning ship fractal around a secret point, written as one would write it for a processor: the
// orbit folds where a coordinate is negative and stops where it has escaped, and both are branches on secret values.
// The private input is the point, the step between pixels and a salt; written is the picture's commitment.
// `rv-arx whole --forks` takes both arms of each such branch, so one key serves every point.

/// Pixels a side, four bits each.
const SIDE: usize = 16;
const TURNS: u64 = 8;
/// Fixed point, 24 bits after the point.
const F: u32 = 24;

#[inline(always)]
fn mul(a: i64, b: i64) -> i64 { a.wrapping_mul(b) >> F }

#[inline(never)]
fn orbit(cx: i64, cy: i64) -> u64 {
    let (mut x, mut y, mut heat) = (0i64, 0i64, 0u64);
    for k in 0..TURNS {
        if x < 0 { x = x.wrapping_neg(); }
        if y < 0 { y = y.wrapping_neg(); }
        let (xx, yy) = (mul(x, x), mul(y, y));
        if xx.wrapping_add(yy) < 4 << F {
            y = (mul(x, y) << 1).wrapping_add(cy);
            x = xx.wrapping_sub(yy).wrapping_add(cx);
            heat = k + 1;
        }
    }
    heat
}

fn run() -> usize {
    let mut input = [0u64; 7];
    if read(&mut input) != 7 { return 1; }
    let [cx, cy, step, s0, s1, s2, s3] = input;
    let mut h = Sponge::new(b"ART/SHIP");
    h.absorb_all(&[s0, s1, s2, s3]);
    // 26 bits of each: a point of the square of side four around the origin, and a step below 1/16
    let (cx, cy) = (((cx & 0x3ff_ffff) as i64) - (2 << F), ((cy & 0x3ff_ffff) as i64) - (2 << F));
    let step = (step & 0xf_ffff) as i64;
    let mut py = cy;
    for _ in 0..SIDE {
        let (mut px, mut row) = (cx, 0u64);
        for i in 0..SIDE {
            row |= orbit(px, py) << (4 * i);
            px += step;
        }
        h.absorb(row);
        py += step;
    }
    write_digest(&h.digest());
    0
}
entry!(run);
