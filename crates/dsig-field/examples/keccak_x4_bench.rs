//! Whether the lane-interleaved four-way permutation pays for itself on this machine: four
//! `keccak_p` calls against one `keccak_p_x4`, and four `hash_node` calls against one
//! `hash_node_x4` (the Merkle tree's inner loop). Prints one line per measurement.

use dsig_field::keccak::{Digest, State, hash_node, hash_node_x4, keccak_p, keccak_p_x4};
use std::hint::black_box;
use std::time::Instant;

fn per_call(n: usize, mut f: impl FnMut()) -> f64 {
    let t = Instant::now();
    for _ in 0..n {
        f();
    }
    t.elapsed().as_secs_f64() * 1e9 / n as f64
}

fn main() {
    let n = 200_000;
    let mut s: [State; 4] = core::array::from_fn(|i| core::array::from_fn(|j| (i * 25 + j) as u64 * 0x9e37_79b9_7f4a_7c15));
    let d: [Digest; 8] = core::array::from_fn(|i| core::array::from_fn(|j| (i * 50 + j) as u8));
    println!("arch {}", std::env::consts::ARCH);
    for rounds in [12usize, 24] {
        let best = |f: &mut dyn FnMut() -> f64| (0..3).map(|_| f()).fold(f64::MAX, f64::min);
        let scalar = best(&mut || per_call(n, || s.iter_mut().for_each(|st| keccak_p(black_box(st), rounds))));
        let x4 = best(&mut || per_call(n, || keccak_p_x4(black_box(&mut s), rounds)));
        println!("keccak_p rounds={rounds}: 4 x scalar {scalar:.0} ns, x4 {x4:.0} ns");
    }
    let best = |f: &mut dyn FnMut() -> f64| (0..3).map(|_| f()).fold(f64::MAX, f64::min);
    let scalar = best(&mut || {
        per_call(n, || {
            for k in 0..4 {
                black_box(hash_node(black_box(&d[2 * k]), &d[2 * k + 1]));
            }
        })
    });
    let x4 = best(&mut || per_call(n, || {
        black_box(hash_node_x4([(&d[0], &d[1]), (&d[2], &d[3]), (&d[4], &d[5]), (&d[6], &d[7])]));
    }));
    println!("hash_node: 4 x scalar {scalar:.0} ns, x4 {x4:.0} ns");
}
