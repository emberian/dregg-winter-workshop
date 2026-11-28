//! Circuit generators shared by the integration tests.
#![allow(dead_code)]

use dsig_field::Fp;
use dsig_field::rng::SplitMix64;
use dsig_hypergraph::{Builder, OpenHypergraph, Sort, WireId};

fn pick(rng: &mut SplitMix64, pool: &[WireId]) -> WireId {
    pool[(rng.next_u64() % pool.len() as u64) as usize]
}

fn picks(rng: &mut SplitMix64, pool: &[WireId], n: usize) -> Vec<WireId> {
    (0..n).map(|_| pick(rng, pool)).collect()
}

/// A random functional hypergraph over every quadratic operation. Each edge draws its sources
/// from the last `window` wires, which bounds the depth growth; outputs are the last wires.
pub fn random_circuit(rng: &mut SplitMix64, inputs: usize, edges: usize, outputs: usize) -> OpenHypergraph {
    let mut b = Builder::new();
    let mut pool: Vec<WireId> = (0..inputs).map(|_| b.input(Sort::Field)).collect();
    for _ in 0..edges {
        let window = &pool[pool.len().saturating_sub(12)..].to_vec();
        let new: Vec<WireId> = match rng.next_u64() % 9 {
            0 => vec![b.add(pick(rng, window), pick(rng, window))],
            1 => vec![b.mul(pick(rng, window), pick(rng, window))],
            2 => vec![b.scale(rng.fp(), pick(rng, window))],
            3 => vec![b.constant(rng.fp())],
            4 => {
                let m: Vec<Fp> = (0..6).map(|_| rng.fp()).collect();
                b.mat_vec(2, 3, &m, &picks(rng, window, 3))
            }
            5 => {
                let t = rng.next_u64() & 1 == 1;
                let m = picks(rng, window, 6);
                b.var_mat_vec(2, 3, t, &m, &picks(rng, window, if t { 2 } else { 3 }))
            }
            6 => b.outer(&picks(rng, window, 2), &picks(rng, window, 2)),
            7 => {
                let s = picks(rng, window, 4);
                b.rank_one_update(rng.fp(), &s, &picks(rng, window, 2), &picks(rng, window, 2))
            }
            _ => vec![b.add(pick(rng, &pool), pick(rng, window))],
        };
        pool.extend(new);
    }
    for &w in &pool[pool.len() - outputs..] {
        b.output(w);
    }
    b.finish()
}

/// A layered arithmetic circuit (GKR shape): `depth` layers of `width` gates, each gate an
/// `Add` or `Mul` of two random gates of the previous layer, with a `MatVec` mixing layer in the
/// middle.
pub fn layered_circuit(rng: &mut SplitMix64, width: usize, depth: usize) -> OpenHypergraph {
    let mut b = Builder::new();
    let mut layer: Vec<WireId> = (0..width).map(|_| b.input(Sort::Field)).collect();
    for l in 0..depth {
        if l == depth / 2 {
            let m: Vec<Fp> = (0..width * width).map(|_| rng.fp()).collect();
            layer = b.mat_vec(width, width, &m, &layer);
            continue;
        }
        layer = (0..width)
            .map(|_| {
                let (x, y) = (pick(rng, &layer), pick(rng, &layer));
                if rng.next_u64() & 1 == 0 { b.add(x, y) } else { b.mul(x, y) }
            })
            .collect();
    }
    for w in layer {
        b.output(w);
    }
    b.finish()
}

/// `S_t = alpha S_{t-1} + u_t k_t^T` from `S_0 = 0`, with readouts `o_t = S_t q_t` when
/// `readout`. Inputs: `u_t, k_t` (and `q_t`) for every step; outputs: every `o_t`, or `S_T`.
pub fn recurrence(t_steps: usize, d: usize, alpha: Fp, readout: bool) -> OpenHypergraph {
    let mut b = Builder::new();
    let mut s: Vec<WireId> = {
        let z = b.constant(Fp::ZERO);
        vec![z; d * d]
    };
    let mut outs = Vec::new();
    for _ in 0..t_steps {
        let u: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
        let k: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
        s = b.rank_one_update(alpha, &s, &u, &k);
        if readout {
            let q: Vec<WireId> = (0..d).map(|_| b.input(Sort::Field)).collect();
            outs.extend(b.var_mat_vec(d, d, false, &s, &q));
        }
    }
    if !readout {
        outs = s;
    }
    for w in outs {
        b.output(w);
    }
    b.finish()
}
