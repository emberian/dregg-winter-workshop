//! Width-16 Poseidon2 over the base field, with the constants and S-box
//! trace order used by the commitment and circuit implementations.

use crate::{Fp, rng::XofRng};
use std::sync::OnceLock;

pub const WIDTH: usize = 16;
pub const RATE: usize = 12;
pub const RF_HALF: usize = 4;
pub const RP: usize = 22;

pub struct RoundConsts {
    pub ext_init: [[Fp; WIDTH]; RF_HALF],
    pub internal: [Fp; RP],
    pub ext_term: [[Fp; WIDTH]; RF_HALF],
}

pub fn consts() -> &'static RoundConsts {
    static RC: OnceLock<RoundConsts> = OnceLock::new();
    RC.get_or_init(|| {
        let mut rng = XofRng::from_seed(*b"dsig-dark-coord/poseidon2-rc-v2!");
        RoundConsts {
            ext_init: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
            internal: core::array::from_fn(|_| rng.fp()),
            ext_term: core::array::from_fn(|_| core::array::from_fn(|_| rng.fp())),
        }
    })
}

/// Apply the standard `4 x 4` Poseidon2 MDS block `[[5,7,1,3],[4,6,1,1],[1,3,5,7],[1,1,4,6]]`.
#[inline]
fn mds4<T>(x: &mut [T; 4])
where
    T: Clone + core::ops::Add<Output = T>,
{
    let t0 = x[0].clone() + x[1].clone();
    let t1 = x[2].clone() + x[3].clone();
    let t2 = x[1].clone() + x[1].clone() + t1.clone();
    let t3 = x[3].clone() + x[3].clone() + t0.clone();
    let t4 = t1.clone() + t1;
    let t4 = t4.clone() + t4 + t3.clone();
    let t5 = t0.clone() + t0;
    let t5 = t5.clone() + t5 + t2.clone();
    let t6 = t3 + t5.clone();
    let t7 = t2 + t4.clone();
    x[0] = t6;
    x[1] = t5;
    x[2] = t7;
    x[3] = t4;
}

/// External `16 x 16` MDS layer `circ(2*M4, M4, M4, M4)`.
fn mat_external<T>(s: &mut [T; WIDTH])
where
    T: Clone + core::ops::Add<Output = T>,
{
    for chunk in s.chunks_exact_mut(4) {
        let mut b = [chunk[0].clone(), chunk[1].clone(), chunk[2].clone(), chunk[3].clone()];
        mds4(&mut b);
        chunk.clone_from_slice(&b);
    }
    let sums: [T; 4] = core::array::from_fn(|j| {
        s[j].clone() + s[4 + j].clone() + s[8 + j].clone() + s[12 + j].clone()
    });
    for i in 0..WIDTH {
        s[i] = s[i].clone() + sums[i % 4].clone();
    }
}

/// Internal `16 x 16` diffusion `M_I = 1 + diag(V)` with distinct powers of two (`det != 0 mod p`).
fn mat_internal_fp(s: &mut [Fp; WIDTH]) {
    let sum: Fp = s.iter().copied().sum();
    s[0] = sum - s[0] - s[0]; // diag -2: sum + (-2)*s[0]
    for (i, slot) in s.iter_mut().enumerate().skip(1) {
        *slot = sum + *slot * Fp::new(1u64 << (i - 1));
    }
}

pub const SBOXES: usize = 2 * RF_HALF * WIDTH + RP;

pub fn permute_fp(s: &mut [Fp; WIDTH]) {
    permute(s, |_| {});
}

pub fn permute_fp_traced(s: &mut [Fp; WIDTH], sboxes: &mut Vec<Fp>) {
    permute(s, |v| sboxes.push(v));
}

/// Width-16 `Poseidon2` 12-to-4 compression with 4 zero capacity limbs.
pub fn compress(input: &[Fp; RATE]) -> [Fp; 4] {
    let mut s = [Fp::ZERO; WIDTH];
    s[..RATE].copy_from_slice(input);
    permute_fp(&mut s);
    [s[0], s[1], s[2], s[3]]
}

/// All `SBOXES` round constants in application order (`ext_init`, `internal`, `ext_term`).
pub fn round_constants() -> Vec<Fp> {
    let rc = consts();
    let mut out = Vec::with_capacity(SBOXES);
    out.extend(rc.ext_init.iter().flatten());
    out.extend(rc.internal.iter());
    out.extend(rc.ext_term.iter().flatten());
    out
}

/// Trace a batch of zero-capacity rate inputs (`[Fp; RATE]` per row) into `SBOXES` transposed
/// column vectors aligned with [`sbox_columns`].
pub fn trace_sbox_columns(inputs: &[[Fp; RATE]]) -> Vec<Vec<Fp>> {
    let mut cols: Vec<Vec<Fp>> = (0..SBOXES).map(|_| Vec::with_capacity(inputs.len())).collect();
    let mut trace = Vec::with_capacity(SBOXES);
    for input in inputs {
        let mut s = [Fp::ZERO; WIDTH];
        s[..RATE].copy_from_slice(input);
        trace.clear();
        permute_fp_traced(&mut s, &mut trace);
        for (col, &v) in cols.iter_mut().zip(&trace) {
            col.push(v);
        }
    }
    cols
}

fn permute(s: &mut [Fp; WIDTH], mut record: impl FnMut(Fp)) {
    let rc = consts();
    mat_external(s);
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_init[r][i];
            s[i] = x * x * x;
            record(s[i]);
        }
        mat_external(s);
    }
    for r in 0..RP {
        let x = s[0] + rc.internal[r];
        s[0] = x * x * x;
        record(s[0]);
        mat_internal_fp(s);
    }
    for r in 0..RF_HALF {
        for i in 0..WIDTH {
            let x = s[i] + rc.ext_term[r][i];
            s[i] = x * x * x;
            record(s[i]);
        }
        mat_external(s);
    }
}

pub fn sbox_columns() -> &'static [String] {
    static COLS: OnceLock<Vec<String>> = OnceLock::new();
    COLS.get_or_init(|| {
        let mut names = Vec::with_capacity(SBOXES);
        for r in 0..RF_HALF {
            for i in 0..WIDTH {
                names.push(format!("f{r}_{i}"));
            }
        }
        for r in 0..RP {
            names.push(format!("p{r}"));
        }
        for r in 0..RF_HALF {
            for i in 0..WIDTH {
                names.push(format!("g{r}_{i}"));
            }
        }
        names
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compress_and_trace_match_known_answer_vector() {
        let input: [Fp; RATE] = core::array::from_fn(|i| Fp::new(i as u64 + 1));
        let digest = compress(&input);
        assert_eq!(
            digest.map(Fp::value),
            [906882944078304346, 485323831055847716, 2135443702795363075, 887161628451085632]
        );
        let cols = trace_sbox_columns(&[input, [Fp::ZERO; RATE]]);
        assert_eq!(cols.len(), SBOXES);
        assert_eq!(sbox_columns().len(), SBOXES);
        assert_eq!(round_constants().len(), SBOXES);
        assert!(cols.iter().all(|c| c.len() == 2));
    }
}
