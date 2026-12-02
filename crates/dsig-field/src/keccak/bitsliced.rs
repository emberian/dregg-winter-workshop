//! `Keccak-f[1600]` on 64 instances at once, bitsliced: word `64 lane + z` of a [`Block`] holds
//! bit `z` of lane `lane` of every instance, instance `k` in bit `k` of the word.
//!
//! This is the layout of the Keccak GKR trace, of its CPU reference for the GPU kernels, and of
//! the share-wise permutation of the threshold signer, where a word is one bit of the state
//! across 64 parallel instances and every linear step is a word permutation or XOR.

use super::{PI_SRC, RHO, State};
#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// Bits of a `Keccak-f[1600]` state.
pub const STATE_BITS: usize = 1600;

/// 64 bitsliced states.
pub type Block = [u64; STATE_BITS];

/// Bit-index maps of the round's linear steps. For each bit `j = 64 (x + 5y) + z`:
/// `rho_pi_src[j]` is the bit of the theta output that `pi . rho` moves to `j`, and
/// `next1`, `next2`, `prev1`, `prev2` are the bits at `x + 1`, `x + 2`, `x + 4`, `x + 3` (mod 5)
/// in the same `(y, z)` row (`prev1[next1[j]] == j`, `prev2[next2[j]] == j`), the operands of chi.
pub struct Maps {
    pub rho_pi_src: [u16; STATE_BITS],
    pub next1: [u16; STATE_BITS],
    pub next2: [u16; STATE_BITS],
    pub prev1: [u16; STATE_BITS],
    pub prev2: [u16; STATE_BITS],
}

/// The [`maps`] value, computed at compile time.
const MAPS: Maps = {
    let mut m = Maps {
        rho_pi_src: [0; STATE_BITS],
        next1: [0; STATE_BITS],
        next2: [0; STATE_BITS],
        prev1: [0; STATE_BITS],
        prev2: [0; STATE_BITS],
    };
    let mut y = 0;
    while y < 5 {
        let mut x = 0;
        while x < 5 {
            let lane = x + 5 * y;
            let src = PI_SRC[lane];
            let rot = RHO[src] as usize;
            let mut z = 0;
            while z < 64 {
                let j = 64 * lane + z;
                m.rho_pi_src[j] = (64 * src + (z + 64 - rot) % 64) as u16;
                m.next1[j] = (64 * ((x + 1) % 5 + 5 * y) + z) as u16;
                m.next2[j] = (64 * ((x + 2) % 5 + 5 * y) + z) as u16;
                m.prev1[j] = (64 * ((x + 4) % 5 + 5 * y) + z) as u16;
                m.prev2[j] = (64 * ((x + 3) % 5 + 5 * y) + z) as u16;
                z += 1;
            }
            x += 1;
        }
        y += 1;
    }
    m
};

pub fn maps() -> &'static Maps {
    &MAPS
}

/// `pi(rho(theta(a)))`, the linear part of a round.
#[inline]
pub fn linear(a: &Block) -> Block {
    let m = maps();
    let mut c = [[0u64; 64]; 5];
    for x in 0..5 {
        for z in 0..64 {
            c[x][z] = a[64 * x + z] ^ a[64 * (x + 5) + z] ^ a[64 * (x + 10) + z] ^ a[64 * (x + 15) + z] ^ a[64 * (x + 20) + z];
        }
    }
    let mut t = *a;
    for x in 0..5 {
        for z in 0..64 {
            let d = c[(x + 4) % 5][z] ^ c[(x + 1) % 5][(z + 63) % 64];
            for y in 0..5 {
                t[64 * (x + 5 * y) + z] ^= d;
            }
        }
    }
    let mut b = [0u64; STATE_BITS];
    for (bj, &src) in b.iter_mut().zip(&m.rho_pi_src) {
        *bj = t[src as usize];
    }
    b
}

/// The three chi operands `(W_0, W_1, W_2)` of the round on `a`: `W_0 = linear(a)` and `W_1`,
/// `W_2` its `x + 1`, `x + 2` neighbours, so chi is `W_0 ^ (!W_1 & W_2)`.
#[inline]
pub fn chi_inputs(a: &Block) -> (Block, Block, Block) {
    let m = maps();
    let b = linear(a);
    let mut w1 = [0u64; STATE_BITS];
    let mut w2 = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        w1[j] = b[m.next1[j] as usize];
        w2[j] = b[m.next2[j] as usize];
    }
    (b, w1, w2)
}

/// One round with round constant `rc` on the instances selected by `active_mask`; the other
/// instances' bits are zero in the output.
#[inline]
pub fn round(a: &Block, rc: u64, active_mask: u64) -> Block {
    let (w0, w1, w2) = chi_inputs(a);
    let mut out = [0u64; STATE_BITS];
    for j in 0..STATE_BITS {
        out[j] = (w0[j] ^ (!w1[j] & w2[j])) & active_mask;
    }
    let mut v = rc;
    while v != 0 {
        let z = v.trailing_zeros() as usize;
        out[z] ^= active_mask;
        v &= v - 1;
    }
    out
}

/// Bitslice up to 64 states, instance `k` into bit `k`.
pub fn pack(states: &[State]) -> Block {
    assert!(states.len() <= 64);
    let mut blk = [0u64; STATE_BITS];
    for (inst, s) in states.iter().enumerate() {
        for (w, &lane) in s.iter().enumerate() {
            let mut lane = lane;
            while lane != 0 {
                let z = lane.trailing_zeros() as usize;
                blk[64 * w + z] |= 1u64 << inst;
                lane &= lane - 1;
            }
        }
    }
    blk
}

/// The first `count` states of a block.
#[cfg(feature = "alloc")]
pub fn unpack(blk: &Block, count: usize) -> Vec<State> {
    assert!(count <= 64);
    let mut out = vec![[0u64; 25]; count];
    for (j, &word) in blk.iter().enumerate() {
        let (w, z) = (j / 64, j % 64);
        let mut word = word;
        while word != 0 {
            let inst = word.trailing_zeros() as usize;
            if inst < count {
                out[inst][w] |= 1u64 << z;
            }
            word &= word - 1;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::{RC, keccak_f};
    use crate::rng::SplitMix64;

    #[test]
    fn bitsliced_rounds_are_the_scalar_permutation() {
        let mut rng = SplitMix64::new(1600);
        for count in [1usize, 37, 64] {
            let states: Vec<State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mask = if count == 64 { u64::MAX } else { (1u64 << count) - 1 };
            let mut blk = pack(&states);
            assert_eq!(unpack(&blk, count), states);
            for &rc in &RC {
                blk = round(&blk, rc, mask);
            }
            let want: Vec<State> = states
                .iter()
                .map(|s| {
                    let mut s = *s;
                    keccak_f(&mut s);
                    s
                })
                .collect();
            assert_eq!(unpack(&blk, count), want);
            // Inactive instances stay zero.
            assert!(blk.iter().all(|w| w & !mask == 0));
        }
    }

    #[test]
    fn neighbour_maps_invert() {
        let m = maps();
        for j in 0..STATE_BITS {
            assert_eq!(m.prev1[m.next1[j] as usize] as usize, j);
            assert_eq!(m.prev2[m.next2[j] as usize] as usize, j);
        }
        let mut seen = [false; STATE_BITS];
        for &s in &m.rho_pi_src {
            seen[s as usize] = true;
        }
        assert!(seen.iter().all(|&b| b), "rho . pi is a permutation of the bits");
    }
}
