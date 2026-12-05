//! Width-24 Poseidon2 duplex sponge and Merkle compression for the committee leaf circuit.
use super::super::relation::{ConstraintSystem, Lc, poseidon2_gl24_perm_gadget};
use super::*;
use crate::sponge::{POSEIDON2_GL24_IV, POSEIDON2_GL24_MERKLE_TAG, poseidon2_gl24_perm};

pub(super) trait Wide: Backend {
    fn perm_w24(&mut self, state: &mut [Self::W; 24]);
}
impl Wide for Native {
    fn perm_w24(&mut self, state: &mut [F; 24]) {
        poseidon2_gl24_perm(state);
    }
}
impl Wide for ConstraintSystem {
    fn perm_w24(&mut self, state: &mut [Lc; 24]) {
        poseidon2_gl24_perm_gadget(self, state);
    }
}

#[derive(Clone)]
pub(super) struct Duplex<W>(pub [W; 24]);
impl<W: Base> Duplex<W> {
    pub fn new() -> Self {
        let mut state = core::array::from_fn(|_| W::constant(F::ZERO));
        state[23] = W::constant(f(POSEIDON2_GL24_IV));
        Self(state)
    }
    // A tag of at most 21 bytes fits injectively in three 7-byte words. Length
    // framing separates empty, full-rate and partial-block messages.
    pub fn frame<B: Wide<W = W>>(&mut self, b: &mut B, tag: &[u8], data: &[W]) {
        assert!(tag.len() <= 21);
        for (i, chunk) in tag.chunks(7).enumerate() {
            let mut bytes = [0; 8];
            bytes[..chunk.len()].copy_from_slice(chunk);
            self.0[16 + i] = self.0[16 + i].plus(&W::constant(f(u64::from_le_bytes(bytes))));
        }
        self.0[19] = self.0[19].plus(&W::constant(f(tag.len() as u64)));
        self.0[20] = self.0[20].plus(&W::constant(f(data.len() as u64)));
        if data.is_empty() {
            b.perm_w24(&mut self.0);
        }
        for block in data.chunks(16) {
            for (lane, x) in self.0.iter_mut().zip(block) {
                *lane = lane.plus(x);
            }
            b.perm_w24(&mut self.0);
        }
    }
}

pub(super) fn compress<B: Wide>(
    b: &mut B,
    stage: usize,
    level: usize,
    left: &[B::W; 7],
    right: &[B::W; 7],
) -> [B::W; 7] {
    let mut state = core::array::from_fn(|_| B::W::constant(F::ZERO));
    state[..7].clone_from_slice(left);
    state[7..14].clone_from_slice(right);
    for (i, v) in [
        stage as u64,
        level as u64,
        16,
        8,
        7,
        POSEIDON2_GL24_MERKLE_TAG,
    ]
    .into_iter()
    .enumerate()
    {
        state[14 + i] = B::W::constant(f(v));
    }
    state[23] = B::W::constant(f(POSEIDON2_GL24_IV));
    b.perm_w24(&mut state);
    core::array::from_fn(|i| {
        let mut v = state[i].plus(&left[i]).plus(&right[i].scale(F::TWO));
        if i < 2 {
            v = v.plus(&B::W::constant(f(4 * [stage, level][i] as u64)));
        }
        v
    })
}
