//! Packed bit-level boundary layout and 64-way bitsliced GKR trace.

use dsig_field::keccak::{RC, State};
use dsig_field::par;

use crate::layers::round_bitsliced;

/// Row variables per state (`2^11 = 2048` bit slots: `0..1600` state bits, `1600..2048` zero).
pub const ROW_VARS: usize = 11;
pub const ROWS: usize = 1 << ROW_VARS;
pub const STATE_BITS: usize = 1600;
/// `u64` words per padded state (`2048 / 64 = 32`: words `0..25` hold `State`, `25..32` are zero).
pub const WORDS_PER_STATE: usize = ROWS / 64;

/// 64 instances bitsliced: `block[j]` (`0 <= j < 1600`) holds bit `j` of up to 64 instances.
pub(crate) type BitsBlock = [u64; STATE_BITS];

/// Which Keccak permutation batch a proof discharges.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    /// 12-round `Keccak-p[1600, 12]` (`TurboSHAKE256`, `RC[12..24]`), 12 GKR layers, no midpoint.
    TurboShake12,
    /// Full 24-round `Keccak-f[1600]` (`RC[0..24]`), 24 GKR layers directly between `Input` and `Output`
    /// (zero committed midpoint overhead).
    Keccak24,
    /// 24-round `Keccak-f[1600]` split across `2B` 12-round halves with a committed 12-round midpoint.
    Keccak24Checkpointed,
}

impl Variant {
    pub(crate) fn tag(self) -> u8 {
        match self {
            Variant::TurboShake12 => 1,
            Variant::Keccak24 => 2,
            Variant::Keccak24Checkpointed => 3,
        }
    }

    pub(crate) fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Variant::TurboShake12),
            2 => Some(Variant::Keccak24),
            3 => Some(Variant::Keccak24Checkpointed),
            _ => None,
        }
    }

    /// GKR layers (rounds per pass): 12 for `TurboShake12` and `Keccak24Checkpointed`, 24 for `Keccak24`.
    pub const fn gkr_rounds(self) -> usize {
        match self {
            Variant::TurboShake12 | Variant::Keccak24Checkpointed => 12,
            Variant::Keccak24 => 24,
        }
    }

    pub(crate) const fn mixed(self) -> bool {
        matches!(self, Variant::Keccak24Checkpointed)
    }

    pub(crate) const fn log_halves(self, log_instances: usize) -> usize {
        log_instances + self.mixed() as usize
    }

    /// Round index in `RC[0..24]` for non-mixed variants at GKR layer `l` (`1..=gkr_rounds`).
    pub(crate) const fn rc_index(self, layer: usize) -> usize {
        match self {
            Variant::TurboShake12 => 12 + (layer - 1),
            Variant::Keccak24 | Variant::Keccak24Checkpointed => layer - 1,
        }
    }
}

pub(crate) fn round_constant(round_in_half: usize, hi: bool) -> u64 {
    RC[round_in_half + if hi { 12 } else { 0 }]
}

/// Pack `states` (`B` a power of two) into `32 * B` `u64` words (1 bit per state bit, zero-padded
/// on bits `1600..2048` of each state). Directly compatible with [`dsig_binfield::pcs::commit`]
/// and [`dsig_binfield::poly::mle_eval_bits`].
pub fn boundary_words(states: &[State]) -> Vec<u64> {
    assert!(states.len().is_power_of_two(), "instance count must be a power of two");
    let mut out = vec![0u64; WORDS_PER_STATE * states.len()];
    par::for_each_chunk_mut(&mut out, 32 * 256, |off, chunk| {
        for (k, slot) in chunk.iter_mut().enumerate() {
            let idx = off + k;
            let lane = idx & (WORDS_PER_STATE - 1);
            if lane < 25 {
                *slot = states[idx / WORDS_PER_STATE][lane];
            }
        }
    });
    out
}

/// Stack `inputs` and `outputs` (`B` states each) into a single `64 * B` `u64` table (`12 + log2 B`
/// bit variables; top variable `0` = `inputs`, `1` = `outputs`) for single-tree PCS commitment.
pub fn stacked_boundary_words(inputs: &[State], outputs: &[State]) -> Vec<u64> {
    assert_eq!(inputs.len(), outputs.len());
    assert!(inputs.len().is_power_of_two());
    let half = WORDS_PER_STATE * inputs.len();
    let mut out = vec![0u64; 2 * half];
    out[..half].copy_from_slice(&boundary_words(inputs));
    out[half..].copy_from_slice(&boundary_words(outputs));
    out
}

#[inline]
pub(crate) fn pack_64_states(states: &[State]) -> BitsBlock {
    debug_assert!(states.len() <= 64);
    let mut blk = [0u64; STATE_BITS];
    for (inst, s) in states.iter().enumerate() {
        for w in 0..25 {
            let mut lane = s[w];
            let base = 64 * w;
            while lane != 0 {
                let z = lane.trailing_zeros() as usize;
                blk[base + z] |= 1u64 << inst;
                lane &= lane - 1;
            }
        }
    }
    blk
}

#[inline]
pub(crate) fn unpack_64_states(blk: &BitsBlock, count: usize) -> Vec<State> {
    let mut out = vec![[0u64; 25]; count];
    for j in 0..STATE_BITS {
        let mut word = blk[j];
        let (w, z) = (j / 64, j % 64);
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

/// Bitsliced trace across all layers `0..=rounds` (`blocks[b][l]` = layer `l` of 64-instance block `b`).
pub(crate) struct Trace {
    pub rounds: usize,
    pub total_halves: usize,
    pub blocks: Vec<Vec<BitsBlock>>,
}

impl Trace {
    pub(crate) fn build(variant: Variant, inputs: &[State]) -> (Self, Vec<State>, Vec<State>) {
        let count = inputs.len();
        assert!(count.is_power_of_two());
        let rounds = variant.gkr_rounds();
        match variant {
            Variant::TurboShake12 | Variant::Keccak24 => {
                let num_blocks = count.div_ceil(64);
                let active_mask = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
                let blocks: Vec<Vec<BitsBlock>> = par::map_range(num_blocks, 4, |blk_idx| {
                    let start = blk_idx * 64;
                    let end = (start + 64).min(count);
                    let mut layers = Vec::with_capacity(rounds + 1);
                    layers.push(pack_64_states(&inputs[start..end]));
                    for l in 1..=rounds {
                        let rc = RC[variant.rc_index(l)];
                        let next = round_bitsliced(&layers[l - 1], rc, active_mask);
                        layers.push(next);
                    }
                    layers
                });
                let mut outputs = Vec::with_capacity(count);
                for (blk_idx, layers) in blocks.iter().enumerate() {
                    let take = (count - blk_idx * 64).min(64);
                    outputs.extend(unpack_64_states(&layers[rounds], take));
                }
                (Trace { rounds, total_halves: count, blocks }, outputs, Vec::new())
            }
            Variant::Keccak24Checkpointed => {
                // First run low 12 rounds on `inputs` to obtain `midpoints`, then stack `inputs || midpoints`.
                let num_in_blocks = count.div_ceil(64);
                let mask_in = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
                let mid_chunks: Vec<Vec<State>> = par::map_range(num_in_blocks, 4, |blk_idx| {
                    let start = blk_idx * 64;
                    let end = (start + 64).min(count);
                    let mut cur = pack_64_states(&inputs[start..end]);
                    for &rc in &RC[..12] {
                        cur = round_bitsliced(&cur, rc, mask_in);
                    }
                    unpack_64_states(&cur, end - start)
                });
                let midpoints: Vec<State> = mid_chunks.into_iter().flatten().collect();
                let mut all_in = Vec::with_capacity(2 * count);
                all_in.extend_from_slice(inputs);
                all_in.extend_from_slice(&midpoints);

                let total_halves = 2 * count;
                let num_blocks = total_halves.div_ceil(64);
                let blocks: Vec<Vec<BitsBlock>> = par::map_range(num_blocks, 4, |blk_idx| {
                    let start = blk_idx * 64;
                    let end = (start + 64).min(total_halves);
                    let mut layers = Vec::with_capacity(13);
                    layers.push(pack_64_states(&all_in[start..end]));
                    for r in 0..12 {
                        let prev = &layers[r];
                        let (w0, w1, w2) = crate::layers::chi_inputs(prev);
                        // Instances `< count` are low halves (`RC[r]`), `>= count` are high halves (`RC[12+r]`).
                        let lo_mask = if end <= count {
                            if total_halves >= 64 { u64::MAX } else { (1u64 << total_halves) - 1 }
                        } else if start >= count {
                            0u64
                        } else {
                            (1u64 << count) - 1
                        };
                        let full_mask = if total_halves >= 64 { u64::MAX } else { (1u64 << total_halves) - 1 };
                        let hi_mask = full_mask ^ lo_mask;
                        let mut out = [0u64; STATE_BITS];
                        for j in 0..STATE_BITS {
                            out[j] = (w0[j] ^ ((!w1[j]) & w2[j])) & full_mask;
                        }
                        let (rc_lo, rc_hi) = (RC[r], RC[12 + r]);
                        for z in 0..64 {
                            if (rc_lo >> z) & 1 == 1 {
                                out[z] ^= lo_mask;
                            }
                            if (rc_hi >> z) & 1 == 1 {
                                out[z] ^= hi_mask;
                            }
                        }
                        layers.push(out);
                    }
                    layers
                });
                let mut all_out = Vec::with_capacity(total_halves);
                for (blk_idx, layers) in blocks.iter().enumerate() {
                    let take = (total_halves - blk_idx * 64).min(64);
                    all_out.extend(unpack_64_states(&layers[12], take));
                }
                let outputs = all_out[count..].to_vec();
                (Trace { rounds: 12, total_halves, blocks }, outputs, midpoints)
            }
        }
    }

    #[cfg(test)]
    pub(crate) fn flip_bit(&mut self, half: usize, layer: usize, j: usize) {
        assert!(j < STATE_BITS);
        self.blocks[half / 64][layer][j] ^= 1u64 << (half % 64);
    }
}
