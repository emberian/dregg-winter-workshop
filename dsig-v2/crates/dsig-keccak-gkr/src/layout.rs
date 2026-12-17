//! Packed bit-level boundary layout and 64-way bitsliced GKR trace.

use dsig_field::keccak::{RC, State};
use dsig_field::par;

use dsig_field::keccak::bitsliced::{self, Block};

/// Row variables per state (`2^11 = 2048` bit slots: `0..1600` state bits, `1600..2048` zero).
pub const ROW_VARS: usize = 11;
pub const ROWS: usize = 1 << ROW_VARS;
pub use dsig_field::keccak::bitsliced::STATE_BITS;
/// `u64` words per padded state (`2048 / 64 = 32`: words `0..25` hold `State`, `25..32` are zero).
pub const WORDS_PER_STATE: usize = ROWS / 64;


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
    /// The variant's byte in [`crate::GkrProof::to_bytes`].
    pub fn tag(self) -> u8 {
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

    pub const fn mixed(self) -> bool {
        matches!(self, Variant::Keccak24Checkpointed)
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

/// Bitsliced trace across all layers `0..=rounds` (`blocks[b][l]` = layer `l` of 64-instance block `b`),
/// or, when an accelerator holds it (`on_device`), only the input and output layers here
/// (`blocks[b] = [layer 0, layer rounds]`; read them with [`Trace::block`]).
pub(crate) struct Trace {
    pub rounds: usize,
    pub total_halves: usize,
    pub blocks: Vec<Vec<Block>>,
    pub on_device: bool,
}

impl Trace {
    /// Layer `layer` of block `b`: any layer of a host trace, the input or output layer of a
    /// device trace.
    pub(crate) fn block(&self, b: usize, layer: usize) -> &Block {
        if !self.on_device {
            return &self.blocks[b][layer];
        }
        assert!(layer == 0 || layer == self.rounds, "a device trace keeps only its boundary layers on the host");
        &self.blocks[b][(layer != 0) as usize]
    }

    /// [`Trace::build`], on the attached [`crate::accel::KeccakGkrAccelerator`] when it takes the
    /// batch: the device keeps every layer, the host the input and output layers.
    #[allow(clippy::type_complexity)]
    pub(crate) fn build_proving(
        variant: Variant,
        inputs: &[State],
    ) -> (Self, Vec<State>, Vec<State>, Option<Box<dyn crate::accel::DeviceTrace>>) {
        let Some(accel) = crate::accel::active_for(variant, inputs.len()) else {
            let (trace, outputs, midpoints) = Self::build(variant, inputs);
            return (trace, outputs, midpoints, None);
        };
        let rounds = variant.gkr_rounds();
        let device = accel.trace(variant, inputs);
        let last = device.layer(rounds);
        assert_eq!(last.len(), inputs.len() / 64, "the device's output layer has one block per 64 permutations");
        let firsts: Vec<Block> = par::map_range(inputs.len() / 64, 4, |b| bitsliced::pack(&inputs[64 * b..64 * b + 64]));
        let outputs: Vec<State> = par::map_range(last.len(), 8, |b| bitsliced::unpack(&last[b], 64)).into_iter().flatten().collect();
        let blocks = firsts.into_iter().zip(last).map(|(a, z)| vec![a, z]).collect();
        (Trace { rounds, total_halves: inputs.len(), blocks, on_device: true }, outputs, Vec::new(), Some(device))
    }

    pub(crate) fn build(variant: Variant, inputs: &[State]) -> (Self, Vec<State>, Vec<State>) {
        let count = inputs.len();
        assert!(count.is_power_of_two());
        let rounds = variant.gkr_rounds();
        match variant {
            Variant::TurboShake12 | Variant::Keccak24 => {
                let num_blocks = count.div_ceil(64);
                let active_mask = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
                let blocks: Vec<Vec<Block>> = par::map_range(num_blocks, 4, |blk_idx| {
                    let start = blk_idx * 64;
                    let end = (start + 64).min(count);
                    let mut layers = Vec::with_capacity(rounds + 1);
                    layers.push(bitsliced::pack(&inputs[start..end]));
                    for l in 1..=rounds {
                        let rc = RC[variant.rc_index(l)];
                        let next = bitsliced::round(&layers[l - 1], rc, active_mask);
                        layers.push(next);
                    }
                    layers
                });
                let mut outputs = Vec::with_capacity(count);
                for (blk_idx, layers) in blocks.iter().enumerate() {
                    let take = (count - blk_idx * 64).min(64);
                    outputs.extend(bitsliced::unpack(&layers[rounds], take));
                }
                (Trace { rounds, total_halves: count, blocks, on_device: false }, outputs, Vec::new())
            }
            Variant::Keccak24Checkpointed => {
                // First run low 12 rounds on `inputs` to obtain `midpoints`, then stack `inputs || midpoints`.
                let num_in_blocks = count.div_ceil(64);
                let mask_in = if count >= 64 { u64::MAX } else { (1u64 << count) - 1 };
                let mid_chunks: Vec<Vec<State>> = par::map_range(num_in_blocks, 4, |blk_idx| {
                    let start = blk_idx * 64;
                    let end = (start + 64).min(count);
                    let mut cur = bitsliced::pack(&inputs[start..end]);
                    for &rc in &RC[..12] {
                        cur = bitsliced::round(&cur, rc, mask_in);
                    }
                    bitsliced::unpack(&cur, end - start)
                });
                let midpoints: Vec<State> = mid_chunks.into_iter().flatten().collect();
                let mut all_in = Vec::with_capacity(2 * count);
                all_in.extend_from_slice(inputs);
                all_in.extend_from_slice(&midpoints);

                let trace = Self::paired(&all_in);
                let mut outputs = Vec::with_capacity(count);
                for (blk, layers) in trace.blocks.iter().enumerate() {
                    let start = blk * 64;
                    let end = (start + 64).min(2 * count);
                    if end > count {
                        outputs.extend(bitsliced::unpack(&layers[12], end - start).into_iter().skip(count.saturating_sub(start)));
                    }
                }
                (trace, outputs, midpoints)
            }
        }
    }

    /// Low and high 12-round permutations. The caller supplies both inputs and is
    /// responsible for tying high inputs to low outputs where a full permutation is intended.
    pub(crate) fn paired(all_in: &[State]) -> Self {
        Self::segmented(all_in, 2)
    }

    /// Stack equal-size segments in increasing round-constant order. A single
    /// bitslice can straddle several segments when proving small batches.
    pub(crate) fn segmented(all_in: &[State], segments: usize) -> Self {
        assert!(matches!(segments, 2 | 4));
        assert!(all_in.len() >= segments && all_in.len().is_power_of_two());
        let rounds = 24 / segments;
        let count = all_in.len() / segments;
        let total_halves = all_in.len();
        let blocks = par::map_range(total_halves.div_ceil(64), 4, |blk_idx| {
            let start = blk_idx * 64;
            let end = (start + 64).min(total_halves);
            let active = u64::MAX >> (64 - (end - start));
            let mut layers = Vec::with_capacity(rounds + 1);
            layers.push(bitsliced::pack(&all_in[start..end]));
            for r in 0..rounds {
                let mut out = bitsliced::round(&layers[r], 0, active);
                for seg in start / count..=(end - 1) / count {
                    let lo = (seg * count).max(start) - start;
                    let hi = ((seg + 1) * count).min(end) - start;
                    let mask = (u64::MAX << lo) & (u64::MAX >> (64 - hi));
                    let mut rc = RC[seg * rounds + r];
                    while rc != 0 {
                        out[rc.trailing_zeros() as usize] ^= mask;
                        rc &= rc - 1;
                    }
                }
                layers.push(out);
            }
            layers
        });
        Trace { rounds, total_halves, blocks, on_device: false }
    }

    #[cfg(test)]
    pub(crate) fn flip_bit(&mut self, half: usize, layer: usize, j: usize) {
        assert!(j < STATE_BITS);
        self.blocks[half / 64][layer][j] ^= 1u64 << (half % 64);
    }
}
