//! Packed bit-level boundary layout and 64-way bitsliced GKR trace.

use dsig_field::keccak::{RC, State};
use dsig_field::arena::Buf;
use dsig_field::par;

use dsig_field::keccak::bitsliced::{self, Block};

/// Row variables per state (`2^11 = 2048` bit slots: `0..1600` state bits, `1600..2048` zero).
pub const ROW_VARS: usize = 11;
pub const ROWS: usize = 1 << ROW_VARS;
pub use dsig_field::keccak::bitsliced::STATE_BITS;
/// `u64` words per padded state (`2048 / 64 = 32`: words `0..25` hold `State`, `25..32` are zero).
pub const WORDS_PER_STATE: usize = ROWS / 64;

/// Instances of the committed `Input || Output` table of a batch of `count` permutations, and of
/// its GKR: `count` rounded up to a power of two, the rest permutations of the zero state.
pub fn table_instances(count: usize) -> usize {
    count.next_power_of_two()
}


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

/// Bitsliced trace of every round, per 64-instance block `b`: `layers[b (rounds + 2) ..]` is the
/// input `A_0`, then for each round `l = 1..=rounds` its state before `chi`, `u_l = L(A_(l-1))`
/// (what every pass of a layer reads), then the output `A_rounds`; or, when an accelerator holds
/// it (`on_device`), none here: the prover asks the device. The layers are one buffer from the
/// process's pool ([`dsig_field::arena`]): a prover that proves again finds its pages resident.
///
/// A batch padded with permutations of the zero state ([`Trace::build_padded`]) keeps the blocks
/// that hold a live instance and, after them, one block of 64 pads: every later block is that one
/// ([`Trace::layers_of`]), so the layer kernels visit the live blocks and weigh the pad block once
/// by the sum of `eq` over the pads ([`Trace::live_blocks`]).
pub(crate) struct Trace {
    pub rounds: usize,
    pub total_halves: usize,
    pub layers: Buf<Block>,
    pub on_device: bool,
    /// Round `l`'s constant at `rcs[l - 1]`, for [`Trace::state`]; empty for a segmented trace.
    pub rcs: Vec<u64>,
    /// Blocks kept one by one; blocks from here on are the pad block kept after them.
    pub stored: usize,
}

impl Trace {
    /// The 64-instance blocks of the batch, the pad blocks included.
    pub(crate) fn blocks(&self) -> usize {
        self.total_halves.div_ceil(64)
    }

    /// The blocks before the first block of pads only: every block from here on is the same.
    pub(crate) fn live_blocks(&self) -> usize {
        self.stored
    }

    /// Every layer kept of block `b` (the pad block's for `b >= stored`).
    pub(crate) fn layers_of(&self, b: usize) -> &[Block] {
        let stride = self.rounds + 2;
        let b = b.min(self.stored);
        &self.layers[b * stride..(b + 1) * stride]
    }

    #[cfg(test)]
    fn layers_of_mut(&mut self, b: usize) -> &mut [Block] {
        assert!(b < self.stored, "a pad block is shared");
        let stride = self.rounds + 2;
        &mut self.layers[b * stride..(b + 1) * stride]
    }

    /// Boundary layer `layer` (`0`, the input, or `rounds`, the output) of block `b` of a host trace.
    pub(crate) fn block(&self, b: usize, layer: usize) -> &Block {
        assert!(!self.on_device, "a device trace keeps no layers on the host");
        match layer {
            0 => &self.layers_of(b)[0],
            l if l == self.rounds => &self.layers_of(b)[self.rounds + 1],
            _ => panic!("the trace keeps the boundary layers and the states before chi"),
        }
    }

    /// Layer `layer` (`0..=rounds`) of block `b`: the boundary layers as kept, the others as `chi`
    /// of the kept state before it (a trace built by [`Trace::build`] for a variant without
    /// segments).
    pub(crate) fn state(&self, b: usize, layer: usize) -> std::borrow::Cow<'_, Block> {
        if layer == 0 || layer == self.rounds {
            return std::borrow::Cow::Borrowed(self.block(b, layer));
        }
        assert!(!self.rcs.is_empty(), "the intermediate layers of a segmented trace are not kept");
        let take = (self.total_halves - 64 * b).min(64);
        let active = u64::MAX >> (64 - take);
        std::borrow::Cow::Owned(chi_iota(self.pre_chi(b, layer), self.rcs[layer - 1], active))
    }

    /// The three `chi` operands of round `round` of block `b`: `u` and its `x + 1`, `x + 2`
    /// neighbours ([`bitsliced::chi_inputs`] of the layer before).
    pub(crate) fn chi_inputs(&self, b: usize, round: usize) -> (Block, Block, Block) {
        let (u, m) = (self.pre_chi(b, round), bitsliced::maps());
        let mut w1 = [0u64; STATE_BITS];
        let mut w2 = [0u64; STATE_BITS];
        for j in 0..STATE_BITS {
            w1[j] = u[m.next1[j] as usize];
            w2[j] = u[m.next2[j] as usize];
        }
        (*u, w1, w2)
    }

    /// The state before `chi` of round `round` (`1..=rounds`) of block `b`: `u = L(A_(round-1))`.
    #[inline]
    pub(crate) fn pre_chi(&self, b: usize, round: usize) -> &Block {
        debug_assert!(!self.on_device && (1..=self.rounds).contains(&round));
        &self.layers_of(b)[round]
    }

    /// [`Trace::build`], on the attached [`crate::accel::KeccakGkrAccelerator`] when it takes the
    /// batch: the device keeps every layer and returns the outputs.
    #[allow(clippy::type_complexity)]
    pub(crate) fn build_proving(
        variant: Variant,
        inputs: &[State],
    ) -> (Self, Vec<State>, Vec<State>, Option<Box<dyn crate::accel::DeviceTrace>>) {
        Self::build_proving_padded(variant, inputs, inputs.len())
    }

    /// [`Trace::build_proving`] of `inputs` followed by permutations of the zero state up to
    /// `total` (a power of two) instances, for the variants without segments: the outputs are
    /// `inputs`' alone. A device trace keeps every instance.
    #[allow(clippy::type_complexity)]
    pub(crate) fn build_proving_padded(
        variant: Variant,
        inputs: &[State],
        total: usize,
    ) -> (Self, Vec<State>, Vec<State>, Option<Box<dyn crate::accel::DeviceTrace>>) {
        let Some(accel) = crate::accel::active_for(variant, total) else {
            let (trace, outputs, midpoints) =
                if total == inputs.len() { Self::build(variant, inputs) } else { Self::build_padded(variant, inputs, total) };
            return (trace, outputs, midpoints, None);
        };
        let mut padded = inputs.to_vec();
        padded.resize(total, [0u64; 25]);
        let device = accel.trace(variant, &padded);
        let mut outputs = device.outputs();
        assert_eq!(outputs.len(), total, "the device returns one final state per permutation");
        outputs.truncate(inputs.len());
        let trace = Trace {
            rounds: variant.gkr_rounds(),
            total_halves: total,
            layers: Buf::empty(),
            on_device: true,
            rcs: Vec::new(),
            stored: total.div_ceil(64),
        };
        (trace, outputs, Vec::new(), Some(device))
    }

    /// The trace of `inputs` followed by permutations of the zero state up to `total` (a power of
    /// two) instances, for a variant without segments: the blocks holding an input, then one block
    /// of pads standing for every later block. Returns the outputs of `inputs`.
    pub(crate) fn build_padded(variant: Variant, inputs: &[State], total: usize) -> (Self, Vec<State>, Vec<State>) {
        assert!(!variant.mixed(), "pads of a segmented trace are not a suffix");
        let count = inputs.len();
        assert!(count <= total && total.is_power_of_two());
        let rounds = variant.gkr_rounds();
        let blocks = total.div_ceil(64);
        let stored = count.div_ceil(64);
        let active_mask = if total >= 64 { u64::MAX } else { (1u64 << total) - 1 };
        let kept = if stored < blocks { stored + 1 } else { stored };
        let layers = layers_by_block(kept, rounds, |blk_idx, out| {
            let start = (blk_idx * 64).min(count);
            let end = (blk_idx * 64 + 64).min(count);
            rounds_into(bitsliced::pack(&inputs[start..end]), out, |l, u| chi_iota(u, RC[variant.rc_index(l)], active_mask))
        });
        let rcs = (1..=rounds).map(|l| RC[variant.rc_index(l)]).collect();
        let trace = Trace { rounds, total_halves: total, layers, on_device: false, rcs, stored };
        let mut outputs = Vec::with_capacity(count);
        for blk_idx in 0..stored {
            let take = (count - blk_idx * 64).min(64);
            outputs.extend(bitsliced::unpack(&trace.layers_of(blk_idx)[rounds + 1], take));
        }
        (trace, outputs, Vec::new())
    }

    /// The output of a pad instance (the permutation of the zero state), when the batch has one past
    /// `count` instances.
    pub(crate) fn pad_output(&self, count: usize) -> Option<State> {
        if count >= self.total_halves || self.on_device {
            return None;
        }
        let last = self.total_halves - 1;
        let out = bitsliced::unpack(&self.layers_of(last / 64)[self.rounds + 1], last % 64 + 1);
        Some(out[last % 64])
    }

    pub(crate) fn build(variant: Variant, inputs: &[State]) -> (Self, Vec<State>, Vec<State>) {
        let count = inputs.len();
        assert!(count.is_power_of_two());
        match variant {
            Variant::TurboShake12 | Variant::Keccak24 => Self::build_padded(variant, inputs, count),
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
                for blk in 0..trace.blocks() {
                    let layers = trace.layers_of(blk);
                    let start = blk * 64;
                    let end = (start + 64).min(2 * count);
                    if end > count {
                        outputs.extend(bitsliced::unpack(&layers[13], end - start).into_iter().skip(count.saturating_sub(start)));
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
        let layers = layers_by_block(total_halves.div_ceil(64), rounds, |blk_idx, out| {
            let start = blk_idx * 64;
            let end = (start + 64).min(total_halves);
            let active = u64::MAX >> (64 - (end - start));
            rounds_into(bitsliced::pack(&all_in[start..end]), out, |l, u| {
                let mut out = chi_iota(u, 0, active);
                for seg in start / count..=(end - 1) / count {
                    let lo = (seg * count).max(start) - start;
                    let hi = ((seg + 1) * count).min(end) - start;
                    let mask = (u64::MAX << lo) & (u64::MAX >> (64 - hi));
                    let mut rc = RC[seg * rounds + l - 1];
                    while rc != 0 {
                        out[rc.trailing_zeros() as usize] ^= mask;
                        rc &= rc - 1;
                    }
                }
                out
            })
        });
        Trace { rounds, total_halves, layers, on_device: false, rcs: Vec::new(), stored: total_halves.div_ceil(64) }
    }

    #[cfg(test)]
    /// Flip bit `j` of instance `half` in what the trace keeps of layer `layer`: the input, the
    /// output, or for a layer between them the state before `chi` of the next round (`L` of it).
    pub(crate) fn flip_bit(&mut self, half: usize, layer: usize, j: usize) {
        assert!(j < STATE_BITS);
        let entry = if layer == 0 { 0 } else { layer + 1 };
        self.layers_of_mut(half / 64)[entry][j] ^= 1u64 << (half % 64);
    }

    /// Replace layer `layer` of block `b` by `a` and every layer after it by the honest rounds on it.
    #[cfg(test)]
    pub(crate) fn rerun_from(&mut self, b: usize, layer: usize, a: Block, rc: impl Fn(usize) -> u64, mask: u64) {
        let mut a = a;
        let rounds = self.rounds;
        let layers = self.layers_of_mut(b);
        if layer == 0 {
            layers[0] = a;
        }
        for l in layer + 1..=rounds {
            layers[l] = bitsliced::linear(&a);
            a = chi_iota(&layers[l], rc(l), mask);
        }
        layers[rounds + 1] = a;
    }
}

/// The layers of `blocks` blocks, `rounds + 2` a block, written by `fill(block, its layers)` on
/// the workers, into one pooled buffer.
fn layers_by_block(blocks: usize, rounds: usize, fill: impl Fn(usize, &mut [Block]) + Sync) -> Buf<Block> {
    let stride = rounds + 2;
    // SAFETY: the chunks below tile the buffer by whole blocks and `fill` writes every layer of
    // each ([`rounds_into`]); `Block` is plain words.
    let mut layers = unsafe { dsig_field::arena::uninit::<Block>(blocks * stride) };
    par::for_each_aligned_chunk_mut(&mut layers, stride, 4, |off, chunk| {
        for (i, out) in chunk.chunks_exact_mut(stride).enumerate() {
            fill(off / stride + i, out);
        }
    });
    layers
}

/// The trace layers of one block from its input `a0` into `out`: `[A_0, u_1, .., u_rounds,
/// A_rounds]` (`rounds = out.len() - 2`), with `A_l = next(l, u_l)` (`chi` and the round's
/// constants).
fn rounds_into(a0: Block, out: &mut [Block], next: impl Fn(usize, &Block) -> Block) {
    let rounds = out.len() - 2;
    let mut a = a0;
    out[0] = a0;
    for l in 1..=rounds {
        out[l] = bitsliced::linear(&a);
        a = next(l, &out[l]);
    }
    out[rounds + 1] = a;
}

/// `chi(u)` on the instances of `active` (others zero), then `rc` added to them.
fn chi_iota(u: &Block, rc: u64, active: u64) -> Block {
    let mut out = [0u64; STATE_BITS];
    for y in 0..5 {
        let (row, o) = (&u[320 * y..320 * (y + 1)], &mut out[320 * y..320 * (y + 1)]);
        for z in 0..64 {
            let b: [u64; 5] = core::array::from_fn(|x| row[64 * x + z]);
            for x in 0..5 {
                o[64 * x + z] = (b[x] ^ (!b[(x + 1) % 5] & b[(x + 2) % 5])) & active;
            }
        }
    }
    let mut v = rc;
    while v != 0 {
        out[v.trailing_zeros() as usize] ^= active;
        v &= v - 1;
    }
    out
}
