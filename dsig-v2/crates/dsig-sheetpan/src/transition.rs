//! Recursive proofs for registered word relations. A transition is a flat
//! WordSystem plus a choice of four input and four output words. All other
//! words are existential advice. Sheetpan's proof is transparent.
//!
//! The caller fixes the relation, ports, and number of transitions in a
//! block before verification. All three determine the recursive key. The
//! physical batch has 4096 words, trading SIMD width for larger circuits.

use crate::circuit::{StepError, StepVk, synthesize_application};
use crate::step::{SheetpanStepProof, prove_sheetpan_step_from_witness, verify_sheetpan_step};
use crate::stmt::{BATCH_LANE_WORDS, BATCH_LANES, StepStmt, state_to_words, words_to_state};
use crate::structured::LinkRangeRule;
use dsig_field::keccak::Digest;
use dsig_slab::SegId;
use dsig_slab::word_ops::{WordCircuitBundle, WordLin, WordSystem};

pub type State = [u64; 4];
pub type Lane = [u64; BATCH_LANE_WORDS];
const BATCH_WORDS: usize = BATCH_LANE_WORDS * BATCH_LANES;

/// Used and available slots measured after compiling the parent verifier.
/// A full bank can spill into another bank, so these are diagnostics;
/// registration itself is the capacity test.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capacity {
    pub used: usize,
    pub available: usize,
}

/// The geometry and verifier cost of one registered transition key.
/// All dimensions are physical. Only the first `ports().lanes` state edges
/// count toward the public step count.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransitionCapacity {
    pub words_per_lane: usize,
    pub rows_per_lane: usize,
    pub physical_lanes: usize,
    pub link_ranges: Capacity,
    pub link_triples: Capacity,
    pub mul2: Capacity,
    pub dot2: Capacity,
    pub dot2_pair: Capacity,
    pub eq2: Capacity,
    pub xor7: Capacity,
    pub fma2: Capacity,
    pub constants: Capacity,
    pub assertions: Capacity,
}

/// A TurboSHAKE12 sponge in each application lane: the words at `output`
/// are the first words squeezed after absorbing the words at `input`
/// (`Dsig.Sheetpan.WorkSound.sponge`): Keccak-p[1600,12], a rate of
/// seventeen words, the domain byte `0x1f` right after the input words,
/// the final bit in word 16 of the last block, [`HashPort::blocks`]
/// blocks, at most seventeen output words. A transition lane's ports
/// (`Transition::with_hashes`) have eight input and four output words.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HashPort {
    pub input: Vec<usize>,
    pub output: Vec<usize>,
}

impl HashPort {
    /// Keccak blocks: the input words and the domain byte after them.
    pub fn blocks(&self) -> usize {
        self.input.len() / 17 + 1
    }

    /// Rate words of one block of eight message words.
    pub(crate) fn padded(message: [u64; 8]) -> [u64; 25] {
        let mut state = [0; 25];
        state[..8].copy_from_slice(&message);
        state[8] = 0x1f;
        state[16] = 1 << 63;
        state
    }

    /// Each block's permutation input and output, absorbing the lane's
    /// input words.
    pub(crate) fn sponge(&self, lane: &[u64]) -> Vec<([u64; 25], [u64; 25])> {
        let n = self.input.len();
        let blocks = self.blocks();
        let mut state = [0u64; 25];
        let mut out = Vec::with_capacity(blocks);
        for t in 0..blocks {
            for i in 0..17 {
                let g = 17 * t + i;
                state[i] ^= if g < n { lane[self.input[g]] } else { 0 }
                    ^ if g == n { 0x1f } else { 0 }
                    ^ if t + 1 == blocks && i == 16 { 1 << 63 } else { 0 };
            }
            let input = state;
            dsig_field::keccak::keccak_p(&mut state, 12);
            out.push((input, state));
        }
        out
    }

    /// The words the sponge outputs.
    pub(crate) fn digest(&self, lane: &[u64]) -> Vec<u64> {
        let (_, last) = *self.sponge(lane).last().expect("a sponge has a block");
        last[..self.output.len()].to_vec()
    }

    /// The one block of a transition lane's port.
    pub(crate) fn permutation(&self, lane: &[u64]) -> ([u64; 25], [u64; 25]) {
        self.sponge(lane)[0]
    }
}

/// State wires can overlap, for example to carry a read-only parameter.
#[derive(Clone, Copy, Debug)]
pub struct TransitionPorts {
    pub input: [usize; 4],
    pub output: [usize; 4],
    pub lanes: usize,
}

impl TransitionPorts {
    pub(crate) fn link(
        &self,
        links: &mut Vec<LinkRangeRule>,
        batch: SegId,
        words: SegId,
        word_vars: usize,
        prior: usize,
        current: usize,
    ) {
        links.push(LinkRangeRule {
            src_seg: words,
            src_word_base: prior,
            src_stride_log: 0,
            dst_seg: batch,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: self.input.into_iter().enumerate().collect(),
        });
        if self.lanes > 1 {
            links.push(LinkRangeRule {
                src_seg: batch,
                src_word_base: 0,
                src_stride_log: word_vars,
                dst_seg: batch,
                dst_word_base: 1 << word_vars,
                dst_stride_log: word_vars,
                count: self.lanes - 1,
                word_pairs: self.output.into_iter().zip(self.input).collect(),
            });
        }
        links.push(LinkRangeRule {
            src_seg: batch,
            src_word_base: (self.lanes - 1) << word_vars,
            src_stride_log: 0,
            dst_seg: words,
            dst_word_base: current,
            dst_stride_log: 0,
            count: 1,
            word_pairs: self.output.into_iter().zip(0..4).collect(),
        });
    }
}

/// Locally compiled verifier. Keep the raw StepVk internal: receipt-chain
/// APIs have a different interpretation of the same physical table.
pub struct Transition {
    vk: StepVk,
    ports: TransitionPorts,
}

/// A successfully verified predecessor. Only the canonical proof bytes
/// need to be retained by a successor.
pub struct VerifiedTransition {
    proof: SheetpanStepProof,
    steps: u64,
}

impl VerifiedTransition {
    pub fn state(&self) -> State {
        state_to_words(&self.proof.stmt.current_state)
    }

    pub fn steps(&self) -> u64 {
        self.steps
    }
}

impl Transition {
    /// Use the circuit's declared four-word input and output ranges.
    /// WordAnd rows support shifted XORs and ANDs. Integer-multiply
    /// rows require a separate lowering and are rejected here.
    pub fn from_lean_wprg(bytes: &[u8], lanes: usize) -> Result<Self, StepError> {
        let bundle =
            WordCircuitBundle::from_lean_wprg_bytes(bytes).map_err(|_| StepError::Codec)?;
        Self::from_bundle(bundle, lanes)
    }

    /// Register the same decoded circuit used by a native witness evaluator.
    pub fn from_bundle(bundle: WordCircuitBundle, lanes: usize) -> Result<Self, StepError> {
        bundle.validate().map_err(|_| StepError::Codec)?;
        if bundle.input_words != 4 || bundle.output_words != 4 || !bundle.mul_rows.is_empty() {
            return Err(StepError::BadStatement(
                "expected four-word WordAnd transition",
            ));
        }
        Self::new(
            bundle.and_system,
            TransitionPorts {
                input: [0, 1, 2, 3],
                output: core::array::from_fn(|i| bundle.output_offset + i),
                lanes,
            },
        )
    }

    pub fn ports(&self) -> TransitionPorts {
        self.ports
    }

    /// Compile a locally registered, flat WPRG. Smaller programs receive
    /// zero rows and unused words to preserve the parent's sumcheck shape.
    pub fn new(system: WordSystem, ports: TransitionPorts) -> Result<Self, StepError> {
        Self::with_hashes(system, ports, &[])
    }

    /// Register constrained one-block hashes. Applications reuse the
    /// receipt slots of the existing recursive Keccak proof. No new
    /// coprocessor, public input or variable-length verifier schedule.
    pub fn with_hashes(
        mut system: WordSystem,
        ports: TransitionPorts,
        hashes: &[HashPort],
    ) -> Result<Self, StepError> {
        if hashes.len().saturating_mul(ports.lanes) > crate::circuit_layout::RECEIPT_PERMS
            || hashes.iter().any(|h| {
                h.input.len() != 8
                    || h.output.len() != 4
                    || h.input.iter().chain(&h.output).any(|&i| i >= system.word_count)
            })
        {
            return Err(StepError::BadStatement(
                "invalid application hash placement",
            ));
        }
        if !(1..=BATCH_WORDS).contains(&system.word_count)
            || !system.blocks.is_empty()
            || !(1..=BATCH_WORDS / 2).contains(&system.flat_num_rows())
            || ports
                .input
                .iter()
                .chain(&ports.output)
                .any(|&i| i >= system.word_count)
            || system.validate().is_err()
        {
            return Err(StepError::BadStatement(
                "invalid transition dimensions, ports or gates",
            ));
        }
        let width = BATCH_LANE_WORDS
            .max(system.word_count)
            .max(2 * system.num_rows())
            .next_power_of_two();
        if !(1..=BATCH_WORDS / width).contains(&ports.lanes) {
            return Err(StepError::BadStatement(
                "too many lanes for transition width",
            ));
        }
        system.word_count = width;
        while system.num_rows() < width / 2 {
            system.push_lin(&WordLin::zero(), &WordLin::zero(), &WordLin::zero());
        }
        let vk = StepVk::build_application(Some((system, &ports, hashes)))?;
        Ok(Self { vk, ports })
    }

    /// Padded witness width. Each doubling trades one SIMD lane bit for
    /// one additional row bit and one additional word bit.
    pub fn lane_words(&self) -> usize {
        self.vk.batch_sys.word_count
    }

    /// Read compiler counts without exposing a receipt-chain verification key.
    pub fn capacity(&self) -> TransitionCapacity {
        let program = &self.vk.vm_program;
        let banks = &program.geom;
        let links = &self.vk.spec;
        let max_rules = 1 << links.link_dims().0;
        fn count<T>(ops: &[Vec<T>], banks: &[crate::vm::VmLaneBank], per_lane: usize) -> Capacity {
            Capacity {
                used: ops.iter().map(Vec::len).sum(),
                available: banks.iter().map(|b| b.num_lanes * per_lane).sum(),
            }
        }
        TransitionCapacity {
            words_per_lane: self.lane_words(),
            rows_per_lane: self.vk.batch_sys.num_rows(),
            physical_lanes: BATCH_WORDS / self.lane_words(),
            link_ranges: Capacity {
                used: links.link_ranges.len(),
                available: max_rules,
            },
            link_triples: Capacity {
                used: links.link_triples.len(),
                available: max_rules,
            },
            mul2: count(&program.mul2_ops, &banks.mul2_banks, 2),
            dot2: count(&program.dot2_ops, &banks.dot2_banks, 1),
            dot2_pair: count(&program.dot2_pair_ops, &banks.dot2_pair_banks, 1),
            eq2: count(&program.eq2_ops, &banks.eq2_banks, 1),
            xor7: count(&program.xor7_ops, &banks.xor7_banks, 1),
            fma2: count(&program.fma2_ops, &banks.fma2_banks, 2),
            constants: Capacity {
                used: program.const_pool.len(),
                available: banks.max_consts(),
            },
            assertions: Capacity {
                used: program.assert_addrs.len(),
                available: banks.max_asserts(),
            },
        }
    }

    pub fn key_digest(&self) -> Digest {
        self.vk.step_vk_digest
    }

    fn statement(&self, initial: State, steps: u64, current: State) -> Result<StepStmt, StepError> {
        let lanes = self.ports.lanes as u64;
        if steps == 0 || !steps.is_multiple_of(lanes) {
            return Err(StepError::BadStatement(
                "expected a positive whole number of blocks",
            ));
        }
        let blocks = steps / lanes;
        // STEP_STMT carries 64 units per 4096-word block for every key.
        // The logical count always uses the registered active lane count.
        let total_txs = blocks
            .checked_mul(BATCH_LANES as u64)
            .ok_or(StepError::BadStatement("physical slot count overflow"))?;
        Ok(StepStmt {
            step_vk_digest: self.key_digest(),
            genesis_state: words_to_state(&initial),
            current_state: words_to_state(&current),
            height: blocks - 1,
            total_txs,
        })
    }

    /// Every public input comes from the caller. The proof includes both
    /// Merkle canopies, so the same bytes support verification and append.
    pub fn verify(
        &self,
        bytes: &[u8],
        initial: State,
        steps: u64,
        expected: State,
    ) -> Result<VerifiedTransition, StepError> {
        let proof = Self::decode(bytes)?;
        if proof.stmt != self.statement(initial, steps, expected)? {
            return Err(StepError::BadStatement(
                "transition scope, count or state mismatch",
            ));
        }
        verify_sheetpan_step(&self.vk, &proof)?;
        Ok(VerifiedTransition { proof, steps })
    }

    // Framing only. A decoded witness does not constitute acceptance.
    fn decode(bytes: &[u8]) -> Result<SheetpanStepProof, StepError> {
        let proof = SheetpanStepProof::from_bytes(bytes).ok_or(StepError::Codec)?;
        if proof.to_bytes() != bytes {
            return Err(StepError::Codec);
        }
        Ok(proof)
    }

    /// Upper bound including both extension canopies. The fixed transcript
    /// skeleton comes from the same schedule compiled into the parent. Each
    /// stage has at most Q complete fibers and one sibling per level per
    /// query. Merging paths and eliding folded symbols can only save bytes.
    pub fn receipt_bound(&self) -> usize {
        let p = &self.vk.pcs_params;
        self.fixed_receipt_bytes()
            + p.queries
                * p.fold_schedule
                    .iter()
                    .zip(p.stage_leaf_bits())
                    .enumerate()
                    .map(|(i, (&fold, height))| {
                        (1usize << fold)
                            * if i == 0 {
                                8
                            } else {
                                dsig_binfield::BIN_EXT_BYTES
                            }
                            + height * dsig_binfield::BIN_DIGEST_BYTES
                    })
                    .sum::<usize>()
    }

    /// Opt-in receipt ceiling for merged openings, including the same
    /// two external canopies as [`Self::receipt_bound`]. No framing prefix.
    pub fn tight_receipt_bound(&self) -> Result<usize, StepError> {
        let payload = self.vk.pcs_params.merged_payload_bound().map_err(|_| StepError::Codec)?;
        self.fixed_receipt_bytes().checked_add(payload).ok_or(StepError::Codec)
    }

    fn fixed_receipt_bytes(&self) -> usize {
        let parent = crate::circuit_layout::genesis_dummy_for_batch(
            self.key_digest(),
            self.vk.slots.batch_tau_l.len(),
        );
        let mut skeleton = SheetpanStepProof {
            stmt: parent.stmt,
            opening: parent.opening,
            batch: parent.batch,
            keccak: parent.keccak,
            canopy: parent.canopy,
            unified: parent.unified,
            canopies: parent.canopies,
        };
        for o in &mut skeleton.opening.pcs.openings {
            o.base_fibers.clear();
            o.ext_fibers.clear();
            o.siblings.clear();
        }
        skeleton.to_bytes().len()
    }

    /// Check a concrete application block locally, including every link.
    /// Useful for a node choosing a branch when several successors satisfy
    /// the registered relation.
    pub fn check_block<W: AsRef<[u64]>>(
        &self,
        start: State,
        lanes: &[W],
    ) -> Result<State, StepError> {
        if lanes.len() != self.ports.lanes {
            return Err(StepError::BadStatement("wrong transition batch size"));
        }
        let mut current = start;
        for row in lanes {
            let lane = row.as_ref();
            if lane.len() != self.lane_words() {
                return Err(StepError::BadStatement("incorrect padded lane width"));
            }
            if self.ports.input.map(|i| lane[i]) != current || !self.vk.batch_sys.eval_check(lane) {
                return Err(StepError::BadStatement(
                    "unsatisfied transition or discontinuous state",
                ));
            }
            for h in &self.vk.application_hashes {
                if h.digest(lane).iter().ne(h.output.iter().map(|&i| &lane[i])) {
                    return Err(StepError::BadStatement("incorrect application hash"));
                }
            }
            current = self.ports.output.map(|i| lane[i]);
        }
        Ok(current)
    }

    /// Extend from genesis or a checked prefix, with one 64-word witness
    /// per application of the registered program.
    pub fn append(
        &self,
        initial: State,
        prior: Option<&VerifiedTransition>,
        lanes: &[Lane],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        self.append_wide(initial, prior, lanes, seed)
    }

    /// Extend using full-width witnesses. Each row must contain exactly
    /// [`Self::lane_words`] words, including any unused padding.
    pub fn append_wide<W: AsRef<[u64]>>(
        &self,
        initial: State,
        prior: Option<&VerifiedTransition>,
        lanes: &[W],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let (prev, count) = prior.map_or((initial, 0), |p| (p.state(), p.steps()));
        if let Some(p) = prior {
            if p.proof.stmt != self.statement(initial, count, prev)? {
                return Err(StepError::BadParent("wrong predecessor key or genesis"));
            }
        }
        self.check_block(prev, lanes)?;
        self.prove_block(initial, prev, count, prior.map(|p| &p.proof), lanes, seed)
    }

    /// Extend a canonical receipt as a witness. Decoding never admits the
    /// predecessor. The recursive circuit replays it, and the recipient
    /// must verify the resulting proof before using the new state.
    pub fn append_receipt<W: AsRef<[u64]>>(
        &self,
        initial: State,
        prior: Option<(&[u8], u64, State)>,
        lanes: &[W],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let (parent, prev, count) = match prior {
            Some((bytes, n, prev)) if n > 0 && n.is_multiple_of(self.ports.lanes as u64) => {
                (Some(Self::decode(bytes)?), prev, n)
            }
            Some(_) => return Err(StepError::BadStatement("invalid prior count")),
            None => (None, initial, 0),
        };
        self.prove_block(initial, prev, count, parent.as_ref(), lanes, seed)
    }

    fn prove_block<W: AsRef<[u64]>>(
        &self,
        initial: State,
        prev: State,
        count: u64,
        prior: Option<&SheetpanStepProof>,
        lanes: &[W],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        // Shape is needed for safe indexing. Semantic validity, all state
        // links and the previous proof are constraints, not host verdicts.
        if lanes.len() != self.ports.lanes
            || lanes.iter().any(|l| l.as_ref().len() != self.lane_words())
        {
            return Err(StepError::BadStatement("incorrect block shape"));
        }
        let last = lanes[self.ports.lanes - 1].as_ref();
        let current = self.ports.output.map(|i| last[i]);
        let mut batch = vec![0u64; BATCH_WORDS];
        for (dst, lane) in batch.chunks_exact_mut(self.lane_words()).zip(lanes) {
            dst.copy_from_slice(lane.as_ref());
        }
        let steps = count
            .checked_add(lanes.len() as u64)
            .ok_or(StepError::BadStatement("step overflow"))?;
        let stmt = self.statement(initial, steps, current)?;
        // Every SIMD lane must satisfy the relation. Repeat a satisfying
        // witness outside the linked prefix, with no additional state edges.
        for pad in batch.chunks_exact_mut(self.lane_words()).skip(lanes.len()) {
            pad.copy_from_slice(lanes[0].as_ref());
        }
        let parent = prior.map(|p| p.to_parent_input());
        let table = synthesize_application(
            &self.vk,
            &stmt,
            &words_to_state(&prev),
            &batch,
            None,
            parent.as_ref(),
        )?;
        Ok(prove_sheetpan_step_from_witness(&self.vk, &stmt, table, seed)?.to_bytes())
    }
}

pub mod join;
