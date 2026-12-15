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
    pub fn new(mut system: WordSystem, ports: TransitionPorts) -> Result<Self, StepError> {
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
        let vk = StepVk::build_application(Some((system, &ports)))?;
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
        let stmt = self.statement(initial, steps, expected)?;
        let proof = SheetpanStepProof::from_bytes(bytes).ok_or(StepError::Codec)?;
        if proof.stmt != stmt {
            return Err(StepError::BadStatement(
                "transition scope, count or state mismatch",
            ));
        }
        if proof.to_bytes() != bytes {
            return Err(StepError::Codec);
        }
        verify_sheetpan_step(&self.vk, &proof)?;
        Ok(VerifiedTransition { proof, steps })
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
        let (prev, count) = match prior {
            None => (initial, 0),
            Some(p) => {
                if p.proof.stmt != self.statement(initial, p.steps, p.state())? {
                    return Err(StepError::BadParent("wrong predecessor key or genesis"));
                }
                (p.state(), p.steps)
            }
        };
        let current = self.check_block(prev, lanes)?;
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
        let parent = prior.map(|p| p.proof.to_parent_input());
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
