//! Binary `WPRG` 64-bit word bundles (`WordAndCo` + optional `IntMulCo` + `Wiring`) on the
//! hiding zero-knowledge binary slab spine (`run_hidden` + `ZkPcsMode::Uniform`, `ZKU1`).
//!
//! Loads Lean-emitted `WordCompile.WordCircuit` (`WPRG`) artifacts directly, solves witnesses via
//! [`CompiledWordWitness`] (or topological evaluation for interleaved 64x64->128 multiplications),
//! and produces hiding [`WordBundleZkProof`]s whose prover coins mix fresh OS CSPRNG entropy
//! (`crate::fresh_zk_seed`) with `caller_entropy` by default.

pub use dsig_binfield::BinZkProfile;
use dsig_binfield::BinTranscript;
use dsig_field::rng::XofRng;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::intmul::{
    IntMulCo, IntMulInstance, IntMulMode, IntMulProof, mul_u64_to_u128,
};
use dsig_slab::word_ops::{WordAndCo, WordAndProof, WordSystem};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};
use dsig_slab::{Bits, Layout};

use crate::simd_jit::CompiledWordWitness;

const PROTOCOL_WORD_ZK: &[u8] = b"panzk-zkvm/word-bundle/zk/v1";
/// The label under which the hiding word-bundle prover binds its generator to what it proves.
const PROVER_RNG_WORD_ZK: &[u8] = b"panzk-zkvm/word-bundle/zk/prover-rng/v1";
/// Domain label for mixing OS CSPRNG entropy with `caller_entropy` in [`prove_word_bundle_zk`].
const PROVER_RNG_WORD_ZK_FRESH: &[u8] = b"panzk-zkvm/word-bundle/zk/fresh-seed/v1";
const MAX_GP_RETRIES: usize = 16;

/// Errors from parsing, executing, proving, or verifying a binary `WPRG` [`WordBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BundleError {
    Parse(String),
    Artifact(String),
    Statement(String),
    WitnessMismatch(String),
    Prove(String),
    Rejected { coprocessor: String, reason: String },
    Opening(String),
}

/// Bit offset of operand `a` (`0..130`) inside an `IntMul` 1024-bit instance slot.
pub const INTMUL_OFF_A: usize = 0;
/// Bit offset of operand `b` (`0..130`) inside an `IntMul` 1024-bit instance slot.
pub const INTMUL_OFF_B: usize = 130;
/// Bit offset of product `c` (`0..260`) inside an `IntMul` 1024-bit instance slot.
pub const INTMUL_OFF_C: usize = 260;

/// One 64x64->128 unsigned integer multiplication binding inside a [`WordBundle`].
///
/// Enforces `(lo_word as u128) | ((hi_word as u128) << 64) == (a_word as u128) * (b_word as u128)`
/// via [`IntMulCo`] on the hiding slab (`run_hidden`), with upper bits `64..130` of `a, b` and
/// `128..260` of `c` pinned to `0` by [`Wiring`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordMulBinding {
    pub a_word: usize,
    pub b_word: usize,
    pub lo_word: usize,
    pub hi_word: usize,
}

/// Interface and multiplication metadata accompanying a binary `b"WPRG"` [`WordSystem`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleSpec {
    pub name: String,
    pub pub_input_words: Vec<usize>,
    pub sec_input_words: Vec<usize>,
    pub pub_output_words: Vec<usize>,
    pub muls: Vec<WordMulBinding>,
}

/// Public statement for a binary `WPRG` [`WordBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleStatement {
    pub pub_inputs: Vec<u64>,
    pub pub_outputs: Vec<u64>,
}

/// Prover witness for a binary `WPRG` [`WordBundle`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleWitness {
    pub words: Vec<u64>,
    pub muls: Vec<IntMulInstance>,
}

/// Zero-knowledge hiding proof of a [`WordBundle`] over `WordAndCo` (+ optional `IntMulCo`) + `Wiring`
/// via `run_hidden` + `Uniform` (`ZKU1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordBundleZkProof {
    pub opening: ZkUniformOpening,
    pub word: HiddenProof<WordAndProof>,
    pub intmul: Option<HiddenProof<IntMulProof>>,
    pub wiring: HiddenProof<WiringProof>,
}

// Made only by `ZkSlabProver` (`prove_word_bundle_zk*`): its opening and every coprocessor
// proof are the hiding ones.
dsig_slab::impl_hiding_proof!(WordBundleZkProof);

impl WordBundleZkProof {
    /// `(total, [opening, word, intmul, wiring])` in bytes.
    pub fn byte_len(&self) -> (usize, [usize; 4]) {
        let parts = [
            self.opening.byte_len(),
            self.word.inner().byte_len() + self.word.added_bytes(),
            self.intmul.as_ref().map_or(0, |p| p.inner().byte_len() + p.added_bytes()),
            self.wiring.inner().byte_len() + self.wiring.added_bytes(),
        ];
        (parts.iter().sum(), parts)
    }
}

/// A compiled 64-bit word-level program bundle loaded directly from binary `b"WPRG"` bytes.
#[derive(Clone, Debug)]
pub struct WordBundle {
    pub spec: WordBundleSpec,
    pub system: WordSystem,
    /// Optional 1-pass SIMD witness schedule (present when every non-input, non-mul-output word is
    /// straight-line derivable from `WordSystem`).
    jit: Option<CompiledWordWitness>,
}

impl WordBundle {
    /// Load and validate a binary `b"WPRG"` word program together with its [`WordBundleSpec`].
    pub fn from_wprg_bytes(spec: WordBundleSpec, wprg_bytes: &[u8]) -> Result<Self, BundleError> {
        let system = WordSystem::from_bytes(wprg_bytes)
            .map_err(|e| BundleError::Parse(format!("invalid WPRG binary program: {e:?}")))?;
        Self::from_system(spec, system)
    }

    /// Construct a [`WordBundle`] from an already-built [`WordSystem`].
    pub fn from_system(spec: WordBundleSpec, system: WordSystem) -> Result<Self, BundleError> {
        system
            .validate()
            .map_err(|e| BundleError::Artifact(format!("invalid WordSystem: {e:?}")))?;
        let wc = system.word_count;
        if wc == 0 {
            return Err(BundleError::Artifact("WordSystem must have at least 1 word".into()));
        }
        let mut input_seen = std::collections::BTreeSet::new();
        for &w in spec.pub_input_words.iter().chain(&spec.sec_input_words) {
            if w >= wc {
                return Err(BundleError::Artifact(format!("input word {w} >= word_count {wc}")));
            }
            if !input_seen.insert(w) {
                return Err(BundleError::Artifact(format!("duplicate input word {w}")));
            }
        }
        for &w in &spec.pub_output_words {
            if w >= wc {
                return Err(BundleError::Artifact(format!("output word {w} >= word_count {wc}")));
            }
        }
        for (i, m) in spec.muls.iter().enumerate() {
            if m.a_word >= wc || m.b_word >= wc || m.lo_word >= wc || m.hi_word >= wc {
                return Err(BundleError::Artifact(format!("mul binding {i} word index >= word_count {wc}")));
            }
            if m.lo_word == m.hi_word {
                return Err(BundleError::Artifact(format!("mul binding {i} aliases lo_word and hi_word")));
            }
            input_seen.insert(m.lo_word);
            input_seen.insert(m.hi_word);
        }
        let all_base_inputs: Vec<usize> = input_seen.into_iter().collect();
        let jit = CompiledWordWitness::compile(&system, &all_base_inputs).ok();
        Ok(Self { spec, system, jit })
    }

    /// Serialize the underlying [`WordSystem`] into canonical `b"WPRG"` bytes.
    pub fn to_wprg_bytes(&self) -> Vec<u8> {
        self.system.to_bytes()
    }

    /// Access the compiled 1-pass SIMD witness schedule, if available.
    pub fn compiled_witness(&self) -> Option<&CompiledWordWitness> {
        self.jit.as_ref()
    }

    fn intmul_mode(&self) -> Option<IntMulMode> {
        if self.spec.muls.is_empty() {
            return None;
        }
        let log_n = (self.spec.muls.len().next_power_of_two().trailing_zeros() as usize).max(2);
        Some(IntMulMode::General { log_n })
    }

    /// Build the hiding-ZK spine [`Layout`] for this word bundle.
    pub fn zk_layout(&self) -> Result<Layout, BundleError> {
        let mut specs: Vec<(&str, usize)> = vec![("word", self.system.segment_vars())];
        if let Some(mode) = self.intmul_mode() {
            specs.push(("intmul", mode.segment_vars()));
        }
        Layout::new(&specs).map_err(|e| BundleError::Artifact(format!("zk layout: {e:?}")))
    }

    fn check_statement(&self, stmt: &WordBundleStatement) -> Result<(), BundleError> {
        if stmt.pub_inputs.len() != self.spec.pub_input_words.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_inputs, got {}",
                self.spec.pub_input_words.len(),
                stmt.pub_inputs.len()
            )));
        }
        if stmt.pub_outputs.len() != self.spec.pub_output_words.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_outputs, got {}",
                self.spec.pub_output_words.len(),
                stmt.pub_outputs.len()
            )));
        }
        Ok(())
    }

    fn statement_bytes(&self, stmt: &WordBundleStatement) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.spec.name.len() as u64).to_le_bytes());
        out.extend_from_slice(self.spec.name.as_bytes());
        out.extend_from_slice(&(stmt.pub_inputs.len() as u64).to_le_bytes());
        for &v in &stmt.pub_inputs {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&(stmt.pub_outputs.len() as u64).to_le_bytes());
        for &v in &stmt.pub_outputs {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out
    }

    fn build_wiring(&self, layout: &Layout, stmt: &WordBundleStatement) -> Result<Wiring, BundleError> {
        self.check_statement(stmt)?;
        let mut w = Wiring::default();
        let word_pos = |word_idx: usize, bit_idx: usize| -> usize {
            let co = WordAndCo::new(layout, "word", &self.system).expect("word seg");
            co.bit_position(layout, word_idx, bit_idx)
        };
        for (&w_idx, &val) in self.spec.pub_input_words.iter().zip(&stmt.pub_inputs) {
            w.fix_word(word_pos(w_idx, 0), val, 64);
        }
        for (&w_idx, &val) in self.spec.pub_output_words.iter().zip(&stmt.pub_outputs) {
            w.fix_word(word_pos(w_idx, 0), val, 64);
        }
        if let Some(mode) = self.intmul_mode() {
            let mul_pos = |slot: usize, off: usize, bit: usize| -> usize {
                let co = IntMulCo::new(layout, "intmul", mode).expect("intmul seg");
                co.bit_position(layout, slot, off, bit)
            };
            for (slot, m) in self.spec.muls.iter().enumerate() {
                w.equal_run(word_pos(m.a_word, 0), mul_pos(slot, INTMUL_OFF_A, 0), 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_A, 64), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_A, 128), 0, 2);

                w.equal_run(word_pos(m.b_word, 0), mul_pos(slot, INTMUL_OFF_B, 0), 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_B, 64), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_B, 128), 0, 2);

                w.equal_run(word_pos(m.lo_word, 0), mul_pos(slot, INTMUL_OFF_C, 0), 64);
                w.equal_run(word_pos(m.hi_word, 0), mul_pos(slot, INTMUL_OFF_C, 64), 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_C, 128), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_C, 192), 0, 64);
                w.fix_word(mul_pos(slot, INTMUL_OFF_C, 256), 0, 4);
            }
        }
        Ok(w)
    }

    /// Evaluate the word bundle forward on `(pub_inputs, sec_inputs)` to compute the full
    /// [`WordBundleWitness`] and public output words, handling interleaved `WordSystem` rows
    /// and 64x64->128 [`WordMulBinding`] multiplications in topological order.
    pub fn evaluate(
        &self,
        pub_inputs: &[u64],
        sec_inputs: &[u64],
    ) -> Result<(WordBundleWitness, Vec<u64>), BundleError> {
        if pub_inputs.len() != self.spec.pub_input_words.len() {
            return Err(BundleError::Statement(format!(
                "expected {} pub_inputs, got {}",
                self.spec.pub_input_words.len(),
                pub_inputs.len()
            )));
        }
        if sec_inputs.len() != self.spec.sec_input_words.len() {
            return Err(BundleError::WitnessMismatch(format!(
                "expected {} sec_inputs, got {}",
                self.spec.sec_input_words.len(),
                sec_inputs.len()
            )));
        }

        let wc = self.system.word_count;
        let mut words = vec![0u64; wc];

        // Fast path: pure WordSystem with no IntMul bindings uses compiled 1-pass SIMD JIT directly.
        if self.spec.muls.is_empty() {
            if let Some(jit) = &self.jit {
                let mut input_map = vec![0u64; wc];
                for (&w, &v) in self.spec.pub_input_words.iter().zip(pub_inputs) {
                    input_map[w] = v;
                }
                for (&w, &v) in self.spec.sec_input_words.iter().zip(sec_inputs) {
                    input_map[w] = v;
                }
                let ordered_in: Vec<u64> = jit.input_words().iter().map(|&w| input_map[w as usize]).collect();
                jit.eval_1(&ordered_in, &mut words);
                if !self.system.eval_check(&words) {
                    return Err(BundleError::WitnessMismatch("WordSystem constraints failed".into()));
                }
                let outputs = self.spec.pub_output_words.iter().map(|&w| words[w]).collect();
                return Ok((WordBundleWitness { words, muls: Vec::new() }, outputs));
            }
        }

        // General topological evaluation supporting interleaved WordSystem rows + 64x64->128 muls.
        let mut defined = vec![false; wc];
        for (&w, &v) in self.spec.pub_input_words.iter().zip(pub_inputs) {
            words[w] = v;
            defined[w] = true;
        }
        for (&w, &v) in self.spec.sec_input_words.iter().zip(sec_inputs) {
            words[w] = v;
            defined[w] = true;
        }

        let mut mul_done = vec![false; self.spec.muls.len()];
        let mut mul_insts = vec![IntMulInstance::from_u64(0, 0); self.spec.muls.len()];
        let num_rows = self.system.num_rows();
        let mut row_done = vec![false; num_rows];

        loop {
            let mut progress = false;
            // Resolve any ready 64x64->128 multiplications.
            for (idx, m) in self.spec.muls.iter().enumerate() {
                if !mul_done[idx] && defined[m.a_word] && defined[m.b_word] {
                    let a = words[m.a_word];
                    let b = words[m.b_word];
                    let prod = mul_u64_to_u128(a, b);
                    words[m.lo_word] = prod as u64;
                    words[m.hi_word] = (prod >> 64) as u64;
                    defined[m.lo_word] = true;
                    defined[m.hi_word] = true;
                    mul_insts[idx] = IntMulInstance::from_u64(a, b);
                    mul_done[idx] = true;
                    progress = true;
                }
            }
            // Resolve any ready WordSystem rows.
            for r in 0..num_rows {
                if row_done[r] {
                    continue;
                }
                let ta = self.system.row_terms(r, 0);
                let tb = self.system.row_terms(r, 1);
                let tc = self.system.row_terms(r, 2);
                let mut undef: Option<usize> = None;
                let mut multi = false;
                for &t in ta.iter().chain(tb).chain(tc) {
                    let w = t.word_index();
                    if !defined[w] {
                        match undef {
                            None => undef = Some(w),
                            Some(prev) if prev == w => {}
                            Some(_) => {
                                multi = true;
                                break;
                            }
                        }
                    }
                }
                if multi {
                    continue;
                }
                let Some(dst) = undef else {
                    row_done[r] = true;
                    continue;
                };
                // Evaluate directly if straight-line, or slice the single row for upward recurrence.
                let id_packed = dsig_slab::word_ops::ShiftOp::Id.pack();
                let mut dst_in_ab = false;
                for &t in ta.iter().chain(tb) {
                    if t.word_index() == dst {
                        dst_in_ab = true;
                    }
                }
                let mut dst_c_id = 0usize;
                let mut dst_c_other = false;
                for &t in tc {
                    if t.word_index() == dst {
                        if t.op == id_packed {
                            dst_c_id ^= 1;
                        } else {
                            dst_c_other = true;
                        }
                    }
                }
                if dst_c_id != 1 {
                    continue;
                }
                if !dst_in_ab && !dst_c_other {
                    let [ca, cb, cc] = self.system.consts[r];
                    let mut va = ca;
                    for &t in ta {
                        va ^= t.shift_op().apply(words[t.word_index()]);
                    }
                    let mut vb = cb;
                    for &t in tb {
                        vb ^= t.shift_op().apply(words[t.word_index()]);
                    }
                    let mut vc = cc;
                    for &t in tc {
                        if t.word_index() != dst || t.op != id_packed {
                            vc ^= t.shift_op().apply(words[t.word_index()]);
                        }
                    }
                    words[dst] = (va & vb) ^ vc;
                    defined[dst] = true;
                    row_done[r] = true;
                    progress = true;
                } else {
                    // Slice this single row so `CompiledWordWitness` solves Add64/Add32/BitRecur.
                    let single = self.system.slice_single_row(r);
                    let known: Vec<usize> = (0..wc).filter(|&w| w != dst).collect();
                    if let Ok(step_jit) = CompiledWordWitness::compile(&single, &known) {
                        let step_in: Vec<u64> = known.iter().map(|&w| words[w]).collect();
                        let mut tmp = words.clone();
                        step_jit.eval_1(&step_in, &mut tmp);
                        words[dst] = tmp[dst];
                        defined[dst] = true;
                        row_done[r] = true;
                        progress = true;
                    }
                }
            }
            if !progress {
                break;
            }
        }

        if defined.iter().any(|&d| !d) || mul_done.iter().any(|&d| !d) {
            return Err(BundleError::WitnessMismatch("could not resolve all word bundle witness words".into()));
        }
        if !self.system.eval_check(&words) {
            return Err(BundleError::WitnessMismatch("WordSystem constraints failed".into()));
        }
        if mul_insts.iter().any(|m| !m.holds()) {
            return Err(BundleError::WitnessMismatch("IntMul constraint failed".into()));
        }
        let outputs = self.spec.pub_output_words.iter().map(|&w| words[w]).collect();
        Ok((WordBundleWitness { words, muls: mul_insts }, outputs))
    }
}

fn statement_bytes_with_context(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    context: Option<&[u8]>,
) -> Vec<u8> {
    let mut out = bundle.statement_bytes(stmt);
    if let Some(ctx) = context {
        out.extend_from_slice(b"panzk-zkvm/word-bundle/context/v1");
        out.extend_from_slice(&(ctx.len() as u64).to_le_bytes());
        out.extend_from_slice(ctx);
    }
    out
}

/// Prove a binary `WPRG` [`WordBundle`] in zero knowledge (`WordAndCo` + optional `IntMulCo` + `Wiring`
/// via `run_hidden` + `Uniform`), mixing fresh OS CSPRNG entropy with `caller_entropy`.
pub fn prove_word_bundle_zk(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    let seed = crate::fresh_zk_seed(PROVER_RNG_WORD_ZK_FRESH, caller_entropy)
        .map_err(|e| BundleError::Prove(format!("operating-system entropy unavailable: {e}")))?;
    prove_word_bundle_zk_inner(bundle, stmt, wit, None, profile, seed)
}

/// Deterministic test-only twin of [`prove_word_bundle_zk`] keyed solely on `seed`.
pub fn prove_word_bundle_zk_with_fixed_seed_for_testing(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    prove_word_bundle_zk_inner(bundle, stmt, wit, None, profile, seed)
}

/// Prove a binary `WPRG` [`WordBundle`] in zero knowledge while binding caller-supplied public
/// `context` bytes into the Fiat–Shamir transcript before round-0 challenges, mixing fresh OS
/// CSPRNG entropy with `caller_entropy`.
pub fn prove_word_bundle_zk_with_context(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    context: &[u8],
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    let seed = crate::fresh_zk_seed(PROVER_RNG_WORD_ZK_FRESH, caller_entropy)
        .map_err(|e| BundleError::Prove(format!("operating-system entropy unavailable: {e}")))?;
    prove_word_bundle_zk_inner(bundle, stmt, wit, Some(context), profile, seed)
}

/// Deterministic test-only twin of [`prove_word_bundle_zk_with_context`] keyed solely on `seed`.
pub fn prove_word_bundle_zk_with_context_with_fixed_seed_for_testing(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    context: &[u8],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    prove_word_bundle_zk_inner(bundle, stmt, wit, Some(context), profile, seed)
}

/// The hiding word-bundle prover's generator: keyed on `seed`, the statement bytes (with any
/// context) and the witness words and multiplications.
fn word_bundle_zk_rng(stmt_bytes: &[u8], wit: &WordBundleWitness, seed: [u8; 32]) -> XofRng {
    let muls: Vec<u64> = wit.muls.iter().flat_map(|m| m.a.iter().chain(&m.b).chain(&m.c).copied()).collect();
    XofRng::bound(seed, PROVER_RNG_WORD_ZK, &[stmt_bytes], &[&wit.words, &muls])
}

fn prove_word_bundle_zk_inner(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    wit: &WordBundleWitness,
    context: Option<&[u8]>,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<WordBundleZkProof, BundleError> {
    bundle.check_statement(stmt)?;
    if wit.words.len() != bundle.system.word_count || wit.muls.len() != bundle.spec.muls.len() {
        return Err(BundleError::WitnessMismatch("word/mul witness length mismatch".into()));
    }
    let layout = bundle.zk_layout()?;
    let word_co = WordAndCo::new(&layout, "word", &bundle.system)
        .map_err(|e| BundleError::Prove(format!("word co: {e:?}")))?;
    let mul_co = bundle
        .intmul_mode()
        .map(|mode| IntMulCo::new(&layout, "intmul", mode))
        .transpose()
        .map_err(|e| BundleError::Prove(format!("intmul co: {e:?}")))?;
    let wiring = bundle.build_wiring(&layout, stmt)?;

    let stmt_bytes = statement_bytes_with_context(bundle, stmt, context);
    let mut rng = word_bundle_zk_rng(&stmt_bytes, wit, seed);
    let mut data_words = vec![0u64; layout.words()];
    word_co.fill(&layout, &wit.words, &mut data_words);
    if let Some(co) = &mul_co {
        let mut padded = wit.muls.clone();
        padded.resize(co.mode.count(), IntMulInstance::from_u64(0, 0));
        co.fill(&layout, &padded, &mut data_words);
    }
    if !bundle.system.eval_check(&wit.words)
        || wit.muls.iter().any(|m| !m.holds())
        || !wiring.holds(&Bits { layout: &layout, words: &data_words })
    {
        return Err(BundleError::WitnessMismatch("word bundle ZK witness does not satisfy statement".into()));
    }

    let mut shapes = vec![word_co.hidden_shape(&layout).mask_shape()];
    if let Some(co) = &mul_co {
        shapes.push(co.hidden_shape(&layout).mask_shape());
    }
    shapes.push(wiring.hidden_shape(&layout).mask_shape());

    for attempt in 0..MAX_GP_RETRIES {
        let mut t = BinTranscript::new(PROTOCOL_WORD_ZK);
        let mut sp = ZkSlabProver::commit_uniform(
            layout.clone(),
            &data_words,
            &shapes,
            &stmt_bytes,
            profile,
            &mut rng,
            &mut t,
        )
        .map_err(|e| BundleError::Prove(format!("zk commit: {e:?}")))?;
        let word = sp
            .run_hidden(&word_co, &mut rng, &mut t)
            .map_err(|e| BundleError::Prove(format!("word zk: {e:?}")))?;
        let intmul = mul_co
            .as_ref()
            .map(|co| sp.run_hidden(co, &mut rng, &mut t).map_err(|e| BundleError::Prove(format!("intmul zk: {e:?}"))))
            .transpose()?;
        let wiring_proof = sp
            .run_hidden(&wiring, &mut rng, &mut t)
            .map_err(|e| BundleError::Prove(format!("wiring zk: {e:?}")))?;
        match sp.open_uniform(&mut t) {
            Ok(opening) => return Ok(WordBundleZkProof { opening, word, intmul, wiring: wiring_proof }),
            Err(ZkSlabError::GeneralPosition) if attempt + 1 < MAX_GP_RETRIES => continue,
            Err(e) => return Err(BundleError::Prove(format!("zk open: {e:?}"))),
        }
    }
    Err(BundleError::Prove("zk open: Uniform general-position retries exhausted".into()))
}

/// Verify a zero-knowledge [`WordBundleZkProof`] enforcing `profile`.
pub fn verify_word_bundle_zk(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    profile: BinZkProfile,
    proof: &WordBundleZkProof,
) -> Result<(), BundleError> {
    verify_word_bundle_zk_inner(bundle, stmt, None, profile, proof)
}

/// Verify a zero-knowledge [`WordBundleZkProof`] bound to caller-supplied public `context` bytes
/// before round-0 challenges.
pub fn verify_word_bundle_zk_with_context(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    context: &[u8],
    profile: BinZkProfile,
    proof: &WordBundleZkProof,
) -> Result<(), BundleError> {
    verify_word_bundle_zk_inner(bundle, stmt, Some(context), profile, proof)
}

fn verify_word_bundle_zk_inner(
    bundle: &WordBundle,
    stmt: &WordBundleStatement,
    context: Option<&[u8]>,
    profile: BinZkProfile,
    proof: &WordBundleZkProof,
) -> Result<(), BundleError> {
    bundle.check_statement(stmt)?;
    let layout = bundle.zk_layout()?;
    let word_co = WordAndCo::new(&layout, "word", &bundle.system)
        .map_err(|e| BundleError::Artifact(format!("word co: {e:?}")))?;
    let mul_co = bundle
        .intmul_mode()
        .map(|mode| IntMulCo::new(&layout, "intmul", mode))
        .transpose()
        .map_err(|e| BundleError::Artifact(format!("intmul co: {e:?}")))?;
    if mul_co.is_some() != proof.intmul.is_some() {
        return Err(BundleError::Rejected {
            coprocessor: "intmul".into(),
            reason: "presence mismatch".into(),
        });
    }
    let wiring = bundle.build_wiring(&layout, stmt)?;

    let mut shapes = vec![word_co.hidden_shape(&layout).mask_shape()];
    if let Some(co) = &mul_co {
        shapes.push(co.hidden_shape(&layout).mask_shape());
    }
    shapes.push(wiring.hidden_shape(&layout).mask_shape());

    let stmt_bytes = statement_bytes_with_context(bundle, stmt, context);
    let mut t = BinTranscript::new(PROTOCOL_WORD_ZK);
    let mut sv = ZkSlabVerifier::new_uniform(
        layout,
        &shapes,
        &proof.opening,
        &stmt_bytes,
        profile,
        &mut t,
    )
    .map_err(|e| BundleError::Opening(format!("{e:?}")))?;
    sv.run_hidden(&word_co, &proof.word, &mut t).map_err(|e| BundleError::Rejected {
        coprocessor: "word".into(),
        reason: format!("{e:?}"),
    })?;
    if let (Some(co), Some(mp)) = (&mul_co, &proof.intmul) {
        sv.run_hidden(co, mp, &mut t).map_err(|e| BundleError::Rejected {
            coprocessor: "intmul".into(),
            reason: format!("{e:?}"),
        })?;
    }
    sv.run_hidden(&wiring, &proof.wiring, &mut t).map_err(|e| BundleError::Rejected {
        coprocessor: "wiring".into(),
        reason: format!("{e:?}"),
    })?;
    sv.finish_uniform(&proof.opening, &mut t)
        .map_err(|e| BundleError::Opening(format!("{e:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn wprg_word_bundle_zk_intmul_os_entropy_and_tamper_falsifiers() {
        use dsig_slab::word_ops::{ShiftOp, WordLin};

        // Build a 64-bit word circuit with 64x64->128 IntMul + bitwise shift/XOR/AND:
        //   w0 = pub_in a, w1 = sec_in b, w2 = lo(a*b), w3 = hi(a*b),
        //   w4 = (w2 & Rotr64(7)(w3)) ^ (w0 >> 3) ^ 0xCAFE_BABE_1234_5678
        //   pub_out = [w4, w3]
        let mut sys = WordSystem::new(5);
        sys.push_lin(
            &WordLin::word(2),
            &WordLin::shifted(3, ShiftOp::Rotr64(7)),
            &WordLin::word(4)
                .xor_with(&WordLin::shifted(0, ShiftOp::Srl(3)))
                .xor_with(&WordLin::from_const(0xCAFE_BABE_1234_5678)),
        );
        let wprg_bytes = sys.to_bytes();
        assert_eq!(&wprg_bytes[..4], b"WPRG");

        let spec = WordBundleSpec {
            name: "mul_mix_64".into(),
            pub_input_words: vec![0],
            sec_input_words: vec![1],
            pub_output_words: vec![4, 3],
            muls: vec![WordMulBinding { a_word: 0, b_word: 1, lo_word: 2, hi_word: 3 }],
        };
        let bundle = WordBundle::from_wprg_bytes(spec, &wprg_bytes).unwrap();
        assert_eq!(bundle.to_wprg_bytes(), wprg_bytes);

        let a = 0xF123_4567_89AB_CDEFu64;
        let b = 0x9876_5432_10FE_DCBAu64;
        let (wit, outputs) = bundle.evaluate(&[a], &[b]).unwrap();
        let prod = mul_u64_to_u128(a, b);
        assert_eq!(wit.words[2], prod as u64);
        assert_eq!(wit.words[3], (prod >> 64) as u64);
        let expected_w4 = (wit.words[2] & wit.words[3].rotate_right(7)) ^ (a >> 3) ^ 0xCAFE_BABE_1234_5678;
        assert_eq!(outputs, vec![expected_w4, wit.words[3]]);

        let stmt = WordBundleStatement { pub_inputs: vec![a], pub_outputs: outputs.clone() };
        let bad_stmt = WordBundleStatement { pub_inputs: vec![a], pub_outputs: vec![outputs[0] ^ 1, outputs[1]] };

        // 1. Default hiding ZK prover mixes fresh OS CSPRNG entropy across calls.
        let zk_proof_1 = prove_word_bundle_zk(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        let zk_proof_2 = prove_word_bundle_zk(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Everyday80, &zk_proof_1).unwrap();
        verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Everyday80, &zk_proof_2).unwrap();
        assert_ne!(zk_proof_1, zk_proof_2, "OS entropy must randomize hiding proofs even with identical caller seed");
        assert!(verify_word_bundle_zk(&bundle, &bad_stmt, BinZkProfile::Everyday80, &zk_proof_1).is_err());
        assert!(verify_word_bundle_zk(&bundle, &stmt, BinZkProfile::Standard128, &zk_proof_1).is_err());

        // 2. Fixed-seed testing twin is witness-bound and deterministic.
        let (wit_b, out_b) = bundle.evaluate(&[a], &[b ^ 1]).unwrap();
        let stmt_b = WordBundleStatement { pub_inputs: vec![a], pub_outputs: out_b };
        let draws = |st: &WordBundleStatement, w: &WordBundleWitness| {
            let mut r = word_bundle_zk_rng(&statement_bytes_with_context(&bundle, st, None), w, [0x43; 32]);
            (0..8).map(|_| r.next_u64()).collect::<Vec<_>>()
        };
        assert_eq!(draws(&stmt, &wit), draws(&stmt, &wit));
        assert!(draws(&stmt, &wit).iter().zip(draws(&stmt_b, &wit_b)).all(|(x, y)| *x != y), "blinds shared");
        let fixed_1 = prove_word_bundle_zk_with_fixed_seed_for_testing(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        let fixed_2 = prove_word_bundle_zk_with_fixed_seed_for_testing(&bundle, &stmt, &wit, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        assert_eq!(fixed_1, fixed_2, "fixed-seed testing twin must remain deterministic");
    }
}
