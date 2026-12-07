//! Characteristic-2 `RankedFixpoint` (`Reasons` / Defeasible Gelfond–Lifschitz & 3-Valued
//! Van Gelder Well-Founded Datalog) coprocessor on hiding `ZkSlab`
//! (`WordAndZkCo` + `SelfShoutZkCo` + `WiringZk`).
//!
//! Mirrors `Dsig.Certs.RankedReasonsZk` definition-for-definition:
//!
//! 1. **Non-monotonic normal logic programs (`AtomId = u32`):**
//!    Rules `concl :- pos_1, ..., pos_k, not neg_1, ..., not neg_m` (facts are empty-body rules)
//!    supporting defeasible `Bushel` capability authorization (`grant :- delegated, not revoked`).
//! 2. **$O(|R|)$ Characteristic-2 `ZkSlab` Verification:**
//!    * **2-valued Gelfond–Lifschitz stable equilibria (`prove_gl_equilibrium` /
//!      `verify_gl_equilibrium`):** untrusted `Word64` rank witnesses `rank_t` checked via strict
//!      2-`WordAndRow` unsigned `ltu64` (`rank_t(pos) < rank_t(concl)`, zero prime-field `mod p`
//!      wraparound!) + `SelfShoutZkCo` rule-summary arena packing `(concl, valid_support)`.
//!    * **3-valued Van Gelder–Ross–Schlipf well-founded fixpoints (`prove_wfs` / `verify_wfs`):**
//!      untrusted `Word64` rank witnesses `(stage, rank_t, rank_u)` checked via characteristic-2
//!      `ltu64` / `eq64` / `leq64` / `lex_lt64` + universal stage blocker (`WFS-DualRank`) +
//!      `SelfShoutZkCo` rule-summary arena packing `(concl, valid_support_t, valid_support_u)`.
//!    * Blocks self-justifying positive cycles (`p :- p`), refuses self-defeating odd loops
//!      (`p :- not p`) in 2-valued GL while certifying `Undefined` in 3-valued WFS, and refuses
//!      cheating 2-valued choices on even negative cycles (`a :- not b, b :- not a`) in WFS.

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_slab::self_shout::{SelfShoutZkCo, SelfShoutZkProof, ShoutDigitBase};
use dsig_slab::wiring::{Wiring, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordSystem};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::Layout;

const PROTOCOL_GL: &[u8] = b"dsig-certs/ranked-reasons-gl/v1";
const PROTOCOL_WFS: &[u8] = b"dsig-certs/ranked-reasons-wfs/v1";
const DOMAIN_PROGRAM_PIN: u8 = 0x2B;

/// Compact 32-bit atom identifier (`AtomId := UInt32`).
pub type AtomId = u32;

/// Normal logic program rule `concl :- pos_1, ..., pos_k, not neg_1, ..., not neg_m`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NormalRule {
    pub concl: AtomId,
    pub pos: Vec<AtomId>,
    pub neg: Vec<AtomId>,
}

/// Finite non-monotonic normal logic program over atoms `0 .. num_atoms - 1`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NormalProgram {
    pub num_atoms: usize,
    pub rules: Vec<NormalRule>,
}

impl NormalProgram {
    /// Construct a program with unconditional `facts` encoded as empty-body rules.
    pub fn with_facts(num_atoms: usize, facts: &[AtomId], rules: Vec<NormalRule>) -> Self {
        let mut all = Vec::with_capacity(facts.len() + rules.len());
        for &f in facts {
            all.push(NormalRule { concl: f, pos: Vec::new(), neg: Vec::new() });
        }
        all.extend(rules);
        Self { num_atoms, rules: all }
    }

    /// Validate `NormalProgram.wf`: `num_atoms < 2^32` and all atoms lie strictly below `num_atoms`.
    pub fn validate(&self) -> Result<(), ReasonsZkError> {
        if self.num_atoms == 0 || self.num_atoms >= (u32::MAX as usize) {
            return Err(ReasonsZkError::InvalidProgram("num_atoms must lie in 1 .. 2^32 - 1".into()));
        }
        for (i, r) in self.rules.iter().enumerate() {
            if (r.concl as usize) >= self.num_atoms {
                return Err(ReasonsZkError::InvalidProgram(format!("rule {i} head {} out of range", r.concl)));
            }
            for &b in &r.pos {
                if (b as usize) >= self.num_atoms {
                    return Err(ReasonsZkError::InvalidProgram(format!("rule {i} pos {b} out of range")));
                }
            }
            for &d in &r.neg {
                if (d as usize) >= self.num_atoms {
                    return Err(ReasonsZkError::InvalidProgram(format!("rule {i} neg {d} out of range")));
                }
            }
        }
        Ok(())
    }

    /// Canonical 32-byte `TurboShake12` commitment pinning the program syntax.
    pub fn program_pin(&self) -> [u8; 32] {
        let mut buf = Vec::new();
        buf.extend_from_slice(b"REASONS_PROG_V1");
        buf.extend_from_slice(&(self.num_atoms as u64).to_le_bytes());
        buf.extend_from_slice(&(self.rules.len() as u64).to_le_bytes());
        for r in &self.rules {
            buf.extend_from_slice(&r.concl.to_le_bytes());
            buf.extend_from_slice(&(r.pos.len() as u32).to_le_bytes());
            for &b in &r.pos {
                buf.extend_from_slice(&b.to_le_bytes());
            }
            buf.extend_from_slice(&(r.neg.len() as u32).to_le_bytes());
            for &d in &r.neg {
                buf.extend_from_slice(&d.to_le_bytes());
            }
        }
        let mut out = [0u8; 32];
        turboshake256(&buf, DOMAIN_PROGRAM_PIN, &mut out);
        out
    }
}

/// 3-valued Van Gelder well-founded classification of an atom.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
pub enum WfStatus {
    Supported = 2,
    Undefined = 1,
    Unsupported = 0,
}

impl WfStatus {
    #[inline]
    pub const fn from_pair(t: bool, u: bool) -> Option<Self> {
        match (t, u) {
            (true, true) => Some(Self::Supported),
            (false, true) => Some(Self::Undefined),
            (false, false) => Some(Self::Unsupported),
            (true, false) => None,
        }
    }

    #[inline]
    pub const fn to_pair(self) -> (bool, bool) {
        match self {
            Self::Supported => (true, true),
            Self::Undefined => (false, true),
            Self::Unsupported => (false, false),
        }
    }
}

/// Errors returned by witness synthesis, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReasonsZkError {
    InvalidProgram(String),
    NotAnEquilibrium(&'static str),
    ConstraintFailed(usize),
    Layout(String),
    Prove(String),
    Rejected { coprocessor: &'static str, reason: String },
    Opening(String),
}

// ------------------------------------------------------------------------------------------------
// Ground-truth Gelfond–Lifschitz & Van Gelder–Ross–Schlipf solvers and witness synthesizers
// ------------------------------------------------------------------------------------------------

/// Compute `Γ(P, defeat)`: returns `(model, first_stage_rank, support_rule_idx)`.
pub fn compute_gamma(prog: &NormalProgram, defeat: &[bool]) -> (Vec<bool>, Vec<u64>, Vec<usize>) {
    let n = prog.num_atoms;
    let mut cur = vec![false; n];
    let mut rank = vec![0u64; n];
    let mut support = vec![0usize; n];
    for step in 1..=(n as u64 + 1) {
        let mut next = cur.clone();
        let mut changed = false;
        for (r_idx, r) in prog.rules.iter().enumerate() {
            let head = r.concl as usize;
            if next[head] {
                continue;
            }
            let pos_ok = r.pos.iter().all(|&b| cur[b as usize]);
            let neg_ok = r.neg.iter().all(|&d| !defeat[d as usize]);
            if pos_ok && neg_ok {
                next[head] = true;
                rank[head] = step;
                support[head] = r_idx;
                changed = true;
            }
        }
        cur = next;
        if !changed {
            break;
        }
    }
    (cur, rank, support)
}

/// Check declarative 2-valued Gelfond–Lifschitz equilibrium: `M == Γ(P, M)`.
pub fn is_gl_equilibrium(prog: &NormalProgram, model: &[bool]) -> bool {
    if model.len() != prog.num_atoms {
        return false;
    }
    let (g, _, _) = compute_gamma(prog, model);
    g == model
}

/// Untrusted prover witness for a 2-valued Gelfond–Lifschitz equilibrium.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlWitness {
    pub rank_t: Vec<u64>,
    pub support: Vec<usize>,
}

/// Synthesize canonical `(rank_t, support)` for a valid GL stable model `model`.
pub fn synthesize_gl_witness(prog: &NormalProgram, model: &[bool]) -> Result<GlWitness, ReasonsZkError> {
    prog.validate()?;
    if model.len() != prog.num_atoms {
        return Err(ReasonsZkError::NotAnEquilibrium("model length mismatch"));
    }
    let (g, rank_t, support) = compute_gamma(prog, model);
    if g != model {
        return Err(ReasonsZkError::NotAnEquilibrium("candidate model is not a Gelfond-Lifschitz equilibrium"));
    }
    Ok(GlWitness { rank_t, support })
}

/// Untrusted prover witness for a 3-valued Van Gelder well-founded fixpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WfsWitness {
    pub stage: Vec<u64>,
    pub rank_t: Vec<u64>,
    pub rank_u: Vec<u64>,
    pub support_t: Vec<usize>,
    pub support_u: Vec<usize>,
}

/// Compute the exact 3-valued Van Gelder well-founded fixpoint `(t, u, statuses)` and canonical
/// alternating rank witness `(stage, rank_t, rank_u, support_t, support_u)`.
pub fn compute_wfs(prog: &NormalProgram) -> Result<(Vec<bool>, Vec<bool>, Vec<WfStatus>, WfsWitness), ReasonsZkError> {
    prog.validate()?;
    let n = prog.num_atoms;
    let mut rounds: Vec<Vec<bool>> = vec![vec![false; n]];
    let mut gammas: Vec<Vec<bool>> = Vec::new();
    let mut true_stage = vec![0u64; n];
    let mut false_stage = vec![u64::MAX; n];
    let mut rank_t = vec![0u64; n];
    let mut support_t = vec![0usize; n];

    for k in 0..=n {
        let (gk, _, _) = compute_gamma(prog, &rounds[k]);
        for a in 0..n {
            if !gk[a] && false_stage[a] == u64::MAX {
                false_stage[a] = k as u64;
            }
        }
        let (next_t, next_rt, next_st) = compute_gamma(prog, &gk);
        for a in 0..n {
            if next_t[a] && true_stage[a] == 0 {
                true_stage[a] = (k + 1) as u64;
                rank_t[a] = next_rt[a];
                support_t[a] = next_st[a];
            }
        }
        gammas.push(gk);
        let done = next_t == rounds[k];
        rounds.push(next_t);
        if done {
            break;
        }
    }

    let t = rounds.last().unwrap().clone();
    let (u, rank_u, support_u) = compute_gamma(prog, &t);
    let stage: Vec<u64> = (0..n)
        .map(|a| {
            if t[a] {
                true_stage[a]
            } else if !u[a] {
                false_stage[a]
            } else {
                0
            }
        })
        .collect();
    let statuses: Vec<WfStatus> = (0..n)
        .map(|a| WfStatus::from_pair(t[a], u[a]).expect("t <= u in WFS"))
        .collect();

    Ok((t, u, statuses, WfsWitness { stage, rank_t, rank_u, support_t, support_u }))
}

// ------------------------------------------------------------------------------------------------
// Characteristic-2 `WordSystem` constraint builders (zero prime-field wraparound!)
// ------------------------------------------------------------------------------------------------

fn first_failing_row(sys: &WordSystem, words: &[u64]) -> Option<usize> {
    (0..sys.num_rows()).find(|&i| {
        let [a, b, c] = sys.eval_row(i, words);
        (a & b) ^ c != 0
    })
}

fn compute_borrow_word(x: u64, y: u64) -> u64 {
    let mut c = 0u64;
    let mut b = 0u64;
    for i in 0..64 {
        let xi = (x >> i) & 1;
        let yi = (y >> i) & 1;
        b = ((xi ^ yi) & (yi ^ b)) ^ b;
        c |= b << i;
    }
    c
}

fn shift_lin_id(lin: &WordLin, shift: ShiftOp) -> WordLin {
    let mut terms = Vec::with_capacity(lin.terms.len());
    for &(w, op) in &lin.terms {
        debug_assert_eq!(op, ShiftOp::Id);
        terms.push((w, shift));
    }
    WordLin { terms, constant: shift.apply(lin.constant) }
}

#[derive(Clone, Debug)]
enum DeriveOp {
    Const { dst: usize, val: u64 },
    Bit0ToMask { dst: usize, bit: usize },
    And { dst: usize, a: usize, b: usize },
    Or { dst: usize, a: usize, b: usize },
    AndNot1 { dst: usize, a: usize, b: usize },
    Xor { dst: usize, a: usize, b: usize },
    NotBit { dst: usize, src: usize },
    Borrow64 { dst: usize, a: usize, b: usize },
    Borrow64ZeroLhs { dst: usize, b: usize },
    Srl63 { dst: usize, src: usize },
    Srl63Flip1 { dst: usize, src: usize },
    PackGlSummary { dst: usize, concl: u32, valid_bit: usize },
    PackWfsSummary { dst: usize, concl: u32, valid_t_bit: usize, valid_u_bit: usize },
    MaskConst { dst: usize, src: usize, mask: u64 },
}

fn eval_derive_ops(ops: &[DeriveOp], w: &mut [u64]) {
    for op in ops {
        match *op {
            DeriveOp::Const { dst, val } => w[dst] = val,
            DeriveOp::Bit0ToMask { dst, bit } => w[dst] = 0u64.wrapping_sub(w[bit] & 1),
            DeriveOp::And { dst, a, b } => w[dst] = w[a] & w[b],
            DeriveOp::Or { dst, a, b } => w[dst] = w[a] | w[b],
            DeriveOp::AndNot1 { dst, a, b } => w[dst] = w[a] & (w[b] ^ 1),
            DeriveOp::Xor { dst, a, b } => w[dst] = w[a] ^ w[b],
            DeriveOp::NotBit { dst, src } => w[dst] = w[src] ^ 1,
            DeriveOp::Borrow64 { dst, a, b } => w[dst] = compute_borrow_word(w[a], w[b]),
            DeriveOp::Borrow64ZeroLhs { dst, b } => w[dst] = compute_borrow_word(0, w[b]),
            DeriveOp::Srl63 { dst, src } => w[dst] = w[src] >> 63,
            DeriveOp::Srl63Flip1 { dst, src } => w[dst] = (w[src] >> 63) ^ 1,
            DeriveOp::PackGlSummary { dst, concl, valid_bit } => {
                w[dst] = (concl as u64) ^ (w[valid_bit] << 32);
            }
            DeriveOp::PackWfsSummary { dst, concl, valid_t_bit, valid_u_bit } => {
                w[dst] = (concl as u64) ^ (w[valid_t_bit] << 32) ^ (w[valid_u_bit] << 33);
            }
            DeriveOp::MaskConst { dst, src, mask } => w[dst] = w[src] & mask,
        }
    }
}

struct ReasonsBuilder {
    next_word: usize,
    sys: WordSystem,
    ops: Vec<DeriveOp>,
}

impl ReasonsBuilder {
    fn new() -> Self {
        Self { next_word: 0, sys: WordSystem::new(0), ops: Vec::new() }
    }

    fn alloc(&mut self) -> usize {
        let id = self.next_word;
        self.next_word += 1;
        self.sys.word_count = self.next_word;
        id
    }

    fn alloc_const(&mut self, val: u64) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst).xor_with(&WordLin::from_const(val)),
        );
        self.ops.push(DeriveOp::Const { dst, val });
        dst
    }

    fn assert_bool(&mut self, w: usize) {
        self.sys.push_lin(&WordLin::word(w), &WordLin::from_const(!1u64), &WordLin::zero());
    }

    fn assert_low_bits(&mut self, w: usize, bits: usize) {
        if bits < 64 {
            let mask = !((1u64 << bits) - 1);
            self.sys.push_lin(&WordLin::word(w), &WordLin::from_const(mask), &WordLin::zero());
        }
    }

    fn bit0_to_mask(&mut self, bit: usize) -> usize {
        let dst = self.alloc();
        let y = WordLin::word(bit).xor_with(&WordLin::from_const(!0u64));
        let s = WordLin::word(dst);
        let xys = y.xor_with(&s);
        self.sys.push_lin(
            &shift_lin_id(&y.xor_with(&s), ShiftOp::Sll(1)),
            &shift_lin_id(&s, ShiftOp::Sll(1)),
            &xys.xor_with(&WordLin::from_const(1)).xor_with(&shift_lin_id(&xys, ShiftOp::Sll(1))),
        );
        self.ops.push(DeriveOp::Bit0ToMask { dst, bit });
        dst
    }

    fn and(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(&WordLin::word(a), &WordLin::word(b), &WordLin::word(dst));
        self.ops.push(DeriveOp::And { dst, a, b });
        dst
    }

    fn or(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b),
            &WordLin::word(dst).xor_with(&WordLin::word(a)).xor_with(&WordLin::word(b)),
        );
        self.ops.push(DeriveOp::Or { dst, a, b });
        dst
    }

    fn and_not1(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b).xor_with(&WordLin::from_const(1)),
            &WordLin::word(dst),
        );
        self.ops.push(DeriveOp::AndNot1 { dst, a, b });
        dst
    }

    fn not_bit(&mut self, src: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst).xor_with(&WordLin::word(src)).xor_with(&WordLin::from_const(1)),
        );
        self.ops.push(DeriveOp::NotBit { dst, src });
        dst
    }

    fn xor(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst).xor_with(&WordLin::word(a)).xor_with(&WordLin::word(b)),
        );
        self.ops.push(DeriveOp::Xor { dst, a, b });
        dst
    }

    fn mask_const(&mut self, src: usize, mask: u64) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(&WordLin::word(src), &WordLin::from_const(mask), &WordLin::word(dst));
        self.ops.push(DeriveOp::MaskConst { dst, src, mask });
        dst
    }

    /// 2-`WordAndRow` exact unsigned 64-bit `<` (`a < b`, zero prime-field wraparound!).
    fn ltu64(&mut self, a: usize, b: usize) -> usize {
        let c = self.alloc();
        let res = self.alloc();
        let x = WordLin::word(a);
        let y = WordLin::word(b);
        let cs1 = WordLin::shifted(c, ShiftOp::Sll(1));
        self.sys.push_lin(&x.xor_with(&y), &y.xor_with(&cs1), &cs1.xor_with(&WordLin::word(c)));
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(res).xor_with(&WordLin::shifted(c, ShiftOp::Srl(63))),
        );
        self.ops.push(DeriveOp::Borrow64 { dst: c, a, b });
        self.ops.push(DeriveOp::Srl63 { dst: res, src: c });
        res
    }

    /// 2-`WordAndRow` exact unsigned 64-bit `<=` (`a <= b` iff `!(b < a)`).
    fn leq64(&mut self, a: usize, b: usize) -> usize {
        let c = self.alloc();
        let res = self.alloc();
        let x = WordLin::word(b);
        let y = WordLin::word(a);
        let cs1 = WordLin::shifted(c, ShiftOp::Sll(1));
        self.sys.push_lin(&x.xor_with(&y), &y.xor_with(&cs1), &cs1.xor_with(&WordLin::word(c)));
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(res)
                .xor_with(&WordLin::shifted(c, ShiftOp::Srl(63)))
                .xor_with(&WordLin::from_const(1)),
        );
        self.ops.push(DeriveOp::Borrow64 { dst: c, a: b, b: a });
        self.ops.push(DeriveOp::Srl63Flip1 { dst: res, src: c });
        res
    }

    /// 2-`WordAndRow` exact 64-bit equality (`a == b` iff `!(0 < (a ^ b))`).
    fn eq64(&mut self, a: usize, b: usize) -> usize {
        let diff = self.xor(a, b);
        let c = self.alloc();
        let res = self.alloc();
        let z = WordLin::word(diff);
        let cs1 = WordLin::shifted(c, ShiftOp::Sll(1));
        self.sys.push_lin(&z, &z.xor_with(&cs1), &cs1.xor_with(&WordLin::word(c)));
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(res)
                .xor_with(&WordLin::shifted(c, ShiftOp::Srl(63)))
                .xor_with(&WordLin::from_const(1)),
        );
        self.ops.push(DeriveOp::Borrow64ZeroLhs { dst: c, b: diff });
        self.ops.push(DeriveOp::Srl63Flip1 { dst: res, src: c });
        res
    }

    /// Strict 64-bit lexicographic comparison `(s1, r1) < (s2, r2)` (`s1 < s2 || (s1 == s2 && r1 < r2)`).
    fn lex_lt64(&mut self, s1: usize, r1: usize, s2: usize, r2: usize) -> usize {
        let lt_s = self.ltu64(s1, s2);
        let eq_s = self.eq64(s1, s2);
        let lt_r = self.ltu64(r1, r2);
        let eq_and_lt = self.and(eq_s, lt_r);
        self.or(lt_s, eq_and_lt)
    }

    /// Enforce `a & (1 ^ b) == 0` (for boolean `a, b ∈ {0, 1}`, i.e. `a == 1 => b == 1`).
    fn assert_implies_bit(&mut self, a: usize, b: usize) {
        self.sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b).xor_with(&WordLin::from_const(1)),
            &WordLin::zero(),
        );
    }

    /// Enforce `(1 ^ a) & (1 ^ b) == 0` (for boolean `a, b ∈ {0, 1}`, i.e. `a == 0 => b == 1`).
    fn assert_or_bits(&mut self, a: usize, b: usize) {
        self.sys.push_lin(
            &WordLin::word(a).xor_with(&WordLin::from_const(1)),
            &WordLin::word(b).xor_with(&WordLin::from_const(1)),
            &WordLin::zero(),
        );
    }

    /// Enforce full 64-bit conditional equality: when `mask == u64::MAX`, `val == expected_const`.
    fn assert_masked_eq_const(&mut self, mask: usize, val: usize, expected_const: u64) {
        self.sys.push_lin(
            &WordLin::word(mask),
            &WordLin::word(val).xor_with(&WordLin::from_const(expected_const)),
            &WordLin::zero(),
        );
    }

    fn pack_gl_summary(&mut self, concl: u32, valid_bit: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst)
                .xor_with(&WordLin::from_const(concl as u64))
                .xor_with(&WordLin::shifted(valid_bit, ShiftOp::Sll(32))),
        );
        self.ops.push(DeriveOp::PackGlSummary { dst, concl, valid_bit });
        dst
    }

    fn pack_wfs_summary(&mut self, concl: u32, valid_t_bit: usize, valid_u_bit: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst)
                .xor_with(&WordLin::from_const(concl as u64))
                .xor_with(&WordLin::shifted(valid_t_bit, ShiftOp::Sll(32)))
                .xor_with(&WordLin::shifted(valid_u_bit, ShiftOp::Sll(33))),
        );
        self.ops.push(DeriveOp::PackWfsSummary { dst, concl, valid_t_bit, valid_u_bit });
        dst
    }
}

fn even_log2_at_least2(count: usize) -> usize {
    let min_len = count.max(4).next_power_of_two();
    let mut lk = min_len.trailing_zeros() as usize;
    if lk % 2 == 1 {
        lk += 1;
    }
    lk
}

fn log2_at_least1(count: usize) -> usize {
    count.max(2).next_power_of_two().trailing_zeros() as usize
}

// ------------------------------------------------------------------------------------------------
// 2-Valued Gelfond–Lifschitz `ZkSlab` Circuit, Prover & Verifier
// ------------------------------------------------------------------------------------------------

struct GlCircuit {
    sys: WordSystem,
    ops: Vec<DeriveOp>,
    m_words: Vec<usize>,
    rank_words: Vec<usize>,
    supp_addr_words: Vec<usize>,
    supp_val_words: Vec<usize>,
    rule_summary_words: Vec<usize>,
    arena_log_k: usize,
    query_log_n: usize,
}

fn build_gl_circuit(prog: &NormalProgram) -> GlCircuit {
    let n = prog.num_atoms;
    let m = prog.rules.len();
    let arena_log_k = even_log2_at_least2(m);
    let query_log_n = log2_at_least1(n);

    let mut b = ReasonsBuilder::new();
    let mut m_words = Vec::with_capacity(n);
    let mut m_masks = Vec::with_capacity(n);
    let mut rank_words = Vec::with_capacity(n);
    let mut supp_addr_words = Vec::with_capacity(n);
    let mut supp_val_words = Vec::with_capacity(n);

    for _ in 0..n {
        let mw = b.alloc();
        b.assert_bool(mw);
        let mm = b.bit0_to_mask(mw);
        let rw = b.alloc();
        let sa = b.alloc();
        b.assert_low_bits(sa, arena_log_k);
        let sv = b.alloc();
        m_words.push(mw);
        m_masks.push(mm);
        rank_words.push(rw);
        supp_addr_words.push(sa);
        supp_val_words.push(sv);
    }

    let one_w = b.alloc_const(1);
    let mut rule_summary_words = Vec::with_capacity(m);

    // O(|R|) single pass over every rule: closure + validSupport + rule-summary packing.
    for r in &prog.rules {
        let head = r.concl as usize;
        // 1. Negative literals: `neg_ok = AND_{d in neg} (1 ^ m[d])`.
        let mut neg_ok = one_w;
        for &d in &r.neg {
            neg_ok = b.and_not1(neg_ok, m_words[d as usize]);
        }
        // 2. Positive literals for closure (`fires`) AND strict rank descent (`valid_support`).
        let mut fires = neg_ok;
        let mut valid_sup = neg_ok;
        for &pos_atom in &r.pos {
            let pa = pos_atom as usize;
            fires = b.and(fires, m_words[pa]);
            let lt = b.ltu64(rank_words[pa], rank_words[head]);
            let pos_ok = b.and(m_words[pa], lt);
            valid_sup = b.and(valid_sup, pos_ok);
        }
        // Closure: `fires == 1 => m[head] == 1`.
        b.assert_implies_bit(fires, m_words[head]);
        // Pack rule summary word for `SelfShoutZkCo`: `concl | (valid_sup << 32)`.
        rule_summary_words.push(b.pack_gl_summary(r.concl, valid_sup));
    }

    // O(N) support checks: when `m[a] == 1`, `SelfShout` lookup MUST return `a | (1 << 32)`.
    for a in 0..n {
        let expected = (a as u64) | (1u64 << 32);
        b.assert_masked_eq_const(m_masks[a], supp_val_words[a], expected);
    }

    GlCircuit {
        sys: b.sys,
        ops: b.ops,
        m_words,
        rank_words,
        supp_addr_words,
        supp_val_words,
        rule_summary_words,
        arena_log_k,
        query_log_n,
    }
}

/// Public statement for a 2-valued Gelfond–Lifschitz stable equilibrium proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlStatement {
    pub program_pin: [u8; 32],
    pub model: Vec<bool>,
}

impl GlStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(40 + self.model.len());
        out.extend_from_slice(&self.program_pin);
        out.extend_from_slice(&(self.model.len() as u64).to_le_bytes());
        for &b in &self.model {
            out.push(b as u8);
        }
        out
    }
}

/// Hiding zero-knowledge `ZkSlab` proof of a 2-valued Gelfond–Lifschitz stable equilibrium.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GlZkProof {
    pub opening: ZkOpening,
    pub reasons: WordAndZkProof,
    pub shout: SelfShoutZkProof,
    pub wiring: WiringZkProof,
}

impl GlZkProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len() + self.reasons.byte_len() + self.shout.byte_len() + self.wiring.byte_len()
    }
}

fn gl_layout_and_wiring(
    c: &GlCircuit,
    model: &[bool],
) -> Result<(Layout, Wiring), ReasonsZkError> {
    let layout = Layout::new(&[
        ("reasons", c.sys.segment_vars()),
        ("arena", SelfShoutZkCo::arena_vars(c.arena_log_k, 6)),
        ("queries", SelfShoutZkCo::query_vars(c.arena_log_k, c.query_log_n, 6, ShoutDigitBase::Base4)),
    ])
    .map_err(|e| ReasonsZkError::Layout(format!("{e:?}")))?;

    let reasons_co = WordAndZkCo::new(&layout, "reasons", &c.sys)
        .map_err(|e| ReasonsZkError::Layout(format!("{e:?}")))?;
    let shout_co = SelfShoutZkCo::new(
        &layout,
        "arena",
        "queries",
        c.arena_log_k,
        c.query_log_n,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| ReasonsZkError::Layout(format!("{e:?}")))?;

    let mut w = Wiring::default();
    // Pin public `model` bits (ranks and support indices remain 100% hidden!).
    for (a, &bit) in model.iter().enumerate() {
        w.fix_word(reasons_co.bit_position(&layout, c.m_words[a], 0), bit as u64, 64);
    }
    // Wire `SelfShout` arena: rule summaries `0..M` linked to `"reasons"`, padding slots `M..2^log_k` fixed to `0`.
    let arena_size = 1usize << c.arena_log_k;
    for (i, &sum_w) in c.rule_summary_words.iter().enumerate() {
        w.equal_run(
            reasons_co.bit_position(&layout, sum_w, 0),
            shout_co.arena_bit_position(&layout, i, 0),
            64,
        );
    }
    for i in c.rule_summary_words.len()..arena_size {
        w.fix_word(shout_co.arena_bit_position(&layout, i, 0), 0, 64);
    }
    // Wire `SelfShout` queries `0..N` to `(supp_addr_words[a], supp_val_words[a])`.
    for a in 0..model.len() {
        for bit_i in 0..c.arena_log_k {
            w.equal(
                reasons_co.bit_position(&layout, c.supp_addr_words[a], bit_i),
                shout_co.addr_bit_position(&layout, a, bit_i),
            );
        }
        w.equal_run(
            reasons_co.bit_position(&layout, c.supp_val_words[a], 0),
            shout_co.val_bit_position(&layout, a, 0),
            64,
        );
    }

    Ok((layout, w))
}

/// Prove a 2-valued Gelfond–Lifschitz equilibrium using an explicit (possibly untrusted) [`GlWitness`].
pub fn prove_gl_with_witness(
    prog: &NormalProgram,
    model: &[bool],
    wit: &GlWitness,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(GlStatement, GlZkProof), ReasonsZkError> {
    prog.validate()?;
    let n = prog.num_atoms;
    if model.len() != n || wit.rank_t.len() != n || wit.support.len() != n {
        return Err(ReasonsZkError::NotAnEquilibrium("arity mismatch"));
    }
    let c = build_gl_circuit(prog);
    let arena_size = 1usize << c.arena_log_k;

    let mut words = vec![0u64; c.sys.word_count];
    for a in 0..n {
        words[c.m_words[a]] = model[a] as u64;
        words[c.rank_words[a]] = wit.rank_t[a];
        words[c.supp_addr_words[a]] = (wit.support[a] % arena_size) as u64;
    }
    // First pass evaluates rule summaries so we can fill `supp_val_words` from the arena.
    eval_derive_ops(&c.ops, &mut words);
    let mut arena = vec![0u64; arena_size];
    for (i, &sw) in c.rule_summary_words.iter().enumerate() {
        arena[i] = words[sw];
    }
    for a in 0..n {
        let addr = words[c.supp_addr_words[a]] as usize;
        words[c.supp_val_words[a]] = arena[addr];
    }
    // Second pass refreshes any words depending on `supp_val_words` (none mutate summaries).
    eval_derive_ops(&c.ops, &mut words);

    if let Some(bad) = first_failing_row(&c.sys, &words) {
        return Err(ReasonsZkError::ConstraintFailed(bad));
    }

    let (layout, wiring) = gl_layout_and_wiring(&c, model)?;
    let reasons_co = WordAndZkCo::new(&layout, "reasons", &c.sys)
        .map_err(|e| ReasonsZkError::Prove(format!("{e:?}")))?;
    let shout_co = SelfShoutZkCo::new(
        &layout,
        "arena",
        "queries",
        c.arena_log_k,
        c.query_log_n,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| ReasonsZkError::Prove(format!("{e:?}")))?;
    let wz = WiringZk(&wiring);

    let mut rng = XofRng::from_seed(seed);
    let mut data_words = vec![0u64; layout.words()];
    reasons_co.fill(&layout, &words, &mut data_words, &mut rng);
    shout_co.fill_arena(&layout, &arena, &mut data_words, &mut rng);
    let mut queries: Vec<(usize, u64)> = (0..n)
        .map(|a| (words[c.supp_addr_words[a]] as usize, words[c.supp_val_words[a]]))
        .collect();
    queries.resize(1usize << c.query_log_n, (0, arena[0]));
    shout_co.fill_queries(&layout, &queries, &mut data_words, &mut rng);

    let stmt = GlStatement { program_pin: prog.program_pin(), model: model.to_vec() };
    let shapes = vec![
        reasons_co.mask_degrees(&layout),
        shout_co.mask_degrees(&layout),
        ZkCoProver::mask_degrees(&wz, &layout),
    ];
    let mut t = BinTranscript::new(PROTOCOL_GL);
    let stmt_bytes = stmt.to_bytes();
    let mut sp = ZkSlabProver::commit_with_profile(
        layout.clone(),
        &data_words,
        &shapes,
        &stmt_bytes,
        profile,
        &mut rng,
        &mut t,
    )
    .map_err(|e| ReasonsZkError::Prove(format!("commit: {e:?}")))?;

    let reasons_p = sp.run(&reasons_co, &mut rng, &mut t).map_err(|e| ReasonsZkError::Prove(format!("reasons: {e:?}")))?;
    let shout_p = sp.run(&shout_co, &mut rng, &mut t).map_err(|e| ReasonsZkError::Prove(format!("shout: {e:?}")))?;
    let wiring_p = sp.run(&wz, &mut rng, &mut t).map_err(|e| ReasonsZkError::Prove(format!("wiring: {e:?}")))?;
    let opening = sp.open(&mut t).map_err(|e| ReasonsZkError::Prove(format!("open: {e:?}")))?;

    Ok((stmt, GlZkProof { opening, reasons: reasons_p, shout: shout_p, wiring: wiring_p }))
}

/// Synthesize canonical ranks and prove a 2-valued Gelfond–Lifschitz stable equilibrium on `ZkSlab`.
pub fn prove_gl_equilibrium(
    prog: &NormalProgram,
    model: &[bool],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(GlStatement, GlZkProof), ReasonsZkError> {
    let wit = synthesize_gl_witness(prog, model)?;
    prove_gl_with_witness(prog, model, &wit, profile, seed)
}

/// Verify a hiding `ZkSlab` proof of a 2-valued Gelfond–Lifschitz stable equilibrium.
pub fn verify_gl_equilibrium(
    prog: &NormalProgram,
    stmt: &GlStatement,
    profile: BinZkProfile,
    proof: &GlZkProof,
) -> Result<(), ReasonsZkError> {
    prog.validate()?;
    let rej = |coprocessor: &'static str| move |reason: String| ReasonsZkError::Rejected { coprocessor, reason };
    if stmt.program_pin != prog.program_pin() {
        return Err(rej("program")("program_pin mismatch".into()));
    }
    if stmt.model.len() != prog.num_atoms {
        return Err(rej("statement")("model length mismatch".into()));
    }
    let c = build_gl_circuit(prog);
    let (layout, wiring) = gl_layout_and_wiring(&c, &stmt.model)?;
    let reasons_co = WordAndZkCo::new(&layout, "reasons", &c.sys).map_err(|e| rej("reasons")(format!("{e:?}")))?;
    let shout_co = SelfShoutZkCo::new(
        &layout,
        "arena",
        "queries",
        c.arena_log_k,
        c.query_log_n,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| rej("shout")(format!("{e:?}")))?;
    let wz = WiringZk(&wiring);

    let shapes = vec![
        reasons_co.mask_degrees(&layout),
        shout_co.mask_degrees(&layout),
        ZkCoProver::mask_degrees(&wz, &layout),
    ];
    let mut t = BinTranscript::new(PROTOCOL_GL);
    let stmt_bytes = stmt.to_bytes();
    let mut sv = ZkSlabVerifier::new_with_profile(
        layout.clone(),
        &shapes,
        &proof.opening,
        &stmt_bytes,
        profile,
        &mut t,
    )
    .map_err(|e| ReasonsZkError::Opening(format!("{e:?}")))?;

    sv.run(&reasons_co, &proof.reasons, &mut t).map_err(|e| rej("reasons")(format!("{e:?}")))?;
    sv.run(&shout_co, &proof.shout, &mut t).map_err(|e| rej("shout")(format!("{e:?}")))?;
    sv.run(&wz, &proof.wiring, &mut t).map_err(|e| rej("wiring")(format!("{e:?}")))?;
    sv.finish(&proof.opening, &mut t).map_err(|e| ReasonsZkError::Opening(format!("{e:?}")))
}

// ------------------------------------------------------------------------------------------------
// 3-Valued Van Gelder Well-Founded Fixpoint `ZkSlab` Circuit, Prover & Verifier
// ------------------------------------------------------------------------------------------------

struct WfsCircuit {
    sys: WordSystem,
    ops: Vec<DeriveOp>,
    t_words: Vec<usize>,
    u_words: Vec<usize>,
    stage_words: Vec<usize>,
    rank_t_words: Vec<usize>,
    rank_u_words: Vec<usize>,
    supp_t_addr_words: Vec<usize>,
    supp_t_val_words: Vec<usize>,
    supp_u_addr_words: Vec<usize>,
    supp_u_val_words: Vec<usize>,
    rule_summary_words: Vec<usize>,
    arena_log_k: usize,
    query_log_n: usize,
}

fn build_wfs_circuit(prog: &NormalProgram) -> WfsCircuit {
    let n = prog.num_atoms;
    let m = prog.rules.len();
    let arena_log_k = even_log2_at_least2(m);
    let query_log_n = log2_at_least1(2 * n);

    let mut b = ReasonsBuilder::new();
    let mut t_words = Vec::with_capacity(n);
    let mut u_words = Vec::with_capacity(n);
    let mut t_masks = Vec::with_capacity(n);
    let mut u_masks = Vec::with_capacity(n);
    let mut stage_words = Vec::with_capacity(n);
    let mut rank_t_words = Vec::with_capacity(n);
    let mut rank_u_words = Vec::with_capacity(n);
    let mut supp_t_addr_words = Vec::with_capacity(n);
    let mut supp_t_val_words = Vec::with_capacity(n);
    let mut supp_u_addr_words = Vec::with_capacity(n);
    let mut supp_u_val_words = Vec::with_capacity(n);

    for _ in 0..n {
        let tw = b.alloc();
        let uw = b.alloc();
        b.assert_bool(tw);
        b.assert_bool(uw);
        // Monotonicity `t <= u`: `t == 1 => u == 1`.
        b.assert_implies_bit(tw, uw);
        let tm = b.bit0_to_mask(tw);
        let um = b.bit0_to_mask(uw);
        let sw = b.alloc();
        let rtw = b.alloc();
        let ruw = b.alloc();
        let sta = b.alloc();
        b.assert_low_bits(sta, arena_log_k);
        let stv = b.alloc();
        let sua = b.alloc();
        b.assert_low_bits(sua, arena_log_k);
        let suv = b.alloc();

        t_words.push(tw);
        u_words.push(uw);
        t_masks.push(tm);
        u_masks.push(um);
        stage_words.push(sw);
        rank_t_words.push(rtw);
        rank_u_words.push(ruw);
        supp_t_addr_words.push(sta);
        supp_t_val_words.push(stv);
        supp_u_addr_words.push(sua);
        supp_u_val_words.push(suv);
    }

    let zero_w = b.alloc_const(0);
    let one_w = b.alloc_const(1);
    let mut rule_summary_words = Vec::with_capacity(m);

    // O(|R|) single pass over every rule:
    //   1. Lower closure `T(u, t) ⊆ t`
    //   2. True support flag `valid_t` (lex-decreasing `(stage, rank_t)` on pos + strict `stage` on neg)
    //   3. Possible support flag `valid_u` (strict `rank_u` on pos + `!t` on neg)
    //   4. Universal stage blocker (`WFS-DualRank`) whenever `u[concl] == 0`!
    for r in &prog.rules {
        let head = r.concl as usize;

        let mut fires_lower = one_w;
        let mut valid_t = one_w;
        let mut valid_u = one_w;
        let mut blocked = zero_w;

        for &pos_atom in &r.pos {
            let pa = pos_atom as usize;
            fires_lower = b.and(fires_lower, t_words[pa]);

            let lex = b.lex_lt64(stage_words[pa], rank_t_words[pa], stage_words[head], rank_t_words[head]);
            let pos_t_ok = b.and(t_words[pa], lex);
            valid_t = b.and(valid_t, pos_t_ok);

            let lt_u = b.ltu64(rank_u_words[pa], rank_u_words[head]);
            let pos_u_ok = b.and(u_words[pa], lt_u);
            valid_u = b.and(valid_u, pos_u_ok);

            // Positive blocker: `u[pa] == 0 && stage[pa] <= stage[head]`
            let le_s = b.leq64(stage_words[pa], stage_words[head]);
            let not_u = b.not_bit(u_words[pa]);
            let blk_p = b.and(not_u, le_s);
            blocked = b.or(blocked, blk_p);
        }

        for &neg_atom in &r.neg {
            let na = neg_atom as usize;
            fires_lower = b.and_not1(fires_lower, u_words[na]);

            let lt_s = b.ltu64(stage_words[na], stage_words[head]);
            let neg_t_ok = b.and_not1(lt_s, u_words[na]);
            valid_t = b.and(valid_t, neg_t_ok);

            valid_u = b.and_not1(valid_u, t_words[na]);

            // Negative blocker: `t[na] == 1 && stage[na] <= stage[head]`
            let le_s = b.leq64(stage_words[na], stage_words[head]);
            let blk_n = b.and(t_words[na], le_s);
            blocked = b.or(blocked, blk_n);
        }

        // Lower closure: `fires_lower == 1 => t[head] == 1`.
        b.assert_implies_bit(fires_lower, t_words[head]);
        // Universal blocker: `u[head] == 0 => blocked == 1` (i.e. `u[head] || blocked`).
        b.assert_or_bits(u_words[head], blocked);
        // Pack `(concl, valid_t, valid_u)` into one 64-bit `SelfShout` arena word.
        rule_summary_words.push(b.pack_wfs_summary(r.concl, valid_t, valid_u));
    }

    // O(N) support checks for `t` and `u`.
    for a in 0..n {
        let masked_t = b.mask_const(supp_t_val_words[a], 0x1_FFFF_FFFF);
        b.assert_masked_eq_const(t_masks[a], masked_t, (a as u64) | (1u64 << 32));

        let masked_u = b.mask_const(supp_u_val_words[a], 0x2_FFFF_FFFF);
        b.assert_masked_eq_const(u_masks[a], masked_u, (a as u64) | (1u64 << 33));
    }

    WfsCircuit {
        sys: b.sys,
        ops: b.ops,
        t_words,
        u_words,
        stage_words,
        rank_t_words,
        rank_u_words,
        supp_t_addr_words,
        supp_t_val_words,
        supp_u_addr_words,
        supp_u_val_words,
        rule_summary_words,
        arena_log_k,
        query_log_n,
    }
}

/// Public statement for a 3-valued Van Gelder well-founded fixpoint proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WfsStatement {
    pub program_pin: [u8; 32],
    pub statuses: Vec<WfStatus>,
}

impl WfsStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(40 + self.statuses.len());
        out.extend_from_slice(&self.program_pin);
        out.extend_from_slice(&(self.statuses.len() as u64).to_le_bytes());
        for &s in &self.statuses {
            out.push(s as u8);
        }
        out
    }
}

/// Hiding zero-knowledge `ZkSlab` proof of a 3-valued Van Gelder well-founded fixpoint.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WfsZkProof {
    pub opening: ZkOpening,
    pub reasons: WordAndZkProof,
    pub shout: SelfShoutZkProof,
    pub wiring: WiringZkProof,
}

impl WfsZkProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len() + self.reasons.byte_len() + self.shout.byte_len() + self.wiring.byte_len()
    }
}

fn wfs_layout_and_wiring(
    c: &WfsCircuit,
    statuses: &[WfStatus],
) -> Result<(Layout, Wiring), ReasonsZkError> {
    let layout = Layout::new(&[
        ("reasons", c.sys.segment_vars()),
        ("arena", SelfShoutZkCo::arena_vars(c.arena_log_k, 6)),
        ("queries", SelfShoutZkCo::query_vars(c.arena_log_k, c.query_log_n, 6, ShoutDigitBase::Base4)),
    ])
    .map_err(|e| ReasonsZkError::Layout(format!("{e:?}")))?;

    let reasons_co = WordAndZkCo::new(&layout, "reasons", &c.sys)
        .map_err(|e| ReasonsZkError::Layout(format!("{e:?}")))?;
    let shout_co = SelfShoutZkCo::new(
        &layout,
        "arena",
        "queries",
        c.arena_log_k,
        c.query_log_n,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| ReasonsZkError::Layout(format!("{e:?}")))?;

    let n = statuses.len();
    let mut w = Wiring::default();
    // Pin public 3-valued `(t, u)` status bits (`stage`, `rank_t`, `rank_u`, supports stay private!).
    for (a, &st) in statuses.iter().enumerate() {
        let (tb, ub) = st.to_pair();
        w.fix_word(reasons_co.bit_position(&layout, c.t_words[a], 0), tb as u64, 64);
        w.fix_word(reasons_co.bit_position(&layout, c.u_words[a], 0), ub as u64, 64);
    }
    let arena_size = 1usize << c.arena_log_k;
    for (i, &sum_w) in c.rule_summary_words.iter().enumerate() {
        w.equal_run(
            reasons_co.bit_position(&layout, sum_w, 0),
            shout_co.arena_bit_position(&layout, i, 0),
            64,
        );
    }
    for i in c.rule_summary_words.len()..arena_size {
        w.fix_word(shout_co.arena_bit_position(&layout, i, 0), 0, 64);
    }
    // Queries `0..N` = `support_t`; queries `N..2*N` = `support_u`.
    for a in 0..n {
        for bit_i in 0..c.arena_log_k {
            w.equal(
                reasons_co.bit_position(&layout, c.supp_t_addr_words[a], bit_i),
                shout_co.addr_bit_position(&layout, a, bit_i),
            );
            w.equal(
                reasons_co.bit_position(&layout, c.supp_u_addr_words[a], bit_i),
                shout_co.addr_bit_position(&layout, n + a, bit_i),
            );
        }
        w.equal_run(
            reasons_co.bit_position(&layout, c.supp_t_val_words[a], 0),
            shout_co.val_bit_position(&layout, a, 0),
            64,
        );
        w.equal_run(
            reasons_co.bit_position(&layout, c.supp_u_val_words[a], 0),
            shout_co.val_bit_position(&layout, n + a, 0),
            64,
        );
    }

    Ok((layout, w))
}

/// Prove a 3-valued Van Gelder well-founded fixpoint using an explicit (possibly untrusted) [`WfsWitness`].
pub fn prove_wfs_with_witness(
    prog: &NormalProgram,
    statuses: &[WfStatus],
    wit: &WfsWitness,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(WfsStatement, WfsZkProof), ReasonsZkError> {
    prog.validate()?;
    let n = prog.num_atoms;
    if statuses.len() != n
        || wit.stage.len() != n
        || wit.rank_t.len() != n
        || wit.rank_u.len() != n
        || wit.support_t.len() != n
        || wit.support_u.len() != n
    {
        return Err(ReasonsZkError::NotAnEquilibrium("WFS witness arity mismatch"));
    }

    let c = build_wfs_circuit(prog);
    let arena_size = 1usize << c.arena_log_k;
    let mut words = vec![0u64; c.sys.word_count];
    for a in 0..n {
        let (tb, ub) = statuses[a].to_pair();
        words[c.t_words[a]] = tb as u64;
        words[c.u_words[a]] = ub as u64;
        words[c.stage_words[a]] = wit.stage[a];
        words[c.rank_t_words[a]] = wit.rank_t[a];
        words[c.rank_u_words[a]] = wit.rank_u[a];
        words[c.supp_t_addr_words[a]] = (wit.support_t[a] % arena_size) as u64;
        words[c.supp_u_addr_words[a]] = (wit.support_u[a] % arena_size) as u64;
    }

    // Pass 1 computes rule summaries; populate `SelfShout` lookup responses; Pass 2 fills masked outputs.
    eval_derive_ops(&c.ops, &mut words);
    let mut arena = vec![0u64; arena_size];
    for (i, &sw) in c.rule_summary_words.iter().enumerate() {
        arena[i] = words[sw];
    }
    for a in 0..n {
        words[c.supp_t_val_words[a]] = arena[words[c.supp_t_addr_words[a]] as usize];
        words[c.supp_u_val_words[a]] = arena[words[c.supp_u_addr_words[a]] as usize];
    }
    eval_derive_ops(&c.ops, &mut words);

    if let Some(bad) = first_failing_row(&c.sys, &words) {
        return Err(ReasonsZkError::ConstraintFailed(bad));
    }

    let (layout, wiring) = wfs_layout_and_wiring(&c, statuses)?;
    let reasons_co = WordAndZkCo::new(&layout, "reasons", &c.sys)
        .map_err(|e| ReasonsZkError::Prove(format!("{e:?}")))?;
    let shout_co = SelfShoutZkCo::new(
        &layout,
        "arena",
        "queries",
        c.arena_log_k,
        c.query_log_n,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| ReasonsZkError::Prove(format!("{e:?}")))?;
    let wz = WiringZk(&wiring);

    let mut rng = XofRng::from_seed(seed);
    let mut data_words = vec![0u64; layout.words()];
    reasons_co.fill(&layout, &words, &mut data_words, &mut rng);
    shout_co.fill_arena(&layout, &arena, &mut data_words, &mut rng);
    let mut queries = Vec::with_capacity(1usize << c.query_log_n);
    for a in 0..n {
        queries.push((words[c.supp_t_addr_words[a]] as usize, words[c.supp_t_val_words[a]]));
    }
    for a in 0..n {
        queries.push((words[c.supp_u_addr_words[a]] as usize, words[c.supp_u_val_words[a]]));
    }
    queries.resize(1usize << c.query_log_n, (0, arena[0]));
    shout_co.fill_queries(&layout, &queries, &mut data_words, &mut rng);

    let stmt = WfsStatement { program_pin: prog.program_pin(), statuses: statuses.to_vec() };
    let shapes = vec![
        reasons_co.mask_degrees(&layout),
        shout_co.mask_degrees(&layout),
        ZkCoProver::mask_degrees(&wz, &layout),
    ];
    let mut t = BinTranscript::new(PROTOCOL_WFS);
    let stmt_bytes = stmt.to_bytes();
    let mut sp = ZkSlabProver::commit_with_profile(
        layout.clone(),
        &data_words,
        &shapes,
        &stmt_bytes,
        profile,
        &mut rng,
        &mut t,
    )
    .map_err(|e| ReasonsZkError::Prove(format!("commit: {e:?}")))?;

    let reasons_p = sp.run(&reasons_co, &mut rng, &mut t).map_err(|e| ReasonsZkError::Prove(format!("reasons: {e:?}")))?;
    let shout_p = sp.run(&shout_co, &mut rng, &mut t).map_err(|e| ReasonsZkError::Prove(format!("shout: {e:?}")))?;
    let wiring_p = sp.run(&wz, &mut rng, &mut t).map_err(|e| ReasonsZkError::Prove(format!("wiring: {e:?}")))?;
    let opening = sp.open(&mut t).map_err(|e| ReasonsZkError::Prove(format!("open: {e:?}")))?;

    Ok((stmt, WfsZkProof { opening, reasons: reasons_p, shout: shout_p, wiring: wiring_p }))
}

/// Compute the canonical 3-valued Van Gelder well-founded fixpoint and prove it in zero knowledge on `ZkSlab`.
pub fn prove_wfs(
    prog: &NormalProgram,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(WfsStatement, WfsZkProof), ReasonsZkError> {
    let (_, _, statuses, wit) = compute_wfs(prog)?;
    prove_wfs_with_witness(prog, &statuses, &wit, profile, seed)
}

/// Verify a hiding `ZkSlab` proof of a 3-valued Van Gelder well-founded fixpoint.
pub fn verify_wfs(
    prog: &NormalProgram,
    stmt: &WfsStatement,
    profile: BinZkProfile,
    proof: &WfsZkProof,
) -> Result<(), ReasonsZkError> {
    prog.validate()?;
    let rej = |coprocessor: &'static str| move |reason: String| ReasonsZkError::Rejected { coprocessor, reason };
    if stmt.program_pin != prog.program_pin() {
        return Err(rej("program")("program_pin mismatch".into()));
    }
    if stmt.statuses.len() != prog.num_atoms {
        return Err(rej("statement")("statuses length mismatch".into()));
    }
    let c = build_wfs_circuit(prog);
    let (layout, wiring) = wfs_layout_and_wiring(&c, &stmt.statuses)?;
    let reasons_co = WordAndZkCo::new(&layout, "reasons", &c.sys).map_err(|e| rej("reasons")(format!("{e:?}")))?;
    let shout_co = SelfShoutZkCo::new(
        &layout,
        "arena",
        "queries",
        c.arena_log_k,
        c.query_log_n,
        6,
        ShoutDigitBase::Base4,
    )
    .map_err(|e| rej("shout")(format!("{e:?}")))?;
    let wz = WiringZk(&wiring);

    let shapes = vec![
        reasons_co.mask_degrees(&layout),
        shout_co.mask_degrees(&layout),
        ZkCoProver::mask_degrees(&wz, &layout),
    ];
    let mut t = BinTranscript::new(PROTOCOL_WFS);
    let stmt_bytes = stmt.to_bytes();
    let mut sv = ZkSlabVerifier::new_with_profile(
        layout.clone(),
        &shapes,
        &proof.opening,
        &stmt_bytes,
        profile,
        &mut t,
    )
    .map_err(|e| ReasonsZkError::Opening(format!("{e:?}")))?;

    sv.run(&reasons_co, &proof.reasons, &mut t).map_err(|e| rej("reasons")(format!("{e:?}")))?;
    sv.run(&shout_co, &proof.shout, &mut t).map_err(|e| rej("shout")(format!("{e:?}")))?;
    sv.run(&wz, &proof.wiring, &mut t).map_err(|e| rej("wiring")(format!("{e:?}")))?;
    sv.finish(&proof.opening, &mut t).map_err(|e| ReasonsZkError::Opening(format!("{e:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranked_reasons_zk_bushel_defeasible_grant_and_revocation() {
        // Atom 0: root_delegation, Atom 1: sub_delegation, Atom 2: revoked, Atom 3: grant
        // Rules: sub_delegation :- root_delegation
        //        grant :- sub_delegation, not revoked
        let prog_active = NormalProgram::with_facts(
            4,
            &[0],
            vec![
                NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                NormalRule { concl: 3, pos: vec![1], neg: vec![2] },
            ],
        );
        let (gl_stmt, gl_proof) =
            prove_gl_equilibrium(&prog_active, &[true, true, false, true], BinZkProfile::Everyday80, [0x11; 32])
                .unwrap();
        verify_gl_equilibrium(&prog_active, &gl_stmt, BinZkProfile::Everyday80, &gl_proof).unwrap();

        let (wfs_stmt, wfs_proof) = prove_wfs(&prog_active, BinZkProfile::Everyday80, [0x12; 32]).unwrap();
        assert_eq!(
            wfs_stmt.statuses,
            vec![WfStatus::Supported, WfStatus::Supported, WfStatus::Unsupported, WfStatus::Supported]
        );
        verify_wfs(&prog_active, &wfs_stmt, BinZkProfile::Everyday80, &wfs_proof).unwrap();

        // Tampering with public status or profile downgrade MUST fail verification!
        let mut bad_stmt = wfs_stmt.clone();
        bad_stmt.statuses[3] = WfStatus::Unsupported;
        assert!(verify_wfs(&prog_active, &bad_stmt, BinZkProfile::Everyday80, &wfs_proof).is_err());
        assert!(verify_wfs(&prog_active, &wfs_stmt, BinZkProfile::Standard128, &wfs_proof).is_err());

        // Now assert `revoked` (atom 2): `grant` (atom 3) becomes `Unsupported`!
        let prog_revoked = NormalProgram::with_facts(
            4,
            &[0, 2],
            vec![
                NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                NormalRule { concl: 3, pos: vec![1], neg: vec![2] },
            ],
        );
        // Attempting to certify `grant = true` once revoked MUST be refused!
        assert!(prove_gl_equilibrium(&prog_revoked, &[true, true, true, true], BinZkProfile::Everyday80, [0x13; 32]).is_err());
        // Certifying `[true, true, true, false]` succeeds!
        let (gl_rev, p_rev) =
            prove_gl_equilibrium(&prog_revoked, &[true, true, true, false], BinZkProfile::Everyday80, [0x14; 32])
                .unwrap();
        verify_gl_equilibrium(&prog_revoked, &gl_rev, BinZkProfile::Everyday80, &p_rev).unwrap();

        let (wfs_rev, pw_rev) = prove_wfs(&prog_revoked, BinZkProfile::Everyday80, [0x15; 32]).unwrap();
        assert_eq!(
            wfs_rev.statuses,
            vec![WfStatus::Supported, WfStatus::Supported, WfStatus::Supported, WfStatus::Unsupported]
        );
        verify_wfs(&prog_revoked, &wfs_rev, BinZkProfile::Everyday80, &pw_rev).unwrap();
    }

    #[test]
    fn ranked_reasons_zk_positive_cycle_refused_in_gl_and_wfs() {
        // `p :- p` (atom 0)
        let prog = NormalProgram {
            num_atoms: 1,
            rules: vec![NormalRule { concl: 0, pos: vec![0], neg: vec![] }],
        };
        // GL refuses `p = true` both at witness synthesis and at characteristic-2 `WordSystem` level!
        assert!(prove_gl_equilibrium(&prog, &[true], BinZkProfile::Everyday80, [0x21; 32]).is_err());
        for forged_rank in [0u64, 1, 42, u64::MAX] {
            let res = prove_gl_with_witness(
                &prog,
                &[true],
                &GlWitness { rank_t: vec![forged_rank], support: vec![0] },
                BinZkProfile::Everyday80,
                [0x22; 32],
            );
            assert!(matches!(res, Err(ReasonsZkError::ConstraintFailed(_))));
        }

        // GL accepts `[false]` and WFS certifies `[Unsupported]` on `ZkSlab`!
        let (gl_s, gl_p) = prove_gl_equilibrium(&prog, &[false], BinZkProfile::Everyday80, [0x23; 32]).unwrap();
        verify_gl_equilibrium(&prog, &gl_s, BinZkProfile::Everyday80, &gl_p).unwrap();
        let (wfs_s, wfs_p) = prove_wfs(&prog, BinZkProfile::Everyday80, [0x24; 32]).unwrap();
        assert_eq!(wfs_s.statuses, vec![WfStatus::Unsupported]);
        verify_wfs(&prog, &wfs_s, BinZkProfile::Everyday80, &wfs_p).unwrap();
    }

    #[test]
    fn ranked_reasons_zk_odd_loop_refused_in_gl_and_undefined_in_wfs() {
        // `p :- not p` (atom 0)
        let prog = NormalProgram {
            num_atoms: 1,
            rules: vec![NormalRule { concl: 0, pos: vec![], neg: vec![0] }],
        };
        // 2-valued GL refuses BOTH `[true]` and `[false]` for ALL witnesses!
        assert!(prove_gl_equilibrium(&prog, &[true], BinZkProfile::Everyday80, [0x31; 32]).is_err());
        assert!(prove_gl_equilibrium(&prog, &[false], BinZkProfile::Everyday80, [0x32; 32]).is_err());
        assert!(matches!(
            prove_gl_with_witness(
                &prog,
                &[true],
                &GlWitness { rank_t: vec![1], support: vec![0] },
                BinZkProfile::Everyday80,
                [0x33; 32],
            ),
            Err(ReasonsZkError::ConstraintFailed(_))
        ));
        assert!(matches!(
            prove_gl_with_witness(
                &prog,
                &[false],
                &GlWitness { rank_t: vec![0], support: vec![0] },
                BinZkProfile::Everyday80,
                [0x34; 32],
            ),
            Err(ReasonsZkError::ConstraintFailed(_))
        ));

        // 3-valued WFS proves and verifies `p = Undefined` on `ZkSlab`!
        let (wfs_s, wfs_p) = prove_wfs(&prog, BinZkProfile::Everyday80, [0x35; 32]).unwrap();
        assert_eq!(wfs_s.statuses, vec![WfStatus::Undefined]);
        verify_wfs(&prog, &wfs_s, BinZkProfile::Everyday80, &wfs_p).unwrap();
    }

    #[test]
    fn ranked_reasons_zk_even_neg_cycle_wfs_refuses_cheating_2valued_choice() {
        // `a :- not b`, `b :- not a`
        let prog = NormalProgram {
            num_atoms: 2,
            rules: vec![
                NormalRule { concl: 0, pos: vec![], neg: vec![1] },
                NormalRule { concl: 1, pos: vec![], neg: vec![0] },
            ],
        };
        // Both `{a}` and `{b}` ARE valid 2-valued GL stable models!
        let (s_a, p_a) = prove_gl_equilibrium(&prog, &[true, false], BinZkProfile::Everyday80, [0x41; 32]).unwrap();
        verify_gl_equilibrium(&prog, &s_a, BinZkProfile::Everyday80, &p_a).unwrap();
        let (s_b, p_b) = prove_gl_equilibrium(&prog, &[false, true], BinZkProfile::Everyday80, [0x42; 32]).unwrap();
        verify_gl_equilibrium(&prog, &s_b, BinZkProfile::Everyday80, &p_b).unwrap();

        // In 3-valued WFS (`WFS-DualRank` with stage/falsehood rank):
        // 1. Canonical WFS certifies `[Undefined, Undefined]` on `ZkSlab`!
        let (ws, wp) = prove_wfs(&prog, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        assert_eq!(ws.statuses, vec![WfStatus::Undefined, WfStatus::Undefined]);
        verify_wfs(&prog, &ws, BinZkProfile::Everyday80, &wp).unwrap();

        // 2. Cheating 2-valued choice `[Supported, Unsupported]` MUST be rejected for ALL stage pairs!
        for sa in 0u64..=3 {
            for sb in 0u64..=3 {
                let res = prove_wfs_with_witness(
                    &prog,
                    &[WfStatus::Supported, WfStatus::Unsupported],
                    &WfsWitness {
                        stage: vec![sa, sb],
                        rank_t: vec![1, 0],
                        rank_u: vec![1, 0],
                        support_t: vec![0, 0],
                        support_u: vec![0, 0],
                    },
                    BinZkProfile::Everyday80,
                    [0x44; 32],
                );
                assert!(matches!(res, Err(ReasonsZkError::ConstraintFailed(_))));
            }
        }
    }

    #[test]
    fn ranked_reasons_zk_full_word64_ranks_no_prime_wraparound() {
        // Chain `0 -> 1 -> 2` proved with `Word64` ranks near `u64::MAX` (`u64::MAX - 2 < u64::MAX - 1 < u64::MAX`):
        // proves exact 64-bit unsigned `ltu64` with ZERO prime-field `mod p` wraparound!
        let prog = NormalProgram::with_facts(
            3,
            &[0],
            vec![
                NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                NormalRule { concl: 2, pos: vec![1], neg: vec![] },
            ],
        );
        let high_wit = GlWitness {
            rank_t: vec![u64::MAX - 2, u64::MAX - 1, u64::MAX],
            support: vec![0, 1, 2],
        };
        let (stmt, proof) =
            prove_gl_with_witness(&prog, &[true, true, true], &high_wit, BinZkProfile::Everyday80, [0x51; 32])
                .unwrap();
        verify_gl_equilibrium(&prog, &stmt, BinZkProfile::Everyday80, &proof).unwrap();

        // Wrapping `u64::MAX` back to `0` (`u64::MAX < 0` is FALSE!) MUST be rejected!
        let wrapped_wit = GlWitness {
            rank_t: vec![u64::MAX - 1, u64::MAX, 0],
            support: vec![0, 1, 2],
        };
        let err = prove_gl_with_witness(&prog, &[true, true, true], &wrapped_wit, BinZkProfile::Everyday80, [0x52; 32]);
        assert!(matches!(err, Err(ReasonsZkError::ConstraintFailed(_))));
    }
}
