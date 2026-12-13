//! Characteristic-2 `RankedFixpoint` (`Reasons` / Defeasible Gelfond–Lifschitz & 3-Valued
//! Van Gelder Well-Founded Datalog) coprocessor on hiding `ZkSlab` via `dsig_slab::slab_circuit`.
//!
//! Mirrors `Dsig.Certs.RankedReasonsZk` and `Dsig.Certs.RankedReasonsSlabEmit`:
//!
//! 1. **Non-monotonic normal logic programs (`AtomId = u32`):**
//!    Rules `concl :- pos_1, ..., pos_k, not neg_1, ..., not neg_m` (facts are empty-body rules)
//!    supporting defeasible `Bushel` capability authorization (`grant :- delegated, not revoked`).
//! 2. **Law-#1 Lean-Emitted `SLBC` v1 Verification (`0` handwritten Rust constraints):**
//!    * **2-valued Gelfond–Lifschitz stable equilibria (`prove_gl_equilibrium` /
//!      `verify_gl_equilibrium`):** circuits emitted by `Dsig.Certs.RankedReasonsSlabEmit.emitGlSlabCircuit`
//!      (proved sound & complete by `glSlabCircuit_sat_iff_isGlEquilibrium`), checking untrusted
//!      `Word64` rank witnesses `rank_t` via strict 2-`SlabAndRow` unsigned `ltu64` + write-once
//!      `.witnessSlice` `SelfShout` rule-summary arena packing `(concl, valid_support)`.
//!    * **3-valued Van Gelder–Ross–Schlipf well-founded fixpoints (`prove_wfs` / `verify_wfs`):**
//!      circuits emitted by `Dsig.Certs.RankedReasonsSlabEmit.emitWfsSlabCircuit` (proved sound &
//!      complete by `wfsSlabCircuit_sat_iff_wfStatus`), checking untrusted `(stage, rank_t, rank_u)`
//!      witnesses via characteristic-2 `ltu64` / `eq64` / `leq64` / `lex_lt64` + universal stage
//!      blocker (`WFS-DualRank`) + write-once `.witnessSlice` `SelfShout` arena.
//!    * Blocks self-justifying positive cycles (`p :- p`), refuses self-defeating odd loops
//!      (`p :- not p`) in 2-valued GL while certifying `Undefined` in 3-valued WFS, and refuses
//!      cheating 2-valued choices on even negative cycles (`a :- not b, b :- not a`) in WFS.
//!
//! No constraint is authored here: this module only loads Lean-emitted `SLBC` v1 descriptors,
//! packs the matching witness words and public I/O vector, and invokes `dsig_slab::slab_circuit`.

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::turboshake256;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::zk::ZkPcsMode;

const PROTOCOL_GL: &[u8] = b"dsig-certs/ranked-reasons-gl/v2";
const PROTOCOL_WFS: &[u8] = b"dsig-certs/ranked-reasons-wfs/v2";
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

/// Errors returned by witness synthesis, circuit loading, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReasonsZkError {
    InvalidProgram(String),
    NotAnEquilibrium(&'static str),
    /// No Lean-emitted `SLBC` descriptor is pinned for this `NormalProgram`; pass an externally
    /// Lean-emitted `LoadedSlabCircuit` to `prove_*_slab_*` / `verify_*_slab*`.
    UnsupportedProgramShape,
    /// A witness violated a constraint in the Lean-emitted `SLBC` circuit.
    ConstraintFailed(usize),
    /// Proof generation or verification failed inside `dsig_slab::slab_circuit`.
    Circuit(SlabCircuitError),
    Rejected { coprocessor: &'static str, reason: String },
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
// Pinned Lean-emitted `SLBC` v1 descriptors (`Dsig.Certs.RankedReasonsSlabEmit`)
// ------------------------------------------------------------------------------------------------

const GL_BUSHEL_GRANT_ACTIVE: &[u8] = include_bytes!("../descriptors/ranked_reasons_gl_bushel_grant_active.slbc");
const WFS_BUSHEL_GRANT_ACTIVE: &[u8] = include_bytes!("../descriptors/ranked_reasons_wfs_bushel_grant_active.slbc");
const GL_BUSHEL_GRANT_REVOKED: &[u8] = include_bytes!("../descriptors/ranked_reasons_gl_bushel_grant_revoked.slbc");
const WFS_BUSHEL_GRANT_REVOKED: &[u8] = include_bytes!("../descriptors/ranked_reasons_wfs_bushel_grant_revoked.slbc");
const GL_POSITIVE_CYCLE: &[u8] = include_bytes!("../descriptors/ranked_reasons_gl_positive_cycle.slbc");
const WFS_POSITIVE_CYCLE: &[u8] = include_bytes!("../descriptors/ranked_reasons_wfs_positive_cycle.slbc");
const GL_ODD_LOOP: &[u8] = include_bytes!("../descriptors/ranked_reasons_gl_odd_loop.slbc");
const WFS_ODD_LOOP: &[u8] = include_bytes!("../descriptors/ranked_reasons_wfs_odd_loop.slbc");
const GL_EVEN_NEG_CYCLE: &[u8] = include_bytes!("../descriptors/ranked_reasons_gl_even_neg_cycle.slbc");
const WFS_EVEN_NEG_CYCLE: &[u8] = include_bytes!("../descriptors/ranked_reasons_wfs_even_neg_cycle.slbc");
const GL_CHAIN3: &[u8] = include_bytes!("../descriptors/ranked_reasons_gl_chain3.slbc");
const WFS_CHAIN3: &[u8] = include_bytes!("../descriptors/ranked_reasons_wfs_chain3.slbc");

fn pinned_entries() -> Vec<(&'static str, NormalProgram, &'static [u8], &'static [u8])> {
    vec![
        (
            "bushel_grant_active",
            NormalProgram::with_facts(
                4,
                &[0],
                vec![
                    NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                    NormalRule { concl: 3, pos: vec![1], neg: vec![2] },
                ],
            ),
            GL_BUSHEL_GRANT_ACTIVE,
            WFS_BUSHEL_GRANT_ACTIVE,
        ),
        (
            "bushel_grant_revoked",
            NormalProgram::with_facts(
                4,
                &[0, 2],
                vec![
                    NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                    NormalRule { concl: 3, pos: vec![1], neg: vec![2] },
                ],
            ),
            GL_BUSHEL_GRANT_REVOKED,
            WFS_BUSHEL_GRANT_REVOKED,
        ),
        (
            "positive_cycle",
            NormalProgram {
                num_atoms: 1,
                rules: vec![NormalRule { concl: 0, pos: vec![0], neg: vec![] }],
            },
            GL_POSITIVE_CYCLE,
            WFS_POSITIVE_CYCLE,
        ),
        (
            "odd_loop",
            NormalProgram {
                num_atoms: 1,
                rules: vec![NormalRule { concl: 0, pos: vec![], neg: vec![0] }],
            },
            GL_ODD_LOOP,
            WFS_ODD_LOOP,
        ),
        (
            "even_neg_cycle",
            NormalProgram {
                num_atoms: 2,
                rules: vec![
                    NormalRule { concl: 0, pos: vec![], neg: vec![1] },
                    NormalRule { concl: 1, pos: vec![], neg: vec![0] },
                ],
            },
            GL_EVEN_NEG_CYCLE,
            WFS_EVEN_NEG_CYCLE,
        ),
        (
            "chain3",
            NormalProgram::with_facts(
                3,
                &[0],
                vec![
                    NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                    NormalRule { concl: 2, pos: vec![1], neg: vec![] },
                ],
            ),
            GL_CHAIN3,
            WFS_CHAIN3,
        ),
    ]
}

/// Names of the canonical `NormalProgram` shapes with pinned Lean-emitted `SLBC` circuits.
pub fn pinned_program_names() -> &'static [&'static str] {
    &[
        "bushel_grant_active",
        "bushel_grant_revoked",
        "positive_cycle",
        "odd_loop",
        "even_neg_cycle",
        "chain3",
    ]
}

/// Load the pinned Lean-emitted 2-valued Gelfond–Lifschitz `SLBC` circuit for `prog`.
pub fn load_pinned_gl_circuit(prog: &NormalProgram) -> Result<LoadedSlabCircuit, ReasonsZkError> {
    prog.validate()?;
    let bytes = pinned_entries()
        .into_iter()
        .find(|(_, p, _, _)| p == prog)
        .map(|(_, _, gl, _)| gl)
        .ok_or(ReasonsZkError::UnsupportedProgramShape)?;
    LoadedSlabCircuit::from_slbc_bytes(bytes).map_err(ReasonsZkError::Circuit)
}

/// Load the pinned Lean-emitted 3-valued Van Gelder well-founded `SLBC` circuit for `prog`.
pub fn load_pinned_wfs_circuit(prog: &NormalProgram) -> Result<LoadedSlabCircuit, ReasonsZkError> {
    prog.validate()?;
    let bytes = pinned_entries()
        .into_iter()
        .find(|(_, p, _, _)| p == prog)
        .map(|(_, _, _, wfs)| wfs)
        .ok_or(ReasonsZkError::UnsupportedProgramShape)?;
    LoadedSlabCircuit::from_slbc_bytes(bytes).map_err(ReasonsZkError::Circuit)
}

// ------------------------------------------------------------------------------------------------
// Pure witness-packing helpers (mirroring `Dsig.Certs.RankedReasonsSlabEmit` word allocation)
// ------------------------------------------------------------------------------------------------

fn even_log2_at_least2(count: usize) -> usize {
    let min_len = count.max(4).next_power_of_two();
    let mut lk = min_len.trailing_zeros() as usize;
    if lk % 2 == 1 {
        lk += 1;
    }
    lk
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

#[inline]
fn push_word(w: &mut Vec<u64>, val: u64) -> usize {
    let idx = w.len();
    w.push(val);
    idx
}

#[inline]
fn push_ltu64(w: &mut Vec<u64>, a: usize, b: usize) -> usize {
    let c = compute_borrow_word(w[a], w[b]);
    push_word(w, c);
    push_word(w, c >> 63)
}

#[inline]
fn push_leq64(w: &mut Vec<u64>, a: usize, b: usize) -> usize {
    let c = compute_borrow_word(w[b], w[a]);
    push_word(w, c);
    push_word(w, (c >> 63) ^ 1)
}

#[inline]
fn push_eq64(w: &mut Vec<u64>, a: usize, b: usize) -> usize {
    let c = compute_borrow_word(0, w[a] ^ w[b]);
    push_word(w, c);
    push_word(w, (c >> 63) ^ 1)
}

#[inline]
fn push_lex_lt64(w: &mut Vec<u64>, s1: usize, r1: usize, s2: usize, r2: usize) -> usize {
    let lt_s = push_ltu64(w, s1, s2);
    let eq_s = push_eq64(w, s1, s2);
    let lt_r = push_ltu64(w, r1, r2);
    let v_eq_lt = w[eq_s] & w[lt_r];
    let eq_and_lt = push_word(w, v_eq_lt);
    let v_lex = w[lt_s] | w[eq_and_lt];
    push_word(w, v_lex)
}

/// Pack witness words matching `Dsig.Certs.RankedReasonsSlabEmit.emitGlSlabCircuit`.
pub fn pack_gl_witness(prog: &NormalProgram, model: &[bool], wit: &GlWitness) -> Vec<u64> {
    let n = prog.num_atoms;
    let m = prog.rules.len();
    let arena_size = 1usize << even_log2_at_least2(m);
    let arena_offset = 4 * n;

    let mut w = vec![0u64; arena_offset + arena_size];
    for a in 0..n {
        w[a] = u64::from(model[a]);
        w[n + a] = wit.rank_t[a];
        w[2 * n + a] = (wit.support[a] % arena_size) as u64;
    }

    // `emitGlAtoms`: `k = 0 .. n - 1`, each allocates `mMask`.
    for k in 0..n {
        let mask = 0u64.wrapping_sub(w[k] & 1);
        push_word(&mut w, mask);
    }

    // `emitConst 1#64`
    let one_w = push_word(&mut w, 1);

    // `emitGlRules`: single O(|R|) pass over every rule, populating `arena_offset + i`.
    for (i, r) in prog.rules.iter().enumerate() {
        let head = r.concl as usize;
        let mut neg_ok = one_w;
        for &d in &r.neg {
            let v = w[neg_ok] & (w[d as usize] ^ 1);
            neg_ok = push_word(&mut w, v);
        }
        let mut fires = neg_ok;
        let mut valid_sup = neg_ok;
        for &b in &r.pos {
            let ba = b as usize;
            let f_next = w[fires] & w[ba];
            fires = push_word(&mut w, f_next);
            let lt = push_ltu64(&mut w, n + ba, n + head);
            let v_pos_ok = w[ba] & w[lt];
            let pos_ok = push_word(&mut w, v_pos_ok);
            let vs_next = w[valid_sup] & w[pos_ok];
            valid_sup = push_word(&mut w, vs_next);
        }
        w[arena_offset + i] = (r.concl as u64) ^ (w[valid_sup] << 32);
    }

    // Populate `SelfShout` lookup responses `suppVal[a] = arena[suppAddr[a]]`.
    for a in 0..n {
        let addr = w[2 * n + a] as usize;
        w[3 * n + a] = w[arena_offset + addr];
    }

    w
}

/// Pack witness words matching `Dsig.Certs.RankedReasonsSlabEmit.emitWfsSlabCircuit`.
pub fn pack_wfs_witness(prog: &NormalProgram, statuses: &[WfStatus], wit: &WfsWitness) -> Vec<u64> {
    let n = prog.num_atoms;
    let m = prog.rules.len();
    let arena_size = 1usize << even_log2_at_least2(m);
    let arena_offset = 9 * n;

    let mut w = vec![0u64; arena_offset + arena_size];
    for a in 0..n {
        let (tb, ub) = statuses[a].to_pair();
        w[2 * a] = u64::from(tb);
        w[2 * a + 1] = u64::from(ub);
        w[2 * n + a] = wit.stage[a];
        w[3 * n + a] = wit.rank_t[a];
        w[4 * n + a] = wit.rank_u[a];
        w[5 * n + a] = (wit.support_t[a] % arena_size) as u64;
        w[7 * n + a] = (wit.support_u[a] % arena_size) as u64;
    }

    // `emitWfsAtoms`: `k = 0 .. n - 1`, each allocates `(tMask, uMask, maskedT, maskedU)`.
    let mut masked_t_words = Vec::with_capacity(n);
    let mut masked_u_words = Vec::with_capacity(n);
    for k in 0..n {
        let t_mask = 0u64.wrapping_sub(w[2 * k] & 1);
        let u_mask = 0u64.wrapping_sub(w[2 * k + 1] & 1);
        push_word(&mut w, t_mask);
        push_word(&mut w, u_mask);
        masked_t_words.push(push_word(&mut w, 0));
        masked_u_words.push(push_word(&mut w, 0));
    }

    // `emitConst 0#64` and `emitConst 1#64`
    let zero_w = push_word(&mut w, 0);
    let one_w = push_word(&mut w, 1);

    // `emitWfsRules`: single O(|R|) pass over every rule, populating `arena_offset + i`.
    for (i, r) in prog.rules.iter().enumerate() {
        let head = r.concl as usize;
        let mut fires = one_w;
        let mut vt = one_w;
        let mut vu = one_w;
        let mut blk = zero_w;

        for &b in &r.pos {
            let ba = b as usize;
            let f_next = w[fires] & w[2 * ba];
            fires = push_word(&mut w, f_next);

            let lex = push_lex_lt64(&mut w, 2 * n + ba, 3 * n + ba, 2 * n + head, 3 * n + head);
            let v_pos_t_ok = w[2 * ba] & w[lex];
            let pos_t_ok = push_word(&mut w, v_pos_t_ok);
            let vt_next = w[vt] & w[pos_t_ok];
            vt = push_word(&mut w, vt_next);

            let lt_u = push_ltu64(&mut w, 4 * n + ba, 4 * n + head);
            let v_pos_u_ok = w[2 * ba + 1] & w[lt_u];
            let pos_u_ok = push_word(&mut w, v_pos_u_ok);
            let vu_next = w[vu] & w[pos_u_ok];
            vu = push_word(&mut w, vu_next);

            let le_s = push_leq64(&mut w, 2 * n + ba, 2 * n + head);
            let v_not_u = w[2 * ba + 1] ^ 1;
            let not_u = push_word(&mut w, v_not_u);
            let v_blk_p = w[not_u] & w[le_s];
            let blk_p = push_word(&mut w, v_blk_p);
            let blk_next = w[blk] | w[blk_p];
            blk = push_word(&mut w, blk_next);
        }

        for &d in &r.neg {
            let da = d as usize;
            let f_next = w[fires] & (w[2 * da + 1] ^ 1);
            fires = push_word(&mut w, f_next);

            let lt_s = push_ltu64(&mut w, 2 * n + da, 2 * n + head);
            let v_neg_t_ok = w[lt_s] & (w[2 * da + 1] ^ 1);
            let neg_t_ok = push_word(&mut w, v_neg_t_ok);
            let vt_next = w[vt] & w[neg_t_ok];
            vt = push_word(&mut w, vt_next);

            let vu_next = w[vu] & (w[2 * da] ^ 1);
            vu = push_word(&mut w, vu_next);

            let le_s = push_leq64(&mut w, 2 * n + da, 2 * n + head);
            let v_blk_n = w[2 * da] & w[le_s];
            let blk_n = push_word(&mut w, v_blk_n);
            let blk_next = w[blk] | w[blk_n];
            blk = push_word(&mut w, blk_next);
        }

        w[arena_offset + i] = (r.concl as u64) ^ (w[vt] << 32) ^ (w[vu] << 33);
    }

    // Backfill `SelfShout` lookup responses and their masked words.
    for a in 0..n {
        let stv = w[arena_offset + (w[5 * n + a] as usize)];
        let suv = w[arena_offset + (w[7 * n + a] as usize)];
        w[6 * n + a] = stv;
        w[8 * n + a] = suv;
        w[masked_t_words[a]] = stv & 0x1_FFFF_FFFF;
        w[masked_u_words[a]] = suv & 0x2_FFFF_FFFF;
    }

    w
}

fn gl_pub_io(model: &[bool]) -> Vec<u64> {
    model.iter().map(|&b| u64::from(b)).collect()
}

fn wfs_pub_io(statuses: &[WfStatus]) -> Vec<u64> {
    let mut out = Vec::with_capacity(2 * statuses.len());
    for &st in statuses {
        let (tb, ub) = st.to_pair();
        out.push(u64::from(tb));
        out.push(u64::from(ub));
    }
    out
}

fn map_prove_err(err: SlabCircuitError) -> ReasonsZkError {
    match err {
        SlabCircuitError::AndRowUnsatisfied(row) | SlabCircuitError::ShoutReadUnsatisfied(row) => {
            ReasonsZkError::ConstraintFailed(row)
        }
        other => ReasonsZkError::Circuit(other),
    }
}

// ------------------------------------------------------------------------------------------------
// 2-Valued Gelfond–Lifschitz `ZkSlab` Statements, Proofs, Prover & Verifier
// ------------------------------------------------------------------------------------------------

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
pub type GlZkProof = SlabCircuitProof;

fn gl_context(stmt: &GlStatement) -> Vec<u8> {
    [PROTOCOL_GL, &stmt.to_bytes()].concat()
}

/// Prove a 2-valued Gelfond–Lifschitz equilibrium against any Lean-emitted `LoadedSlabCircuit`.
pub fn prove_gl_slab_with_witness(
    circuit: &LoadedSlabCircuit,
    prog: &NormalProgram,
    model: &[bool],
    wit: &GlWitness,
    profile: BinZkProfile,
    mode: ZkPcsMode,
    seed: [u8; 32],
) -> Result<(GlStatement, GlZkProof), ReasonsZkError> {
    prog.validate()?;
    let n = prog.num_atoms;
    if model.len() != n || wit.rank_t.len() != n || wit.support.len() != n {
        return Err(ReasonsZkError::NotAnEquilibrium("arity mismatch"));
    }
    let witness = pack_gl_witness(prog, model, wit);
    let pub_io = gl_pub_io(model);
    let stmt = GlStatement { program_pin: prog.program_pin(), model: model.to_vec() };
    let mut rng = XofRng::from_seed(seed);
    let proof = prove_slab_circuit(circuit, &pub_io, &witness, &gl_context(&stmt), profile, mode, &mut rng)
        .map_err(map_prove_err)?;
    Ok((stmt, proof))
}

/// Verify a 2-valued Gelfond–Lifschitz equilibrium proof against any Lean-emitted `LoadedSlabCircuit`.
pub fn verify_gl_slab_equilibrium(
    circuit: &LoadedSlabCircuit,
    prog: &NormalProgram,
    stmt: &GlStatement,
    profile: BinZkProfile,
    mode: ZkPcsMode,
    proof: &GlZkProof,
) -> Result<(), ReasonsZkError> {
    prog.validate()?;
    if stmt.program_pin != prog.program_pin() {
        return Err(ReasonsZkError::Rejected { coprocessor: "program", reason: "program_pin mismatch".into() });
    }
    if stmt.model.len() != prog.num_atoms {
        return Err(ReasonsZkError::Rejected { coprocessor: "statement", reason: "model length mismatch".into() });
    }
    verify_slab_circuit(circuit, &gl_pub_io(&stmt.model), &gl_context(stmt), profile, mode, proof)
        .map_err(ReasonsZkError::Circuit)
}

/// Prove a 2-valued Gelfond–Lifschitz equilibrium using an explicit (possibly untrusted) [`GlWitness`].
pub fn prove_gl_with_witness(
    prog: &NormalProgram,
    model: &[bool],
    wit: &GlWitness,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(GlStatement, GlZkProof), ReasonsZkError> {
    let circuit = load_pinned_gl_circuit(prog)?;
    prove_gl_slab_with_witness(&circuit, prog, model, wit, profile, ZkPcsMode::Uniform, seed)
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
    let circuit = load_pinned_gl_circuit(prog)?;
    verify_gl_slab_equilibrium(&circuit, prog, stmt, profile, ZkPcsMode::Uniform, proof)
}

// ------------------------------------------------------------------------------------------------
// 3-Valued Van Gelder Well-Founded Fixpoint `ZkSlab` Statements, Proofs, Prover & Verifier
// ------------------------------------------------------------------------------------------------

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
pub type WfsZkProof = SlabCircuitProof;

fn wfs_context(stmt: &WfsStatement) -> Vec<u8> {
    [PROTOCOL_WFS, &stmt.to_bytes()].concat()
}

/// Prove a 3-valued Van Gelder well-founded fixpoint against any Lean-emitted `LoadedSlabCircuit`.
pub fn prove_wfs_slab_with_witness(
    circuit: &LoadedSlabCircuit,
    prog: &NormalProgram,
    statuses: &[WfStatus],
    wit: &WfsWitness,
    profile: BinZkProfile,
    mode: ZkPcsMode,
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
    let witness = pack_wfs_witness(prog, statuses, wit);
    let pub_io = wfs_pub_io(statuses);
    let stmt = WfsStatement { program_pin: prog.program_pin(), statuses: statuses.to_vec() };
    let mut rng = XofRng::from_seed(seed);
    let proof = prove_slab_circuit(circuit, &pub_io, &witness, &wfs_context(&stmt), profile, mode, &mut rng)
        .map_err(map_prove_err)?;
    Ok((stmt, proof))
}

/// Verify a 3-valued Van Gelder well-founded fixpoint proof against any Lean-emitted `LoadedSlabCircuit`.
pub fn verify_wfs_slab(
    circuit: &LoadedSlabCircuit,
    prog: &NormalProgram,
    stmt: &WfsStatement,
    profile: BinZkProfile,
    mode: ZkPcsMode,
    proof: &WfsZkProof,
) -> Result<(), ReasonsZkError> {
    prog.validate()?;
    if stmt.program_pin != prog.program_pin() {
        return Err(ReasonsZkError::Rejected { coprocessor: "program", reason: "program_pin mismatch".into() });
    }
    if stmt.statuses.len() != prog.num_atoms {
        return Err(ReasonsZkError::Rejected { coprocessor: "statement", reason: "statuses length mismatch".into() });
    }
    verify_slab_circuit(circuit, &wfs_pub_io(&stmt.statuses), &wfs_context(stmt), profile, mode, proof)
        .map_err(ReasonsZkError::Circuit)
}

/// Prove a 3-valued Van Gelder well-founded fixpoint using an explicit (possibly untrusted) [`WfsWitness`].
pub fn prove_wfs_with_witness(
    prog: &NormalProgram,
    statuses: &[WfStatus],
    wit: &WfsWitness,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(WfsStatement, WfsZkProof), ReasonsZkError> {
    let circuit = load_pinned_wfs_circuit(prog)?;
    prove_wfs_slab_with_witness(&circuit, prog, statuses, wit, profile, ZkPcsMode::Uniform, seed)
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
    let circuit = load_pinned_wfs_circuit(prog)?;
    verify_wfs_slab(&circuit, prog, stmt, profile, ZkPcsMode::Uniform, proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_slbc_descriptors_load_and_match_packed_witness_lengths() {
        for (name, prog, gl_bytes, wfs_bytes) in pinned_entries() {
            let gl = LoadedSlabCircuit::from_slbc_bytes(gl_bytes).expect("pinned GL SLBC loads");
            let wfs = LoadedSlabCircuit::from_slbc_bytes(wfs_bytes).expect("pinned WFS SLBC loads");
            assert_eq!(gl.pub_io_len(), prog.num_atoms, "{name} GL pub_io_len");
            assert_eq!(wfs.pub_io_len(), 2 * prog.num_atoms, "{name} WFS pub_io_len");

            let dummy_gl = GlWitness { rank_t: vec![0; prog.num_atoms], support: vec![0; prog.num_atoms] };
            let gl_w = pack_gl_witness(&prog, &vec![false; prog.num_atoms], &dummy_gl);
            assert_eq!(gl_w.len(), gl.num_words(), "{name} GL witness len");

            let (_, _, statuses, wit) = compute_wfs(&prog).unwrap();
            let wfs_w = pack_wfs_witness(&prog, &statuses, &wit);
            assert_eq!(wfs_w.len(), wfs.num_words(), "{name} WFS witness len");
            wfs.check_witness(&wfs_pub_io(&statuses), &wfs_w).expect("canonical WFS witness satisfies SLBC");
        }
        let unpinned = NormalProgram { num_atoms: 7, rules: vec![] };
        assert_eq!(load_pinned_gl_circuit(&unpinned).unwrap_err(), ReasonsZkError::UnsupportedProgramShape);
        assert_eq!(load_pinned_wfs_circuit(&unpinned).unwrap_err(), ReasonsZkError::UnsupportedProgramShape);
    }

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

        // Also exercise Uniform PCS mode via the generic `LoadedSlabCircuit` entrypoints.
        let wfs_circuit = load_pinned_wfs_circuit(&prog_active).unwrap();
        let (_, _, statuses, wfs_wit) = compute_wfs(&prog_active).unwrap();
        let (uni_stmt, uni_proof) = prove_wfs_slab_with_witness(
            &wfs_circuit,
            &prog_active,
            &statuses,
            &wfs_wit,
            BinZkProfile::Everyday80,
            ZkPcsMode::Uniform,
            [0x19; 32],
        )
        .unwrap();
        verify_wfs_slab(&wfs_circuit, &prog_active, &uni_stmt, BinZkProfile::Everyday80, ZkPcsMode::Uniform, &uni_proof)
            .unwrap();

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
        // GL refuses `p = true` both at witness synthesis and at the Lean-emitted `SLBC` circuit level!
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

    /// One statement (`0 -> 1 -> 2`, all true) with two rank witnesses under one seed:
    /// `slab_circuit::fill_table_words` rekeys the prover RNG from the witness so two witnesses
    /// draw unrelated mask pads and commitments, one witness repeats them, and one seed with one
    /// witness gives one proof.
    #[test]
    fn ranked_reasons_zk_blinds_are_bound_to_the_witness() {
        let prog = NormalProgram::with_facts(
            3,
            &[0],
            vec![
                NormalRule { concl: 1, pos: vec![0], neg: vec![] },
                NormalRule { concl: 2, pos: vec![1], neg: vec![] },
            ],
        );
        let model = [true, true, true];
        let low = GlWitness { rank_t: vec![0, 1, 2], support: vec![0, 1, 2] };
        let high = GlWitness { rank_t: vec![u64::MAX - 2, u64::MAX - 1, u64::MAX], support: vec![0, 1, 2] };
        let circuit = load_pinned_gl_circuit(&prog).unwrap();
        let pub_io = gl_pub_io(&model);
        let stmt = GlStatement { program_pin: prog.program_pin(), model: model.to_vec() };
        let st = circuit.statement_bytes(&pub_io, &gl_context(&stmt));
        let plan = circuit.build_plan(&pub_io).unwrap();
        let rng_draw = |w: &GlWitness| {
            let mut rng = XofRng::from_seed([0x53; 32]);
            let _ = circuit.fill_table_words(&plan, &pack_gl_witness(&prog, &model, w), &st, &mut rng);
            (0..8).map(|_| rng.next_u64()).collect::<Vec<_>>()
        };
        assert_eq!(rng_draw(&low), rng_draw(&low));
        assert!(rng_draw(&low).iter().zip(rng_draw(&high)).all(|(a, b)| *a != b), "blinds shared across witnesses");
        let (st_low1, p_low1) = prove_gl_with_witness(&prog, &model, &low, BinZkProfile::Everyday80, [0x53; 32]).unwrap();
        let (st_low2, p_low2) = prove_gl_with_witness(&prog, &model, &low, BinZkProfile::Everyday80, [0x53; 32]).unwrap();
        let (st_high, p_high) = prove_gl_with_witness(&prog, &model, &high, BinZkProfile::Everyday80, [0x53; 32]).unwrap();
        assert_eq!((st_low1, p_low1.clone()), (st_low2, p_low2), "one seed, one witness: one proof");
        assert_ne!(p_low1.opening, p_high.opening, "distinct witnesses draw distinct commitments");
        assert_ne!(p_low1.and_proof, p_high.and_proof, "distinct witnesses draw distinct mask pads");
        verify_gl_equilibrium(&prog, &st_high, BinZkProfile::Everyday80, &p_high).unwrap();
    }
}
