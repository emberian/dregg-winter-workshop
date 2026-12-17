//! Two-boundary `1st Futamura` residual `Bushel` membranes (`Forms`) over exact 64-bit `Word64`
//! operations and hiding `ZkSlab` via `dsig_slab::slab_circuit`.
//!
//! Mirrors `Dsig.Compiler.FutamuraWordMembrane` and `Dsig.Compiler.FutamuraSlabEmit`:
//!
//! 1. **Quantitative `WordLcnfCode` frontend (`.zero` proof erasure, `.one` linear state):**
//!    Supports exact wrapping 64-bit arithmetic (`add64`, `sub64`, `mul64`), bitwise ops (`and64`,
//!    `or64`, `xor64`, `shl64`, `lsr64`), unsigned comparisons (`ltu64`, `eq64`), predicated
//!    `γ`-conditionals, and guarded `SelfShout` LUT lookups (`lut_safe`).
//! 2. **Three-tier Binding-Time Analysis (`PubPolicy < PrivFrozen < DynHole`):**
//!    * `public_policy_static`: Tier 0 public parameters / caveat templates — partially evaluated
//!      by **1st Futamura specialization** (constant folding, identity simplification, purity-guarded
//!      absorption, dead `γ`-arm pruning, and in-bounds static LUT folding) to shrink the public
//!      residual circuit `vk_residual`.
//!    * `hidden_owner_state`: Tier 1 private vault balances / keys — **NEVER** folded or
//!      value-aliased into public gate topology; instead committed into a salted 50-byte `Digest50`
//!      commitment `C_membrane = TurboShake12("MEMBRANE_V1" || hidden_owner_state || membrane_salt,
//!      DOMAIN_MEMBRANE_V1, 50)` verified in-circuit by the Lean-emitted `SLBC` v1 sponge!
//!    * `counterparty_holes`: Tier 2 dynamic runtime fill arguments supplied when proving a fill.
//! 3. **Law-#1 Lean-Emitted `SLBC` v1 Circuits & Zero Meta-Leakage:**
//!    `vk_residual` IS the Lean-emitted `SLBC` v1 circuit (`Dsig.Compiler.FutamuraSlabEmit.encodeResidualMembraneSlbc`)
//!    loaded through [`LoadedSlabCircuit::from_slbc_bytes`], proved to be bit-for-bit independent
//!    of `hidden_owner_state` and `membrane_salt` (`residualSlbcBytes_independent_of_hiddenState`).
//!    No constraint is authored here: this module only specializes, packs witness words, and
//!    delegates proving/verification to `dsig_slab::slab_circuit`.

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinZkProfile};
use dsig_field::keccak::{DIGEST_BYTES, Digest as Digest50, RC, digest50_framed, digest50_to_words, round as keccak_round, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::zk::ZkPcsMode;

use crate::sem_vm::{SemOutcome, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof, SemHidingPolicy, SemProveOptions};

const PROTOCOL_MEMBRANE: &[u8] = b"panzk-zkvm/residual-membrane/v2";

use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};

/// Canonical ASCII domain tag for `C_membrane = TurboShake12("MEMBRANE_V1" || hidden || salt)`.
pub const MEMBRANE_TAG: &[u8; 11] = b"MEMBRANE_V1";

/// Dedicated RFC 9861 `TurboShake12` domain separation byte for `C_membrane` (`0x29`, distinct
/// from `0x1A..=0x28` in `dsig_field::keccak::DOMAINS`).
pub const DOMAIN_MEMBRANE_V1: u8 = 0x29;

/// Quantitative usage grade matching `Dsig.Compiler.LcnfQty`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LcnfQty {
    Zero,
    One,
    Many,
}

/// Atomic argument in quantitative 64-bit word LCNF.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordLcnfArg {
    Bvar(usize),
    Const64(u64),
    Erased,
    StateTok(usize),
}

/// Exact 64-bit binary word and unsigned-comparison operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordLcnfBinOp {
    Add64,
    Sub64,
    Mul64,
    And64,
    Or64,
    Xor64,
    Ltu64,
    Eq64,
}

impl WordLcnfBinOp {
    #[inline]
    pub const fn eval(self, a: u64, b: u64) -> u64 {
        match self {
            Self::Add64 => a.wrapping_add(b),
            Self::Sub64 => a.wrapping_sub(b),
            Self::Mul64 => a.wrapping_mul(b),
            Self::And64 => a & b,
            Self::Or64 => a | b,
            Self::Xor64 => a ^ b,
            Self::Ltu64 => (a < b) as u64,
            Self::Eq64 => (a == b) as u64,
        }
    }
}

/// Exact 64-bit constant-amount shift operations (`amt % 64`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordLcnfShiftOp {
    Shl64,
    Lsr64,
}

impl WordLcnfShiftOp {
    #[inline]
    pub const fn eval(self, a: u64, amt: usize) -> u64 {
        let s = (amt % 64) as u32;
        match self {
            Self::Shl64 => a.wrapping_shl(s),
            Self::Lsr64 => a.wrapping_shr(s),
        }
    }
}

/// ANF `let`-binding RHS in quantitative 64-bit word LCNF.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WordLcnfLet {
    Arg(WordLcnfArg),
    BinOp(WordLcnfBinOp, WordLcnfArg, WordLcnfArg),
    ShiftOp(WordLcnfShiftOp, WordLcnfArg, usize),
    LutLookup { table_id: usize, idx: WordLcnfArg },
    StateRead { tok: WordLcnfArg, addr: WordLcnfArg },
    StateWrite { tok: WordLcnfArg, addr: WordLcnfArg, val: WordLcnfArg },
}

impl WordLcnfLet {
    pub const fn is_stateless(&self) -> bool {
        !matches!(self, Self::StateRead { .. } | Self::StateWrite { .. })
    }
}

/// Quantitative 64-bit word LCNF block supporting `.zero` proof erasure, `.one` linear state,
/// and predicated `γ`-conditionals.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WordLcnfCode {
    Ret(WordLcnfArg),
    LetVal { qty: LcnfQty, rhs: WordLcnfLet, body: Box<WordLcnfCode> },
    Gamma { cond: WordLcnfArg, when_true: Box<WordLcnfCode>, when_false: Box<WordLcnfCode> },
}

/// Static `.one`-quantity linear state checker mirroring `checkWordLcnfLinear`.
pub fn check_word_lcnf_linear(tok_id: usize, code: &WordLcnfCode) -> Option<usize> {
    match code {
        WordLcnfCode::Ret(WordLcnfArg::StateTok(id)) => (*id == tok_id).then_some(tok_id),
        WordLcnfCode::Ret(_) => Some(tok_id),
        WordLcnfCode::LetVal { qty, rhs, body } => {
            let next_tok = match (qty, rhs) {
                (LcnfQty::Zero, r) => r.is_stateless().then_some(tok_id)?,
                (LcnfQty::One, WordLcnfLet::StateRead { tok: WordLcnfArg::StateTok(id), .. })
                | (LcnfQty::One, WordLcnfLet::StateWrite { tok: WordLcnfArg::StateTok(id), .. }) => {
                    (*id == tok_id).then_some(tok_id + 1)?
                }
                (LcnfQty::One, WordLcnfLet::Arg(WordLcnfArg::StateTok(id))) => {
                    (*id == tok_id).then_some(tok_id)?
                }
                (LcnfQty::One, _) => return None,
                (LcnfQty::Many, WordLcnfLet::StateRead { .. } | WordLcnfLet::StateWrite { .. }) => {
                    return None;
                }
                (LcnfQty::Many, _) => tok_id,
            };
            check_word_lcnf_linear(next_tok, body)
        }
        WordLcnfCode::Gamma { when_true, when_false, .. } => {
            let t1 = check_word_lcnf_linear(tok_id, when_true)?;
            let t2 = check_word_lcnf_linear(tok_id, when_false)?;
            (t1 == t2).then_some(t1)
        }
    }
}

/// Three-point Binding-Time Analysis lattice (`PubPolicy < PrivFrozen < DynHole`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BtaTier {
    PubPolicy = 0,
    PrivFrozen = 1,
    DynHole = 2,
}

/// Three-tier 64-bit word expression IR mirroring `MembraneExpr`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MembraneExpr {
    PubStatic(usize),
    HiddenState(usize),
    Hole(usize),
    Const64(u64),
    BinOp(WordLcnfBinOp, Box<MembraneExpr>, Box<MembraneExpr>),
    ShiftOp(WordLcnfShiftOp, Box<MembraneExpr>, usize),
    Gamma { cond: Box<MembraneExpr>, when_true: Box<MembraneExpr>, when_false: Box<MembraneExpr> },
    LutLookup { table_id: usize, idx: Box<MembraneExpr> },
}

impl MembraneExpr {
    pub fn bin_op(op: WordLcnfBinOp, a: Self, b: Self) -> Self {
        Self::BinOp(op, Box::new(a), Box::new(b))
    }

    pub fn shift_op(op: WordLcnfShiftOp, a: Self, amt: usize) -> Self {
        Self::ShiftOp(op, Box::new(a), amt)
    }

    pub fn gamma(cond: Self, when_true: Self, when_false: Self) -> Self {
        Self::Gamma { cond: Box::new(cond), when_true: Box::new(when_true), when_false: Box::new(when_false) }
    }

    pub fn lut_lookup(table_id: usize, idx: Self) -> Self {
        Self::LutLookup { table_id, idx: Box::new(idx) }
    }

    /// Static 3-point BTA classification (`PubPolicy < PrivFrozen < DynHole`).
    pub fn bta_tier(&self) -> BtaTier {
        match self {
            Self::PubStatic(_) | Self::Const64(_) => BtaTier::PubPolicy,
            Self::HiddenState(_) => BtaTier::PrivFrozen,
            Self::Hole(_) => BtaTier::DynHole,
            Self::BinOp(_, a, b) => a.bta_tier().max(b.bta_tier()),
            Self::ShiftOp(_, a, _) | Self::LutLookup { idx: a, .. } => a.bta_tier(),
            Self::Gamma { cond, when_true, when_false } => {
                cond.bta_tier().max(when_true.bta_tier()).max(when_false.bta_tier())
            }
        }
    }

    /// True iff this subtree contains zero `LutLookup` nodes.
    pub fn is_pure_no_lut(&self) -> bool {
        match self {
            Self::PubStatic(_) | Self::HiddenState(_) | Self::Hole(_) | Self::Const64(_) => true,
            Self::BinOp(_, a, b) => a.is_pure_no_lut() && b.is_pure_no_lut(),
            Self::ShiftOp(_, a, _) => a.is_pure_no_lut(),
            Self::Gamma { cond, when_true, when_false } => {
                cond.is_pure_no_lut() && when_true.is_pure_no_lut() && when_false.is_pure_no_lut()
            }
            Self::LutLookup { .. } => false,
        }
    }

    pub fn gate_count(&self) -> usize {
        match self {
            Self::PubStatic(_) | Self::HiddenState(_) | Self::Hole(_) | Self::Const64(_) => 0,
            Self::BinOp(_, a, b) => 1 + a.gate_count() + b.gate_count(),
            Self::ShiftOp(_, a, _) => 1 + a.gate_count(),
            Self::Gamma { cond, when_true, when_false } => {
                1 + cond.gate_count() + when_true.gate_count() + when_false.gate_count()
            }
            Self::LutLookup { idx, .. } => 1 + idx.gate_count(),
        }
    }

    pub fn lut_count(&self) -> usize {
        match self {
            Self::PubStatic(_) | Self::HiddenState(_) | Self::Hole(_) | Self::Const64(_) => 0,
            Self::BinOp(_, a, b) => a.lut_count() + b.lut_count(),
            Self::ShiftOp(_, a, _) => a.lut_count(),
            Self::Gamma { cond, when_true, when_false } => {
                cond.lut_count() + when_true.lut_count() + when_false.lut_count()
            }
            Self::LutLookup { idx, .. } => 1 + idx.lut_count(),
        }
    }

    /// Exact 64-bit evaluation across all three tiers.
    pub fn eval(&self, tables: &[Vec<u64>], pub_static: &[u64], hidden: &[u64], holes: &[u64]) -> u64 {
        match self {
            Self::PubStatic(i) => pub_static.get(*i).copied().unwrap_or(0),
            Self::HiddenState(i) => hidden.get(*i).copied().unwrap_or(0),
            Self::Hole(i) => holes.get(*i).copied().unwrap_or(0),
            Self::Const64(v) => *v,
            Self::BinOp(op, a, b) => {
                op.eval(a.eval(tables, pub_static, hidden, holes), b.eval(tables, pub_static, hidden, holes))
            }
            Self::ShiftOp(op, a, k) => op.eval(a.eval(tables, pub_static, hidden, holes), *k),
            Self::Gamma { cond, when_true, when_false } => {
                if cond.eval(tables, pub_static, hidden, holes) != 0 {
                    when_true.eval(tables, pub_static, hidden, holes)
                } else {
                    when_false.eval(tables, pub_static, hidden, holes)
                }
            }
            Self::LutLookup { table_id, idx } => {
                let k = idx.eval(tables, pub_static, hidden, holes);
                tables
                    .get(*table_id)
                    .and_then(|t| usize::try_from(k).ok().and_then(|i| t.get(i).copied()))
                    .unwrap_or(0)
            }
        }
    }

    /// Guarded `SelfShout` LUT safety check mirroring `membraneLutSafe`.
    pub fn lut_safe(&self, tables: &[Vec<u64>], pub_static: &[u64], hidden: &[u64], holes: &[u64]) -> bool {
        match self {
            Self::PubStatic(_) | Self::HiddenState(_) | Self::Hole(_) | Self::Const64(_) => true,
            Self::BinOp(_, a, b) => {
                a.lut_safe(tables, pub_static, hidden, holes) && b.lut_safe(tables, pub_static, hidden, holes)
            }
            Self::ShiftOp(_, a, _) => a.lut_safe(tables, pub_static, hidden, holes),
            Self::Gamma { cond, when_true, when_false } => {
                cond.lut_safe(tables, pub_static, hidden, holes)
                    && if cond.eval(tables, pub_static, hidden, holes) != 0 {
                        when_true.lut_safe(tables, pub_static, hidden, holes)
                    } else {
                        when_false.lut_safe(tables, pub_static, hidden, holes)
                    }
            }
            Self::LutLookup { table_id, idx } => {
                if !idx.lut_safe(tables, pub_static, hidden, holes) {
                    return false;
                }
                let k = idx.eval(tables, pub_static, hidden, holes);
                lut_in_bounds(tables, *table_id, k)
            }
        }
    }
}

#[inline]
fn lut_in_bounds(tables: &[Vec<u64>], table_id: usize, idx: u64) -> bool {
    tables
        .get(table_id)
        .is_some_and(|tbl| usize::try_from(idx).is_ok_and(|i| i < tbl.len()))
}

#[inline]
fn lut_read(tables: &[Vec<u64>], table_id: usize, idx: u64) -> u64 {
    tables
        .get(table_id)
        .and_then(|tbl| usize::try_from(idx).ok().and_then(|i| tbl.get(i).copied()))
        .unwrap_or(0)
}

fn resolve_lcnf_arg(env: &[MembraneExpr], arg: WordLcnfArg) -> MembraneExpr {
    match arg {
        WordLcnfArg::Bvar(idx) => env.get(idx).cloned().unwrap_or(MembraneExpr::Const64(0)),
        WordLcnfArg::Const64(v) => MembraneExpr::Const64(v),
        WordLcnfArg::Erased | WordLcnfArg::StateTok(_) => MembraneExpr::Const64(0),
    }
}

fn lower_lcnf_to_membrane_aux(env: &mut Vec<MembraneExpr>, code: &WordLcnfCode) -> Option<MembraneExpr> {
    match code {
        WordLcnfCode::Ret(a) => Some(resolve_lcnf_arg(env, *a)),
        WordLcnfCode::LetVal { qty: LcnfQty::Zero, body, .. } => {
            env.insert(0, MembraneExpr::Const64(0));
            let res = lower_lcnf_to_membrane_aux(env, body);
            env.remove(0);
            res
        }
        WordLcnfCode::LetVal { qty: LcnfQty::One, .. } => None,
        WordLcnfCode::LetVal { qty: LcnfQty::Many, rhs, body } => {
            let bound = match *rhs {
                WordLcnfLet::Arg(a) => resolve_lcnf_arg(env, a),
                WordLcnfLet::BinOp(op, a, b) => {
                    MembraneExpr::bin_op(op, resolve_lcnf_arg(env, a), resolve_lcnf_arg(env, b))
                }
                WordLcnfLet::ShiftOp(op, a, k) => MembraneExpr::shift_op(op, resolve_lcnf_arg(env, a), k),
                WordLcnfLet::LutLookup { table_id, idx } => {
                    MembraneExpr::lut_lookup(table_id, resolve_lcnf_arg(env, idx))
                }
                WordLcnfLet::StateRead { .. } | WordLcnfLet::StateWrite { .. } => return None,
            };
            env.insert(0, bound);
            let res = lower_lcnf_to_membrane_aux(env, body);
            env.remove(0);
            res
        }
        WordLcnfCode::Gamma { cond, when_true, when_false } => {
            let c = resolve_lcnf_arg(env, *cond);
            let t = lower_lcnf_to_membrane_aux(env, when_true)?;
            let f = lower_lcnf_to_membrane_aux(env, when_false)?;
            Some(MembraneExpr::gamma(c, t, f))
        }
    }
}

/// Bridge stateless quantitative `WordLcnfCode` (with `.zero` proof erasure) into a three-tier
/// [`MembraneExpr`], mirroring `compileWordLcnfToMembrane`.
pub fn compile_word_lcnf_to_membrane(
    num_pub: usize,
    num_hidden: usize,
    num_holes: usize,
    code: &WordLcnfCode,
) -> Option<MembraneExpr> {
    let mut env = Vec::with_capacity(num_pub + num_hidden + num_holes);
    for i in 0..num_pub {
        env.push(MembraneExpr::PubStatic(i));
    }
    for i in 0..num_hidden {
        env.push(MembraneExpr::HiddenState(i));
    }
    for i in 0..num_holes {
        env.push(MembraneExpr::Hole(i));
    }
    lower_lcnf_to_membrane_aux(&mut env, code)
}

fn fold_bin_op(op: WordLcnfBinOp, lhs: MembraneExpr, rhs: MembraneExpr) -> MembraneExpr {
    match (op, lhs, rhs) {
        (op, MembraneExpr::Const64(a), MembraneExpr::Const64(b)) => MembraneExpr::Const64(op.eval(a, b)),
        (WordLcnfBinOp::Add64, MembraneExpr::Const64(0), b) => b,
        (WordLcnfBinOp::Add64, a, MembraneExpr::Const64(0)) => a,
        (WordLcnfBinOp::Sub64, a, MembraneExpr::Const64(0)) => a,
        (WordLcnfBinOp::Mul64, MembraneExpr::Const64(0), b) if b.is_pure_no_lut() => MembraneExpr::Const64(0),
        (WordLcnfBinOp::Mul64, MembraneExpr::Const64(1), b) => b,
        (WordLcnfBinOp::Mul64, a, MembraneExpr::Const64(0)) if a.is_pure_no_lut() => MembraneExpr::Const64(0),
        (WordLcnfBinOp::Mul64, a, MembraneExpr::Const64(1)) => a,
        (WordLcnfBinOp::And64, MembraneExpr::Const64(0), b) if b.is_pure_no_lut() => MembraneExpr::Const64(0),
        (WordLcnfBinOp::And64, MembraneExpr::Const64(u64::MAX), b) => b,
        (WordLcnfBinOp::And64, a, MembraneExpr::Const64(0)) if a.is_pure_no_lut() => MembraneExpr::Const64(0),
        (WordLcnfBinOp::And64, a, MembraneExpr::Const64(u64::MAX)) => a,
        (WordLcnfBinOp::Or64, MembraneExpr::Const64(0), b) => b,
        (WordLcnfBinOp::Or64, MembraneExpr::Const64(u64::MAX), b) if b.is_pure_no_lut() => {
            MembraneExpr::Const64(u64::MAX)
        }
        (WordLcnfBinOp::Or64, a, MembraneExpr::Const64(0)) => a,
        (WordLcnfBinOp::Or64, a, MembraneExpr::Const64(u64::MAX)) if a.is_pure_no_lut() => {
            MembraneExpr::Const64(u64::MAX)
        }
        (WordLcnfBinOp::Xor64, MembraneExpr::Const64(0), b) => b,
        (WordLcnfBinOp::Xor64, a, MembraneExpr::Const64(0)) => a,
        (op, a, b) => MembraneExpr::bin_op(op, a, b),
    }
}

fn fold_shift_op(op: WordLcnfShiftOp, src: MembraneExpr, amt: usize) -> MembraneExpr {
    match src {
        MembraneExpr::Const64(a) => MembraneExpr::Const64(op.eval(a, amt)),
        e if amt % 64 == 0 => e,
        e => MembraneExpr::shift_op(op, e, amt),
    }
}

/// **1st Futamura Specializer (`specialize_membrane_expr`)**:
/// Specializes ONLY on `public_policy_static` (`PubPolicy` tier). `HiddenState` (`PrivFrozen`)
/// and `Hole` (`DynHole`) remain strictly opaque symbolic wires!
pub fn specialize_membrane_expr(
    tables: &[Vec<u64>],
    public_policy_static: &[u64],
    expr: &MembraneExpr,
) -> MembraneExpr {
    match expr {
        MembraneExpr::PubStatic(i) => {
            MembraneExpr::Const64(public_policy_static.get(*i).copied().unwrap_or(0))
        }
        MembraneExpr::HiddenState(i) => MembraneExpr::HiddenState(*i),
        MembraneExpr::Hole(i) => MembraneExpr::Hole(*i),
        MembraneExpr::Const64(v) => MembraneExpr::Const64(*v),
        MembraneExpr::BinOp(op, a, b) => {
            let a_s = specialize_membrane_expr(tables, public_policy_static, a);
            let b_s = specialize_membrane_expr(tables, public_policy_static, b);
            fold_bin_op(*op, a_s, b_s)
        }
        MembraneExpr::ShiftOp(op, a, k) => {
            let a_s = specialize_membrane_expr(tables, public_policy_static, a);
            fold_shift_op(*op, a_s, *k)
        }
        MembraneExpr::Gamma { cond, when_true, when_false } => {
            let c_s = specialize_membrane_expr(tables, public_policy_static, cond);
            let t_s = specialize_membrane_expr(tables, public_policy_static, when_true);
            let f_s = specialize_membrane_expr(tables, public_policy_static, when_false);
            match c_s {
                MembraneExpr::Const64(cv) => {
                    if cv != 0 {
                        t_s
                    } else {
                        f_s
                    }
                }
                other => MembraneExpr::gamma(other, t_s, f_s),
            }
        }
        MembraneExpr::LutLookup { table_id, idx } => {
            let i_s = specialize_membrane_expr(tables, public_policy_static, idx);
            match i_s {
                MembraneExpr::Const64(kv) if lut_in_bounds(tables, *table_id, kv) => {
                    MembraneExpr::Const64(lut_read(tables, *table_id, kv))
                }
                other => MembraneExpr::lut_lookup(*table_id, other),
            }
        }
    }
}

/// Multi-output `Bushel` membrane specification across the three input tiers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BushelMembraneSpec {
    pub num_pub_static: usize,
    pub num_hidden_state: usize,
    pub num_holes: usize,
    pub outputs: Vec<MembraneExpr>,
}

impl BushelMembraneSpec {
    pub fn eval(
        &self,
        tables: &[Vec<u64>],
        pub_static: &[u64],
        hidden: &[u64],
        holes: &[u64],
    ) -> Vec<u64> {
        self.outputs.iter().map(|e| e.eval(tables, pub_static, hidden, holes)).collect()
    }

    pub fn lut_safe(
        &self,
        tables: &[Vec<u64>],
        pub_static: &[u64],
        hidden: &[u64],
        holes: &[u64],
    ) -> bool {
        self.outputs.iter().all(|e| e.lut_safe(tables, pub_static, hidden, holes))
    }

    pub fn gate_count(&self) -> usize {
        self.outputs.iter().map(MembraneExpr::gate_count).sum()
    }

    pub fn lut_count(&self) -> usize {
        self.outputs.iter().map(MembraneExpr::lut_count).sum()
    }
}

/// Encode `"MEMBRANE_V1" || hidden_owner_state_le || membrane_salt_le` (`11 + 8*k + 32` bytes).
pub fn encode_membrane_preimage(hidden_owner_state: &[u64], membrane_salt: &[u64; 4]) -> Vec<u8> {
    let mut out = Vec::with_capacity(MEMBRANE_TAG.len() + 8 * (hidden_owner_state.len() + 4));
    out.extend_from_slice(MEMBRANE_TAG);
    for &w in hidden_owner_state {
        out.extend_from_slice(&w.to_le_bytes());
    }
    for &s in membrane_salt {
        out.extend_from_slice(&s.to_le_bytes());
    }
    out
}

/// Compute salted 50-byte `Digest50` commitment:
/// `C_membrane = TurboShake12("MEMBRANE_V1" || hidden_owner_state || membrane_salt, DOMAIN_MEMBRANE_V1, 50)`.
pub fn commit_membrane_state(hidden_owner_state: &[u64], membrane_salt: &[u64; 4]) -> Digest50 {
    let preimage = encode_membrane_preimage(hidden_owner_state, membrane_salt);
    let mut out = [0u8; DIGEST_BYTES];
    turboshake256(&preimage, DOMAIN_MEMBRANE_V1, &mut out);
    out
}

/// Errors produced during membrane capture, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MembraneError {
    ArityMismatch(&'static str),
    LutOutOfBounds { table_id: usize, idx: u64 },
    /// No Lean-emitted `SLBC` descriptor is pinned for this specialized residual membrane;
    /// pass externally Lean-emitted `SLBC` bytes to [`capture_membrane_with_slbc`].
    UnsupportedResidualShape,
    /// Proof generation, loading, or verification failed inside `dsig_slab::slab_circuit`.
    Circuit(SlabCircuitError),
    Rejected { coprocessor: &'static str, reason: String },
}

// ------------------------------------------------------------------------------------------------
// Pinned Lean-emitted `SLBC` v1 descriptors (`Dsig.Compiler.FutamuraSlabEmit`)
// ------------------------------------------------------------------------------------------------

const SLBC_VAULT_CAVEAT_ACTIVE: &[u8] =
    include_bytes!("../descriptors/futamura_membrane_vault_caveat_active.slbc");
const SLBC_VAULT_CAVEAT_FLOOR200: &[u8] =
    include_bytes!("../descriptors/futamura_membrane_vault_caveat_floor200.slbc");
const SLBC_LCNF_MULTIBLOCK_XOR_EQ: &[u8] =
    include_bytes!("../descriptors/futamura_membrane_lcnf_multiblock_xor_eq.slbc");
const SLBC_DARK_FBA_CLEARING_H10: &[u8] =
    include_bytes!("../descriptors/futamura_membrane_dark_fba_h10.slbc");

/// Tables and expressions of the canonical Lean-emitted vault caveat.
pub fn canonical_vault_caveat_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
    let tables = vec![vec![5, 10, 25, 50], vec![1, 2, 3, 5]];
    let masked_tier = MembraneExpr::bin_op(
        WordLcnfBinOp::And64,
        MembraneExpr::HiddenState(1),
        MembraneExpr::PubStatic(1),
    );
    let mult = MembraneExpr::lut_lookup(1, masked_tier);
    let dyn_fee = MembraneExpr::gamma(
        MembraneExpr::Hole(1),
        MembraneExpr::lut_lookup(0, MembraneExpr::Hole(2)),
        MembraneExpr::Const64(0),
    );
    let scaled_req = MembraneExpr::bin_op(WordLcnfBinOp::Mul64, MembraneExpr::Hole(0), mult);
    let debit = MembraneExpr::bin_op(WordLcnfBinOp::Add64, scaled_req, dyn_fee);
    let half_floor = MembraneExpr::shift_op(WordLcnfShiftOp::Lsr64, MembraneExpr::PubStatic(2), 1);
    let avail = MembraneExpr::bin_op(WordLcnfBinOp::Sub64, MembraneExpr::HiddenState(0), half_floor);
    let ok = MembraneExpr::bin_op(WordLcnfBinOp::Ltu64, debit.clone(), avail);
    let dead_arm = MembraneExpr::bin_op(
        WordLcnfBinOp::Xor64,
        MembraneExpr::lut_lookup(0, MembraneExpr::Const64(999)),
        MembraneExpr::HiddenState(0),
    );
    let policy_out = MembraneExpr::gamma(MembraneExpr::PubStatic(0), dead_arm, ok);
    let spec = BushelMembraneSpec {
        num_pub_static: 3,
        num_hidden_state: 2,
        num_holes: 3,
        outputs: vec![policy_out, debit],
    };
    (tables, spec)
}

fn canonical_lcnf_multiblock_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
    let expr = MembraneExpr::bin_op(
        WordLcnfBinOp::Eq64,
        MembraneExpr::bin_op(WordLcnfBinOp::Xor64, MembraneExpr::HiddenState(0), MembraneExpr::Hole(0)),
        MembraneExpr::PubStatic(0),
    );
    (
        vec![],
        BushelMembraneSpec {
            num_pub_static: 1,
            num_hidden_state: 14,
            num_holes: 1,
            outputs: vec![expr],
        },
    )
}

/// 10-hole Dark FBA uniform-price clearing membrane matching
/// `Dsig.Compiler.DarkFbaMembraneEmit.darkFbaClearingSpec` (`pub_static = [256]`):
/// - `hidden[0]`: `min_price_minus_1` (`0` for buyers; `ask - 1` for sellers)
/// - `hidden[1]`: `max_price_plus_1` (`bid + 1` for buyers; `u64::MAX` for sellers)
/// - `holes[0..10]`: `dark_clearing_vector` (`[price, tick, volume, auction_id[0..7]]`)
pub fn canonical_dark_fba_clearing_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
    let lo_ok = MembraneExpr::bin_op(
        WordLcnfBinOp::Ltu64,
        MembraneExpr::HiddenState(0),
        MembraneExpr::Hole(0),
    );
    let hi_ok = MembraneExpr::bin_op(
        WordLcnfBinOp::Ltu64,
        MembraneExpr::Hole(0),
        MembraneExpr::HiddenState(1),
    );
    let tick_ok = MembraneExpr::bin_op(
        WordLcnfBinOp::Ltu64,
        MembraneExpr::Hole(1),
        MembraneExpr::PubStatic(0),
    );
    let vol_ok = MembraneExpr::bin_op(
        WordLcnfBinOp::Ltu64,
        MembraneExpr::Const64(0),
        MembraneExpr::Hole(2),
    );
    let ok = MembraneExpr::bin_op(
        WordLcnfBinOp::And64,
        MembraneExpr::bin_op(WordLcnfBinOp::And64, lo_ok, hi_ok),
        MembraneExpr::bin_op(WordLcnfBinOp::And64, tick_ok, vol_ok),
    );
    let cleared_quote =
        MembraneExpr::bin_op(WordLcnfBinOp::Mul64, MembraneExpr::Hole(0), MembraneExpr::Hole(2));
    (
        vec![],
        BushelMembraneSpec {
            num_pub_static: 1,
            num_hidden_state: 2,
            num_holes: 10,
            outputs: vec![ok, cleared_quote],
        },
    )
}

fn lookup_pinned_residual_slbc(
    tables: &[Vec<u64>],
    num_hidden_state: usize,
    num_holes: usize,
    residual_outputs: &[MembraneExpr],
) -> Option<&'static [u8]> {
    let (vt, vs) = canonical_vault_caveat_spec();
    let (lt, ls) = canonical_lcnf_multiblock_spec();
    let (dt, ds) = canonical_dark_fba_clearing_spec();
    let target_xor = 0x1000_0000_0000_0000u64 ^ 0xDEAD_BEEF_CAFE_BABEu64;

    let candidates: [(&[Vec<u64>], &BushelMembraneSpec, &[u64], &'static [u8]); 4] = [
        (&vt, &vs, &[0u64, 0x3, 100], SLBC_VAULT_CAVEAT_ACTIVE),
        (&vt, &vs, &[0u64, 0x3, 200], SLBC_VAULT_CAVEAT_FLOOR200),
        (&lt, &ls, &[target_xor], SLBC_LCNF_MULTIBLOCK_XOR_EQ),
        (&dt, &ds, &[256u64], SLBC_DARK_FBA_CLEARING_H10),
    ];

    for (cand_tables, cand_spec, cand_pub, slbc) in candidates {
        if tables == cand_tables
            && num_hidden_state == cand_spec.num_hidden_state
            && num_holes == cand_spec.num_holes
        {
            let cand_res: Vec<MembraneExpr> = cand_spec
                .outputs
                .iter()
                .map(|e| specialize_membrane_expr(cand_tables, cand_pub, e))
                .collect();
            if residual_outputs == cand_res.as_slice() {
                return Some(slbc);
            }
        }
    }
    None
}

// ------------------------------------------------------------------------------------------------
// Pure witness-packing helpers (mirroring `Dsig.Compiler.FutamuraSlabEmit` word allocation)
// ------------------------------------------------------------------------------------------------

fn flatten_tables(tables: &[Vec<u64>]) -> (Vec<usize>, Vec<usize>, Vec<u64>, usize) {
    let mut offsets = Vec::with_capacity(tables.len());
    let mut lengths = Vec::with_capacity(tables.len());
    let mut flat = Vec::new();
    for t in tables {
        offsets.push(flat.len());
        lengths.push(t.len());
        flat.extend_from_slice(t);
    }
    let min_len = flat.len().max(4).next_power_of_two();
    let mut log_k = min_len.trailing_zeros() as usize;
    if log_k % 2 == 1 {
        log_k += 1;
    }
    flat.resize(1usize << log_k, 0);
    (offsets, lengths, flat, log_k)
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

#[allow(clippy::too_many_arguments)]
fn pack_expr_witness(
    w: &mut Vec<u64>,
    expr: &MembraneExpr,
    num_hidden: usize,
    num_holes: usize,
    table_offsets: &[usize],
    table_lengths: &[usize],
    flat_tables: &[u64],
    en_word: Option<usize>,
    allow_oob_lut: bool,
) -> Result<usize, MembraneError> {
    match expr {
        MembraneExpr::PubStatic(_) => Ok(push_word(w, 0)),
        MembraneExpr::HiddenState(i) => {
            if *i < num_hidden {
                Ok(*i)
            } else {
                Ok(push_word(w, 0))
            }
        }
        MembraneExpr::Hole(i) => {
            if *i < num_holes {
                Ok(num_hidden + 4 + *i)
            } else {
                Ok(push_word(w, 0))
            }
        }
        MembraneExpr::Const64(v) => Ok(push_word(w, *v)),
        MembraneExpr::BinOp(op, a, b) => {
            let wa = pack_expr_witness(
                w, a, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, en_word, allow_oob_lut,
            )?;
            let wb = pack_expr_witness(
                w, b, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, en_word, allow_oob_lut,
            )?;
            match op {
                WordLcnfBinOp::Add64 => Ok(push_word(w, w[wa].wrapping_add(w[wb]))),
                WordLcnfBinOp::Sub64 => Ok(push_word(w, w[wa].wrapping_sub(w[wb]))),
                WordLcnfBinOp::Mul64 => {
                    let prod = u128::from(w[wa]) * u128::from(w[wb]);
                    let lo = push_word(w, prod as u64);
                    push_word(w, (prod >> 64) as u64);
                    Ok(lo)
                }
                WordLcnfBinOp::And64 => Ok(push_word(w, w[wa] & w[wb])),
                WordLcnfBinOp::Or64 => Ok(push_word(w, w[wa] | w[wb])),
                WordLcnfBinOp::Xor64 => Ok(push_word(w, w[wa] ^ w[wb])),
                WordLcnfBinOp::Ltu64 => {
                    let c = compute_borrow_word(w[wa], w[wb]);
                    push_word(w, c);
                    Ok(push_word(w, c >> 63))
                }
                WordLcnfBinOp::Eq64 => {
                    let c = compute_borrow_word(0, w[wa] ^ w[wb]);
                    push_word(w, c);
                    Ok(push_word(w, (c >> 63) ^ 1))
                }
            }
        }
        MembraneExpr::ShiftOp(op, a, k) => {
            let wa = pack_expr_witness(
                w, a, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, en_word, allow_oob_lut,
            )?;
            Ok(push_word(w, op.eval(w[wa], *k)))
        }
        MembraneExpr::Gamma { cond, when_true, when_false } => {
            let wc = pack_expr_witness(
                w, cond, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, en_word, allow_oob_lut,
            )?;
            let c = compute_borrow_word(0, w[wc]);
            push_word(w, c);
            let nz_bit = push_word(w, c >> 63);
            let nz_mask = push_word(w, ((c as i64) >> 63) as u64);
            let (en_t, en_f) = match en_word {
                None => (nz_bit, push_word(w, w[nz_bit] ^ 1)),
                Some(en) => {
                    let et = push_word(w, w[en] & w[nz_bit]);
                    let ef = push_word(w, w[en] & (w[nz_bit] ^ 1));
                    (et, ef)
                }
            };
            let wt = pack_expr_witness(
                w, when_true, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, Some(en_t),
                allow_oob_lut,
            )?;
            let wf = pack_expr_witness(
                w, when_false, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, Some(en_f),
                allow_oob_lut,
            )?;
            let out = w[wf] ^ (w[nz_mask] & (w[wt] ^ w[wf]));
            Ok(push_word(w, out))
        }
        MembraneExpr::LutLookup { table_id, idx } => {
            let w_idx = pack_expr_witness(
                w, idx, num_hidden, num_holes, table_offsets, table_lengths, flat_tables, en_word, allow_oob_lut,
            )?;
            let tbl_len = table_lengths.get(*table_id).copied().unwrap_or(0) as u64;
            let tbl_off = table_offsets.get(*table_id).copied().unwrap_or(0) as u64;
            let c = compute_borrow_word(w[w_idx], tbl_len);
            push_word(w, c);
            let in_bounds = push_word(w, c >> 63);
            let active = en_word.map_or(true, |en| (w[en] & 1) == 1);
            if !allow_oob_lut && active && w[in_bounds] == 0 {
                return Err(MembraneError::LutOutOfBounds { table_id: *table_id, idx: w[w_idx] });
            }
            let global_addr = push_word(w, w[w_idx].wrapping_add(tbl_off));
            let eff_addr = match en_word {
                None => global_addr,
                Some(en) => {
                    let mask = push_word(w, 0u64.wrapping_sub(w[en] & 1));
                    let zero_w = push_word(w, 0);
                    let mux_val = w[zero_w] ^ (w[mask] & (w[global_addr] ^ w[zero_w]));
                    push_word(w, mux_val)
                }
            };
            let val = flat_tables.get(w[eff_addr] as usize).copied().unwrap_or(0);
            Ok(push_word(w, val))
        }
    }
}

const MAX_WIRE_EXPR_DEPTH: usize = 64;
const MAX_WIRE_EXPRS: usize = 4096;
const MAX_WIRE_TABLES: usize = 4096;

fn put_membrane_expr(out: &mut WireWriter, expr: &MembraneExpr) {
    match expr {
        MembraneExpr::PubStatic(i) => {
            out.u8(0);
            out.usize(*i);
        }
        MembraneExpr::HiddenState(i) => {
            out.u8(1);
            out.usize(*i);
        }
        MembraneExpr::Hole(i) => {
            out.u8(2);
            out.usize(*i);
        }
        MembraneExpr::Const64(v) => {
            out.u8(3);
            out.u64(*v);
        }
        MembraneExpr::BinOp(op, a, b) => {
            out.u8(4);
            out.u8(match op {
                WordLcnfBinOp::Add64 => 0,
                WordLcnfBinOp::Sub64 => 1,
                WordLcnfBinOp::Mul64 => 2,
                WordLcnfBinOp::And64 => 3,
                WordLcnfBinOp::Or64 => 4,
                WordLcnfBinOp::Xor64 => 5,
                WordLcnfBinOp::Ltu64 => 6,
                WordLcnfBinOp::Eq64 => 7,
            });
            put_membrane_expr(out, a);
            put_membrane_expr(out, b);
        }
        MembraneExpr::ShiftOp(op, a, amt) => {
            out.u8(5);
            out.u8(match op {
                WordLcnfShiftOp::Shl64 => 0,
                WordLcnfShiftOp::Lsr64 => 1,
            });
            put_membrane_expr(out, a);
            out.usize(*amt);
        }
        MembraneExpr::Gamma { cond, when_true, when_false } => {
            out.u8(6);
            put_membrane_expr(out, cond);
            put_membrane_expr(out, when_true);
            put_membrane_expr(out, when_false);
        }
        MembraneExpr::LutLookup { table_id, idx } => {
            out.u8(7);
            out.usize(*table_id);
            put_membrane_expr(out, idx);
        }
    }
}

fn get_membrane_expr(r: &mut WireReader<'_>, depth: usize) -> Result<MembraneExpr, WireError> {
    if depth > MAX_WIRE_EXPR_DEPTH {
        return Err(WireError::Limit("membrane expression depth"));
    }
    Ok(match r.u8()? {
        0 => MembraneExpr::PubStatic(r.usize()?),
        1 => MembraneExpr::HiddenState(r.usize()?),
        2 => MembraneExpr::Hole(r.usize()?),
        3 => MembraneExpr::Const64(r.u64()?),
        4 => {
            let op = match r.u8()? {
                0 => WordLcnfBinOp::Add64,
                1 => WordLcnfBinOp::Sub64,
                2 => WordLcnfBinOp::Mul64,
                3 => WordLcnfBinOp::And64,
                4 => WordLcnfBinOp::Or64,
                5 => WordLcnfBinOp::Xor64,
                6 => WordLcnfBinOp::Ltu64,
                7 => WordLcnfBinOp::Eq64,
                _ => return Err(WireError::Invalid("membrane binary operator")),
            };
            MembraneExpr::BinOp(
                op,
                Box::new(get_membrane_expr(r, depth + 1)?),
                Box::new(get_membrane_expr(r, depth + 1)?),
            )
        }
        5 => {
            let op = match r.u8()? {
                0 => WordLcnfShiftOp::Shl64,
                1 => WordLcnfShiftOp::Lsr64,
                _ => return Err(WireError::Invalid("membrane shift operator")),
            };
            MembraneExpr::ShiftOp(op, Box::new(get_membrane_expr(r, depth + 1)?), r.usize()?)
        }
        6 => MembraneExpr::Gamma {
            cond: Box::new(get_membrane_expr(r, depth + 1)?),
            when_true: Box::new(get_membrane_expr(r, depth + 1)?),
            when_false: Box::new(get_membrane_expr(r, depth + 1)?),
        },
        7 => MembraneExpr::LutLookup {
            table_id: r.usize()?,
            idx: Box::new(get_membrane_expr(r, depth + 1)?),
        },
        _ => return Err(WireError::Invalid("membrane expression tag")),
    })
}

/// Public verifying key (`vk_residual`) of a captured `1st Futamura` residual `Bushel` membrane.
///
/// Backed directly by the Lean-emitted `SLBC` v1 bytes (`Dsig.Compiler.FutamuraSlabEmit`),
/// guaranteed **100% independent** of `hidden_owner_state` and `membrane_salt`!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResidualCircuitVk {
    pub num_hidden_state: usize,
    pub num_holes: usize,
    pub residual_outputs: Vec<MembraneExpr>,
    pub tables: Vec<Vec<u64>>,
    pub flat_tables: Vec<u64>,
    pub lut_log_k: usize,
    pub gate_count: usize,
    pub lut_count: usize,
    table_offsets: Vec<usize>,
    table_lengths: Vec<usize>,
    slbc_bytes: Vec<u8>,
    circuit: LoadedSlabCircuit,
    pub vk_digest: Digest50,
}

impl ResidualCircuitVk {
    /// Canonical Lean-emitted `SLBC` v1 bytes of the residual circuit (independent of hidden state).
    pub fn to_bytes(&self) -> Vec<u8> {
        self.slbc_bytes.clone()
    }

    /// Canonical bounded `RSV1` encoding. Derived circuit, digest, table and cost fields are
    /// recomputed on decoding rather than trusted from the wire.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"RSV1");
        out.usize(self.num_hidden_state);
        out.usize(self.num_holes);
        out.u32(u32::try_from(self.residual_outputs.len()).expect("residual output count fits u32"));
        for expr in &self.residual_outputs {
            put_membrane_expr(&mut out, expr);
        }
        out.u32(u32::try_from(self.tables.len()).expect("residual table count fits u32"));
        for table in &self.tables {
            out.u32(u32::try_from(table.len()).expect("residual table length fits u32"));
            out.words(table);
        }
        out.blob(&self.slbc_bytes);
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"RSV1" {
            return Err(WireError::Invalid("residual verification-key magic"));
        }
        let num_hidden_state = r.usize()?;
        let num_holes = r.usize()?;
        let n_outputs = r.count(1, MAX_WIRE_EXPRS)?;
        let mut residual_outputs = Vec::with_capacity(n_outputs);
        for _ in 0..n_outputs {
            residual_outputs.push(get_membrane_expr(&mut r, 0)?);
        }
        let n_tables = r.count(4, MAX_WIRE_TABLES)?;
        let mut tables = Vec::with_capacity(n_tables);
        for _ in 0..n_tables {
            let n = r.count(8, MAX_WIRE_BYTES / 8)?;
            tables.push(r.words(n)?);
        }
        let slbc_bytes = r.blob(MAX_WIRE_BYTES)?.to_vec();
        r.end()?;
        let circuit = LoadedSlabCircuit::from_slbc_bytes(&slbc_bytes).map_err(WireError::nested)?;
        let vk_digest = *circuit.digest50();
        let gate_count = residual_outputs.iter().map(MembraneExpr::gate_count).sum();
        let lut_count = residual_outputs.iter().map(MembraneExpr::lut_count).sum();
        let (table_offsets, table_lengths, flat_tables, lut_log_k) = flatten_tables(&tables);
        let vk = Self {
            num_hidden_state,
            num_holes,
            residual_outputs,
            tables,
            flat_tables,
            lut_log_k,
            gate_count,
            lut_count,
            table_offsets,
            table_lengths,
            slbc_bytes,
            circuit,
            vk_digest,
        };
        if vk.to_wire_bytes() != bytes {
            return Err(WireError::Invalid("non-canonical residual verification key"));
        }
        Ok(vk)
    }

    /// Borrow the underlying decoded Lean-emitted `SLBC` v1 circuit.
    pub fn slab_circuit(&self) -> &LoadedSlabCircuit {
        &self.circuit
    }

    /// Evaluate the specialized residual circuit directly on `(hidden, holes)`.
    pub fn eval_residual(&self, hidden: &[u64], holes: &[u64]) -> Vec<u64> {
        self.residual_outputs.iter().map(|e| e.eval(&self.tables, &[], hidden, holes)).collect()
    }

    /// Check guarded `SelfShout` LUT safety on the specialized residual circuit.
    pub fn lut_safe_residual(&self, hidden: &[u64], holes: &[u64]) -> bool {
        self.residual_outputs.iter().all(|e| e.lut_safe(&self.tables, &[], hidden, holes))
    }

    /// Pack witness words matching `Dsig.Compiler.FutamuraSlabEmit.compileResidualMembraneToSlab`.
    fn pack_witness(
        &self,
        hidden_owner_state: &[u64],
        membrane_salt: &[u64; 4],
        counterparty_holes: &[u64],
        allow_oob_lut: bool,
    ) -> Result<(Vec<u64>, Vec<u64>), MembraneError> {
        let mut w = Vec::with_capacity(self.circuit.num_words());
        w.extend_from_slice(hidden_owner_state);
        w.extend_from_slice(membrane_salt);
        w.extend_from_slice(counterparty_holes);

        // Multi-block RFC 9861 `TurboShake12` sponge matching `emitMembraneCommitmentSponge`.
        let preimage = encode_membrane_preimage(hidden_owner_state, membrane_salt);
        let num_blocks = preimage.len() / 136 + 1;
        let mut padded = vec![0u8; num_blocks * 136];
        padded[..preimage.len()].copy_from_slice(&preimage);
        padded[preimage.len()] ^= DOMAIN_MEMBRANE_V1;
        padded[num_blocks * 136 - 1] ^= 0x80;

        let mut st = [0u64; 25];
        for blk in 0..num_blocks {
            let blk_bytes = &padded[blk * 136..(blk + 1) * 136];
            for lane in 0..17 {
                st[lane] ^= u64::from_le_bytes(blk_bytes[8 * lane..8 * lane + 8].try_into().unwrap());
            }
            w.extend_from_slice(&st);
            for r_idx in 0..12 {
                keccak_round(&mut st, RC[12 + r_idx]);
                w.extend_from_slice(&st);
            }
        }
        push_word(&mut w, st[6] & 0xFFFF);

        // Residual output expressions matching `emitMembraneOutputs`.
        let mut outputs = Vec::with_capacity(self.residual_outputs.len());
        for expr in &self.residual_outputs {
            let out_idx = pack_expr_witness(
                &mut w,
                expr,
                self.num_hidden_state,
                self.num_holes,
                &self.table_offsets,
                &self.table_lengths,
                &self.flat_tables,
                None,
                allow_oob_lut,
            )?;
            outputs.push(w[out_idx]);
        }

        Ok((w, outputs))
    }
}

/// Captured two-boundary `1st Futamura` `Bushel` membrane:
/// publish `(vk_residual, c_membrane)` and keep `(hidden_owner_state, membrane_salt)` private!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapturedMembrane {
    pub vk_residual: ResidualCircuitVk,
    pub c_membrane: Digest50,
    hidden_owner_state: Vec<u64>,
    membrane_salt: [u64; 4],
}

impl CapturedMembrane {
    pub fn hidden_owner_state(&self) -> &[u64] {
        &self.hidden_owner_state
    }

    pub fn membrane_salt(&self) -> &[u64; 4] {
        &self.membrane_salt
    }
}

/// Public statement verified by [`verify_membrane_fill`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembraneFillStatement {
    pub vk_digest: Digest50,
    pub c_membrane: Digest50,
    pub counterparty_holes: Vec<u64>,
    pub outputs: Vec<u64>,
}

impl MembraneFillStatement {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.vk_digest);
        out.extend_from_slice(&self.c_membrane);
        out.extend_from_slice(&(self.counterparty_holes.len() as u64).to_le_bytes());
        for &h in &self.counterparty_holes {
            out.extend_from_slice(&h.to_le_bytes());
        }
        out.extend_from_slice(&(self.outputs.len() as u64).to_le_bytes());
        for &o in &self.outputs {
            out.extend_from_slice(&o.to_le_bytes());
        }
        out
    }
}

/// Zero-knowledge hiding `ZkSlab` proof of a counterparty membrane fill.
pub type MembraneFillProof = SlabCircuitProof;

fn membrane_pub_io(stmt: &MembraneFillStatement) -> Vec<u64> {
    let mut out = Vec::with_capacity(stmt.counterparty_holes.len() + 7 + stmt.outputs.len());
    out.extend_from_slice(&stmt.counterparty_holes);
    out.extend_from_slice(&digest50_to_words(&stmt.c_membrane));
    out.extend_from_slice(&stmt.outputs);
    out
}

fn membrane_context(stmt: &MembraneFillStatement) -> Vec<u8> {
    [PROTOCOL_MEMBRANE, &stmt.to_bytes()].concat()
}

/// Capture a two-boundary `1st Futamura` residual `Bushel` membrane backed by caller-supplied
/// Lean-emitted `SLBC` v1 bytes (`Dsig.Compiler.FutamuraSlabEmit.encodeResidualMembraneSlbc`).
pub fn capture_membrane_with_slbc(
    tables: &[Vec<u64>],
    spec: &BushelMembraneSpec,
    public_policy_static: &[u64],
    slbc_bytes: &[u8],
    hidden_owner_state: &[u64],
    membrane_salt: [u64; 4],
) -> Result<CapturedMembrane, MembraneError> {
    if public_policy_static.len() != spec.num_pub_static {
        return Err(MembraneError::ArityMismatch("public_policy_static length mismatch"));
    }
    if hidden_owner_state.len() != spec.num_hidden_state {
        return Err(MembraneError::ArityMismatch("hidden_owner_state length mismatch"));
    }

    let residual_outputs: Vec<MembraneExpr> = spec
        .outputs
        .iter()
        .map(|e| specialize_membrane_expr(tables, public_policy_static, e))
        .collect();
    let gate_count: usize = residual_outputs.iter().map(MembraneExpr::gate_count).sum();
    let lut_count: usize = residual_outputs.iter().map(MembraneExpr::lut_count).sum();
    let (table_offsets, table_lengths, flat_tables, lut_log_k) = flatten_tables(tables);

    let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc_bytes).map_err(MembraneError::Circuit)?;
    let vk_digest = *circuit.digest50();
    let vk_residual = ResidualCircuitVk {
        num_hidden_state: spec.num_hidden_state,
        num_holes: spec.num_holes,
        residual_outputs,
        tables: tables.to_vec(),
        flat_tables,
        lut_log_k,
        gate_count,
        lut_count,
        table_offsets,
        table_lengths,
        slbc_bytes: slbc_bytes.to_vec(),
        circuit,
        vk_digest,
    };

    let c_membrane = commit_membrane_state(hidden_owner_state, &membrane_salt);
    Ok(CapturedMembrane {
        vk_residual,
        c_membrane,
        hidden_owner_state: hidden_owner_state.to_vec(),
        membrane_salt,
    })
}

/// **Capture a Two-Boundary `1st Futamura` Residual `Bushel` Membrane (`capture_membrane`)**:
///
/// 1. Specializes `spec` ONLY on `public_policy_static` (`PubPolicy` tier) via 1st Futamura
///    partial evaluation and loads the matching Lean-emitted `SLBC` v1 residual circuit
///    `vk_residual` (100% independent of `hidden_owner_state` and `membrane_salt`);
/// 2. Commits `hidden_owner_state` + `membrane_salt` into the salted 50-byte `Digest50`
///    commitment `C_membrane = TurboShake12("MEMBRANE_V1" || hidden_owner_state || membrane_salt)`.
pub fn capture_membrane(
    tables: &[Vec<u64>],
    spec: &BushelMembraneSpec,
    public_policy_static: &[u64],
    hidden_owner_state: &[u64],
    membrane_salt: [u64; 4],
) -> Result<CapturedMembrane, MembraneError> {
    if public_policy_static.len() != spec.num_pub_static {
        return Err(MembraneError::ArityMismatch("public_policy_static length mismatch"));
    }
    if hidden_owner_state.len() != spec.num_hidden_state {
        return Err(MembraneError::ArityMismatch("hidden_owner_state length mismatch"));
    }

    let residual_outputs: Vec<MembraneExpr> = spec
        .outputs
        .iter()
        .map(|e| specialize_membrane_expr(tables, public_policy_static, e))
        .collect();
    let slbc_bytes = lookup_pinned_residual_slbc(tables, spec.num_hidden_state, spec.num_holes, &residual_outputs)
        .ok_or(MembraneError::UnsupportedResidualShape)?;
    capture_membrane_with_slbc(tables, spec, public_policy_static, slbc_bytes, hidden_owner_state, membrane_salt)
}

/// Prove a counterparty membrane fill under an explicit [`ZkPcsMode`] via `dsig_slab::slab_circuit`.
pub fn prove_membrane_fill_with_mode(
    captured: &CapturedMembrane,
    counterparty_holes: &[u64],
    profile: BinZkProfile,
    mode: ZkPcsMode,
    seed: [u8; 32],
) -> Result<(MembraneFillStatement, MembraneFillProof), MembraneError> {
    let vk = &captured.vk_residual;
    if counterparty_holes.len() != vk.num_holes {
        return Err(MembraneError::ArityMismatch("counterparty_holes length mismatch"));
    }
    let (witness, outputs) =
        vk.pack_witness(&captured.hidden_owner_state, &captured.membrane_salt, counterparty_holes, false)?;
    let stmt = MembraneFillStatement {
        vk_digest: vk.vk_digest,
        c_membrane: captured.c_membrane,
        counterparty_holes: counterparty_holes.to_vec(),
        outputs,
    };
    let pub_io = membrane_pub_io(&stmt);
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/residual_membrane/fresh-seed/v1", seed)
        .map_err(|e| MembraneError::Rejected {
            coprocessor: "rng",
            reason: format!("operating-system entropy unavailable: {e}"),
        })?;
    let mut rng = XofRng::from_seed(fresh);
    let proof = prove_slab_circuit(&vk.circuit, &pub_io, &witness, &membrane_context(&stmt), profile, mode, &mut rng)
        .map_err(MembraneError::Circuit)?;
    Ok((stmt, proof))
}

/// Verify a counterparty membrane fill proof under an explicit [`ZkPcsMode`] via `dsig_slab::slab_circuit`.
pub fn verify_membrane_fill_with_mode(
    vk: &ResidualCircuitVk,
    stmt: &MembraneFillStatement,
    profile: BinZkProfile,
    mode: ZkPcsMode,
    proof: &MembraneFillProof,
) -> Result<(), MembraneError> {
    if stmt.vk_digest != vk.vk_digest {
        return Err(MembraneError::Rejected { coprocessor: "vk", reason: "vk_digest mismatch".into() });
    }
    if stmt.counterparty_holes.len() != vk.num_holes {
        return Err(MembraneError::Rejected {
            coprocessor: "statement",
            reason: "counterparty_holes arity mismatch".into(),
        });
    }
    if stmt.outputs.len() != vk.residual_outputs.len() {
        return Err(MembraneError::Rejected {
            coprocessor: "statement",
            reason: "outputs arity mismatch".into(),
        });
    }
    verify_slab_circuit(&vk.circuit, &membrane_pub_io(stmt), &membrane_context(stmt), profile, mode, proof)
        .map_err(MembraneError::Circuit)
}

/// **Prove a Counterparty Fill Against a Captured Membrane (`prove_membrane_fill`)** over hiding
/// `ZkSlab` (`dsig_slab::slab_circuit`).
pub fn prove_membrane_fill(
    captured: &CapturedMembrane,
    counterparty_holes: &[u64],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(MembraneFillStatement, MembraneFillProof), MembraneError> {
    prove_membrane_fill_with_mode(captured, counterparty_holes, profile, ZkPcsMode::Uniform, seed)
}

/// **Verify a Counterparty Membrane Fill Proof (`verify_membrane_fill`)** against public
/// `(vk_residual, stmt, profile)` over hiding `ZkSlab` (`dsig_slab::slab_circuit`).
pub fn verify_membrane_fill(
    vk: &ResidualCircuitVk,
    stmt: &MembraneFillStatement,
    profile: BinZkProfile,
    proof: &MembraneFillProof,
) -> Result<(), MembraneError> {
    verify_membrane_fill_with_mode(vk, stmt, profile, ZkPcsMode::Uniform, proof)
}

// =================================================================================================
// Expressive `SemDsl` (`SVB6` `.sembook`) + `DRGLINK/BUS/v1` (`commit48`) Residual Membranes
// =================================================================================================

/// Public verifying key (`vk_semdsl`) of a `SemDsl` (`SVB6` `.sembook`) residual membrane.
///
/// Backed by a Lean-emitted `SemVmProgram` book (`PanZk.Zkvm.SemDsl`), guaranteed **100%
/// independent** of the maker's private `initial_arena`, `pre_root`, and `membrane_salt`.
#[derive(Clone, Debug)]
pub struct SemDslMembraneVk {
    pub entry_region: usize,
    pub fuel_limit: u64,
    pub bus_schema: u64,
    pub book_digest: BinDigest,
    pub vk_digest: Digest50,
    sembook_bytes: Vec<u8>,
    program: SemVmProgram,
}

impl PartialEq for SemDslMembraneVk {
    fn eq(&self, other: &Self) -> bool {
        self.entry_region == other.entry_region
            && self.fuel_limit == other.fuel_limit
            && self.bus_schema == other.bus_schema
            && self.book_digest == other.book_digest
            && self.vk_digest == other.vk_digest
            && self.sembook_bytes == other.sembook_bytes
    }
}

impl Eq for SemDslMembraneVk {}

impl SemDslMembraneVk {
    /// Load a Lean-emitted `SVB6` `SemDsl` `.sembook` and pin `(entry_region, fuel_limit, bus_schema)`.
    pub fn from_sembook_bytes(
        sembook_bytes: &[u8],
        entry_region: usize,
        fuel_limit: u64,
        bus_schema: u64,
    ) -> Result<Self, MembraneError> {
        if fuel_limit == 0 {
            return Err(MembraneError::Rejected {
                coprocessor: "semdsl-vk",
                reason: "fuel_limit must be positive".into(),
            });
        }
        let program = SemVmProgram::from_lean_book_bytes(sembook_bytes).map_err(|e| {
            MembraneError::Rejected {
                coprocessor: "semdsl-book",
                reason: format!("SemVmProgram decode failed: {e:?}"),
            }
        })?;
        if entry_region >= program.regions().len() {
            return Err(MembraneError::Rejected {
                coprocessor: "semdsl-vk",
                reason: "entry_region out of bounds".into(),
            });
        }
        let book_digest = *program.book_digest();
        let entry_le = (entry_region as u64).to_le_bytes();
        let fuel_le = fuel_limit.to_le_bytes();
        let schema_le = bus_schema.to_le_bytes();
        let vk_digest = digest50_framed(
            b"panzk-zkvm/semdsl-membrane/vk/v1",
            &[&book_digest, &entry_le, &fuel_le, &schema_le],
        );
        Ok(Self {
            entry_region,
            fuel_limit,
            bus_schema,
            book_digest,
            vk_digest,
            sembook_bytes: sembook_bytes.to_vec(),
            program,
        })
    }

    pub fn sembook_bytes(&self) -> &[u8] {
        &self.sembook_bytes
    }

    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// Canonical bounded `SMV1` wire encoding.
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"SMV1");
        out.usize(self.entry_region);
        out.u64(self.fuel_limit);
        out.u64(self.bus_schema);
        out.blob(&self.sembook_bytes);
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"SMV1" {
            return Err(WireError::Invalid("SemDsl membrane vk magic"));
        }
        let entry_region = r.usize()?;
        let fuel_limit = r.u64()?;
        let bus_schema = r.u64()?;
        let sembook_bytes = r.blob(MAX_WIRE_BYTES)?;
        r.end()?;
        Self::from_sembook_bytes(sembook_bytes, entry_region, fuel_limit, bus_schema)
            .map_err(|_| WireError::Invalid("SemDsl membrane vk decode"))
    }
}

/// Captured two-boundary `SemDsl` residual membrane:
/// publishes `(vk_semdsl, c_membrane)` and keeps `(initial_arena, membrane_salt)` private.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapturedSemDslMembrane {
    pub vk_semdsl: SemDslMembraneVk,
    pub c_membrane: Digest50,
    pub pre_root: [u64; 4],
    initial_arena: Vec<u64>,
    membrane_salt: [u64; 4],
}

impl CapturedSemDslMembrane {
    pub fn initial_arena(&self) -> &[u64] {
        &self.initial_arena
    }

    pub fn membrane_salt(&self) -> &[u64; 4] {
        &self.membrane_salt
    }
}

/// Capture an expressive `SemDsl` (`SVB6`) residual membrane committing `initial_arena` into
/// `C_membrane = TurboShake12("MEMBRANE_V1" || initial_arena || membrane_salt)`.
pub fn capture_semdsl_membrane(
    sembook_bytes: &[u8],
    entry_region: usize,
    fuel_limit: u64,
    bus_schema: u64,
    pre_root: [u64; 4],
    initial_arena: &[u64],
    membrane_salt: [u64; 4],
) -> Result<CapturedSemDslMembrane, MembraneError> {
    let vk_semdsl =
        SemDslMembraneVk::from_sembook_bytes(sembook_bytes, entry_region, fuel_limit, bus_schema)?;
    let c_membrane = commit_membrane_state(initial_arena, &membrane_salt);
    Ok(CapturedSemDslMembrane {
        vk_semdsl,
        c_membrane,
        pre_root,
        initial_arena: initial_arena.to_vec(),
        membrane_salt,
    })
}

/// Public statement of a filled `SemDsl` residual membrane bound to a 48-byte `DRGLINK/BUS/v1`
/// `bus_commit48` ([`BinDigest`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemDslMembraneFillStatement {
    pub vk_digest: Digest50,
    pub c_membrane: Digest50,
    pub bus_schema: u64,
    pub bus_commit48: BinDigest,
    pub sem_statement: SemVmStatement,
}

impl SemDslMembraneFillStatement {
    /// Project into [`MembraneFillStatement`] (`outputs = [1, ret0, settled_root[0..4]]`,
    /// `counterparty_holes = [arg0, arg1]`) for uniform [`crate::co_receipt::HolePredicate`] checks.
    pub fn to_membrane_fill_statement(&self) -> MembraneFillStatement {
        let s = &self.sem_statement;
        MembraneFillStatement {
            vk_digest: self.vk_digest,
            c_membrane: self.c_membrane,
            counterparty_holes: vec![s.arg0, s.arg1],
            outputs: vec![
                u64::from(s.outcome == SemOutcome::Ok),
                s.ret0,
                s.settled_root[0],
                s.settled_root[1],
                s.settled_root[2],
                s.settled_root[3],
            ],
        }
    }

    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = WireWriter::new();
        out.raw(b"SMS1");
        out.raw(&self.vk_digest);
        out.raw(&self.c_membrane);
        out.u64(self.bus_schema);
        out.raw(&self.bus_commit48);
        out.u64(self.sem_statement.entry_region);
        out.u64(self.sem_statement.arg0);
        out.u64(self.sem_statement.arg1);
        out.u64(self.sem_statement.fuel_limit);
        for w in self.sem_statement.pre_root {
            out.u64(w);
        }
        out.u64(self.sem_statement.ret0);
        out.u64(self.sem_statement.fuel_out);
        out.u64(self.sem_statement.outcome as u64);
        for w in self.sem_statement.settled_root {
            out.u64(w);
        }
        out.finish()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"SMS1" {
            return Err(WireError::Invalid("SemDsl membrane statement magic"));
        }
        let vk_digest = r.arr()?;
        let c_membrane = r.arr()?;
        let bus_schema = r.u64()?;
        let bus_commit48: [u8; BIN_DIGEST_BYTES] = r.arr()?;
        let entry_region = r.u64()?;
        let arg0 = r.u64()?;
        let arg1 = r.u64()?;
        let fuel_limit = r.u64()?;
        let pre_root = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
        let ret0 = r.u64()?;
        let fuel_out = r.u64()?;
        let outcome = SemOutcome::from_u64(r.u64()?)
            .ok_or(WireError::Invalid("SemDsl membrane SemOutcome"))?;
        let settled_root = [r.u64()?, r.u64()?, r.u64()?, r.u64()?];
        r.end()?;
        Ok(Self {
            vk_digest,
            c_membrane,
            bus_schema,
            bus_commit48,
            sem_statement: SemVmStatement {
                entry_region,
                arg0,
                arg1,
                fuel_limit,
                pre_root,
                ret0,
                fuel_out,
                outcome,
                settled_root,
                args: Vec::new(),
                outs: Vec::new(),
            },
        })
    }
}

/// Hiding `SemVmZkProof` (`SVZ7`) of a counterparty `SemDsl` residual membrane fill.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemDslMembraneFillProof {
    pub zk_proof: SemVmZkProof,
}

impl SemDslMembraneFillProof {
    pub fn to_wire_bytes(&self) -> Vec<u8> {
        self.zk_proof.to_bytes()
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, WireError> {
        SemVmZkProof::from_bytes(bytes)
            .map(|zk_proof| Self { zk_proof })
            .ok_or(WireError::Invalid("SemDsl membrane SemVmZkProof"))
    }
}

/// Execute and prove a hiding `SemDsl` residual membrane fill, binding `settled_root` into a
/// 48-byte `DRGLINK/BUS/v1` commitment (`bus_commit256_to_digest48`).
pub fn prove_semdsl_membrane_fill(
    captured: &CapturedSemDslMembrane,
    arg0: u64,
    arg1: u64,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(SemDslMembraneFillStatement, SemDslMembraneFillProof), MembraneError> {
    let vk = &captured.vk_semdsl;
    let exec = vk
        .program
        .execute(
            vk.entry_region as u64,
            arg0,
            arg1,
            vk.fuel_limit,
            captured.pre_root,
            captured.initial_arena.clone(),
        )
        .map_err(|e: SemVmError| MembraneError::Rejected {
            coprocessor: "semdsl-exec",
            reason: format!("{e:?}"),
        })?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(MembraneError::Rejected {
            coprocessor: "semdsl-outcome",
            reason: format!("SemDsl membrane trapped or ran out of fuel: {:?}", exec.statement.outcome),
        });
    }
    let fresh = crate::fresh_zk_seed(b"panzk-zkvm/semdsl_membrane/fresh-seed/v1", seed).map_err(|e| {
        MembraneError::Rejected {
            coprocessor: "rng",
            reason: format!("operating-system entropy unavailable: {e}"),
        }
    })?;
    let zk_proof = vk
        .program
        .prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile), fresh))
        .map_err(|e| MembraneError::Rejected {
            coprocessor: "semdsl-prove",
            reason: format!("{e:?}"),
        })?;
    let bus_commit48 =
        crate::bus_commit256_to_digest48(vk.bus_schema, exec.statement.settled_root);
    let stmt = SemDslMembraneFillStatement {
        vk_digest: vk.vk_digest,
        c_membrane: captured.c_membrane,
        bus_schema: vk.bus_schema,
        bus_commit48,
        sem_statement: exec.statement,
    };
    Ok((stmt, SemDslMembraneFillProof { zk_proof }))
}

/// Verify a hiding `SemDsl` residual membrane fill proof and its 48-byte `DRGLINK/BUS/v1` binding.
pub fn verify_semdsl_membrane_fill(
    vk: &SemDslMembraneVk,
    stmt: &SemDslMembraneFillStatement,
    profile: BinZkProfile,
    proof: &SemDslMembraneFillProof,
) -> Result<(), MembraneError> {
    if stmt.vk_digest != vk.vk_digest {
        return Err(MembraneError::Rejected {
            coprocessor: "semdsl-vk",
            reason: "vk_digest mismatch".into(),
        });
    }
    if stmt.bus_schema != vk.bus_schema {
        return Err(MembraneError::Rejected {
            coprocessor: "semdsl-bus",
            reason: "bus_schema mismatch".into(),
        });
    }
    let s = &stmt.sem_statement;
    if s.entry_region != vk.entry_region as u64 || s.fuel_limit != vk.fuel_limit {
        return Err(MembraneError::Rejected {
            coprocessor: "semdsl-statement",
            reason: "entry_region or fuel_limit mismatch".into(),
        });
    }
    if s.outcome != SemOutcome::Ok {
        return Err(MembraneError::Rejected {
            coprocessor: "semdsl-outcome",
            reason: "SemDsl membrane outcome is not Ok".into(),
        });
    }
    let expected_commit48 = crate::bus_commit256_to_digest48(vk.bus_schema, s.settled_root);
    if stmt.bus_commit48 != expected_commit48 {
        return Err(MembraneError::Rejected {
            coprocessor: "semdsl-bus",
            reason: "bus_commit48 does not match settled_root".into(),
        });
    }
    vk.program
        .verify(s, &proof.zk_proof, &SemHidingPolicy::new(profile))
        .map_err(|e| MembraneError::Rejected {
            coprocessor: "semdsl-verify",
            reason: format!("{e:?}"),
        })
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a realistic `Bushel` vault caveat policy exercising all 64-bit ops, `gamma`,
    /// static public pruning, and guarded dynamic `SelfShout` LUT lookup.
    fn vault_caveat_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
        canonical_vault_caveat_spec()
    }

    #[test]
    fn residual_membrane_zero_meta_leakage_and_shrinkage() {
        let (tables, spec) = vault_caveat_spec();
        let pub_static = [0u64, 0x3, 100];

        // Capture with two wildly different secret owner states (including zeros and equal slots!).
        let cap_zero = capture_membrane(&tables, &spec, &pub_static, &[0, 0], [1, 2, 3, 4]).unwrap();
        let cap_rich = capture_membrane(&tables, &spec, &pub_static, &[10_000, 3], [9, 8, 7, 6]).unwrap();
        let cap_aliased = capture_membrane(&tables, &spec, &pub_static, &[77, 77], [5, 5, 5, 5]).unwrap();

        // CRITICAL PRIVACY LAW: `vk_residual` (the Lean-emitted `SLBC` bytes!) is 100% independent
        // of `hidden_owner_state` and salt!
        assert_eq!(cap_zero.vk_residual.vk_digest, cap_rich.vk_residual.vk_digest);
        assert_eq!(cap_zero.vk_residual.vk_digest, cap_aliased.vk_residual.vk_digest);
        assert_eq!(cap_zero.vk_residual.to_bytes(), cap_rich.vk_residual.to_bytes());
        assert_eq!(cap_zero.vk_residual.to_bytes(), cap_aliased.vk_residual.to_bytes());
        assert_eq!(cap_zero.vk_residual.gate_count, cap_rich.vk_residual.gate_count);
        assert_eq!(cap_zero.vk_residual.lut_count, cap_rich.vk_residual.lut_count);
        let vk_wire = cap_rich.vk_residual.to_wire_bytes();
        assert_eq!(ResidualCircuitVk::from_wire_bytes(&vk_wire).unwrap(), cap_rich.vk_residual);
        let mut trailing = vk_wire.clone();
        trailing.push(0);
        assert!(ResidualCircuitVk::from_wire_bytes(&trailing).is_err());
        assert!(ResidualCircuitVk::from_wire_bytes(&vk_wire[..vk_wire.len() - 1]).is_err());

        // Salted commitments MUST be distinct!
        assert_ne!(cap_zero.c_membrane, cap_rich.c_membrane);
        assert_ne!(cap_rich.c_membrane, cap_aliased.c_membrane);

        // 1st Futamura shrinkage: dead `gamma` arm + static shift `100 >> 1` + dead OOB LUT pruned!
        assert!(
            cap_rich.vk_residual.gate_count < spec.gate_count(),
            "expected Futamura specialization to shrink gate count: {} vs {}",
            cap_rich.vk_residual.gate_count,
            spec.gate_count()
        );
        assert!(
            cap_rich.vk_residual.lut_count < spec.lut_count(),
            "expected dead gamma arm LUT to be pruned: {} vs {}",
            cap_rich.vk_residual.lut_count,
            spec.lut_count()
        );

        // Exact semantic agreement with unspecialized spec!
        for holes in [[50u64, 1, 2], [50, 0, u64::MAX], [5000, 1, 0]] {
            assert_eq!(
                cap_rich.vk_residual.eval_residual(&[10_000, 3], &holes),
                spec.eval(&tables, &pub_static, &[10_000, 3], &holes)
            );
            assert_eq!(
                cap_rich.vk_residual.lut_safe_residual(&[10_000, 3], &holes),
                spec.lut_safe(&tables, &pub_static, &[10_000, 3], &holes)
            );
        }
    }

    #[test]
    fn residual_membrane_zkslab_prove_verify_and_reject_tamper() {
        let (tables, spec) = vault_caveat_spec();
        let pub_static = [0u64, 0x3, 100];
        let hidden = [1000u64, 2]; // balance = 1000, tier = 2 -> mult = tables[1][2] = 3
        let salt = [0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC, 0xDDDD_EEEE_FFFF_0001];

        let captured = capture_membrane(&tables, &spec, &pub_static, &hidden, salt).unwrap();

        // Case 1: Active dynamic LUT (`hole[1] = 1`, `hole[2] = 2 -> fee = 25`):
        // debit = 100 * 3 + 25 = 325 < avail = 1000 - 50 = 950 -> ok = 1.
        let holes_active = [100u64, 1, 2];
        let (stmt, proof) =
            prove_membrane_fill(&captured, &holes_active, BinZkProfile::Everyday80, [0xA1; 32]).unwrap();
        assert_eq!(stmt.outputs, vec![1, 325]);
        verify_membrane_fill(&captured.vk_residual, &stmt, BinZkProfile::Everyday80, &proof).unwrap();

        // Also exercise Standard128 + Uniform PCS mode!
        let (stmt_std, proof_std) = prove_membrane_fill_with_mode(
            &captured,
            &holes_active,
            BinZkProfile::Standard128,
            ZkPcsMode::Uniform,
            [0xA2; 32],
        )
        .unwrap();
        assert_eq!(stmt_std.outputs, vec![1, 325]);
        verify_membrane_fill_with_mode(
            &captured.vk_residual,
            &stmt_std,
            BinZkProfile::Standard128,
            ZkPcsMode::Uniform,
            &proof_std,
        )
        .unwrap();

        // Adversarial checks:
        // (a) Tampered `c_membrane` (wrong hidden owner state commitment) MUST be rejected!
        let mut bad_c = stmt.clone();
        bad_c.c_membrane[0] ^= 1;
        assert!(verify_membrane_fill(&captured.vk_residual, &bad_c, BinZkProfile::Everyday80, &proof).is_err());

        // (b) Forged output MUST be rejected!
        let mut bad_out = stmt.clone();
        bad_out.outputs[0] = 0;
        assert!(verify_membrane_fill(&captured.vk_residual, &bad_out, BinZkProfile::Everyday80, &proof).is_err());

        // (c) Wrong counterparty holes MUST be rejected!
        let mut bad_holes = stmt.clone();
        bad_holes.counterparty_holes[0] = 101;
        assert!(verify_membrane_fill(&captured.vk_residual, &bad_holes, BinZkProfile::Everyday80, &proof).is_err());

        // (d) Profile downgrade / mismatch MUST be rejected!
        assert!(verify_membrane_fill(&captured.vk_residual, &stmt, BinZkProfile::Standard128, &proof).is_err());

        // (e) Cross-circuit proof (different specialized `public_policy_static = [0, 3, 200]`) MUST be rejected!
        let cap_floor200 = capture_membrane(&tables, &spec, &[0u64, 0x3, 200], &hidden, salt).unwrap();
        assert_ne!(cap_floor200.vk_residual.vk_digest, captured.vk_residual.vk_digest);
        assert!(verify_membrane_fill(&cap_floor200.vk_residual, &stmt, BinZkProfile::Everyday80, &proof).is_err());

        // Case 2: Guarded `lutSafe` on inactive dynamic `gamma` branch!
        // `hole[1] = 0` disables the LUT branch, so `hole[2] = u64::MAX` (out of bounds!) SUCCEEDS!
        let holes_inactive_oob = [100u64, 0, u64::MAX];
        let (stmt2, proof2) =
            prove_membrane_fill(&captured, &holes_inactive_oob, BinZkProfile::Everyday80, [0xB2; 32]).unwrap();
        assert_eq!(stmt2.outputs, vec![1, 300]);
        verify_membrane_fill(&captured.vk_residual, &stmt2, BinZkProfile::Everyday80, &proof2).unwrap();

        // Case 3: Out-of-bounds LUT on ACTIVE dynamic `gamma` branch (`hole[1] = 1`, `hole[2] = 99`) MUST FAIL
        // BOTH in honest witness packing AND in the Lean-emitted `SLBC` circuit constraints!
        let err = prove_membrane_fill(&captured, &[100u64, 1, 99], BinZkProfile::Everyday80, [0xC3; 32]);
        assert!(matches!(err, Err(MembraneError::LutOutOfBounds { table_id: 0, idx: 99 })));
        let (forged_w, forged_outs) =
            captured.vk_residual.pack_witness(&hidden, &salt, &[100u64, 1, 99], true).unwrap();
        let forged_stmt = MembraneFillStatement {
            vk_digest: captured.vk_residual.vk_digest,
            c_membrane: captured.c_membrane,
            counterparty_holes: vec![100, 1, 99],
            outputs: forged_outs,
        };
        assert!(matches!(
            captured.vk_residual.slab_circuit().check_witness(&membrane_pub_io(&forged_stmt), &forged_w),
            Err(SlabCircuitError::AndRowUnsatisfied(_))
        ));
    }

    #[test]
    fn residual_membrane_lcnf_zero_erasure_and_multiblock_commitment() {
        // Quantitative LCNF with a `.zero` erased proof binding + `.many` 64-bit bitwise/wrapping ops.
        let lcnf = WordLcnfCode::LetVal {
            qty: LcnfQty::Zero,
            rhs: WordLcnfLet::Arg(WordLcnfArg::Erased),
            body: Box::new(WordLcnfCode::LetVal {
                qty: LcnfQty::Many,
                // bvar 0 = erased, bvar 1 = pub[0], bvar 2..15 = hidden[0..13], bvar 16 = hole[0]
                rhs: WordLcnfLet::BinOp(WordLcnfBinOp::Xor64, WordLcnfArg::Bvar(2), WordLcnfArg::Bvar(16)),
                body: Box::new(WordLcnfCode::LetVal {
                    qty: LcnfQty::Many,
                    // bvar 0 = xor, bvar 2 = pub[0]
                    rhs: WordLcnfLet::BinOp(WordLcnfBinOp::Eq64, WordLcnfArg::Bvar(0), WordLcnfArg::Bvar(2)),
                    body: Box::new(WordLcnfCode::Ret(WordLcnfArg::Bvar(0))),
                }),
            }),
        };
        assert_eq!(check_word_lcnf_linear(0, &lcnf), Some(0));
        let expr = compile_word_lcnf_to_membrane(1, 14, 1, &lcnf).unwrap();
        assert_eq!(expr.bta_tier(), BtaTier::DynHole);

        // 14 hidden words -> 11 + 112 + 32 = 155 bytes (> 136-byte rate -> multi-block TurboShake12!).
        let spec = BushelMembraneSpec {
            num_pub_static: 1,
            num_hidden_state: 14,
            num_holes: 1,
            outputs: vec![expr],
        };
        let mut hidden = [0u64; 14];
        for (i, slot) in hidden.iter_mut().enumerate() {
            *slot = 0x1000_0000_0000_0000u64 + (i as u64) * 17;
        }
        let target_xor = hidden[0] ^ 0xDEAD_BEEF_CAFE_BABEu64;
        let cap = capture_membrane(&[], &spec, &[target_xor], &hidden, [7, 11, 13, 19]).unwrap();
        let (stmt, proof) = prove_membrane_fill(
            &cap,
            &[0xDEAD_BEEF_CAFE_BABEu64],
            BinZkProfile::Everyday80,
            [0xD4; 32],
        )
        .unwrap();
        assert_eq!(stmt.outputs, vec![1]);
        verify_membrane_fill(&cap.vk_residual, &stmt, BinZkProfile::Everyday80, &proof).unwrap();
    }
}
