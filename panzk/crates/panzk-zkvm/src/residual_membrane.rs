//! Two-boundary `1st Futamura` residual `Bushel` membranes (`Forms`) over exact 64-bit `Word64`
//! operations and hiding `ZkSlab` (`WordAndZkCo` + `IntMulZkCo` + `SelfShoutZkCo` + `WiringZk`).
//!
//! Mirrors `Dsig.Compiler.FutamuraWordMembrane` definition-for-definition:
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
//!      DOMAIN_MEMBRANE_V1, 50)` verified in-circuit inside `WordAndZkCo`!
//!    * `counterparty_holes`: Tier 2 dynamic runtime fill arguments supplied when proving a fill.
//! 3. **Zero Meta-Leakage Through Circuit Shape:**
//!    `vk_residual` (its residual AST, `WordSystem` CSR bytes, `IntMul` / `SelfShout` topology,
//!    and canonical `vk_digest`) is **100% independent** of `hidden_owner_state` and
//!    `membrane_salt`.

use dsig_binfield::{BinTranscript, BinZkProfile};
use dsig_field::keccak::{DIGEST_BYTES, Digest as Digest50, PI_SRC, RC, RHO, round as keccak_round, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::intmul::{IntMulInstance, IntMulMode, IntMulZkCo, IntMulZkProof};
use dsig_slab::self_shout::{SelfShoutZkCo, SelfShoutZkProof, ShoutDigitBase};
use dsig_slab::wiring::{Wiring, WiringZk, WiringZkProof};
use dsig_slab::word_ops::{ShiftOp, WordAndZkCo, WordAndZkProof, WordLin, WordSystem};
use dsig_slab::zk::{ZkCoProver, ZkOpening, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::Layout;

use crate::bundle::{INTMUL_OFF_A, INTMUL_OFF_B, INTMUL_OFF_C};

const PROTOCOL_MEMBRANE: &[u8] = b"panzk-zkvm/residual-membrane/v1";

/// Canonical ASCII domain tag for `C_membrane = TurboShake12("MEMBRANE_V1" || hidden || salt)`.
pub const MEMBRANE_TAG: &[u8; 11] = b"MEMBRANE_V1";

/// Dedicated RFC 9861 `TurboShake12` domain separation byte for `C_membrane` (`0x29`, distinct
/// from `0x1A..=0x28` in `dsig_field::keccak::DOMAINS`).
pub const DOMAIN_MEMBRANE_V1: u8 = 0x29;

/// Domain byte for canonical `ResidualCircuitVk` digest binding.
const DOMAIN_MEMBRANE_VK: u8 = 0x2A;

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

fn digest50_to_words(d: &Digest50) -> [u64; 7] {
    let mut w = [0u64; 7];
    for (k, slot) in w.iter_mut().take(6).enumerate() {
        *slot = u64::from_le_bytes(d[8 * k..8 * k + 8].try_into().unwrap());
    }
    w[6] = u16::from_le_bytes([d[48], d[49]]) as u64;
    w
}

/// Errors produced during membrane capture, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MembraneError {
    ArityMismatch(&'static str),
    LutOutOfBounds { table_id: usize, idx: u64 },
    Layout(String),
    Prove(String),
    Rejected { coprocessor: &'static str, reason: String },
    Opening(String),
}

// ------------------------------------------------------------------------------------------------
// Residual Circuit Lowering to `WordSystem` + `IntMul` + `SelfShout` + In-Circuit `TurboShake12`
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct MulSlot {
    a_word: usize,
    b_word: usize,
    lo_word: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct LutSlot {
    eff_addr_word: usize,
    val_word: usize,
    table_id: usize,
    local_idx_word: usize,
    en_word: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum WitnessOp {
    Const { dst: usize, val: u64 },
    Add64 { dst: usize, a: usize, b: usize },
    Add64Const { dst: usize, a: usize, k: u64 },
    Sub64 { dst: usize, a: usize, b: usize },
    Mul64 { dst: usize, a: usize, b: usize },
    And64 { dst: usize, a: usize, b: usize },
    Or64 { dst: usize, a: usize, b: usize },
    Xor64 { dst: usize, a: usize, b: usize },
    Shift { dst: usize, a: usize, op: ShiftOp },
    Borrow64 { dst: usize, a: usize, b: usize },
    Borrow64ConstRhs { dst: usize, a: usize, b_const: u64 },
    Borrow64ZeroLhs { dst: usize, b: usize },
    Srl63 { dst: usize, src: usize },
    Srl63Flip1 { dst: usize, src: usize },
    Sar63 { dst: usize, src: usize },
    Bit0ToMask { dst: usize, bit: usize },
    Mux { dst: usize, mask: usize, if_one: usize, if_zero: usize },
    AndNot1 { dst: usize, a: usize, b: usize },
    NotBit { dst: usize, src: usize },
    LutRead { val_dst: usize, eff_addr_word: usize, table_id: usize, local_idx_word: usize, en_word: Option<usize> },
    KeccakBlock {
        prev_out: Option<[usize; 25]>,
        src_words: Vec<usize>,
        block_idx: usize,
        num_blocks: usize,
        in_state: [usize; 25],
        round_states: Vec<[usize; 25]>,
    },
    MaskLow16 { dst: usize, src: usize },
}

fn shift_lin_id(lin: &WordLin, shift: ShiftOp) -> WordLin {
    let mut terms = Vec::with_capacity(lin.terms.len());
    for &(w, op) in &lin.terms {
        debug_assert_eq!(op, ShiftOp::Id);
        terms.push((w, shift));
    }
    WordLin { terms, constant: shift.apply(lin.constant) }
}

fn keccak_rotl_lin(lin: &WordLin, r: u32) -> WordLin {
    let r = r & 63;
    let mut terms = Vec::with_capacity(lin.terms.len());
    for &(w, op) in &lin.terms {
        let base_rotl: u32 = match op {
            ShiftOp::Id => 0,
            ShiftOp::Rotr64(63) => 1,
            other => panic!("unexpected Keccak theta ShiftOp {other:?}"),
        };
        let tot = (base_rotl + r) & 63;
        let next = if tot == 0 { ShiftOp::Id } else { ShiftOp::Rotr64(((64 - tot) & 63) as u8) };
        terms.push((w, next));
    }
    WordLin { terms, constant: lin.constant.rotate_left(r) }.xor_with(&WordLin::zero())
}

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

struct MembraneCircuitBuilder {
    next_word: usize,
    sys: WordSystem,
    ops: Vec<WitnessOp>,
    muls: Vec<MulSlot>,
    luts: Vec<LutSlot>,
    table_offsets: Vec<usize>,
    table_lengths: Vec<usize>,
    flat_tables: Vec<u64>,
    lut_log_k: usize,
}

impl MembraneCircuitBuilder {
    fn new(tables: &[Vec<u64>]) -> Self {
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
        Self {
            next_word: 0,
            sys: WordSystem::new(0),
            ops: Vec::new(),
            muls: Vec::new(),
            luts: Vec::new(),
            table_offsets: offsets,
            table_lengths: lengths,
            flat_tables: flat,
            lut_log_k: log_k,
        }
    }

    fn alloc(&mut self) -> usize {
        let id = self.next_word;
        self.next_word += 1;
        self.sys.word_count = self.next_word;
        id
    }

    fn alloc_const(&mut self, val: u64) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(&WordLin::zero(), &WordLin::zero(), &WordLin::word(dst).xor_with(&WordLin::from_const(val)));
        self.ops.push(WitnessOp::Const { dst, val });
        dst
    }

    fn assert_eq_lin(&mut self, lhs: &WordLin, rhs: &WordLin) {
        self.sys.push_lin(&WordLin::zero(), &WordLin::zero(), &lhs.xor_with(rhs));
    }

    fn assert_const(&mut self, w: usize, val: u64) {
        self.sys.push_lin(&WordLin::zero(), &WordLin::zero(), &WordLin::word(w).xor_with(&WordLin::from_const(val)));
    }

    fn add64(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        let x = WordLin::word(a);
        let y = WordLin::word(b);
        let s = WordLin::word(dst);
        let xys = x.xor_with(&y).xor_with(&s);
        self.sys.push_lin(
            &shift_lin_id(&y.xor_with(&s), ShiftOp::Sll(1)),
            &shift_lin_id(&x.xor_with(&s), ShiftOp::Sll(1)),
            &xys.xor_with(&shift_lin_id(&xys, ShiftOp::Sll(1))),
        );
        self.ops.push(WitnessOp::Add64 { dst, a, b });
        dst
    }

    fn add64_const(&mut self, a: usize, k: u64) -> usize {
        let dst = self.alloc();
        let x = WordLin::word(a);
        let y = WordLin::from_const(k);
        let s = WordLin::word(dst);
        let xys = x.xor_with(&y).xor_with(&s);
        self.sys.push_lin(
            &shift_lin_id(&y.xor_with(&s), ShiftOp::Sll(1)),
            &shift_lin_id(&x.xor_with(&s), ShiftOp::Sll(1)),
            &xys.xor_with(&shift_lin_id(&xys, ShiftOp::Sll(1))),
        );
        self.ops.push(WitnessOp::Add64Const { dst, a, k });
        dst
    }

    fn sub64(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        let x = WordLin::word(a);
        let y = WordLin::word(b).xor_with(&WordLin::from_const(!0u64));
        let s = WordLin::word(dst);
        let xys = x.xor_with(&y).xor_with(&s);
        self.sys.push_lin(
            &shift_lin_id(&y.xor_with(&s), ShiftOp::Sll(1)),
            &shift_lin_id(&x.xor_with(&s), ShiftOp::Sll(1)),
            &xys.xor_with(&WordLin::from_const(1)).xor_with(&shift_lin_id(&xys, ShiftOp::Sll(1))),
        );
        self.ops.push(WitnessOp::Sub64 { dst, a, b });
        dst
    }

    fn mul64(&mut self, a: usize, b: usize) -> usize {
        let lo = self.alloc();
        self.muls.push(MulSlot { a_word: a, b_word: b, lo_word: lo });
        self.ops.push(WitnessOp::Mul64 { dst: lo, a, b });
        lo
    }

    fn and64(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(&WordLin::word(a), &WordLin::word(b), &WordLin::word(dst));
        self.ops.push(WitnessOp::And64 { dst, a, b });
        dst
    }

    fn or64(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        // `a | b == (a & b) ^ a ^ b` -> `(a & b) ^ (dst ^ a ^ b) == 0`
        self.sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b),
            &WordLin::word(dst).xor_with(&WordLin::word(a)).xor_with(&WordLin::word(b)),
        );
        self.ops.push(WitnessOp::Or64 { dst, a, b });
        dst
    }

    fn xor64(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst).xor_with(&WordLin::word(a)).xor_with(&WordLin::word(b)),
        );
        self.ops.push(WitnessOp::Xor64 { dst, a, b });
        dst
    }

    fn shift_const(&mut self, a: usize, op: ShiftOp) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst).xor_with(&WordLin::shifted(a, op)),
        );
        self.ops.push(WitnessOp::Shift { dst, a, op });
        dst
    }

    /// 2-`WordAndRow` exact unsigned 64-bit `<` (`ltu64(a, b) ∈ {0, 1}`).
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
        self.ops.push(WitnessOp::Borrow64 { dst: c, a, b });
        self.ops.push(WitnessOp::Srl63 { dst: res, src: c });
        res
    }

    /// 2-`WordAndRow` exact unsigned 64-bit `<` against a public constant (`a < k`).
    fn ltu64_const(&mut self, a: usize, k: u64) -> usize {
        let c = self.alloc();
        let res = self.alloc();
        let x = WordLin::word(a);
        let y = WordLin::from_const(k);
        let cs1 = WordLin::shifted(c, ShiftOp::Sll(1));
        self.sys.push_lin(&x.xor_with(&y), &y.xor_with(&cs1), &cs1.xor_with(&WordLin::word(c)));
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(res).xor_with(&WordLin::shifted(c, ShiftOp::Srl(63))),
        );
        self.ops.push(WitnessOp::Borrow64ConstRhs { dst: c, a, b_const: k });
        self.ops.push(WitnessOp::Srl63 { dst: res, src: c });
        res
    }

    /// 2-`WordAndRow` exact 64-bit equality (`eq64(a, b) ∈ {0, 1}`).
    fn eq64(&mut self, a: usize, b: usize) -> usize {
        let diff = self.xor64(a, b);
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
        self.ops.push(WitnessOp::Borrow64ZeroLhs { dst: c, b: diff });
        self.ops.push(WitnessOp::Srl63Flip1 { dst: res, src: c });
        res
    }

    /// Compute `(nz_bit, nz_mask)` from `cond`: `nz_bit = (cond != 0) as u64`, `nz_mask = if cond != 0 { !0 } else { 0 }`.
    fn nonzero_bit_and_mask(&mut self, cond: usize) -> (usize, usize) {
        let c = self.alloc();
        let nz_bit = self.alloc();
        let nz_mask = self.alloc();
        let z = WordLin::word(cond);
        let cs1 = WordLin::shifted(c, ShiftOp::Sll(1));
        self.sys.push_lin(&z, &z.xor_with(&cs1), &cs1.xor_with(&WordLin::word(c)));
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(nz_bit).xor_with(&WordLin::shifted(c, ShiftOp::Srl(63))),
        );
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(nz_mask).xor_with(&WordLin::shifted(c, ShiftOp::Sar(63))),
        );
        self.ops.push(WitnessOp::Borrow64ZeroLhs { dst: c, b: cond });
        self.ops.push(WitnessOp::Srl63 { dst: nz_bit, src: c });
        self.ops.push(WitnessOp::Sar63 { dst: nz_mask, src: c });
        (nz_bit, nz_mask)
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
        self.ops.push(WitnessOp::Bit0ToMask { dst, bit });
        dst
    }

    fn mux(&mut self, mask: usize, if_one: usize, if_zero: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::word(mask),
            &WordLin::word(if_one).xor_with(&WordLin::word(if_zero)),
            &WordLin::word(dst).xor_with(&WordLin::word(if_zero)),
        );
        self.ops.push(WitnessOp::Mux { dst, mask, if_one, if_zero });
        dst
    }

    fn and_not_bit(&mut self, a: usize, b: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::word(a),
            &WordLin::word(b).xor_with(&WordLin::from_const(1)),
            &WordLin::word(dst),
        );
        self.ops.push(WitnessOp::AndNot1 { dst, a, b });
        dst
    }

    fn not_bit(&mut self, src: usize) -> usize {
        let dst = self.alloc();
        self.sys.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(dst).xor_with(&WordLin::word(src)).xor_with(&WordLin::from_const(1)),
        );
        self.ops.push(WitnessOp::NotBit { dst, src });
        dst
    }

    /// Lower in-circuit `TurboShake12("MEMBRANE_V1" || hidden || salt, DOMAIN_MEMBRANE_V1, 50)`
    /// into `WordSystem` rows, returning the 7 committed digest words `[0..7]`.
    fn lower_membrane_commitment_sponge(&mut self, hidden_words: &[usize], salt_words: [usize; 4]) -> [usize; 7] {
        let mut src_words = Vec::with_capacity(hidden_words.len() + 4);
        src_words.extend_from_slice(hidden_words);
        src_words.extend_from_slice(&salt_words);
        let w_len = src_words.len(); // >= 4
        let msg_bytes = MEMBRANE_TAG.len() + 8 * w_len; // 43 + 8 * k
        let num_blocks = msg_bytes / 136 + 1;
        let total_state_words = num_blocks * 17;

        let mut msg_words = Vec::with_capacity(total_state_words);
        // Word 0: "MEMBRANE" (8 bytes)
        msg_words.push(WordLin::from_const(u64::from_le_bytes(*b"MEMBRANE")));
        // Word 1: "_V1" (3 bytes) || src_words[0] << 24
        let tag_tail = u64::from_le_bytes([b'_', b'V', b'1', 0, 0, 0, 0, 0]);
        msg_words.push(
            WordLin::from_const(tag_tail).xor_with(&WordLin::shifted(src_words[0], ShiftOp::Sll(24))),
        );
        // Words 2..=w_len: (src_words[t-1] >> 40) ^ (src_words[t] << 24)
        for t in 1..w_len {
            msg_words.push(
                WordLin::shifted(src_words[t - 1], ShiftOp::Srl(40))
                    .xor_with(&WordLin::shifted(src_words[t], ShiftOp::Sll(24))),
            );
        }
        // Word w_len + 1: (src_words[w_len - 1] >> 40) ^ (DOMAIN_MEMBRANE_V1 << 24)
        msg_words.push(
            WordLin::shifted(src_words[w_len - 1], ShiftOp::Srl(40))
                .xor_with(&WordLin::from_const((DOMAIN_MEMBRANE_V1 as u64) << 24)),
        );
        while msg_words.len() < total_state_words {
            msg_words.push(WordLin::zero());
        }
        // Final padding bit `0x80` at byte 135 (bit 63 of the last rate word of the final block).
        let last_idx = total_state_words - 1;
        msg_words[last_idx] = msg_words[last_idx].xor_with(&WordLin::from_const(1u64 << 63));

        let mut prev_out: Option<[usize; 25]> = None;
        for blk in 0..num_blocks {
            let in_state: [usize; 25] = core::array::from_fn(|_| self.alloc());
            for word_i in 0..25 {
                let mut rhs = if word_i < 17 {
                    msg_words[blk * 17 + word_i].clone()
                } else {
                    WordLin::zero()
                };
                if let Some(po) = prev_out {
                    rhs = rhs.xor_with(&WordLin::word(po[word_i]));
                }
                self.assert_eq_lin(&WordLin::word(in_state[word_i]), &rhs);
            }

            let mut cur = in_state;
            let mut round_states = Vec::with_capacity(12);
            for r_idx in 0..12 {
                let rc = RC[12 + r_idx];
                let c: [WordLin; 5] = core::array::from_fn(|x| {
                    WordLin::word(cur[x])
                        .xor_with(&WordLin::word(cur[x + 5]))
                        .xor_with(&WordLin::word(cur[x + 10]))
                        .xor_with(&WordLin::word(cur[x + 15]))
                        .xor_with(&WordLin::word(cur[x + 20]))
                });
                let c_rot1: [WordLin; 5] = core::array::from_fn(|x| WordLin {
                    terms: c[x].terms.iter().map(|&(w, _)| (w, ShiftOp::Rotr64(63))).collect(),
                    constant: 0,
                });
                let d: [WordLin; 5] =
                    core::array::from_fn(|x| c[(x + 4) % 5].xor_with(&c_rot1[(x + 1) % 5]));
                let theta: [WordLin; 25] =
                    core::array::from_fn(|i| WordLin::word(cur[i]).xor_with(&d[i % 5]));
                let b: [WordLin; 25] = core::array::from_fn(|i| {
                    let src = PI_SRC[i];
                    keccak_rotl_lin(&theta[src], RHO[src])
                });

                let next: [usize; 25] = core::array::from_fn(|_| self.alloc());
                for y in 0..5usize {
                    for x in 0..5usize {
                        let i = x + 5 * y;
                        let i1 = ((x + 1) % 5) + 5 * y;
                        let i2 = ((x + 2) % 5) + 5 * y;
                        let iota = if i == 0 { rc } else { 0 };
                        self.sys.push_lin(
                            &b[i1].xor_with(&WordLin::from_const(!0u64)),
                            &b[i2],
                            &WordLin::word(next[i]).xor_with(&b[i]).xor_with(&WordLin::from_const(iota)),
                        );
                    }
                }
                round_states.push(next);
                cur = next;
            }
            self.ops.push(WitnessOp::KeccakBlock {
                prev_out,
                src_words: src_words.clone(),
                block_idx: blk,
                num_blocks,
                in_state,
                round_states,
            });
            prev_out = Some(cur);
        }

        let final_out = prev_out.expect("at least one sponge block");
        let w6_masked = self.alloc();
        self.sys.push_lin(&WordLin::word(final_out[6]), &WordLin::from_const(0xFFFF), &WordLin::word(w6_masked));
        self.ops.push(WitnessOp::MaskLow16 { dst: w6_masked, src: final_out[6] });
        [
            final_out[0],
            final_out[1],
            final_out[2],
            final_out[3],
            final_out[4],
            final_out[5],
            w6_masked,
        ]
    }

    fn lower_expr(
        &mut self,
        expr: &MembraneExpr,
        hidden_words: &[usize],
        hole_words: &[usize],
        en_word: Option<usize>,
    ) -> usize {
        match expr {
            MembraneExpr::PubStatic(_) => {
                // Any residual `PubStatic` after 1st Futamura is unreachable; treat as 0.
                self.alloc_const(0)
            }
            MembraneExpr::HiddenState(i) => {
                hidden_words.get(*i).copied().unwrap_or_else(|| self.alloc_const(0))
            }
            MembraneExpr::Hole(i) => {
                hole_words.get(*i).copied().unwrap_or_else(|| self.alloc_const(0))
            }
            MembraneExpr::Const64(v) => self.alloc_const(*v),
            MembraneExpr::BinOp(op, a, b) => {
                let wa = self.lower_expr(a, hidden_words, hole_words, en_word);
                let wb = self.lower_expr(b, hidden_words, hole_words, en_word);
                match op {
                    WordLcnfBinOp::Add64 => self.add64(wa, wb),
                    WordLcnfBinOp::Sub64 => self.sub64(wa, wb),
                    WordLcnfBinOp::Mul64 => self.mul64(wa, wb),
                    WordLcnfBinOp::And64 => self.and64(wa, wb),
                    WordLcnfBinOp::Or64 => self.or64(wa, wb),
                    WordLcnfBinOp::Xor64 => self.xor64(wa, wb),
                    WordLcnfBinOp::Ltu64 => self.ltu64(wa, wb),
                    WordLcnfBinOp::Eq64 => self.eq64(wa, wb),
                }
            }
            MembraneExpr::ShiftOp(op, a, k) => {
                let wa = self.lower_expr(a, hidden_words, hole_words, en_word);
                let s = (*k % 64) as u8;
                let sop = match op {
                    WordLcnfShiftOp::Shl64 => ShiftOp::Sll(s),
                    WordLcnfShiftOp::Lsr64 => ShiftOp::Srl(s),
                };
                self.shift_const(wa, sop)
            }
            MembraneExpr::Gamma { cond, when_true, when_false } => {
                let wc = self.lower_expr(cond, hidden_words, hole_words, en_word);
                let (nz_bit, nz_mask) = self.nonzero_bit_and_mask(wc);
                let (en_t, en_f) = match en_word {
                    None => (nz_bit, self.not_bit(nz_bit)),
                    Some(en) => (self.and64(en, nz_bit), self.and_not_bit(en, nz_bit)),
                };
                let wt = self.lower_expr(when_true, hidden_words, hole_words, Some(en_t));
                let wf = self.lower_expr(when_false, hidden_words, hole_words, Some(en_f));
                self.mux(nz_mask, wt, wf)
            }
            MembraneExpr::LutLookup { table_id, idx } => {
                let w_idx = self.lower_expr(idx, hidden_words, hole_words, en_word);
                let tbl_len = self.table_lengths.get(*table_id).copied().unwrap_or(0) as u64;
                let tbl_off = self.table_offsets.get(*table_id).copied().unwrap_or(0) as u64;
                // Guarded `lutSafe`: active path MUST satisfy `w_idx < tbl_len`!
                let in_bounds_bit = self.ltu64_const(w_idx, tbl_len);
                match en_word {
                    None => self.assert_const(in_bounds_bit, 1),
                    Some(en) => {
                        // `en & (1 ^ in_bounds_bit) == 0`
                        self.sys.push_lin(
                            &WordLin::word(en),
                            &WordLin::word(in_bounds_bit).xor_with(&WordLin::from_const(1)),
                            &WordLin::zero(),
                        );
                    }
                }
                let global_addr = self.add64_const(w_idx, tbl_off);
                let eff_addr = match en_word {
                    None => global_addr,
                    Some(en) => {
                        let mask = self.bit0_to_mask(en);
                        let zero_w = self.alloc_const(0);
                        self.mux(mask, global_addr, zero_w)
                    }
                };
                // Enforce `eff_addr < 2^lut_log_k` so high bits past `lut_log_k` are strictly 0.
                if self.lut_log_k < 64 {
                    let hi_mask = !((1u64 << self.lut_log_k) - 1);
                    self.sys.push_lin(&WordLin::word(eff_addr), &WordLin::from_const(hi_mask), &WordLin::zero());
                }
                let val_w = self.alloc();
                self.luts.push(LutSlot {
                    eff_addr_word: eff_addr,
                    val_word: val_w,
                    table_id: *table_id,
                    local_idx_word: w_idx,
                    en_word,
                });
                self.ops.push(WitnessOp::LutRead {
                    val_dst: val_w,
                    eff_addr_word: eff_addr,
                    table_id: *table_id,
                    local_idx_word: w_idx,
                    en_word,
                });
                val_w
            }
        }
    }
}

/// Public verifying key (`vk_residual`) of a captured `1st Futamura` residual `Bushel` membrane.
///
/// Guaranteed **100% independent** of `hidden_owner_state` and `membrane_salt`!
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
    pub word_system: WordSystem,
    hidden_words: Vec<usize>,
    salt_words: [usize; 4],
    hole_words: Vec<usize>,
    output_words: Vec<usize>,
    commit_words: [usize; 7],
    muls: Vec<MulSlot>,
    luts: Vec<LutSlot>,
    ops: Vec<WitnessOp>,
    pub vk_digest: Digest50,
}

impl ResidualCircuitVk {
    /// Canonical public bytes of the residual circuit topology (independent of hidden owner state).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(b"MEMVK1");
        out.extend_from_slice(&(self.num_hidden_state as u64).to_le_bytes());
        out.extend_from_slice(&(self.num_holes as u64).to_le_bytes());
        out.extend_from_slice(&(self.gate_count as u64).to_le_bytes());
        out.extend_from_slice(&(self.lut_count as u64).to_le_bytes());
        out.extend_from_slice(&(self.lut_log_k as u64).to_le_bytes());
        out.extend_from_slice(&(self.flat_tables.len() as u64).to_le_bytes());
        for &v in &self.flat_tables {
            out.extend_from_slice(&v.to_le_bytes());
        }
        let wprg = self.word_system.to_bytes();
        out.extend_from_slice(&(wprg.len() as u64).to_le_bytes());
        out.extend_from_slice(&wprg);
        out.extend_from_slice(&(self.muls.len() as u64).to_le_bytes());
        for m in &self.muls {
            out.extend_from_slice(&(m.a_word as u64).to_le_bytes());
            out.extend_from_slice(&(m.b_word as u64).to_le_bytes());
            out.extend_from_slice(&(m.lo_word as u64).to_le_bytes());
        }
        out.extend_from_slice(&(self.luts.len() as u64).to_le_bytes());
        for l in &self.luts {
            out.extend_from_slice(&(l.eff_addr_word as u64).to_le_bytes());
            out.extend_from_slice(&(l.val_word as u64).to_le_bytes());
        }
        for &w in &self.hole_words {
            out.extend_from_slice(&(w as u64).to_le_bytes());
        }
        for &w in &self.output_words {
            out.extend_from_slice(&(w as u64).to_le_bytes());
        }
        for &w in &self.commit_words {
            out.extend_from_slice(&(w as u64).to_le_bytes());
        }
        out
    }

    /// Evaluate the specialized residual circuit directly on `(hidden, holes)`.
    pub fn eval_residual(&self, hidden: &[u64], holes: &[u64]) -> Vec<u64> {
        self.residual_outputs.iter().map(|e| e.eval(&self.tables, &[], hidden, holes)).collect()
    }

    /// Check guarded `SelfShout` LUT safety on the specialized residual circuit.
    pub fn lut_safe_residual(&self, hidden: &[u64], holes: &[u64]) -> bool {
        self.residual_outputs.iter().all(|e| e.lut_safe(&self.tables, &[], hidden, holes))
    }

    fn intmul_log_n(&self) -> Option<usize> {
        if self.muls.is_empty() {
            None
        } else {
            let n = self.muls.len().max(4).next_power_of_two();
            Some(n.trailing_zeros() as usize)
        }
    }

    fn shout_log_n(&self) -> Option<usize> {
        if self.luts.is_empty() {
            None
        } else {
            let n = self.luts.len().max(2).next_power_of_two();
            Some(n.trailing_zeros() as usize)
        }
    }

    fn build_layout(&self) -> Result<Layout, MembraneError> {
        let mut specs: Vec<(&str, usize)> = vec![("membrane", self.word_system.segment_vars())];
        if let Some(lm) = self.intmul_log_n() {
            specs.push(("intmul", IntMulMode::General { log_n: lm }.segment_vars()));
        }
        if let Some(ln) = self.shout_log_n() {
            specs.push(("lut_arena", SelfShoutZkCo::arena_vars(self.lut_log_k, 6)));
            specs.push(("lut_q", SelfShoutZkCo::query_vars(self.lut_log_k, ln, 6, ShoutDigitBase::Base4)));
        }
        Layout::new(&specs).map_err(|e| MembraneError::Layout(format!("{e:?}")))
    }

    fn build_wiring(
        &self,
        layout: &Layout,
        mem_co: &WordAndZkCo<'_>,
        mul_co: Option<&IntMulZkCo>,
        shout_co: Option<&SelfShoutZkCo>,
        stmt: &MembraneFillStatement,
    ) -> Wiring {
        let mut w = Wiring::default();
        // Pin public `counterparty_holes`.
        for (&word_idx, &val) in self.hole_words.iter().zip(&stmt.counterparty_holes) {
            w.fix_word(mem_co.bit_position(layout, word_idx, 0), val, 64);
        }
        // Pin public `outputs`.
        for (&word_idx, &val) in self.output_words.iter().zip(&stmt.outputs) {
            w.fix_word(mem_co.bit_position(layout, word_idx, 0), val, 64);
        }
        // Pin public `c_membrane` (`50 B` = 6 full 64-bit words + low 16 bits of word 6).
        let c_words = digest50_to_words(&stmt.c_membrane);
        for k in 0..7 {
            w.fix_word(mem_co.bit_position(layout, self.commit_words[k], 0), c_words[k], 64);
        }
        // Wire `IntMulZkCo` 64x64->128 slots `(a, b, lo)`.
        if let Some(mc) = mul_co {
            for (idx, slot) in self.muls.iter().enumerate() {
                w.equal_run(
                    mem_co.bit_position(layout, slot.a_word, 0),
                    mc.bit_position(layout, idx, INTMUL_OFF_A, 0),
                    64,
                );
                w.equal_run(
                    mem_co.bit_position(layout, slot.b_word, 0),
                    mc.bit_position(layout, idx, INTMUL_OFF_B, 0),
                    64,
                );
                w.equal_run(
                    mem_co.bit_position(layout, slot.lo_word, 0),
                    mc.bit_position(layout, idx, INTMUL_OFF_C, 0),
                    64,
                );
            }
        }
        // Wire `SelfShoutZkCo`: pin public arena entries + connect `(eff_addr, val)` queries.
        if let Some(sc) = shout_co {
            for (k, &entry) in self.flat_tables.iter().enumerate() {
                w.fix_word(sc.arena_bit_position(layout, k, 0), entry, 64);
            }
            for (q_idx, slot) in self.luts.iter().enumerate() {
                for b in 0..self.lut_log_k {
                    w.equal(
                        mem_co.bit_position(layout, slot.eff_addr_word, b),
                        sc.addr_bit_position(layout, q_idx, b),
                    );
                }
                w.equal_run(
                    mem_co.bit_position(layout, slot.val_word, 0),
                    sc.val_bit_position(layout, q_idx, 0),
                    64,
                );
            }
        }
        w
    }

    fn eval_witness(
        &self,
        hidden_owner_state: &[u64],
        membrane_salt: &[u64; 4],
        counterparty_holes: &[u64],
    ) -> Result<(Vec<u64>, Vec<IntMulInstance>, Vec<(usize, u64)>), MembraneError> {
        let mut w = vec![0u64; self.word_system.word_count];
        for (&idx, &v) in self.hidden_words.iter().zip(hidden_owner_state) {
            w[idx] = v;
        }
        for (&idx, &v) in self.salt_words.iter().zip(membrane_salt) {
            w[idx] = v;
        }
        for (&idx, &v) in self.hole_words.iter().zip(counterparty_holes) {
            w[idx] = v;
        }

        for op in &self.ops {
            match op {
                WitnessOp::Const { dst, val } => w[*dst] = *val,
                WitnessOp::Add64 { dst, a, b } => w[*dst] = w[*a].wrapping_add(w[*b]),
                WitnessOp::Add64Const { dst, a, k } => w[*dst] = w[*a].wrapping_add(*k),
                WitnessOp::Sub64 { dst, a, b } => w[*dst] = w[*a].wrapping_sub(w[*b]),
                WitnessOp::Mul64 { dst, a, b } => w[*dst] = w[*a].wrapping_mul(w[*b]),
                WitnessOp::And64 { dst, a, b } => w[*dst] = w[*a] & w[*b],
                WitnessOp::Or64 { dst, a, b } => w[*dst] = w[*a] | w[*b],
                WitnessOp::Xor64 { dst, a, b } => w[*dst] = w[*a] ^ w[*b],
                WitnessOp::Shift { dst, a, op } => w[*dst] = op.apply(w[*a]),
                WitnessOp::Borrow64 { dst, a, b } => w[*dst] = compute_borrow_word(w[*a], w[*b]),
                WitnessOp::Borrow64ConstRhs { dst, a, b_const } => {
                    w[*dst] = compute_borrow_word(w[*a], *b_const);
                }
                WitnessOp::Borrow64ZeroLhs { dst, b } => w[*dst] = compute_borrow_word(0, w[*b]),
                WitnessOp::Srl63 { dst, src } => w[*dst] = w[*src] >> 63,
                WitnessOp::Srl63Flip1 { dst, src } => w[*dst] = (w[*src] >> 63) ^ 1,
                WitnessOp::Sar63 { dst, src } => w[*dst] = ((w[*src] as i64) >> 63) as u64,
                WitnessOp::Bit0ToMask { dst, bit } => w[*dst] = 0u64.wrapping_sub(w[*bit] & 1),
                WitnessOp::Mux { dst, mask, if_one, if_zero } => {
                    w[*dst] = w[*if_zero] ^ (w[*mask] & (w[*if_one] ^ w[*if_zero]));
                }
                WitnessOp::AndNot1 { dst, a, b } => w[*dst] = w[*a] & (w[*b] ^ 1),
                WitnessOp::NotBit { dst, src } => w[*dst] = w[*src] ^ 1,
                WitnessOp::LutRead { val_dst, eff_addr_word, table_id, local_idx_word, en_word } => {
                    let active = en_word.map_or(true, |ew| (w[ew] & 1) == 1);
                    if active && !lut_in_bounds(&self.tables, *table_id, w[*local_idx_word]) {
                        return Err(MembraneError::LutOutOfBounds {
                            table_id: *table_id,
                            idx: w[*local_idx_word],
                        });
                    }
                    let addr = w[*eff_addr_word] as usize;
                    w[*val_dst] = self.flat_tables[addr];
                }
                WitnessOp::KeccakBlock { prev_out, src_words, block_idx, num_blocks, in_state, round_states } => {
                    let mut preimage = Vec::with_capacity(MEMBRANE_TAG.len() + 8 * src_words.len());
                    preimage.extend_from_slice(MEMBRANE_TAG);
                    for &sw in src_words {
                        preimage.extend_from_slice(&w[sw].to_le_bytes());
                    }
                    let mut padded = vec![0u8; num_blocks * 136];
                    padded[..preimage.len()].copy_from_slice(&preimage);
                    padded[preimage.len()] ^= DOMAIN_MEMBRANE_V1;
                    padded[num_blocks * 136 - 1] ^= 0x80;

                    let mut st = [0u64; 25];
                    if let Some(po) = prev_out {
                        for word_i in 0..25 {
                            st[word_i] = w[po[word_i]];
                        }
                    }
                    let blk_bytes = &padded[block_idx * 136..(block_idx + 1) * 136];
                    for word_i in 0..17 {
                        st[word_i] ^= u64::from_le_bytes(blk_bytes[8 * word_i..8 * word_i + 8].try_into().unwrap());
                    }
                    for word_i in 0..25 {
                        w[in_state[word_i]] = st[word_i];
                    }
                    for (r_idx, r_dst) in round_states.iter().enumerate() {
                        keccak_round(&mut st, RC[12 + r_idx]);
                        for word_i in 0..25 {
                            w[r_dst[word_i]] = st[word_i];
                        }
                    }
                }
                WitnessOp::MaskLow16 { dst, src } => w[*dst] = w[*src] & 0xFFFF,
            }
        }

        let mul_instances: Vec<IntMulInstance> = self
            .muls
            .iter()
            .map(|m| IntMulInstance::from_u64(w[m.a_word], w[m.b_word]))
            .collect();
        let lut_queries: Vec<(usize, u64)> = self
            .luts
            .iter()
            .map(|l| (w[l.eff_addr_word] as usize, w[l.val_word]))
            .collect();
        Ok((w, mul_instances, lut_queries))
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
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MembraneFillProof {
    pub opening: ZkOpening,
    pub membrane: WordAndZkProof,
    pub intmul: Option<IntMulZkProof>,
    pub shout: Option<SelfShoutZkProof>,
    pub wiring: WiringZkProof,
}

impl MembraneFillProof {
    pub fn byte_len(&self) -> usize {
        self.opening.byte_len()
            + self.membrane.byte_len()
            + self.intmul.as_ref().map_or(0, IntMulZkProof::byte_len)
            + self.shout.as_ref().map_or(0, SelfShoutZkProof::byte_len)
            + self.wiring.byte_len()
    }
}

/// **Capture a Two-Boundary `1st Futamura` Residual `Bushel` Membrane (`capture_membrane`)**:
///
/// 1. Specializes `spec` ONLY on `public_policy_static` (`PubPolicy` tier) via 1st Futamura
///    partial evaluation, compiling the shrunk residual circuit `vk_residual` completely
///    independently of `hidden_owner_state` and `membrane_salt`;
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

    // Tier 0: 1st Futamura specialization on `public_policy_static` ONLY!
    let residual_outputs: Vec<MembraneExpr> = spec
        .outputs
        .iter()
        .map(|e| specialize_membrane_expr(tables, public_policy_static, e))
        .collect();
    let gate_count: usize = residual_outputs.iter().map(MembraneExpr::gate_count).sum();
    let lut_count: usize = residual_outputs.iter().map(MembraneExpr::lut_count).sum();

    // Compile the public residual circuit topology (ZERO dependency on `hidden_owner_state`!).
    let mut b = MembraneCircuitBuilder::new(tables);
    let hidden_words: Vec<usize> = (0..spec.num_hidden_state).map(|_| b.alloc()).collect();
    let salt_words: [usize; 4] = core::array::from_fn(|_| b.alloc());
    let hole_words: Vec<usize> = (0..spec.num_holes).map(|_| b.alloc()).collect();
    let commit_words = b.lower_membrane_commitment_sponge(&hidden_words, salt_words);
    let output_words: Vec<usize> = residual_outputs
        .iter()
        .map(|e| b.lower_expr(e, &hidden_words, &hole_words, None))
        .collect();

    let mut vk_residual = ResidualCircuitVk {
        num_hidden_state: spec.num_hidden_state,
        num_holes: spec.num_holes,
        residual_outputs,
        tables: tables.to_vec(),
        flat_tables: b.flat_tables,
        lut_log_k: b.lut_log_k,
        gate_count,
        lut_count,
        word_system: b.sys,
        hidden_words,
        salt_words,
        hole_words,
        output_words,
        commit_words,
        muls: b.muls,
        luts: b.luts,
        ops: b.ops,
        vk_digest: [0u8; DIGEST_BYTES],
    };
    let vk_bytes = vk_residual.to_bytes();
    turboshake256(&vk_bytes, DOMAIN_MEMBRANE_VK, &mut vk_residual.vk_digest);

    // Tier 1: salted 50-byte `TurboShake12` commitment to private owner state.
    let c_membrane = commit_membrane_state(hidden_owner_state, &membrane_salt);

    Ok(CapturedMembrane {
        vk_residual,
        c_membrane,
        hidden_owner_state: hidden_owner_state.to_vec(),
        membrane_salt,
    })
}

/// **Prove a Counterparty Fill Against a Captured Membrane (`prove_membrane_fill`)** over hiding
/// `ZkSlabProver` (`WordAndZkCo` + optional `IntMulZkCo` + optional `SelfShoutZkCo` + `WiringZk`).
pub fn prove_membrane_fill(
    captured: &CapturedMembrane,
    counterparty_holes: &[u64],
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(MembraneFillStatement, MembraneFillProof), MembraneError> {
    let vk = &captured.vk_residual;
    if counterparty_holes.len() != vk.num_holes {
        return Err(MembraneError::ArityMismatch("counterparty_holes length mismatch"));
    }

    let (mem_words, mut mul_instances, mut lut_queries) =
        vk.eval_witness(&captured.hidden_owner_state, &captured.membrane_salt, counterparty_holes)?;
    if let Some(bad) = first_failing_row(&vk.word_system, &mem_words) {
        return Err(MembraneError::Prove(format!("word constraint row {bad} failed")));
    }

    let outputs: Vec<u64> = vk.output_words.iter().map(|&idx| mem_words[idx]).collect();
    let stmt = MembraneFillStatement {
        vk_digest: vk.vk_digest,
        c_membrane: captured.c_membrane,
        counterparty_holes: counterparty_holes.to_vec(),
        outputs,
    };

    let layout = vk.build_layout()?;
    let mut rng = XofRng::from_seed(seed);
    let mut data_words = vec![0u64; layout.words()];

    let mem_co = WordAndZkCo::new(&layout, "membrane", &vk.word_system)
        .map_err(|e| MembraneError::Prove(format!("membrane zk: {e:?}")))?;
    mem_co.fill(&layout, &mem_words, &mut data_words, &mut rng);

    let mul_co = if let Some(lm) = vk.intmul_log_n() {
        let mc = IntMulZkCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
            .map_err(|e| MembraneError::Prove(format!("intmul zk: {e:?}")))?;
        mul_instances.resize(1usize << lm, IntMulInstance::from_u64(0, 0));
        mc.fill(&layout, &mul_instances, &mut data_words, &mut rng);
        Some(mc)
    } else {
        None
    };

    let shout_co = if let Some(ln) = vk.shout_log_n() {
        let sc = SelfShoutZkCo::new(&layout, "lut_arena", "lut_q", vk.lut_log_k, ln, 6, ShoutDigitBase::Base4)
            .map_err(|e| MembraneError::Prove(format!("shout zk: {e:?}")))?;
        sc.fill_arena(&layout, &vk.flat_tables, &mut data_words, &mut rng);
        lut_queries.resize(1usize << ln, (0, vk.flat_tables[0]));
        sc.fill_queries(&layout, &lut_queries, &mut data_words, &mut rng);
        Some(sc)
    } else {
        None
    };

    let wiring = vk.build_wiring(&layout, &mem_co, mul_co.as_ref(), shout_co.as_ref(), &stmt);
    let wz = WiringZk(&wiring);

    let mut shapes = vec![mem_co.mask_degrees(&layout)];
    if let Some(mc) = &mul_co {
        shapes.push(mc.mask_degrees(&layout));
    }
    if let Some(sc) = &shout_co {
        shapes.push(sc.mask_degrees(&layout));
    }
    shapes.push(ZkCoProver::mask_degrees(&wz, &layout));

    let mut t = BinTranscript::new(PROTOCOL_MEMBRANE);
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
    .map_err(|e| MembraneError::Prove(format!("zk commit: {e:?}")))?;

    let mem_p = sp.run(&mem_co, &mut rng, &mut t).map_err(|e| MembraneError::Prove(format!("membrane: {e:?}")))?;
    let mul_p = mul_co
        .as_ref()
        .map(|mc| sp.run(mc, &mut rng, &mut t).map_err(|e| MembraneError::Prove(format!("intmul: {e:?}"))))
        .transpose()?;
    let shout_p = shout_co
        .as_ref()
        .map(|sc| sp.run(sc, &mut rng, &mut t).map_err(|e| MembraneError::Prove(format!("shout: {e:?}"))))
        .transpose()?;
    let wiring_p = sp.run(&wz, &mut rng, &mut t).map_err(|e| MembraneError::Prove(format!("wiring: {e:?}")))?;
    let opening = sp.open(&mut t).map_err(|e| MembraneError::Prove(format!("open: {e:?}")))?;

    Ok((
        stmt,
        MembraneFillProof {
            opening,
            membrane: mem_p,
            intmul: mul_p,
            shout: shout_p,
            wiring: wiring_p,
        },
    ))
}

/// **Verify a Counterparty Membrane Fill Proof (`verify_membrane_fill`)** against public
/// `(vk_residual, stmt, profile)` over hiding `ZkSlabVerifier`.
pub fn verify_membrane_fill(
    vk: &ResidualCircuitVk,
    stmt: &MembraneFillStatement,
    profile: BinZkProfile,
    proof: &MembraneFillProof,
) -> Result<(), MembraneError> {
    let rej = |coprocessor: &'static str| move |reason: String| MembraneError::Rejected { coprocessor, reason };
    if stmt.vk_digest != vk.vk_digest {
        return Err(rej("vk")("vk_digest mismatch".into()));
    }
    if stmt.counterparty_holes.len() != vk.num_holes {
        return Err(rej("statement")("counterparty_holes arity mismatch".into()));
    }
    if stmt.outputs.len() != vk.output_words.len() {
        return Err(rej("statement")("outputs arity mismatch".into()));
    }
    if vk.intmul_log_n().is_some() != proof.intmul.is_some() {
        return Err(rej("intmul")("intmul proof presence mismatch".into()));
    }
    if vk.shout_log_n().is_some() != proof.shout.is_some() {
        return Err(rej("shout")("shout proof presence mismatch".into()));
    }

    let layout = vk.build_layout()?;
    let mem_co = WordAndZkCo::new(&layout, "membrane", &vk.word_system)
        .map_err(|e| rej("membrane")(format!("{e:?}")))?;
    let mul_co = vk
        .intmul_log_n()
        .map(|lm| {
            IntMulZkCo::new(&layout, "intmul", IntMulMode::General { log_n: lm })
                .map_err(|e| rej("intmul")(format!("{e:?}")))
        })
        .transpose()?;
    let shout_co = vk
        .shout_log_n()
        .map(|ln| {
            SelfShoutZkCo::new(&layout, "lut_arena", "lut_q", vk.lut_log_k, ln, 6, ShoutDigitBase::Base4)
                .map_err(|e| rej("shout")(format!("{e:?}")))
        })
        .transpose()?;

    let wiring = vk.build_wiring(&layout, &mem_co, mul_co.as_ref(), shout_co.as_ref(), stmt);
    let wz = WiringZk(&wiring);

    let mut shapes = vec![mem_co.mask_degrees(&layout)];
    if let Some(mc) = &mul_co {
        shapes.push(mc.mask_degrees(&layout));
    }
    if let Some(sc) = &shout_co {
        shapes.push(sc.mask_degrees(&layout));
    }
    shapes.push(ZkCoProver::mask_degrees(&wz, &layout));

    let mut t = BinTranscript::new(PROTOCOL_MEMBRANE);
    let stmt_bytes = stmt.to_bytes();
    let mut sv = ZkSlabVerifier::new_with_profile(
        layout.clone(),
        &shapes,
        &proof.opening,
        &stmt_bytes,
        profile,
        &mut t,
    )
    .map_err(|e| MembraneError::Opening(format!("{e:?}")))?;

    sv.run(&mem_co, &proof.membrane, &mut t).map_err(|e| rej("membrane")(format!("{e:?}")))?;
    if let (Some(mc), Some(mp)) = (&mul_co, &proof.intmul) {
        sv.run(mc, mp, &mut t).map_err(|e| rej("intmul")(format!("{e:?}")))?;
    }
    if let (Some(sc), Some(sp)) = (&shout_co, &proof.shout) {
        sv.run(sc, sp, &mut t).map_err(|e| rej("shout")(format!("{e:?}")))?;
    }
    sv.run(&wz, &proof.wiring, &mut t).map_err(|e| rej("wiring")(format!("{e:?}")))?;
    sv.finish(&proof.opening, &mut t).map_err(|e| MembraneError::Opening(format!("{e:?}")))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a realistic `Bushel` vault caveat policy exercising all 64-bit ops, `gamma`,
    /// static public pruning, and guarded dynamic `SelfShout` LUT lookup.
    fn vault_caveat_spec() -> (Vec<Vec<u64>>, BushelMembraneSpec) {
        // Table 0: fee bps tier schedule [5, 10, 25, 50]
        // Table 1: multiplier schedule [1, 2, 3, 5]
        let tables = vec![vec![5, 10, 25, 50], vec![1, 2, 3, 5]];

        // Public static inputs:
        //   pub[0]: mode flag (0 = active vault policy, 1 = deprecated emergency branch with dead OOB LUT)
        //   pub[1]: fee mask (e.g. 0x03)
        //   pub[2]: static floor (e.g. 100)
        // Hidden owner state:
        //   hid[0]: secret balance
        //   hid[1]: secret rate_tier_idx (0..3)
        // Counterparty holes:
        //   hole[0]: requested withdrawal amount
        //   hole[1]: dynamic discount toggle (0 or 1)
        //   hole[2]: dynamic fee_idx (only valid when hole[1] != 0!)

        let masked_tier = MembraneExpr::bin_op(
            WordLcnfBinOp::And64,
            MembraneExpr::HiddenState(1),
            MembraneExpr::PubStatic(1),
        );
        // Active guarded `SelfShout` LUT lookup on secret `masked_tier` (in Table 1):
        let mult = MembraneExpr::lut_lookup(1, masked_tier);
        // Dynamic `gamma` guarding an optional `SelfShout` LUT lookup on `hole[2]`:
        // when `hole[1] == 0`, `hole[2]` may even be out-of-bounds (`u64::MAX`) without failing `lutSafe`!
        let dyn_fee = MembraneExpr::gamma(
            MembraneExpr::Hole(1),
            MembraneExpr::lut_lookup(0, MembraneExpr::Hole(2)),
            MembraneExpr::Const64(0),
        );
        // Total debit = (hole[0] * mult) + dyn_fee
        let scaled_req = MembraneExpr::bin_op(WordLcnfBinOp::Mul64, MembraneExpr::Hole(0), mult);
        let debit = MembraneExpr::bin_op(WordLcnfBinOp::Add64, scaled_req, dyn_fee);
        // Effective ceiling = (hid[0] - (pub[2] >> 1)) ^ 0
        let half_floor = MembraneExpr::shift_op(WordLcnfShiftOp::Lsr64, MembraneExpr::PubStatic(2), 1);
        let avail = MembraneExpr::bin_op(WordLcnfBinOp::Sub64, MembraneExpr::HiddenState(0), half_floor);
        // Authorization predicate: `debit < avail`
        let ok = MembraneExpr::bin_op(WordLcnfBinOp::Ltu64, debit.clone(), avail);

        // Statically dead arm (when `pub[0] == 0`) containing an out-of-bounds LUT lookup!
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

    #[test]
    fn residual_membrane_zero_meta_leakage_and_shrinkage() {
        let (tables, spec) = vault_caveat_spec();
        let pub_static = [0u64, 0x3, 100];

        // Capture with two wildly different secret owner states (including zeros and equal slots!).
        let cap_zero = capture_membrane(&tables, &spec, &pub_static, &[0, 0], [1, 2, 3, 4]).unwrap();
        let cap_rich = capture_membrane(&tables, &spec, &pub_static, &[10_000, 3], [9, 8, 7, 6]).unwrap();
        let cap_aliased = capture_membrane(&tables, &spec, &pub_static, &[77, 77], [5, 5, 5, 5]).unwrap();

        // CRITICAL PRIVACY LAW: `vk_residual` is 100% independent of `hidden_owner_state` and salt!
        assert_eq!(cap_zero.vk_residual.vk_digest, cap_rich.vk_residual.vk_digest);
        assert_eq!(cap_zero.vk_residual.vk_digest, cap_aliased.vk_residual.vk_digest);
        assert_eq!(cap_zero.vk_residual.to_bytes(), cap_rich.vk_residual.to_bytes());
        assert_eq!(cap_zero.vk_residual.to_bytes(), cap_aliased.vk_residual.to_bytes());
        assert_eq!(cap_zero.vk_residual.gate_count, cap_rich.vk_residual.gate_count);
        assert_eq!(cap_zero.vk_residual.lut_count, cap_rich.vk_residual.lut_count);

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

        // Case 2: Guarded `lutSafe` on inactive dynamic `gamma` branch!
        // `hole[1] = 0` disables the LUT branch, so `hole[2] = u64::MAX` (out of bounds!) SUCCEEDS!
        let holes_inactive_oob = [100u64, 0, u64::MAX];
        let (stmt2, proof2) =
            prove_membrane_fill(&captured, &holes_inactive_oob, BinZkProfile::Everyday80, [0xB2; 32]).unwrap();
        assert_eq!(stmt2.outputs, vec![1, 300]);
        verify_membrane_fill(&captured.vk_residual, &stmt2, BinZkProfile::Everyday80, &proof2).unwrap();

        // Case 3: Out-of-bounds LUT on ACTIVE dynamic `gamma` branch (`hole[1] = 1`, `hole[2] = 99`) MUST FAIL!
        let err = prove_membrane_fill(&captured, &[100u64, 1, 99], BinZkProfile::Everyday80, [0xC3; 32]);
        assert!(matches!(err, Err(MembraneError::LutOutOfBounds { table_id: 0, idx: 99 })));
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
