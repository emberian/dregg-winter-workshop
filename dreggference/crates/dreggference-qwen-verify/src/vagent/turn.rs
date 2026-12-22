// SPDX-License-Identifier: AGPL-3.0-or-later
//! The turn statement, its receipt, redaction, the LL(1) JSON replay and the bundle verifiers.

#[allow(unused_imports)]
use super::absent::*;
#[allow(unused_imports)]
use super::ext4::*;
#[allow(unused_imports)]
use super::gkr::*;
#[allow(unused_imports)]
use super::layer::*;
#[allow(unused_imports)]
use super::params::*;
#[allow(unused_imports)]
use super::pcs::*;
#[allow(unused_imports)]
use crate::field::*;
#[allow(unused_imports)]
use crate::par::*;
#[allow(unused_imports)]
use alloc::{
    borrow::ToOwned,
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
#[allow(unused_imports)]
use core::fmt;
#[allow(unused_imports)]
use core::ops::{Add, Mul, Neg, Sub};
#[allow(unused_imports)]
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    CShake256, CShake256Core,
};

/// Magic headers shared byte-for-byte with `Minidregg.Assurance.VerifiableAgentTurnWeld`.
pub const VASTMT01_MAGIC: &[u8; 8] = b"VASTMT01";

pub const VAGENT01_MAGIC: &[u8; 8] = b"VAGENT01";

/// Customization strings matching `Minidregg.Compiler.Tower256ContentCert` & `VerifiableAgentTurnWeld`.
pub(super) const MERKLE_LEAF_CUST: &[u8] = b"\x01MINIDREGG/TOWER256/MERKLE/LEAF/V1";

pub(super) const MERKLE_NODE_CUST: &[u8] = b"\x02MINIDREGG/TOWER256/MERKLE/NODE/V1";

pub const U1_STEP_CUST: &[u8] = b"\x07MINIDREGG/VAGENT01/U1/CHAIN/STEP/V1";

pub const U1_OUT_CUST: &[u8] = b"\x08MINIDREGG/VAGENT01/U1/OUT/WELD/V1";

pub const U1_VRF_CUST: &[u8] = b"\x09MINIDREGG/VAGENT01/U1/VRF/SELECT/V1";

pub const U1_PF_DIGEST_CUST: &[u8] = b"\x0AMINIDREGG/VAGENT01/U1/PF/DIGEST/V1";

pub(super) const NUM_LAYERS: usize = 24;

#[inline]
pub(super) fn depth_of_merkle(n: usize) -> usize {
    if n <= 1 {
        0
    } else {
        (usize::BITS - (n - 1).leading_zeros()) as usize
    }
}

pub(super) struct ContentMerkleCache {
    byte_leaves: [[u8; 32]; 256],
    zero_subtrees: [[u8; 32]; 24],
}

pub(super) fn content_merkle_cache() -> ContentMerkleCache {
    let mut byte_leaves = [[0u8; 32]; 256];
    for (b, leaf) in byte_leaves.iter_mut().enumerate() {
        // `0 :: (32 zeros ++ [1] ++ c8_le[32])` = 66 bytes
        let mut inp = [0u8; 66];
        inp[0] = 0;
        inp[33] = 1;
        inp[34] = b as u8;
        *leaf = cshake256_32(MERKLE_LEAF_CUST, &inp);
    }
    let mut zero_subtrees = [[0u8; 32]; 24];
    zero_subtrees[0] = byte_leaves[0];
    for h in 1..24 {
        zero_subtrees[h] = hash_tower256_merkle_node(&zero_subtrees[h - 1], &zero_subtrees[h - 1]);
    }
    ContentMerkleCache {
        byte_leaves,
        zero_subtrees,
    }
}

#[inline]
pub(super) fn hash_tower256_merkle_node(left: &[u8; 32], right: &[u8; 32]) -> [u8; 32] {
    let mut inp = [0u8; 131];
    inp[0] = 1;
    inp[33] = 1;
    inp[34..66].copy_from_slice(left);
    inp[98] = 1;
    inp[99..131].copy_from_slice(right);
    cshake256_32(MERKLE_NODE_CUST, &inp)
}

pub(super) fn content_root_strided(
    cache: &ContentMerkleCache,
    bytes: &[u8],
    total_leaves: usize,
    offset: usize,
    stride: usize,
    rem_depth: usize,
) -> [u8; 32] {
    if offset >= bytes.len() && rem_depth < 24 {
        return cache.zero_subtrees[rem_depth];
    }
    if stride >= total_leaves {
        let b = bytes.get(offset).copied().unwrap_or(0);
        cache.byte_leaves[b as usize]
    } else {
        let l = content_root_strided(
            cache,
            bytes,
            total_leaves,
            offset,
            stride * 2,
            rem_depth - 1,
        );
        let r = content_root_strided(
            cache,
            bytes,
            total_leaves,
            offset + stride,
            stride * 2,
            rem_depth - 1,
        );
        hash_tower256_merkle_node(&l, &r)
    }
}

/// Exact `Minidregg.Compiler.Tower256ContentCert.contentCommit(bytes)` (`cSHAKE256` LSB-split cube-Merkle root).
pub fn content_commit_cshake(bytes: &[u8]) -> [u8; 32] {
    let cache = content_merkle_cache();
    let d = depth_of_merkle(bytes.len());
    content_root_strided(&cache, bytes, 1usize << d, 0, 1, d)
}

#[derive(Clone)]
pub struct RedactRule {
    pub pat: Vec<u8>,
    pub body_pred: fn(u8) -> bool,
    pub repl: Vec<u8>,
}

#[inline]
pub(super) fn is_api_key_body_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'-'
}

#[inline]
pub(super) fn is_bearer_body_byte(b: u8) -> bool {
    is_api_key_body_byte(b) || matches!(b, b'.' | b'~' | b'+' | b'/' | b'=')
}

#[inline]
pub(super) fn is_pem_header_byte(b: u8) -> bool {
    b.is_ascii_uppercase() || b.is_ascii_digit() || b == b' ' || b == b'-'
}

#[inline]
pub(super) fn no_continuation(_: u8) -> bool {
    false
}

/// Exact 5-class production secret-redaction policy (`Theory.VerifiedAstTransducer.defaultSecretRules`).
pub fn default_secret_rules() -> Vec<RedactRule> {
    vec![
        RedactRule {
            pat: b"sk-".to_vec(),
            body_pred: is_api_key_body_byte,
            repl: b"[REDACTED_API_KEY]".to_vec(),
        },
        RedactRule {
            pat: b"Bearer ".to_vec(),
            body_pred: is_bearer_body_byte,
            repl: b"[REDACTED_BEARER]".to_vec(),
        },
        RedactRule {
            pat: b"-----BEGIN ".to_vec(),
            body_pred: is_pem_header_byte,
            repl: b"[REDACTED_PEM]".to_vec(),
        },
        RedactRule {
            pat: b"{{".to_vec(),
            body_pred: no_continuation,
            repl: b"[REDACTED_TPL]".to_vec(),
        },
        RedactRule {
            pat: b"ghp_".to_vec(),
            body_pred: is_api_key_body_byte,
            repl: b"[REDACTED_GH_PAT]".to_vec(),
        },
    ]
}

pub fn safe_replacement(pat: &[u8], repl: &[u8]) -> bool {
    if repl.is_empty() || (!pat.is_empty() && repl.windows(pat.len()).any(|w| w == pat)) {
        return false;
    }
    for k in 1..pat.len() {
        let p1 = &pat[..k];
        let p2 = &pat[k..];
        if repl.starts_with(p2) || p2.starts_with(repl) || repl.ends_with(p1) {
            return false;
        }
    }
    true
}

pub fn all_rules_safe(rules: &[RedactRule]) -> bool {
    rules
        .iter()
        .all(|rt| !rt.pat.is_empty() && rules.iter().all(|r| safe_replacement(&rt.pat, &r.repl)))
}

/// Exact `Theory.VerifiedAstTransducer.redactBytes` deterministic longest-match byte transducer.
pub fn redact_bytes_canonical(rules: &[RedactRule], input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    let mut pos = 0usize;
    while pos < input.len() {
        let rem = &input[pos..];
        let mut best: Option<(&[u8], usize)> = None;
        for r in rules {
            if !r.pat.is_empty() && rem.starts_with(&r.pat) {
                let mut len = r.pat.len();
                while len < rem.len() && (r.body_pred)(rem[len]) {
                    len += 1;
                }
                if best.is_none_or(|(_, bl)| bl < len) {
                    best = Some((&r.repl, len));
                }
            }
        }
        if let Some((repl, len)) = best {
            out.extend_from_slice(repl);
            pos += len;
        } else {
            out.push(input[pos]);
            pos += 1;
        }
    }
    out
}

/// Extracted `Mini` AST value (`Theory.VerifiedAstTransducer.MiniValue`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MiniValue {
    Byte(u8),
    Bytes(Vec<u8>),
    Digits(Vec<usize>),
    Nat(usize),
    ToolCall {
        tool: Vec<u8>,
        target: Vec<u8>,
        amount: usize,
    },
    CotToolCall {
        cot: Vec<u8>,
        tool: Vec<u8>,
        target: Vec<u8>,
        amount: usize,
    },
    BatchNil,
    BatchCons(Box<MiniValue>, Box<MiniValue>),
    Unit,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MiniNT {
    Root = 0,
    TopExpr = 1,
    ObjDispatch = 2,
    ToolRest = 3,
    CotRest = 4,
    BatchBody = 5,
    BatchTail = 6,
    StrVal = 7,
    Chars = 8,
    Esc = 9,
    NatVal = 10,
    Digits = 11,
    WS = 12,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MiniOp {
    PassAt(usize),
    UnitOp,
    StrUnquote,
    CharsNil,
    CharsCons(u8),
    CharsEsc,
    EscConst(u8),
    NatZero,
    NatPos(usize),
    DigitsNil,
    DigitsCons(usize),
    MkToolRest,
    MkCotRest,
    BatchEmpty,
    BatchCons,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CfgSym<T, NT> {
    Terminal(T),
    Nonterminal(NT),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttrRule<T, NT, SemOp> {
    pub lhs: NT,
    pub rhs: Vec<CfgSym<T, NT>>,
    pub op: SemOp,
}

pub struct AttrCfg<T, NT, SemOp, Val> {
    pub initial: NT,
    pub rules: Vec<AttrRule<T, NT, SemOp>>,
    pub term_val: fn(T) -> Val,
    pub eval_op: fn(&SemOp, &[Val]) -> Result<Val, String>,
}

pub(super) fn eval_mini_op(op: &MiniOp, vs: &[MiniValue]) -> Result<MiniValue, String> {
    match *op {
        MiniOp::PassAt(i) => Ok(vs.get(i).cloned().unwrap_or(MiniValue::Unit)),
        MiniOp::UnitOp => Ok(MiniValue::Unit),
        MiniOp::StrUnquote => Ok(vs
            .get(1)
            .cloned()
            .unwrap_or_else(|| MiniValue::Bytes(Vec::new()))),
        MiniOp::CharsNil => Ok(MiniValue::Bytes(Vec::new())),
        MiniOp::CharsCons(b) => match vs.get(1) {
            Some(MiniValue::Bytes(tail)) => {
                let mut v = Vec::with_capacity(1 + tail.len());
                v.push(b);
                v.extend_from_slice(tail);
                Ok(MiniValue::Bytes(v))
            }
            _ => Ok(MiniValue::Bytes(vec![b])),
        },
        MiniOp::CharsEsc => match (vs.get(1), vs.get(2)) {
            (Some(MiniValue::Byte(b)), Some(MiniValue::Bytes(tail))) => {
                let mut v = Vec::with_capacity(1 + tail.len());
                v.push(*b);
                v.extend_from_slice(tail);
                Ok(MiniValue::Bytes(v))
            }
            _ => Ok(MiniValue::Bytes(Vec::new())),
        },
        MiniOp::EscConst(b) => Ok(MiniValue::Byte(b)),
        MiniOp::NatZero => Ok(MiniValue::Nat(0)),
        MiniOp::NatPos(d0) => match vs.get(1) {
            Some(MiniValue::Digits(ds)) => {
                let mut acc = d0;
                for &d in ds {
                    acc = acc
                        .checked_mul(10)
                        .and_then(|v| v.checked_add(d))
                        .ok_or_else(|| "MiniOp::NatPos decimal overflow (>= 2^64)".to_string())?;
                }
                Ok(MiniValue::Nat(acc))
            }
            _ => Ok(MiniValue::Nat(d0)),
        },
        MiniOp::DigitsNil => Ok(MiniValue::Digits(Vec::new())),
        MiniOp::DigitsCons(d) => match vs.get(1) {
            Some(MiniValue::Digits(ds)) => {
                let mut v = Vec::with_capacity(1 + ds.len());
                v.push(d);
                v.extend_from_slice(ds);
                Ok(MiniValue::Digits(v))
            }
            _ => Ok(MiniValue::Digits(vec![d])),
        },
        MiniOp::MkToolRest => match (vs.get(7), vs.get(22), vs.get(37)) {
            (
                Some(MiniValue::Bytes(tool)),
                Some(MiniValue::Bytes(target)),
                Some(MiniValue::Nat(amount)),
            ) => Ok(MiniValue::ToolCall {
                tool: tool.clone(),
                target: target.clone(),
                amount: *amount,
            }),
            _ => Ok(MiniValue::Unit),
        },
        MiniOp::MkCotRest => match (vs.get(6), vs.get(19), vs.get(34), vs.get(49)) {
            (
                Some(MiniValue::Bytes(cot)),
                Some(MiniValue::Bytes(tool)),
                Some(MiniValue::Bytes(target)),
                Some(MiniValue::Nat(amount)),
            ) => Ok(MiniValue::CotToolCall {
                cot: cot.clone(),
                tool: tool.clone(),
                target: target.clone(),
                amount: *amount,
            }),
            _ => Ok(MiniValue::Unit),
        },
        MiniOp::BatchEmpty => Ok(MiniValue::BatchNil),
        MiniOp::BatchCons => match vs {
            [item, _, rest] | [_, _, item, _, rest] => Ok(MiniValue::BatchCons(
                Box::new(item.clone()),
                Box::new(rest.clone()),
            )),
            _ => Ok(MiniValue::BatchNil),
        },
    }
}

/// Exact 139-rule `miniJsonCfg` matching `Theory.VerifiedAstTransducer.miniJsonCfg` rule-for-rule.
pub fn mini_json_cfg() -> AttrCfg<u8, MiniNT, MiniOp, MiniValue> {
    use CfgSym::{Nonterminal as Nt, Terminal as T};
    use MiniNT::*;
    let lit = |s: &[u8]| -> Vec<CfgSym<u8, MiniNT>> { s.iter().map(|&b| T(b)).collect() };

    let mut tool_rest = Vec::new();
    tool_rest.extend(lit(b"ool\""));
    tool_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(StrVal), Nt(WS), T(b','), Nt(WS)]);
    tool_rest.extend(lit(b"\"target\""));
    tool_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(StrVal), Nt(WS), T(b','), Nt(WS)]);
    tool_rest.extend(lit(b"\"amount\""));
    tool_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(NatVal), Nt(WS), T(b'}')]);

    let mut cot_rest = Vec::new();
    cot_rest.extend(lit(b"ot\""));
    cot_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(StrVal), Nt(WS), T(b','), Nt(WS)]);
    cot_rest.extend(lit(b"\"tool\""));
    cot_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(StrVal), Nt(WS), T(b','), Nt(WS)]);
    cot_rest.extend(lit(b"\"target\""));
    cot_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(StrVal), Nt(WS), T(b','), Nt(WS)]);
    cot_rest.extend(lit(b"\"amount\""));
    cot_rest.extend([Nt(WS), T(b':'), Nt(WS), Nt(NatVal), Nt(WS), T(b'}')]);

    let mut rules = vec![
        AttrRule {
            lhs: Root,
            rhs: vec![Nt(WS), Nt(TopExpr), Nt(WS)],
            op: MiniOp::PassAt(1),
        },
        AttrRule {
            lhs: TopExpr,
            rhs: vec![T(b'{'), Nt(WS), T(b'"'), Nt(ObjDispatch)],
            op: MiniOp::PassAt(3),
        },
        AttrRule {
            lhs: TopExpr,
            rhs: vec![T(b'['), Nt(WS), Nt(BatchBody), T(b']')],
            op: MiniOp::PassAt(2),
        },
        AttrRule {
            lhs: ObjDispatch,
            rhs: vec![T(b't'), Nt(ToolRest)],
            op: MiniOp::PassAt(1),
        },
        AttrRule {
            lhs: ObjDispatch,
            rhs: vec![T(b'c'), Nt(CotRest)],
            op: MiniOp::PassAt(1),
        },
        AttrRule {
            lhs: ToolRest,
            rhs: tool_rest,
            op: MiniOp::MkToolRest,
        },
        AttrRule {
            lhs: CotRest,
            rhs: cot_rest,
            op: MiniOp::MkCotRest,
        },
        AttrRule {
            lhs: BatchBody,
            rhs: vec![Nt(TopExpr), Nt(WS), Nt(BatchTail)],
            op: MiniOp::BatchCons,
        },
        AttrRule {
            lhs: BatchBody,
            rhs: vec![],
            op: MiniOp::BatchEmpty,
        },
        AttrRule {
            lhs: BatchTail,
            rhs: vec![T(b','), Nt(WS), Nt(TopExpr), Nt(WS), Nt(BatchTail)],
            op: MiniOp::BatchCons,
        },
        AttrRule {
            lhs: BatchTail,
            rhs: vec![],
            op: MiniOp::BatchEmpty,
        },
        AttrRule {
            lhs: WS,
            rhs: vec![T(b' '), Nt(WS)],
            op: MiniOp::UnitOp,
        },
        AttrRule {
            lhs: WS,
            rhs: vec![T(b'\t'), Nt(WS)],
            op: MiniOp::UnitOp,
        },
        AttrRule {
            lhs: WS,
            rhs: vec![T(b'\n'), Nt(WS)],
            op: MiniOp::UnitOp,
        },
        AttrRule {
            lhs: WS,
            rhs: vec![T(b'\r'), Nt(WS)],
            op: MiniOp::UnitOp,
        },
        AttrRule {
            lhs: WS,
            rhs: vec![],
            op: MiniOp::UnitOp,
        },
        AttrRule {
            lhs: StrVal,
            rhs: vec![T(b'"'), Nt(Chars), T(b'"')],
            op: MiniOp::StrUnquote,
        },
        AttrRule {
            lhs: Chars,
            rhs: vec![T(b'\\'), Nt(Esc), Nt(Chars)],
            op: MiniOp::CharsEsc,
        },
        AttrRule {
            lhs: Chars,
            rhs: vec![],
            op: MiniOp::CharsNil,
        },
        AttrRule {
            lhs: Esc,
            rhs: vec![T(b'"')],
            op: MiniOp::EscConst(b'"'),
        },
        AttrRule {
            lhs: Esc,
            rhs: vec![T(b'\\')],
            op: MiniOp::EscConst(b'\\'),
        },
        AttrRule {
            lhs: Esc,
            rhs: vec![T(b'/')],
            op: MiniOp::EscConst(b'/'),
        },
        AttrRule {
            lhs: Esc,
            rhs: vec![T(b'n')],
            op: MiniOp::EscConst(b'\n'),
        },
        AttrRule {
            lhs: Esc,
            rhs: vec![T(b'r')],
            op: MiniOp::EscConst(b'\r'),
        },
        AttrRule {
            lhs: Esc,
            rhs: vec![T(b't')],
            op: MiniOp::EscConst(b'\t'),
        },
        AttrRule {
            lhs: NatVal,
            rhs: vec![T(b'0')],
            op: MiniOp::NatZero,
        },
        AttrRule {
            lhs: Digits,
            rhs: vec![],
            op: MiniOp::DigitsNil,
        },
    ];
    for k in 0..9u8 {
        let d = k + 1;
        rules.push(AttrRule {
            lhs: NatVal,
            rhs: vec![T(b'0' + d), Nt(Digits)],
            op: MiniOp::NatPos(d as usize),
        });
    }
    for d in 0..10u8 {
        rules.push(AttrRule {
            lhs: Digits,
            rhs: vec![T(b'0' + d), Nt(Digits)],
            op: MiniOp::DigitsCons(d as usize),
        });
    }
    for k in 0..95u8 {
        let b = 0x20 + k;
        if b != b'"' && b != b'\\' {
            rules.push(AttrRule {
                lhs: Chars,
                rhs: vec![T(b), Nt(Chars)],
                op: MiniOp::CharsCons(b),
            });
        }
    }
    assert_eq!(rules.len(), 139);
    AttrCfg {
        initial: Root,
        rules,
        term_val: MiniValue::Byte,
        eval_op: eval_mini_op,
    }
}

pub(super) enum WorkItem<T, NT, SemOp> {
    Sym(CfgSym<T, NT>),
    Reduce(SemOp, usize),
}

pub fn exec_mini_attr_replay(rule_indices: &[usize], input: &[u8]) -> Result<MiniValue, String> {
    let cfg = mini_json_cfg();
    let mut cstk = vec![WorkItem::Sym(CfgSym::Nonterminal(cfg.initial))];
    let mut vstk: Vec<MiniValue> = Vec::new();
    let mut rpos = 0usize;
    let mut ipos = 0usize;

    while let Some(top) = cstk.pop() {
        match top {
            WorkItem::Sym(CfgSym::Terminal(exp)) => {
                let Some(&act) = input.get(ipos) else {
                    return Err("replay unexpected EOF".to_string());
                };
                if act != exp {
                    return Err("replay terminal mismatch".to_string());
                }
                ipos += 1;
                vstk.push((cfg.term_val)(exp));
            }
            WorkItem::Sym(CfgSym::Nonterminal(nt)) => {
                let Some(&ridx) = rule_indices.get(rpos) else {
                    return Err("replay ran out of rules".to_string());
                };
                let Some(rule) = cfg.rules.get(ridx) else {
                    return Err("replay rule index out of bounds".to_string());
                };
                if rule.lhs != nt {
                    return Err("replay rule LHS mismatch".to_string());
                }
                rpos += 1;
                cstk.push(WorkItem::Reduce(rule.op, rule.rhs.len()));
                for s in rule.rhs.iter().rev() {
                    cstk.push(WorkItem::Sym(*s));
                }
            }
            WorkItem::Reduce(op, k) => {
                if vstk.len() < k {
                    return Err("replay stack underflow".to_string());
                }
                let split = vstk.len() - k;
                let red = (cfg.eval_op)(&op, &vstk[split..])?;
                vstk.truncate(split);
                vstk.push(red);
            }
        }
    }
    if rpos != rule_indices.len() || ipos != input.len() || vstk.len() != 1 {
        return Err("replay incomplete consumption".to_string());
    }
    Ok(vstk.pop().unwrap())
}

/// Encode `Nat` in `Theory.StreamCodec.nat` format (`base-255` LE digits + `0xFF` terminator).
pub fn stream_encode_nat(mut value: usize, out: &mut Vec<u8>) {
    while value > 0 {
        out.push((value % 255) as u8);
        value /= 255;
    }
    out.push(255u8);
}

/// Decode `Nat` in `Theory.StreamCodec.nat` format, rejecting non-canonical trailing `0` digits.
pub fn stream_decode_nat(bytes: &[u8], pos: &mut usize) -> Result<usize, String> {
    let start = *pos;
    while *pos < bytes.len() && bytes[*pos] != 255 {
        *pos += 1;
    }
    if *pos >= bytes.len() {
        return Err("unterminated StreamCodec.nat".to_string());
    }
    let digits = &bytes[start..*pos];
    *pos += 1; // consume 255 terminator
    if let Some(&last) = digits.last() {
        if last == 0 {
            return Err("non-canonical trailing zero digit in StreamCodec.nat".to_string());
        }
    }
    let mut acc = 0usize;
    for &d in digits.iter().rev() {
        acc = acc
            .checked_mul(255)
            .and_then(|v| v.checked_add(d as usize))
            .ok_or_else(|| "StreamCodec.nat overflow".to_string())?;
    }
    Ok(acc)
}

pub fn stream_decode_bytes(bytes: &[u8], pos: &mut usize) -> Result<Vec<u8>, String> {
    let len = stream_decode_nat(bytes, pos)?;
    let end = pos.checked_add(len).ok_or("bytesStream overflow")?;
    if end > bytes.len() {
        return Err("bytesStream truncated".to_string());
    }
    let v = bytes[*pos..end].to_vec();
    *pos = end;
    Ok(v)
}

pub fn stream_decode_digest32(bytes: &[u8], pos: &mut usize) -> Result<[u8; 32], String> {
    let end = pos.checked_add(32).ok_or("digest256 overflow")?;
    if end > bytes.len() {
        return Err("digest256Stream truncated (< 32 octets)".to_string());
    }
    let mut d = [0u8; 32];
    d.copy_from_slice(&bytes[*pos..end]);
    *pos = end;
    Ok(d)
}

pub(super) const MAX_MINI_VALUE_DEPTH: usize = 512;

pub fn stream_decode_mini_value(bytes: &[u8], pos: &mut usize) -> Result<MiniValue, String> {
    let mut fuel = bytes.len().saturating_sub(*pos);
    stream_decode_mini_value_inner(bytes, pos, &mut fuel, 0)
}

pub(super) fn stream_decode_mini_value_inner(
    bytes: &[u8],
    pos: &mut usize,
    fuel: &mut usize,
    depth: usize,
) -> Result<MiniValue, String> {
    if *fuel == 0 || depth > MAX_MINI_VALUE_DEPTH {
        return Err("MiniValue recursion depth or fuel exceeded".to_string());
    }
    *fuel -= 1;
    if *pos >= bytes.len() {
        return Err("MiniValue tag EOF".to_string());
    }
    let tag = bytes[*pos];
    *pos += 1;
    match tag {
        0 => {
            if *pos >= bytes.len() {
                return Err("vByte EOF".to_string());
            }
            let b = bytes[*pos];
            *pos += 1;
            Ok(MiniValue::Byte(b))
        }
        1 => Ok(MiniValue::Bytes(stream_decode_bytes(bytes, pos)?)),
        2 => {
            let cnt = stream_decode_nat(bytes, pos)?;
            if cnt > bytes.len().saturating_sub(*pos) {
                return Err("MiniValue Digits count exceeds remaining wire bytes".to_string());
            }
            let mut ds = Vec::with_capacity(cnt.min(1024));
            for _ in 0..cnt {
                ds.push(stream_decode_nat(bytes, pos)?);
            }
            Ok(MiniValue::Digits(ds))
        }
        3 => Ok(MiniValue::Nat(stream_decode_nat(bytes, pos)?)),
        4 => {
            let tool = stream_decode_bytes(bytes, pos)?;
            let target = stream_decode_bytes(bytes, pos)?;
            let amount = stream_decode_nat(bytes, pos)?;
            Ok(MiniValue::ToolCall {
                tool,
                target,
                amount,
            })
        }
        5 => {
            let cot = stream_decode_bytes(bytes, pos)?;
            let tool = stream_decode_bytes(bytes, pos)?;
            let target = stream_decode_bytes(bytes, pos)?;
            let amount = stream_decode_nat(bytes, pos)?;
            Ok(MiniValue::CotToolCall {
                cot,
                tool,
                target,
                amount,
            })
        }
        6 => Ok(MiniValue::BatchNil),
        7 => {
            let hd = stream_decode_mini_value_inner(bytes, pos, fuel, depth + 1)?;
            let tl = stream_decode_mini_value_inner(bytes, pos, fuel, depth + 1)?;
            Ok(MiniValue::BatchCons(Box::new(hd), Box::new(tl)))
        }
        8 => Ok(MiniValue::Unit),
        _ => Err(format!("invalid MiniValue wire tag {tag}")),
    }
}

/// Compute `u1ChainFold` + `u1TurnHead` matching `Assurance/VerifiableAgentTurnWeld.lean` byte-for-byte.
pub fn compute_u1_turn_head_cshake(
    weight_root: &[u8; 32],
    prompt_root: &[u8; 32],
    prompt_len: usize,
    boundary_roots: &[[u8; 32]],
    u1_proof_digest: &[u8; 32],
    raw_len: usize,
    raw_root: &[u8; 32],
) -> [u8; 32] {
    let mut init_frame = Vec::with_capacity(80);
    stream_encode_nat(0, &mut init_frame);
    init_frame.extend_from_slice(weight_root);
    stream_encode_nat(prompt_len, &mut init_frame);
    init_frame.extend_from_slice(prompt_root);
    let mut acc = cshake256_32(U1_STEP_CUST, &init_frame);

    for (idx, b_root) in boundary_roots.iter().enumerate() {
        let mut step_frame = Vec::with_capacity(80);
        stream_encode_nat(1, &mut step_frame);
        step_frame.extend_from_slice(&acc);
        stream_encode_nat(idx, &mut step_frame);
        step_frame.extend_from_slice(b_root);
        acc = cshake256_32(U1_STEP_CUST, &step_frame);
    }

    let mut out_frame = Vec::with_capacity(112);
    out_frame.extend_from_slice(&acc);
    stream_encode_nat(boundary_roots.len(), &mut out_frame);
    out_frame.extend_from_slice(u1_proof_digest);
    stream_encode_nat(raw_len, &mut out_frame);
    out_frame.extend_from_slice(raw_root);
    cshake256_32(U1_OUT_CUST, &out_frame)
}

/// Deterministic Fiat-Shamir VRF layer selection matching `Assurance/VerifiableAgentTurnWeld.lean` byte-for-byte.
pub fn compute_u1_vrf_layer_cshake(
    weight_root: &[u8; 32],
    boundary_roots: &[[u8; 32]],
    clean_root: &[u8; 32],
    num_layers: usize,
) -> usize {
    pub(super) const GDN_LAYERS: [usize; 18] = [
        0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22,
    ];
    let mut frame = Vec::with_capacity(96 + boundary_roots.len() * 32);
    frame.extend_from_slice(weight_root);
    stream_encode_nat(boundary_roots.len(), &mut frame);
    for b in boundary_roots {
        frame.extend_from_slice(b);
    }
    frame.extend_from_slice(clean_root);
    stream_encode_nat(num_layers, &mut frame);
    let dig = cshake256_32(U1_VRF_CUST, &frame);
    let low32 = u32::from_le_bytes(dig[0..4].try_into().unwrap()) as usize;
    if num_layers == 24 {
        GDN_LAYERS[low32 % GDN_LAYERS.len()]
    } else if num_layers == 0 {
        0
    } else {
        low32 % num_layers
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiableAgentTurnStmt {
    pub weight_root: [u8; 32],
    pub prompt_length: usize,
    pub prompt_root: [u8; 32],
    pub num_layers: usize,
    pub turn_chain_root: [u8; 32],
    pub raw_length: usize,
    pub raw_root: [u8; 32],
    pub clean_length: usize,
    pub clean_root: [u8; 32],
    pub claimed_ast: MiniValue,
}

impl VerifiableAgentTurnStmt {
    pub fn from_stream_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 8 || &bytes[0..8] != VASTMT01_MAGIC {
            return Err("invalid VASTMT01 magic".to_string());
        }
        let mut pos = 8usize;
        let weight_root = stream_decode_digest32(bytes, &mut pos)?;
        let prompt_length = stream_decode_nat(bytes, &mut pos)?;
        let prompt_root = stream_decode_digest32(bytes, &mut pos)?;
        let num_layers = stream_decode_nat(bytes, &mut pos)?;
        let turn_chain_root = stream_decode_digest32(bytes, &mut pos)?;
        let raw_length = stream_decode_nat(bytes, &mut pos)?;
        let raw_root = stream_decode_digest32(bytes, &mut pos)?;
        let clean_length = stream_decode_nat(bytes, &mut pos)?;
        let clean_root = stream_decode_digest32(bytes, &mut pos)?;
        let claimed_ast = stream_decode_mini_value(bytes, &mut pos)?;
        if pos != bytes.len() {
            return Err(format!("trailing {} bytes in VASTMT01", bytes.len() - pos));
        }
        Ok(Self {
            weight_root,
            prompt_length,
            prompt_root,
            num_layers,
            turn_chain_root,
            raw_length,
            raw_root,
            clean_length,
            clean_root,
            claimed_ast,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiableAgentTurnReceipt {
    pub prompt_bytes: Vec<u8>,
    pub boundary_roots: Vec<[u8; 32]>,
    pub audited_layer: usize,
    pub audited_b_in_root: [u8; 32],
    pub audited_b_out_root: [u8; 32],
    pub u1_proof_digest: [u8; 32],
    pub w_raw: Vec<u8>,
    pub w_clean: Vec<u8>,
    pub rule_indices: Vec<usize>,
}

impl VerifiableAgentTurnReceipt {
    pub fn from_stream_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 8 || &bytes[0..8] != VAGENT01_MAGIC {
            return Err("invalid VAGENT01 magic".to_string());
        }
        let mut pos = 8usize;
        let prompt_bytes = stream_decode_bytes(bytes, &mut pos)?;
        let nb = stream_decode_nat(bytes, &mut pos)?;
        if nb > 256 {
            return Err("excessive boundary_roots len".to_string());
        }
        let mut boundary_roots = Vec::with_capacity(nb);
        for _ in 0..nb {
            boundary_roots.push(stream_decode_digest32(bytes, &mut pos)?);
        }
        let audited_layer = stream_decode_nat(bytes, &mut pos)?;
        let audited_b_in_root = stream_decode_digest32(bytes, &mut pos)?;
        let audited_b_out_root = stream_decode_digest32(bytes, &mut pos)?;
        let u1_proof_digest = stream_decode_digest32(bytes, &mut pos)?;
        let w_raw = stream_decode_bytes(bytes, &mut pos)?;
        let w_clean = stream_decode_bytes(bytes, &mut pos)?;
        let nr = stream_decode_nat(bytes, &mut pos)?;
        if nr > 100_000 {
            return Err("excessive rule_indices len".to_string());
        }
        let mut rule_indices = Vec::with_capacity(nr);
        for _ in 0..nr {
            rule_indices.push(stream_decode_nat(bytes, &mut pos)?);
        }
        if pos != bytes.len() {
            return Err(format!("trailing {} bytes in VAGENT01", bytes.len() - pos));
        }
        Ok(Self {
            prompt_bytes,
            boundary_roots,
            audited_layer,
            audited_b_in_root,
            audited_b_out_root,
            u1_proof_digest,
            w_raw,
            w_clean,
            rule_indices,
        })
    }
}

/// Exact Rust mirror of Lean's `verifyAgentTurnBytes : List UInt8 -> List UInt8 -> Bool`.
pub fn verify_agent_turn_weld_bytes(stmt_bytes: &[u8], receipt_bytes: &[u8]) -> Result<(), String> {
    let stmt = VerifiableAgentTurnStmt::from_stream_bytes(stmt_bytes)?;
    let rcpt = VerifiableAgentTurnReceipt::from_stream_bytes(receipt_bytes)?;

    if stmt.num_layers == 0 || stmt.num_layers.checked_add(1) != Some(rcpt.boundary_roots.len()) {
        return Err("U1 boundary count != num_layers + 1".to_string());
    }
    if rcpt.audited_layer >= stmt.num_layers {
        return Err("audited_layer >= num_layers".to_string());
    }
    let exp_vrf = compute_u1_vrf_layer_cshake(
        &stmt.weight_root,
        &rcpt.boundary_roots,
        &stmt.clean_root,
        stmt.num_layers,
    );
    if rcpt.audited_layer != exp_vrf {
        return Err("Fiat-Shamir VRF audited_layer mismatch".to_string());
    }
    if rcpt.boundary_roots[rcpt.audited_layer] != rcpt.audited_b_in_root
        || rcpt.boundary_roots[rcpt.audited_layer + 1] != rcpt.audited_b_out_root
    {
        return Err("audited boundary in/out root mismatch".to_string());
    }
    if rcpt.prompt_bytes.len() != stmt.prompt_length
        || content_commit_cshake(&rcpt.prompt_bytes) != stmt.prompt_root
    {
        return Err("TK prompt (length, contentCommit) mismatch".to_string());
    }
    let recomputed_head = compute_u1_turn_head_cshake(
        &stmt.weight_root,
        &stmt.prompt_root,
        stmt.prompt_length,
        &rcpt.boundary_roots,
        &rcpt.u1_proof_digest,
        stmt.raw_length,
        &stmt.raw_root,
    );
    if recomputed_head != stmt.turn_chain_root {
        return Err("U1 turnChainRoot mismatch (TK boundary/output splice refused)".to_string());
    }

    let rules = default_secret_rules();
    if !all_rules_safe(&rules) {
        return Err("unsafe redaction rules".to_string());
    }
    if rcpt.w_raw.len() != stmt.raw_length || content_commit_cshake(&rcpt.w_raw) != stmt.raw_root {
        return Err("w_raw (length, contentCommit) mismatch".to_string());
    }
    if rcpt.w_clean.len() != stmt.clean_length
        || content_commit_cshake(&rcpt.w_clean) != stmt.clean_root
    {
        return Err("w_clean (length, contentCommit) mismatch".to_string());
    }
    if rcpt.w_clean != redact_bytes_canonical(&rules, &rcpt.w_raw) {
        return Err("w_clean != redactBytes defaultSecretRules w_raw".to_string());
    }
    let ast = exec_mini_attr_replay(&rcpt.rule_indices, &rcpt.w_clean)?;
    if ast != stmt.claimed_ast {
        return Err("extracted AST != stmt.claimed_ast".to_string());
    }
    Ok(())
}

pub(super) const HARDENED_U1_MAGIC: &[u8; 8] = b"QW35U1P2";

pub(super) const UW_SHIFT_BIAS: u32 = 65_536; // `2^16` -> `uw_shifted in [0, 2^17)` <=> signed `UW in [-65536, 65536)`

pub(super) const UW_RANGE_BITS: usize = 17;

pub(super) const RHS_SHIFT_BIAS: u32 = 16_384; // `2^14` -> `rhs_shifted in [0, 2^15)` <=> signed `RHS in [-16384, 16384)`

pub(super) const RHS_RANGE_BITS: usize = 15;

/// Collision-free stride-`4096` public DFA table `tuple = q + 8 * b + 4096 * q_next`.
/// Because `q in [0, 8)` and `b in [0, 512)`, `(q, b, q_next) -> q + 8*b + 4096*q_next` is
/// Injective over Z and BabyBear (`8 * 512 == 4096`, eliminating the `2048`-stride overlap).
pub fn build_accepting_sk_dfa_public_table_stride4096() -> Vec<u32> {
    let mut entries = Vec::with_capacity(2048);
    for q in 0..4u8 {
        for b in 0..=255u8 {
            let q_next = padded_complement_sk_step(q, b);
            if q_next < 4 {
                let tuple = (q as u32) + 8 * (b as u32) + 4096 * (q_next as u32);
                entries.push(tuple);
            }
        }
        // Tail EOF transition `b = 256`: `q_next == q` (`b in [257, 512)` has NO entries in this table)
        let pad_tuple = (q as u32) + 8 * 256 + 4096 * (q as u32);
        entries.push(pad_tuple);
    }
    let filler = entries[0];
    while entries.len() < 2048 {
        entries.push(filler);
    }
    entries
}

pub(super) fn eval_shift_kernel_mle_checked(z: &[Ext4], u_pt: &[Ext4]) -> Result<Ext4, String> {
    if z.len() != u_pt.len() {
        return Err("shift kernel dimension mismatch (kappa != m)".to_string());
    }
    let eq_z = build_eq_table_lsb_ext4(z);
    let eq_u = build_eq_table_lsb_ext4(u_pt);
    let n = eq_z.len();
    let mut acc = Ext4::ZERO;
    for t in 0..(n - 1) {
        acc = acc.add(eq_z[t].mul(eq_u[t + 1]));
    }
    Ok(acc)
}

/// Public multilinear extension of `1[t >= word_len]` over `t in 0..pad_len` (`O(pad_len)` = `2048` ops).
pub(super) fn eval_eof_indicator_mle(word_len: usize, pad_len: usize, z_pt: &[Ext4]) -> Ext4 {
    let eq_z = build_eq_table_lsb_ext4(z_pt);
    let mut acc = Ext4::ZERO;
    for &ez in &eq_z[word_len..pad_len] {
        acc = acc.add(ez);
    }
    acc
}

/// Hardened zero-cleartext ZK `Absent("sk-...")` DFA receipt closing BOTH:
/// 1) Stride-`4096` tuple injectivity + position-dependent `t < word_len => b[t] in [0, 256)` and `t >= word_len => b[t] == 256`,
/// 2) `248`-bit Schwartz-Zippel MLE binding of `opt_cleartext_bytes` (`w_clean`) against `bytes_pcs_root` at `(z_dfa_leaf, z_b8_leaf)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HardenedPaddedAbsenceZkReceipt {
    pub word_len: usize,
    pub pad_len: usize,
    pub final_state: u8,
    pub content_root: [u8; 32],
    pub bytes_pcs_root: [u8; 32],
    pub q_pcs_root: [u8; 32],
    pub q_next_pcs_root: [u8; 32],
    pub mult_dfa_pcs_root: [u8; 32],
    pub mult_b8_pcs_root: [u8; 32],
    pub mult_q_pcs_root: [u8; 32],
    pub dfa_d1b_proof: D1bRangeExt4Proof,
    pub q_at_dfa_leaf: Ext4,
    pub b_at_dfa_leaf: Ext4,
    pub q_next_at_dfa_leaf: Ext4,
    pub b_pad_at_zb8: Ext4,
    pub q_next_at_zsh: Ext4,
    pub b8_range_proof: D1bRangeExt4Proof,
    pub q_range_proof: D1bRangeExt4Proof,
    pub shift_gruen_proof: GruenMode2Ext4Proof,
    pub bytes_pcs_proof: PcsOpeningProof,
    pub q_pcs_proof: PcsOpeningProof,
    pub q_next_pcs_proof: PcsOpeningProof,
    pub mult_dfa_pcs_proof: PcsOpeningProof,
    pub mult_b8_pcs_proof: PcsOpeningProof,
    pub mult_q_pcs_proof: PcsOpeningProof,
}

impl HardenedPaddedAbsenceZkReceipt {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let word_len = cur.read_u32()? as usize;
        let pad_len = cur.read_u32()? as usize;
        let final_state = cur.read_u8()?;
        let content_root = cur.read_arr32()?;
        let bytes_pcs_root = cur.read_arr32()?;
        let q_pcs_root = cur.read_arr32()?;
        let q_next_pcs_root = cur.read_arr32()?;
        let mult_dfa_pcs_root = cur.read_arr32()?;
        let mult_b8_pcs_root = cur.read_arr32()?;
        let mult_q_pcs_root = cur.read_arr32()?;
        let dfa_d1b_proof = D1bRangeExt4Proof::read_from(cur)?;
        let q_at_dfa_leaf = cur.read_ext4()?;
        let b_at_dfa_leaf = cur.read_ext4()?;
        let q_next_at_dfa_leaf = cur.read_ext4()?;
        let b_pad_at_zb8 = cur.read_ext4()?;
        let q_next_at_zsh = cur.read_ext4()?;
        let b8_range_proof = D1bRangeExt4Proof::read_from(cur)?;
        let q_range_proof = D1bRangeExt4Proof::read_from(cur)?;
        let shift_gruen_proof = GruenMode2Ext4Proof::read_from(cur)?;
        let bytes_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let q_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let q_next_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let mult_dfa_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let mult_b8_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let mult_q_pcs_proof = PcsOpeningProof::read_from(cur)?;
        Ok(Self {
            word_len,
            pad_len,
            final_state,
            content_root,
            bytes_pcs_root,
            q_pcs_root,
            q_next_pcs_root,
            mult_dfa_pcs_root,
            mult_b8_pcs_root,
            mult_q_pcs_root,
            dfa_d1b_proof,
            q_at_dfa_leaf,
            b_at_dfa_leaf,
            q_next_at_dfa_leaf,
            b_pad_at_zb8,
            q_next_at_zsh,
            b8_range_proof,
            q_range_proof,
            shift_gruen_proof,
            bytes_pcs_proof,
            q_pcs_proof,
            q_next_pcs_proof,
            mult_dfa_pcs_proof,
            mult_b8_pcs_proof,
            mult_q_pcs_proof,
        })
    }
}

pub fn verify_hardened_padded_absence_zk(
    expected_content_root: &[u8; 32],
    opt_cleartext_bytes: Option<&[u8]>,
    receipt: &HardenedPaddedAbsenceZkReceipt,
    tr: &mut CShakeTranscript,
) -> Result<(), String> {
    if &receipt.content_root != expected_content_root {
        return Err("P6 content_root binding mismatch".to_string());
    }
    if receipt.final_state >= 4 {
        return Err("Absent(\"sk-...\") rejected: final DFA state >= 4".to_string());
    }
    if !receipt.pad_len.is_power_of_two()
        || receipt.pad_len < 2048
        || receipt
            .word_len
            .checked_add(2)
            .is_none_or(|n| n > receipt.pad_len)
    {
        return Err("invalid HardenedPaddedAbsenceZkReceipt pad_len".to_string());
    }
    let mut root_in = [0u8; 40];
    root_in[0..8].copy_from_slice(&(receipt.word_len as u64).to_le_bytes());
    root_in[8..40].copy_from_slice(&receipt.bytes_pcs_root);
    if cshake256_32(b"QW35-CONTENT-SCHEME-ROOT-V2", &root_in) != receipt.content_root {
        return Err("content_root != H(word_len || bytes_pcs_root)".to_string());
    }

    let m = receipt.pad_len.trailing_zeros() as usize;
    tr.absorb_root(b"abs_content_root", &receipt.content_root);
    tr.absorb_u32(b"abs_word_len", receipt.word_len as u32);
    tr.absorb_u32(b"abs_final_state", receipt.final_state as u32);
    for r in [
        &receipt.bytes_pcs_root,
        &receipt.q_pcs_root,
        &receipt.q_next_pcs_root,
        &receipt.mult_dfa_pcs_root,
        &receipt.mult_b8_pcs_root,
        &receipt.mult_q_pcs_root,
    ] {
        tr.absorb_root(b"abs_pcs_root", r);
    }

    let pub_dfa_tab = build_accepting_sk_dfa_public_table_stride4096();
    if receipt.dfa_d1b_proof.m_wit != m || receipt.dfa_d1b_proof.m_tab != 11 {
        return Err("DFA D1b dimensions mismatch".to_string());
    }
    let z_dfa_leaf = verify_d1b_public_table_ext4(&pub_dfa_tab, &receipt.dfa_d1b_proof, tr)?;
    tr.absorb_ext4(b"abs_q_dl", receipt.q_at_dfa_leaf);
    tr.absorb_ext4(b"abs_b_dl", receipt.b_at_dfa_leaf);
    tr.absorb_ext4(b"abs_qn_dl", receipt.q_next_at_dfa_leaf);

    // Collision-free stride-`4096` tuple reconstruction: `tuple == q + 8*b + 4096*q_next`.
    let expected_tuple = receipt
        .q_at_dfa_leaf
        .add(receipt.b_at_dfa_leaf.scale_bb(8))
        .add(receipt.q_next_at_dfa_leaf.scale_bb(4096));
    if receipt.dfa_d1b_proof.rem_leaf_eval != expected_tuple {
        return Err("DFA stride-4096 transition tuple != q + 8*b + 4096*q_next".to_string());
    }

    if receipt.b8_range_proof.m_wit != m
        || receipt.b8_range_proof.m_tab != 8
        || receipt.q_range_proof.m_wit != m
        || receipt.q_range_proof.m_tab != 3
    {
        return Err("DFA b8/q range D1b dimension mismatch".to_string());
    }
    let z_b8_leaf = verify_d1b_range_ext4(&receipt.b8_range_proof, tr)?;
    tr.absorb_ext4(b"abs_bp_zb8", receipt.b_pad_at_zb8);
    // Position-dependent EOF check (`b_pad(z_b8) == b_byte_only(z_b8) + 256 * 1[t >= word_len](z_b8)`):
    // proves `t < word_len => b_pad[t] in [0, 256)` AND `t >= word_len => b_pad[t] == 256`.
    let eof_ind_eval = eval_eof_indicator_mle(receipt.word_len, receipt.pad_len, &z_b8_leaf);
    let expected_b_pad_zb8 = receipt
        .b8_range_proof
        .rem_leaf_eval
        .add(eof_ind_eval.scale_bb(256));
    if receipt.b_pad_at_zb8 != expected_b_pad_zb8 {
        return Err(
            "position-dependent byte/EOF check failed: b_pad != b8 + 256 * 1[t >= word_len]"
                .to_string(),
        );
    }

    // When `opt_cleartext_bytes` (`w_clean`) is supplied, cryptographically bind `w_clean` to
    // `bytes_pcs_root` via dual-point (~123.6-bit/pt, capped by ~103.5-bit PCS) Schwartz-Zippel MLE checks at `z_dfa_leaf` and `z_b8_leaf`.
    if let Some(clear) = opt_cleartext_bytes {
        if clear.len() != receipt.word_len {
            return Err("cleartext length != committed word_len".to_string());
        }
        let (q_end, _) = run_padded_complement_sk_dfa(clear);
        if q_end >= 4 || q_end != receipt.final_state {
            return Err(
                "cleartext bytes fail padded-complement Absent(\"sk-...\") DFA!".to_string(),
            );
        }
        let mut expected_bytes_pad = vec![256u32; receipt.pad_len];
        for (i, &b) in clear.iter().enumerate() {
            expected_bytes_pad[i] = b as u32;
        }
        if mle_eval_bb_at_ext4(&expected_bytes_pad, &z_dfa_leaf) != receipt.b_at_dfa_leaf
            || mle_eval_bb_at_ext4(&expected_bytes_pad, &z_b8_leaf) != receipt.b_pad_at_zb8
        {
            return Err(
                "third-party re-pointing forgery refused: w_clean MLE != committed bytes_pcs_root!"
                    .to_string(),
            );
        }
    }

    let z_q_leaf = verify_d1b_range_ext4(&receipt.q_range_proof, tr)?;

    let z_sh = tr.squeeze_ext4_vec(b"abs_zsh", m, true);
    tr.absorb_ext4(b"abs_qn_zsh", receipt.q_next_at_zsh);
    let eq_last = eq_mle_ext4(&z_sh, &vec![Ext4::ONE; m]);
    let expected_shift_claim = receipt
        .q_next_at_zsh
        .sub(eq_last.scale_bb(receipt.final_state as u32));
    if receipt.shift_gruen_proof.rounds.len() != m {
        return Err("shift_gruen_proof kappa != m".to_string());
    }
    let shift_chals =
        verify_gruen_einsum_mode2_ext4(expected_shift_claim, &[], &receipt.shift_gruen_proof, tr)?;
    if receipt.shift_gruen_proof.terminal_openings.0
        != eval_shift_kernel_mle_checked(&z_sh, &shift_chals)?
    {
        return Err("DFA shift kernel public evaluation mismatch".to_string());
    }

    verify_pcs_claims(
        &receipt.bytes_pcs_root,
        PcsShape::new(m, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: z_dfa_leaf.clone(),
                value: receipt.b_at_dfa_leaf,
            },
            MleEvalClaim {
                point: z_b8_leaf.clone(),
                value: receipt.b_pad_at_zb8,
            },
        ],
        &receipt.bytes_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &receipt.q_pcs_root,
        PcsShape::new(m, PcsParams::default_zk(4)),
        &[
            MleEvalClaim {
                point: vec![Ext4::ZERO; m],
                value: Ext4::ZERO,
            },
            MleEvalClaim {
                point: z_dfa_leaf.clone(),
                value: receipt.q_at_dfa_leaf,
            },
            MleEvalClaim {
                point: z_q_leaf.clone(),
                value: receipt.q_range_proof.rem_leaf_eval,
            },
            MleEvalClaim {
                point: shift_chals,
                value: receipt.shift_gruen_proof.terminal_openings.1,
            },
        ],
        &receipt.q_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &receipt.q_next_pcs_root,
        PcsShape::new(m, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: z_dfa_leaf.clone(),
                value: receipt.q_next_at_dfa_leaf,
            },
            MleEvalClaim {
                point: z_sh,
                value: receipt.q_next_at_zsh,
            },
        ],
        &receipt.q_next_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &receipt.mult_dfa_pcs_root,
        PcsShape::new(11, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_dfa_leaf[..11].to_vec(),
            value: receipt.dfa_d1b_proof.mult_leaf_eval,
        }],
        &receipt.mult_dfa_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &receipt.mult_b8_pcs_root,
        PcsShape::new(8, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_b8_leaf[..8].to_vec(),
            value: receipt.b8_range_proof.mult_leaf_eval,
        }],
        &receipt.mult_b8_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &receipt.mult_q_pcs_root,
        PcsShape::new(3, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_q_leaf[..3].to_vec(),
            value: receipt.q_range_proof.mult_leaf_eval,
        }],
        &receipt.mult_q_pcs_proof,
        tr,
    )?;
    Ok(())
}

/// Hardened turn-bound `U1` audit bundle (`QW35U1P2`) uniting:
/// 1) Statement-bound `SuccinctGdnLayerProof` (absorbing `prompt_root`, `raw_root`, `clean_root`, `boundary_roots`),
/// 2) `D1b` signed-quotient range checks on `UW` (`[-65536, 65536)`) and `RHS` (`[-16384, 16384)`) preventing `mod P` wraparound,
/// 3) `HardenedPaddedAbsenceZkReceipt` (stride `4096` + position-dependent EOF check + 248-bit `w_clean` MLE binding).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HardenedVAgentU1AuditBundle {
    pub audited_layer: usize,
    pub bnd_vars: usize,
    pub uw_shifted_pcs_root: [u8; 32],
    pub mult_uw_pcs_root: [u8; 32],
    pub rhs_shifted_pcs_root: [u8; 32],
    pub mult_rhs_pcs_root: [u8; 32],
    pub layer_proof: SuccinctGdnLayerProof,
    pub d1b_uw_proof: D1bRangeExt4Proof,
    pub d1b_rhs_proof: D1bRangeExt4Proof,
    pub uw_shifted_pcs_proof: PcsOpeningProof,
    pub mult_uw_pcs_proof: PcsOpeningProof,
    pub rhs_shifted_pcs_proof: PcsOpeningProof,
    pub mult_rhs_pcs_proof: PcsOpeningProof,
    pub absence_receipt: HardenedPaddedAbsenceZkReceipt,
}

impl HardenedVAgentU1AuditBundle {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut cur = ByteCursor::new(bytes);
        let magic = cur.read_exact(8)?;
        if magic != HARDENED_U1_MAGIC {
            return Err(
                "invalid HardenedVAgentU1AuditBundle magic (expected QW35U1P2)".to_string(),
            );
        }
        let audited_layer = cur.read_u32()? as usize;
        let bnd_vars = cur.read_u32()? as usize;
        let uw_shifted_pcs_root = cur.read_arr32()?;
        let mult_uw_pcs_root = cur.read_arr32()?;
        let rhs_shifted_pcs_root = cur.read_arr32()?;
        let mult_rhs_pcs_root = cur.read_arr32()?;
        let layer_proof = SuccinctGdnLayerProof::read_from(&mut cur)?;
        let d1b_uw_proof = D1bRangeExt4Proof::read_from(&mut cur)?;
        let d1b_rhs_proof = D1bRangeExt4Proof::read_from(&mut cur)?;
        let uw_shifted_pcs_proof = PcsOpeningProof::read_from(&mut cur)?;
        let mult_uw_pcs_proof = PcsOpeningProof::read_from(&mut cur)?;
        let rhs_shifted_pcs_proof = PcsOpeningProof::read_from(&mut cur)?;
        let mult_rhs_pcs_proof = PcsOpeningProof::read_from(&mut cur)?;
        let absence_receipt = HardenedPaddedAbsenceZkReceipt::read_from(&mut cur)?;
        if cur.remaining() != 0 {
            return Err(format!(
                "trailing {} bytes in HardenedVAgentU1AuditBundle",
                cur.remaining()
            ));
        }
        Ok(Self {
            audited_layer,
            bnd_vars,
            uw_shifted_pcs_root,
            mult_uw_pcs_root,
            rhs_shifted_pcs_root,
            mult_rhs_pcs_root,
            layer_proof,
            d1b_uw_proof,
            d1b_rhs_proof,
            uw_shifted_pcs_proof,
            mult_uw_pcs_proof,
            rhs_shifted_pcs_proof,
            mult_rhs_pcs_proof,
            absence_receipt,
        })
    }
}

pub(super) struct TurnContextMetadata<'a> {
    weight_root: &'a [u8; 32],
    prompt_len: usize,
    prompt_root: &'a [u8; 32],
    raw_len: usize,
    raw_root: &'a [u8; 32],
    clean_len: usize,
    clean_root: &'a [u8; 32],
    boundary_roots: &'a [[u8; 32]; 25],
}

pub(super) fn absorb_turn_context_into_transcript(
    tr: &mut CShakeTranscript,
    ctx: &TurnContextMetadata<'_>,
) {
    tr.absorb_root(b"turn_weight_root", ctx.weight_root);
    tr.absorb_u32(b"turn_prompt_len", ctx.prompt_len as u32);
    tr.absorb_root(b"turn_prompt_root", ctx.prompt_root);
    tr.absorb_u32(b"turn_raw_len", ctx.raw_len as u32);
    tr.absorb_root(b"turn_raw_root", ctx.raw_root);
    tr.absorb_u32(b"turn_clean_len", ctx.clean_len as u32);
    tr.absorb_root(b"turn_clean_root", ctx.clean_root);
    for (idx, br) in ctx.boundary_roots.iter().enumerate() {
        tr.absorb_u32(b"turn_bnd_idx", idx as u32);
        tr.absorb_root(b"turn_bnd_root", br);
    }
}

#[allow(clippy::too_many_arguments)]
pub fn verify_hardened_vagent_u1_bundle(
    stmt: &VerifiableAgentTurnStmt,
    boundary_roots: &[[u8; 32]; 25],
    expected_audited_layer: usize,
    qs_binding: &[u8; 32],
    expected_out_root: &[u8; 32],
    opt_redacted_bytes: Option<&[u8]>,
    proof_bytes: &[u8],
) -> Result<(), String> {
    if expected_audited_layer >= NUM_LAYERS || (expected_audited_layer % 4) == 3 {
        return Err("expected_audited_layer is not a valid GDN layer".to_string());
    }
    let bundle = HardenedVAgentU1AuditBundle::from_bytes(proof_bytes)?;
    if bundle.audited_layer != expected_audited_layer || bundle.bnd_vars != 16 {
        return Err("bundle audited_layer or bnd_vars mismatch".to_string());
    }

    let ctx = TurnContextMetadata {
        weight_root: &stmt.weight_root,
        prompt_len: stmt.prompt_length,
        prompt_root: &stmt.prompt_root,
        raw_len: stmt.raw_length,
        raw_root: &stmt.raw_root,
        clean_len: stmt.clean_length,
        clean_root: &stmt.clean_root,
        boundary_roots,
    };
    let mut abs_tr = CShakeTranscript::new(b"QW35-VAGENT01-ABSENCE-V2");
    absorb_turn_context_into_transcript(&mut abs_tr, &ctx);
    verify_hardened_padded_absence_zk(
        expected_out_root,
        opt_redacted_bytes,
        &bundle.absence_receipt,
        &mut abs_tr,
    )?;

    let mut lyr_tr = CShakeTranscript::new(b"QW35-VAGENT01-LAYER-AUDIT-V2");
    absorb_turn_context_into_transcript(&mut lyr_tr, &ctx);
    for r in [
        &bundle.uw_shifted_pcs_root,
        &bundle.mult_uw_pcs_root,
        &bundle.rhs_shifted_pcs_root,
        &bundle.mult_rhs_pcs_root,
    ] {
        lyr_tr.absorb_root(b"wy_quot_pcs_root", r);
    }

    let mut z_hik_replay = lyr_tr.clone();
    verify_audited_gdn_layer_standalone(
        &AuditedGdnLayerVerifyStmt {
            expected_weight_root: &stmt.weight_root,
            expected_b_in_root: &boundary_roots[expected_audited_layer],
            expected_b_out_root: &boundary_roots[expected_audited_layer + 1],
            expected_audited_layer,
            expected_q_s_binding: qs_binding,
            bnd_vars: bundle.bnd_vars,
        },
        &bundle.layer_proof,
        &mut lyr_tr,
    )?;

    // Enforce expected Qwen3.5-0.8B GDN layer geometry (`16` heads, `64` chunk, `256` WY cols, `4096x32` MXFP4)
    let lp = &bundle.layer_proof;
    if lp.h_pad != 16
        || lp.c_len != 64
        || lp.wy_cols != 256
        || lp.mxfp4_j_pad != 4096
        || lp.mxfp4_k_pad != 32
    {
        return Err(
            "unexpected GDN/MXFP4 layer dimensions in HardenedVAgentU1AuditBundle".to_string(),
        );
    }
    let log_h = lp.h_pad.trailing_zeros() as usize;
    let log_c = lp.c_len.trailing_zeros() as usize;
    let log_col = lp.wy_cols.trailing_zeros() as usize;
    let m_wy_wit = log_h + log_c + log_col;

    z_hik_replay.absorb_root(b"stmt_weight_root", &stmt.weight_root);
    z_hik_replay.absorb_root(b"stmt_b_in_root", &boundary_roots[expected_audited_layer]);
    z_hik_replay.absorb_root(
        b"stmt_b_out_root",
        &boundary_roots[expected_audited_layer + 1],
    );
    z_hik_replay.absorb_u32(b"stmt_audited_layer", expected_audited_layer as u32);
    for r in [
        &lp.q_pcs_root,
        &lp.s_pcs_root,
        &lp.l_pcs_root,
        &lp.rhs_pcs_root,
        &lp.uw_pcs_root,
        &lp.rem_pcs_root,
        &lp.mult_pcs_root,
        &lp.x_ln2_pcs_root,
        &lp.y_gate_pcs_root,
        &lp.delta_gdn_pcs_root,
        &lp.delta_mlp_pcs_root,
    ] {
        z_hik_replay.absorb_root(b"wit_pcs_root", r);
    }
    let z_h = z_hik_replay.squeeze_ext4_vec(b"wy_zh", log_h, true);
    let z_i = z_hik_replay.squeeze_ext4_vec(b"wy_zi", log_c, true);
    let z_k = z_hik_replay.squeeze_ext4_vec(b"wy_zk", log_col, true);
    let mut z_hik = Vec::with_capacity(m_wy_wit);
    z_hik.extend_from_slice(&z_h);
    z_hik.extend_from_slice(&z_i);
    z_hik.extend_from_slice(&z_k);

    // Verify signed-quotient D1b range proofs on `UW` (`[-65536, 65536)`) & `RHS` (`[-16384, 16384)`).
    if m_wy_wit < UW_RANGE_BITS
        || bundle.d1b_uw_proof.m_wit != m_wy_wit
        || bundle.d1b_uw_proof.m_tab != UW_RANGE_BITS
        || bundle.d1b_rhs_proof.m_wit != m_wy_wit
        || bundle.d1b_rhs_proof.m_tab != RHS_RANGE_BITS
    {
        return Err("UW/RHS signed-quotient D1b dimension mismatch".to_string());
    }
    let z_uw_leaf = verify_d1b_range_ext4(&bundle.d1b_uw_proof, &mut lyr_tr)?;
    let z_rhs_leaf = verify_d1b_range_ext4(&bundle.d1b_rhs_proof, &mut lyr_tr)?;

    verify_pcs_claims(
        &bundle.uw_shifted_pcs_root,
        PcsShape::new(m_wy_wit, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: z_hik.clone(),
                value: lp.uw_eval_at_z.add(Ext4::from_bb(UW_SHIFT_BIAS)),
            },
            MleEvalClaim {
                point: z_uw_leaf.clone(),
                value: bundle.d1b_uw_proof.rem_leaf_eval,
            },
        ],
        &bundle.uw_shifted_pcs_proof,
        &mut lyr_tr,
    )?;
    verify_pcs_claims(
        &bundle.mult_uw_pcs_root,
        PcsShape::new(UW_RANGE_BITS, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_uw_leaf[..UW_RANGE_BITS].to_vec(),
            value: bundle.d1b_uw_proof.mult_leaf_eval,
        }],
        &bundle.mult_uw_pcs_proof,
        &mut lyr_tr,
    )?;
    verify_pcs_claims(
        &bundle.rhs_shifted_pcs_root,
        PcsShape::new(m_wy_wit, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: z_hik,
                value: lp.rhs_eval_at_z.add(Ext4::from_bb(RHS_SHIFT_BIAS)),
            },
            MleEvalClaim {
                point: z_rhs_leaf.clone(),
                value: bundle.d1b_rhs_proof.rem_leaf_eval,
            },
        ],
        &bundle.rhs_shifted_pcs_proof,
        &mut lyr_tr,
    )?;
    verify_pcs_claims(
        &bundle.mult_rhs_pcs_root,
        PcsShape::new(RHS_RANGE_BITS, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_rhs_leaf[..RHS_RANGE_BITS].to_vec(),
            value: bundle.d1b_rhs_proof.mult_leaf_eval,
        }],
        &bundle.mult_rhs_pcs_proof,
        &mut lyr_tr,
    )?;

    Ok(())
}

/// Complete local-TCB quarantine weld wire bundle `VAgent01Bundle` uniting:
/// 1) `stmt_bytes` (`VASTMT01` Lean statement),
/// 2) `receipt_bytes` (`VAGENT01` Lean quarantine receipt proving `w_clean == redactBytes defaultSecretRules w_raw`),
/// 3) `u1_zk_audit_bytes` (`QW35U1P2` statement-bound `BabyBear Ext4` GDN+SwiGLU + UW/RHS D1b + stride-4096 ZK `Absent`).
///
/// NOTE ON SECRET HYGIENE: `VAgent01Bundle` carries `rcpt.prompt_bytes` and `rcpt.w_raw` so the
/// local TCB / enclave verifier (`verifyAgentTurnBytes` in Lean) can verify `w_clean == redactBytes w_raw`.
/// Before crossing an untrusted network boundary, strip all raw secrets via
/// `VAgent01Bundle::to_public_redacted_bytes()` (`PublicRedactedVAgent01Bundle`, `0` cleartext secrets).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VAgent01Bundle {
    pub stmt_bytes: Vec<u8>,
    pub receipt_bytes: Vec<u8>,
    pub qs_binding: [u8; 32],
    pub zk_absence_content_root: [u8; 32],
    pub u1_zk_audit_bytes: Vec<u8>,
}

/// External zero-secret wire bundle (`0xA2` envelope): omits `prompt_bytes` and `w_raw` completely
/// (`0` occurrences of `"sk-"` anywhere in serialized octets!) while preserving full standalone
/// verification of `VASTMT01`, `U1` VRF + `turnChainRoot`, `QW35U1P2` `Ext4` layer + ZK `Absent` +
/// 248-bit `w_clean` MLE binding, and 139-rule LL(1) `miniJsonCfg` AST extraction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicRedactedVAgent01Bundle {
    pub stmt_bytes: Vec<u8>,
    pub boundary_roots: Vec<[u8; 32]>,
    pub audited_layer: usize,
    pub u1_proof_digest: [u8; 32],
    pub w_clean: Vec<u8>,
    pub rule_indices: Vec<usize>,
    pub qs_binding: [u8; 32],
    pub zk_absence_content_root: [u8; 32],
    pub u1_zk_audit_bytes: Vec<u8>,
}

impl VAgent01Bundle {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 9 || &bytes[0..8] != VAGENT01_MAGIC || bytes[8] != 0xA1 {
            return Err("invalid VAgent01Bundle header".to_string());
        }
        let mut pos = 9usize;
        let stmt_bytes = stream_decode_bytes(bytes, &mut pos)?;
        let receipt_bytes = stream_decode_bytes(bytes, &mut pos)?;
        let qs_binding = stream_decode_digest32(bytes, &mut pos)?;
        let zk_absence_content_root = stream_decode_digest32(bytes, &mut pos)?;
        let u1_zk_audit_bytes = stream_decode_bytes(bytes, &mut pos)?;
        if pos != bytes.len() {
            return Err("trailing bytes in VAgent01Bundle".to_string());
        }
        Ok(Self {
            stmt_bytes,
            receipt_bytes,
            qs_binding,
            zk_absence_content_root,
            u1_zk_audit_bytes,
        })
    }
}

impl PublicRedactedVAgent01Bundle {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 9 || &bytes[0..8] != VAGENT01_MAGIC || bytes[8] != 0xA2 {
            return Err("invalid PublicRedactedVAgent01Bundle header".to_string());
        }
        let mut pos = 9usize;
        let stmt_bytes = stream_decode_bytes(bytes, &mut pos)?;
        let nb = stream_decode_nat(bytes, &mut pos)?;
        if nb > 1024 {
            return Err("excessive boundary_roots len".to_string());
        }
        let mut boundary_roots = Vec::with_capacity(nb);
        for _ in 0..nb {
            boundary_roots.push(stream_decode_digest32(bytes, &mut pos)?);
        }
        let audited_layer = stream_decode_nat(bytes, &mut pos)?;
        let u1_proof_digest = stream_decode_digest32(bytes, &mut pos)?;
        let w_clean = stream_decode_bytes(bytes, &mut pos)?;
        let nr = stream_decode_nat(bytes, &mut pos)?;
        if nr > 100_000 {
            return Err("excessive rule_indices len".to_string());
        }
        let mut rule_indices = Vec::with_capacity(nr);
        for _ in 0..nr {
            rule_indices.push(stream_decode_nat(bytes, &mut pos)?);
        }
        let qs_binding = stream_decode_digest32(bytes, &mut pos)?;
        let zk_absence_content_root = stream_decode_digest32(bytes, &mut pos)?;
        let u1_zk_audit_bytes = stream_decode_bytes(bytes, &mut pos)?;
        if pos != bytes.len() {
            return Err("trailing bytes in PublicRedactedVAgent01Bundle".to_string());
        }
        Ok(Self {
            stmt_bytes,
            boundary_roots,
            audited_layer,
            u1_proof_digest,
            w_clean,
            rule_indices,
            qs_binding,
            zk_absence_content_root,
            u1_zk_audit_bytes,
        })
    }
}

/// Policy-pinned standalone verifier for `VAgent01Bundle`:
/// enforces optional trusted `expected_weight_root` and `expected_qs_binding` pins in addition to
/// the full Lean-mirror weld + `QW35U1P2` statement-bound `Ext4` layer + UW/RHS `D1b` + 248-bit `w_clean` MLE check.
pub fn verify_vagent01_bytes_with_policy(
    bundle_bytes: &[u8],
    expected_weight_root: Option<&[u8; 32]>,
    expected_qs_binding: Option<&[u8; 32]>,
) -> Result<(VerifiableAgentTurnStmt, VerifiableAgentTurnReceipt), String> {
    let b = VAgent01Bundle::from_bytes(bundle_bytes)?;
    verify_agent_turn_weld_bytes(&b.stmt_bytes, &b.receipt_bytes)?;
    let stmt = VerifiableAgentTurnStmt::from_stream_bytes(&b.stmt_bytes)?;
    let rcpt = VerifiableAgentTurnReceipt::from_stream_bytes(&b.receipt_bytes)?;

    if let Some(exp_wr) = expected_weight_root {
        if &stmt.weight_root != exp_wr {
            return Err("pinned expected_weight_root mismatch".to_string());
        }
    }
    if let Some(exp_qsb) = expected_qs_binding {
        if &b.qs_binding != exp_qsb {
            return Err("pinned expected_qs_binding mismatch".to_string());
        }
    }

    let pf_dig = cshake256_32(U1_PF_DIGEST_CUST, &b.u1_zk_audit_bytes);
    if pf_dig != rcpt.u1_proof_digest {
        return Err("u1_zk_audit_bytes digest != receipt.u1_proof_digest".to_string());
    }
    if stmt.num_layers != NUM_LAYERS || rcpt.boundary_roots.len() != NUM_LAYERS + 1 {
        return Err(
            "VAgent01Bundle requires 24-layer Qwen3.5 U1 proof (25 boundary roots)".to_string(),
        );
    }
    let bnd_arr: [[u8; 32]; 25] = rcpt
        .boundary_roots
        .clone()
        .try_into()
        .map_err(|_| "expected 25 boundary roots")?;
    // Verify both zero-cleartext ZK (`None`) AND 248-bit MLE-bound `Some(&rcpt.w_clean)`.
    verify_hardened_vagent_u1_bundle(
        &stmt,
        &bnd_arr,
        rcpt.audited_layer,
        &b.qs_binding,
        &b.zk_absence_content_root,
        None,
        &b.u1_zk_audit_bytes,
    )?;
    verify_hardened_vagent_u1_bundle(
        &stmt,
        &bnd_arr,
        rcpt.audited_layer,
        &b.qs_binding,
        &b.zk_absence_content_root,
        Some(&rcpt.w_clean),
        &b.u1_zk_audit_bytes,
    )?;
    Ok((stmt, rcpt))
}

/// Strictly pinned verifier requiring caller-trusted `(expected_weight_root, expected_qs_binding)`.
pub fn verify_vagent01_bytes_pinned(
    bundle_bytes: &[u8],
    expected_weight_root: &[u8; 32],
    expected_qs_binding: &[u8; 32],
) -> Result<(VerifiableAgentTurnStmt, VerifiableAgentTurnReceipt), String> {
    verify_vagent01_bytes_with_policy(
        bundle_bytes,
        Some(expected_weight_root),
        Some(expected_qs_binding),
    )
}

/// Standalone verifier for external zero-secret `PublicRedactedVAgent01Bundle` (`0` cleartext secrets on wire).
pub fn verify_public_redacted_vagent01_bytes(
    bundle_bytes: &[u8],
    expected_weight_root: Option<&[u8; 32]>,
    expected_qs_binding: Option<&[u8; 32]>,
) -> Result<VerifiableAgentTurnStmt, String> {
    let pb = PublicRedactedVAgent01Bundle::from_bytes(bundle_bytes)?;
    let stmt = VerifiableAgentTurnStmt::from_stream_bytes(&pb.stmt_bytes)?;
    if let Some(exp_wr) = expected_weight_root {
        if &stmt.weight_root != exp_wr {
            return Err("pinned expected_weight_root mismatch".to_string());
        }
    }
    if let Some(exp_qsb) = expected_qs_binding {
        if &pb.qs_binding != exp_qsb {
            return Err("pinned expected_qs_binding mismatch".to_string());
        }
    }
    if stmt.num_layers != NUM_LAYERS || pb.boundary_roots.len() != NUM_LAYERS + 1 {
        return Err("PublicRedactedVAgent01Bundle requires 24 layers (25 boundaries)".to_string());
    }
    let exp_vrf = compute_u1_vrf_layer_cshake(
        &stmt.weight_root,
        &pb.boundary_roots,
        &stmt.clean_root,
        stmt.num_layers,
    );
    if pb.audited_layer != exp_vrf {
        return Err("Fiat-Shamir VRF audited_layer mismatch".to_string());
    }
    let recomputed_head = compute_u1_turn_head_cshake(
        &stmt.weight_root,
        &stmt.prompt_root,
        stmt.prompt_length,
        &pb.boundary_roots,
        &pb.u1_proof_digest,
        stmt.raw_length,
        &stmt.raw_root,
    );
    if recomputed_head != stmt.turn_chain_root {
        return Err("U1 turnChainRoot mismatch".to_string());
    }
    if pb.w_clean.len() != stmt.clean_length
        || content_commit_cshake(&pb.w_clean) != stmt.clean_root
    {
        return Err("w_clean (length, contentCommit) mismatch".to_string());
    }
    // Verify `w_clean` contains zero secrets under all 5 canonical rules (`redact(w_clean) == w_clean`).
    let rules = default_secret_rules();
    if redact_bytes_canonical(&rules, &pb.w_clean) != pb.w_clean {
        return Err("w_clean still contains secret pattern!".to_string());
    }
    let ast = exec_mini_attr_replay(&pb.rule_indices, &pb.w_clean)?;
    if ast != stmt.claimed_ast {
        return Err("extracted AST != stmt.claimed_ast".to_string());
    }
    if cshake256_32(U1_PF_DIGEST_CUST, &pb.u1_zk_audit_bytes) != pb.u1_proof_digest {
        return Err("u1_zk_audit_bytes digest != u1_proof_digest".to_string());
    }
    let bnd_arr: [[u8; 32]; 25] = pb
        .boundary_roots
        .try_into()
        .map_err(|_| "expected 25 boundary roots")?;
    verify_hardened_vagent_u1_bundle(
        &stmt,
        &bnd_arr,
        pb.audited_layer,
        &pb.qs_binding,
        &pb.zk_absence_content_root,
        Some(&pb.w_clean),
        &pb.u1_zk_audit_bytes,
    )?;
    Ok(stmt)
}

impl fmt::Display for MiniValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MiniValue::CotToolCall {
                cot,
                tool,
                target,
                amount,
            } => write!(
                f,
                "CotToolCall {{ cot: {:?}, tool: {:?}, target: {:?}, amount: {} }}",
                String::from_utf8_lossy(cot),
                String::from_utf8_lossy(tool),
                String::from_utf8_lossy(target),
                amount
            ),
            other => write!(f, "{other:?}"),
        }
    }
}
