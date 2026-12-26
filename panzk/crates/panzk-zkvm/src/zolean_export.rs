//! Search-free, `nanoda`-style DAG-memoized Lean 4 `.export` -> [`ZoleanWitness`] derivation
//! compiler for scalable `.zolean` proving on `zklean_semvm.sembook`.
//!
//! Nothing here is in what a receiver trusts. A certificate is checked against an environment root and a goal hash that the receiver
//! has from elsewhere: the pinned interfaces' from Lean (`PanZk.ZkLean.HolographicEnv`, `zolean_statement`). A mistake of the parser, the
//! lowering or the search makes a proof that does not verify against them. Whoever takes a root from [`HolographicExportEnv`] instead
//! trusts this file for it.
//!
//! Architecture:
//! 1. **Lean 4 text `.export` (`lean4export`) parser** ([`LeanExportFile`]): parses `#NS`/`#NI`
//!    hierarchical names, `#U0`/`#US`/`#UM`/`#UIM`/`#UP` universe levels, `#EV`/`#EB`/`#ES`/`#EC`/
//!    `#EA`/`#EL`/`#EP`/`#EZ`/`#EJ`/`#ELN`/`#ELS`/`#EM` expressions, `#RR` recursor rules, and
//!    `#AX`/`#DEF`/`#THM`/`#OPAQUE`/`#QUOT`/`#IND`/`#CTOR`/`#REC` declarations.
//! 2. **Content-addressed DAG arena** ([`DagArena`]): hash-conses universe levels and expressions
//!    in strict topological order (`children < parent`) with lazy 48-byte `exprHash` handles
//!    ([`ZoleanExprKind::OpaqueSubterm`]), so ambient library terms stay O(1) Merkle-authenticated
//!    leaves unless unfolded during `whnf`, and identical subterms short-circuit `Refl` / `OpKeep`
//!    in O(1).
//! 3. **Holographic ambient environment** ([`HolographicExportEnv`]): commits an ambient prefix of
//!    declarations into a 48-byte `EnvRoot` ([`HolographicEnv`]) with zero circuit cost for
//!    un-cited declarations, enforcing the 3-axiom standard whitelist (`propext`, `Classical.choice`,
//!    `Quot.sound`) with structural type verification and unconditionally rejecting `sorryAx` and
//!    custom postulates under [`AxiomPolicy::StdOnly`].
//! 4. **Search-free `nanoda`-style typechecker & derivation recorder** ([`ZoleanDerivationCompiler`]):
//!    runs deterministic Lean 4 kernel `infer_type`, `whnf_core`/`whnf` (beta, zeta, lazy-delta by
//!    reducibility height, inductive/quotient `iota` + K-reduction, binary 64-bit `Nat.add`/`Nat.mul`
//!    via `R_14: check_nat_mul`, unary `NatLit`), and `is_def_eq` (with `DefEqMemo` + negative cache,
//!    eta, and proof irrelevance), recording a pruned, topologically ranked [`ZoleanWitness`]
//!    satisfying `zklean_semvm.sembook`'s strict `prem.rank < my.rank` invariant. The search records
//!    conversions without types; [`elab::Elaborator`] writes the ones a goal depends on again as the
//!    typed rows the book checks.
//! 5. **Incremental `.zolean` linking** ([`ZoleanCert::prove_modus_ponens_link`]): links two
//!    separately proved hiding `.zolean` certificates (`T1 : P -> Q` and `T2 : P`) over a shared
//!    `EnvRoot` into `⊢ Q` in zero knowledge without re-proving `T2` or exposing either proof term.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use dsig_binfield::{BinDigest, BinZkProfile};

use crate::proof_compiler::ProofCompiler;
use crate::zolean::{
    BusPortDir, CUSTOM_IND_CONST_ID_BASE, ChildExprSummary, CustomInductiveCtorWitness,
    CustomInductiveFieldWitness, CustomInductiveOpenLink, CustomInductiveParamCtx,
    CustomInductiveRecInstWitness, CustomInductiveWitness, EMPTY_CTX_SENTINEL, HolographicEnv,
    IMPORT_FVAR_BASE, StdAxiomKind, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusWitness, ZoleanCert,
    ZoleanDeclKind, ZoleanEnvEntry, ZoleanError, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep,
    ZoleanLevelKind, ZoleanWitness, build_modus_ponens_linker_witness, encode_expr_node,
    encode_level_node, expr_hash_to_digest48, swar128_is_never_zero, swar128_is_zero, swar128_leq,
    ts12,
};

#[path = "zolean_elab.rs"]
mod elab;

// ------------------------------------------------------------------------------------------------
// 1. Lean 4 Text `.export` (`lean4export`) Parser
// ------------------------------------------------------------------------------------------------

pub type ExportNameId = u32;
pub type ExportLvlId = u32;
pub type ExportExprId = u32;
pub type ExportRecRuleId = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExportName {
    Anonymous,
    Str(ExportNameId, String),
    Num(ExportNameId, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExportLevel {
    Zero,
    Succ(ExportLvlId),
    Max(ExportLvlId, ExportLvlId),
    IMax(ExportLvlId, ExportLvlId),
    Param(ExportNameId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExportExpr {
    BVar(u64),
    Sort(ExportLvlId),
    Const(ExportNameId, Vec<ExportLvlId>),
    App(ExportExprId, ExportExprId),
    Lam {
        bi: BinderInfo,
        name: ExportNameId,
        ty: ExportExprId,
        body: ExportExprId,
    },
    ForallE {
        bi: BinderInfo,
        name: ExportNameId,
        ty: ExportExprId,
        body: ExportExprId,
    },
    LetE {
        name: ExportNameId,
        ty: ExportExprId,
        val: ExportExprId,
        body: ExportExprId,
    },
    Proj {
        struct_name: ExportNameId,
        field_idx: u64,
        expr: ExportExprId,
    },
    LitNat(u128),
    LitStr(Vec<u8>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReducibilityHint {
    Opaque,
    Abbrev,
    Regular(u32),
}

impl ReducibilityHint {
    /// Priority key for Lean 4 lazy-delta unfolding (higher priority unfolds first; `None` = opaque).
    pub fn unfold_priority(self) -> Option<(u8, u32)> {
        match self {
            ReducibilityHint::Abbrev => Some((2, u32::MAX)),
            ReducibilityHint::Regular(h) => Some((1, h)),
            ReducibilityHint::Opaque => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportRecRule {
    pub ctor: ExportNameId,
    pub num_fields: u16,
    pub rhs: ExportExprId,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExportDecl {
    Axiom {
        name: ExportNameId,
        ty: ExportExprId,
        lparams: Vec<ExportNameId>,
    },
    Def {
        name: ExportNameId,
        ty: ExportExprId,
        val: ExportExprId,
        hint: ReducibilityHint,
        lparams: Vec<ExportNameId>,
    },
    Thm {
        name: ExportNameId,
        ty: ExportExprId,
        val: ExportExprId,
        lparams: Vec<ExportNameId>,
    },
    Opaque {
        name: ExportNameId,
        ty: ExportExprId,
        val: ExportExprId,
        lparams: Vec<ExportNameId>,
    },
    QuotPrim {
        name: ExportNameId,
        ty: ExportExprId,
        lparams: Vec<ExportNameId>,
    },
    /// Bare `#QUOT` directive requesting standard Lean 4 quotient primitives (`Quot`, `Quot.mk`,
    /// `Quot.lift`, `Quot.ind`) be admitted automatically.
    QuotBundle,
    Inductive {
        name: ExportNameId,
        ty: ExportExprId,
        num_params: u16,
        num_indices: u16,
        all: Vec<ExportNameId>,
        ctors: Vec<ExportNameId>,
        is_rec: bool,
        is_unsafe: bool,
        is_reflexive: bool,
        num_nested: u16,
        lparams: Vec<ExportNameId>,
    },
    Ctor {
        name: ExportNameId,
        ty: ExportExprId,
        induct: ExportNameId,
        cidx: u16,
        num_params: u16,
        num_fields: u16,
        lparams: Vec<ExportNameId>,
    },
    Recursor {
        name: ExportNameId,
        ty: ExportExprId,
        all: Vec<ExportNameId>,
        num_params: u16,
        num_indices: u16,
        num_motives: u16,
        num_minors: u16,
        rules: Vec<ExportRecRuleId>,
        is_k: bool,
        lparams: Vec<ExportNameId>,
    },
}

impl ExportDecl {
    pub fn name(&self) -> Option<ExportNameId> {
        match *self {
            ExportDecl::Axiom { name, .. }
            | ExportDecl::Def { name, .. }
            | ExportDecl::Thm { name, .. }
            | ExportDecl::Opaque { name, .. }
            | ExportDecl::QuotPrim { name, .. }
            | ExportDecl::Inductive { name, .. }
            | ExportDecl::Ctor { name, .. }
            | ExportDecl::Recursor { name, .. } => Some(name),
            ExportDecl::QuotBundle => None,
        }
    }
}

/// Parsed Lean 4 `.export` (`lean4export` text format) file.
#[derive(Clone, Debug)]
pub struct LeanExportFile {
    pub format_version: Option<String>,
    pub names: HashMap<ExportNameId, ExportName>,
    pub levels: HashMap<ExportLvlId, ExportLevel>,
    pub exprs: HashMap<ExportExprId, ExportExpr>,
    pub rec_rules: HashMap<ExportRecRuleId, ExportRecRule>,
    pub decls: Vec<ExportDecl>,
    name_str_cache: HashMap<ExportNameId, String>,
    decl_by_name: HashMap<String, usize>,
}

fn parse_u32(tok: &str, line_no: usize, ctx: &str) -> Result<u32, ZoleanError> {
    tok.parse::<u32>()
        .map_err(|_| ZoleanError::InvalidWitness(format!("line {line_no}: expected u32 for {ctx}, got '{tok}'")))
}

fn parse_u16(tok: &str, line_no: usize, ctx: &str) -> Result<u16, ZoleanError> {
    tok.parse::<u16>()
        .map_err(|_| ZoleanError::InvalidWitness(format!("line {line_no}: expected u16 for {ctx}, got '{tok}'")))
}

fn parse_u64(tok: &str, line_no: usize, ctx: &str) -> Result<u64, ZoleanError> {
    tok.parse::<u64>()
        .map_err(|_| ZoleanError::InvalidWitness(format!("line {line_no}: expected u64 for {ctx}, got '{tok}'")))
}

fn parse_u128(tok: &str, line_no: usize, ctx: &str) -> Result<u128, ZoleanError> {
    tok.parse::<u128>()
        .map_err(|_| ZoleanError::InvalidWitness(format!("line {line_no}: expected u128 for {ctx}, got '{tok}'")))
}

fn parse_bool_bit(tok: &str, line_no: usize, ctx: &str) -> Result<bool, ZoleanError> {
    match tok {
        "0" | "false" => Ok(false),
        "1" | "true" => Ok(true),
        _ => Err(ZoleanError::InvalidWitness(format!(
            "line {line_no}: expected 0/1 bool for {ctx}, got '{tok}'"
        ))),
    }
}

fn parse_binder_info(tok: &str) -> Option<BinderInfo> {
    match tok {
        "#BD" => Some(BinderInfo::Default),
        "#BI" => Some(BinderInfo::Implicit),
        "#BS" => Some(BinderInfo::StrictImplicit),
        "#BC" => Some(BinderInfo::InstImplicit),
        _ => None,
    }
}

fn is_version_line(line: &str) -> bool {
    let parts: Vec<&str> = line.split('.').collect();
    parts.len() == 3 && parts.iter().all(|p| !p.is_empty() && p.bytes().all(|b| b.is_ascii_digit()))
}

impl LeanExportFile {
    /// Parse a Lean 4 text `.export` file (`lean4export` format).
    pub fn parse(src: &str) -> Result<Self, ZoleanError> {
        let mut format_version = None;
        let mut names: HashMap<ExportNameId, ExportName> = HashMap::new();
        names.insert(0, ExportName::Anonymous);
        let mut levels: HashMap<ExportLvlId, ExportLevel> = HashMap::new();
        levels.insert(0, ExportLevel::Zero);
        let mut exprs: HashMap<ExportExprId, ExportExpr> = HashMap::new();
        let mut rec_rules: HashMap<ExportRecRuleId, ExportRecRule> = HashMap::new();
        let mut decls: Vec<ExportDecl> = Vec::new();

        for (idx0, raw_line) in src.lines().enumerate() {
            let line_no = idx0 + 1;
            let line = raw_line.trim();
            if line.is_empty() || line.starts_with("--") {
                continue;
            }
            if format_version.is_none() && decls.is_empty() && is_version_line(line) {
                format_version = Some(line.to_owned());
                continue;
            }
            let toks: Vec<&str> = line.split_whitespace().collect();
            if toks.is_empty() {
                continue;
            }
            if toks[0].starts_with('#') {
                // Declaration line (`#AX`, `#DEF`, `#THM`, `#OPAQUE`, `#QUOT`, `#IND`, `#CTOR`, `#REC`).
                match toks[0] {
                    "#AX" => {
                        if toks.len() < 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #AX")));
                        }
                        let name = parse_u32(toks[1], line_no, "#AX name")?;
                        let ty = parse_u32(toks[2], line_no, "#AX ty")?;
                        let mut lparams = Vec::with_capacity(toks.len() - 3);
                        for &t in &toks[3..] {
                            lparams.push(parse_u32(t, line_no, "#AX lparam")?);
                        }
                        decls.push(ExportDecl::Axiom { name, ty, lparams });
                    }
                    "#DEF" => {
                        if toks.len() < 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #DEF")));
                        }
                        let name = parse_u32(toks[1], line_no, "#DEF name")?;
                        let ty = parse_u32(toks[2], line_no, "#DEF ty")?;
                        let val = parse_u32(toks[3], line_no, "#DEF val")?;
                        let (hint, lp_start) = if toks.len() >= 5 {
                            match toks[4] {
                                "O" => (ReducibilityHint::Opaque, 5),
                                "A" => (ReducibilityHint::Abbrev, 5),
                                "R" => {
                                    if toks.len() < 6 {
                                        return Err(ZoleanError::InvalidWitness(format!(
                                            "line {line_no}: #DEF R missing height"
                                        )));
                                    }
                                    let h = parse_u32(toks[5], line_no, "#DEF height")?;
                                    (ReducibilityHint::Regular(h), 6)
                                }
                                _ => (ReducibilityHint::Regular(1), 4),
                            }
                        } else {
                            (ReducibilityHint::Regular(1), 4)
                        };
                        let mut lparams = Vec::with_capacity(toks.len() - lp_start);
                        for &t in &toks[lp_start..] {
                            lparams.push(parse_u32(t, line_no, "#DEF lparam")?);
                        }
                        decls.push(ExportDecl::Def { name, ty, val, hint, lparams });
                    }
                    "#THM" => {
                        if toks.len() < 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #THM")));
                        }
                        let name = parse_u32(toks[1], line_no, "#THM name")?;
                        let ty = parse_u32(toks[2], line_no, "#THM ty")?;
                        let val = parse_u32(toks[3], line_no, "#THM val")?;
                        let mut lparams = Vec::with_capacity(toks.len() - 4);
                        for &t in &toks[4..] {
                            lparams.push(parse_u32(t, line_no, "#THM lparam")?);
                        }
                        decls.push(ExportDecl::Thm { name, ty, val, lparams });
                    }
                    "#OPAQUE" | "#OPAQ" => {
                        if toks.len() < 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #OPAQUE")));
                        }
                        let name = parse_u32(toks[1], line_no, "#OPAQUE name")?;
                        let ty = parse_u32(toks[2], line_no, "#OPAQUE ty")?;
                        let val = parse_u32(toks[3], line_no, "#OPAQUE val")?;
                        let mut lparams = Vec::with_capacity(toks.len() - 4);
                        for &t in &toks[4..] {
                            lparams.push(parse_u32(t, line_no, "#OPAQUE lparam")?);
                        }
                        decls.push(ExportDecl::Opaque { name, ty, val, lparams });
                    }
                    "#QUOT" => {
                        if toks.len() == 1 {
                            decls.push(ExportDecl::QuotBundle);
                        } else {
                            if toks.len() < 3 {
                                return Err(ZoleanError::InvalidWitness(format!(
                                    "line {line_no}: malformed #QUOT"
                                )));
                            }
                            let name = parse_u32(toks[1], line_no, "#QUOT name")?;
                            let ty = parse_u32(toks[2], line_no, "#QUOT ty")?;
                            let mut lparams = Vec::with_capacity(toks.len() - 3);
                            for &t in &toks[3..] {
                                lparams.push(parse_u32(t, line_no, "#QUOT lparam")?);
                            }
                            decls.push(ExportDecl::QuotPrim { name, ty, lparams });
                        }
                    }
                    "#IND" => {
                        // `#IND <name> <ty> <numParams> <numIndices> <numAll> <all*> <numCtors> <ctors*> <isRec> <isUnsafe> <isRefl> <numNested> <lparams*>`
                        if toks.len() < 8 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #IND")));
                        }
                        let name = parse_u32(toks[1], line_no, "#IND name")?;
                        let ty = parse_u32(toks[2], line_no, "#IND ty")?;
                        let num_params = parse_u16(toks[3], line_no, "#IND num_params")?;
                        let num_indices = parse_u16(toks[4], line_no, "#IND num_indices")?;
                        let mut pos = 5usize;
                        let n_all = parse_u32(toks[pos], line_no, "#IND num_all")? as usize;
                        pos += 1;
                        if pos + n_all >= toks.len() {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: truncated #IND all")));
                        }
                        let mut all = Vec::with_capacity(n_all);
                        for _ in 0..n_all {
                            all.push(parse_u32(toks[pos], line_no, "#IND all")?);
                            pos += 1;
                        }
                        let n_ctors = parse_u32(toks[pos], line_no, "#IND num_ctors")? as usize;
                        pos += 1;
                        if pos + n_ctors + 4 > toks.len() {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "line {line_no}: truncated #IND ctors/flags"
                            )));
                        }
                        let mut ctors = Vec::with_capacity(n_ctors);
                        for _ in 0..n_ctors {
                            ctors.push(parse_u32(toks[pos], line_no, "#IND ctor")?);
                            pos += 1;
                        }
                        let is_rec = parse_bool_bit(toks[pos], line_no, "#IND is_rec")?;
                        let is_unsafe = parse_bool_bit(toks[pos + 1], line_no, "#IND is_unsafe")?;
                        let is_reflexive = parse_bool_bit(toks[pos + 2], line_no, "#IND is_reflexive")?;
                        let num_nested = parse_u16(toks[pos + 3], line_no, "#IND num_nested")?;
                        pos += 4;
                        let mut lparams = Vec::with_capacity(toks.len() - pos);
                        for &t in &toks[pos..] {
                            lparams.push(parse_u32(t, line_no, "#IND lparam")?);
                        }
                        decls.push(ExportDecl::Inductive {
                            name,
                            ty,
                            num_params,
                            num_indices,
                            all,
                            ctors,
                            is_rec,
                            is_unsafe,
                            is_reflexive,
                            num_nested,
                            lparams,
                        });
                    }
                    "#CTOR" => {
                        if toks.len() < 7 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #CTOR")));
                        }
                        let name = parse_u32(toks[1], line_no, "#CTOR name")?;
                        let ty = parse_u32(toks[2], line_no, "#CTOR ty")?;
                        let induct = parse_u32(toks[3], line_no, "#CTOR induct")?;
                        let cidx = parse_u16(toks[4], line_no, "#CTOR cidx")?;
                        let num_params = parse_u16(toks[5], line_no, "#CTOR num_params")?;
                        let num_fields = parse_u16(toks[6], line_no, "#CTOR num_fields")?;
                        let mut lparams = Vec::with_capacity(toks.len() - 7);
                        for &t in &toks[7..] {
                            lparams.push(parse_u32(t, line_no, "#CTOR lparam")?);
                        }
                        decls.push(ExportDecl::Ctor {
                            name,
                            ty,
                            induct,
                            cidx,
                            num_params,
                            num_fields,
                            lparams,
                        });
                    }
                    "#REC" => {
                        // `#REC <name> <ty> <numAll> <all*> <numParams> <numIndices> <numMotives> <numMinors> <numRules> <rr*> <isK> <lparams*>`
                        if toks.len() < 10 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #REC")));
                        }
                        let name = parse_u32(toks[1], line_no, "#REC name")?;
                        let ty = parse_u32(toks[2], line_no, "#REC ty")?;
                        let mut pos = 3usize;
                        let n_all = parse_u32(toks[pos], line_no, "#REC num_all")? as usize;
                        pos += 1;
                        if pos + n_all + 5 > toks.len() {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: truncated #REC")));
                        }
                        let mut all = Vec::with_capacity(n_all);
                        for _ in 0..n_all {
                            all.push(parse_u32(toks[pos], line_no, "#REC all")?);
                            pos += 1;
                        }
                        let num_params = parse_u16(toks[pos], line_no, "#REC num_params")?;
                        let num_indices = parse_u16(toks[pos + 1], line_no, "#REC num_indices")?;
                        let num_motives = parse_u16(toks[pos + 2], line_no, "#REC num_motives")?;
                        let num_minors = parse_u16(toks[pos + 3], line_no, "#REC num_minors")?;
                        let n_rules = parse_u32(toks[pos + 4], line_no, "#REC num_rules")? as usize;
                        pos += 5;
                        if pos + n_rules + 1 > toks.len() {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "line {line_no}: truncated #REC rules/is_k"
                            )));
                        }
                        let mut rules = Vec::with_capacity(n_rules);
                        for _ in 0..n_rules {
                            rules.push(parse_u32(toks[pos], line_no, "#REC rule")?);
                            pos += 1;
                        }
                        let is_k = parse_bool_bit(toks[pos], line_no, "#REC is_k")?;
                        pos += 1;
                        let mut lparams = Vec::with_capacity(toks.len() - pos);
                        for &t in &toks[pos..] {
                            lparams.push(parse_u32(t, line_no, "#REC lparam")?);
                        }
                        decls.push(ExportDecl::Recursor {
                            name,
                            ty,
                            all,
                            num_params,
                            num_indices,
                            num_motives,
                            num_minors,
                            rules,
                            is_k,
                            lparams,
                        });
                    }
                    other => {
                        return Err(ZoleanError::InvalidWitness(format!(
                            "line {line_no}: unknown declaration tag '{other}'"
                        )));
                    }
                }
            } else {
                // Indexed record: `<id> <tag> ...`
                if toks.len() < 2 {
                    return Err(ZoleanError::InvalidWitness(format!("line {line_no}: missing tag")));
                }
                let id = parse_u32(toks[0], line_no, "record id")?;
                match toks[1] {
                    "#NS" => {
                        if toks.len() < 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #NS")));
                        }
                        let parent = parse_u32(toks[2], line_no, "#NS parent")?;
                        let s = toks[3..].join(" ");
                        names.insert(id, ExportName::Str(parent, s));
                    }
                    "#NI" => {
                        if toks.len() != 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #NI")));
                        }
                        let parent = parse_u32(toks[2], line_no, "#NI parent")?;
                        let num = parse_u64(toks[3], line_no, "#NI num")?;
                        names.insert(id, ExportName::Num(parent, num));
                    }
                    "#U0" => {
                        levels.insert(id, ExportLevel::Zero);
                    }
                    "#US" => {
                        if toks.len() != 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #US")));
                        }
                        let u = parse_u32(toks[2], line_no, "#US arg")?;
                        levels.insert(id, ExportLevel::Succ(u));
                    }
                    "#UM" => {
                        if toks.len() != 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #UM")));
                        }
                        let a = parse_u32(toks[2], line_no, "#UM lhs")?;
                        let b = parse_u32(toks[3], line_no, "#UM rhs")?;
                        levels.insert(id, ExportLevel::Max(a, b));
                    }
                    "#UIM" => {
                        if toks.len() != 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #UIM")));
                        }
                        let a = parse_u32(toks[2], line_no, "#UIM lhs")?;
                        let b = parse_u32(toks[3], line_no, "#UIM rhs")?;
                        levels.insert(id, ExportLevel::IMax(a, b));
                    }
                    "#UP" => {
                        if toks.len() != 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #UP")));
                        }
                        let n = parse_u32(toks[2], line_no, "#UP name")?;
                        levels.insert(id, ExportLevel::Param(n));
                    }
                    "#EV" | "#EB" => {
                        if toks.len() != 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #EV/#EB")));
                        }
                        let bidx = parse_u64(toks[2], line_no, "#EV index")?;
                        exprs.insert(id, ExportExpr::BVar(bidx));
                    }
                    "#ES" => {
                        if toks.len() != 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #ES")));
                        }
                        let l = parse_u32(toks[2], line_no, "#ES level")?;
                        exprs.insert(id, ExportExpr::Sort(l));
                    }
                    "#EC" => {
                        if toks.len() < 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #EC")));
                        }
                        let n = parse_u32(toks[2], line_no, "#EC name")?;
                        let mut us = Vec::with_capacity(toks.len() - 3);
                        for &t in &toks[3..] {
                            us.push(parse_u32(t, line_no, "#EC lvl")?);
                        }
                        exprs.insert(id, ExportExpr::Const(n, us));
                    }
                    "#EA" => {
                        if toks.len() != 4 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #EA")));
                        }
                        let f = parse_u32(toks[2], line_no, "#EA fn")?;
                        let a = parse_u32(toks[3], line_no, "#EA arg")?;
                        exprs.insert(id, ExportExpr::App(f, a));
                    }
                    "#EL" | "#EP" => {
                        let is_lam = toks[1] == "#EL";
                        let (bi, name, ty, body) = match toks.len() {
                            6 => {
                                let bi = parse_binder_info(toks[2]).ok_or_else(|| {
                                    ZoleanError::InvalidWitness(format!(
                                        "line {line_no}: bad binder info '{}'",
                                        toks[2]
                                    ))
                                })?;
                                (
                                    bi,
                                    parse_u32(toks[3], line_no, "binder name")?,
                                    parse_u32(toks[4], line_no, "binder ty")?,
                                    parse_u32(toks[5], line_no, "binder body")?,
                                )
                            }
                            5 => (
                                BinderInfo::Default,
                                parse_u32(toks[2], line_no, "binder name")?,
                                parse_u32(toks[3], line_no, "binder ty")?,
                                parse_u32(toks[4], line_no, "binder body")?,
                            ),
                            4 => (
                                BinderInfo::Default,
                                0,
                                parse_u32(toks[2], line_no, "binder ty")?,
                                parse_u32(toks[3], line_no, "binder body")?,
                            ),
                            _ => {
                                return Err(ZoleanError::InvalidWitness(format!(
                                    "line {line_no}: bad {} arity {}",
                                    toks[1],
                                    toks.len()
                                )));
                            }
                        };
                        exprs.insert(
                            id,
                            if is_lam {
                                ExportExpr::Lam { bi, name, ty, body }
                            } else {
                                ExportExpr::ForallE { bi, name, ty, body }
                            },
                        );
                    }
                    "#EZ" => {
                        let (name, ty, val, body) = match toks.len() {
                            6 | 7 => (
                                parse_u32(toks[2], line_no, "#EZ name")?,
                                parse_u32(toks[3], line_no, "#EZ ty")?,
                                parse_u32(toks[4], line_no, "#EZ val")?,
                                parse_u32(toks[5], line_no, "#EZ body")?,
                            ),
                            5 => (
                                0,
                                parse_u32(toks[2], line_no, "#EZ ty")?,
                                parse_u32(toks[3], line_no, "#EZ val")?,
                                parse_u32(toks[4], line_no, "#EZ body")?,
                            ),
                            _ => {
                                return Err(ZoleanError::InvalidWitness(format!(
                                    "line {line_no}: bad #EZ arity"
                                )));
                            }
                        };
                        exprs.insert(id, ExportExpr::LetE { name, ty, val, body });
                    }
                    "#EJ" => {
                        if toks.len() != 5 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #EJ")));
                        }
                        let struct_name = parse_u32(toks[2], line_no, "#EJ struct")?;
                        let field_idx = parse_u64(toks[3], line_no, "#EJ field")?;
                        let expr = parse_u32(toks[4], line_no, "#EJ expr")?;
                        exprs.insert(id, ExportExpr::Proj { struct_name, field_idx, expr });
                    }
                    "#ELN" => {
                        if toks.len() != 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #ELN")));
                        }
                        let n = parse_u128(toks[2], line_no, "#ELN nat")?;
                        exprs.insert(id, ExportExpr::LitNat(n));
                    }
                    "#ELS" => {
                        let mut bytes = Vec::with_capacity(toks.len().saturating_sub(2));
                        for &t in &toks[2..] {
                            let b = u8::from_str_radix(t, 16).map_err(|_| {
                                ZoleanError::InvalidWitness(format!(
                                    "line {line_no}: bad #ELS hex byte '{t}'"
                                ))
                            })?;
                            bytes.push(b);
                        }
                        exprs.insert(id, ExportExpr::LitStr(bytes));
                    }
                    "#EM" => {
                        // Transparently unwrap MData to the trailing inner expression ID.
                        if toks.len() < 3 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: short #EM")));
                        }
                        let inner_id = parse_u32(toks[toks.len() - 1], line_no, "#EM inner")?;
                        let inner = exprs.get(&inner_id).cloned().ok_or_else(|| {
                            ZoleanError::InvalidWitness(format!(
                                "line {line_no}: #EM references unknown expr {inner_id}"
                            ))
                        })?;
                        exprs.insert(id, inner);
                    }
                    "#RR" => {
                        if toks.len() != 5 {
                            return Err(ZoleanError::InvalidWitness(format!("line {line_no}: bad #RR")));
                        }
                        let ctor = parse_u32(toks[2], line_no, "#RR ctor")?;
                        let num_fields = parse_u16(toks[3], line_no, "#RR num_fields")?;
                        let rhs = parse_u32(toks[4], line_no, "#RR rhs")?;
                        rec_rules.insert(id, ExportRecRule { ctor, num_fields, rhs });
                    }
                    other => {
                        return Err(ZoleanError::InvalidWitness(format!(
                            "line {line_no}: unknown record tag '{other}'"
                        )));
                    }
                }
            }
        }

        let mut file = Self {
            format_version,
            names,
            levels,
            exprs,
            rec_rules,
            decls,
            name_str_cache: HashMap::new(),
            decl_by_name: HashMap::new(),
        };
        let all_name_ids: Vec<ExportNameId> = file.names.keys().copied().collect();
        for nid in all_name_ids {
            let s = file.format_name(nid)?;
            file.name_str_cache.insert(nid, s);
        }
        for (di, d) in file.decls.iter().enumerate() {
            if let Some(nid) = d.name() {
                if let Some(s) = file.name_str_cache.get(&nid) {
                    if file.decl_by_name.insert(s.clone(), di).is_some() {
                        return Err(ZoleanError::InvalidWitness(format!("'{s}' is declared twice in the .export")));
                    }
                }
            }
        }
        Ok(file)
    }

    fn format_name(&self, id: ExportNameId) -> Result<String, ZoleanError> {
        let mut parts: Vec<String> = Vec::new();
        let mut cur = id;
        let mut guard = 0usize;
        while cur != 0 {
            guard += 1;
            if guard > 1024 {
                return Err(ZoleanError::InvalidWitness("cyclic name hierarchy in .export".into()));
            }
            match self.names.get(&cur) {
                Some(ExportName::Anonymous) => break,
                Some(ExportName::Str(p, s)) => {
                    parts.push(s.clone());
                    cur = *p;
                }
                Some(ExportName::Num(p, n)) => {
                    parts.push(n.to_string());
                    cur = *p;
                }
                None => {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "undefined name id {cur} in .export"
                    )));
                }
            }
        }
        parts.reverse();
        Ok(parts.join("."))
    }

    pub fn name_str(&self, id: ExportNameId) -> Result<&str, ZoleanError> {
        self.name_str_cache
            .get(&id)
            .map(String::as_str)
            .ok_or_else(|| ZoleanError::InvalidWitness(format!("unknown name id {id}")))
    }

    /// The same file with only the declarations at the positions `keep` (ascending), in their
    /// order. The name, level and expression tables stay whole. A declaration that mentions one
    /// that was dropped fails to load as a missing constant, so a caller that restricts a file to
    /// a dependency cone learns of a cone that was too small.
    pub fn restricted_to(&self, keep: &[usize]) -> LeanExportFile {
        let decls: Vec<ExportDecl> = keep.iter().map(|&i| self.decls[i].clone()).collect();
        let mut decl_by_name = HashMap::new();
        for (di, d) in decls.iter().enumerate() {
            if let Some(s) = d.name().and_then(|nid| self.name_str_cache.get(&nid)) {
                decl_by_name.insert(s.clone(), di);
            }
        }
        LeanExportFile {
            format_version: self.format_version.clone(),
            names: self.names.clone(),
            levels: self.levels.clone(),
            exprs: self.exprs.clone(),
            rec_rules: self.rec_rules.clone(),
            decls,
            name_str_cache: self.name_str_cache.clone(),
            decl_by_name,
        }
    }

    pub fn decl_index(&self, name: &str) -> Option<usize> {
        self.decl_by_name.get(name).copied()
    }

    fn push_expr(&mut self, e: ExportExpr) -> ExportExprId {
        // The ids of a file are 0, 1, 2 ...; one that skips some has none of ours twice.
        let id = (self.exprs.len() as ExportExprId..).find(|i| !self.exprs.contains_key(i)).expect("fewer than 2^32 expressions");
        self.exprs.insert(id, e);
        id
    }

    /// What the theorem `name` states.
    pub fn theorem_type(&self, name: &str) -> Result<ExportExprId, ZoleanError> {
        match self.find_decl(name) {
            Some(ExportDecl::Thm { ty, lparams, .. }) if lparams.is_empty() => Ok(*ty),
            _ => Err(ZoleanError::InvalidWitness(format!("no theorem '{name}' without universes in .export"))),
        }
    }

    /// The constant `name` at the universes with these values.
    pub fn constant(&mut self, name: &str, universes: &[u32]) -> Result<ExportExprId, ZoleanError> {
        let nid = self.find_decl(name).and_then(ExportDecl::name).ok_or_else(|| ZoleanError::InvalidWitness(format!("no '{name}' in .export")))?;
        let us = universes
            .iter()
            .map(|n| {
                (0..=*n).fold(0, |below, i| {
                    let l = if i == 0 { ExportLevel::Zero } else { ExportLevel::Succ(below) };
                    self.levels.iter().find(|(_, x)| **x == l).map(|(id, _)| *id).unwrap_or_else(|| {
                        let id = self.levels.keys().max().map_or(0, |m| m + 1);
                        self.levels.insert(id, l);
                        id
                    })
                })
            })
            .collect();
        Ok(self.push_expr(ExportExpr::Const(nid, us)))
    }

    /// `f` at `args`.
    pub fn apply(&mut self, f: ExportExprId, args: &[ExportExprId]) -> ExportExprId {
        args.iter().fold(f, |f, a| self.push_expr(ExportExpr::App(f, *a)))
    }

    /// Add a theorem after all that is there. Whether `val` proves `ty` is for whoever compiles it to see.
    pub fn add_theorem(&mut self, name: &str, ty: ExportExprId, val: ExportExprId) -> Result<(), ZoleanError> {
        if self.decl_by_name.contains_key(name) {
            return Err(ZoleanError::InvalidWitness(format!("'{name}' is in .export already")));
        }
        let nid = self.names.keys().max().map_or(1, |m| m + 1);
        self.names.insert(nid, ExportName::Str(0, name.into()));
        self.name_str_cache.insert(nid, name.into());
        self.decl_by_name.insert(name.into(), self.decls.len());
        self.decls.push(ExportDecl::Thm { name: nid, ty, val, lparams: vec![] });
        Ok(())
    }

    pub fn find_decl(&self, name: &str) -> Option<&ExportDecl> {
        self.decl_by_name.get(name).map(|&i| &self.decls[i])
    }
}

// ------------------------------------------------------------------------------------------------
// 2. Content-Addressed Hash-Consed DAG Arena (`DagArena`) with Lazy 48B `exprHash` Handles
// ------------------------------------------------------------------------------------------------

pub type LvlId = u32;
pub type ExprId = u32;

/// SplitMix64 64-bit avalanche mixer matching `PanZk.ZkLean.ClosureNbeAndPropErasure.mix64Bv`.
#[inline]
pub const fn mix64_fvar(w: u64) -> u64 {
    let z1 = (w ^ (w >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    let z2 = (z1 ^ (z1 >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z2 ^ (z2 >> 31)
}

/// Single-bit 64-bit Bloom probe mask `1u64 << (mix64_fvar(x) & 63)` matching `fvarBitMask`.
#[inline]
pub const fn fvar_bit_mask(x: u64) -> u64 {
    1u64 << (mix64_fvar(x) & 63)
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct SwarZTuple {
    c_hat: u8,
    k0: u8,
    k1: u8,
    k2: u8,
}

#[inline]
const fn swar_z_mask_bit(m: u8, p: u32) -> bool {
    ((m >> p) & 1) != 0
}

#[inline]
const fn swar_inc_pos6(k: u8) -> u8 {
    if k == 0 { 0 } else { k + 1 }
}

#[inline]
const fn swar_pack10x6(c: [u8; 10]) -> u64 {
    (c[0] as u64 & 0x3F)
        | ((c[1] as u64 & 0x3F) << 6)
        | ((c[2] as u64 & 0x3F) << 12)
        | ((c[3] as u64 & 0x3F) << 18)
        | ((c[4] as u64 & 0x3F) << 24)
        | ((c[5] as u64 & 0x3F) << 30)
        | ((c[6] as u64 & 0x3F) << 36)
        | ((c[7] as u64 & 0x3F) << 42)
        | ((c[8] as u64 & 0x3F) << 48)
        | ((c[9] as u64 & 0x3F) << 54)
}

#[inline]
const fn swar_lane6(w: u64, idx: usize) -> u8 {
    ((w >> (6 * idx)) & 0x3F) as u8
}

/// Pack all 8 zero-set tuples `m in 0..7` into `(nf_lo, nf_hi)` matching `packZTuples128`
/// in `PanZk.ZkLean.ClosureNbeAndPropErasure` (`10 x 6 = 60` bits per 64-bit word).
#[inline]
const fn swar_pack_ztuples128(ts: &[SwarZTuple; 8]) -> (u64, u64) {
    let lo = swar_pack10x6([
        ts[7].c_hat,
        ts[6].c_hat,
        ts[6].k0,
        ts[5].c_hat,
        ts[5].k1,
        ts[3].c_hat,
        ts[3].k2,
        ts[4].c_hat,
        ts[4].k0,
        ts[4].k1,
    ]);
    let hi = swar_pack10x6([
        ts[2].c_hat,
        ts[2].k0,
        ts[2].k2,
        ts[1].c_hat,
        ts[1].k1,
        ts[1].k2,
        ts[0].c_hat,
        ts[0].k0,
        ts[0].k1,
        ts[0].k2,
    ]);
    (lo, hi)
}

#[inline]
const fn swar_unpack_ztuples128((lo, hi): (u64, u64)) -> [SwarZTuple; 8] {
    [
        SwarZTuple {
            c_hat: swar_lane6(hi, 6),
            k0: swar_lane6(hi, 7),
            k1: swar_lane6(hi, 8),
            k2: swar_lane6(hi, 9),
        },
        SwarZTuple {
            c_hat: swar_lane6(hi, 3),
            k0: 0,
            k1: swar_lane6(hi, 4),
            k2: swar_lane6(hi, 5),
        },
        SwarZTuple {
            c_hat: swar_lane6(hi, 0),
            k0: swar_lane6(hi, 1),
            k1: 0,
            k2: swar_lane6(hi, 2),
        },
        SwarZTuple {
            c_hat: swar_lane6(lo, 5),
            k0: 0,
            k1: 0,
            k2: swar_lane6(lo, 6),
        },
        SwarZTuple {
            c_hat: swar_lane6(lo, 7),
            k0: swar_lane6(lo, 8),
            k1: swar_lane6(lo, 9),
            k2: 0,
        },
        SwarZTuple {
            c_hat: swar_lane6(lo, 3),
            k0: 0,
            k1: swar_lane6(lo, 4),
            k2: 0,
        },
        SwarZTuple {
            c_hat: swar_lane6(lo, 1),
            k0: swar_lane6(lo, 2),
            k1: 0,
            k2: 0,
        },
        SwarZTuple {
            c_hat: swar_lane6(lo, 0),
            k0: 0,
            k1: 0,
            k2: 0,
        },
    ]
}

fn swar128_param(p: u32) -> Option<(u64, u64)> {
    if p >= 3 {
        return None;
    }
    let mut ts = [SwarZTuple::default(); 8];
    let mut m = 0usize;
    while m < 8 {
        if !swar_z_mask_bit(m as u8, p) {
            ts[m] = match p {
                0 => SwarZTuple { c_hat: 1, k0: 1, k1: 0, k2: 0 },
                1 => SwarZTuple { c_hat: 1, k0: 0, k1: 1, k2: 0 },
                _ => SwarZTuple { c_hat: 1, k0: 0, k1: 0, k2: 1 },
            };
        }
        m += 1;
    }
    Some(swar_pack_ztuples128(&ts))
}

fn swar128_succ(sw: (u64, u64)) -> Option<(u64, u64)> {
    let mut ts = swar_unpack_ztuples128(sw);
    // `ts[0].c_hat` equals `eval(fun _ => 1) l`, which bounds all 8 `c_hat` coordinates.
    if ts[0].c_hat >= 63 {
        return None;
    }
    for t in &mut ts {
        t.c_hat += 1;
        t.k0 = swar_inc_pos6(t.k0);
        t.k1 = swar_inc_pos6(t.k1);
        t.k2 = swar_inc_pos6(t.k2);
    }
    Some(swar_pack_ztuples128(&ts))
}

fn swar128_max(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
    let ta = swar_unpack_ztuples128(a);
    let tb = swar_unpack_ztuples128(b);
    let mut out = [SwarZTuple::default(); 8];
    for m in 0..8 {
        out[m] = SwarZTuple {
            c_hat: ta[m].c_hat.max(tb[m].c_hat),
            k0: ta[m].k0.max(tb[m].k0),
            k1: ta[m].k1.max(tb[m].k1),
            k2: ta[m].k2.max(tb[m].k2),
        };
    }
    swar_pack_ztuples128(&out)
}

fn swar128_imax(a: (u64, u64), b: (u64, u64)) -> (u64, u64) {
    let ta = swar_unpack_ztuples128(a);
    let tb = swar_unpack_ztuples128(b);
    let mut out = [SwarZTuple::default(); 8];
    for m in 0..8 {
        if tb[m].c_hat != 0 {
            out[m] = SwarZTuple {
                c_hat: ta[m].c_hat.max(tb[m].c_hat),
                k0: ta[m].k0.max(tb[m].k0),
                k1: ta[m].k1.max(tb[m].k1),
                k2: ta[m].k2.max(tb[m].k2),
            };
        }
    }
    swar_pack_ztuples128(&out)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaLevel {
    pub kind: ZoleanLevelKind,
    pub has_param: bool,
    pub lval: u64,
    /// Compositional 128-bit SWAR zero-set normal form `(nf_lo, nf_hi)` for `k <= 3` universe
    /// parameters (`paramsIn [0, 1, 2]`, offset `< 64`), matching `swar128OfLevel`.
    pub swar128: Option<(u64, u64)>,
    pub hash256: [u64; 4],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ExprKey {
    Bvar(u64),
    Fvar(u64),
    Sort(LvlId),
    Const(u64, LvlId, bool, Option<usize>),
    App(ExprId, ExprId),
    Lam(ExprId, ExprId),
    ForallE(ExprId, ExprId),
    LetE(ExprId, ExprId, ExprId),
    LitNat(u64),
    Proj(u64, u64, ExprId),
    Opaque([u64; 4], usize),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ArenaExpr {
    pub kind: ZoleanExprKind,
    pub bvar_range: u16,
    pub fvb: u32,
    /// 64-bit SplitMix64 free-variable Bloom summary matching `ClosureNbeAndPropErasure.fvarBloom`.
    pub fvar_bloom: u64,
    pub has_fvar: bool,
    pub has_lparam: bool,
    pub is_ctor_nf: bool,
    pub hash256: [u64; 4],
    pub digest48: BinDigest,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LvlKey {
    Zero,
    Succ(LvlId),
    Max(LvlId, LvlId),
    Imax(LvlId, LvlId),
    Param(u32),
    ListNil,
    ListCons(LvlId, LvlId),
}

impl From<ZoleanLevelKind> for LvlKey {
    fn from(k: ZoleanLevelKind) -> Self {
        match k {
            ZoleanLevelKind::Zero => LvlKey::Zero,
            ZoleanLevelKind::Succ(u) => LvlKey::Succ(u),
            ZoleanLevelKind::Max(a, b) => LvlKey::Max(a, b),
            ZoleanLevelKind::Imax(a, b) => LvlKey::Imax(a, b),
            ZoleanLevelKind::Param(p) => LvlKey::Param(p),
            ZoleanLevelKind::ListNil => LvlKey::ListNil,
            ZoleanLevelKind::ListCons(h, t) => LvlKey::ListCons(h, t),
        }
    }
}

/// Content-addressed topological DAG arena mirroring `R_5`/`R_6`/`R_7` of `zklean_semvm.sembook`.
#[derive(Clone, Debug)]
pub struct DagArena {
    pub levels: Vec<ArenaLevel>,
    pub exprs: Vec<ArenaExpr>,
    lvl_map: HashMap<LvlKey, LvlId>,
    numeral_lvls: Vec<LvlId>,
    expr_map: HashMap<ExprKey, ExprId>,
    hash48_map: HashMap<BinDigest, ExprId>,
    opaque_by_hash256: HashMap<[u64; 4], (usize, Option<ExprId>)>,
    pub zero_lvl: LvlId,
    pub nil_ulst: LvlId,
    pub prop_expr: ExprId,
    /// Count of `abstract_at_pure` branches pruned by `fvar_bloom` where `fvb <= x` could not prune.
    pub fvar_bloom_shortcuts: usize,
}

impl DagArena {
    pub fn new() -> Self {
        let mut arena = Self {
            levels: Vec::new(),
            exprs: Vec::new(),
            lvl_map: HashMap::new(),
            numeral_lvls: Vec::new(),
            expr_map: HashMap::new(),
            hash48_map: HashMap::new(),
            opaque_by_hash256: HashMap::new(),
            zero_lvl: 0,
            nil_ulst: 0,
            prop_expr: 0,
            fvar_bloom_shortcuts: 0,
        };
        let z = arena.intern_lvl(ZoleanLevelKind::Zero);
        let nil = arena.intern_lvl(ZoleanLevelKind::ListNil);
        let prop = arena.intern_expr(ZoleanExprKind::Sort(z));
        arena.zero_lvl = z;
        arena.numeral_lvls.push(z);
        arena.nil_ulst = nil;
        arena.prop_expr = prop;
        arena
    }

    /// Register a closed library term's 256-bit `exprHash` (`entryKind = 4` in `HolographicEnv`)
    /// so any subsequent interning matching this hash collapses to an O(1) `OpaqueSubterm` leaf.
    pub fn register_opaque_subterm(&mut self, expr_hash: [u64; 4], env_idx: usize, interior: Option<ExprId>) -> ExprId {
        self.opaque_by_hash256.insert(expr_hash, (env_idx, interior));
        self.intern_expr(ZoleanExprKind::OpaqueSubterm {
            has_fvar: false,
            has_lparam: false,
            is_ctor_nf: false,
            bvar_range: 0,
            fvb: 0,
            expr_hash,
            env_idx,
        })
    }

    pub fn intern_lvl(&mut self, kind: ZoleanLevelKind) -> LvlId {
        let lkey = LvlKey::from(kind);
        if let Some(&id) = self.lvl_map.get(&lkey) {
            return id;
        }
        let enc = encode_level_node(kind, |u| {
            let prev = self.levels[u as usize];
            Ok((prev.has_param, prev.lval, prev.hash256))
        })
        .expect("intern_lvl child handle already interned");
        let swar128 = match kind {
            ZoleanLevelKind::Zero => Some((0, 0)),
            ZoleanLevelKind::Succ(u) => self.levels[u as usize].swar128.and_then(swar128_succ),
            ZoleanLevelKind::Max(a, b) => match (self.levels[a as usize].swar128, self.levels[b as usize].swar128) {
                (Some(sa), Some(sb)) => Some(swar128_max(sa, sb)),
                _ => None,
            },
            ZoleanLevelKind::Imax(a, b) => match (self.levels[a as usize].swar128, self.levels[b as usize].swar128) {
                (Some(sa), Some(sb)) => Some(swar128_imax(sa, sb)),
                _ => None,
            },
            ZoleanLevelKind::Param(p) => swar128_param(p),
            ZoleanLevelKind::ListNil | ZoleanLevelKind::ListCons(..) => None,
        };
        let id = self.levels.len() as LvlId;
        self.levels.push(ArenaLevel {
            kind,
            has_param: enc.has_param,
            lval: enc.lval,
            swar128,
            hash256: enc.hash256,
        });
        self.lvl_map.insert(lkey, id);
        id
    }

    pub fn intern_lvl_nat(&mut self, n: u64) -> LvlId {
        let n = usize::try_from(n).expect("level fits the arena");
        while self.numeral_lvls.len() <= n {
            let prev = *self.numeral_lvls.last().expect("zero level");
            let next = self.intern_lvl(ZoleanLevelKind::Succ(prev));
            self.numeral_lvls.push(next);
        }
        self.numeral_lvls[n]
    }

    pub fn intern_ulst(&mut self, us: &[LvlId]) -> LvlId {
        let mut cur = self.nil_ulst;
        for &u in us.iter().rev() {
            cur = self.intern_lvl(ZoleanLevelKind::ListCons(u, cur));
        }
        cur
    }

    pub fn ulst_to_vec(&self, mut ulst: LvlId) -> Vec<LvlId> {
        let mut out = Vec::new();
        while let ZoleanLevelKind::ListCons(hd, tl) = self.levels[ulst as usize].kind {
            out.push(hd);
            ulst = tl;
        }
        out
    }

    pub fn inst_lvl(&mut self, lvl: LvlId, subst: &[LvlId]) -> LvlId {
        self.inst_lvl_memo(lvl, subst, &mut HashMap::new())
    }

    // The cache belongs to a single substitution, including all levels of one expression.
    fn inst_lvl_memo(&mut self, lvl: LvlId, subst: &[LvlId], memo: &mut HashMap<LvlId, LvlId>) -> LvlId {
        if !self.levels[lvl as usize].has_param || subst.is_empty() {
            return lvl;
        }
        if let Some(&result) = memo.get(&lvl) {
            return result;
        }
        let result = match self.levels[lvl as usize].kind {
            ZoleanLevelKind::Zero => lvl,
            ZoleanLevelKind::Param(p) => subst.get(p as usize).copied().unwrap_or(lvl),
            ZoleanLevelKind::Succ(u) => {
                let u2 = self.inst_lvl_memo(u, subst, memo);
                self.intern_lvl(ZoleanLevelKind::Succ(u2))
            }
            ZoleanLevelKind::Max(a, b) => {
                let a2 = self.inst_lvl_memo(a, subst, memo);
                let b2 = self.inst_lvl_memo(b, subst, memo);
                let la = self.levels[a2 as usize];
                let lb = self.levels[b2 as usize];
                if !la.has_param && !lb.has_param {
                    self.intern_lvl_nat(la.lval.max(lb.lval))
                } else {
                    self.intern_lvl(ZoleanLevelKind::Max(a2, b2))
                }
            }
            ZoleanLevelKind::Imax(a, b) => {
                let a2 = self.inst_lvl_memo(a, subst, memo);
                let b2 = self.inst_lvl_memo(b, subst, memo);
                let la = self.levels[a2 as usize];
                let lb = self.levels[b2 as usize];
                if !lb.has_param && lb.lval == 0 {
                    self.zero_lvl
                } else if !la.has_param && !lb.has_param {
                    self.intern_lvl_nat(la.lval.max(lb.lval))
                } else {
                    self.intern_lvl(ZoleanLevelKind::Imax(a2, b2))
                }
            }
            ZoleanLevelKind::ListNil => lvl,
            ZoleanLevelKind::ListCons(hd, tl) => {
                let h2 = self.inst_lvl_memo(hd, subst, memo);
                let t2 = self.inst_lvl_memo(tl, subst, memo);
                self.intern_lvl(ZoleanLevelKind::ListCons(h2, t2))
            }
        };
        memo.insert(lvl, result);
        result
    }

    /// Normalize a closed level to its canonical numeric value (`None` if parametric).
    pub fn find_by_digest48(&self, digest: &BinDigest) -> Option<ExprId> {
        self.hash48_map.get(digest).copied()
    }

    pub fn closed_lvl_val(&self, lvl: LvlId) -> Option<u64> {
        let al = self.levels[lvl as usize];
        (!al.has_param).then_some(al.lval)
    }

    /// Exact semantic equivalence of two universe levels (both closed and parametric):
    /// uses the O(1) 128-bit SWAR `(nf_lo, nf_hi)` normal form (`ClosureNbeAndPropErasure`
    /// Theorem 5.2, `level_equiv_iff_swar128_eq`) for `k <= 3` parameters (`2` `u64` comparisons,
    /// zero heap allocation), falling back to `lvl_leq` for `> 3` parameters or offsets `>= 64`.
    pub fn lvl_equiv(&self, a: LvlId, b: LvlId) -> bool {
        if a == b {
            return true;
        }
        let la = self.levels[a as usize];
        let lb = self.levels[b as usize];
        if !la.has_param && !lb.has_param {
            return la.lval == lb.lval;
        }
        if let (Some(sa), Some(sb)) = (la.swar128, lb.swar128) {
            return sa == sb;
        }
        self.lvl_leq(a, b) && self.lvl_leq(b, a)
    }

    /// Exact semantic `a ≤ b` (`∀ σ, eval σ a ≤ eval σ b`) via symbolic normalization with lazy
    /// case splitting ONLY on parameters that genuinely appear in an undetermined `imax` right-hand
    /// side (handling arbitrary numbers of universe parameters — 17, 64, 1000+ — without a 16-param
    /// cutoff or exponential blowup on `max`/`succ` expressions).
    pub fn lvl_leq(&self, a: LvlId, b: LvlId) -> bool {
        if a == b {
            return true;
        }
        let la = self.levels[a as usize];
        let lb = self.levels[b as usize];
        if !la.has_param && !lb.has_param {
            return la.lval <= lb.lval;
        }
        #[derive(Clone, Debug)]
        struct LevelNf {
            /// Constant floor `cHat = max(c, max_{p ∈ xs} xs[p])` evaluated at `τ = 0`
            /// (where `σ(p) = lb(p) + τ(p)` with `lb(p) = 1` for split-positive params, `0` otherwise).
            c_hat: u64,
            xs: BTreeMap<u32, u64>,
        }
        impl LevelNf {
            fn zero() -> Self {
                Self { c_hat: 0, xs: BTreeMap::new() }
            }
            fn is_always_zero(&self) -> bool {
                self.c_hat == 0 && self.xs.is_empty()
            }
            fn is_never_zero(&self) -> bool {
                self.c_hat > 0
            }
            fn succ(&self) -> Self {
                let mut xs = self.xs.clone();
                for k in xs.values_mut() {
                    *k = k.saturating_add(1);
                }
                Self { c_hat: self.c_hat.saturating_add(1), xs }
            }
            fn max_with(&self, other: &Self) -> Self {
                let mut xs = self.xs.clone();
                for (&p, &k) in &other.xs {
                    let e = xs.entry(p).or_insert(k);
                    if k > *e {
                        *e = k;
                    }
                }
                Self { c_hat: self.c_hat.max(other.c_hat), xs }
            }
            fn leq(&self, other: &Self) -> bool {
                self.c_hat <= other.c_hat
                    && self
                        .xs
                        .iter()
                        .all(|(p, &ka)| other.xs.get(p).is_some_and(|&kb| ka <= kb))
            }
        }
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum ParamConstraint {
            Zero,
            Positive,
        }
        /// Normalize `l` under `constraints`. If an `Imax(_, y)` has an undetermined right-hand side
        /// (`y` can be both 0 and >0), returns `Err(p)` naming a parameter `p` to case-split on.
        fn norm_lvl(
            arena: &DagArena,
            l: LvlId,
            constraints: &BTreeMap<u32, ParamConstraint>,
            memo: &mut HashMap<LvlId, LevelNf>,
        ) -> Result<LevelNf, u32> {
            if let Some(cached) = memo.get(&l) {
                return Ok(cached.clone());
            }
            let nf = match arena.levels[l as usize].kind {
                ZoleanLevelKind::Zero | ZoleanLevelKind::ListNil | ZoleanLevelKind::ListCons(..) => {
                    LevelNf::zero()
                }
                ZoleanLevelKind::Succ(u) => norm_lvl(arena, u, constraints, memo)?.succ(),
                ZoleanLevelKind::Max(x, y) => {
                    let nx = norm_lvl(arena, x, constraints, memo)?;
                    let ny = norm_lvl(arena, y, constraints, memo)?;
                    nx.max_with(&ny)
                }
                ZoleanLevelKind::Imax(x, y) => {
                    let ny = norm_lvl(arena, y, constraints, memo)?;
                    if ny.is_always_zero() {
                        LevelNf::zero()
                    } else if ny.is_never_zero() {
                        let nx = norm_lvl(arena, x, constraints, memo)?;
                        nx.max_with(&ny)
                    } else {
                        // `ny.c_hat == 0` and `ny.xs` is non-empty: split on its first free parameter!
                        let split_p = *ny.xs.keys().next().expect("non-zero xs when not always_zero");
                        return Err(split_p);
                    }
                }
                ZoleanLevelKind::Param(p) => match constraints.get(&p) {
                    Some(ParamConstraint::Zero) => LevelNf::zero(),
                    Some(ParamConstraint::Positive) => {
                        let mut xs = BTreeMap::new();
                        xs.insert(p, 1);
                        LevelNf { c_hat: 1, xs }
                    }
                    None => {
                        let mut xs = BTreeMap::new();
                        xs.insert(p, 0);
                        LevelNf { c_hat: 0, xs }
                    }
                },
            };
            memo.insert(l, nf.clone());
            Ok(nf)
        }
        fn leq_rec(
            arena: &DagArena,
            a: LvlId,
            b: LvlId,
            constraints: &mut BTreeMap<u32, ParamConstraint>,
        ) -> bool {
            let mut memo = HashMap::new();
            let na = match norm_lvl(arena, a, constraints, &mut memo) {
                Ok(n) => n,
                Err(split_p) => {
                    constraints.insert(split_p, ParamConstraint::Zero);
                    let ok0 = leq_rec(arena, a, b, constraints);
                    constraints.insert(split_p, ParamConstraint::Positive);
                    let ok1 = ok0 && leq_rec(arena, a, b, constraints);
                    constraints.remove(&split_p);
                    return ok1;
                }
            };
            let nb = match norm_lvl(arena, b, constraints, &mut memo) {
                Ok(n) => n,
                Err(split_p) => {
                    constraints.insert(split_p, ParamConstraint::Zero);
                    let ok0 = leq_rec(arena, a, b, constraints);
                    constraints.insert(split_p, ParamConstraint::Positive);
                    let ok1 = ok0 && leq_rec(arena, a, b, constraints);
                    constraints.remove(&split_p);
                    return ok1;
                }
            };
            na.leq(&nb)
        }

        let mut constraints = BTreeMap::new();
        leq_rec(self, a, b, &mut constraints)
    }

    pub fn ulst_equiv(&self, a: LvlId, b: LvlId) -> bool {
        if a == b {
            return true;
        }
        let va = self.ulst_to_vec(a);
        let vb = self.ulst_to_vec(b);
        va.len() == vb.len() && va.iter().zip(&vb).all(|(&x, &y)| self.lvl_equiv(x, y))
    }

    fn expr_key(kind: ZoleanExprKind) -> ExprKey {
        match kind {
            ZoleanExprKind::Bvar(i) => ExprKey::Bvar(i),
            ZoleanExprKind::Fvar(x) => ExprKey::Fvar(x),
            ZoleanExprKind::Sort(u) => ExprKey::Sort(u),
            ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, ctor_env_idx } => {
                ExprKey::Const(const_id, ulst, is_ctor_nf, ctor_env_idx)
            }
            ZoleanExprKind::App(f, a) => ExprKey::App(f, a),
            ZoleanExprKind::Lam(t, b) => ExprKey::Lam(t, b),
            ZoleanExprKind::ForallE(t, b) => ExprKey::ForallE(t, b),
            ZoleanExprKind::LetE(t, v, b) => ExprKey::LetE(t, v, b),
            ZoleanExprKind::LitNat(n) => ExprKey::LitNat(n),
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                ExprKey::Proj(struct_id, field_idx, expr)
            }
            ZoleanExprKind::OpaqueSubterm { expr_hash, env_idx, .. } => {
                ExprKey::Opaque(expr_hash, env_idx)
            }
        }
    }

    pub fn intern_expr(&mut self, kind: ZoleanExprKind) -> ExprId {
        let key = Self::expr_key(kind);
        if let Some(&id) = self.expr_map.get(&key) {
            return id;
        }
        let enc = encode_expr_node(
            kind,
            |u| {
                let lu = self.levels[u as usize];
                Ok((lu.has_param, lu.lval, lu.hash256))
            },
            |child| {
                let c = self.exprs[child as usize];
                Ok(ChildExprSummary {
                    bvar_range: c.bvar_range,
                    fvb: c.fvb,
                    has_fvar: c.has_fvar,
                    has_lparam: c.has_lparam,
                    is_ctor_nf: c.is_ctor_nf,
                    hash256: c.hash256,
                })
            },
        )
        .expect("intern_expr child handle already interned");
        let fvar_bloom = match kind {
            ZoleanExprKind::Bvar(_)
            | ZoleanExprKind::Sort(_)
            | ZoleanExprKind::Const { .. }
            | ZoleanExprKind::LitNat(_) => 0,
            ZoleanExprKind::Fvar(x) => fvar_bit_mask(x),
            ZoleanExprKind::OpaqueSubterm { has_fvar, .. } => {
                if has_fvar { u64::MAX } else { 0 }
            }
            ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
                self.exprs[f as usize].fvar_bloom | self.exprs[a as usize].fvar_bloom
            }
            ZoleanExprKind::LetE(t, v, b) => {
                self.exprs[t as usize].fvar_bloom
                    | self.exprs[v as usize].fvar_bloom
                    | self.exprs[b as usize].fvar_bloom
            }
            ZoleanExprKind::Proj { expr, .. } => self.exprs[expr as usize].fvar_bloom,
        };
        let digest48 = expr_hash_to_digest48(enc.hash256);
        let id = self.exprs.len() as ExprId;
        self.exprs.push(ArenaExpr {
            kind,
            bvar_range: enc.bvar_range,
            fvb: enc.fvb,
            fvar_bloom,
            has_fvar: enc.has_fvar,
            has_lparam: enc.has_lparam,
            is_ctor_nf: enc.is_ctor_nf,
            hash256: enc.hash256,
            digest48,
        });
        self.expr_map.insert(key, id);
        self.hash48_map.entry(digest48).or_insert(id);
        id
    }

    pub fn mk_app(&mut self, f: ExprId, a: ExprId) -> ExprId {
        self.intern_expr(ZoleanExprKind::App(f, a))
    }

    pub fn mk_apps(&mut self, mut f: ExprId, args: &[ExprId]) -> ExprId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    pub fn mk_const(&mut self, const_id: u64, ulst: LvlId) -> ExprId {
        self.intern_expr(ZoleanExprKind::Const {
            const_id,
            ulst,
            is_ctor_nf: false,
            ctor_env_idx: None,
        })
    }

    pub fn get_app_fn_args(&self, mut e: ExprId) -> (ExprId, Vec<ExprId>) {
        let mut args = Vec::new();
        while let ZoleanExprKind::App(f, a) = self.exprs[e as usize].kind {
            args.push(a);
            e = f;
        }
        args.reverse();
        (e, args)
    }

    pub fn inst_levels_expr(&mut self, e: ExprId, subst: &[LvlId]) -> ExprId {
        let mut memo = HashMap::new();
        self.inst_levels_expr_memo(e, subst, &mut memo, &mut HashMap::new())
    }

    fn inst_levels_expr_memo(
        &mut self,
        e: ExprId,
        subst: &[LvlId],
        memo: &mut HashMap<ExprId, ExprId>,
        levels: &mut HashMap<LvlId, LvlId>,
    ) -> ExprId {
        if !self.exprs[e as usize].has_lparam || subst.is_empty() {
            return e;
        }
        if let Some(&res) = memo.get(&e) {
            return res;
        }
        let res = match self.exprs[e as usize].kind {
            ZoleanExprKind::Bvar(_)
            | ZoleanExprKind::Fvar(_)
            | ZoleanExprKind::LitNat(_)
            | ZoleanExprKind::OpaqueSubterm { .. } => e,
            ZoleanExprKind::Sort(u) => {
                let u2 = self.inst_lvl_memo(u, subst, levels);
                self.intern_expr(ZoleanExprKind::Sort(u2))
            }
            ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, ctor_env_idx } => {
                let u2 = self.inst_lvl_memo(ulst, subst, levels);
                self.intern_expr(ZoleanExprKind::Const {
                    const_id,
                    ulst: u2,
                    is_ctor_nf,
                    ctor_env_idx,
                })
            }
            ZoleanExprKind::App(f, a) => {
                let f2 = self.inst_levels_expr_memo(f, subst, memo, levels);
                let a2 = self.inst_levels_expr_memo(a, subst, memo, levels);
                self.intern_expr(ZoleanExprKind::App(f2, a2))
            }
            ZoleanExprKind::Lam(t, b) => {
                let t2 = self.inst_levels_expr_memo(t, subst, memo, levels);
                let b2 = self.inst_levels_expr_memo(b, subst, memo, levels);
                self.intern_expr(ZoleanExprKind::Lam(t2, b2))
            }
            ZoleanExprKind::ForallE(t, b) => {
                let t2 = self.inst_levels_expr_memo(t, subst, memo, levels);
                let b2 = self.inst_levels_expr_memo(b, subst, memo, levels);
                self.intern_expr(ZoleanExprKind::ForallE(t2, b2))
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let t2 = self.inst_levels_expr_memo(t, subst, memo, levels);
                let v2 = self.inst_levels_expr_memo(v, subst, memo, levels);
                let b2 = self.inst_levels_expr_memo(b, subst, memo, levels);
                self.intern_expr(ZoleanExprKind::LetE(t2, v2, b2))
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let e2 = self.inst_levels_expr_memo(expr, subst, memo, levels);
                self.intern_expr(ZoleanExprKind::Proj { struct_id, field_idx, expr: e2 })
            }
        };
        memo.insert(e, res);
        res
    }

    pub fn lift_loose_pure(&mut self, cut: u16, k: u64, e: ExprId) -> ExprId {
        if k == 0 || self.exprs[e as usize].bvar_range <= cut {
            return e;
        }
        let mut memo = HashMap::new();
        self.lift_loose_pure_memo(cut, k, e, &mut memo)
    }

    fn lift_loose_pure_memo(
        &mut self,
        cut: u16,
        k: u64,
        e: ExprId,
        memo: &mut HashMap<(u16, ExprId), ExprId>,
    ) -> ExprId {
        if self.exprs[e as usize].bvar_range <= cut {
            return e;
        }
        if let Some(&res) = memo.get(&(cut, e)) {
            return res;
        }
        let res = match self.exprs[e as usize].kind {
            ZoleanExprKind::Bvar(i) => {
                if i < cut as u64 {
                    e
                } else {
                    self.intern_expr(ZoleanExprKind::Bvar(i + k))
                }
            }
            ZoleanExprKind::App(f, a) => {
                let f2 = self.lift_loose_pure_memo(cut, k, f, memo);
                let a2 = self.lift_loose_pure_memo(cut, k, a, memo);
                self.intern_expr(ZoleanExprKind::App(f2, a2))
            }
            ZoleanExprKind::Lam(t, b) => {
                let t2 = self.lift_loose_pure_memo(cut, k, t, memo);
                let b2 = self.lift_loose_pure_memo(cut + 1, k, b, memo);
                self.intern_expr(ZoleanExprKind::Lam(t2, b2))
            }
            ZoleanExprKind::ForallE(t, b) => {
                let t2 = self.lift_loose_pure_memo(cut, k, t, memo);
                let b2 = self.lift_loose_pure_memo(cut + 1, k, b, memo);
                self.intern_expr(ZoleanExprKind::ForallE(t2, b2))
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let t2 = self.lift_loose_pure_memo(cut, k, t, memo);
                let v2 = self.lift_loose_pure_memo(cut, k, v, memo);
                let b2 = self.lift_loose_pure_memo(cut + 1, k, b, memo);
                self.intern_expr(ZoleanExprKind::LetE(t2, v2, b2))
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let e2 = self.lift_loose_pure_memo(cut, k, expr, memo);
                self.intern_expr(ZoleanExprKind::Proj { struct_id, field_idx, expr: e2 })
            }
            _ => e,
        };
        memo.insert((cut, e), res);
        res
    }

    pub fn inst_at_pure(&mut self, cut: u16, arg: ExprId, e: ExprId) -> ExprId {
        if self.exprs[e as usize].bvar_range <= cut {
            return e;
        }
        let mut memo = HashMap::new();
        self.inst_at_pure_memo(cut, arg, e, &mut memo)
    }

    fn inst_at_pure_memo(
        &mut self,
        cut: u16,
        arg: ExprId,
        e: ExprId,
        memo: &mut HashMap<(u16, ExprId), ExprId>,
    ) -> ExprId {
        if self.exprs[e as usize].bvar_range <= cut {
            return e;
        }
        if let Some(&res) = memo.get(&(cut, e)) {
            return res;
        }
        let res = match self.exprs[e as usize].kind {
            ZoleanExprKind::Bvar(i) => {
                if i < cut as u64 {
                    e
                } else if i == cut as u64 {
                    self.lift_loose_pure(0, cut as u64, arg)
                } else {
                    self.intern_expr(ZoleanExprKind::Bvar(i - 1))
                }
            }
            ZoleanExprKind::App(f, a) => {
                let f2 = self.inst_at_pure_memo(cut, arg, f, memo);
                let a2 = self.inst_at_pure_memo(cut, arg, a, memo);
                self.intern_expr(ZoleanExprKind::App(f2, a2))
            }
            ZoleanExprKind::Lam(t, b) => {
                let t2 = self.inst_at_pure_memo(cut, arg, t, memo);
                let b2 = self.inst_at_pure_memo(cut + 1, arg, b, memo);
                self.intern_expr(ZoleanExprKind::Lam(t2, b2))
            }
            ZoleanExprKind::ForallE(t, b) => {
                let t2 = self.inst_at_pure_memo(cut, arg, t, memo);
                let b2 = self.inst_at_pure_memo(cut + 1, arg, b, memo);
                self.intern_expr(ZoleanExprKind::ForallE(t2, b2))
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let t2 = self.inst_at_pure_memo(cut, arg, t, memo);
                let v2 = self.inst_at_pure_memo(cut, arg, v, memo);
                let b2 = self.inst_at_pure_memo(cut + 1, arg, b, memo);
                self.intern_expr(ZoleanExprKind::LetE(t2, v2, b2))
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let e2 = self.inst_at_pure_memo(cut, arg, expr, memo);
                self.intern_expr(ZoleanExprKind::Proj { struct_id, field_idx, expr: e2 })
            }
            _ => e,
        };
        memo.insert((cut, e), res);
        res
    }

    /// O(1) `fvarBloom` + `fvb` containment check (`false` guarantees `x` is NOT free in `e`,
    /// `0` false negatives by `fvarBloom_zero_implies_not_free`).
    #[inline]
    pub fn may_contain_fvar(&self, e: ExprId, x: u32) -> bool {
        let ae = self.exprs[e as usize];
        ae.has_fvar && ae.fvb > x && (ae.fvar_bloom & fvar_bit_mask(x as u64)) != 0
    }

    pub fn abstract_at_pure(&mut self, x: u32, cut: u16, e: ExprId) -> ExprId {
        let ae = self.exprs[e as usize];
        if !ae.has_fvar {
            return e;
        }
        let probe = fvar_bit_mask(x as u64);
        if (ae.fvar_bloom & probe) == 0 {
            if ae.fvb > x {
                self.fvar_bloom_shortcuts += 1;
            }
            return e;
        }
        if ae.fvb <= x {
            return e;
        }
        let mut memo = HashMap::new();
        self.abstract_at_pure_memo(x, probe, cut, e, &mut memo)
    }

    fn abstract_at_pure_memo(
        &mut self,
        x: u32,
        probe: u64,
        cut: u16,
        e: ExprId,
        memo: &mut HashMap<(u16, ExprId), ExprId>,
    ) -> ExprId {
        let ae = self.exprs[e as usize];
        if !ae.has_fvar {
            return e;
        }
        if (ae.fvar_bloom & probe) == 0 {
            if ae.fvb > x {
                self.fvar_bloom_shortcuts += 1;
            }
            return e;
        }
        if ae.fvb <= x {
            return e;
        }
        if let Some(&res) = memo.get(&(cut, e)) {
            return res;
        }
        let res = match ae.kind {
            ZoleanExprKind::Fvar(y) => {
                if y == x as u64 {
                    self.intern_expr(ZoleanExprKind::Bvar(cut as u64))
                } else {
                    e
                }
            }
            ZoleanExprKind::App(f, a) => {
                let f2 = self.abstract_at_pure_memo(x, probe, cut, f, memo);
                let a2 = self.abstract_at_pure_memo(x, probe, cut, a, memo);
                self.intern_expr(ZoleanExprKind::App(f2, a2))
            }
            ZoleanExprKind::Lam(t, b) => {
                let t2 = self.abstract_at_pure_memo(x, probe, cut, t, memo);
                let b2 = self.abstract_at_pure_memo(x, probe, cut + 1, b, memo);
                self.intern_expr(ZoleanExprKind::Lam(t2, b2))
            }
            ZoleanExprKind::ForallE(t, b) => {
                let t2 = self.abstract_at_pure_memo(x, probe, cut, t, memo);
                let b2 = self.abstract_at_pure_memo(x, probe, cut + 1, b, memo);
                self.intern_expr(ZoleanExprKind::ForallE(t2, b2))
            }
            ZoleanExprKind::LetE(t, v, b) => {
                let t2 = self.abstract_at_pure_memo(x, probe, cut, t, memo);
                let v2 = self.abstract_at_pure_memo(x, probe, cut, v, memo);
                let b2 = self.abstract_at_pure_memo(x, probe, cut + 1, b, memo);
                self.intern_expr(ZoleanExprKind::LetE(t2, v2, b2))
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                let e2 = self.abstract_at_pure_memo(x, probe, cut, expr, memo);
                self.intern_expr(ZoleanExprKind::Proj { struct_id, field_idx, expr: e2 })
            }
            _ => e,
        };
        memo.insert((cut, e), res);
        res
    }

    pub fn copy_lvl_from(&mut self, other: &DagArena, lvl: LvlId) -> LvlId {
        let mut memo = HashMap::new();
        self.copy_lvl_from_memo(other, lvl, &mut memo)
    }

    fn copy_lvl_from_memo(&mut self, other: &DagArena, lvl: LvlId, memo: &mut HashMap<LvlId, LvlId>) -> LvlId {
        if let Some(&id) = memo.get(&lvl) {
            return id;
        }
        let kind = match other.levels[lvl as usize].kind {
            ZoleanLevelKind::Zero => ZoleanLevelKind::Zero,
            ZoleanLevelKind::Succ(u) => ZoleanLevelKind::Succ(self.copy_lvl_from_memo(other, u, memo)),
            ZoleanLevelKind::Max(a, b) => ZoleanLevelKind::Max(
                self.copy_lvl_from_memo(other, a, memo),
                self.copy_lvl_from_memo(other, b, memo),
            ),
            ZoleanLevelKind::Imax(a, b) => ZoleanLevelKind::Imax(
                self.copy_lvl_from_memo(other, a, memo),
                self.copy_lvl_from_memo(other, b, memo),
            ),
            ZoleanLevelKind::Param(p) => ZoleanLevelKind::Param(p),
            ZoleanLevelKind::ListNil => ZoleanLevelKind::ListNil,
            ZoleanLevelKind::ListCons(h, t) => ZoleanLevelKind::ListCons(
                self.copy_lvl_from_memo(other, h, memo),
                self.copy_lvl_from_memo(other, t, memo),
            ),
        };
        let id = self.intern_lvl(kind);
        memo.insert(lvl, id);
        id
    }

    pub fn copy_expr_from(&mut self, other: &DagArena, expr: ExprId) -> ExprId {
        let mut lmemo = HashMap::new();
        let mut ememo = HashMap::new();
        self.copy_expr_from_memo(other, expr, &mut lmemo, &mut ememo)
    }

    fn copy_expr_from_memo(
        &mut self,
        other: &DagArena,
        expr: ExprId,
        lmemo: &mut HashMap<LvlId, LvlId>,
        ememo: &mut HashMap<ExprId, ExprId>,
    ) -> ExprId {
        if let Some(&id) = ememo.get(&expr) {
            return id;
        }
        // Short-circuit via lazy 48B `OpaqueSubterm` handle when registered!
        let ae = other.exprs[expr as usize];
        if !ae.has_fvar && !ae.has_lparam && ae.bvar_range == 0 && !ae.is_ctor_nf {
            if let Some(&(env_idx, _)) = self.opaque_by_hash256.get(&ae.hash256) {
                let id = self.intern_expr(ZoleanExprKind::OpaqueSubterm {
                    has_fvar: false,
                    has_lparam: false,
                    is_ctor_nf: false,
                    bvar_range: 0,
                    fvb: 0,
                    expr_hash: ae.hash256,
                    env_idx,
                });
                ememo.insert(expr, id);
                return id;
            }
        }
        let kind = match ae.kind {
            ZoleanExprKind::Bvar(i) => ZoleanExprKind::Bvar(i),
            ZoleanExprKind::Fvar(x) => ZoleanExprKind::Fvar(x),
            ZoleanExprKind::Sort(u) => ZoleanExprKind::Sort(self.copy_lvl_from_memo(other, u, lmemo)),
            ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, ctor_env_idx } => {
                ZoleanExprKind::Const {
                    const_id,
                    ulst: self.copy_lvl_from_memo(other, ulst, lmemo),
                    is_ctor_nf,
                    ctor_env_idx,
                }
            }
            ZoleanExprKind::App(f, a) => ZoleanExprKind::App(
                self.copy_expr_from_memo(other, f, lmemo, ememo),
                self.copy_expr_from_memo(other, a, lmemo, ememo),
            ),
            ZoleanExprKind::Lam(t, b) => ZoleanExprKind::Lam(
                self.copy_expr_from_memo(other, t, lmemo, ememo),
                self.copy_expr_from_memo(other, b, lmemo, ememo),
            ),
            ZoleanExprKind::ForallE(t, b) => ZoleanExprKind::ForallE(
                self.copy_expr_from_memo(other, t, lmemo, ememo),
                self.copy_expr_from_memo(other, b, lmemo, ememo),
            ),
            ZoleanExprKind::LetE(t, v, b) => ZoleanExprKind::LetE(
                self.copy_expr_from_memo(other, t, lmemo, ememo),
                self.copy_expr_from_memo(other, v, lmemo, ememo),
                self.copy_expr_from_memo(other, b, lmemo, ememo),
            ),
            ZoleanExprKind::LitNat(n) => ZoleanExprKind::LitNat(n),
            ZoleanExprKind::Proj { struct_id, field_idx, expr: x } => ZoleanExprKind::Proj {
                struct_id,
                field_idx,
                expr: self.copy_expr_from_memo(other, x, lmemo, ememo),
            },
            ZoleanExprKind::OpaqueSubterm {
                has_fvar,
                has_lparam,
                is_ctor_nf,
                bvar_range,
                fvb,
                expr_hash,
                env_idx,
            } => ZoleanExprKind::OpaqueSubterm {
                has_fvar,
                has_lparam,
                is_ctor_nf,
                bvar_range,
                fvb,
                expr_hash,
                env_idx,
            },
        };
        let id = self.intern_expr(kind);
        ememo.insert(expr, id);
        id
    }
}

impl Default for DagArena {
    fn default() -> Self {
        Self::new()
    }
}

// ------------------------------------------------------------------------------------------------
// 3. Holographic Ambient Environment (`HolographicExportEnv`) & Standard Axiom Whitelist
// ------------------------------------------------------------------------------------------------

/// Policy controlling which `#AX` declarations may enter [`HolographicExportEnv`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AxiomPolicy {
    /// Strict Lean 4 standard axiom whitelist: ONLY `propext`, `Classical.choice`, and `Quot.sound`
    /// (with structural type verification against [`StdAxiomKind`]); `sorryAx` and all custom `#AX`
    /// declarations are unconditionally rejected.
    StdOnly,
    /// The three standard axioms as under [`AxiomPolicy::StdOnly`], and every other `#AX` of the
    /// file by its stated type: a typing leaf that nothing unfolds, exactly as an earlier theorem
    /// enters the environment. `sorryAx` is still refused. The environment root then commits to
    /// those axioms, so they are public assumptions of every certificate checked against it; a
    /// receiver that builds its root this way has accepted them.
    Declared,
}

#[derive(Clone, Debug)]
struct CompiledRecRule {
    ctor_id: u64,
    num_fields: u16,
    rhs: ExprId,
}

#[derive(Clone, Debug)]
struct CompiledRecInfo {
    num_params: u16,
    num_indices: u16,
    num_motives: u16,
    num_minors: u16,
    is_k: bool,
    rules: Vec<CompiledRecRule>,
    /// Override `n_keep_pre` when different from `n_params + n_motives + n_minors` (e.g. `Quot.lift`).
    keep_pre_override: Option<u16>,
    /// Override `n_before_major` when different from `n_params + n_motives + n_minors + n_indices`.
    before_major_override: Option<u16>,
}

impl CompiledRecInfo {
    fn n_before_major(&self) -> u16 {
        self.before_major_override
            .unwrap_or(self.num_params + self.num_motives + self.num_minors + self.num_indices)
    }

    fn n_keep_pre(&self) -> u16 {
        self.keep_pre_override
            .unwrap_or(self.num_params + self.num_motives + self.num_minors)
    }
}

#[derive(Clone, Debug)]
struct CompiledIndInfo {
    num_params: u16,
    num_indices: u16,
    ctors: Vec<u64>,
    is_rec: bool,
    rec_id: Option<u64>,
}

#[derive(Clone, Debug)]
struct CompiledCtorInfo {
    num_fields: u16,
}

#[derive(Clone, Debug)]
enum CompiledDeclKind {
    StdAxiom(StdAxiomKind),
    Def { val: ExprId, hint: ReducibilityHint },
    Thm,
    Opaque,
    Inductive(CompiledIndInfo),
    Ctor(CompiledCtorInfo),
    Recursor(CompiledRecInfo),
    QuotType,
    QuotCtor,
    QuotLift(CompiledRecInfo),
    QuotInd,
}

#[derive(Clone, Debug)]
struct CompiledDecl {
    name: String,
    const_id: u64,
    num_lparams: u8,
    ty: ExprId,
    kind: CompiledDeclKind,
}

#[derive(Clone, Copy, Debug)]
struct EnvTypingRef {
    env_idx: usize,
    decl_kind: ZoleanDeclKind,
    raw_hash: [u64; 4],
    inst_ty: ExprId,
}

#[derive(Clone, Copy, Debug)]
struct EnvDeltaRef {
    env_idx: usize,
    raw_hash: [u64; 4],
    inst_val: ExprId,
}

#[derive(Clone, Copy, Debug)]
struct EnvRecRuleRef {
    env_idx: usize,
    raw_rhs_hash: [u64; 4],
    inst_rhs: ExprId,
    n_before_major: u16,
    n_ctor_args: u16,
    n_keep_pre: u16,
    n_drop_params: u16,
}

/// Holographic 48-byte `EnvRoot` environment compiled from an ambient prefix of a Lean 4 `.export`
/// file. Un-cited ambient declarations cost 0 circuit rows in downstream `.zolean` proofs.
#[derive(Clone, Debug)]
pub struct HolographicExportEnv {
    pub arena: DagArena,
    pub holo: HolographicEnv,
    name_to_const_id: HashMap<String, u64>,
    const_id_to_name: HashMap<u64, String>,
    decls: HashMap<u64, CompiledDecl>,
    typing_table: HashMap<(u64, Vec<u64>), EnvTypingRef>,
    delta_table: HashMap<(u64, Vec<u64>), EnvDeltaRef>,
    rec_rule_table: HashMap<(u64, Vec<u64>, u64), EnvRecRuleRef>,
    nat_config: Option<(usize, [u64; 5])>,
    opaque_entries: HashMap<[u64; 4], usize>,
}

/// Options for constructing a [`HolographicExportEnv`].
#[derive(Clone, Debug)]
pub struct ExportEnvConfig {
    pub policy: AxiomPolicy,
    /// Stop admitting declarations into the ambient `EnvRoot` strictly before the named declaration
    /// (so that declaration and later ones can be proved incrementally against `env_root_0`).
    pub stop_before: Option<String>,
    /// Optional closed opaque subterm hashes (`entryKind = 4`) to commit in `EnvRoot`.
    pub opaque_subterms: Vec<[u64; 4]>,
    /// Extra closed level tuples to pre-populate for named polymorphic constants.
    pub extra_level_insts: Vec<(String, Vec<u64>)>,
    /// `#DEF`/`#THM` declarations that will be checked AGAINST this environment at the given
    /// closed universe levels. A target is not admitted. Its type and value, instantiated at
    /// those levels and with projections desugared as the derivation compiler does, only seed
    /// the closed instantiations of earlier constants the environment commits, so the check of
    /// a universe-polymorphic target finds every instance its body uses.
    pub check_targets: Vec<(String, Vec<u64>)>,
}

impl Default for ExportEnvConfig {
    fn default() -> Self {
        Self {
            policy: AxiomPolicy::StdOnly,
            stop_before: None,
            opaque_subterms: Vec::new(),
            extra_level_insts: Vec::new(),
            check_targets: Vec::new(),
        }
    }
}

impl HolographicExportEnv {
    /// Next fresh non-colliding constant ID `>= CUSTOM_IND_CONST_ID_BASE` above every declaration
    /// already present in this environment (enabling multi-block custom inductive composition).
    pub fn next_custom_const_id(&self) -> u64 {
        self.decls
            .keys()
            .chain(self.const_id_to_name.keys())
            .copied()
            .max()
            .map_or(CUSTOM_IND_CONST_ID_BASE, |m| {
                m.saturating_add(1).max(CUSTOM_IND_CONST_ID_BASE)
            })
    }

    /// Compile all declarations of a **trusted** Lean 4 kernel `.export` artifact into a
    /// [`HolographicExportEnv`] under [`AxiomPolicy::StdOnly`].
    ///
    /// **Trust boundary:** [`AxiomPolicy::StdOnly`] structurally validates explicit `#AX`
    /// declarations (`propext`, `Classical.choice`, `Quot.sound`) and refuses `sorryAx`. Everything else is taken as
    /// written: no body is checked against its type, no recursor against its inductive type, and a constant named `Nat.add` or
    /// `Nat.mul` is taken to compute on literals (`R_14`). So the root is worth what the kernel that checked the file is worth. The
    /// roots that receivers pin are not made here but by Lean ([`crate::zolean_statement`]); this is a prover's environment.
    pub fn from_trusted_lean_export(file: &LeanExportFile) -> Result<Self, ZoleanError> {
        Self::from_trusted_lean_export_with_config(file, ExportEnvConfig::default())
    }

    /// Compile the ambient prefix of a **trusted** Lean 4 `.export` strictly before `stop_before`
    /// into a [`HolographicExportEnv`] (`env_root_0`), scanning the whole file's `#EC` calls so
    /// all closed universe instantiations used by target theorems are Merkle-committed.
    pub fn from_trusted_lean_export_prefix(
        file: &LeanExportFile,
        stop_before: Option<&str>,
    ) -> Result<Self, ZoleanError> {
        Self::from_trusted_lean_export_with_config(
            file,
            ExportEnvConfig {
                stop_before: stop_before.map(str::to_owned),
                ..ExportEnvConfig::default()
            },
        )
    }

    /// Build the trusted ambient prefix strictly before `decl_name` (seeded for checking
    /// `decl_name` at closed levels `lvl_args`). No certificate against this root can cite
    /// `decl_name`, because it has no entry here.
    pub fn from_trusted_lean_export_prefix_for_target(
        file: &LeanExportFile,
        decl_name: &str,
        lvl_args: &[u64],
    ) -> Result<Self, ZoleanError> {
        Self::from_trusted_lean_export_prefix_for_target_with_policy(
            file,
            decl_name,
            lvl_args,
            AxiomPolicy::StdOnly,
        )
    }

    /// [`Self::from_trusted_lean_export_prefix_for_target`] under a stated [`AxiomPolicy`].
    pub fn from_trusted_lean_export_prefix_for_target_with_policy(
        file: &LeanExportFile,
        decl_name: &str,
        lvl_args: &[u64],
        policy: AxiomPolicy,
    ) -> Result<Self, ZoleanError> {
        Self::from_trusted_lean_export_with_config(
            file,
            ExportEnvConfig {
                policy,
                stop_before: Some(decl_name.to_owned()),
                check_targets: vec![(decl_name.to_owned(), lvl_args.to_vec())],
                ..ExportEnvConfig::default()
            },
        )
    }

    pub fn from_trusted_lean_export_with_config(
        file: &LeanExportFile,
        cfg: ExportEnvConfig,
    ) -> Result<Self, ZoleanError> {
        let mut arena = DagArena::new();
        let mut name_to_const_id: HashMap<String, u64> = HashMap::new();
        let mut const_id_to_name: HashMap<u64, String> = HashMap::new();
        let mut next_const_id = 1u64;

        let mut get_or_assign_id = |name: &str| -> u64 {
            if let Some(&id) = name_to_const_id.get(name) {
                return id;
            }
            let id = next_const_id;
            next_const_id += 1;
            name_to_const_id.insert(name.to_owned(), id);
            const_id_to_name.insert(id, name.to_owned());
            id
        };

        // Determine prefix slice.
        let prefix_len = match &cfg.stop_before {
            None => file.decls.len(),
            Some(stop_name) => file.decl_index(stop_name).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!("stop_before declaration '{stop_name}' not found"))
            })?,
        };

        // Pre-assign stable const IDs for all names in the ambient prefix (including mutual/ctor/rec refs).
        for decl in &file.decls[..prefix_len] {
            match decl {
                ExportDecl::QuotBundle => {
                    for qn in ["Quot", "Quot.mk", "Quot.lift", "Quot.ind"] {
                        get_or_assign_id(qn);
                    }
                }
                _ => {
                    if let Some(nid) = decl.name() {
                        let s = file.name_str(nid)?;
                        get_or_assign_id(s);
                    }
                    if let ExportDecl::Inductive { all, ctors, .. } = decl {
                        for &a in all {
                            get_or_assign_id(file.name_str(a)?);
                        }
                        for &c in ctors {
                            get_or_assign_id(file.name_str(c)?);
                        }
                    }
                    if let ExportDecl::Recursor { all, .. } = decl {
                        for &a in all {
                            get_or_assign_id(file.name_str(a)?);
                        }
                    }
                }
            }
        }

        // First pass: lower every declaration's type (and raw value / rec rules) into `arena`.
        let mut decls: HashMap<u64, CompiledDecl> = HashMap::new();
        let mut decl_order: Vec<u64> = Vec::new();
        let mut pending_defs: Vec<u64> = Vec::new();

        for decl in &file.decls[..prefix_len] {
            match decl {
                ExportDecl::QuotBundle => {
                    Self::admit_quot_bundle(
                        &mut arena,
                        &name_to_const_id,
                        &mut decls,
                        &mut decl_order,
                    )?;
                }
                ExportDecl::Axiom { name, ty, lparams } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    let declared = cfg.policy == AxiomPolicy::Declared
                        && !matches!(s, "sorryAx" | "propext" | "Classical.choice" | "Quot.sound");
                    let kind = if declared {
                        CompiledDeclKind::Thm
                    } else {
                        CompiledDeclKind::StdAxiom(Self::validate_std_axiom(
                            s,
                            lparams.len(),
                            ty_e,
                            &arena,
                            &name_to_const_id,
                            cfg.policy,
                        )?)
                    };
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Def { name, ty, val, hint, lparams } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    let val_e = lower_export_expr(file, *val, lparams, &name_to_const_id, &mut arena)?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Def { val: val_e, hint: *hint },
                        },
                    );
                    decl_order.push(const_id);
                    pending_defs.push(const_id);
                }
                ExportDecl::Thm { name, ty, lparams, .. } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Thm,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Opaque { name, ty, lparams, .. } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Opaque,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::QuotPrim { name, ty, lparams } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    let kind = match s {
                        "Quot" => CompiledDeclKind::QuotType,
                        "Quot.mk" => CompiledDeclKind::QuotCtor,
                        "Quot.lift" => {
                            let rhs = build_quot_lift_rhs(&mut arena);
                            let ctor_id = name_to_const_id.get("Quot.mk").copied().unwrap_or(0);
                            CompiledDeclKind::QuotLift(CompiledRecInfo {
                                num_params: 2,
                                num_indices: 0,
                                num_motives: 1,
                                num_minors: 1,
                                is_k: false,
                                rules: vec![CompiledRecRule { ctor_id, num_fields: 1, rhs }],
                                keep_pre_override: Some(4),
                                before_major_override: Some(5),
                            })
                        }
                        "Quot.ind" => CompiledDeclKind::QuotInd,
                        _ => {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "unknown #QUOT primitive '{s}'"
                            )));
                        }
                    };
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Inductive {
                    name,
                    ty,
                    num_params,
                    num_indices,
                    ctors,
                    is_rec,
                    lparams,
                    ..
                } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    let mut ctor_ids = Vec::with_capacity(ctors.len());
                    for &c in ctors {
                        ctor_ids.push(name_to_const_id[file.name_str(c)?]);
                    }
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Inductive(CompiledIndInfo {
                                num_params: *num_params,
                                num_indices: *num_indices,
                                ctors: ctor_ids,
                                is_rec: *is_rec,
                                rec_id: None,
                            }),
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Ctor { name, ty, num_fields, lparams, .. } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Ctor(CompiledCtorInfo {
                                num_fields: *num_fields,
                            }),
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Recursor {
                    name,
                    ty,
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    is_k,
                    lparams,
                } => {
                    let s = file.name_str(*name)?;
                    let const_id = name_to_const_id[s];
                    let ty_e = lower_export_expr(file, *ty, lparams, &name_to_const_id, &mut arena)?;
                    let mut crules = Vec::with_capacity(rules.len());
                    for &rr_id in rules {
                        let rr = file.rec_rules.get(&rr_id).ok_or_else(|| {
                            ZoleanError::InvalidWitness(format!("missing #RR {rr_id} for {s}"))
                        })?;
                        let ctor_name = file.name_str(rr.ctor)?;
                        let ctor_id = *name_to_const_id.get(ctor_name).ok_or_else(|| {
                            ZoleanError::InvalidWitness(format!("missing ctor {ctor_name} for {s}"))
                        })?;
                        let rhs_e = lower_export_expr(file, rr.rhs, lparams, &name_to_const_id, &mut arena)?;
                        crules.push(CompiledRecRule {
                            ctor_id,
                            num_fields: rr.num_fields,
                            rhs: rhs_e,
                        });
                    }
                    // Link back to the inductive's `rec_id`.
                    if let Some(&ind_nid) = all.first() {
                        let ind_id = name_to_const_id[file.name_str(ind_nid)?];
                        if let Some(ind_d) = decls.get_mut(&ind_id) {
                            if let CompiledDeclKind::Inductive(ref mut ii) = ind_d.kind {
                                ii.rec_id = Some(const_id);
                            }
                        }
                    }
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Recursor(CompiledRecInfo {
                                num_params: *num_params,
                                num_indices: *num_indices,
                                num_motives: *num_motives,
                                num_minors: *num_minors,
                                is_k: *is_k,
                                rules: crules,
                                keep_pre_override: None,
                                before_major_override: None,
                            }),
                        },
                    );
                    decl_order.push(const_id);
                }
            }
        }

        // Fix up `Quot.lift`'s `ctor_id` if `Quot.mk` appeared after `Quot.lift` in the `.export` file!
        if let (Some(&ql_id), Some(&qm_id)) =
            (name_to_const_id.get("Quot.lift"), name_to_const_id.get("Quot.mk"))
        {
            if let Some(ql) = decls.get_mut(&ql_id) {
                if let CompiledDeclKind::QuotLift(ref mut ri) = ql.kind {
                    for r in &mut ri.rules {
                        r.ctor_id = qm_id;
                    }
                }
            }
        }

        // Second pass: desugar structure projections (`#EJ`) inside `#DEF` bodies to `S.rec`
        // applications so every ambient `#DEF` unfolds soundly inside `zklean_semvm.sembook`.
        for def_cid in pending_defs {
            let val = match decls[&def_cid].kind {
                CompiledDeclKind::Def { val, .. } => val,
                _ => continue,
            };
            if expr_contains_proj(&arena, val) {
                let desugared = desugar_projs_in_expr(&mut arena, &decls, val)?;
                if let Some(d) = decls.get_mut(&def_cid) {
                    if let CompiledDeclKind::Def { ref mut val, .. } = d.kind {
                        *val = desugared;
                    }
                }
            }
        }
        desugar_projs_in_decl_types(&mut arena, &mut decls, &decl_order);

        // Third pass: collect all closed universe-level instantiations `(const_id, [u_0, ...])`
        // to commit in `HolographicEnv`:
        // 1. Monomorphic constants always get `[]`.
        // 2. Polymorphic constants get:
        //    - Every closed instantiation appearing anywhere in `file.exprs`;
        //    - A compact default closed universe grid (`{0, 1, 2}` for 1 param, `{0, 1}` for 2-3 params)
        //      so external/incremental theorems can cite them against the SAME fixed `env_root_0`;
        //    - Any caller-supplied `cfg.extra_level_insts`;
        //    - Closure over any closed instantiations arising inside instantiated `#DEF` / `#REC` bodies!
        let mut inst_sets: HashMap<u64, BTreeSet<Vec<u64>>> = HashMap::new();
        for &cid in &decl_order {
            let k = decls[&cid].num_lparams as usize;
            let set = inst_sets.entry(cid).or_default();
            match k {
                0 => {
                    set.insert(Vec::new());
                }
                1 => {
                    for u in 0..=2u64 {
                        set.insert(vec![u]);
                    }
                }
                2 => {
                    for u in 0..=2u64 {
                        for v in 0..=2u64 {
                            set.insert(vec![u, v]);
                        }
                    }
                }
                3 => {
                    for u in 0..=1u64 {
                        for v in 0..=1u64 {
                            for w in 0..=1u64 {
                                set.insert(vec![u, v, w]);
                            }
                        }
                    }
                }
                _ => {
                    set.insert(vec![0; k]);
                    set.insert(vec![1; k]);
                }
            }
        }
        // Scan all `#EC` nodes in `file` for closed universe instantiations.
        let mut closed_levels = HashMap::new();
        for ex in file.exprs.values() {
            if let ExportExpr::Const(nid, lvls) = ex {
                if let Ok(sname) = file.name_str(*nid) {
                    if let Some(&cid) = name_to_const_id.get(sname) {
                        if let Some(vals) = eval_export_lvls_closed(file, lvls, &mut closed_levels) {
                            if vals.len() == decls[&cid].num_lparams as usize {
                                inst_sets.entry(cid).or_default().insert(vals);
                            }
                        }
                    }
                }
            }
        }
        for (sname, vals) in &cfg.extra_level_insts {
            if let Some(&cid) = name_to_const_id.get(sname) {
                if vals.len() == decls[&cid].num_lparams as usize {
                    inst_sets.entry(cid).or_default().insert(vals.clone());
                }
            }
        }

        // Check targets: seed with the instantiations their own type and value use.
        for (tname, tvals) in &cfg.check_targets {
            let (ty_id, val_id, lparams) = match file.find_decl(tname) {
                Some(ExportDecl::Thm { ty, val, lparams, .. })
                | Some(ExportDecl::Def { ty, val, lparams, .. }) => (*ty, *val, lparams.as_slice()),
                _ => {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "check target '{tname}' is not a #THM or #DEF of the .export"
                    )));
                }
            };
            if lparams.len() != tvals.len() {
                return Err(ZoleanError::InvalidWitness(format!(
                    "check target '{tname}' expects {} level args, got {}",
                    lparams.len(),
                    tvals.len()
                )));
            }
            let subst: Vec<LvlId> = tvals.iter().map(|&v| arena.intern_lvl_nat(v)).collect();
            for id in [ty_id, val_id] {
                let raw = lower_export_expr(file, id, lparams, &name_to_const_id, &mut arena)?;
                let inst_e = arena.inst_levels_expr(raw, &subst);
                let clean = if expr_contains_proj(&arena, inst_e) {
                    desugar_projs_in_expr(&mut arena, &decls, inst_e)?
                } else {
                    inst_e
                };
                let mut found = Vec::new();
                collect_closed_const_insts(&arena, clean, &mut found, &mut HashSet::new());
                for (fcid, fvals) in found {
                    if decls.get(&fcid).is_some_and(|fd| fvals.len() == fd.num_lparams as usize) {
                        inst_sets.entry(fcid).or_default().insert(fvals);
                    }
                }
            }
        }

        // Fixed-point closure: instantiating a polymorphic `#DEF` or `#REC` may introduce new closed
        // instantiations of constants (e.g., `OfNat.ofNat.{0}` -> `OfNat.rec.{1, 0}`!).
        let mut worklist: Vec<(u64, Vec<u64>)> = Vec::new();
        for (&cid, set) in &inst_sets {
            for us in set {
                worklist.push((cid, us.clone()));
            }
        }
        let mut seen_work: HashSet<(u64, Vec<u64>)> = worklist.iter().cloned().collect();
        while let Some((cid, us_vals)) = worklist.pop() {
            let subst: Vec<LvlId> = us_vals.iter().map(|&v| arena.intern_lvl_nat(v)).collect();
            let mut roots = vec![decls[&cid].ty];
            match &decls[&cid].kind {
                CompiledDeclKind::Def { val, .. } => roots.push(*val),
                CompiledDeclKind::Recursor(ri) | CompiledDeclKind::QuotLift(ri) => {
                    for r in &ri.rules {
                        roots.push(r.rhs);
                    }
                }
                _ => {}
            }
            for root in roots {
                let inst_e = arena.inst_levels_expr(root, &subst);
                let mut found = Vec::new();
                collect_closed_const_insts(&arena, inst_e, &mut found, &mut HashSet::new());
                for (fcid, fvals) in found {
                    if let Some(fd) = decls.get(&fcid) {
                        if fvals.len() == fd.num_lparams as usize && seen_work.insert((fcid, fvals.clone())) {
                            inst_sets.entry(fcid).or_default().insert(fvals.clone());
                            worklist.push((fcid, fvals));
                        }
                    }
                }
            }
        }

        // Fourth pass: emit `ZoleanEnvEntry` leaves and build `HolographicEnv`.
        let mut entries: Vec<ZoleanEnvEntry> = Vec::new();
        let mut typing_table: HashMap<(u64, Vec<u64>), EnvTypingRef> = HashMap::new();
        let mut delta_table: HashMap<(u64, Vec<u64>), EnvDeltaRef> = HashMap::new();
        let mut rec_rule_table: HashMap<(u64, Vec<u64>, u64), EnvRecRuleRef> = HashMap::new();
        let mut opaque_entries: HashMap<[u64; 4], usize> = HashMap::new();

        for &eh in &cfg.opaque_subterms {
            let ei = entries.len();
            entries.push(ZoleanEnvEntry::OpaqueSubterm {
                summary_lo32: 10,
                expr_hash: eh,
            });
            opaque_entries.insert(eh, ei);
            arena.register_opaque_subterm(eh, ei, None);
        }

        let nat_config = if let (Some(&nat_id), Some(&zero_id), Some(&succ_id)) = (
            name_to_const_id.get("Nat"),
            name_to_const_id.get("Nat.zero"),
            name_to_const_id.get("Nat.succ"),
        ) {
            let add_id = name_to_const_id.get("Nat.add").copied().unwrap_or(0xFFFF_FFF1);
            let mul_id = name_to_const_id.get("Nat.mul").copied().unwrap_or(0xFFFF_FFF2);
            let ei = entries.len();
            entries.push(ZoleanEnvEntry::NatConfig {
                nat_id,
                zero_id,
                succ_id,
                add_id,
                mul_id,
            });
            Some((ei, [nat_id, zero_id, succ_id, add_id, mul_id]))
        } else {
            None
        };

        for &cid in &decl_order {
            let decl = decls[&cid].clone();
            let decl_kind = match decl.kind {
                CompiledDeclKind::StdAxiom(_) => ZoleanDeclKind::StdAxiom,
                CompiledDeclKind::Def { .. } => ZoleanDeclKind::Defn,
                CompiledDeclKind::Thm | CompiledDeclKind::Opaque | CompiledDeclKind::QuotInd => {
                    ZoleanDeclKind::Axiom
                }
                CompiledDeclKind::Inductive(_) | CompiledDeclKind::QuotType => {
                    ZoleanDeclKind::Inductive
                }
                CompiledDeclKind::Ctor(_) | CompiledDeclKind::QuotCtor => ZoleanDeclKind::Ctor,
                CompiledDeclKind::Recursor(_) | CompiledDeclKind::QuotLift(_) => {
                    ZoleanDeclKind::Rec
                }
            };
            let insts: Vec<Vec<u64>> = inst_sets.get(&cid).map(|s| s.iter().cloned().collect()).unwrap_or_default();
            for us_vals in insts {
                let lvls: Vec<LvlId> = us_vals.iter().map(|&v| arena.intern_lvl_nat(v)).collect();
                let ulst = arena.intern_ulst(&lvls);
                let ulst_hash = arena.levels[ulst as usize].hash256;
                let num_us = lvls.len() as u8;

                // 1. DeclTyping
                let inst_ty = arena.inst_levels_expr(decl.ty, &lvls);
                let ty_h = arena.exprs[inst_ty as usize].hash256;
                let raw_ty_hash = if num_us == 0 {
                    ty_h
                } else {
                    ts12([
                        ulst_hash[0],
                        ulst_hash[1],
                        ulst_hash[2],
                        ulst_hash[3],
                        ty_h[0],
                        ty_h[1],
                        ty_h[2],
                        ty_h[3],
                    ])
                };
                let ei_ty = entries.len();
                entries.push(ZoleanEnvEntry::DeclTyping {
                    const_id: cid,
                    num_us,
                    decl_kind,
                    raw_hash: raw_ty_hash,
                });
                typing_table.insert(
                    (cid, us_vals.clone()),
                    EnvTypingRef {
                        env_idx: ei_ty,
                        decl_kind,
                        raw_hash: raw_ty_hash,
                        inst_ty,
                    },
                );

                // 2. DeclDelta (for `#DEF`)
                if let CompiledDeclKind::Def { val, .. } = decl.kind {
                    let inst_val = arena.inst_levels_expr(val, &lvls);
                    let val_h = arena.exprs[inst_val as usize].hash256;
                    let raw_val_hash = if num_us == 0 {
                        val_h
                    } else {
                        ts12([
                            ulst_hash[0],
                            ulst_hash[1],
                            ulst_hash[2],
                            ulst_hash[3],
                            val_h[0],
                            val_h[1],
                            val_h[2],
                            val_h[3],
                        ])
                    };
                    let ei_d = entries.len();
                    entries.push(ZoleanEnvEntry::DeclDelta {
                        const_id: cid,
                        num_us,
                        raw_hash: raw_val_hash,
                    });
                    delta_table.insert(
                        (cid, us_vals.clone()),
                        EnvDeltaRef {
                            env_idx: ei_d,
                            raw_hash: raw_val_hash,
                            inst_val,
                        },
                    );
                }

                // 3. RecRuleSchema (for `#REC` and `Quot.lift`)
                if let CompiledDeclKind::Recursor(ref ri) | CompiledDeclKind::QuotLift(ref ri) =
                    decl.kind
                {
                    let n_before_major = ri.n_before_major();
                    let n_keep_pre = ri.n_keep_pre();
                    let n_drop_params = ri.num_params;
                    for rule in &ri.rules {
                        let inst_rhs = arena.inst_levels_expr(rule.rhs, &lvls);
                        let rhs_h = arena.exprs[inst_rhs as usize].hash256;
                        let raw_rhs_hash = if num_us == 0 {
                            rhs_h
                        } else {
                            ts12([
                                ulst_hash[0],
                                ulst_hash[1],
                                ulst_hash[2],
                                ulst_hash[3],
                                rhs_h[0],
                                rhs_h[1],
                                rhs_h[2],
                                rhs_h[3],
                            ])
                        };
                        let n_ctor_args = ri.num_params + rule.num_fields;
                        let ei_r = entries.len();
                        entries.push(ZoleanEnvEntry::RecRuleSchema {
                            rec_id: cid,
                            ctor_id: rule.ctor_id,
                            num_us,
                            n_before_major,
                            n_ctor_args,
                            n_keep_pre,
                            n_drop_params,
                            raw_rhs_hash,
                        });
                        rec_rule_table.insert(
                            (cid, us_vals.clone(), rule.ctor_id),
                            EnvRecRuleRef {
                                env_idx: ei_r,
                                raw_rhs_hash,
                                inst_rhs,
                                n_before_major,
                                n_ctor_args,
                                n_keep_pre,
                                n_drop_params,
                            },
                        );
                    }
                }
            }
        }

        let holo = HolographicEnv::build(entries);
        Ok(Self {
            arena,
            holo,
            name_to_const_id,
            const_id_to_name,
            decls,
            typing_table,
            delta_table,
            rec_rule_table,
            nat_config,
            opaque_entries,
        })
    }

    /// Build a prover-side [`HolographicExportEnv`] bound to the exact 48-byte `env_root` and
    /// Merkle leaf indices of a receiver-pinned `ZLFACE` [`HolographicEnv`] (`face_env`) and its
    /// `ZLNAMES` symbol mapping (`zlnames`), reading declaration ASTs from `file`.
    ///
    /// Declarations in `file` whose names are NOT in `zlnames` (private proof helpers and target
    /// statements) stay outside `face_env` and can be proved as closed or sharded theorems
    /// ([`ZoleanDerivationCompiler::compile_sharded_theorem`]) directly against `face_env.env_root`.
    #[cfg(feature = "full")]
    pub fn from_zlface_and_export(
        face_env: &HolographicEnv,
        zlnames: &str,
        file: &LeanExportFile,
    ) -> Result<Self, ZoleanError> {
        let parsed_names = crate::vk_refine::zlnames(zlnames)
            .map_err(|e| ZoleanError::InvalidWitness(format!("malformed ZLNAMES: {e}")))?;
        let mut name_to_const_id: HashMap<String, u64> = HashMap::with_capacity(parsed_names.len());
        let mut const_id_to_name: HashMap<u64, String> = HashMap::with_capacity(parsed_names.len());
        for (name, id) in parsed_names {
            name_to_const_id.insert(name.to_owned(), id);
            const_id_to_name.insert(id, name.to_owned());
        }

        let nat_config = face_env.entries.stored().find_map(|(idx, entry)| match *entry {
            ZoleanEnvEntry::NatConfig { nat_id, zero_id, succ_id, add_id, mul_id } => {
                Some((idx, [nat_id, zero_id, succ_id, add_id, mul_id]))
            }
            _ => None,
        });
        let unary_nat_lits = nat_config.is_none();

        let mut arena = DagArena::new();
        let mut opaque_entries: HashMap<[u64; 4], usize> = HashMap::new();
        for (idx, entry) in face_env.entries.stored() {
            if let ZoleanEnvEntry::OpaqueSubterm { expr_hash, .. } = *entry {
                opaque_entries.insert(expr_hash, idx);
                arena.register_opaque_subterm(expr_hash, idx, None);
            }
        }

        let mut decls: HashMap<u64, CompiledDecl> = HashMap::new();
        let mut decl_order: Vec<u64> = Vec::new();
        let mut pending_defs: Vec<u64> = Vec::new();

        for decl in &file.decls {
            let Some(nid) = decl.name() else { continue };
            let s = file.name_str(nid)?;
            let Some(&const_id) = name_to_const_id.get(s) else {
                continue;
            };
            match decl {
                ExportDecl::Axiom { ty, lparams, .. } => {
                    if s == "sorryAx" {
                        return Err(ZoleanError::SorryAxiomRefused);
                    }
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    let kind = match s {
                        "propext" | "Classical.choice" | "Quot.sound" => {
                            CompiledDeclKind::StdAxiom(Self::validate_std_axiom(
                                s,
                                lparams.len(),
                                ty_e,
                                &arena,
                                &name_to_const_id,
                                AxiomPolicy::Declared,
                            )?)
                        }
                        _ => CompiledDeclKind::Thm,
                    };
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Def { ty, val, hint, lparams, .. } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    let val_e = lower_export_expr_with_mode(
                        file,
                        *val,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Def { val: val_e, hint: *hint },
                        },
                    );
                    decl_order.push(const_id);
                    pending_defs.push(const_id);
                }
                ExportDecl::Thm { ty, lparams, .. } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Thm,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Opaque { ty, lparams, .. } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Opaque,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Inductive {
                    ty,
                    num_params,
                    num_indices,
                    ctors,
                    is_rec,
                    lparams,
                    ..
                } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    let mut ctor_ids = Vec::with_capacity(ctors.len());
                    for &c in ctors {
                        let cn = file.name_str(c)?;
                        let cid = *name_to_const_id.get(cn).ok_or_else(|| {
                            ZoleanError::InvalidWitness(format!("ctor '{cn}' missing from ZLNAMES"))
                        })?;
                        ctor_ids.push(cid);
                    }
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Inductive(CompiledIndInfo {
                                num_params: *num_params,
                                num_indices: *num_indices,
                                ctors: ctor_ids,
                                is_rec: *is_rec,
                                rec_id: None,
                            }),
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Ctor { ty, num_fields, lparams, .. } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Ctor(CompiledCtorInfo {
                                num_fields: *num_fields,
                            }),
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::Recursor {
                    ty,
                    all,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                    rules,
                    is_k,
                    lparams,
                    ..
                } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    let mut crules = Vec::with_capacity(rules.len());
                    for &rr_id in rules {
                        let rr = file.rec_rules.get(&rr_id).ok_or_else(|| {
                            ZoleanError::InvalidWitness(format!("missing #RR {rr_id} for {s}"))
                        })?;
                        let ctor_name = file.name_str(rr.ctor)?;
                        let ctor_id = *name_to_const_id.get(ctor_name).ok_or_else(|| {
                            ZoleanError::InvalidWitness(format!("missing ctor {ctor_name} for {s}"))
                        })?;
                        let rhs_e = lower_export_expr_with_mode(
                            file,
                            rr.rhs,
                            lparams,
                            &name_to_const_id,
                            &mut arena,
                            unary_nat_lits,
                        )?;
                        crules.push(CompiledRecRule {
                            ctor_id,
                            num_fields: rr.num_fields,
                            rhs: rhs_e,
                        });
                    }
                    if let Some(&ind_nid) = all.first() {
                        let ind_name = file.name_str(ind_nid)?;
                        if let Some(&ind_id) = name_to_const_id.get(ind_name) {
                            if let Some(ind_d) = decls.get_mut(&ind_id) {
                                if let CompiledDeclKind::Inductive(ref mut ii) = ind_d.kind {
                                    ii.rec_id = Some(const_id);
                                }
                            }
                        }
                    }
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind: CompiledDeclKind::Recursor(CompiledRecInfo {
                                num_params: *num_params,
                                num_indices: *num_indices,
                                num_motives: *num_motives,
                                num_minors: *num_minors,
                                is_k: *is_k,
                                rules: crules,
                                keep_pre_override: None,
                                before_major_override: None,
                            }),
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::QuotPrim { ty, lparams, .. } => {
                    let ty_e = lower_export_expr_with_mode(
                        file,
                        *ty,
                        lparams,
                        &name_to_const_id,
                        &mut arena,
                        unary_nat_lits,
                    )?;
                    let kind = match s {
                        "Quot" => CompiledDeclKind::QuotType,
                        "Quot.mk" => CompiledDeclKind::QuotCtor,
                        "Quot.lift" => {
                            let rhs = build_quot_lift_rhs(&mut arena);
                            let ctor_id = name_to_const_id.get("Quot.mk").copied().unwrap_or(0);
                            CompiledDeclKind::QuotLift(CompiledRecInfo {
                                num_params: 2,
                                num_indices: 0,
                                num_motives: 1,
                                num_minors: 1,
                                is_k: false,
                                rules: vec![CompiledRecRule { ctor_id, num_fields: 1, rhs }],
                                keep_pre_override: Some(4),
                                before_major_override: Some(5),
                            })
                        }
                        "Quot.ind" => CompiledDeclKind::QuotInd,
                        _ => {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "unknown #QUOT primitive '{s}'"
                            )));
                        }
                    };
                    decls.insert(
                        const_id,
                        CompiledDecl {
                            name: s.to_owned(),
                            const_id,
                            num_lparams: lparams.len() as u8,
                            ty: ty_e,
                            kind,
                        },
                    );
                    decl_order.push(const_id);
                }
                ExportDecl::QuotBundle => {}
            }
        }

        for def_cid in pending_defs {
            let val = match decls[&def_cid].kind {
                CompiledDeclKind::Def { val, .. } => val,
                _ => continue,
            };
            if expr_contains_proj(&arena, val) {
                let desugared = desugar_projs_in_expr(&mut arena, &decls, val)?;
                if let Some(d) = decls.get_mut(&def_cid) {
                    if let CompiledDeclKind::Def { ref mut val, .. } = d.kind {
                        *val = desugared;
                    }
                }
            }
        }
        desugar_projs_in_decl_types(&mut arena, &mut decls, &decl_order);

        // Collect candidate closed universe tuples (exact `{0, 1}^k` grid from `LeanExport`
        // plus `{0, 1, 2}` and all closed `#EC` instantiations appearing in `file`).
        let mut inst_sets: HashMap<u64, BTreeSet<Vec<u64>>> = HashMap::new();
        for &cid in &decl_order {
            let k = decls[&cid].num_lparams as usize;
            let set = inst_sets.entry(cid).or_default();
            match k {
                0 => {
                    set.insert(Vec::new());
                }
                1 => {
                    for u in 0..=2u64 {
                        set.insert(vec![u]);
                    }
                }
                2 => {
                    for u in 0..=2u64 {
                        for v in 0..=2u64 {
                            set.insert(vec![u, v]);
                        }
                    }
                }
                3 => {
                    for u in 0..=1u64 {
                        for v in 0..=1u64 {
                            for w in 0..=1u64 {
                                set.insert(vec![u, v, w]);
                            }
                        }
                    }
                }
                _ => {
                    set.insert(vec![0; k]);
                    set.insert(vec![1; k]);
                }
            }
        }
        let mut closed_levels = HashMap::new();
        for ex in file.exprs.values() {
            if let ExportExpr::Const(nid, lvls) = ex {
                if let Ok(sname) = file.name_str(*nid) {
                    if let Some(&cid) = name_to_const_id.get(sname) {
                        if let Some(vals) = eval_export_lvls_closed(file, lvls, &mut closed_levels) {
                            if decls.get(&cid).is_some_and(|d| vals.len() == d.num_lparams as usize) {
                                inst_sets.entry(cid).or_default().insert(vals);
                            }
                        }
                    }
                }
            }
        }

        let mut typing_table: HashMap<(u64, Vec<u64>), EnvTypingRef> = HashMap::new();
        let mut delta_table: HashMap<(u64, Vec<u64>), EnvDeltaRef> = HashMap::new();
        let mut rec_rule_table: HashMap<(u64, Vec<u64>, u64), EnvRecRuleRef> = HashMap::new();
        let mut matched_entries: HashSet<usize> = HashSet::new();

        const ALL_DECL_KINDS: [ZoleanDeclKind; 6] = [
            ZoleanDeclKind::Axiom,
            ZoleanDeclKind::Ctor,
            ZoleanDeclKind::Defn,
            ZoleanDeclKind::Inductive,
            ZoleanDeclKind::Rec,
            ZoleanDeclKind::StdAxiom,
        ];

        for &cid in &decl_order {
            let decl = decls[&cid].clone();
            let insts: Vec<Vec<u64>> = inst_sets
                .get(&cid)
                .map(|s| s.iter().cloned().collect())
                .unwrap_or_default();
            for us_vals in insts {
                let lvls: Vec<LvlId> = us_vals.iter().map(|&v| arena.intern_lvl_nat(v)).collect();
                let ulst = arena.intern_ulst(&lvls);
                let ulst_hash = arena.levels[ulst as usize].hash256;
                let num_us = lvls.len() as u8;

                // 1. DeclTyping
                let inst_ty = arena.inst_levels_expr(decl.ty, &lvls);
                let ty_h = arena.exprs[inst_ty as usize].hash256;
                let raw_ty_hash = if num_us == 0 {
                    ty_h
                } else {
                    ts12([
                        ulst_hash[0],
                        ulst_hash[1],
                        ulst_hash[2],
                        ulst_hash[3],
                        ty_h[0],
                        ty_h[1],
                        ty_h[2],
                        ty_h[3],
                    ])
                };
                for dk in ALL_DECL_KINDS {
                    let cand = ZoleanEnvEntry::DeclTyping {
                        const_id: cid,
                        num_us,
                        decl_kind: dk,
                        raw_hash: raw_ty_hash,
                    };
                    if let Some(env_idx) = face_env.find_entry_index(&cand) {
                        matched_entries.insert(env_idx);
                        typing_table.insert(
                            (cid, us_vals.clone()),
                            EnvTypingRef {
                                env_idx,
                                decl_kind: dk,
                                raw_hash: raw_ty_hash,
                                inst_ty,
                            },
                        );
                        break;
                    }
                }

                // 2. DeclDelta
                if let CompiledDeclKind::Def { val, .. } = decl.kind {
                    let inst_val = arena.inst_levels_expr(val, &lvls);
                    let val_h = arena.exprs[inst_val as usize].hash256;
                    let raw_val_hash = if num_us == 0 {
                        val_h
                    } else {
                        ts12([
                            ulst_hash[0],
                            ulst_hash[1],
                            ulst_hash[2],
                            ulst_hash[3],
                            val_h[0],
                            val_h[1],
                            val_h[2],
                            val_h[3],
                        ])
                    };
                    let cand = ZoleanEnvEntry::DeclDelta {
                        const_id: cid,
                        num_us,
                        raw_hash: raw_val_hash,
                    };
                    if let Some(env_idx) = face_env.find_entry_index(&cand) {
                        matched_entries.insert(env_idx);
                        delta_table.insert(
                            (cid, us_vals.clone()),
                            EnvDeltaRef {
                                env_idx,
                                raw_hash: raw_val_hash,
                                inst_val,
                            },
                        );
                    }
                }

                // 3. RecRuleSchema
                if let CompiledDeclKind::Recursor(ref ri) | CompiledDeclKind::QuotLift(ref ri) =
                    decl.kind
                {
                    let n_before_major = ri.n_before_major();
                    let n_keep_pre = ri.n_keep_pre();
                    let n_drop_params = ri.num_params;
                    for rule in &ri.rules {
                        let inst_rhs = arena.inst_levels_expr(rule.rhs, &lvls);
                        let rhs_h = arena.exprs[inst_rhs as usize].hash256;
                        let raw_rhs_hash = if num_us == 0 {
                            rhs_h
                        } else {
                            ts12([
                                ulst_hash[0],
                                ulst_hash[1],
                                ulst_hash[2],
                                ulst_hash[3],
                                rhs_h[0],
                                rhs_h[1],
                                rhs_h[2],
                                rhs_h[3],
                            ])
                        };
                        let n_ctor_args = ri.num_params + rule.num_fields;
                        let cand = ZoleanEnvEntry::RecRuleSchema {
                            rec_id: cid,
                            ctor_id: rule.ctor_id,
                            num_us,
                            n_before_major,
                            n_ctor_args,
                            n_keep_pre,
                            n_drop_params,
                            raw_rhs_hash,
                        };
                        if let Some(env_idx) = face_env.find_entry_index(&cand) {
                            matched_entries.insert(env_idx);
                            rec_rule_table.insert(
                                (cid, us_vals.clone(), rule.ctor_id),
                                EnvRecRuleRef {
                                    env_idx,
                                    raw_rhs_hash,
                                    inst_rhs,
                                    n_before_major,
                                    n_ctor_args,
                                    n_keep_pre,
                                    n_drop_params,
                                },
                            );
                        }
                    }
                }
            }
        }

        // Fail fast if any pinned ZLFACE entry failed to match its AST in `file`.
        for (idx, entry) in face_env.entries.stored() {
            if matches!(
                entry,
                ZoleanEnvEntry::DeclTyping { .. }
                    | ZoleanEnvEntry::DeclDelta { .. }
                    | ZoleanEnvEntry::RecRuleSchema { .. }
            ) && !face_env
                .find_entry_index(entry)
                .is_some_and(|first| matched_entries.contains(&first))
            {
                return Err(ZoleanError::InvalidWitness(format!(
                    "ZLFACE entry #{idx} ({entry:?}) was not matched by any declaration in .export"
                )));
            }
        }

        Ok(Self {
            arena,
            holo: face_env.clone(),
            name_to_const_id,
            const_id_to_name,
            decls,
            typing_table,
            delta_table,
            rec_rule_table,
            nat_config,
            opaque_entries,
        })
    }

    pub fn env_root(&self) -> BinDigest {
        self.holo.env_root
    }

    pub fn const_id(&self, name: &str) -> Option<u64> {
        self.name_to_const_id.get(name).copied()
    }

    pub fn const_name(&self, id: u64) -> Option<&str> {
        self.const_id_to_name.get(&id).map(String::as_str)
    }

    pub fn opaque_env_idx(&self, hash256: &[u64; 4]) -> Option<usize> {
        self.opaque_entries.get(hash256).copied()
    }

    pub fn std_axiom_kind(&self, name: &str) -> Option<StdAxiomKind> {
        let cid = *self.name_to_const_id.get(name)?;
        match self.decls.get(&cid)?.kind {
            CompiledDeclKind::StdAxiom(k) => Some(k),
            _ => None,
        }
    }

    /// Compute the canonical 48-byte `decl_type_hash` of a target declaration from `file` against
    /// this ambient environment (without requiring the declaration to be in the ambient prefix).
    pub fn decl_type_hash_in_file(
        &self,
        file: &LeanExportFile,
        decl_name: &str,
    ) -> Result<BinDigest, ZoleanError> {
        let decl = file.find_decl(decl_name).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("declaration '{decl_name}' not found in .export"))
        })?;
        let (ty_id, lparams) = match decl {
            ExportDecl::Thm { ty, lparams, .. }
            | ExportDecl::Def { ty, lparams, .. }
            | ExportDecl::Axiom { ty, lparams, .. }
            | ExportDecl::Opaque { ty, lparams, .. } => (*ty, lparams.as_slice()),
            _ => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "declaration '{decl_name}' has no theorem/def type"
                )));
            }
        };
        if !lparams.is_empty() {
            return Err(ZoleanError::InvalidWitness(format!(
                "target declaration '{decl_name}' is universe-polymorphic; instantiate closed levels first"
            )));
        }
        let mut local_arena = self.arena.clone();
        let ty_e = lower_export_expr(file, ty_id, &[], &self.name_to_const_id, &mut local_arena)?;
        // A projection in the stated type is read as its recursor application, as everywhere else:
        // the statement a receiver pins for such a theorem is the recursor form.
        let ty_e = if expr_contains_proj(&local_arena, ty_e) {
            desugar_projs_in_expr(&mut local_arena, &self.decls, ty_e)?
        } else {
            ty_e
        };
        Ok(local_arena.exprs[ty_e as usize].digest48)
    }

    /// Strict structural validation of Lean 4's 3 standard axioms (`propext`, `Classical.choice`,
    /// `Quot.sound`) matching `PanZk.ZkLean.SemVmBook.stdAxiomSpec`.
    fn validate_std_axiom(
        name: &str,
        num_lparams: usize,
        ty: ExprId,
        arena: &DagArena,
        ids: &HashMap<String, u64>,
        policy: AxiomPolicy,
    ) -> Result<StdAxiomKind, ZoleanError> {
        if name == "sorryAx" {
            return Err(ZoleanError::SorryAxiomRefused);
        }
        match policy {
            AxiomPolicy::StdOnly | AxiomPolicy::Declared => {}
        }
        match name {
            "propext" => {
                if num_lparams != 0 {
                    return Err(ZoleanError::InvalidWitness("propext must have 0 level params".into()));
                }
                let iff_id = *ids.get("Iff").ok_or_else(|| {
                    ZoleanError::InvalidWitness("propext requires Iff declared first".into())
                })?;
                let eq_id = *ids.get("Eq").ok_or_else(|| {
                    ZoleanError::InvalidWitness("propext requires Eq declared first".into())
                })?;
                let mut check_arena = DagArena::new();
                let prop = check_arena.prop_expr;
                let u1 = check_arena.intern_lvl_nat(1);
                let ulst1 = check_arena.intern_ulst(&[u1]);
                let nil = check_arena.nil_ulst;
                let b0 = check_arena.intern_expr(ZoleanExprKind::Bvar(0));
                let b1 = check_arena.intern_expr(ZoleanExprKind::Bvar(1));
                let b2 = check_arena.intern_expr(ZoleanExprKind::Bvar(2));
                let iff_c = check_arena.mk_const(iff_id, nil);
                let iff_ab = check_arena.mk_apps(iff_c, &[b1, b0]);
                let eq_c = check_arena.mk_const(eq_id, ulst1);
                let eq_ab = check_arena.mk_apps(eq_c, &[prop, b2, b1]);
                let f3 = check_arena.intern_expr(ZoleanExprKind::ForallE(iff_ab, eq_ab));
                let f2 = check_arena.intern_expr(ZoleanExprKind::ForallE(prop, f3));
                let expected = check_arena.intern_expr(ZoleanExprKind::ForallE(prop, f2));
                if arena.exprs[ty as usize].hash256 != check_arena.exprs[expected as usize].hash256 {
                    return Err(ZoleanError::InvalidWitness(
                        "propext axiom type does not match canonical Lean 4 spec".into(),
                    ));
                }
                StdAxiomKind::from_lean_name("propext", &[iff_id, eq_id])
            }
            "Classical.choice" => {
                if num_lparams != 1 {
                    return Err(ZoleanError::InvalidWitness(
                        "Classical.choice must have 1 level param".into(),
                    ));
                }
                let nonempty_id = *ids.get("Nonempty").ok_or_else(|| {
                    ZoleanError::InvalidWitness("Classical.choice requires Nonempty declared first".into())
                })?;
                let mut check_arena = DagArena::new();
                let u0 = check_arena.intern_lvl(ZoleanLevelKind::Param(0));
                let ulst_u = check_arena.intern_ulst(&[u0]);
                let sort_u = check_arena.intern_expr(ZoleanExprKind::Sort(u0));
                let b0 = check_arena.intern_expr(ZoleanExprKind::Bvar(0));
                let b1 = check_arena.intern_expr(ZoleanExprKind::Bvar(1));
                let ne_c = check_arena.mk_const(nonempty_id, ulst_u);
                let ne_a = check_arena.mk_app(ne_c, b0);
                let f2 = check_arena.intern_expr(ZoleanExprKind::ForallE(ne_a, b1));
                let expected = check_arena.intern_expr(ZoleanExprKind::ForallE(sort_u, f2));
                if arena.exprs[ty as usize].hash256 != check_arena.exprs[expected as usize].hash256 {
                    return Err(ZoleanError::InvalidWitness(
                        "Classical.choice axiom type does not match canonical Lean 4 spec".into(),
                    ));
                }
                StdAxiomKind::from_lean_name("Classical.choice", &[nonempty_id])
            }
            "Quot.sound" => {
                if num_lparams != 1 {
                    return Err(ZoleanError::InvalidWitness(
                        "Quot.sound must have 1 level param".into(),
                    ));
                }
                let quot_id = *ids.get("Quot").ok_or_else(|| {
                    ZoleanError::InvalidWitness("Quot.sound requires Quot declared first".into())
                })?;
                let quot_mk_id = *ids.get("Quot.mk").ok_or_else(|| {
                    ZoleanError::InvalidWitness("Quot.sound requires Quot.mk declared first".into())
                })?;
                let eq_id = *ids.get("Eq").ok_or_else(|| {
                    ZoleanError::InvalidWitness("Quot.sound requires Eq declared first".into())
                })?;
                let mut check_arena = DagArena::new();
                let u0 = check_arena.intern_lvl(ZoleanLevelKind::Param(0));
                let ulst_u = check_arena.intern_ulst(&[u0]);
                let prop = check_arena.prop_expr;
                let sort_u = check_arena.intern_expr(ZoleanExprKind::Sort(u0));
                let b0 = check_arena.intern_expr(ZoleanExprKind::Bvar(0));
                let b1 = check_arena.intern_expr(ZoleanExprKind::Bvar(1));
                let b2 = check_arena.intern_expr(ZoleanExprKind::Bvar(2));
                let b3 = check_arena.intern_expr(ZoleanExprKind::Bvar(3));
                let b4 = check_arena.intern_expr(ZoleanExprKind::Bvar(4));
                let r_inner = check_arena.intern_expr(ZoleanExprKind::ForallE(b1, prop));
                let rel_ty = check_arena.intern_expr(ZoleanExprKind::ForallE(b0, r_inner));
                let rab = check_arena.mk_apps(b2, &[b1, b0]);
                let quot_c = check_arena.mk_const(quot_id, ulst_u);
                let q_ty = check_arena.mk_apps(quot_c, &[b4, b3]);
                let qmk_c = check_arena.mk_const(quot_mk_id, ulst_u);
                let q_a = check_arena.mk_apps(qmk_c, &[b4, b3, b2]);
                let q_b = check_arena.mk_apps(qmk_c, &[b4, b3, b1]);
                let eq_c = check_arena.mk_const(eq_id, ulst_u);
                let eq_q = check_arena.mk_apps(eq_c, &[q_ty, q_a, q_b]);
                let e5 = check_arena.intern_expr(ZoleanExprKind::ForallE(rab, eq_q));
                let e4 = check_arena.intern_expr(ZoleanExprKind::ForallE(b2, e5));
                let e3 = check_arena.intern_expr(ZoleanExprKind::ForallE(b1, e4));
                let e2 = check_arena.intern_expr(ZoleanExprKind::ForallE(rel_ty, e3));
                let expected = check_arena.intern_expr(ZoleanExprKind::ForallE(sort_u, e2));
                if arena.exprs[ty as usize].hash256 != check_arena.exprs[expected as usize].hash256 {
                    return Err(ZoleanError::InvalidWitness(
                        "Quot.sound axiom type does not match canonical Lean 4 spec".into(),
                    ));
                }
                StdAxiomKind::from_lean_name("Quot.sound", &[quot_id, quot_mk_id, eq_id])
            }
            other => Err(ZoleanError::InvalidWitness(format!(
                "non-standard axiom '{other}' refused by HolographicEnv StdOnly whitelist"
            ))),
        }
    }

    fn admit_quot_bundle(
        arena: &mut DagArena,
        ids: &HashMap<String, u64>,
        decls: &mut HashMap<u64, CompiledDecl>,
        decl_order: &mut Vec<u64>,
    ) -> Result<(), ZoleanError> {
        let eq_id = *ids.get("Eq").ok_or_else(|| {
            ZoleanError::InvalidWitness("#QUOT requires Eq declared first".into())
        })?;
        let quot_id = ids["Quot"];
        let qmk_id = ids["Quot.mk"];
        let qlift_id = ids["Quot.lift"];
        let qind_id = ids["Quot.ind"];

        let u = arena.intern_lvl(ZoleanLevelKind::Param(0));
        let v = arena.intern_lvl(ZoleanLevelKind::Param(1));
        let ulst_u = arena.intern_ulst(&[u]);
        let ulst_v = arena.intern_ulst(&[v]);
        let prop = arena.prop_expr;
        let sort_u = arena.intern_expr(ZoleanExprKind::Sort(u));
        let sort_v = arena.intern_expr(ZoleanExprKind::Sort(v));
        let b0 = arena.intern_expr(ZoleanExprKind::Bvar(0));
        let b1 = arena.intern_expr(ZoleanExprKind::Bvar(1));
        let b2 = arena.intern_expr(ZoleanExprKind::Bvar(2));
        let b3 = arena.intern_expr(ZoleanExprKind::Bvar(3));
        let b4 = arena.intern_expr(ZoleanExprKind::Bvar(4));
        let b5 = arena.intern_expr(ZoleanExprKind::Bvar(5));

        let r_inner = arena.intern_expr(ZoleanExprKind::ForallE(b1, prop));
        let rel_ty = arena.intern_expr(ZoleanExprKind::ForallE(b0, r_inner));
        // Quot.{u} : {α : Sort u} → (α → α → Prop) → Sort u
        let quot_ty1 = arena.intern_expr(ZoleanExprKind::ForallE(rel_ty, sort_u));
        let quot_ty = arena.intern_expr(ZoleanExprKind::ForallE(sort_u, quot_ty1));

        // Quot.mk.{u} : {α : Sort u} → (r : α → α → Prop) → α → Quot.{u} α r
        let quot_c = arena.mk_const(quot_id, ulst_u);
        let q_ar = arena.mk_apps(quot_c, &[b2, b1]);
        let qmk_ty2 = arena.intern_expr(ZoleanExprKind::ForallE(b1, q_ar));
        let qmk_ty1 = arena.intern_expr(ZoleanExprKind::ForallE(rel_ty, qmk_ty2));
        let qmk_ty = arena.intern_expr(ZoleanExprKind::ForallE(sort_u, qmk_ty1));

        // Quot.lift.{u, v} : {α : Sort u} → {r : α → α → Prop} → {β : Sort v} → (f : α → β) →
        //   (∀ a b : α, r a b → Eq.{v} β (f a) (f b)) → Quot.{u} α r → β
        let f_ty = arena.intern_expr(ZoleanExprKind::ForallE(b2, b1));
        let eq_v = arena.mk_const(eq_id, ulst_v);
        let r_ab = arena.mk_apps(b4, &[b1, b0]);
        let fa = arena.mk_app(b3, b2);
        let fb = arena.mk_app(b3, b1);
        let eq_fafb = arena.mk_apps(eq_v, &[b4, fa, fb]);
        let h_body = arena.intern_expr(ZoleanExprKind::ForallE(r_ab, eq_fafb));
        let h_b = arena.intern_expr(ZoleanExprKind::ForallE(b4, h_body));
        let h_ty = arena.intern_expr(ZoleanExprKind::ForallE(b3, h_b));
        let q_ar4 = arena.mk_apps(quot_c, &[b4, b3]);
        let ret_pi = arena.intern_expr(ZoleanExprKind::ForallE(q_ar4, b3));
        let ql4 = arena.intern_expr(ZoleanExprKind::ForallE(h_ty, ret_pi));
        let ql3 = arena.intern_expr(ZoleanExprKind::ForallE(f_ty, ql4));
        let ql2 = arena.intern_expr(ZoleanExprKind::ForallE(sort_v, ql3));
        let ql1 = arena.intern_expr(ZoleanExprKind::ForallE(rel_ty, ql2));
        let qlift_ty = arena.intern_expr(ZoleanExprKind::ForallE(sort_u, ql1));

        // Quot.ind.{u} : ∀ {α : Sort u} {r : α → α → Prop} {β : Quot.{u} α r → Prop},
        //   (∀ a : α, β (Quot.mk.{u} α r a)) → ∀ q : Quot.{u} α r, β q
        let q_ar1 = arena.mk_apps(quot_c, &[b1, b0]);
        let beta_ty = arena.intern_expr(ZoleanExprKind::ForallE(q_ar1, prop));
        let qmk_c = arena.mk_const(qmk_id, ulst_u);
        let qmk_a = arena.mk_apps(qmk_c, &[b3, b2, b0]);
        let beta_qmk = arena.mk_app(b1, qmk_a);
        let ind_minor = arena.intern_expr(ZoleanExprKind::ForallE(b2, beta_qmk));
        let q_ar3 = arena.mk_apps(quot_c, &[b3, b2]);
        let beta_q = arena.mk_app(b2, b0);
        let qi4 = arena.intern_expr(ZoleanExprKind::ForallE(q_ar3, beta_q));
        let qi3 = arena.intern_expr(ZoleanExprKind::ForallE(ind_minor, qi4));
        let qi2 = arena.intern_expr(ZoleanExprKind::ForallE(beta_ty, qi3));
        let qi1 = arena.intern_expr(ZoleanExprKind::ForallE(rel_ty, qi2));
        let qind_ty = arena.intern_expr(ZoleanExprKind::ForallE(sort_u, qi1));
        let _ = b5;

        let rhs = build_quot_lift_rhs(arena);
        for (cid, name, num_lparams, ty, kind) in [
            (quot_id, "Quot", 1u8, quot_ty, CompiledDeclKind::QuotType),
            (qmk_id, "Quot.mk", 1, qmk_ty, CompiledDeclKind::QuotCtor),
            (
                qlift_id,
                "Quot.lift",
                2,
                qlift_ty,
                CompiledDeclKind::QuotLift(CompiledRecInfo {
                    num_params: 2,
                    num_indices: 0,
                    num_motives: 1,
                    num_minors: 1,
                    is_k: false,
                    rules: vec![CompiledRecRule { ctor_id: qmk_id, num_fields: 1, rhs }],
                    keep_pre_override: Some(4),
                    before_major_override: Some(5),
                }),
            ),
            (qind_id, "Quot.ind", 1, qind_ty, CompiledDeclKind::QuotInd),
        ] {
            if !decls.contains_key(&cid) {
                decls.insert(
                    cid,
                    CompiledDecl {
                        name: name.to_owned(),
                        const_id: cid,
                        num_lparams,
                        ty,
                        kind,
                    },
                );
                decl_order.push(cid);
            }
        }
        Ok(())
    }
}

/// Canonical `Quot.lift` computation rule RHS (`λ α r β f a => f a`) under level params `[u, v]`.
fn build_quot_lift_rhs(arena: &mut DagArena) -> ExprId {
    let u = arena.intern_lvl(ZoleanLevelKind::Param(0));
    let v = arena.intern_lvl(ZoleanLevelKind::Param(1));
    let prop = arena.prop_expr;
    let sort_u = arena.intern_expr(ZoleanExprKind::Sort(u));
    let sort_v = arena.intern_expr(ZoleanExprKind::Sort(v));
    let b0 = arena.intern_expr(ZoleanExprKind::Bvar(0));
    let b1 = arena.intern_expr(ZoleanExprKind::Bvar(1));
    let b2 = arena.intern_expr(ZoleanExprKind::Bvar(2));
    let b3 = arena.intern_expr(ZoleanExprKind::Bvar(3));
    let r_inner = arena.intern_expr(ZoleanExprKind::ForallE(b1, prop));
    let r_ty = arena.intern_expr(ZoleanExprKind::ForallE(b0, r_inner));
    let f_ty = arena.intern_expr(ZoleanExprKind::ForallE(b2, b1));
    let fa = arena.mk_app(b1, b0);
    let l4 = arena.intern_expr(ZoleanExprKind::Lam(b3, fa));
    let l3 = arena.intern_expr(ZoleanExprKind::Lam(f_ty, l4));
    let l2 = arena.intern_expr(ZoleanExprKind::Lam(sort_v, l3));
    let l1 = arena.intern_expr(ZoleanExprKind::Lam(r_ty, l2));
    arena.intern_expr(ZoleanExprKind::Lam(sort_u, l1))
}

fn lower_export_level(
    file: &LeanExportFile,
    lid: ExportLvlId,
    lparams: &[ExportNameId],
    arena: &mut DagArena,
    memo: &mut HashMap<ExportLvlId, LvlId>,
    visiting: &mut HashSet<ExportLvlId>,
) -> Result<LvlId, ZoleanError> {
    if let Some(&id) = memo.get(&lid) {
        return Ok(id);
    }
    if !visiting.insert(lid) {
        return Err(ZoleanError::InvalidWitness(format!(
            "cyclic universe level reference at level id {lid} in .export"
        )));
    }
    let lv = *file
        .levels
        .get(&lid)
        .ok_or_else(|| ZoleanError::InvalidWitness(format!("unknown level id {lid} in .export")))?;
    let res = match lv {
        ExportLevel::Zero => arena.zero_lvl,
        ExportLevel::Succ(u) => {
            let u2 = lower_export_level(file, u, lparams, arena, memo, visiting)?;
            arena.intern_lvl(ZoleanLevelKind::Succ(u2))
        }
        ExportLevel::Max(a, b) => {
            let a2 = lower_export_level(file, a, lparams, arena, memo, visiting)?;
            let b2 = lower_export_level(file, b, lparams, arena, memo, visiting)?;
            arena.intern_lvl(ZoleanLevelKind::Max(a2, b2))
        }
        ExportLevel::IMax(a, b) => {
            let a2 = lower_export_level(file, a, lparams, arena, memo, visiting)?;
            let b2 = lower_export_level(file, b, lparams, arena, memo, visiting)?;
            arena.intern_lvl(ZoleanLevelKind::Imax(a2, b2))
        }
        ExportLevel::Param(nid) => {
            let p_idx = lparams.iter().position(|&p| p == nid).ok_or_else(|| {
                let pname = file.name_str(nid).unwrap_or("<unknown>");
                ZoleanError::InvalidWitness(format!("unbound universe parameter '{pname}'"))
            })?;
            arena.intern_lvl(ZoleanLevelKind::Param(p_idx as u32))
        }
    };
    visiting.remove(&lid);
    memo.insert(lid, res);
    Ok(res)
}

fn lower_export_expr(
    file: &LeanExportFile,
    eid: ExportExprId,
    lparams: &[ExportNameId],
    name_to_id: &HashMap<String, u64>,
    arena: &mut DagArena,
) -> Result<ExprId, ZoleanError> {
    lower_export_expr_with_mode(file, eid, lparams, name_to_id, arena, false)
}

fn lower_export_expr_with_mode(
    file: &LeanExportFile,
    eid: ExportExprId,
    lparams: &[ExportNameId],
    name_to_id: &HashMap<String, u64>,
    arena: &mut DagArena,
    unary_nat_lits: bool,
) -> Result<ExprId, ZoleanError> {
    let mut lmemo = HashMap::new();
    let mut ememo = HashMap::new();
    let mut lvisiting = HashSet::new();
    let mut evisiting = HashSet::new();
    lower_export_expr_memo(
        file,
        eid,
        lparams,
        name_to_id,
        arena,
        unary_nat_lits,
        &mut lmemo,
        &mut ememo,
        &mut lvisiting,
        &mut evisiting,
    )
}

#[allow(clippy::too_many_arguments)]
fn lower_export_expr_memo(
    file: &LeanExportFile,
    eid: ExportExprId,
    lparams: &[ExportNameId],
    name_to_id: &HashMap<String, u64>,
    arena: &mut DagArena,
    unary_nat_lits: bool,
    lmemo: &mut HashMap<ExportLvlId, LvlId>,
    ememo: &mut HashMap<ExportExprId, ExprId>,
    lvisiting: &mut HashSet<ExportLvlId>,
    evisiting: &mut HashSet<ExportExprId>,
) -> Result<ExprId, ZoleanError> {
    if let Some(&id) = ememo.get(&eid) {
        return Ok(id);
    }
    if !evisiting.insert(eid) {
        return Err(ZoleanError::InvalidWitness(format!(
            "cyclic expression reference at expr id {eid} in .export"
        )));
    }
    let ex = file
        .exprs
        .get(&eid)
        .ok_or_else(|| ZoleanError::InvalidWitness(format!("unknown expr id {eid} in .export")))?;
    let res = match ex {
        ExportExpr::BVar(i) => arena.intern_expr(ZoleanExprKind::Bvar(*i)),
        ExportExpr::Sort(l) => {
            let l2 = lower_export_level(file, *l, lparams, arena, lmemo, lvisiting)?;
            arena.intern_expr(ZoleanExprKind::Sort(l2))
        }
        ExportExpr::Const(nid, us) => {
            let cname = file.name_str(*nid)?;
            let const_id = *name_to_id.get(cname).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!(
                    "constant '{cname}' is not admitted in HolographicEnv"
                ))
            })?;
            let mut lvls = Vec::with_capacity(us.len());
            for &u in us {
                lvls.push(lower_export_level(file, u, lparams, arena, lmemo, lvisiting)?);
            }
            let ulst = arena.intern_ulst(&lvls);
            arena.mk_const(const_id, ulst)
        }
        ExportExpr::App(f, a) => {
            let f2 = lower_export_expr_memo(file, *f, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            let a2 = lower_export_expr_memo(file, *a, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            arena.mk_app(f2, a2)
        }
        ExportExpr::Lam { ty, body, .. } => {
            let t2 = lower_export_expr_memo(file, *ty, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            let b2 = lower_export_expr_memo(file, *body, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            arena.intern_expr(ZoleanExprKind::Lam(t2, b2))
        }
        ExportExpr::ForallE { ty, body, .. } => {
            let t2 = lower_export_expr_memo(file, *ty, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            let b2 = lower_export_expr_memo(file, *body, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            arena.intern_expr(ZoleanExprKind::ForallE(t2, b2))
        }
        ExportExpr::LetE { ty, val, body, .. } => {
            let t2 = lower_export_expr_memo(file, *ty, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            let v2 = lower_export_expr_memo(file, *val, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            let b2 = lower_export_expr_memo(file, *body, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            arena.intern_expr(ZoleanExprKind::LetE(t2, v2, b2))
        }
        ExportExpr::Proj { struct_name, field_idx, expr } => {
            let sname = file.name_str(*struct_name)?;
            let struct_id = *name_to_id.get(sname).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!("projection struct '{sname}' not in env"))
            })?;
            let e2 = lower_export_expr_memo(file, *expr, lparams, name_to_id, arena, unary_nat_lits, lmemo, ememo, lvisiting, evisiting)?;
            arena.intern_expr(ZoleanExprKind::Proj {
                struct_id,
                field_idx: *field_idx,
                expr: e2,
            })
        }
        ExportExpr::LitNat(n) => {
            if unary_nat_lits {
                lower_nat_lit_unary(*n, name_to_id, arena)?
            } else {
                lower_nat_lit_u128(*n, name_to_id, arena)?
            }
        }
        ExportExpr::LitStr(bytes) => lower_str_lit(bytes, name_to_id, arena)?,
    };
    evisiting.remove(&eid);
    ememo.insert(eid, res);
    Ok(res)
}

fn lower_nat_lit_unary(
    n: u128,
    name_to_id: &HashMap<String, u64>,
    arena: &mut DagArena,
) -> Result<ExprId, ZoleanError> {
    if n > 4096 {
        return Err(ZoleanError::InvalidWitness(format!(
            "unary Nat literal {n} exceeds 4096 without NatConfig"
        )));
    }
    let zero_id = *name_to_id.get("Nat.zero").ok_or_else(|| {
        ZoleanError::InvalidWitness("Nat.zero missing while lowering unary #ELN".into())
    })?;
    let succ_id = *name_to_id.get("Nat.succ").ok_or_else(|| {
        ZoleanError::InvalidWitness("Nat.succ missing while lowering unary #ELN".into())
    })?;
    let nil = arena.nil_ulst;
    let mut cur = arena.mk_const(zero_id, nil);
    let succ_c = arena.mk_const(succ_id, nil);
    for _ in 0..n {
        cur = arena.mk_app(succ_c, cur);
    }
    Ok(cur)
}

/// Lower an arbitrary `u128` `#ELN` literal using Lean 4's kernel-definitional Nat equations:
/// - `n <= u64::MAX`: native `ZoleanExprKind::LitNat(n as u64)` (`R_14` / `NatLit`)
/// - `n == 2^64` (`UInt64.size`): `Nat.succ (LitNat u64::MAX)`
/// - `n > 2^64`: recursive base-`2^32` decomposition `Nat.add (Nat.mul q (LitNat 2^32)) (LitNat r)`.
fn lower_nat_lit_u128(
    n: u128,
    name_to_id: &HashMap<String, u64>,
    arena: &mut DagArena,
) -> Result<ExprId, ZoleanError> {
    if n <= u64::MAX as u128 {
        return Ok(arena.intern_expr(ZoleanExprKind::LitNat(n as u64)));
    }
    let nil = arena.nil_ulst;
    if n == (u64::MAX as u128) + 1 {
        let succ_id = *name_to_id.get("Nat.succ").ok_or_else(|| {
            ZoleanError::InvalidWitness("Nat.succ missing while lowering 2^64 #ELN literal".into())
        })?;
        let succ_c = arena.mk_const(succ_id, nil);
        let max_lit = arena.intern_expr(ZoleanExprKind::LitNat(u64::MAX));
        return Ok(arena.mk_app(succ_c, max_lit));
    }
    let add_id = *name_to_id.get("Nat.add").ok_or_else(|| {
        ZoleanError::InvalidWitness("Nat.add missing while lowering >2^64 #ELN literal".into())
    })?;
    let mul_id = *name_to_id.get("Nat.mul").ok_or_else(|| {
        ZoleanError::InvalidWitness("Nat.mul missing while lowering >2^64 #ELN literal".into())
    })?;
    let q = lower_nat_lit_u128(n >> 32, name_to_id, arena)?;
    let r = arena.intern_expr(ZoleanExprKind::LitNat((n & 0xFFFF_FFFF) as u64));
    let base = arena.intern_expr(ZoleanExprKind::LitNat(1u64 << 32));
    let mul_c = arena.mk_const(mul_id, nil);
    let add_c = arena.mk_const(add_id, nil);
    let q_mul = arena.mk_apps(mul_c, &[q, base]);
    Ok(arena.mk_apps(add_c, &[q_mul, r]))
}

/// Lower a UTF-8 `#ELS` string literal using Lean 4's kernel-definitional constructor expansion
/// `String.ofList (List.cons.{0} Char (Char.ofNat c_0) (... (List.nil.{0} Char)))`.
fn lower_str_lit(
    bytes: &[u8],
    name_to_id: &HashMap<String, u64>,
    arena: &mut DagArena,
) -> Result<ExprId, ZoleanError> {
    let s = std::str::from_utf8(bytes).map_err(|_| {
        ZoleanError::InvalidWitness("invalid UTF-8 bytes in #ELS string literal".into())
    })?;
    let (Some(&of_list_id), Some(&char_id), Some(&char_of_nat_id), Some(&nil_id), Some(&cons_id)) = (
        name_to_id.get("String.ofList"),
        name_to_id.get("Char"),
        name_to_id.get("Char.ofNat"),
        name_to_id.get("List.nil"),
        name_to_id.get("List.cons"),
    ) else {
        return Err(ZoleanError::InvalidWitness(
            "string literals (#ELS) require String.ofList/Char/List in env".into(),
        ));
    };
    let nil_u = arena.nil_ulst;
    let zero_l = arena.zero_lvl;
    let u0_lst = arena.intern_ulst(&[zero_l]);
    let char_ty = arena.mk_const(char_id, nil_u);
    let char_of_nat = arena.mk_const(char_of_nat_id, nil_u);
    let list_nil = arena.mk_const(nil_id, u0_lst);
    let list_cons = arena.mk_const(cons_id, u0_lst);
    let str_of_list = arena.mk_const(of_list_id, nil_u);
    let mut acc = arena.mk_app(list_nil, char_ty);
    for ch in s.chars().rev() {
        let code = arena.intern_expr(ZoleanExprKind::LitNat(ch as u32 as u64));
        let ch_expr = arena.mk_app(char_of_nat, code);
        acc = arena.mk_apps(list_cons, &[char_ty, ch_expr, acc]);
    }
    Ok(arena.mk_app(str_of_list, acc))
}

fn eval_export_lvl_closed_guarded(
    file: &LeanExportFile,
    lid: ExportLvlId,
    memo: &mut HashMap<ExportLvlId, Option<u64>>,
) -> Option<u64> {
    if let Some(&result) = memo.get(&lid) {
        return result;
    }
    // A back-edge sees None. A missing node, parameter or overflow also
    // stays None on early return. IMax still evaluates its right operand first.
    memo.insert(lid, None);
    let res = match *file.levels.get(&lid)? {
        ExportLevel::Zero => Some(0),
        ExportLevel::Succ(u) => eval_export_lvl_closed_guarded(file, u, memo)?.checked_add(1),
        ExportLevel::Max(a, b) => Some(
            eval_export_lvl_closed_guarded(file, a, memo)?
                .max(eval_export_lvl_closed_guarded(file, b, memo)?),
        ),
        ExportLevel::IMax(a, b) => {
            let vb = eval_export_lvl_closed_guarded(file, b, memo)?;
            if vb == 0 {
                Some(0)
            } else {
                Some(eval_export_lvl_closed_guarded(file, a, memo)?.max(vb))
            }
        }
        ExportLevel::Param(_) => None,
    };
    memo.insert(lid, res);
    res
}

fn eval_export_lvls_closed(
    file: &LeanExportFile,
    lvls: &[ExportLvlId],
    memo: &mut HashMap<ExportLvlId, Option<u64>>,
) -> Option<Vec<u64>> {
    lvls.iter()
        .map(|&l| eval_export_lvl_closed_guarded(file, l, memo))
        .collect()
}

fn collect_closed_const_insts(
    arena: &DagArena,
    e: ExprId,
    out: &mut Vec<(u64, Vec<u64>)>,
    seen: &mut HashSet<ExprId>,
) {
    if !seen.insert(e) {
        return;
    }
    match arena.exprs[e as usize].kind {
        ZoleanExprKind::Const { const_id, ulst, .. } => {
            if !arena.levels[ulst as usize].has_param {
                let vals: Vec<u64> = arena
                    .ulst_to_vec(ulst)
                    .into_iter()
                    .map(|l| arena.levels[l as usize].lval)
                    .collect();
                out.push((const_id, vals));
            }
        }
        ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
            collect_closed_const_insts(arena, f, out, seen);
            collect_closed_const_insts(arena, a, out, seen);
        }
        ZoleanExprKind::LetE(t, v, b) => {
            collect_closed_const_insts(arena, t, out, seen);
            collect_closed_const_insts(arena, v, out, seen);
            collect_closed_const_insts(arena, b, out, seen);
        }
        ZoleanExprKind::Proj { expr, .. } => collect_closed_const_insts(arena, expr, out, seen),
        _ => {}
    }
}

fn expr_contains_proj(arena: &DagArena, e: ExprId) -> bool {
    let mut stack = vec![e];
    let mut seen = HashSet::new();
    while let Some(cur) = stack.pop() {
        if !seen.insert(cur) {
            continue;
        }
        match arena.exprs[cur as usize].kind {
            ZoleanExprKind::Proj { .. } => return true,
            ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
                stack.push(f);
                stack.push(a);
            }
            ZoleanExprKind::LetE(t, v, b) => {
                stack.push(t);
                stack.push(v);
                stack.push(b);
            }
            _ => {}
        }
    }
    false
}

fn expr_has_proj_cached(
    arena: &DagArena,
    e: ExprId,
    cache: &mut HashMap<ExprId, bool>,
) -> bool {
    if let Some(&b) = cache.get(&e) {
        return b;
    }
    let res = match arena.exprs[e as usize].kind {
        ZoleanExprKind::Proj { .. } => true,
        ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
            expr_has_proj_cached(arena, f, cache) || expr_has_proj_cached(arena, a, cache)
        }
        ZoleanExprKind::LetE(t, v, b) => {
            expr_has_proj_cached(arena, t, cache)
                || expr_has_proj_cached(arena, v, cache)
                || expr_has_proj_cached(arena, b, cache)
        }
        _ => false,
    };
    cache.insert(e, res);
    res
}

/// One stack for projection desugaring and its type inference. Opening two
/// sibling binders gives distinct temporary names even after the first is popped.
#[derive(Default)]
struct ProjectionCtx {
    decls: Vec<(u32, ExprId, Option<ExprId>)>,
    next_fvar: u32,
}

impl ProjectionCtx {
    fn scoped<T>(
        &mut self,
        ty: ExprId,
        val: Option<ExprId>,
        visit: impl FnOnce(&mut Self, u32) -> Result<T, ZoleanError>,
    ) -> Result<T, ZoleanError> {
        let x = self.next_fvar;
        self.next_fvar = x.checked_add(1)
            .ok_or_else(|| ZoleanError::InvalidWitness("projection variable overflow".into()))?;
        self.decls.push((x, ty, val));
        let result = visit(self, x);
        self.decls.pop();
        result
    }
}

/// A projection in a declared type is read as the recursor application too, so the type a
/// certificate cites and the type a receiver hashes hold no `#EJ`. A type whose projection cannot
/// be lowered (its structure is not a one-constructor type of this environment) stays as the file
/// has it, and a certificate that cites it is refused where it is used.
fn desugar_projs_in_decl_types(
    arena: &mut DagArena,
    decls: &mut HashMap<u64, CompiledDecl>,
    decl_order: &[u64],
) {
    for cid in decl_order {
        let Some(ty) = decls.get(cid).map(|d| d.ty) else { continue };
        if !expr_contains_proj(arena, ty) {
            continue;
        }
        if let Ok(desugared) = desugar_projs_in_expr(arena, decls, ty) {
            if let Some(d) = decls.get_mut(cid) {
                d.ty = desugared;
            }
        }
    }
}

/// Desugar structure projections, sharing results within each binder context.
fn desugar_projs_in_expr(
    arena: &mut DagArena,
    decls: &HashMap<u64, CompiledDecl>,
    e: ExprId,
) -> Result<ExprId, ZoleanError> {
    let mut has_proj_cache: HashMap<ExprId, bool> = HashMap::new();
    let mut memo: HashMap<(u64, ExprId), ExprId> = HashMap::new();
    let mut next_ctx_id = 1u64;
    desugar_projs_memo(
        arena,
        decls,
        e,
        &mut ProjectionCtx::default(),
        0,
        &mut next_ctx_id,
        &mut has_proj_cache,
        &mut memo,
    )
}

#[allow(clippy::too_many_arguments)]
fn desugar_projs_memo(
    arena: &mut DagArena,
    decls: &HashMap<u64, CompiledDecl>,
    e: ExprId,
    ctx: &mut ProjectionCtx,
    ctx_id: u64,
    next_ctx_id: &mut u64,
    has_proj_cache: &mut HashMap<ExprId, bool>,
    memo: &mut HashMap<(u64, ExprId), ExprId>,
) -> Result<ExprId, ZoleanError> {
    if !expr_has_proj_cached(arena, e, has_proj_cache) {
        return Ok(e);
    }
    if let Some(&res) = memo.get(&(ctx_id, e)) {
        return Ok(res);
    }
    let res: Result<ExprId, ZoleanError> = match arena.exprs[e as usize].kind {
        ZoleanExprKind::Bvar(_)
        | ZoleanExprKind::Fvar(_)
        | ZoleanExprKind::Sort(_)
        | ZoleanExprKind::Const { .. }
        | ZoleanExprKind::LitNat(_)
        | ZoleanExprKind::OpaqueSubterm { .. } => Ok(e),
        ZoleanExprKind::App(f, a) => {
            let f2 = desugar_projs_memo(arena, decls, f, ctx, ctx_id, next_ctx_id, has_proj_cache, memo)?;
            let a2 = desugar_projs_memo(arena, decls, a, ctx, ctx_id, next_ctx_id, has_proj_cache, memo)?;
            Ok(arena.mk_app(f2, a2))
        }
        kind @ (ZoleanExprKind::Lam(ty, body) | ZoleanExprKind::ForallE(ty, body)
            | ZoleanExprKind::LetE(ty, _, body)) => {
            let ty2 = desugar_projs_memo(arena, decls, ty, ctx, ctx_id, next_ctx_id, has_proj_cache, memo)?;
            let val2 = if let ZoleanExprKind::LetE(_, val, _) = kind {
                Some(desugar_projs_memo(arena, decls, val, ctx, ctx_id, next_ctx_id, has_proj_cache, memo)?)
            } else {
                None
            };
            let b2 = if expr_has_proj_cached(arena, body, has_proj_cache) {
                ctx.scoped(ty2, val2, |ctx, x| {
                    let fv = arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                    let open_b = arena.inst_at_pure(0, fv, body);
                    let cid = *next_ctx_id;
                    *next_ctx_id += 1;
                    let opened = desugar_projs_memo(arena, decls, open_b, ctx, cid, next_ctx_id, has_proj_cache, memo)?;
                    Ok(arena.abstract_at_pure(x, 0, opened))
                })?
            } else {
                body
            };
            Ok(arena.intern_expr(match val2 {
                Some(v) => ZoleanExprKind::LetE(ty2, v, b2),
                None if matches!(kind, ZoleanExprKind::Lam(..)) => ZoleanExprKind::Lam(ty2, b2),
                None => ZoleanExprKind::ForallE(ty2, b2),
            }))
        }
        ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
            let target =
                desugar_projs_memo(arena, decls, expr, ctx, ctx_id, next_ctx_id, has_proj_cache, memo)?;
            let ind_decl = decls.get(&struct_id).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!("projection struct {struct_id} missing"))
            })?;
            let CompiledDeclKind::Inductive(ref ind_info) = ind_decl.kind else {
                return Err(ZoleanError::InvalidWitness("projection target is not an inductive".into()));
            };
            if ind_info.ctors.len() != 1 || ind_info.num_indices != 0 || ind_info.is_rec {
                return Err(ZoleanError::InvalidWitness("projection on non-structure inductive".into()));
            }
            let ctor_id = ind_info.ctors[0];
            let rec_id = ind_info.rec_id.ok_or_else(|| {
                ZoleanError::InvalidWitness("structure missing recursor for projection desugaring".into())
            })?;
            let ctor_decl = &decls[&ctor_id];
            let rec_decl = &decls[&rec_id];
            let CompiledDeclKind::Ctor(ref ctor_info) = ctor_decl.kind else {
                return Err(ZoleanError::InvalidWitness("bad structure constructor".into()));
            };
            let nparams = ind_info.num_params as usize;
            let nfields = ctor_info.num_fields as usize;
            let fidx = field_idx as usize;
            if fidx >= nfields {
                return Err(ZoleanError::InvalidWitness("projection field index out of bounds".into()));
            }

            // Infer target's type and extract `(ind_us, params)`.
            let target_ty = pure_infer_type(arena, decls, ctx, target)?;
            let target_ty_whnf = pure_whnf(arena, decls, &ctx.decls, target_ty);
            let (head, args) = arena.get_app_fn_args(target_ty_whnf);
            let ZoleanExprKind::Const { const_id: head_cid, ulst: ind_ulst, .. } =
                arena.exprs[head as usize].kind
            else {
                return Err(ZoleanError::InvalidWitness(
                    "projection target type is not a structure application".into(),
                ));
            };
            if head_cid != struct_id || args.len() != nparams {
                let head_name = decls
                    .get(&head_cid)
                    .map(|d| d.name.as_str())
                    .unwrap_or("<unknown>");
                return Err(ZoleanError::InvalidWitness(format!(
                    "projection target type '{}' (args={}) does not match structure '{}' (nparams={})",
                    head_name,
                    args.len(),
                    ind_decl.name,
                    nparams
                )));
            }
            let ind_us = arena.ulst_to_vec(ind_ulst);

            // Instantiate ctor type with `ind_us` and peel `nparams` leading Pis with `params`.
            let mut cur_ty = arena.inst_levels_expr(ctor_decl.ty, &ind_us);
            for &p in &args {
                let cur_w = pure_whnf(arena, decls, &ctx.decls, cur_ty);
                let ZoleanExprKind::ForallE(_, body) = arena.exprs[cur_w as usize].kind else {
                    return Err(ZoleanError::InvalidWitness("ctor type too short for params".into()));
                };
                cur_ty = arena.inst_at_pure(0, p, body);
            }

            // Collect raw field types (still in de Bruijn scope of earlier fields).
            let mut field_tys = Vec::with_capacity(nfields);
            let mut tmp_ty = cur_ty;
            for _ in 0..nfields {
                let ZoleanExprKind::ForallE(dom, body) = arena.exprs[tmp_ty as usize].kind else {
                    return Err(ZoleanError::InvalidWitness("ctor type too short for fields".into()));
                };
                field_tys.push(dom);
                tmp_ty = body;
            }

            // Build motive body (type of field `fidx` under `self : target_ty_whnf`).
            // For non-dependent fields `field_tys[fidx]` has `bvar_range == 0`; for dependent fields,
            // substitute earlier fields with recursive projections of `self` (`Bvar(0)`).
            let (motive_body, mb_ty_w) = ctx.scoped(target_ty_whnf, None, |ctx, self_x| {
                let self_fv = arena.intern_expr(ZoleanExprKind::Fvar(self_x as u64));
                let mut motive_body = field_tys[fidx];
                if arena.exprs[motive_body as usize].bvar_range > 0 {
                    let cid = *next_ctx_id;
                    *next_ctx_id += 1;
                    let mut earlier_projs = Vec::with_capacity(fidx);
                    for j in 0..fidx {
                        let pj = arena.intern_expr(ZoleanExprKind::Proj {
                            struct_id,
                            field_idx: j as u64,
                            expr: self_fv,
                        });
                        earlier_projs.push(desugar_projs_memo(
                            arena, decls, pj, ctx, cid, next_ctx_id, has_proj_cache, memo,
                        )?);
                    }
                    for &ep in earlier_projs.iter().rev() {
                        motive_body = arena.inst_at_pure(0, ep, motive_body);
                    }
                    motive_body = arena.abstract_at_pure(self_x, 0, motive_body);
                }
                let mb_open = arena.inst_at_pure(0, self_fv, motive_body);
                let mb_ty = pure_infer_type(arena, decls, ctx, mb_open)?;
                Ok((motive_body, pure_whnf(arena, decls, &ctx.decls, mb_ty)))
            })?;
            let ZoleanExprKind::Sort(raw_motive_u) = arena.exprs[mb_ty_w as usize].kind else {
                return Err(ZoleanError::InvalidWitness("projection field type is not a Sort".into()));
            };
            let motive_u = if !arena.levels[raw_motive_u as usize].has_param {
                arena.intern_lvl_nat(arena.levels[raw_motive_u as usize].lval)
            } else {
                raw_motive_u
            };

            let rec_us_vec = if rec_decl.num_lparams as usize == ind_decl.num_lparams as usize + 1 {
                let mut v = Vec::with_capacity(1 + ind_us.len());
                v.push(motive_u);
                v.extend_from_slice(&ind_us);
                v
            } else {
                ind_us
            };
            let rec_ulst = arena.intern_ulst(&rec_us_vec);
            let rec_const = arena.mk_const(rec_id, rec_ulst);

            let motive = arena.intern_expr(ZoleanExprKind::Lam(target_ty_whnf, motive_body));
            // Minor: `λ f_0 .. f_{nfields-1} => Bvar(nfields - 1 - fidx)`.
            let mut minor = arena.intern_expr(ZoleanExprKind::Bvar((nfields - 1 - fidx) as u64));
            for &ft in field_tys.iter().rev() {
                minor = arena.intern_expr(ZoleanExprKind::Lam(ft, minor));
            }

            let mut full_args = Vec::with_capacity(nparams + 3);
            full_args.extend_from_slice(&args);
            full_args.push(motive);
            full_args.push(minor);
            full_args.push(target);
            Ok(arena.mk_apps(rec_const, &full_args))
        }
    };
    let res = res?;
    memo.insert((ctx_id, e), res);
    Ok(res)
}

fn pure_whnf(
    arena: &mut DagArena,
    decls: &HashMap<u64, CompiledDecl>,
    ctx: &[(u32, ExprId, Option<ExprId>)],
    mut e: ExprId,
) -> ExprId {
    for _ in 0..256 {
        let (head, args) = arena.get_app_fn_args(e);
        match arena.exprs[head as usize].kind {
            ZoleanExprKind::Lam(_, body) if !args.is_empty() => {
                let next = arena.inst_at_pure(0, args[0], body);
                e = arena.mk_apps(next, &args[1..]);
            }
            ZoleanExprKind::LetE(_, val, body) => {
                let next = arena.inst_at_pure(0, val, body);
                e = arena.mk_apps(next, &args);
            }
            ZoleanExprKind::Fvar(x) => {
                if let Some(&(_, _, Some(val))) = ctx.iter().rev().find(|&&(id, _, _)| id as u64 == x) {
                    e = arena.mk_apps(val, &args);
                } else {
                    break;
                }
            }
            ZoleanExprKind::Const { const_id, ulst, .. } => {
                if let Some(d) = decls.get(&const_id) {
                    match &d.kind {
                        CompiledDeclKind::Def { val, .. } => {
                            let lvls = arena.ulst_to_vec(ulst);
                            let unfolded = arena.inst_levels_expr(*val, &lvls);
                            e = arena.mk_apps(unfolded, &args);
                            continue;
                        }
                        CompiledDeclKind::Recursor(ri) | CompiledDeclKind::QuotLift(ri) => {
                            let n_before = ri.n_before_major() as usize;
                            if args.len() > n_before {
                                let maj_w = pure_whnf(arena, decls, ctx, args[n_before]);
                                let (mh, margs) = arena.get_app_fn_args(maj_w);
                                if let ZoleanExprKind::Const { const_id: mcid, .. } =
                                    arena.exprs[mh as usize].kind
                                {
                                    if let Some(rule) = ri.rules.iter().find(|r| r.ctor_id == mcid) {
                                        let expected = (ri.num_params + rule.num_fields) as usize;
                                        if margs.len() == expected {
                                            let lvls = arena.ulst_to_vec(ulst);
                                            let mut res = arena.inst_levels_expr(rule.rhs, &lvls);
                                            let n_keep = ri.n_keep_pre() as usize;
                                            res = arena.mk_apps(res, &args[..n_keep]);
                                            res = arena.mk_apps(res, &margs[ri.num_params as usize..]);
                                            res = arena.mk_apps(res, &args[n_before + 1..]);
                                            e = res;
                                            continue;
                                        }
                                    }
                                }
                            }
                        }
                        _ => {}
                    }
                }
                break;
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
                if let Some(ind_d) = decls.get(&struct_id) {
                    if let CompiledDeclKind::Inductive(ref ii) = ind_d.kind {
                        if ii.ctors.len() == 1 {
                            let ctor_id = ii.ctors[0];
                            let tw = pure_whnf(arena, decls, ctx, expr);
                            let (th, targs) = arena.get_app_fn_args(tw);
                            if let ZoleanExprKind::Const { const_id: tcid, .. } =
                                arena.exprs[th as usize].kind
                            {
                                let idx = ii.num_params as usize + field_idx as usize;
                                if tcid == ctor_id && idx < targs.len() {
                                    e = arena.mk_apps(targs[idx], &args);
                                    continue;
                                }
                            }
                        }
                    }
                }
                break;
            }
            _ => break,
        }
    }
    e
}

fn pure_infer_type(
    arena: &mut DagArena,
    decls: &HashMap<u64, CompiledDecl>,
    ctx: &mut ProjectionCtx,
    e: ExprId,
) -> Result<ExprId, ZoleanError> {
    match arena.exprs[e as usize].kind {
        ZoleanExprKind::Fvar(x) => ctx.decls
            .iter()
            .rev()
            .find(|&&(id, _, _)| id as u64 == x)
            .map(|&(_, ty, _)| ty)
            .ok_or_else(|| ZoleanError::InvalidWitness(format!("unbound fvar {x} in pure_infer"))),
        ZoleanExprKind::Sort(u) => {
            let su = arena.intern_lvl(ZoleanLevelKind::Succ(u));
            Ok(arena.intern_expr(ZoleanExprKind::Sort(su)))
        }
        ZoleanExprKind::Const { const_id, ulst, .. } => {
            let d = decls.get(&const_id).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!("unknown const {const_id} in pure_infer"))
            })?;
            let lvls = arena.ulst_to_vec(ulst);
            Ok(arena.inst_levels_expr(d.ty, &lvls))
        }
        ZoleanExprKind::App(f, a) => {
            let f_ty = pure_infer_type(arena, decls, ctx, f)?;
            let pi = pure_whnf(arena, decls, &ctx.decls, f_ty);
            let ZoleanExprKind::ForallE(_, body) = arena.exprs[pi as usize].kind else {
                return Err(ZoleanError::InvalidWitness("pure_infer: expected ForallE".into()));
            };
            Ok(arena.inst_at_pure(0, a, body))
        }
        ZoleanExprKind::Lam(ty, body) => {
            let (x, b_ty) = ctx.scoped(ty, None, |ctx, x| {
                let fv = arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let open_b = arena.inst_at_pure(0, fv, body);
                let b_ty = pure_infer_type(arena, decls, ctx, open_b)?;
                Ok((x, b_ty))
            })?;
            let b_ty_abs = arena.abstract_at_pure(x, 0, b_ty);
            Ok(arena.intern_expr(ZoleanExprKind::ForallE(ty, b_ty_abs)))
        }
        ZoleanExprKind::ForallE(ty, body) => {
            let t_ty = pure_infer_type(arena, decls, ctx, ty)?;
            let t_s = pure_whnf(arena, decls, &ctx.decls, t_ty);
            let ZoleanExprKind::Sort(u) = arena.exprs[t_s as usize].kind else {
                return Err(ZoleanError::InvalidWitness("pure_infer: Pi domain not a Sort".into()));
            };
            let b_s = ctx.scoped(ty, None, |ctx, x| {
                let fv = arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let open_b = arena.inst_at_pure(0, fv, body);
                let b_ty = pure_infer_type(arena, decls, ctx, open_b)?;
                Ok(pure_whnf(arena, decls, &ctx.decls, b_ty))
            })?;
            let ZoleanExprKind::Sort(v) = arena.exprs[b_s as usize].kind else {
                return Err(ZoleanError::InvalidWitness("pure_infer: Pi body not a Sort".into()));
            };
            let im = arena.intern_lvl(ZoleanLevelKind::Imax(u, v));
            Ok(arena.intern_expr(ZoleanExprKind::Sort(im)))
        }
        ZoleanExprKind::LetE(ty, val, body) => {
            let (x, b_ty) = ctx.scoped(ty, Some(val), |ctx, x| {
                let fv = arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let open_b = arena.inst_at_pure(0, fv, body);
                let b_ty = pure_infer_type(arena, decls, ctx, open_b)?;
                Ok((x, b_ty))
            })?;
            let b_ty_abs = arena.abstract_at_pure(x, 0, b_ty);
            Ok(arena.inst_at_pure(0, val, b_ty_abs))
        }
        ZoleanExprKind::LitNat(_) => {
            let nat_id = decls
                .values()
                .find(|d| d.name == "Nat")
                .map(|d| d.const_id)
                .ok_or_else(|| ZoleanError::InvalidWitness("Nat missing for LitNat".into()))?;
            let nil = arena.nil_ulst;
            Ok(arena.mk_const(nat_id, nil))
        }
        ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
            let ind_decl = decls.get(&struct_id).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!("pure_infer: projection struct {struct_id} missing"))
            })?;
            let CompiledDeclKind::Inductive(ref ind_info) = ind_decl.kind else {
                return Err(ZoleanError::InvalidWitness("pure_infer: projection target not inductive".into()));
            };
            let ctor_id = *ind_info.ctors.first().ok_or_else(|| {
                ZoleanError::InvalidWitness("pure_infer: projection struct has no ctor".into())
            })?;
            let ctor_decl = &decls[&ctor_id];
            let target_ty = pure_infer_type(arena, decls, ctx, expr)?;
            let target_ty_whnf = pure_whnf(arena, decls, &ctx.decls, target_ty);
            let (head, args) = arena.get_app_fn_args(target_ty_whnf);
            let ZoleanExprKind::Const { ulst: ind_ulst, .. } = arena.exprs[head as usize].kind else {
                return Err(ZoleanError::InvalidWitness("pure_infer: proj target ty not const".into()));
            };
            let ind_us = arena.ulst_to_vec(ind_ulst);
            let mut cur_ty = arena.inst_levels_expr(ctor_decl.ty, &ind_us);
            for &p in args.iter().take(ind_info.num_params as usize) {
                let cur_w = pure_whnf(arena, decls, &ctx.decls, cur_ty);
                let ZoleanExprKind::ForallE(_, body) = arena.exprs[cur_w as usize].kind else {
                    return Err(ZoleanError::InvalidWitness("pure_infer: proj ctor ty short".into()));
                };
                cur_ty = arena.inst_at_pure(0, p, body);
            }
            for j in 0..field_idx {
                let cur_w = pure_whnf(arena, decls, &ctx.decls, cur_ty);
                let ZoleanExprKind::ForallE(_, body) = arena.exprs[cur_w as usize].kind else {
                    return Err(ZoleanError::InvalidWitness("pure_infer: proj field ty short".into()));
                };
                let pj = arena.intern_expr(ZoleanExprKind::Proj {
                    struct_id,
                    field_idx: j,
                    expr,
                });
                cur_ty = arena.inst_at_pure(0, pj, body);
            }
            let cur_w = pure_whnf(arena, decls, &ctx.decls, cur_ty);
            let ZoleanExprKind::ForallE(dom, _) = arena.exprs[cur_w as usize].kind else {
                return Err(ZoleanError::InvalidWitness("pure_infer: proj target field short".into()));
            };
            Ok(dom)
        }
        _ => Err(ZoleanError::InvalidWitness("unsupported expr in pure_infer".into())),
    }
}

// ------------------------------------------------------------------------------------------------
// 4. Search-Free `nanoda`-Style DAG-Memoized `ZoleanDerivationCompiler`
// ------------------------------------------------------------------------------------------------

type CtxId = usize;
type FactIdx = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum LocalDecl {
    CDecl { x: u32, ty: ExprId },
    LDecl { x: u32, ty: ExprId, val: ExprId },
}

impl LocalDecl {
    fn id(self) -> u32 {
        match self {
            LocalDecl::CDecl { x, .. } | LocalDecl::LDecl { x, .. } => x,
        }
    }

    fn ty(self) -> ExprId {
        match self {
            LocalDecl::CDecl { ty, .. } | LocalDecl::LDecl { ty, .. } => ty,
        }
    }
}

#[derive(Clone, Debug)]
struct CtxNode {
    fact_idx: FactIdx,
    parent: Option<CtxId>,
    decl: Option<LocalDecl>,
    next_fvar: u32,
}

/// Telemetry from compiling a Lean 4 declaration into a pruned [`ZoleanWitness`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DerivationStats {
    pub levels: usize,
    pub exprs: usize,
    pub facts_emitted_raw: usize,
    pub facts_pruned: usize,
    pub cuts: usize,
    pub def_eq_memo_hits: usize,
    pub infer_memo_hits: usize,
    pub op_keep_shortcuts: usize,
    pub fvar_bloom_shortcuts: usize,
    pub m1_prop_rewrites: usize,
    pub m1_prop_dag_hits: usize,
    pub beta_steps: usize,
    pub delta_steps: usize,
    pub zeta_steps: usize,
    pub iota_steps: usize,
    pub nat_arith_steps: usize,
    pub nat_lit_steps: usize,
    pub eta_steps: usize,
    pub proof_irrel_steps: usize,
}

/// Output of [`ZoleanDerivationCompiler::compile_theorem`].
#[derive(Clone, Debug)]
pub struct CompiledZoleanDecl {
    pub decl_name: String,
    pub env_root: BinDigest,
    pub goal_expr_hash: BinDigest,
    pub witness: ZoleanWitness,
    pub stats: DerivationStats,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum OpMemoKey {
    Op { op_tag: u8, k_or_x: u32, arg: ExprId, cut: u16, src: ExprId },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum CiteKey {
    Typing(u64, LvlId),
    Delta(u64, LvlId),
    RecSchema(u64, LvlId, u64, LvlId),
}

/// Search-free, DAG-memoized `nanoda`-style Lean 4 kernel typechecker and [`ZoleanWitness`]
/// derivation recorder.
pub struct ZoleanDerivationCompiler<'a> {
    env: &'a HolographicExportEnv,
    arena: DagArena,
    /// What the search recorded: class 0 facts have no type (`c_field == 0`) until
    /// [`elab::Elaborator`] rewrites them in [`Self::finish_pruned_multi`].
    facts: Vec<ZoleanFactStep>,
    ctxs: Vec<CtxNode>,
    ctx_nil: CtxId,
    ctx_ext_memo: HashMap<(CtxId, LocalDecl), CtxId>,
    mem_memo: HashMap<(CtxId, u32), (FactIdx, LocalDecl)>,
    op_memo: HashMap<OpMemoKey, (FactIdx, ExprId)>,
    cite_memo: HashMap<CiteKey, (FactIdx, ExprId)>,
    refl_memo: HashMap<(CtxId, ExprId), FactIdx>,
    infer_memo: HashMap<(CtxId, ExprId), (FactIdx, ExprId)>,
    whnf_core_memo: HashMap<(CtxId, ExprId), (FactIdx, ExprId)>,
    whnf_memo: HashMap<(CtxId, ExprId), (FactIdx, ExprId)>,
    def_eq_memo: HashMap<(CtxId, ExprId, ExprId), FactIdx>,
    def_eq_fail: HashSet<(CtxId, ExprId, ExprId)>,
    nat_lit_memo: HashMap<(CtxId, u64), (FactIdx, ExprId)>,
    in_proof_irrel: HashSet<(CtxId, ExprId, ExprId)>,
    used_nat_lit: bool,
    stats: DerivationStats,
}

impl<'a> ZoleanDerivationCompiler<'a> {
    pub fn new(env: &'a HolographicExportEnv) -> Self {
        let mut arena = DagArena::new();
        for (&eh, &ei) in &env.opaque_entries {
            arena.register_opaque_subterm(eh, ei, None);
        }
        let mut compiler = Self {
            env,
            arena,
            facts: Vec::new(),
            ctxs: Vec::new(),
            ctx_nil: 0,
            ctx_ext_memo: HashMap::new(),
            mem_memo: HashMap::new(),
            op_memo: HashMap::new(),
            cite_memo: HashMap::new(),
            refl_memo: HashMap::new(),
            infer_memo: HashMap::new(),
            whnf_core_memo: HashMap::new(),
            whnf_memo: HashMap::new(),
            def_eq_memo: HashMap::new(),
            def_eq_fail: HashSet::new(),
            nat_lit_memo: HashMap::new(),
            in_proof_irrel: HashSet::new(),
            used_nat_lit: false,
            stats: DerivationStats::default(),
        };
        let nil_f = compiler.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 2,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: 0,
            b_expr: 0,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: true,
            rule: ZoleanFactRule::CtxNil,
        });
        compiler.ctxs.push(CtxNode {
            fact_idx: nil_f,
            parent: None,
            decl: None,
            next_fvar: 0,
        });
        compiler.ctx_nil = 0;
        compiler
    }

    /// Compile a `#THM` (or `#DEF`) declaration from `file` against ambient `env` (`env_root_0`)
    /// into a pruned, topologically ranked [`ZoleanWitness`] ready for `ZoleanCert::prove_zklean_zk`.
    pub fn compile_theorem(
        env: &'a HolographicExportEnv,
        file: &LeanExportFile,
        decl_name: &str,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        Self::compile_theorem_with_export_port(env, file, decl_name, None)
    }

    /// Compile `decl_name` and optionally attach a salted `DRGLINK/BUS/v1` `Export` bus port
    /// committing to `goal_expr_hash` (for downstream [`ZoleanCert::prove_modus_ponens_link`]).
    pub fn compile_theorem_with_export_port(
        env: &'a HolographicExportEnv,
        file: &LeanExportFile,
        decl_name: &str,
        export_salt: Option<[u64; 4]>,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        let decl = file.find_decl(decl_name).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("declaration '{decl_name}' not found in .export"))
        })?;
        let (ty_id, val_id, lparams, is_thm) = match decl {
            ExportDecl::Thm { ty, val, lparams, .. } => (*ty, *val, lparams.as_slice(), true),
            ExportDecl::Def { ty, val, lparams, .. } => (*ty, *val, lparams.as_slice(), false),
            _ => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "declaration '{decl_name}' is not a #THM or #DEF"
                )));
            }
        };
        if !lparams.is_empty() {
            return Err(ZoleanError::InvalidWitness(format!(
                "declaration '{decl_name}' has {} universe parameters; use compile_poly_theorem",
                lparams.len()
            )));
        }
        Self::compile_poly_theorem_with_export_port(env, file, decl_name, &[], export_salt)
            .or_else(|e| {
                let _ = (ty_id, val_id, is_thm);
                Err(e)
            })
    }

    /// Compile a `#THM` (or `#DEF`) WITHOUT Multiplier M1 (`InhabitedProp` proof-object erasure
    /// and `Prop`-DAG shrinking), for exact before-vs-after A/B benchmarking against [`Self::compile_theorem`].
    pub fn compile_theorem_unoptimized_baseline(
        env: &'a HolographicExportEnv,
        file: &LeanExportFile,
        decl_name: &str,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        Self::compile_poly_theorem_with_options(env, file, decl_name, &[], None, false)
    }

    /// Compile a (possibly universe-polymorphic) `#THM` or `#DEF` instantiated at closed universe
    /// levels `lvl_args` into a standalone [`ZoleanWitness`] (with M1 `Prop`-proof erasure enabled).
    pub fn compile_poly_theorem_with_export_port(
        env: &'a HolographicExportEnv,
        file: &LeanExportFile,
        decl_name: &str,
        lvl_args: &[u64],
        export_salt: Option<[u64; 4]>,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        Self::compile_poly_theorem_with_options(env, file, decl_name, lvl_args, export_salt, true)
    }

    /// Compile a (possibly universe-polymorphic) `#THM` or `#DEF` with explicit control over
    /// Multiplier M1 (`enable_m1`: `InhabitedProp` proof-object shrinking & `Prop`-DAG quotienting).
    pub fn compile_poly_theorem_with_options(
        env: &'a HolographicExportEnv,
        file: &LeanExportFile,
        decl_name: &str,
        lvl_args: &[u64],
        export_salt: Option<[u64; 4]>,
        enable_m1: bool,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        let decl = file.find_decl(decl_name).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("declaration '{decl_name}' not found in .export"))
        })?;
        let (ty_id, val_id, lparams, is_thm) = match decl {
            ExportDecl::Thm { ty, val, lparams, .. } => (*ty, *val, lparams.as_slice(), true),
            ExportDecl::Def { ty, val, lparams, .. } => (*ty, *val, lparams.as_slice(), false),
            _ => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "declaration '{decl_name}' is not a #THM or #DEF"
                )));
            }
        };
        if lparams.len() != lvl_args.len() {
            return Err(ZoleanError::InvalidWitness(format!(
                "declaration '{decl_name}' expects {} level args, got {}",
                lparams.len(),
                lvl_args.len()
            )));
        }

        // Lower type & value into a temporary arena using `env`'s symbol table, instantiate closed
        // level params, desugar any `#EJ` inside the private proof value, optionally shrink/erase
        // private `Prop` proof subtrees via Multiplier M1, then copy into compiler.
        let mut staging = env.arena.clone();
        let raw_ty = lower_export_expr(file, ty_id, lparams, &env.name_to_const_id, &mut staging)?;
        let raw_val = lower_export_expr(file, val_id, lparams, &env.name_to_const_id, &mut staging)?;
        let subst: Vec<LvlId> = lvl_args.iter().map(|&v| staging.intern_lvl_nat(v)).collect();
        let inst_ty = staging.inst_levels_expr(raw_ty, &subst);
        let inst_val = staging.inst_levels_expr(raw_val, &subst);
        let clean_val = if expr_contains_proj(&staging, inst_val) {
            desugar_projs_in_expr(&mut staging, &env.decls, inst_val)?
        } else {
            inst_val
        };
        // The goal is the stated type with its projections as recursor applications: the form
        // `decl_type_hash_in_file` hashes.
        let inst_ty = if expr_contains_proj(&staging, inst_ty) {
            desugar_projs_in_expr(&mut staging, &env.decls, inst_ty)?
        } else {
            inst_ty
        };
        let (opt_val, m1_rewrites, m1_dag_hits) = if enable_m1 {
            let mut opt = PureM1Optimizer::new(env, &mut staging, inst_ty);
            let v = opt.optimize_root(clean_val, inst_ty);
            (v, opt.rewrites, opt.dag_hits)
        } else {
            (clean_val, 0, 0)
        };
        let staging_bloom_shortcuts = staging.fvar_bloom_shortcuts;

        let mut compiler = Self::new(env);
        compiler.stats.m1_prop_rewrites = m1_rewrites;
        compiler.stats.m1_prop_dag_hits = m1_dag_hits;
        compiler.arena.fvar_bloom_shortcuts = staging_bloom_shortcuts;
        let goal_ty = compiler.arena.copy_expr_from(&staging, inst_ty);
        let proof_val = compiler.arena.copy_expr_from(&staging, opt_val);
        compiler.compile_checked_term(decl_name, goal_ty, proof_val, is_thm, export_salt)
    }

    /// Compile a monomorphic `#THM` (or `#DEF`) from `file` against a pinned ambient `env` as a
    /// sharded `DRGLINK/BUS/v1` `.zolean` witness (`PanZk.ZkLean.ShardedProof`,
    /// `PanZk.ZkLean.AgileVerifierShards`):
    ///
    /// * Any declaration in `imported_decls` (`(name, salt)`) is imported at `EMPTY_CTX_SENTINEL`
    ///   via `R_8 sub = 3` (`BusImportHyp`) and eliminated with zero `OP` rows via `R_10 sub = 6`
    ///   (`ModusPonens` `bvarRange == 0` fast path), instead of re-proving its derivation.
    /// * Any remaining private `#DEF`s outside `env` are substituted cleanly by their lowered
    ///   closed definitions so every imported and exported proposition is closed over `env_root`.
    /// * Any remaining un-imported private `#THM`s outside `env` are bound topologically as opaque
    ///   `App(Lam(T_j, body), v_j)` closures (proved once and never unfolded).
    /// * Runs `PureM1Optimizer` (`M1` `InhabitedProp` erasure + `M6` `fvarBloom` + `M4` `Swar128`),
    ///   `Elaborator::by_substitution`, and [`ProofCompiler::compile`].
    pub fn compile_sharded_theorem(
        env: &'a HolographicExportEnv,
        file: &LeanExportFile,
        decl_name: &str,
        imported_decls: &[(&str, [u64; 4])],
        export_salt: Option<[u64; 4]>,
        enable_m1: bool,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        let decl = file.find_decl(decl_name).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("declaration '{decl_name}' not found in .export"))
        })?;
        let (ty_id, val_id, lparams, is_thm) = match decl {
            ExportDecl::Thm { ty, val, lparams, .. } => (*ty, *val, lparams.as_slice(), true),
            ExportDecl::Def { ty, val, lparams, .. } => (*ty, *val, lparams.as_slice(), false),
            _ => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "declaration '{decl_name}' is not a #THM or #DEF"
                )));
            }
        };
        if !lparams.is_empty() {
            return Err(ZoleanError::InvalidWitness(format!(
                "sharded target '{decl_name}' must be monomorphic (got {} level params)",
                lparams.len()
            )));
        }

        let mut import_set: HashSet<&str> = HashSet::with_capacity(imported_decls.len());
        for &(iname, _) in imported_decls {
            if !import_set.insert(iname) {
                return Err(ZoleanError::InvalidWitness(format!(
                    "duplicate imported shard '{iname}'"
                )));
            }
            if env.name_to_const_id.contains_key(iname) {
                return Err(ZoleanError::InvalidWitness(format!(
                    "imported shard '{iname}' is already in the ambient environment"
                )));
            }
        }

        // Collect all un-imported private `#THM`s transitively needed by `decl_name` (stopping at
        // ambient `env` constants and `imported_decls`), in strict topological dependency order.
        fn collect_priv_thms(
            env: &HolographicExportEnv,
            file: &LeanExportFile,
            import_set: &HashSet<&str>,
            root_eid: ExportExprId,
            out_thms: &mut Vec<String>,
            seen_thms: &mut HashSet<String>,
            visiting: &mut HashSet<String>,
            visited_exprs: &mut HashSet<ExportExprId>,
        ) -> Result<(), ZoleanError> {
            let mut stack = vec![root_eid];
            while let Some(eid) = stack.pop() {
                if !visited_exprs.insert(eid) {
                    continue;
                }
                let ex = file.exprs.get(&eid).ok_or_else(|| {
                    ZoleanError::InvalidWitness(format!("unknown expr id {eid} in .export"))
                })?;
                match ex {
                    ExportExpr::Const(nid, _) => {
                        let cname = file.name_str(*nid)?;
                        if env.name_to_const_id.contains_key(cname)
                            || import_set.contains(cname)
                            || seen_thms.contains(cname)
                        {
                            continue;
                        }
                        if !visiting.insert(cname.to_owned()) {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "cyclic private dependency '{cname}'"
                            )));
                        }
                        match file.find_decl(cname) {
                            Some(ExportDecl::Def { ty, val, .. }) => {
                                collect_priv_thms(
                                    env,
                                    file,
                                    import_set,
                                    *ty,
                                    out_thms,
                                    seen_thms,
                                    visiting,
                                    visited_exprs,
                                )?;
                                collect_priv_thms(
                                    env,
                                    file,
                                    import_set,
                                    *val,
                                    out_thms,
                                    seen_thms,
                                    visiting,
                                    visited_exprs,
                                )?;
                            }
                            Some(ExportDecl::Thm { ty, val, .. }) => {
                                collect_priv_thms(
                                    env,
                                    file,
                                    import_set,
                                    *ty,
                                    out_thms,
                                    seen_thms,
                                    visiting,
                                    visited_exprs,
                                )?;
                                collect_priv_thms(
                                    env,
                                    file,
                                    import_set,
                                    *val,
                                    out_thms,
                                    seen_thms,
                                    visiting,
                                    visited_exprs,
                                )?;
                                seen_thms.insert(cname.to_owned());
                                out_thms.push(cname.to_owned());
                            }
                            _ => {
                                return Err(ZoleanError::InvalidWitness(format!(
                                    "private dependency '{cname}' is missing or not a #DEF/#THM"
                                )));
                            }
                        }
                        visiting.remove(cname);
                    }
                    ExportExpr::App(f, a) => {
                        stack.push(*f);
                        stack.push(*a);
                    }
                    ExportExpr::Lam { ty, body, .. } | ExportExpr::ForallE { ty, body, .. } => {
                        stack.push(*ty);
                        stack.push(*body);
                    }
                    ExportExpr::LetE { ty, val, body, .. } => {
                        stack.push(*ty);
                        stack.push(*val);
                        stack.push(*body);
                    }
                    ExportExpr::Proj { expr, .. } => stack.push(*expr),
                    _ => {}
                }
            }
            Ok(())
        }

        #[allow(clippy::too_many_arguments)]
        fn lower_with_slots(
            env: &HolographicExportEnv,
            file: &LeanExportFile,
            eid: ExportExprId,
            lparams: &[ExportNameId],
            slots: &[String],
            depth: u64,
            arena: &mut DagArena,
            unary_nat_lits: bool,
            def_cache: &mut HashMap<String, ExprId>,
            def_visiting: &mut HashSet<String>,
            lmemo: &mut HashMap<ExportLvlId, LvlId>,
            ememo: &mut HashMap<(ExportExprId, u64), ExprId>,
            lvisiting: &mut HashSet<ExportLvlId>,
        ) -> Result<ExprId, ZoleanError> {
            if let Some(&id) = ememo.get(&(eid, depth)) {
                return Ok(id);
            }
            let ex = file.exprs.get(&eid).ok_or_else(|| {
                ZoleanError::InvalidWitness(format!("unknown expr id {eid} in .export"))
            })?;
            let res = match ex {
                ExportExpr::BVar(i) => arena.intern_expr(ZoleanExprKind::Bvar(*i)),
                ExportExpr::Sort(l) => {
                    let l2 = lower_export_level(file, *l, lparams, arena, lmemo, lvisiting)?;
                    arena.intern_expr(ZoleanExprKind::Sort(l2))
                }
                ExportExpr::Const(nid, us) => {
                    let cname = file.name_str(*nid)?;
                    if let Some(&const_id) = env.name_to_const_id.get(cname) {
                        let mut lvls = Vec::with_capacity(us.len());
                        for &u in us {
                            lvls.push(lower_export_level(file, u, lparams, arena, lmemo, lvisiting)?);
                        }
                        let ulst = arena.intern_ulst(&lvls);
                        arena.mk_const(const_id, ulst)
                    } else if let Some(j) = slots.iter().position(|s| s == cname) {
                        if !us.is_empty() {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "private theorem slot '{cname}' cannot have universe arguments"
                            )));
                        }
                        let bidx = depth + (slots.len() - 1 - j) as u64;
                        arena.intern_expr(ZoleanExprKind::Bvar(bidx))
                    } else if let Some(ExportDecl::Def {
                        val: dval,
                        lparams: dlp,
                        ..
                    }) = file.find_decl(cname)
                    {
                        if !dlp.is_empty() || !us.is_empty() {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "private #DEF '{cname}' must be monomorphic"
                            )));
                        }
                        let def_e = if let Some(&cached) = def_cache.get(cname) {
                            cached
                        } else {
                            if !def_visiting.insert(cname.to_owned()) {
                                return Err(ZoleanError::InvalidWitness(format!(
                                    "cyclic private #DEF '{cname}'"
                                )));
                            }
                            let mut sub_ememo = HashMap::new();
                            let raw_d = lower_with_slots(
                                env,
                                file,
                                *dval,
                                &[],
                                &[],
                                0,
                                arena,
                                unary_nat_lits,
                                def_cache,
                                def_visiting,
                                lmemo,
                                &mut sub_ememo,
                                lvisiting,
                            )?;
                            def_visiting.remove(cname);
                            let clean_d = if expr_contains_proj(arena, raw_d) {
                                desugar_projs_in_expr(arena, &env.decls, raw_d)?
                            } else {
                                raw_d
                            };
                            def_cache.insert(cname.to_owned(), clean_d);
                            clean_d
                        };
                        arena.lift_loose_pure(0, depth, def_e)
                    } else {
                        return Err(ZoleanError::InvalidWitness(format!(
                            "constant '{cname}' is neither in ambient env nor in shard imports/private defs"
                        )));
                    }
                }
                ExportExpr::App(f, a) => {
                    let f2 = lower_with_slots(
                        env, file, *f, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    let a2 = lower_with_slots(
                        env, file, *a, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    arena.mk_app(f2, a2)
                }
                ExportExpr::Lam { ty, body, .. } => {
                    let t2 = lower_with_slots(
                        env, file, *ty, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    let b2 = lower_with_slots(
                        env, file, *body, lparams, slots, depth + 1, arena, unary_nat_lits,
                        def_cache, def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    arena.intern_expr(ZoleanExprKind::Lam(t2, b2))
                }
                ExportExpr::ForallE { ty, body, .. } => {
                    let t2 = lower_with_slots(
                        env, file, *ty, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    let b2 = lower_with_slots(
                        env, file, *body, lparams, slots, depth + 1, arena, unary_nat_lits,
                        def_cache, def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    arena.intern_expr(ZoleanExprKind::ForallE(t2, b2))
                }
                ExportExpr::LetE { ty, val, body, .. } => {
                    let t2 = lower_with_slots(
                        env, file, *ty, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    let v2 = lower_with_slots(
                        env, file, *val, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    let b2 = lower_with_slots(
                        env, file, *body, lparams, slots, depth + 1, arena, unary_nat_lits,
                        def_cache, def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    arena.intern_expr(ZoleanExprKind::LetE(t2, v2, b2))
                }
                ExportExpr::Proj { struct_name, field_idx, expr } => {
                    let sname = file.name_str(*struct_name)?;
                    let struct_id = *env.name_to_const_id.get(sname).ok_or_else(|| {
                        ZoleanError::InvalidWitness(format!("projection struct '{sname}' not in env"))
                    })?;
                    let e2 = lower_with_slots(
                        env, file, *expr, lparams, slots, depth, arena, unary_nat_lits, def_cache,
                        def_visiting, lmemo, ememo, lvisiting,
                    )?;
                    arena.intern_expr(ZoleanExprKind::Proj {
                        struct_id,
                        field_idx: *field_idx,
                        expr: e2,
                    })
                }
                ExportExpr::LitNat(n) => {
                    if unary_nat_lits {
                        lower_nat_lit_unary(*n, &env.name_to_const_id, arena)?
                    } else {
                        lower_nat_lit_u128(*n, &env.name_to_const_id, arena)?
                    }
                }
                ExportExpr::LitStr(bytes) => lower_str_lit(bytes, &env.name_to_const_id, arena)?,
            };
            ememo.insert((eid, depth), res);
            Ok(res)
        }

        let mut priv_thms: Vec<String> = Vec::new();
        let mut seen_thms: HashSet<String> = HashSet::new();
        let mut visiting: HashSet<String> = HashSet::new();
        let mut visited_exprs: HashSet<ExportExprId> = HashSet::new();
        collect_priv_thms(
            env,
            file,
            &import_set,
            ty_id,
            &mut priv_thms,
            &mut seen_thms,
            &mut visiting,
            &mut visited_exprs,
        )?;
        collect_priv_thms(
            env,
            file,
            &import_set,
            val_id,
            &mut priv_thms,
            &mut seen_thms,
            &mut visiting,
            &mut visited_exprs,
        )?;

        let k = imported_decls.len();
        let m = priv_thms.len();
        let mut slots: Vec<String> = Vec::with_capacity(k + m);
        for &(iname, _) in imported_decls {
            slots.push(iname.to_owned());
        }
        slots.extend(priv_thms.iter().cloned());

        let unary_nat_lits = env.nat_config.is_none();
        let mut staging = env.arena.clone();
        let mut def_cache: HashMap<String, ExprId> = HashMap::new();
        let mut def_visiting: HashSet<String> = HashSet::new();
        let mut lmemo: HashMap<ExportLvlId, LvlId> = HashMap::new();
        let mut lvisiting: HashSet<ExportLvlId> = HashSet::new();

        // Lower closed imported proposition types `P_0 .. P_{k-1}` and target `goal_ty`.
        let mut import_tys_staging: Vec<ExprId> = Vec::with_capacity(k);
        for &(iname, _) in imported_decls {
            let (ity, ilp) = match file.find_decl(iname) {
                Some(ExportDecl::Thm { ty, lparams, .. })
                | Some(ExportDecl::Def { ty, lparams, .. }) => (*ty, lparams.as_slice()),
                _ => {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "imported shard '{iname}' is missing or not a #THM/#DEF"
                    )));
                }
            };
            if !ilp.is_empty() {
                return Err(ZoleanError::InvalidWitness(format!(
                    "imported shard '{iname}' must be monomorphic"
                )));
            }
            let p_e = lower_with_slots(
                env,
                file,
                ity,
                &[],
                &[],
                0,
                &mut staging,
                unary_nat_lits,
                &mut def_cache,
                &mut def_visiting,
                &mut lmemo,
                &mut HashMap::new(),
                &mut lvisiting,
            )?;
            let p_clean = if expr_contains_proj(&staging, p_e) {
                desugar_projs_in_expr(&mut staging, &env.decls, p_e)?
            } else {
                p_e
            };
            if staging.exprs[p_clean as usize].bvar_range != 0
                || staging.exprs[p_clean as usize].has_fvar
            {
                return Err(ZoleanError::InvalidWitness(format!(
                    "imported shard '{iname}' type is not closed over ambient env"
                )));
            }
            import_tys_staging.push(p_clean);
        }

        let goal_ty_raw = lower_with_slots(
            env,
            file,
            ty_id,
            &[],
            &[],
            0,
            &mut staging,
            unary_nat_lits,
            &mut def_cache,
            &mut def_visiting,
            &mut lmemo,
            &mut HashMap::new(),
            &mut lvisiting,
        )?;
        let goal_ty_staging = if expr_contains_proj(&staging, goal_ty_raw) {
            desugar_projs_in_expr(&mut staging, &env.decls, goal_ty_raw)?
        } else {
            goal_ty_raw
        };

        // Lower body under all `k + m` slots, then bind un-imported private `#THM`s via opaque
        // `App(Lam(T_j, acc), v_j)` closures and wrap imported shards as outer `Lam(P_i, ...)`.
        let mut acc = lower_with_slots(
            env,
            file,
            val_id,
            &[],
            &slots,
            0,
            &mut staging,
            unary_nat_lits,
            &mut def_cache,
            &mut def_visiting,
            &mut lmemo,
            &mut HashMap::new(),
            &mut lvisiting,
        )?;
        for j in (0..m).rev() {
            let tname = &priv_thms[j];
            let (tty, tval, tlp) = match file.find_decl(tname) {
                Some(ExportDecl::Thm { ty, val, lparams, .. }) => (*ty, *val, lparams.as_slice()),
                _ => {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "private helper '{tname}' is not a #THM"
                    )));
                }
            };
            if !tlp.is_empty() {
                return Err(ZoleanError::InvalidWitness(format!(
                    "private helper '{tname}' must be monomorphic"
                )));
            }
            let slots_j = &slots[..k + j];
            let t_e = lower_with_slots(
                env,
                file,
                tty,
                &[],
                slots_j,
                0,
                &mut staging,
                unary_nat_lits,
                &mut def_cache,
                &mut def_visiting,
                &mut lmemo,
                &mut HashMap::new(),
                &mut lvisiting,
            )?;
            let v_e = lower_with_slots(
                env,
                file,
                tval,
                &[],
                slots_j,
                0,
                &mut staging,
                unary_nat_lits,
                &mut def_cache,
                &mut def_visiting,
                &mut lmemo,
                &mut HashMap::new(),
                &mut lvisiting,
            )?;
            let lam = staging.intern_expr(ZoleanExprKind::Lam(t_e, acc));
            acc = staging.mk_app(lam, v_e);
        }
        let mut lam_ty_staging = goal_ty_staging;
        for &p_e in import_tys_staging.iter().rev() {
            acc = staging.intern_expr(ZoleanExprKind::Lam(p_e, acc));
            lam_ty_staging = staging.intern_expr(ZoleanExprKind::ForallE(p_e, lam_ty_staging));
        }

        let clean_val = if expr_contains_proj(&staging, acc) {
            desugar_projs_in_expr(&mut staging, &env.decls, acc)?
        } else {
            acc
        };
        let (opt_val, m1_rewrites, m1_dag_hits) = if enable_m1 {
            let mut opt = PureM1Optimizer::new(env, &mut staging, lam_ty_staging);
            let v = opt.optimize_root(clean_val, lam_ty_staging);
            (v, opt.rewrites, opt.dag_hits)
        } else {
            (clean_val, 0, 0)
        };
        let staging_bloom_shortcuts = staging.fvar_bloom_shortcuts;

        let mut compiler = Self::new(env);
        compiler.stats.m1_prop_rewrites = m1_rewrites;
        compiler.stats.m1_prop_dag_hits = m1_dag_hits;
        compiler.arena.fvar_bloom_shortcuts = staging_bloom_shortcuts;

        let goal_ty = compiler.arena.copy_expr_from(&staging, goal_ty_staging);
        let lam_ty = compiler.arena.copy_expr_from(&staging, lam_ty_staging);
        let proof_val = compiler.arena.copy_expr_from(&staging, opt_val);
        let import_tys: Vec<ExprId> = import_tys_staging
            .iter()
            .map(|&p| compiler.arena.copy_expr_from(&staging, p))
            .collect();

        // 1. Verify `goal_ty : Prop` (when `is_thm`) and `lam_ty : Sort u`.
        let (_ty_sort_f, sort_u) = compiler.ensure_sort(compiler.ctx_nil, goal_ty)?;
        if is_thm {
            let al = compiler.arena.levels[sort_u as usize];
            if al.has_param || al.lval != 0 {
                return Err(ZoleanError::InvalidWitness(format!(
                    "theorem '{decl_name}' type is not a Prop (sort level {})",
                    al.lval
                )));
            }
        }
        if !import_tys.is_empty() {
            let _ = compiler.ensure_sort(compiler.ctx_nil, lam_ty)?;
        }

        // 2. Prove `[] ⊢ proof_val : P_0 → ... → P_{k-1} → goal_ty` and close to `EMPTY_CTX_SENTINEL`.
        let (val_ty_f, inferred_ty) = compiler.infer_type(compiler.ctx_nil, proof_val)?;
        let conv_f = compiler.is_def_eq(compiler.ctx_nil, inferred_ty, lam_ty)?;
        let typed_f = compiler.emit_ty_conv(compiler.ctx_nil, val_ty_f, conv_f);
        let nil_fact = compiler.ctxs[compiler.ctx_nil].fact_idx;
        let mut cur_fact = compiler.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: proof_val,
            b_expr: lam_ty,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct {
                sub: 4,
                p1: Some(typed_f),
                p2: Some(nil_fact),
            },
        });
        let mut cur_term = proof_val;

        // 3. Discharge each imported shard in 2 rows (`R_8 sub=3` BusImportHyp + `R_10 sub=6`
        //    0-OP `ModusPonens` fast path since every `tail_tys[i + 1]` is closed!).
        let mut tail_tys = vec![0u32; k + 1];
        tail_tys[k] = goal_ty;
        for i in (0..k).rev() {
            tail_tys[i] = compiler
                .arena
                .intern_expr(ZoleanExprKind::ForallE(import_tys[i], tail_tys[i + 1]));
        }

        let mut bus_ports = Vec::with_capacity(k + usize::from(export_salt.is_some()));
        for (i, &(_, salt)) in imported_decls.iter().enumerate() {
            let p_ty = import_tys[i];
            let p_hash256 = compiler.arena.exprs[p_ty as usize].hash256;
            bus_ports.push(ZoleanBusWitness {
                direction: BusPortDir::ImportHyp,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: p_hash256,
                salt,
            });
            let h_expr = compiler
                .arena
                .intern_expr(ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE) + i as u64));
            let imp_fact = compiler.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: h_expr,
                b_expr: p_ty,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BusImportHyp {
                    port_idx: i,
                    schema: ZOLEAN_PROP_BUS_SCHEMA,
                },
            });
            let app_expr = compiler.arena.mk_app(cur_term, h_expr);
            let next_ty = tail_tys[i + 1];
            let pi_ty = tail_tys[i];
            cur_fact = compiler.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 1,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: 0,
                a_expr: app_expr,
                b_expr: next_ty,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 6,
                    lift_on_inst_eq: false,
                    p1: Some(cur_fact),
                    p2: Some(imp_fact),
                    p3: None,
                    e1: app_expr,
                    e2: Some(next_ty),
                    e3: Some(pi_ty),
                    l1: None,
                    l2: None,
                },
            });
            cur_term = app_expr;
        }

        let goal_hash256 = compiler.arena.exprs[goal_ty as usize].hash256;
        let goal_expr_hash = compiler.arena.exprs[goal_ty as usize].digest48;
        if let Some(salt) = export_salt {
            bus_ports.push(ZoleanBusWitness {
                direction: BusPortDir::Export,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: goal_hash256,
                salt,
            });
        }

        let env_root = compiler.env.env_root();
        let (witness, mut stats) = compiler.finish_pruned(cur_fact, goal_ty, bus_ports)?;
        let (witness, _pc_stats) = ProofCompiler::new().compile_owned(&env.holo, witness)?;
        stats.levels = witness.levels.len();
        stats.exprs = witness.exprs.len();
        stats.facts_pruned = witness.facts.len();
        Ok(CompiledZoleanDecl {
            decl_name: decl_name.to_owned(),
            env_root,
            goal_expr_hash,
            witness,
            stats,
        })
    }

    /// Compile an already-lowered `(goal_ty, proof_val)` pair in this compiler's [`DagArena`].
    pub fn compile_checked_term(
        mut self,
        decl_name: &str,
        goal_ty: ExprId,
        proof_val: ExprId,
        require_prop: bool,
        export_salt: Option<[u64; 4]>,
    ) -> Result<CompiledZoleanDecl, ZoleanError> {
        // 1. Verify `goal_ty : Sort u` (and `u == 0` when `require_prop`, matching Lean 4 `#THM`).
        let (_ty_sort_f, sort_u) = self.ensure_sort(self.ctx_nil, goal_ty)?;
        if require_prop {
            let al = self.arena.levels[sort_u as usize];
            if al.has_param || al.lval != 0 {
                return Err(ZoleanError::InvalidWitness(format!(
                    "theorem '{decl_name}' type is not a Prop (sort level {})",
                    al.lval
                )));
            }
        }

        // 2. Infer type of `proof_val` and convert to `goal_ty` via deterministic DAG-memoized `is_def_eq`.
        let (val_ty_f, inferred_ty) = self.infer_type(self.ctx_nil, proof_val)?;
        let conv_f = self.is_def_eq(self.ctx_nil, inferred_ty, goal_ty)?;
        let typed_f = self.emit_ty_conv(self.ctx_nil, val_ty_f, conv_f);

        // 3. Close empty context (`R_9 sub=4: CloseEmptyCtx`) for `R_0: zklean_root`.
        let nil_fact = self.ctxs[self.ctx_nil].fact_idx;
        let goal_fact = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: proof_val,
            b_expr: goal_ty,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct {
                sub: 4,
                p1: Some(typed_f),
                p2: Some(nil_fact),
            },
        });

        let goal_hash256 = self.arena.exprs[goal_ty as usize].hash256;
        let goal_expr_hash = self.arena.exprs[goal_ty as usize].digest48;
        let bus_ports = match export_salt {
            None => Vec::new(),
            Some(salt) => vec![ZoleanBusWitness {
                direction: BusPortDir::Export,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: goal_hash256,
                salt,
            }],
        };

        let env_root = self.env.env_root();
        let (witness, stats) = self.finish_pruned(goal_fact, goal_ty, bus_ports)?;
        Ok(CompiledZoleanDecl {
            decl_name: decl_name.to_owned(),
            env_root,
            goal_expr_hash,
            witness,
            stats,
        })
    }

    // ---- Low-level fact emitters (strict topological order: rank = idx + 1) ----

    fn push_fact(&mut self, mut step: ZoleanFactStep) -> FactIdx {
        let idx = self.facts.len();
        step.rank = (idx + 1) as u32;
        self.facts.push(step);
        idx
    }

    fn ctx_fact(&self, ctx: CtxId) -> FactIdx {
        self.ctxs[ctx].fact_idx
    }

    fn push_cdecl(&mut self, ctx: CtxId, ty: ExprId) -> (CtxId, u32) {
        let x = self.ctxs[ctx].next_fvar;
        let decl = LocalDecl::CDecl { x, ty };
        if let Some(&cid) = self.ctx_ext_memo.get(&(ctx, decl)) {
            return (cid, x);
        }
        let parent_f = self.ctxs[ctx].fact_idx;
        let f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 2,
            n3_or_cut: 1,
            op_tag: 0,
            g_ctx: parent_f as u32,
            c_field: 0,
            a_expr: ty,
            b_expr: 0,
            f3_lo: x,
            f3_hi: x + 1,
            force_cut: true,
            rule: ZoleanFactRule::CtxDecl { parent_fact: parent_f },
        });
        let cid = self.ctxs.len();
        self.ctxs.push(CtxNode {
            fact_idx: f,
            parent: Some(ctx),
            decl: Some(decl),
            next_fvar: x + 1,
        });
        self.ctx_ext_memo.insert((ctx, decl), cid);
        (cid, x)
    }

    fn push_ldecl(&mut self, ctx: CtxId, ty: ExprId, val: ExprId) -> (CtxId, u32) {
        let x = self.ctxs[ctx].next_fvar;
        let decl = LocalDecl::LDecl { x, ty, val };
        if let Some(&cid) = self.ctx_ext_memo.get(&(ctx, decl)) {
            return (cid, x);
        }
        let parent_f = self.ctxs[ctx].fact_idx;
        let f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 2,
            n3_or_cut: 2,
            op_tag: 0,
            g_ctx: parent_f as u32,
            c_field: 0,
            a_expr: ty,
            b_expr: val,
            f3_lo: x,
            f3_hi: x + 1,
            force_cut: true,
            rule: ZoleanFactRule::CtxDecl { parent_fact: parent_f },
        });
        let cid = self.ctxs.len();
        self.ctxs.push(CtxNode {
            fact_idx: f,
            parent: Some(ctx),
            decl: Some(decl),
            next_fvar: x + 1,
        });
        self.ctx_ext_memo.insert((ctx, decl), cid);
        (cid, x)
    }

    fn lookup_ctx_decl(&self, mut ctx: CtxId, x: u32) -> Option<LocalDecl> {
        loop {
            let node = &self.ctxs[ctx];
            if let Some(d) = node.decl {
                if d.id() == x {
                    return Some(d);
                }
            }
            ctx = node.parent?;
        }
    }

    fn emit_mem(&mut self, ctx: CtxId, x: u32) -> Result<(FactIdx, LocalDecl), ZoleanError> {
        if let Some(&res) = self.mem_memo.get(&(ctx, x)) {
            return Ok(res);
        }
        let node = self.ctxs[ctx].clone();
        let Some(d) = node.decl else {
            return Err(ZoleanError::InvalidWitness(format!("unbound fvar {x} in context")));
        };
        let cf = node.fact_idx;
        let res = if d.id() == x {
            let (a_e, b_e, kind_u32) = match d {
                LocalDecl::CDecl { ty, .. } => (ty, 0, 1u32),
                LocalDecl::LDecl { ty, val, .. } => (ty, val, 2u32),
            };
            let f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 3,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: cf as u32,
                c_field: 0,
                a_expr: a_e,
                b_expr: b_e,
                f3_lo: x,
                f3_hi: kind_u32,
                force_cut: false,
                rule: ZoleanFactRule::MemHere { ctx_fact: cf },
            });
            (f, d)
        } else {
            let parent = node.parent.expect("non-nil ctx has parent");
            let (prev_f, found) = self.emit_mem(parent, x)?;
            let prev = &self.facts[prev_f];
            let (a_e, b_e, f3_hi) = (prev.a_expr, prev.b_expr, prev.f3_hi);
            let f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 3,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: cf as u32,
                c_field: 0,
                a_expr: a_e,
                b_expr: b_e,
                f3_lo: x,
                f3_hi,
                force_cut: false,
                rule: ZoleanFactRule::MemThere { ctx_fact: cf, prev_mem: prev_f },
            });
            (f, found)
        };
        self.mem_memo.insert((ctx, x), res);
        Ok(res)
    }

    fn emit_refl(&mut self, ctx: CtxId, e: ExprId) -> FactIdx {
        if let Some(&f) = self.refl_memo.get(&(ctx, e)) {
            return f;
        }
        let cf = self.ctx_fact(ctx);
        let f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: e,
            b_expr: e,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(cf), p2: None },
        });
        self.refl_memo.insert((ctx, e), f);
        f
    }

    fn emit_symm(&mut self, ctx: CtxId, p: FactIdx) -> FactIdx {
        let (a, b) = (self.facts[p].a_expr, self.facts[p].b_expr);
        if a == b {
            return p;
        }
        let cf = self.ctx_fact(ctx);
        self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: b,
            b_expr: a,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 1, p1: Some(p), p2: None },
        })
    }

    fn emit_trans(&mut self, ctx: CtxId, p1: FactIdx, p2: FactIdx) -> FactIdx {
        let (a1, b1) = (self.facts[p1].a_expr, self.facts[p1].b_expr);
        let (a2, b2) = (self.facts[p2].a_expr, self.facts[p2].b_expr);
        debug_assert_eq!(b1, a2, "emit_trans endpoints mismatch");
        if a1 == b1 {
            return p2;
        }
        if a2 == b2 {
            return p1;
        }
        let cf = self.ctx_fact(ctx);
        self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: a1,
            b_expr: b2,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 2, p1: Some(p1), p2: Some(p2) },
        })
    }

    fn emit_ty_conv(&mut self, ctx: CtxId, ty_p: FactIdx, conv_p: FactIdx) -> FactIdx {
        let (e, ty_a) = (self.facts[ty_p].a_expr, self.facts[ty_p].b_expr);
        let (ca, cb) = (self.facts[conv_p].a_expr, self.facts[conv_p].b_expr);
        debug_assert_eq!(ty_a, ca, "emit_ty_conv type mismatch");
        if ca == cb {
            return ty_p;
        }
        let cf = self.ctx_fact(ctx);
        self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: e,
            b_expr: cb,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 3, p1: Some(ty_p), p2: Some(conv_p) },
        })
    }

    fn emit_cong_app(&mut self, ctx: CtxId, pf_f: FactIdx, pf_a: FactIdx) -> FactIdx {
        let (f1, f2) = (self.facts[pf_f].a_expr, self.facts[pf_f].b_expr);
        let (a1, a2) = (self.facts[pf_a].a_expr, self.facts[pf_a].b_expr);
        let lhs = self.arena.mk_app(f1, a1);
        let rhs = self.arena.mk_app(f2, a2);
        if lhs == rhs {
            return self.emit_refl(ctx, lhs);
        }
        let cf = self.ctx_fact(ctx);
        self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: lhs,
            b_expr: rhs,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 0,
                lift_on_inst_eq: false,
                p1: Some(pf_f),
                p2: Some(pf_a),
                p3: None,
                e1: lhs,
                e2: Some(rhs),
                e3: None,
                l1: None,
                l2: None,
            },
        })
    }

    fn emit_cong_spine(&mut self, ctx: CtxId, mut pf: FactIdx, extra_args: &[ExprId]) -> FactIdx {
        for &a in extra_args {
            let ra = self.emit_refl(ctx, a);
            pf = self.emit_cong_app(ctx, pf, ra);
        }
        pf
    }

    fn emit_op(
        &mut self,
        op_tag: u8,
        k_or_x: u32,
        arg: ExprId,
        cut: u16,
        src: ExprId,
    ) -> (FactIdx, ExprId) {
        let key = OpMemoKey::Op { op_tag, k_or_x, arg, cut, src };
        if let Some(&res) = self.op_memo.get(&key) {
            return res;
        }
        let ae = self.arena.exprs[src as usize];

        // O(1) `OpKeep` (`R_10 sub=7`): closed / out-of-range / opaque subterms bypass interior AST!
        let keep = match op_tag {
            0 | 1 => ae.bvar_range <= cut,
            2 => !ae.has_fvar || ae.fvb <= k_or_x,
            3 => !ae.has_lparam,
            _ => false,
        };
        if keep {
            self.stats.op_keep_shortcuts += 1;
            let f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 4,
                n3_or_cut: cut,
                op_tag,
                g_ctx: EMPTY_CTX_SENTINEL,
                c_field: arg,
                a_expr: src,
                b_expr: src,
                f3_lo: k_or_x,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 7,
                    lift_on_inst_eq: false,
                    p1: None,
                    p2: None,
                    p3: None,
                    e1: src,
                    e2: None,
                    e3: None,
                    l1: None,
                    l2: None,
                },
            });
            self.op_memo.insert(key, (f, src));
            return (f, src);
        }

        // Leaf & compound cases (`R_10 sub=8` / `sub=9`):
        let res = match ae.kind {
            ZoleanExprKind::Bvar(i) => {
                let (dst, lift_on_eq, p1) = match op_tag {
                    0 => {
                        if i < cut as u64 {
                            (src, false, None)
                        } else if i == cut as u64 {
                            if cut == 0 {
                                (arg, false, None)
                            } else {
                                let (lp, lifted) = self.emit_op(1, cut as u32, 0, 0, arg);
                                (lifted, true, Some(lp))
                            }
                        } else {
                            (self.arena.intern_expr(ZoleanExprKind::Bvar(i - 1)), false, None)
                        }
                    }
                    1 => {
                        if i < cut as u64 {
                            (src, false, None)
                        } else {
                            (
                                self.arena.intern_expr(ZoleanExprKind::Bvar(i + k_or_x as u64)),
                                false,
                                None,
                            )
                        }
                    }
                    _ => (src, false, None),
                };
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 8,
                        lift_on_inst_eq: lift_on_eq,
                        p1,
                        p2: None,
                        p3: None,
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            ZoleanExprKind::Fvar(y) => {
                let dst = if op_tag == 2 && y == k_or_x as u64 {
                    self.arena.intern_expr(ZoleanExprKind::Bvar(cut as u64))
                } else {
                    src
                };
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 8,
                        lift_on_inst_eq: false,
                        p1: None,
                        p2: None,
                        p3: None,
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            ZoleanExprKind::App(f_e, a_e) => {
                let (p1, f2) = self.emit_op(op_tag, k_or_x, arg, cut, f_e);
                let (p2, a2) = self.emit_op(op_tag, k_or_x, arg, cut, a_e);
                let dst = self.arena.mk_app(f2, a2);
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 9,
                        lift_on_inst_eq: false,
                        p1: Some(p1),
                        p2: Some(p2),
                        p3: None,
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            ZoleanExprKind::Lam(t_e, b_e) => {
                let (p1, t2) = self.emit_op(op_tag, k_or_x, arg, cut, t_e);
                let (p2, b2) = self.emit_op(op_tag, k_or_x, arg, cut + 1, b_e);
                let dst = self.arena.intern_expr(ZoleanExprKind::Lam(t2, b2));
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 9,
                        lift_on_inst_eq: false,
                        p1: Some(p1),
                        p2: Some(p2),
                        p3: None,
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            ZoleanExprKind::ForallE(t_e, b_e) => {
                let (p1, t2) = self.emit_op(op_tag, k_or_x, arg, cut, t_e);
                let (p2, b2) = self.emit_op(op_tag, k_or_x, arg, cut + 1, b_e);
                let dst = self.arena.intern_expr(ZoleanExprKind::ForallE(t2, b2));
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 9,
                        lift_on_inst_eq: false,
                        p1: Some(p1),
                        p2: Some(p2),
                        p3: None,
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            ZoleanExprKind::LetE(t_e, v_e, b_e) => {
                let (p1, t2) = self.emit_op(op_tag, k_or_x, arg, cut, t_e);
                let (p2, v2) = self.emit_op(op_tag, k_or_x, arg, cut, v_e);
                let (p3, b2) = self.emit_op(op_tag, k_or_x, arg, cut + 1, b_e);
                let dst = self.arena.intern_expr(ZoleanExprKind::LetE(t2, v2, b2));
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 9,
                        lift_on_inst_eq: false,
                        p1: Some(p1),
                        p2: Some(p2),
                        p3: Some(p3),
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            ZoleanExprKind::Proj { struct_id, field_idx, expr: x_e } => {
                let (p1, x2) = self.emit_op(op_tag, k_or_x, arg, cut, x_e);
                let dst = self.arena.intern_expr(ZoleanExprKind::Proj {
                    struct_id,
                    field_idx,
                    expr: x2,
                });
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 4,
                    n3_or_cut: cut,
                    op_tag,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: arg,
                    a_expr: src,
                    b_expr: dst,
                    f3_lo: k_or_x,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 9,
                        lift_on_inst_eq: false,
                        p1: Some(p1),
                        p2: None,
                        p3: None,
                        e1: src,
                        e2: Some(dst),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, dst)
            }
            _ => unreachable!("non-compound leaves handled by OpKeep"),
        };
        self.op_memo.insert(key, res);
        res
    }

    fn emit_inst(&mut self, arg: ExprId, body: ExprId) -> (FactIdx, ExprId) {
        self.emit_op(0, 0, arg, 0, body)
    }

    fn emit_lift(&mut self, cut: u16, k: u32, e: ExprId) -> (FactIdx, ExprId) {
        self.emit_op(1, k, 0, cut, e)
    }

    fn emit_abstract(&mut self, x: u32, e: ExprId) -> (FactIdx, ExprId) {
        self.emit_op(2, x, 0, 0, e)
    }

    // ---- Environment Citations (`R_8`: `CiteTyping`, `CiteDelta`, `CiteRecSchema`) ----

    fn closed_ulst_vals(&self, ulst: LvlId) -> Result<Vec<u64>, ZoleanError> {
        if self.arena.levels[ulst as usize].has_param {
            return Err(ZoleanError::InvalidWitness(
                "non-closed universe parameter in closed ZkLean derivation".into(),
            ));
        }
        Ok(self
            .arena
            .ulst_to_vec(ulst)
            .into_iter()
            .map(|l| self.arena.levels[l as usize].lval)
            .collect())
    }

    fn canonicalize_const_ulst(
        &mut self,
        ctx: CtxId,
        const_e: ExprId,
        const_id: u64,
        ulst: LvlId,
    ) -> Result<(Option<FactIdx>, ExprId, LvlId, Vec<u64>), ZoleanError> {
        let vals = self.closed_ulst_vals(ulst)?;
        let canon_lvls: Vec<LvlId> = vals.iter().map(|&v| self.arena.intern_lvl_nat(v)).collect();
        let canon_ulst = self.arena.intern_ulst(&canon_lvls);
        if canon_ulst == ulst {
            return Ok((None, const_e, ulst, vals));
        }
        let canon_e = self.arena.mk_const(const_id, canon_ulst);
        let cf = self.ctx_fact(ctx);
        let eq_f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: const_e,
            b_expr: canon_e,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 2,
                lift_on_inst_eq: false,
                p1: Some(cf),
                p2: None,
                p3: None,
                e1: const_e,
                e2: Some(canon_e),
                e3: None,
                l1: Some(ulst),
                l2: Some(canon_ulst),
            },
        });
        Ok((Some(eq_f), canon_e, canon_ulst, vals))
    }

    fn emit_cite_typing(
        &mut self,
        const_id: u64,
        canon_ulst: LvlId,
        vals: &[u64],
    ) -> Result<(FactIdx, ExprId), ZoleanError> {
        let key = CiteKey::Typing(const_id, canon_ulst);
        if let Some(&res) = self.cite_memo.get(&key) {
            return Ok(res);
        }
        let tref = self.env.typing_table.get(&(const_id, vals.to_vec())).ok_or_else(|| {
            let nm = self.env.const_name(const_id).unwrap_or("<unknown>");
            ZoleanError::InvalidWitness(format!(
                "missing HolographicEnv DeclTyping for '{nm}' at levels {vals:?}"
            ))
        })?;
        let const_e = self.arena.mk_const(const_id, canon_ulst);
        let ty_e = self.arena.copy_expr_from(&self.env.arena, tref.inst_ty);
        let f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 8,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: const_e,
            b_expr: ty_e,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CiteEnv {
                sub: 0,
                decl_kind: tref.decl_kind,
                env_idx: tref.env_idx,
                raw_hash: tref.raw_hash,
                poly_prem: None,
            },
        });
        self.cite_memo.insert(key, (f, ty_e));
        Ok((f, ty_e))
    }

    fn emit_cite_delta(
        &mut self,
        const_id: u64,
        canon_ulst: LvlId,
        vals: &[u64],
    ) -> Result<(FactIdx, ExprId), ZoleanError> {
        let key = CiteKey::Delta(const_id, canon_ulst);
        if let Some(&res) = self.cite_memo.get(&key) {
            return Ok(res);
        }
        let dref = self.env.delta_table.get(&(const_id, vals.to_vec())).ok_or_else(|| {
            let nm = self.env.const_name(const_id).unwrap_or("<unknown>");
            ZoleanError::InvalidWitness(format!(
                "missing HolographicEnv DeclDelta for '{nm}' at levels {vals:?}"
            ))
        })?;
        let const_e = self.arena.mk_const(const_id, canon_ulst);
        let val_e = self.arena.copy_expr_from(&self.env.arena, dref.inst_val);
        let f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 7,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: const_e,
            b_expr: val_e,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CiteEnv {
                sub: 1,
                decl_kind: ZoleanDeclKind::Defn,
                env_idx: dref.env_idx,
                raw_hash: dref.raw_hash,
                poly_prem: None,
            },
        });
        self.cite_memo.insert(key, (f, val_e));
        Ok((f, val_e))
    }

    fn emit_cite_rec_schema(
        &mut self,
        rec_id: u64,
        canon_rec_ulst: LvlId,
        rec_vals: &[u64],
        ctor_id: u64,
        ctor_ulst: LvlId,
    ) -> Result<(FactIdx, ExprId, EnvRecRuleRef), ZoleanError> {
        let rref = *self
            .env
            .rec_rule_table
            .get(&(rec_id, rec_vals.to_vec(), ctor_id))
            .ok_or_else(|| {
                let rnm = self.env.const_name(rec_id).unwrap_or("<rec>");
                let cnm = self.env.const_name(ctor_id).unwrap_or("<ctor>");
                ZoleanError::InvalidWitness(format!(
                    "missing HolographicEnv RecRuleSchema for ({rnm}.{rec_vals:?}, {cnm})"
                ))
            })?;
        let key = CiteKey::RecSchema(rec_id, canon_rec_ulst, ctor_id, ctor_ulst);
        if let Some(&(f, rhs_e)) = self.cite_memo.get(&key) {
            return Ok((f, rhs_e, rref));
        }
        let rec_e = self.arena.mk_const(rec_id, canon_rec_ulst);
        let ctor_e = self.arena.mk_const(ctor_id, ctor_ulst);
        let rhs_e = self.arena.copy_expr_from(&self.env.arena, rref.inst_rhs);
        let f3_lo = (rref.n_before_major as u32) | ((rref.n_ctor_args as u32) << 16);
        let f3_hi = (rref.n_keep_pre as u32) | ((rref.n_drop_params as u32) << 16);
        let f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 6,
            n3_or_cut: rref.n_keep_pre,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: ctor_e,
            a_expr: rec_e,
            b_expr: rhs_e,
            f3_lo,
            f3_hi,
            force_cut: false,
            rule: ZoleanFactRule::CiteEnv {
                sub: 2,
                decl_kind: ZoleanDeclKind::Rec,
                env_idx: rref.env_idx,
                raw_hash: rref.raw_rhs_hash,
                poly_prem: None,
            },
        });
        self.cite_memo.insert(key, (f, rhs_e));
        Ok((f, rhs_e, rref))
    }

    // ---- Type Inference (`infer_type`, DAG-memoized) ----

    fn ensure_sort(&mut self, ctx: CtxId, e: ExprId) -> Result<(FactIdx, LvlId), ZoleanError> {
        let (ty_f, ty) = self.infer_type(ctx, e)?;
        let (conv_f, ty_w) = self.whnf(ctx, ty)?;
        let ZoleanExprKind::Sort(u) = self.arena.exprs[ty_w as usize].kind else {
            return Err(ZoleanError::InvalidWitness(
                "expected expression to have a Sort type".into(),
            ));
        };
        let f = self.emit_ty_conv(ctx, ty_f, conv_f);
        Ok((f, u))
    }

    fn infer_type(&mut self, ctx: CtxId, e: ExprId) -> Result<(FactIdx, ExprId), ZoleanError> {
        if let Some(&res) = self.infer_memo.get(&(ctx, e)) {
            self.stats.infer_memo_hits += 1;
            return Ok(res);
        }
        let cf = self.ctx_fact(ctx);
        let res = match self.arena.exprs[e as usize].kind {
            ZoleanExprKind::Bvar(i) => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "loose bound variable bvar({i}) during type inference"
                )));
            }
            ZoleanExprKind::Fvar(x) => {
                let (mem_f, decl) = self.emit_mem(ctx, x as u32)?;
                let ty = decl.ty();
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: ty,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 4,
                        lift_on_inst_eq: false,
                        p1: Some(mem_f),
                        p2: None,
                        p3: None,
                        e1: e,
                        e2: None,
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, ty)
            }
            ZoleanExprKind::Sort(u) => {
                let su = self.arena.intern_lvl(ZoleanLevelKind::Succ(u));
                let res_e = self.arena.intern_expr(ZoleanExprKind::Sort(su));
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: res_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 3,
                        lift_on_inst_eq: false,
                        p1: Some(cf),
                        p2: None,
                        p3: None,
                        e1: e,
                        e2: Some(res_e),
                        e3: None,
                        l1: Some(u),
                        l2: Some(su),
                    },
                });
                (f, res_e)
            }
            ZoleanExprKind::Const { const_id, ulst, .. } => {
                let vals = self.closed_ulst_vals(ulst)?;
                let canon_lvls: Vec<LvlId> =
                    vals.iter().map(|&v| self.arena.intern_lvl_nat(v)).collect();
                let canon_ulst = self.arena.intern_ulst(&canon_lvls);
                let (cite_f, ty_e) = if canon_ulst == ulst {
                    self.emit_cite_typing(const_id, canon_ulst, &vals)?
                } else {
                    // Non-canonical closed universe list (e.g. `Const c [max 1 0]`):
                    // emit `R_8` `CiteEnvCanon` so `R_16` proves `ulst ≡ canon_ulst` elementwise,
                    // `EnvRoot` authenticates `(const_id, canon_ulst, ty_e)`, and the resulting
                    // typing fact directly types the ORIGINAL expression `a_expr = e`!
                    let tref = self.env.typing_table.get(&(const_id, vals.clone())).ok_or_else(|| {
                        let nm = self.env.const_name(const_id).unwrap_or("<unknown>");
                        ZoleanError::InvalidWitness(format!(
                            "missing HolographicEnv DeclTyping for '{nm}' at levels {vals:?}"
                        ))
                    })?;
                    let ty_e = self.arena.copy_expr_from(&self.env.arena, tref.inst_ty);
                    let cf_cite = self.push_fact(ZoleanFactStep {
                        rank: 0,
                        cls: 8,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: 0,
                        a_expr: e,
                        b_expr: ty_e,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::CiteEnvCanon {
                            sub: 0,
                            decl_kind: tref.decl_kind,
                            env_idx: tref.env_idx,
                            raw_hash: tref.raw_hash,
                            canon_ulst,
                        },
                    });
                    (cf_cite, ty_e)
                };
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: ty_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(cite_f), p2: Some(cf) },
                });
                (f, ty_e)
            }
            ZoleanExprKind::LitNat(_) => {
                let (_, [nat_id, _, _, _, _]) = self.env.nat_config.ok_or_else(|| {
                    ZoleanError::InvalidWitness("NatConfig missing in HolographicEnv for LitNat".into())
                })?;
                self.used_nat_lit = true;
                let nil = self.arena.nil_ulst;
                let nat_e = self.arena.mk_const(nat_id, nil);
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: nat_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 5,
                        lift_on_inst_eq: false,
                        p1: Some(cf),
                        p2: None,
                        p3: None,
                        e1: e,
                        e2: Some(nat_e),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                });
                (f, nat_e)
            }
            ZoleanExprKind::App(f_e, a_e) => {
                let (f_ty_f, f_ty) = self.infer_type(ctx, f_e)?;
                let (f_conv, pi_e) = self.whnf(ctx, f_ty)?;
                let ZoleanExprKind::ForallE(pi_dom, pi_body) = self.arena.exprs[pi_e as usize].kind else {
                    return Err(ZoleanError::InvalidWitness(
                        "application head does not have a function (Pi) type".into(),
                    ));
                };
                let f_pi_f = self.emit_ty_conv(ctx, f_ty_f, f_conv);
                let (a_ty_f, a_ty) = self.infer_type(ctx, a_e)?;
                let dom_conv = self.is_def_eq(ctx, a_ty, pi_dom)?;
                let a_dom_f = self.emit_ty_conv(ctx, a_ty_f, dom_conv);
                let (p3, res_ty) = if self.arena.exprs[pi_body as usize].bvar_range == 0 {
                    // O(1) `ModusPonens` fast path (`bvarRange == 0`, zero substitution rows!)
                    (None, pi_body)
                } else {
                    let (op_f, res) = self.emit_inst(a_e, pi_body);
                    (Some(op_f), res)
                };
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: res_ty,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 6,
                        lift_on_inst_eq: false,
                        p1: Some(f_pi_f),
                        p2: Some(a_dom_f),
                        p3,
                        e1: e,
                        e2: Some(pi_body),
                        e3: Some(pi_e),
                        l1: None,
                        l2: None,
                    },
                });
                (f, res_ty)
            }
            ZoleanExprKind::Lam(dom, body_bvar) => {
                let (dom_sort_f, _) = self.ensure_sort(ctx, dom)?;
                let sort_a_e = self.facts[dom_sort_f].b_expr;
                let (ctx2, x) = self.push_cdecl(ctx, dom);
                let ctx2_f = self.ctx_fact(ctx2);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body_bvar);
                let (body_ty_f, body_ty) = self.infer_type(ctx2, body_open)?;
                let (abs_b_f, b_back) = self.emit_abstract(x, body_open);
                debug_assert_eq!(b_back, body_bvar);
                let (abs_ty_f, body_ty_abs) = self.emit_abstract(x, body_ty);
                let pi_ty = self.arena.intern_expr(ZoleanExprKind::ForallE(dom, body_ty_abs));
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: pi_ty,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::BindIota {
                        sub: 7,
                        prems: [
                            Some(dom_sort_f),
                            Some(ctx2_f),
                            Some(body_ty_f),
                            Some(abs_b_f),
                            Some(abs_ty_f),
                            None,
                            None,
                        ],
                        step_arg_expr: None,
                        e1: Some(e),
                        e2: Some(sort_a_e),
                        e3: Some(pi_ty),
                        l_or_e4: None,
                        imax_lvl: None,
                    },
                });
                (f, pi_ty)
            }
            ZoleanExprKind::ForallE(dom, body_bvar) => {
                let (dom_sort_f, u) = self.ensure_sort(ctx, dom)?;
                let sort_a_e = self.facts[dom_sort_f].b_expr;
                let (ctx2, x) = self.push_cdecl(ctx, dom);
                let ctx2_f = self.ctx_fact(ctx2);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body_bvar);
                let (body_sort_f, v) = self.ensure_sort(ctx2, body_open)?;
                let sort_b_e = self.facts[body_sort_f].b_expr;
                let (abs_b_f, b_back) = self.emit_abstract(x, body_open);
                debug_assert_eq!(b_back, body_bvar);
                let imax_l = self.arena.intern_lvl(ZoleanLevelKind::Imax(u, v));
                let res_sort = self.arena.intern_expr(ZoleanExprKind::Sort(imax_l));
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: res_sort,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::BindIota {
                        sub: 8,
                        prems: [
                            Some(dom_sort_f),
                            Some(ctx2_f),
                            Some(body_sort_f),
                            Some(abs_b_f),
                            None,
                            None,
                            None,
                        ],
                        step_arg_expr: None,
                        e1: Some(e),
                        e2: Some(sort_a_e),
                        e3: Some(res_sort),
                        l_or_e4: Some((sort_b_e, false)),
                        imax_lvl: Some(imax_l),
                    },
                });
                (f, res_sort)
            }
            ZoleanExprKind::LetE(ty, val, body_bvar) => {
                let (ty_sort_f, _) = self.ensure_sort(ctx, ty)?;
                let sort_a_e = self.facts[ty_sort_f].b_expr;
                let (val_ty_f, val_ty) = self.infer_type(ctx, val)?;
                let val_conv = self.is_def_eq(ctx, val_ty, ty)?;
                let val_ok_f = self.emit_ty_conv(ctx, val_ty_f, val_conv);
                let (ctx2, x) = self.push_ldecl(ctx, ty, val);
                let ctx2_f = self.ctx_fact(ctx2);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body_bvar);
                let (body_ty_f, body_ty) = self.infer_type(ctx2, body_open)?;
                let (abs_b_f, b_back) = self.emit_abstract(x, body_open);
                debug_assert_eq!(b_back, body_bvar);
                let (abs_ty_f, body_ty_abs) = self.emit_abstract(x, body_ty);
                let (inst_ty_f, res_ty) = self.emit_inst(val, body_ty_abs);
                let f = self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: e,
                    b_expr: res_ty,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::BindIota {
                        sub: 9,
                        prems: [
                            Some(ty_sort_f),
                            Some(val_ok_f),
                            Some(ctx2_f),
                            Some(body_ty_f),
                            Some(abs_b_f),
                            Some(abs_ty_f),
                            Some(inst_ty_f),
                        ],
                        step_arg_expr: None,
                        e1: Some(e),
                        e2: Some(sort_a_e),
                        e3: None,
                        l_or_e4: None,
                        imax_lvl: None,
                    },
                });
                (f, res_ty)
            }
            ZoleanExprKind::Proj { .. } => {
                return Err(ZoleanError::InvalidWitness(
                    "raw Proj node encountered during infer_type (must be desugared via S.rec)".into(),
                ));
            }
            ZoleanExprKind::OpaqueSubterm { .. } => {
                return Err(ZoleanError::InvalidWitness(
                    "attempted to typecheck inside an OpaqueSubterm leaf without interior AST".into(),
                ));
            }
        };
        self.infer_memo.insert((ctx, e), res);
        Ok(res)
    }

    // ---- Weak-Head Normal Form (`whnf_core` + `whnf`, DAG-memoized) ----

    fn emit_nat_lit_step(&mut self, ctx: CtxId, lit_e: ExprId, n: u64) -> Result<(FactIdx, ExprId), ZoleanError> {
        let (_, [_, zero_id, succ_id, _, _]) = self.env.nat_config.ok_or_else(|| {
            ZoleanError::InvalidWitness("NatConfig missing in HolographicEnv for NatLit".into())
        })?;
        if let Some(&step) = self.nat_lit_memo.get(&(ctx, n)) {
            return Ok(step);
        }
        if self.stats.nat_lit_steps >= 4096 {
            return Err(ZoleanError::InvalidWitness(format!(
                "unary NatLit expansion exceeded 4096-step guard at LitNat({n})"
            )));
        }
        self.used_nat_lit = true;
        self.stats.nat_lit_steps += 1;
        let cf = self.ctx_fact(ctx);
        let nil = self.arena.nil_ulst;
        if n == 0 {
            let rhs = self.arena.mk_const(zero_id, nil);
            let f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 0,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: cf as u32,
                c_field: 0,
                a_expr: lit_e,
                b_expr: rhs,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BindIota {
                    sub: 6,
                    prems: [Some(cf), None, None, None, None, None, None],
                    step_arg_expr: None,
                    e1: Some(lit_e),
                    e2: None,
                    e3: Some(rhs),
                    l_or_e4: None,
                    imax_lvl: None,
                },
            });
            self.nat_lit_memo.insert((ctx, n), (f, rhs));
            Ok((f, rhs))
        } else {
            let succ_c = self.arena.mk_const(succ_id, nil);
            let prev = self.arena.intern_expr(ZoleanExprKind::LitNat(n - 1));
            let rhs = self.arena.mk_app(succ_c, prev);
            let f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 0,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: cf as u32,
                c_field: 0,
                a_expr: lit_e,
                b_expr: rhs,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BindIota {
                    sub: 6,
                    prems: [Some(cf), None, None, None, None, None, None],
                    step_arg_expr: None,
                    e1: Some(lit_e),
                    e2: Some(succ_c),
                    e3: Some(rhs),
                    l_or_e4: Some((prev, false)),
                    imax_lvl: None,
                },
            });
            self.nat_lit_memo.insert((ctx, n), (f, rhs));
            Ok((f, rhs))
        }
    }

    /// Fold a WHNF Nat value (`LitNat`, `Nat.zero`, or `Nat.succ k`) into `LitNat(v)` with proof.
    fn try_eval_to_nat_lit(&mut self, ctx: CtxId, e: ExprId) -> Result<Option<(FactIdx, ExprId, u64)>, ZoleanError> {
        let Some((_, [_, zero_id, succ_id, _, _])) = self.env.nat_config else {
            return Ok(None);
        };
        let (pf_w, w) = self.whnf(ctx, e)?;
        match self.arena.exprs[w as usize].kind {
            ZoleanExprKind::LitNat(v) => Ok(Some((pf_w, w, v))),
            ZoleanExprKind::Const { const_id, ulst, .. }
                if const_id == zero_id
                    && matches!(self.arena.levels[ulst as usize].kind, ZoleanLevelKind::ListNil) =>
            {
                let lit0 = self.arena.intern_expr(ZoleanExprKind::LitNat(0));
                let (step, _) = self.emit_nat_lit_step(ctx, lit0, 0)?;
                let sym = self.emit_symm(ctx, step);
                let comb = self.emit_trans(ctx, pf_w, sym);
                Ok(Some((comb, lit0, 0)))
            }
            ZoleanExprKind::App(f_e, inner) => {
                if let ZoleanExprKind::Const { const_id, ulst, .. } = self.arena.exprs[f_e as usize].kind {
                    if const_id == succ_id
                        && matches!(self.arena.levels[ulst as usize].kind, ZoleanLevelKind::ListNil)
                    {
                        if let Some((pf_in, lit_in, k)) = self.try_eval_to_nat_lit(ctx, inner)? {
                            if let Some(k1) = k.checked_add(1) {
                                let rf = self.emit_refl(ctx, f_e);
                                let cong = self.emit_cong_app(ctx, rf, pf_in);
                                let lit_k1 = self.arena.intern_expr(ZoleanExprKind::LitNat(k1));
                                let (step, rhs) = self.emit_nat_lit_step(ctx, lit_k1, k1)?;
                                debug_assert_eq!(rhs, self.arena.mk_app(f_e, lit_in));
                                let sym = self.emit_symm(ctx, step);
                                let p1 = self.emit_trans(ctx, pf_w, cong);
                                let comb = self.emit_trans(ctx, p1, sym);
                                return Ok(Some((comb, lit_k1, k1)));
                            }
                        }
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn emit_iota_reduction(
        &mut self,
        ctx: CtxId,
        rec_id: u64,
        rec_ulst: LvlId,
        rec_vals: &[u64],
        pre: &[ExprId],
        ctor_id: u64,
        ctor_ulst: LvlId,
        cargs: &[ExprId],
        extra: &[ExprId],
    ) -> Result<(FactIdx, ExprId), ZoleanError> {
        let (sigma_f, rhs_head, rref) =
            self.emit_cite_rec_schema(rec_id, rec_ulst, rec_vals, ctor_id, ctor_ulst)?;
        let rec_e = self.arena.mk_const(rec_id, rec_ulst);
        let ctor_e = self.arena.mk_const(ctor_id, ctor_ulst);

        // `IStart` (`R_11 sub=10`, binding `g_ctx` to `sigma_f`'s unique `IS` cut handle!)
        let mut walk_f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 5,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: sigma_f as u32,
            c_field: ctor_e,
            a_expr: rec_e,
            b_expr: rhs_head,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BindIota {
                sub: 10,
                prems: [Some(sigma_f), None, None, None, None, None, None],
                step_arg_expr: None,
                e1: None,
                e2: None,
                e3: None,
                l_or_e4: None,
                imax_lvl: None,
            },
        });
        let mut cur_l = rec_e;
        let mut cur_r = rhs_head;
        let mut cur_c = ctor_e;
        let mut step_j = 0u32;

        // `IStep` (`R_11 sub=11`) over `pre` args (`0..n_before_major`)
        for (idx, &arg) in pre.iter().enumerate() {
            cur_l = self.arena.mk_app(cur_l, arg);
            if (idx as u16) < rref.n_keep_pre {
                cur_r = self.arena.mk_app(cur_r, arg);
            }
            step_j += 1;
            walk_f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 5,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: sigma_f as u32,
                c_field: cur_c,
                a_expr: cur_l,
                b_expr: cur_r,
                f3_lo: step_j,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BindIota {
                    sub: 11,
                    prems: [Some(sigma_f), Some(walk_f), None, None, None, None, None],
                    step_arg_expr: Some(arg),
                    e1: Some(cur_l),
                    e2: None,
                    e3: Some(cur_r),
                    l_or_e4: None,
                    imax_lvl: None,
                },
            });
        }

        // `IStep` (`R_11 sub=11`) over `cargs` (`0..n_ctor_args`)
        for (idx, &arg) in cargs.iter().enumerate() {
            cur_c = self.arena.mk_app(cur_c, arg);
            if (idx as u16) >= rref.n_drop_params {
                cur_r = self.arena.mk_app(cur_r, arg);
            }
            step_j += 1;
            walk_f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 5,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: sigma_f as u32,
                c_field: cur_c,
                a_expr: cur_l,
                b_expr: cur_r,
                f3_lo: step_j,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BindIota {
                    sub: 11,
                    prems: [Some(sigma_f), Some(walk_f), None, None, None, None, None],
                    step_arg_expr: Some(arg),
                    e1: Some(cur_l),
                    e2: Some(cur_c),
                    e3: Some(cur_r),
                    l_or_e4: None,
                    imax_lvl: None,
                },
            });
        }

        // `Iota` finish (`R_11 sub=12`)
        let cf = self.ctx_fact(ctx);
        let lhs0 = self.arena.mk_app(cur_l, cur_c);
        let mut iota_f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: lhs0,
            b_expr: cur_r,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BindIota {
                sub: 12,
                prems: [Some(walk_f), Some(sigma_f), Some(cf), None, None, None, None],
                step_arg_expr: None,
                e1: Some(lhs0),
                e2: None,
                e3: None,
                l_or_e4: None,
                imax_lvl: None,
            },
        });
        self.stats.iota_steps += 1;
        iota_f = self.emit_cong_spine(ctx, iota_f, extra);
        let final_rhs = self.facts[iota_f].b_expr;
        Ok((iota_f, final_rhs))
    }

    /// Weak-head normal form WITHOUT unfolding `#DEF` (`beta`, `zeta`, `R_14 NatArith`, `iota`).
    fn whnf_core(&mut self, ctx: CtxId, e: ExprId) -> Result<(FactIdx, ExprId), ZoleanError> {
        if let Some(&res) = self.whnf_core_memo.get(&(ctx, e)) {
            return Ok(res);
        }
        let mut cur = e;
        let mut pf = self.emit_refl(ctx, e);
        let cf = self.ctx_fact(ctx);

        loop {
            let (head, args) = self.arena.get_app_fn_args(cur);
            match self.arena.exprs[head as usize].kind {
                // `Beta` (`R_11 sub=0`)
                ZoleanExprKind::Lam(_, body) if !args.is_empty() => {
                    let redex = self.arena.mk_app(head, args[0]);
                    let (op_f, next_h) = self.emit_inst(args[0], body);
                    let beta_f = self.push_fact(ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: cf as u32,
                        c_field: 0,
                        a_expr: redex,
                        b_expr: next_h,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::BindIota {
                            sub: 0,
                            prems: [Some(op_f), Some(cf), None, None, None, None, None],
                            step_arg_expr: None,
                            e1: Some(redex),
                            e2: Some(head),
                            e3: None,
                            l_or_e4: None,
                            imax_lvl: None,
                        },
                    });
                    self.stats.beta_steps += 1;
                    let step = self.emit_cong_spine(ctx, beta_f, &args[1..]);
                    cur = self.facts[step].b_expr;
                    pf = self.emit_trans(ctx, pf, step);
                    continue;
                }
                // `ZetaLet` (`R_11 sub=1`)
                ZoleanExprKind::LetE(_, val, body) => {
                    let (op_f, next_h) = self.emit_inst(val, body);
                    let zeta_f = self.push_fact(ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: cf as u32,
                        c_field: 0,
                        a_expr: head,
                        b_expr: next_h,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::BindIota {
                            sub: 1,
                            prems: [Some(op_f), Some(cf), None, None, None, None, None],
                            step_arg_expr: None,
                            e1: Some(head),
                            e2: None,
                            e3: None,
                            l_or_e4: None,
                            imax_lvl: None,
                        },
                    });
                    self.stats.zeta_steps += 1;
                    let step = self.emit_cong_spine(ctx, zeta_f, &args);
                    cur = self.facts[step].b_expr;
                    pf = self.emit_trans(ctx, pf, step);
                    continue;
                }
                // `ZetaFVar` (`R_11 sub=2`)
                ZoleanExprKind::Fvar(x) => {
                    if let Some(LocalDecl::LDecl { val, .. }) = self.lookup_ctx_decl(ctx, x as u32) {
                        let (mem_f, _) = self.emit_mem(ctx, x as u32)?;
                        let zf = self.push_fact(ZoleanFactStep {
                            rank: 0,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: cf as u32,
                            c_field: 0,
                            a_expr: head,
                            b_expr: val,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::BindIota {
                                sub: 2,
                                prems: [Some(mem_f), None, None, None, None, None, None],
                                step_arg_expr: None,
                                e1: Some(head),
                                e2: None,
                                e3: None,
                                l_or_e4: None,
                                imax_lvl: None,
                            },
                        });
                        self.stats.zeta_steps += 1;
                        let step = self.emit_cong_spine(ctx, zf, &args);
                        cur = self.facts[step].b_expr;
                        pf = self.emit_trans(ctx, pf, step);
                        continue;
                    }
                    break;
                }
                ZoleanExprKind::Const { const_id, ulst, .. } => {
                    // 1. Binary 64-bit `Nat.add` / `Nat.mul` kernel literals (`R_14: check_nat_mul`)!
                    if let Some((_, [_, _, _, add_id, mul_id])) = self.env.nat_config {
                        if (const_id == add_id || const_id == mul_id)
                            && matches!(self.arena.levels[ulst as usize].kind, ZoleanLevelKind::ListNil)
                            && args.len() >= 2
                        {
                            if let (Some((pf_a, lit_a, va)), Some((pf_b, lit_b, vb))) = (
                                self.try_eval_to_nat_lit(ctx, args[0])?,
                                self.try_eval_to_nat_lit(ctx, args[1])?,
                            ) {
                                let is_mul = const_id == mul_id;
                                let val_opt = if is_mul {
                                    va.checked_mul(vb)
                                } else {
                                    va.checked_add(vb)
                                };
                                if let Some(res_val) = val_opt {
                                    self.used_nat_lit = true;
                                    self.stats.nat_arith_steps += 1;
                                    let rh = self.emit_refl(ctx, head);
                                    let c1 = self.emit_cong_app(ctx, rh, pf_a);
                                    let c2 = self.emit_cong_app(ctx, c1, pf_b);
                                    let app1 = self.arena.mk_app(head, lit_a);
                                    let lhs_arith = self.arena.mk_app(app1, lit_b);
                                    let rhs_lit = self.arena.intern_expr(ZoleanExprKind::LitNat(res_val));
                                    let arith_f = self.push_fact(ZoleanFactStep {
                                        rank: 0,
                                        cls: 0,
                                        n3_or_cut: 0,
                                        op_tag: 0,
                                        g_ctx: cf as u32,
                                        c_field: 0,
                                        a_expr: lhs_arith,
                                        b_expr: rhs_lit,
                                        f3_lo: 0,
                                        f3_hi: 0,
                                        force_cut: false,
                                        rule: ZoleanFactRule::NatArith {
                                            is_mul,
                                            lhs_ty: None,
                                        },
                                    });
                                    let base = self.emit_trans(ctx, c2, arith_f);
                                    let step = self.emit_cong_spine(ctx, base, &args[2..]);
                                    cur = self.facts[step].b_expr;
                                    pf = self.emit_trans(ctx, pf, step);
                                    continue;
                                }
                            }
                        }
                    }

                    // 2. Recursor / `Quot.lift` `iota` reduction (`R_11 s10/s11/s12`)!
                    if let Some(d) = self.env.decls.get(&const_id) {
                        let rec_info_opt = match &d.kind {
                            CompiledDeclKind::Recursor(ri) | CompiledDeclKind::QuotLift(ri) => {
                                Some(ri.clone())
                            }
                            _ => None,
                        };
                        if let Some(ri) = rec_info_opt {
                            let n_before = ri.n_before_major() as usize;
                            if args.len() >= n_before + 1 {
                                let major = args[n_before];
                                let (mut pf_maj, mut maj_w) = self.whnf(ctx, major)?;

                                // Expand `LitNat(n)` for `Nat.rec` via `R_11 sub=6`.
                                if let ZoleanExprKind::LitNat(n) = self.arena.exprs[maj_w as usize].kind {
                                    if let Some((_, [_, zero_id, succ_id, _, _])) = self.env.nat_config {
                                        let has_nat_rule = ri
                                            .rules
                                            .iter()
                                            .any(|r| r.ctor_id == zero_id || r.ctor_id == succ_id);
                                        if has_nat_rule {
                                            let (nl_f, nl_rhs) = self.emit_nat_lit_step(ctx, maj_w, n)?;
                                            pf_maj = self.emit_trans(ctx, pf_maj, nl_f);
                                            maj_w = nl_rhs;
                                        }
                                    }
                                }

                                // Check constructor head match (or K-reduction via `ProofIrrel`!).
                                let mut matched_ctor = self.match_rec_major(&ri, maj_w);
                                if matched_ctor.is_none() && ri.is_k && ri.rules.len() == 1 && ri.rules[0].num_fields == 0 {
                                    let k_ctor = ri.rules[0].ctor_id;
                                    if let Some((pf_k, ctor_term)) = self.try_k_reduction(ctx, &ri, k_ctor, ulst, &args[..n_before], maj_w)? {
                                        pf_maj = self.emit_trans(ctx, pf_maj, pf_k);
                                        maj_w = ctor_term;
                                        matched_ctor = self.match_rec_major(&ri, maj_w);
                                    }
                                }

                                if let Some((ctor_id, ctor_ulst, cargs)) = matched_ctor {
                                    let (eq_opt, canon_head, canon_ulst, rec_vals) =
                                        self.canonicalize_const_ulst(ctx, head, const_id, ulst)?;
                                    let mut pf_pre = match eq_opt {
                                        Some(eq_f) => eq_f,
                                        None => self.emit_refl(ctx, canon_head),
                                    };
                                    pf_pre = self.emit_cong_spine(ctx, pf_pre, &args[..n_before]);
                                    let pf_with_maj = self.emit_cong_app(ctx, pf_pre, pf_maj);
                                    let pf_lift = self.emit_cong_spine(ctx, pf_with_maj, &args[n_before + 1..]);

                                    let (iota_f, next_e) = self.emit_iota_reduction(
                                        ctx,
                                        const_id,
                                        canon_ulst,
                                        &rec_vals,
                                        &args[..n_before],
                                        ctor_id,
                                        ctor_ulst,
                                        &cargs,
                                        &args[n_before + 1..],
                                    )?;
                                    let step = self.emit_trans(ctx, pf_lift, iota_f);
                                    cur = next_e;
                                    pf = self.emit_trans(ctx, pf, step);
                                    continue;
                                }
                            }
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
        self.whnf_core_memo.insert((ctx, e), (pf, cur));
        Ok((pf, cur))
    }

    fn match_rec_major(
        &self,
        ri: &CompiledRecInfo,
        maj_w: ExprId,
    ) -> Option<(u64, LvlId, Vec<ExprId>)> {
        let (mhead, margs) = self.arena.get_app_fn_args(maj_w);
        if let ZoleanExprKind::Const { const_id, ulst, .. } = self.arena.exprs[mhead as usize].kind {
            if let Some(rule) = ri.rules.iter().find(|r| r.ctor_id == const_id) {
                let expected = (ri.num_params + rule.num_fields) as usize;
                if margs.len() == expected {
                    return Some((const_id, ulst, margs));
                }
            }
        }
        None
    }

    /// Sound K-like recursor reduction (e.g. `Eq.rec`) reduced to `ProofIrrel` (`R_11 sub=5`)!
    fn try_k_reduction(
        &mut self,
        ctx: CtxId,
        ri: &CompiledRecInfo,
        ctor_id: u64,
        rec_ulst: LvlId,
        pre: &[ExprId],
        maj_w: ExprId,
    ) -> Result<Option<(FactIdx, ExprId)>, ZoleanError> {
        let Ok((maj_ty_f, maj_ty)) = self.infer_type(ctx, maj_w) else {
            return Ok(None);
        };
        let Ok((sort_f, sort_u)) = self.ensure_sort(ctx, maj_ty) else {
            return Ok(None);
        };
        let al = self.arena.levels[sort_u as usize];
        if al.has_param || al.lval != 0 {
            return Ok(None);
        }
        let rec_lvls = self.arena.ulst_to_vec(rec_ulst);
        let ctor_decl = &self.env.decls[&ctor_id];
        let ctor_lvls = if rec_lvls.len() == ctor_decl.num_lparams as usize + 1 {
            &rec_lvls[1..]
        } else if rec_lvls.len() == ctor_decl.num_lparams as usize {
            &rec_lvls[..]
        } else {
            return Ok(None);
        };
        let ctor_ulst = self.arena.intern_ulst(ctor_lvls);
        let ctor_c = self.arena.mk_const(ctor_id, ctor_ulst);
        let ctor_term = self.arena.mk_apps(ctor_c, &pre[..ri.num_params as usize]);
        let Ok((ctor_ty_f, ctor_ty)) = self.infer_type(ctx, ctor_term) else {
            return Ok(None);
        };
        let Ok(conv_ty) = self.is_def_eq(ctx, ctor_ty, maj_ty) else {
            return Ok(None);
        };
        let ctor_as_maj_f = self.emit_ty_conv(ctx, ctor_ty_f, conv_ty);
        let cf = self.ctx_fact(ctx);
        let sort0_e = self.facts[sort_f].b_expr;
        let ZoleanExprKind::Sort(lvl_s0) = self.arena.exprs[sort0_e as usize].kind else {
            return Ok(None);
        };
        let pi_f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: maj_w,
            b_expr: ctor_term,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BindIota {
                sub: 5,
                prems: [Some(sort_f), Some(maj_ty_f), Some(ctor_as_maj_f), None, None, None, None],
                step_arg_expr: None,
                e1: None,
                e2: Some(sort0_e),
                e3: None,
                l_or_e4: Some((lvl_s0, true)),
                imax_lvl: None,
            },
        });
        self.stats.proof_irrel_steps += 1;
        Ok(Some((pi_f, ctor_term)))
    }

    fn unfold_head_delta_once(&mut self, ctx: CtxId, e: ExprId) -> Result<Option<(FactIdx, ExprId)>, ZoleanError> {
        let (head, args) = self.arena.get_app_fn_args(e);
        let ZoleanExprKind::Const { const_id, ulst, .. } = self.arena.exprs[head as usize].kind else {
            return Ok(None);
        };
        let Some(d) = self.env.decls.get(&const_id) else {
            return Ok(None);
        };
        let CompiledDeclKind::Def { hint, .. } = d.kind else {
            return Ok(None);
        };
        if hint.unfold_priority().is_none() {
            return Ok(None);
        }
        let (eq_opt, canon_head, canon_ulst, vals) =
            self.canonicalize_const_ulst(ctx, head, const_id, ulst)?;
        let (cite_f, val_e) = self.emit_cite_delta(const_id, canon_ulst, &vals)?;
        let cf = self.ctx_fact(ctx);
        let ax_f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: canon_head,
            b_expr: val_e,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 5, p1: Some(cite_f), p2: Some(cf) },
        });
        let head_pf = match eq_opt {
            Some(eq_f) => self.emit_trans(ctx, eq_f, ax_f),
            None => ax_f,
        };
        self.stats.delta_steps += 1;
        let step = self.emit_cong_spine(ctx, head_pf, &args);
        let next = self.facts[step].b_expr;
        Ok(Some((step, next)))
    }

    /// Full weak-head normal form (`whnf_core` + `delta` unfolding).
    fn whnf(&mut self, ctx: CtxId, e: ExprId) -> Result<(FactIdx, ExprId), ZoleanError> {
        if let Some(&res) = self.whnf_memo.get(&(ctx, e)) {
            return Ok(res);
        }
        let mut cur = e;
        let mut pf = self.emit_refl(ctx, e);
        loop {
            let (pf_c, next_c) = self.whnf_core(ctx, cur)?;
            pf = self.emit_trans(ctx, pf, pf_c);
            cur = next_c;
            if let Some((pf_d, next_d)) = self.unfold_head_delta_once(ctx, cur)? {
                pf = self.emit_trans(ctx, pf, pf_d);
                cur = next_d;
                continue;
            }
            break;
        }
        self.whnf_memo.insert((ctx, e), (pf, cur));
        Ok((pf, cur))
    }

    // ---- Search-Free `nanoda`-Style `is_def_eq` (`DefEqMemo` + Lazy-δ + Eta + ProofIrrel) ----

    fn head_delta_priority(&self, e: ExprId) -> Option<(u64, (u8, u32))> {
        let (head, _) = self.arena.get_app_fn_args(e);
        if let ZoleanExprKind::Const { const_id, .. } = self.arena.exprs[head as usize].kind {
            if let Some(d) = self.env.decls.get(&const_id) {
                if let CompiledDeclKind::Def { hint, .. } = d.kind {
                    return hint.unfold_priority().map(|p| (const_id, p));
                }
            }
        }
        None
    }

    fn is_def_eq(&mut self, ctx: CtxId, lhs: ExprId, rhs: ExprId) -> Result<FactIdx, ZoleanError> {
        // 1. O(1) syntactic identity (`Refl`), or certified `exprHash` equivalence (`R_10 sub=10`
        //    when `lhs != rhs`, e.g. `OpaqueSubterm` vs hydrated AST, preserving `b_expr == rhs`, `M-01`)!
        if lhs == rhs {
            return Ok(self.emit_refl(ctx, lhs));
        }
        // 2. Positive & negative `DefEqMemo` lookup!
        if let Some(&f) = self.def_eq_memo.get(&(ctx, lhs, rhs)) {
            self.stats.def_eq_memo_hits += 1;
            return Ok(f);
        }
        if let Some(&f) = self.def_eq_memo.get(&(ctx, rhs, lhs)) {
            self.stats.def_eq_memo_hits += 1;
            let sym = self.emit_symm(ctx, f);
            self.def_eq_memo.insert((ctx, lhs, rhs), sym);
            return Ok(sym);
        }
        if self.arena.exprs[lhs as usize].digest48 == self.arena.exprs[rhs as usize].digest48 {
            let cf = self.ctx_fact(ctx);
            let f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 0,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: cf as u32,
                c_field: 0,
                a_expr: lhs,
                b_expr: rhs,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::CongSubstApp {
                    sub: 10,
                    lift_on_inst_eq: false,
                    p1: Some(cf),
                    p2: None,
                    p3: None,
                    e1: lhs,
                    e2: Some(rhs),
                    e3: None,
                    l1: None,
                    l2: None,
                },
            });
            self.def_eq_memo.insert((ctx, lhs, rhs), f);
            return Ok(f);
        }
        if self.def_eq_fail.contains(&(ctx, lhs, rhs)) {
            return Err(ZoleanError::InvalidWitness("cached def-eq failure".into()));
        }

        match self.is_def_eq_inner(ctx, lhs, rhs) {
            Ok(f) => {
                self.def_eq_memo.insert((ctx, lhs, rhs), f);
                Ok(f)
            }
            Err(e) => {
                self.def_eq_fail.insert((ctx, lhs, rhs));
                Err(e)
            }
        }
    }

    fn is_def_eq_inner(&mut self, ctx: CtxId, lhs: ExprId, rhs: ExprId) -> Result<FactIdx, ZoleanError> {
        // 1. Reduce both sides with `whnf_core` (beta/zeta/iota/nat_arith, NO delta yet).
        let (pf_l, mut t) = self.whnf_core(ctx, lhs)?;
        let (pf_r, mut s) = self.whnf_core(ctx, rhs)?;
        let mut cur_pf_l = pf_l;
        let mut cur_pf_r = pf_r;

        let finish = |this: &mut Self, p_l: FactIdx, mid: FactIdx, p_r: FactIdx| -> FactIdx {
            let p1 = this.emit_trans(ctx, p_l, mid);
            let sym_r = this.emit_symm(ctx, p_r);
            this.emit_trans(ctx, p1, sym_r)
        };

        if t == s {
            let refl = self.emit_refl(ctx, t);
            return Ok(finish(self, cur_pf_l, refl, cur_pf_r));
        }

        // 2. Try proof irrelevance (`R_11 sub=5`) early on non-type terms!
        if let Some(pi_f) = self.try_proof_irrel(ctx, t, s)? {
            return Ok(finish(self, cur_pf_l, pi_f, cur_pf_r));
        }

        // 3. Lazy-δ reduction loop (matching Lean 4 / `nanoda` reducibility height order).
        loop {
            if t == s {
                let refl = self.emit_refl(ctx, t);
                return Ok(finish(self, cur_pf_l, refl, cur_pf_r));
            }
            let pl = self.head_delta_priority(t);
            let pr = self.head_delta_priority(s);
            match (pl, pr) {
                (None, None) => break,
                (Some((c1, p1)), Some((c2, p2))) => {
                    if c1 == c2 {
                        // Same reducible head: try structural equality BEFORE unfolding!
                        if let Ok(mid) = self.is_def_eq_struct(ctx, t, s) {
                            return Ok(finish(self, cur_pf_l, mid, cur_pf_r));
                        }
                        // Unfold both sides when heights match.
                        if let Some((dl, t2)) = self.unfold_head_delta_once(ctx, t)? {
                            cur_pf_l = self.emit_trans(ctx, cur_pf_l, dl);
                            let (cl, t3) = self.whnf_core(ctx, t2)?;
                            cur_pf_l = self.emit_trans(ctx, cur_pf_l, cl);
                            t = t3;
                        }
                        if let Some((dr, s2)) = self.unfold_head_delta_once(ctx, s)? {
                            cur_pf_r = self.emit_trans(ctx, cur_pf_r, dr);
                            let (cr, s3) = self.whnf_core(ctx, s2)?;
                            cur_pf_r = self.emit_trans(ctx, cur_pf_r, cr);
                            s = s3;
                        }
                    } else if p1 >= p2 {
                        let Some((dl, t2)) = self.unfold_head_delta_once(ctx, t)? else {
                            break;
                        };
                        cur_pf_l = self.emit_trans(ctx, cur_pf_l, dl);
                        let (cl, t3) = self.whnf_core(ctx, t2)?;
                        cur_pf_l = self.emit_trans(ctx, cur_pf_l, cl);
                        t = t3;
                    } else {
                        let Some((dr, s2)) = self.unfold_head_delta_once(ctx, s)? else {
                            break;
                        };
                        cur_pf_r = self.emit_trans(ctx, cur_pf_r, dr);
                        let (cr, s3) = self.whnf_core(ctx, s2)?;
                        cur_pf_r = self.emit_trans(ctx, cur_pf_r, cr);
                        s = s3;
                    }
                }
                (Some(_), None) => {
                    let Some((dl, t2)) = self.unfold_head_delta_once(ctx, t)? else {
                        break;
                    };
                    cur_pf_l = self.emit_trans(ctx, cur_pf_l, dl);
                    let (cl, t3) = self.whnf_core(ctx, t2)?;
                    cur_pf_l = self.emit_trans(ctx, cur_pf_l, cl);
                    t = t3;
                }
                (None, Some(_)) => {
                    let Some((dr, s2)) = self.unfold_head_delta_once(ctx, s)? else {
                        break;
                    };
                    cur_pf_r = self.emit_trans(ctx, cur_pf_r, dr);
                    let (cr, s3) = self.whnf_core(ctx, s2)?;
                    cur_pf_r = self.emit_trans(ctx, cur_pf_r, cr);
                    s = s3;
                }
            }
        }

        // 4. Both `t` and `s` are now in full WHNF: check structural rules, NatLit, and Eta!
        let mid = self.is_def_eq_struct(ctx, t, s)?;
        Ok(finish(self, cur_pf_l, mid, cur_pf_r))
    }

    fn is_def_eq_struct(&mut self, ctx: CtxId, t: ExprId, s: ExprId) -> Result<FactIdx, ZoleanError> {
        if t == s {
            return Ok(self.emit_refl(ctx, t));
        }
        let cf = self.ctx_fact(ctx);
        let kt = self.arena.exprs[t as usize].kind;
        let ks = self.arena.exprs[s as usize].kind;

        match (kt, ks) {
            // `SortEq` (`R_10 sub=2`)
            (ZoleanExprKind::Sort(u), ZoleanExprKind::Sort(v)) => {
                if self.arena.lvl_equiv(u, v) {
                    Ok(self.push_fact(ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: cf as u32,
                        c_field: 0,
                        a_expr: t,
                        b_expr: s,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::CongSubstApp {
                            sub: 2,
                            lift_on_inst_eq: false,
                            p1: Some(cf),
                            p2: None,
                            p3: None,
                            e1: t,
                            e2: Some(s),
                            e3: None,
                            l1: Some(u),
                            l2: Some(v),
                        },
                    }))
                } else {
                    Err(ZoleanError::InvalidWitness("unequal universe sorts".into()))
                }
            }
            // `ConstLevels` (`R_10 sub=2`)
            (
                ZoleanExprKind::Const { const_id: c1, ulst: u1, .. },
                ZoleanExprKind::Const { const_id: c2, ulst: u2, .. },
            ) if c1 == c2 => {
                if self.arena.ulst_equiv(u1, u2) {
                    Ok(self.push_fact(ZoleanFactStep {
                        rank: 0,
                        cls: 0,
                        n3_or_cut: 0,
                        op_tag: 0,
                        g_ctx: cf as u32,
                        c_field: 0,
                        a_expr: t,
                        b_expr: s,
                        f3_lo: 0,
                        f3_hi: 0,
                        force_cut: false,
                        rule: ZoleanFactRule::CongSubstApp {
                            sub: 2,
                            lift_on_inst_eq: false,
                            p1: Some(cf),
                            p2: None,
                            p3: None,
                            e1: t,
                            e2: Some(s),
                            e3: None,
                            l1: Some(u1),
                            l2: Some(u2),
                        },
                    }))
                } else {
                    Err(ZoleanError::InvalidWitness("unequal constant universe levels".into()))
                }
            }
            // `NatLit` vs `Nat.zero` / `Nat.succ` (`R_11 sub=6`)
            (ZoleanExprKind::LitNat(n), _) if self.is_nat_ctor_app(s) => {
                let (nl_f, expanded) = self.emit_nat_lit_step(ctx, t, n)?;
                let rest = self.is_def_eq(ctx, expanded, s)?;
                Ok(self.emit_trans(ctx, nl_f, rest))
            }
            (_, ZoleanExprKind::LitNat(n)) if self.is_nat_ctor_app(t) => {
                let (nl_f, expanded) = self.emit_nat_lit_step(ctx, s, n)?;
                let rest = self.is_def_eq(ctx, t, expanded)?;
                let sym = self.emit_symm(ctx, nl_f);
                Ok(self.emit_trans(ctx, rest, sym))
            }
            // `CongApp` (`R_10 sub=0`)
            (ZoleanExprKind::App(f1, a1), ZoleanExprKind::App(f2, a2)) => {
                let pf_f = self.is_def_eq(ctx, f1, f2)?;
                let pf_a = self.is_def_eq(ctx, a1, a2)?;
                Ok(self.emit_cong_app(ctx, pf_f, pf_a))
            }
            // `CongProj` (`R_10 sub=1`)
            (
                ZoleanExprKind::Proj { struct_id: s1, field_idx: i1, expr: e1 },
                ZoleanExprKind::Proj { struct_id: s2, field_idx: i2, expr: e2 },
            ) if s1 == s2 && i1 == i2 => {
                let pf_e = self.is_def_eq(ctx, e1, e2)?;
                Ok(self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: t,
                    b_expr: s,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CongSubstApp {
                        sub: 1,
                        lift_on_inst_eq: false,
                        p1: Some(pf_e),
                        p2: None,
                        p3: None,
                        e1: t,
                        e2: Some(s),
                        e3: None,
                        l1: None,
                        l2: None,
                    },
                }))
            }
            // `CongBinder` (`R_11 sub=3`) for `Lam` and `ForallE`
            (ZoleanExprKind::Lam(a1, b1), ZoleanExprKind::Lam(a2, b2))
            | (ZoleanExprKind::ForallE(a1, b1), ZoleanExprKind::ForallE(a2, b2)) => {
                let pf_dom = self.is_def_eq(ctx, a1, a2)?;
                let (ctx2, x) = self.push_cdecl(ctx, a1);
                let ctx2_f = self.ctx_fact(ctx2);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let b1_o = self.arena.inst_at_pure(0, fv, b1);
                let b2_o = self.arena.inst_at_pure(0, fv, b2);
                let pf_body = self.is_def_eq(ctx2, b1_o, b2_o)?;
                let (abs1_f, b1_chk) = self.emit_abstract(x, b1_o);
                let (abs2_f, b2_chk) = self.emit_abstract(x, b2_o);
                debug_assert_eq!(b1_chk, b1);
                debug_assert_eq!(b2_chk, b2);
                Ok(self.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 0,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: cf as u32,
                    c_field: 0,
                    a_expr: t,
                    b_expr: s,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::BindIota {
                        sub: 3,
                        prems: [
                            Some(pf_dom),
                            Some(ctx2_f),
                            Some(pf_body),
                            Some(abs1_f),
                            Some(abs2_f),
                            None,
                            None,
                        ],
                        step_arg_expr: None,
                        e1: Some(t),
                        e2: None,
                        e3: Some(s),
                        l_or_e4: None,
                        imax_lvl: None,
                    },
                }))
            }
            // `EtaLam` (`R_11 sub=4`): `Lam` vs non-`Lam` (either orientation)!
            (ZoleanExprKind::Lam(..), _) => self.try_eta_lam(ctx, t, s, false),
            (_, ZoleanExprKind::Lam(..)) => self.try_eta_lam(ctx, s, t, true),
            _ => Err(ZoleanError::InvalidWitness(
                "expressions are not definitionally equal".into(),
            )),
        }
    }

    fn is_nat_ctor_app(&self, e: ExprId) -> bool {
        let Some((_, [_, zero_id, succ_id, _, _])) = self.env.nat_config else {
            return false;
        };
        match self.arena.exprs[e as usize].kind {
            ZoleanExprKind::Const { const_id, .. } => const_id == zero_id,
            ZoleanExprKind::App(f, _) => {
                matches!(self.arena.exprs[f as usize].kind, ZoleanExprKind::Const { const_id, .. } if const_id == succ_id)
            }
            _ => false,
        }
    }

    fn try_eta_lam(
        &mut self,
        ctx: CtxId,
        lam_e: ExprId,
        other_e: ExprId,
        flip: bool,
    ) -> Result<FactIdx, ZoleanError> {
        let (ty_f, other_ty) = self.infer_type(ctx, other_e)?;
        let (conv_pi, pi_e) = self.whnf(ctx, other_ty)?;
        let ZoleanExprKind::ForallE(dom_e, _) = self.arena.exprs[pi_e as usize].kind else {
            return Err(ZoleanError::InvalidWitness("eta target does not have function type".into()));
        };
        let other_pi_f = self.emit_ty_conv(ctx, ty_f, conv_pi);
        let (lift_f, lifted) = self.emit_lift(0, 1, other_e);
        let b0 = self.arena.intern_expr(ZoleanExprKind::Bvar(0));
        let app_e = self.arena.mk_app(lifted, b0);
        let eta_lam = self.arena.intern_expr(ZoleanExprKind::Lam(dom_e, app_e));
        let cf = self.ctx_fact(ctx);
        let eta_f = self.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 0,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: cf as u32,
            c_field: 0,
            a_expr: eta_lam,
            b_expr: other_e,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BindIota {
                sub: 4,
                prems: [Some(other_pi_f), Some(lift_f), None, None, None, None, None],
                step_arg_expr: None,
                e1: Some(eta_lam),
                e2: Some(app_e),
                e3: None,
                l_or_e4: None,
                imax_lvl: None,
            },
        });
        self.stats.eta_steps += 1;
        // Now compare `lam_e` with `eta_lam` (both are `Lam`, handled by `CongBinder`!).
        let eq_lams = self.is_def_eq_struct(ctx, lam_e, eta_lam)?;
        let lam_to_other = self.emit_trans(ctx, eq_lams, eta_f);
        if flip {
            Ok(self.emit_symm(ctx, lam_to_other))
        } else {
            Ok(lam_to_other)
        }
    }

    /// Fast zero-fact syntactic check rejecting expressions that can never be a proof of a `Prop`
    /// (inductive/quotient type formers, data constructors in `Type u` with `u >= 1`, `Nat.add`/`mul`),
    /// avoiding dead speculative `infer_type` + `ensure_sort` emissions inside `try_proof_irrel`.
    fn definitely_not_prop_proof(&self, e: ExprId) -> bool {
        let (head, _) = self.arena.get_app_fn_args(e);
        match self.arena.exprs[head as usize].kind {
            ZoleanExprKind::Sort(_)
            | ZoleanExprKind::ForallE(..)
            | ZoleanExprKind::LitNat(_)
            | ZoleanExprKind::OpaqueSubterm { .. } => true,
            ZoleanExprKind::Const { const_id, .. } => {
                if let Some((_, [nat_id, zero_id, succ_id, add_id, mul_id])) = self.env.nat_config {
                    if [nat_id, zero_id, succ_id, add_id, mul_id].contains(&const_id) {
                        return true;
                    }
                }
                if let Some(d) = self.env.decls.get(&const_id) {
                    if matches!(d.kind, CompiledDeclKind::Inductive(_) | CompiledDeclKind::QuotType) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn try_proof_irrel(
        &mut self,
        ctx: CtxId,
        t: ExprId,
        s: ExprId,
    ) -> Result<Option<FactIdx>, ZoleanError> {
        // Types/sorts/literals/data constructors/opaque subterms are never proofs of a `Prop`.
        if self.definitely_not_prop_proof(t) || self.definitely_not_prop_proof(s) {
            return Ok(None);
        }
        if !self.in_proof_irrel.insert((ctx, t, s)) {
            return Ok(None);
        }
        let res = (|| -> Result<Option<FactIdx>, ZoleanError> {
            let Ok((t_ty_f, t_ty)) = self.infer_type(ctx, t) else {
                return Ok(None);
            };
            let Ok((sort_f, sort_u)) = self.ensure_sort(ctx, t_ty) else {
                return Ok(None);
            };
            let al = self.arena.levels[sort_u as usize];
            if al.has_param || al.lval != 0 {
                return Ok(None);
            }
            let Ok((s_ty_f, s_ty)) = self.infer_type(ctx, s) else {
                return Ok(None);
            };
            let Ok(conv_st) = self.is_def_eq(ctx, s_ty, t_ty) else {
                return Ok(None);
            };
            let s_in_t_f = self.emit_ty_conv(ctx, s_ty_f, conv_st);
            let cf = self.ctx_fact(ctx);
            let sort0_e = self.facts[sort_f].b_expr;
            let ZoleanExprKind::Sort(lvl_s0) = self.arena.exprs[sort0_e as usize].kind else {
                return Ok(None);
            };
            let pi_f = self.push_fact(ZoleanFactStep {
                rank: 0,
                cls: 0,
                n3_or_cut: 0,
                op_tag: 0,
                g_ctx: cf as u32,
                c_field: 0,
                a_expr: t,
                b_expr: s,
                f3_lo: 0,
                f3_hi: 0,
                force_cut: false,
                rule: ZoleanFactRule::BindIota {
                    sub: 5,
                    prems: [Some(sort_f), Some(t_ty_f), Some(s_in_t_f), None, None, None, None],
                    step_arg_expr: None,
                    e1: None,
                    e2: Some(sort0_e),
                    e3: None,
                    l_or_e4: Some((lvl_s0, true)),
                    imax_lvl: None,
                },
            });
            self.stats.proof_irrel_steps += 1;
            Ok(Some(pi_f))
        })();
        self.in_proof_irrel.remove(&(ctx, t, s));
        res
    }

    // ---- Backward Reachability Pruning & Topological Rank Compaction ----

    fn finish_pruned(
        self,
        goal_fact_idx: FactIdx,
        goal_expr_idx: ExprId,
        bus_ports: Vec<ZoleanBusWitness>,
    ) -> Result<(ZoleanWitness, DerivationStats), ZoleanError> {
        let (wit, stats, _, _, _) =
            self.finish_pruned_multi(&[], &[], &[], goal_fact_idx, goal_expr_idx, bus_ports)?;
        Ok((wit, stats))
    }

    fn finish_pruned_multi(
        mut self,
        extra_root_facts: &[FactIdx],
        extra_root_exprs: &[ExprId],
        extra_root_lvls: &[LvlId],
        goal_fact_idx: FactIdx,
        goal_expr_idx: ExprId,
        bus_ports: Vec<ZoleanBusWitness>,
    ) -> Result<(ZoleanWitness, DerivationStats, Vec<u32>, Vec<u32>, Vec<usize>), ZoleanError> {
        // 0. Type the facts the roots depend on. `typed_of` takes a recorded fact to its typed fact.
        let mut elaborator = elab::Elaborator::new(&mut self);
        let goal_fact_idx = elaborator.fact(goal_fact_idx)?;
        let extra_root_facts =
            extra_root_facts.iter().map(|&f| elaborator.fact(f)).collect::<Result<Vec<_>, _>>()?;
        let (typed, typed_of) = elaborator.finish();
        self.stats.facts_emitted_raw = self.facts.len() + typed.len();
        self.facts = typed;
        let nf = self.facts.len();

        // 1. Reachable facts from `goal_fact_idx` + `extra_root_facts`.
        let mut reach_f = vec![false; nf];
        let mut stack_f = Vec::new();
        if goal_fact_idx < nf {
            reach_f[goal_fact_idx] = true;
            stack_f.push(goal_fact_idx);
        }
        for &rf in &extra_root_facts {
            if rf < nf && !reach_f[rf] {
                reach_f[rf] = true;
                stack_f.push(rf);
            }
        }
        while let Some(fi) = stack_f.pop() {
            let f = &self.facts[fi];
            if f.g_ctx != EMPTY_CTX_SENTINEL {
                let gi = f.g_ctx as usize;
                if gi < nf && !reach_f[gi] {
                    reach_f[gi] = true;
                    stack_f.push(gi);
                }
            }
            for p in f.referenced_premises() {
                if p < nf && !reach_f[p] {
                    reach_f[p] = true;
                    stack_f.push(p);
                }
            }
        }

        // 2. Reachable expressions from kept facts + `goal_expr_idx` + `extra_root_exprs`.
        let ne = self.arena.exprs.len();
        let mut reach_e = vec![false; ne];
        if (goal_expr_idx as usize) < ne {
            reach_e[goal_expr_idx as usize] = true;
        }
        for &re in extra_root_exprs {
            if (re as usize) < ne {
                reach_e[re as usize] = true;
            }
        }
        let mark_e = |e: u32, r: &mut [bool]| {
            if (e as usize) < r.len() {
                r[e as usize] = true;
            }
        };
        for (fi, &rf) in reach_f.iter().enumerate() {
            if !rf {
                continue;
            }
            let f = &self.facts[fi];
            if !(f.cls == 2 && f.n3_or_cut == 0) {
                mark_e(f.a_expr, &mut reach_e);
            }
            if !(f.cls == 2 && f.n3_or_cut <= 1) && !(f.cls == 3 && f.f3_hi == 1) {
                mark_e(f.b_expr, &mut reach_e);
            }
            if matches!(f.cls, 0 | 5 | 6) || (f.cls == 4 && f.op_tag == 0) {
                mark_e(f.c_field, &mut reach_e);
            }
            match &f.rule {
                ZoleanFactRule::CongSubstApp { e1, e2, e3, .. } => {
                    mark_e(*e1, &mut reach_e);
                    if let Some(x) = *e2 { mark_e(x, &mut reach_e); }
                    if let Some(x) = *e3 { mark_e(x, &mut reach_e); }
                }
                ZoleanFactRule::BindIota { step_arg_expr, e1, e2, e3, l_or_e4, .. } => {
                    if let Some(x) = *step_arg_expr { mark_e(x, &mut reach_e); }
                    if let Some(x) = *e1 { mark_e(x, &mut reach_e); }
                    if let Some(x) = *e2 { mark_e(x, &mut reach_e); }
                    if let Some(x) = *e3 { mark_e(x, &mut reach_e); }
                    if let Some((x, false)) = *l_or_e4 { mark_e(x, &mut reach_e); }
                }
                _ => {}
            }
        }
        // Close `reach_e` downward over expression children (indices are strictly `< parent`).
        for ei in (0..ne).rev() {
            if !reach_e[ei] {
                continue;
            }
            match self.arena.exprs[ei].kind {
                ZoleanExprKind::App(f, a)
                | ZoleanExprKind::Lam(f, a)
                | ZoleanExprKind::ForallE(f, a) => {
                    reach_e[f as usize] = true;
                    reach_e[a as usize] = true;
                }
                ZoleanExprKind::LetE(t, v, b) => {
                    reach_e[t as usize] = true;
                    reach_e[v as usize] = true;
                    reach_e[b as usize] = true;
                }
                ZoleanExprKind::Proj { expr, .. } => {
                    reach_e[expr as usize] = true;
                }
                _ => {}
            }
        }

        // 3. Reachable levels from kept expressions + facts + `extra_root_lvls`.
        let nl = self.arena.levels.len();
        let mut reach_l = vec![false; nl];
        for &rl in extra_root_lvls {
            if (rl as usize) < nl {
                reach_l[rl as usize] = true;
            }
        }
        for (ei, &re) in reach_e.iter().enumerate() {
            if !re {
                continue;
            }
            match self.arena.exprs[ei].kind {
                ZoleanExprKind::Sort(u) => reach_l[u as usize] = true,
                ZoleanExprKind::Const { ulst, .. } => reach_l[ulst as usize] = true,
                _ => {}
            }
        }
        for (fi, &rf) in reach_f.iter().enumerate() {
            if !rf {
                continue;
            }
            match &self.facts[fi].rule {
                ZoleanFactRule::CiteEnvCanon { canon_ulst, .. } => {
                    reach_l[*canon_ulst as usize] = true;
                }
                ZoleanFactRule::CongSubstApp { l1, l2, .. } => {
                    if let Some(l) = *l1 { reach_l[l as usize] = true; }
                    if let Some(l) = *l2 { reach_l[l as usize] = true; }
                }
                ZoleanFactRule::BindIota { l_or_e4, imax_lvl, .. } => {
                    if let Some((l, true)) = *l_or_e4 { reach_l[l as usize] = true; }
                    if let Some(l) = *imax_lvl { reach_l[l as usize] = true; }
                }
                _ => {}
            }
        }
        for li in (0..nl).rev() {
            if !reach_l[li] {
                continue;
            }
            match self.arena.levels[li].kind {
                ZoleanLevelKind::Succ(u) => reach_l[u as usize] = true,
                ZoleanLevelKind::Max(a, b)
                | ZoleanLevelKind::Imax(a, b)
                | ZoleanLevelKind::ListCons(a, b) => {
                    reach_l[a as usize] = true;
                    reach_l[b as usize] = true;
                }
                _ => {}
            }
        }

        // 4. Compact & remap levels, expressions, and facts in ascending order (preserving topology!).
        let mut l_remap = vec![u32::MAX; nl];
        let mut levels = Vec::new();
        for (li, &rl) in reach_l.iter().enumerate() {
            if !rl {
                continue;
            }
            let k = match self.arena.levels[li].kind {
                ZoleanLevelKind::Zero => ZoleanLevelKind::Zero,
                ZoleanLevelKind::Succ(u) => ZoleanLevelKind::Succ(l_remap[u as usize]),
                ZoleanLevelKind::Max(a, b) => ZoleanLevelKind::Max(l_remap[a as usize], l_remap[b as usize]),
                ZoleanLevelKind::Imax(a, b) => ZoleanLevelKind::Imax(l_remap[a as usize], l_remap[b as usize]),
                ZoleanLevelKind::Param(p) => ZoleanLevelKind::Param(p),
                ZoleanLevelKind::ListNil => ZoleanLevelKind::ListNil,
                ZoleanLevelKind::ListCons(h, t) => {
                    ZoleanLevelKind::ListCons(l_remap[h as usize], l_remap[t as usize])
                }
            };
            l_remap[li] = levels.len() as u32;
            levels.push(k);
        }

        let mut e_remap = vec![u32::MAX; ne];
        let mut exprs = Vec::new();
        for (ei, &re) in reach_e.iter().enumerate() {
            if !re {
                continue;
            }
            let k = match self.arena.exprs[ei].kind {
                ZoleanExprKind::Bvar(i) => ZoleanExprKind::Bvar(i),
                ZoleanExprKind::Fvar(x) => ZoleanExprKind::Fvar(x),
                ZoleanExprKind::Sort(u) => ZoleanExprKind::Sort(l_remap[u as usize]),
                ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, ctor_env_idx } => {
                    ZoleanExprKind::Const {
                        const_id,
                        ulst: l_remap[ulst as usize],
                        is_ctor_nf,
                        ctor_env_idx,
                    }
                }
                ZoleanExprKind::App(f, a) => ZoleanExprKind::App(e_remap[f as usize], e_remap[a as usize]),
                ZoleanExprKind::Lam(t, b) => ZoleanExprKind::Lam(e_remap[t as usize], e_remap[b as usize]),
                ZoleanExprKind::ForallE(t, b) => {
                    ZoleanExprKind::ForallE(e_remap[t as usize], e_remap[b as usize])
                }
                ZoleanExprKind::LetE(t, v, b) => {
                    ZoleanExprKind::LetE(e_remap[t as usize], e_remap[v as usize], e_remap[b as usize])
                }
                ZoleanExprKind::LitNat(n) => ZoleanExprKind::LitNat(n),
                ZoleanExprKind::Proj { struct_id, field_idx, expr } => ZoleanExprKind::Proj {
                    struct_id,
                    field_idx,
                    expr: e_remap[expr as usize],
                },
                other @ ZoleanExprKind::OpaqueSubterm { .. } => other,
            };
            e_remap[ei] = exprs.len() as u32;
            exprs.push(k);
        }

        let me = |e: u32| -> u32 {
            let idx = e as usize;
            if idx < e_remap.len() && e_remap[idx] != u32::MAX {
                e_remap[idx]
            } else {
                0
            }
        };
        let ml = |l: u32| -> u32 { l_remap[l as usize] };

        let mut f_remap = vec![usize::MAX; nf];
        let mut facts = Vec::new();
        for (fi, &rf) in reach_f.iter().enumerate() {
            if !rf {
                continue;
            }
            let old = &self.facts[fi];
            let new_idx = facts.len();
            f_remap[fi] = new_idx;
            let mp = |p: Option<usize>| p.map(|i| f_remap[i]);
            let rule = match &old.rule {
                ZoleanFactRule::CiteEnv { sub, decl_kind, env_idx, raw_hash, poly_prem } => {
                    ZoleanFactRule::CiteEnv {
                        sub: *sub,
                        decl_kind: *decl_kind,
                        env_idx: *env_idx,
                        raw_hash: *raw_hash,
                        poly_prem: mp(*poly_prem),
                    }
                }
                ZoleanFactRule::CiteEnvCanon { sub, decl_kind, env_idx, raw_hash, canon_ulst } => {
                    ZoleanFactRule::CiteEnvCanon {
                        sub: *sub,
                        decl_kind: *decl_kind,
                        env_idx: *env_idx,
                        raw_hash: *raw_hash,
                        canon_ulst: ml(*canon_ulst),
                    }
                }
                ZoleanFactRule::BusImportHyp { port_idx, schema } => {
                    ZoleanFactRule::BusImportHyp { port_idx: *port_idx, schema: *schema }
                }
                ZoleanFactRule::CtxNil => ZoleanFactRule::CtxNil,
                ZoleanFactRule::CtxDecl { parent_fact } => {
                    ZoleanFactRule::CtxDecl { parent_fact: f_remap[*parent_fact] }
                }
                ZoleanFactRule::MemHere { ctx_fact } => {
                    ZoleanFactRule::MemHere { ctx_fact: f_remap[*ctx_fact] }
                }
                ZoleanFactRule::MemThere { ctx_fact, prev_mem } => ZoleanFactRule::MemThere {
                    ctx_fact: f_remap[*ctx_fact],
                    prev_mem: f_remap[*prev_mem],
                },
                ZoleanFactRule::EqStruct { sub, p1, p2 } => ZoleanFactRule::EqStruct {
                    sub: *sub,
                    p1: mp(*p1),
                    p2: mp(*p2),
                },
                ZoleanFactRule::CongSubstApp {
                    sub,
                    lift_on_inst_eq,
                    p1,
                    p2,
                    p3,
                    e1,
                    e2,
                    e3,
                    l1,
                    l2,
                } => ZoleanFactRule::CongSubstApp {
                    sub: *sub,
                    lift_on_inst_eq: *lift_on_inst_eq,
                    p1: mp(*p1),
                    p2: mp(*p2),
                    p3: mp(*p3),
                    e1: me(*e1),
                    e2: e2.map(&me),
                    e3: e3.map(&me),
                    l1: l1.map(&ml),
                    l2: l2.map(&ml),
                },
                ZoleanFactRule::BindIota {
                    sub,
                    prems,
                    step_arg_expr,
                    e1,
                    e2,
                    e3,
                    l_or_e4,
                    imax_lvl,
                } => ZoleanFactRule::BindIota {
                    sub: *sub,
                    prems: core::array::from_fn(|k| mp(prems[k])),
                    step_arg_expr: step_arg_expr.map(&me),
                    e1: e1.map(&me),
                    e2: e2.map(&me),
                    e3: e3.map(&me),
                    l_or_e4: l_or_e4.map(|(idx, is_l)| (if is_l { ml(idx) } else { me(idx) }, is_l)),
                    imax_lvl: imax_lvl.map(&ml),
                },
                ZoleanFactRule::NatArith { is_mul, lhs_ty } => ZoleanFactRule::NatArith {
                    is_mul: *is_mul,
                    lhs_ty: mp(*lhs_ty),
                },
            };
            let g_ctx = if old.g_ctx == EMPTY_CTX_SENTINEL {
                EMPTY_CTX_SENTINEL
            } else {
                f_remap[old.g_ctx as usize] as u32
            };
            let c_field = if matches!(old.cls, 0 | 5 | 6) || (old.cls == 4 && old.op_tag == 0) {
                me(old.c_field)
            } else {
                old.c_field
            };
            facts.push(ZoleanFactStep {
                rank: (new_idx + 1) as u32,
                cls: old.cls,
                n3_or_cut: old.n3_or_cut,
                op_tag: old.op_tag,
                g_ctx,
                c_field,
                a_expr: me(old.a_expr),
                b_expr: me(old.b_expr),
                f3_lo: old.f3_lo,
                f3_hi: old.f3_hi,
                force_cut: old.force_cut,
                rule,
            });
        }

        // Count cuts (`cls == 2 || force_cut || fanout >= 2`).
        let mut fanout = vec![0usize; facts.len()];
        let new_goal_fact = if goal_fact_idx < nf { f_remap[goal_fact_idx] } else { 0 };
        if new_goal_fact < fanout.len() {
            fanout[new_goal_fact] += 1;
        }
        for &rf in &extra_root_facts {
            if rf < nf {
                let mapped = f_remap[rf];
                if mapped < fanout.len() {
                    fanout[mapped] += 1;
                }
            }
        }
        for f in &facts {
            for p in f.referenced_premises() {
                if p < fanout.len() {
                    fanout[p] += 1;
                }
            }
        }
        let cuts = facts
            .iter()
            .enumerate()
            .filter(|(i, f)| f.cls == 2 || f.cls == 6 || f.force_cut || fanout[*i] >= 2)
            .count();

        self.stats.levels = levels.len();
        self.stats.exprs = exprs.len();
        self.stats.facts_pruned = facts.len();
        self.stats.cuts = cuts;
        self.stats.fvar_bloom_shortcuts = self.arena.fvar_bloom_shortcuts;

        let wit = ZoleanWitness {
            levels,
            exprs,
            facts,
            goal_fact_idx: new_goal_fact,
            goal_expr_idx: me(goal_expr_idx),
            bus_ports,
            nat_env_idx: if self.used_nat_lit { self.env.nat_config } else { None },
            reflect: None,
        };
        let f_remap = typed_of.into_iter().map(|t| t.map_or(usize::MAX, |t| f_remap[t])).collect();
        Ok((wit, self.stats, l_remap, e_remap, f_remap))
    }
}

// ------------------------------------------------------------------------------------------------
// 5b. In-Circuit Custom User Inductive Compiler (`R_17 .. R_23` of `zklean_semvm.sembook`)
// ------------------------------------------------------------------------------------------------

/// Result of compiling a user-submitted `#IND / #CTOR / #REC` block + theorem against a base
/// [`HolographicExportEnv`] that contains **zero** pre-trusted entries for the custom inductive.
///
/// Includes the verified extended environment [`Self::ext_env`] with dynamically allocated
/// non-colliding IDs (`ind_id < rec_id < ctor_ids[0] < ...`) so subsequent custom inductive blocks
/// can compose directly on top of this block!
#[derive(Clone, Debug)]
pub struct CompiledCustomInductive {
    pub ind_name: String,
    pub thm_name: String,
    pub ind_id: u64,
    pub rec_id: u64,
    pub ctor_ids: Vec<u64>,
    pub base_env_root: BinDigest,
    pub ext_env_root: BinDigest,
    pub ext_env: HolographicExportEnv,
    pub goal_expr_hash: BinDigest,
    pub witness: CustomInductiveWitness,
    pub tmp_stats: DerivationStats,
    pub ext_stats: DerivationStats,
}

fn expr_ind_free_check(
    arena: &DagArena,
    e: ExprId,
    forbidden_min_const_id: u64,
) -> Result<(), ZoleanError> {
    match arena.exprs[e as usize].kind {
        ZoleanExprKind::Bvar(_) | ZoleanExprKind::Fvar(_) | ZoleanExprKind::Sort(_) | ZoleanExprKind::LitNat(_) => Ok(()),
        ZoleanExprKind::Const { const_id, .. } => {
            if const_id >= forbidden_min_const_id {
                Err(ZoleanError::InvalidWitness(format!(
                    "non-positive or forbidden custom inductive occurrence (const_id {const_id} >= {forbidden_min_const_id})"
                )))
            } else {
                Ok(())
            }
        }
        ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
            expr_ind_free_check(arena, f, forbidden_min_const_id)?;
            expr_ind_free_check(arena, a, forbidden_min_const_id)
        }
        ZoleanExprKind::LetE(t, v, b) => {
            expr_ind_free_check(arena, t, forbidden_min_const_id)?;
            expr_ind_free_check(arena, v, forbidden_min_const_id)?;
            expr_ind_free_check(arena, b, forbidden_min_const_id)
        }
        ZoleanExprKind::Proj { struct_id, expr, .. } => {
            if struct_id >= forbidden_min_const_id {
                return Err(ZoleanError::InvalidWitness(format!(
                    "forbidden custom inductive projection (struct_id {struct_id} >= {forbidden_min_const_id})"
                )));
            }
            expr_ind_free_check(arena, expr, forbidden_min_const_id)
        }
        ZoleanExprKind::OpaqueSubterm { .. } => Err(ZoleanError::InvalidWitness(
            "opaque subterms are forbidden in custom inductive definitions".into(),
        )),
    }
}

fn check_valid_ind_app(
    arena: &DagArena,
    e: ExprId,
    ind_id: u64,
    ind_ulst: LvlId,
    np: usize,
    ni: usize,
    depth: usize,
) -> Result<Vec<ExprId>, ZoleanError> {
    let (head, args) = arena.get_app_fn_args(e);
    match arena.exprs[head as usize].kind {
        ZoleanExprKind::Const { const_id, ulst, .. }
            if const_id == ind_id && arena.ulst_equiv(ulst, ind_ulst) => {}
        _ => {
            return Err(ZoleanError::InvalidWitness(
                "invalid inductive application head in constructor field or result".into(),
            ));
        }
    }
    if args.len() != np + ni {
        return Err(ZoleanError::InvalidWitness(format!(
            "inductive application arity mismatch: expected {}, got {}",
            np + ni,
            args.len()
        )));
    }
    for (p_idx, &arg) in args[..np].iter().enumerate() {
        let expected_bvar = (depth + np - 1 - p_idx) as u64;
        if arena.exprs[arg as usize].kind != ZoleanExprKind::Bvar(expected_bvar) {
            return Err(ZoleanError::InvalidWitness(format!(
                "non-uniform inductive parameter argument at pos {p_idx}: expected bvar {expected_bvar}"
            )));
        }
    }
    for &idx_arg in &args[np..] {
        expr_ind_free_check(arena, idx_arg, ind_id)?;
    }
    Ok(args[np..].to_vec())
}

fn check_strict_pos_field(
    arena: &DagArena,
    e: ExprId,
    ind_id: u64,
    ind_ulst: LvlId,
    np: usize,
    ni: usize,
    depth: usize,
) -> Result<(bool, u16), ZoleanError> {
    if expr_ind_free_check(arena, e, ind_id).is_ok() {
        return Ok((false, 0));
    }
    let mut cur = e;
    let mut n_ys = 0u16;
    while let ZoleanExprKind::ForallE(dom, body) = arena.exprs[cur as usize].kind {
        // Strict positivity: left arrow domain MUST be strictly free of `ind_id` (and `>= ind_id`)!
        expr_ind_free_check(arena, dom, ind_id)?;
        n_ys = n_ys.checked_add(1).ok_or_else(|| {
            ZoleanError::InvalidWitness("recursive field arrow depth overflow".into())
        })?;
        cur = body;
    }
    check_valid_ind_app(arena, cur, ind_id, ind_ulst, np, ni, depth + n_ys as usize)?;
    Ok((true, n_ys))
}

/// Compile a brand-new user-defined custom inductive (`#IND / #CTOR / #REC`) + theorem (`#THM`)
/// against `base_env` (which contains **zero** pre-trusted entries for `ind_name`, its constructors,
/// or `rec_name`), producing a ready-to-prove [`CustomInductiveWitness`] for `R_23: custom_ind_root`
/// together with the verified extended environment [`CompiledCustomInductive::ext_env`]!
///
/// Validates strict positivity (first-order recursive fields `n_ys == 0`, rejecting `(Bad -> False) -> Bad`
/// and `Hide Bad` aliases), 2-word 128-bit SWAR universe bounds (`Type 1` in `Type 0` rejected),
/// the `Prop` large-elimination guard (`PropBool` 2-ctor large elim rejected), wire capacities
/// (`num_params, num_indices, ctors <= 255`, `rec_motive_lvls.len() <= 4`), and canonical `#REC` + `#RR`.
pub fn compile_custom_inductive_and_theorem(
    base_env: &HolographicExportEnv,
    file: &LeanExportFile,
    ind_name: &str,
    rec_name: &str,
    rec_motive_lvls: &[u64],
    thm_name: &str,
    export_salt: Option<[u64; 4]>,
) -> Result<CompiledCustomInductive, ZoleanError> {
    compile_custom_inductive_inner(
        base_env,
        file,
        ind_name,
        &[],
        rec_name,
        rec_motive_lvls,
        thm_name,
        &[],
        export_salt,
        true,
    )
}

/// Universe-polymorphic variant of [`compile_custom_inductive_and_theorem`]: instantiates the
/// custom inductive & constructors at concrete closed universe arguments `ind_lvl_args` (`len <= 3`)
/// and checks `thm_name` at `thm_lvl_args`, wiring all closed `DeclTyping` & `RecRuleSchema`
/// leaves into `ext_env` for downstream citations and multi-block composition.
#[allow(clippy::too_many_arguments)]
pub fn compile_custom_inductive_and_theorem_with_levels(
    base_env: &HolographicExportEnv,
    file: &LeanExportFile,
    ind_name: &str,
    ind_lvl_args: &[u64],
    rec_name: &str,
    rec_motive_lvls: &[u64],
    thm_name: &str,
    thm_lvl_args: &[u64],
    export_salt: Option<[u64; 4]>,
) -> Result<CompiledCustomInductive, ZoleanError> {
    compile_custom_inductive_inner(
        base_env,
        file,
        ind_name,
        ind_lvl_args,
        rec_name,
        rec_motive_lvls,
        thm_name,
        thm_lvl_args,
        export_salt,
        true,
    )
}

#[cfg(test)]
#[allow(clippy::too_many_arguments)]
pub(crate) fn compile_custom_inductive_unchecked(
    base_env: &HolographicExportEnv,
    file: &LeanExportFile,
    ind_name: &str,
    rec_name: &str,
    rec_motive_lvls: &[u64],
    thm_name: &str,
    export_salt: Option<[u64; 4]>,
) -> Result<CompiledCustomInductive, ZoleanError> {
    compile_custom_inductive_inner(
        base_env,
        file,
        ind_name,
        &[],
        rec_name,
        rec_motive_lvls,
        thm_name,
        &[],
        export_salt,
        false,
    )
}

#[allow(clippy::too_many_arguments)]
fn compile_custom_inductive_inner(
    base_env: &HolographicExportEnv,
    file: &LeanExportFile,
    ind_name: &str,
    ind_lvl_args: &[u64],
    rec_name: &str,
    rec_motive_lvls: &[u64],
    thm_name: &str,
    thm_lvl_args: &[u64],
    export_salt: Option<[u64; 4]>,
    strict_check: bool,
) -> Result<CompiledCustomInductive, ZoleanError> {
    let require_fresh = |name: &str| {
        if let Some(id) = base_env.const_id(name) {
            return Err(ZoleanError::InvalidWitness(format!(
                "custom declaration '{name}' shadows base constant {id}"
            )));
        }
        Ok(())
    };
    require_fresh(ind_name)?;
    require_fresh(rec_name)?;
    if strict_check && rec_motive_lvls.len() > 4 {
        return Err(ZoleanError::InvalidWitness(format!(
            "custom inductive supports at most 4 recursor motive instantiations in R_23 (got {})",
            rec_motive_lvls.len()
        )));
    }

    // 1. Locate `#IND`, `#CTOR`s, and `#REC` in `file` and validate wire capacities early!
    let ind_decl = file.find_decl(ind_name).ok_or_else(|| {
        ZoleanError::InvalidWitness(format!("custom #IND '{ind_name}' not found in .export"))
    })?;
    let (ind_ty_id, num_params_u8, num_indices_u8, ind_ctor_nids, ind_lparams) = match ind_decl {
        ExportDecl::Inductive {
            ty,
            num_params,
            num_indices,
            all,
            ctors,
            is_unsafe,
            num_nested,
            lparams,
            ..
        } => {
            if strict_check && (*is_unsafe || *num_nested != 0 || all.len() != 1) {
                return Err(ZoleanError::InvalidWitness(format!(
                    "custom inductive '{ind_name}' must be safe, single-type, non-nested"
                )));
            }
            if lparams.len() > 3 {
                return Err(ZoleanError::InvalidWitness(
                    "custom inductive supports <= 3 universe parameters (2-word SWAR)".into(),
                ));
            }
            if *num_indices != 0 && strict_check {
                return Err(ZoleanError::InvalidWitness(
                    "in-circuit custom inductive recursor currently requires num_indices == 0".into(),
                ));
            }
            let np_u8 = u8::try_from(*num_params).map_err(|_| {
                ZoleanError::InvalidWitness(format!(
                    "custom inductive '{ind_name}' num_params ({num_params}) exceeds wire limit 255"
                ))
            })?;
            let ni_u8 = u8::try_from(*num_indices).map_err(|_| {
                ZoleanError::InvalidWitness(format!(
                    "custom inductive '{ind_name}' num_indices ({num_indices}) exceeds wire limit 255"
                ))
            })?;
            let _ = u8::try_from(ctors.len()).map_err(|_| {
                ZoleanError::InvalidWitness(format!(
                    "custom inductive '{ind_name}' constructor count ({}) exceeds wire limit 255",
                    ctors.len()
                ))
            })?;
            (*ty, np_u8, ni_u8, ctors.clone(), lparams.clone())
        }
        _ => {
            return Err(ZoleanError::InvalidWitness(format!(
                "declaration '{ind_name}' is not a #IND"
            )));
        }
    };
    let num_params = num_params_u8 as usize;
    let num_indices = num_indices_u8 as usize;
    let ind_lvl_vals: Vec<u64> = if ind_lvl_args.is_empty() && ind_lparams.is_empty() {
        Vec::new()
    } else if ind_lvl_args.len() == ind_lparams.len() {
        ind_lvl_args.to_vec()
    } else {
        return Err(ZoleanError::InvalidWitness(format!(
            "custom inductive '{ind_name}' expects {} closed universe args, got {}",
            ind_lparams.len(),
            ind_lvl_args.len()
        )));
    };

    let rec_decl = file.find_decl(rec_name).ok_or_else(|| {
        ZoleanError::InvalidWitness(format!("custom #REC '{rec_name}' not found in .export"))
    })?;
    let (rec_ty_id, rec_rule_ids, rec_lparams, rec_is_k) = match rec_decl {
        ExportDecl::Recursor { ty, rules, lparams, is_k, .. } => {
            (*ty, rules.clone(), lparams.clone(), *is_k)
        }
        _ => {
            return Err(ZoleanError::InvalidWitness(format!(
                "declaration '{rec_name}' is not a #REC"
            )));
        }
    };

    let mut ctor_specs: Vec<(String, ExportExprId, usize, Vec<ExportNameId>)> =
        Vec::with_capacity(ind_ctor_nids.len());
    for &cid_nid in &ind_ctor_nids {
        let cname = file.name_str(cid_nid)?.to_owned();
        require_fresh(&cname)?;
        let cdecl = file.find_decl(&cname).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("custom #CTOR '{cname}' not found"))
        })?;
        match cdecl {
            ExportDecl::Ctor { ty, num_fields, lparams, .. } => {
                if *num_fields >= 4096 {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "custom ctor '{cname}' has {num_fields} fields; R_19 takes fewer than 4096"
                    )));
                }
                ctor_specs.push((cname, *ty, *num_fields as usize, lparams.clone()));
            }
            _ => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "declaration '{cname}' is not a #CTOR"
                )));
            }
        }
    }

    // 2. Dynamically allocate strictly monotonic fresh custom constant IDs above `base_env`:
    //    `base_max < ind_id < rec_id < ctor_ids[0] < ... < ctor_ids[K-1]`,
    //    allowing multi-block custom inductive chains with zero ID collisions!
    let ind_id = base_env.next_custom_const_id();
    // The name table of a pinned interface may reserve IDs without an AST.
    // Check room for the whole block before computing any of its offsets.
    if ind_id.checked_add(1 + ctor_specs.len() as u64).is_none() {
        return Err(ZoleanError::InvalidWitness("custom constant ID space exhausted".into()));
    }
    let rec_id = ind_id + 1;
    let ctor_ids: Vec<u64> = (0..ctor_specs.len())
        .map(|r| ind_id + 2 + r as u64)
        .collect();
    let num_ctors = ctor_specs.len();
    let ind_num_lparams = u8::try_from(ind_lparams.len()).map_err(|_| {
        ZoleanError::InvalidWitness("custom inductive lparams exceeds u8".into())
    })?;

    // 3. Build `tmp_env = base_env U { ind_id : ind_type[ind_lvl_vals] }` (ZERO ctors, ZERO recursor!).
    let mut tmp_env = base_env.clone();
    tmp_env.name_to_const_id.insert(ind_name.to_owned(), ind_id);
    tmp_env.const_id_to_name.insert(ind_id, ind_name.to_owned());
    let ind_type_poly_env = lower_export_expr(
        file,
        ind_ty_id,
        &ind_lparams,
        &tmp_env.name_to_const_id,
        &mut tmp_env.arena,
    )?;
    let ind_inst_lvls_env: Vec<LvlId> = ind_lvl_vals
        .iter()
        .map(|&v| tmp_env.arena.intern_lvl_nat(v))
        .collect();
    let ind_type_env = tmp_env.arena.inst_levels_expr(ind_type_poly_env, &ind_inst_lvls_env);
    let ind_ulst_env = tmp_env.arena.intern_ulst(&ind_inst_lvls_env);
    let ind_ulst_h = tmp_env.arena.levels[ind_ulst_env as usize].hash256;
    let ind_ty_h = tmp_env.arena.exprs[ind_type_env as usize].hash256;
    let ind_raw_hash = if ind_num_lparams == 0 {
        ind_ty_h
    } else {
        ts12([
            ind_ulst_h[0],
            ind_ulst_h[1],
            ind_ulst_h[2],
            ind_ulst_h[3],
            ind_ty_h[0],
            ind_ty_h[1],
            ind_ty_h[2],
            ind_ty_h[3],
        ])
    };
    let tmp_ind_leaf = ZoleanEnvEntry::DeclTyping {
        const_id: ind_id,
        num_us: ind_num_lparams,
        decl_kind: ZoleanDeclKind::Inductive,
        raw_hash: ind_raw_hash,
    };
    let (tmp_holo, tmp_ind_idx) = base_env.holo.extend_with_delta_leaves(std::slice::from_ref(&tmp_ind_leaf))?;
    tmp_env.holo = tmp_holo;
    tmp_env.decls.insert(
        ind_id,
        CompiledDecl {
            name: ind_name.to_owned(),
            const_id: ind_id,
            num_lparams: ind_num_lparams,
            ty: ind_type_poly_env,
            kind: CompiledDeclKind::Inductive(CompiledIndInfo {
                num_params: num_params as u16,
                num_indices: num_indices as u16,
                ctors: ctor_ids.clone(),
                is_rec: true,
                rec_id: Some(rec_id),
            }),
        },
    );
    tmp_env.typing_table.insert(
        (ind_id, ind_lvl_vals.clone()),
        EnvTypingRef {
            env_idx: tmp_ind_idx,
            decl_kind: ZoleanDeclKind::Inductive,
            raw_hash: ind_raw_hash,
            inst_ty: ind_type_env,
        },
    );

    // Symbol table containing `ind`, `rec`, and `ctors` for lowering `#REC` and `#RR` RHSs.
    let mut full_sym = tmp_env.name_to_const_id.clone();
    full_sym.insert(rec_name.to_owned(), rec_id);
    for (r, (cname, _, _, _)) in ctor_specs.iter().enumerate() {
        full_sym.insert(cname.clone(), ctor_ids[r]);
    }

    // 4. Compile `tmp_witness` derivations in `tmp_env` (strictly non-circular: no ctors/rec in env!).
    let mut tmp_comp = ZoleanDerivationCompiler::new(&tmp_env);
    let mut extra_facts: Vec<FactIdx> = Vec::new();
    let mut extra_exprs: Vec<ExprId> = Vec::new();
    let mut extra_lvls: Vec<LvlId> = Vec::new();

    let ind_inst_lvls: Vec<LvlId> = ind_lvl_vals
        .iter()
        .map(|&v| tmp_comp.arena.intern_lvl_nat(v))
        .collect();
    let ind_ulst = tmp_comp.arena.intern_ulst(&ind_inst_lvls);
    extra_lvls.push(ind_ulst);

    let ind_type_expr = tmp_comp.arena.copy_expr_from(&tmp_env.arena, ind_type_env);
    extra_exprs.push(ind_type_expr);
    if strict_check {
        expr_ind_free_check(&tmp_comp.arena, ind_type_expr, ind_id)?;
    }

    // Derive `∅ ⊢ ind_type : Sort _` (closed via `CloseEmptyCtx` for `R_23`).
    let (ind_sort_nil_f, _) = tmp_comp.ensure_sort(tmp_comp.ctx_nil, ind_type_expr)?;
    let nil_f = tmp_comp.ctxs[tmp_comp.ctx_nil].fact_idx;
    let ind_sort_ty = tmp_comp.facts[ind_sort_nil_f].b_expr;
    let ind_type_sort_fact = tmp_comp.push_fact(ZoleanFactStep {
        rank: 0,
        cls: 1,
        n3_or_cut: 0,
        op_tag: 0,
        g_ctx: EMPTY_CTX_SENTINEL,
        c_field: 0,
        a_expr: ind_type_expr,
        b_expr: ind_sort_ty,
        f3_lo: 0,
        f3_hi: 0,
        force_cut: false,
        rule: ZoleanFactRule::EqStruct {
            sub: 4,
            p1: Some(ind_sort_nil_f),
            p2: Some(nil_f),
        },
    });
    extra_facts.push(ind_type_sort_fact);

    // Walk `np` params + `ni` indices of `ind_type_expr` down to `Sort u_res`.
    let mut param_ty_exprs = Vec::with_capacity(num_params);
    let mut idx_ty_exprs = Vec::with_capacity(num_indices);
    let mut cur_ind = ind_type_expr;
    for _ in 0..num_params {
        let ZoleanExprKind::ForallE(dom, body) = tmp_comp.arena.exprs[cur_ind as usize].kind else {
            return Err(ZoleanError::InvalidWitness("ind_type too few parameter binders".into()));
        };
        param_ty_exprs.push(dom);
        extra_exprs.push(dom);
        cur_ind = body;
    }
    for _ in 0..num_indices {
        let ZoleanExprKind::ForallE(dom, body) = tmp_comp.arena.exprs[cur_ind as usize].kind else {
            return Err(ZoleanError::InvalidWitness("ind_type too few index binders".into()));
        };
        idx_ty_exprs.push(dom);
        extra_exprs.push(dom);
        cur_ind = body;
    }
    let ZoleanExprKind::Sort(u_res_lvl) = tmp_comp.arena.exprs[cur_ind as usize].kind else {
        return Err(ZoleanError::InvalidWitness("ind_type does not end in Sort".into()));
    };
    extra_lvls.push(u_res_lvl);
    let res_swar = tmp_comp.arena.levels[u_res_lvl as usize]
        .swar128
        .ok_or_else(|| ZoleanError::InvalidWitness("u_res outside 2-word SWAR domain".into()))?;

    // Helper: open a bound expression under a stack of local `fvar`s (`fvars[0]` = outermost),
    // and emit the exact `ABS_CHAIN` (`R_19 phase 2`) back to terminal `CtxNil`.
    let open_and_build_links = |comp: &mut ZoleanDerivationCompiler,
                                ctx_stack: &[(CtxId, u32)],
                                bound_expr: ExprId,
                                extra_f: &mut Vec<FactIdx>|
     -> (ExprId, Vec<CustomInductiveOpenLink>) {
        if comp.arena.exprs[bound_expr as usize].bvar_range == 0 {
            return (bound_expr, Vec::new());
        }
        // Substitute outermost-to-innermost: `ctx_stack[0]` is highest `bvar` (`len - 1`).
        let mut opened = bound_expr;
        let n = ctx_stack.len();
        for (i, &(_, fv)) in ctx_stack.iter().enumerate() {
            let fv_e = comp.arena.intern_expr(ZoleanExprKind::Fvar(fv as u64));
            let cut = (n - 1 - i) as u16;
            opened = comp.arena.inst_at_pure(cut, fv_e, opened);
        }
        // Build `ABS_CHAIN` innermost-to-outermost (`cut = 0, 1, ..., n-1`) + terminal `CtxNil`!
        let mut links = Vec::with_capacity(n + 1);
        let mut cur_e = opened;
        for (step, &(cid, fv)) in ctx_stack.iter().rev().enumerate() {
            let (abs_f, next_e) = comp.emit_op(2, fv, 0, step as u16, cur_e);
            let ctx_f = comp.ctxs[cid].fact_idx;
            extra_f.push(ctx_f);
            extra_f.push(abs_f);
            links.push(CustomInductiveOpenLink { ctx_fact: ctx_f, abs_fact: Some(abs_f) });
            cur_e = next_e;
        }
        let nil_cf = comp.ctxs[comp.ctx_nil].fact_idx;
        extra_f.push(nil_cf);
        links.push(CustomInductiveOpenLink { ctx_fact: nil_cf, abs_fact: None });
        debug_assert_eq!(cur_e, bound_expr);
        (opened, links)
    };

    // 5. Analyze all `K` constructors in `tmp_comp`, building `delta_entries[1..=K]`.
    let mut delta_entries: Vec<ZoleanEnvEntry> = vec![tmp_ind_leaf];
    let mut ctor_wits: Vec<CustomInductiveCtorWitness> = Vec::with_capacity(num_ctors);
    let mut ctor_type_exprs_env: Vec<ExprId> = Vec::with_capacity(num_ctors);
    let mut ctor_type_poly_env: Vec<ExprId> = Vec::with_capacity(num_ctors);
    let mut all_prop = true;

    for (r, (_cname, cty_id, exp_nfields, clparams)) in ctor_specs.iter().enumerate() {
        let ctor_id = ctor_ids[r];
        let ctor_type_poly = lower_export_expr(
            file,
            *cty_id,
            clparams,
            &tmp_env.name_to_const_id,
            &mut tmp_comp.arena,
        )?;
        let ctor_type_expr = tmp_comp.arena.inst_levels_expr(ctor_type_poly, &ind_inst_lvls);
        extra_exprs.push(ctor_type_expr);
        ctor_type_poly_env.push(ctor_type_poly);
        ctor_type_exprs_env.push(ctor_type_expr);

        let ct_h = tmp_comp.arena.exprs[ctor_type_expr as usize].hash256;
        let ctor_raw_hash = if ind_num_lparams == 0 {
            ct_h
        } else {
            let ul_h = tmp_comp.arena.levels[ind_ulst as usize].hash256;
            ts12([ul_h[0], ul_h[1], ul_h[2], ul_h[3], ct_h[0], ct_h[1], ct_h[2], ct_h[3]])
        };
        delta_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: ctor_id,
            num_us: ind_num_lparams,
            decl_kind: ZoleanDeclKind::Ctor,
            raw_hash: ctor_raw_hash,
        });

        // Peel `np` parameters.
        let mut cur_e = ctor_type_expr;
        let mut cur_ctx = tmp_comp.ctx_nil;
        let mut ctx_stack: Vec<(CtxId, u32)> = Vec::new();
        let mut param_ctxs: Vec<CustomInductiveParamCtx> = Vec::with_capacity(num_params);
        for p_idx in 0..num_params {
            let ZoleanExprKind::ForallE(dom, body) = tmp_comp.arena.exprs[cur_e as usize].kind else {
                return Err(ZoleanError::InvalidWitness("ctor too few param binders".into()));
            };
            if dom != param_ty_exprs[p_idx] && strict_check {
                return Err(ZoleanError::InvalidWitness("ctor param type mismatch".into()));
            }
            let (dom_open, links) = open_and_build_links(&mut tmp_comp, &ctx_stack, dom, &mut extra_facts);
            let (next_ctx, fv) = tmp_comp.push_cdecl(cur_ctx, dom_open);
            let ctx_f = tmp_comp.ctxs[next_ctx].fact_idx;
            extra_facts.push(ctx_f);
            param_ctxs.push(CustomInductiveParamCtx { ctx_fact: ctx_f, open_links: links });
            ctx_stack.push((next_ctx, fv));
            cur_ctx = next_ctx;
            cur_e = body;
        }
        let init_ctx_fact = if ctx_stack.is_empty() {
            None
        } else {
            Some(tmp_comp.ctxs[cur_ctx].fact_idx)
        };

        // Peel `m_r` fields.
        let mut fields: Vec<CustomInductiveFieldWitness> = Vec::with_capacity(*exp_nfields);
        let mut rec_fields: Vec<(u16, u16)> = Vec::new();
        for j in 0..*exp_nfields {
            let ZoleanExprKind::ForallE(dom, body) = tmp_comp.arena.exprs[cur_e as usize].kind else {
                return Err(ZoleanError::InvalidWitness(format!(
                    "ctor {r} ended early before field {j}"
                )));
            };
            extra_exprs.push(dom);

            let (is_rec, exp_n_ys) = match check_strict_pos_field(
                &tmp_comp.arena,
                dom,
                ind_id,
                ind_ulst,
                num_params,
                num_indices,
                j,
            ) {
                Ok(v) => v,
                Err(e) if strict_check => return Err(e),
                Err(_) => (false, 0),
            };
            if is_rec {
                if strict_check && exp_n_ys != 0 {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "higher-order recursive constructor field (ctor {r} field {j}, n_ys = {exp_n_ys} > 0) is not supported by R_20"
                    )));
                }
                rec_fields.push((j as u16, exp_n_ys));
            }

            let (dom_open, open_links) =
                open_and_build_links(&mut tmp_comp, &ctx_stack, dom, &mut extra_facts);
            let (sort_f_raw, u_j_lvl) = tmp_comp.ensure_sort(cur_ctx, dom_open)?;
            extra_lvls.push(u_j_lvl);
            let cur_ctx_fact = if ctx_stack.is_empty() {
                None
            } else {
                Some(tmp_comp.ctxs[cur_ctx].fact_idx)
            };
            let field_sort_fact = if cur_ctx_fact.is_none() {
                let s_ty = tmp_comp.facts[sort_f_raw].b_expr;
                let cf_nil = tmp_comp.ctxs[tmp_comp.ctx_nil].fact_idx;
                let closed = tmp_comp.push_fact(ZoleanFactStep {
                    rank: 0,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: dom_open,
                    b_expr: s_ty,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct {
                        sub: 4,
                        p1: Some(sort_f_raw),
                        p2: Some(cf_nil),
                    },
                });
                extra_facts.push(closed);
                closed
            } else {
                extra_facts.push(sort_f_raw);
                sort_f_raw
            };

            let u_j_swar = tmp_comp.arena.levels[u_j_lvl as usize]
                .swar128
                .ok_or_else(|| ZoleanError::InvalidWitness("field level outside SWAR domain".into()))?;
            if strict_check && !swar128_is_zero(res_swar) && !swar128_leq(u_j_swar, res_swar) {
                return Err(ZoleanError::InvalidWitness(format!(
                    "universe bump smuggling rejected: constructor {r} field {j} sort exceeds inductive result universe"
                )));
            }
            if !swar128_is_zero(u_j_swar) {
                all_prop = false;
            }

            // `R_19` types every field in the context of all earlier ones.
            let next_ctx_fact = if j + 1 < *exp_nfields {
                let (nc, fv) = tmp_comp.push_cdecl(cur_ctx, dom_open);
                let ncf = tmp_comp.ctxs[nc].fact_idx;
                extra_facts.push(ncf);
                ctx_stack.push((nc, fv));
                cur_ctx = nc;
                Some(ncf)
            } else {
                None
            };

            fields.push(CustomInductiveFieldWitness {
                field_ty_expr: dom,
                is_rec,
                exp_n_ys,
                in_res_idx_bit: false,
                in_res_idx_pos: 0,
                u_j_lvl,
                cur_ctx_fact,
                field_sort_fact,
                open_links,
                next_ctx_fact,
            });
            cur_e = body;
        }
        let ctor_res_expr = cur_e;
        extra_exprs.push(ctor_res_expr);
        let res_idx_exprs = match check_valid_ind_app(
            &tmp_comp.arena,
            ctor_res_expr,
            ind_id,
            ind_ulst,
            num_params,
            num_indices,
            *exp_nfields,
        ) {
            Ok(v) => v,
            Err(e) if strict_check => return Err(e),
            Err(_) => Vec::new(),
        };
        for &rie in &res_idx_exprs {
            extra_exprs.push(rie);
        }

        ctor_wits.push(CustomInductiveCtorWitness {
            ctor_id,
            ctor_type_expr,
            param_ctxs,
            init_ctx_fact,
            fields,
            res_idx_exprs,
            rec_fields,
            ctor_res_expr,
        });
    }

    // 6. Compute `small_only` (`Prop` large-elimination guard).
    let allow_large = swar128_is_never_zero(res_swar)
        || num_ctors == 0
        || (num_ctors == 1 && all_prop);
    let small_only = !allow_large;

    // 7. Lower polymorphic `#REC` and `#RR` RHSs and instantiate each requested motive level!
    let rec_ty_poly = lower_export_expr(file, rec_ty_id, &rec_lparams, &full_sym, &mut tmp_comp.arena)?;
    let mut rec_rules_poly: Vec<(u64, u16, ExprId)> = Vec::with_capacity(num_ctors);
    for (r, &rr_id) in rec_rule_ids.iter().enumerate() {
        let rr = file.rec_rules.get(&rr_id).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("missing #RR {rr_id} for {rec_name}"))
        })?;
        let rr_ctor_name = file.name_str(rr.ctor)?;
        let rr_ctor_id = *full_sym.get(rr_ctor_name).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("unknown ctor '{rr_ctor_name}' in #RR"))
        })?;
        if strict_check && (r >= ctor_ids.len() || rr_ctor_id != ctor_ids[r]) {
            return Err(ZoleanError::InvalidWitness(format!(
                "#RR order/ctor mismatch at rule {r}"
            )));
        }
        let rhs_poly = lower_export_expr(file, rr.rhs, &rec_lparams, &full_sym, &mut tmp_comp.arena)?;
        rec_rules_poly.push((rr_ctor_id, rr.num_fields, rhs_poly));
    }
    if strict_check && rec_rules_poly.len() != num_ctors {
        return Err(ZoleanError::InvalidWitness(format!(
            "#REC '{rec_name}' expected {num_ctors} rules, got {}",
            rec_rules_poly.len()
        )));
    }

    let mut rec_inst_wits: Vec<CustomInductiveRecInstWitness> =
        Vec::with_capacity(rec_motive_lvls.len());
    let mut ext_rec_entries: Vec<(Vec<u64>, ExprId, [u64; 4], Vec<(u64, u16, ExprId, [u64; 4])>)> =
        Vec::with_capacity(rec_motive_lvls.len());

    for &mot_val in rec_motive_lvls {
        if strict_check && small_only && mot_val != 0 {
            return Err(ZoleanError::InvalidWitness(format!(
                "Prop large-elimination guard rejected motive Sort {mot_val} on multi-ctor/non-Prop inductive '{ind_name}'"
            )));
        }
        let motive_lvl = tmp_comp.arena.intern_lvl_nat(mot_val);
        extra_lvls.push(motive_lvl);
        let rec_has_mot_param = rec_lparams.len() == ind_lparams.len() + 1;
        if strict_check && !small_only && !rec_has_mot_param {
            return Err(ZoleanError::InvalidWitness(
                "large-eliminating recursor must carry 1 motive universe param".into(),
            ));
        }
        let (rec_num_us, rec_ulst, rec_subst_vals, rec_subst_lvls) = if rec_has_mot_param {
            let mut vals = vec![mot_val];
            vals.extend_from_slice(&ind_lvl_vals);
            let mut lvls = vec![motive_lvl];
            lvls.extend_from_slice(&ind_inst_lvls);
            let ul = tmp_comp.arena.intern_ulst(&lvls);
            (lvls.len() as u8, ul, vals, lvls)
        } else {
            (ind_num_lparams, ind_ulst, ind_lvl_vals.clone(), ind_inst_lvls.clone())
        };
        extra_lvls.push(rec_ulst);

        let rec_type_expr = tmp_comp.arena.inst_levels_expr(rec_ty_poly, &rec_subst_lvls);
        extra_exprs.push(rec_type_expr);
        let ul_h = tmp_comp.arena.levels[rec_ulst as usize].hash256;
        let rt_h = tmp_comp.arena.exprs[rec_type_expr as usize].hash256;
        let rec_raw_hash = if rec_num_us == 0 {
            rt_h
        } else {
            ts12([ul_h[0], ul_h[1], ul_h[2], ul_h[3], rt_h[0], rt_h[1], rt_h[2], rt_h[3]])
        };
        delta_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: rec_id,
            num_us: rec_num_us,
            decl_kind: ZoleanDeclKind::Rec,
            raw_hash: rec_raw_hash,
        });

        let mut rhs_exprs = Vec::with_capacity(num_ctors);
        let mut ext_rules_for_inst = Vec::with_capacity(num_ctors);
        let n_keep_pre = (num_params + 1 + num_ctors) as u16;
        let n_before_major = n_keep_pre + num_indices as u16;
        for (r, &(rr_cid, rr_nf, rhs_poly)) in rec_rules_poly.iter().enumerate() {
            let rhs_e = tmp_comp.arena.inst_levels_expr(rhs_poly, &rec_subst_lvls);
            extra_exprs.push(rhs_e);
            rhs_exprs.push(rhs_e);
            let rh = tmp_comp.arena.exprs[rhs_e as usize].hash256;
            let raw_rhs_hash = if rec_num_us == 0 {
                rh
            } else {
                ts12([ul_h[0], ul_h[1], ul_h[2], ul_h[3], rh[0], rh[1], rh[2], rh[3]])
            };
            let n_ctor_args = (num_params + ctor_wits[r].fields.len()) as u16;
            delta_entries.push(ZoleanEnvEntry::RecRuleSchema {
                rec_id,
                ctor_id: rr_cid,
                num_us: rec_num_us,
                n_before_major,
                n_ctor_args,
                n_keep_pre,
                n_drop_params: num_params as u16,
                raw_rhs_hash,
            });
            ext_rules_for_inst.push((rr_cid, rr_nf, rhs_e, raw_rhs_hash));
        }

        // Emit `OpLift` facts (`R_20 sub = 0`) for any constructor field with `bvarRange > j`.
        let mut minor_lifts = Vec::with_capacity(num_ctors);
        for (r, cw) in ctor_wits.iter().enumerate() {
            let mut r_lifts = Vec::with_capacity(cw.fields.len());
            for (j, fw) in cw.fields.iter().enumerate() {
                let f_rng = tmp_comp.arena.exprs[fw.field_ty_expr as usize].bvar_range as usize;
                if f_rng > j {
                    let (lf, lifted_e) = tmp_comp.emit_op(1, (r + 1) as u32, 0, j as u16, fw.field_ty_expr);
                    extra_facts.push(lf);
                    extra_exprs.push(lifted_e);
                    r_lifts.push(Some(lf));
                } else {
                    r_lifts.push(None);
                }
            }
            minor_lifts.push(r_lifts);
        }

        rec_inst_wits.push(CustomInductiveRecInstWitness {
            motive_lvl,
            rec_ulst,
            rec_type_expr,
            rec_num_us,
            rhs_exprs,
            minor_lifts,
        });
        ext_rec_entries.push((rec_subst_vals, rec_type_expr, rec_raw_hash, ext_rules_for_inst));
    }

    // 8. Prune & compact `tmp_witness` and remap all indices in `CustomInductiveWitness`!
    let tmp_arena_snapshot = tmp_comp.arena.clone();
    let (tmp_witness, tmp_stats, l_rm, e_rm, f_rm) = tmp_comp.finish_pruned_multi(
        &extra_facts,
        &extra_exprs,
        &extra_lvls,
        ind_type_sort_fact,
        ind_type_expr,
        Vec::new(),
    )?;
    let ml = |l: LvlId| l_rm[l as usize];
    let me = |e: ExprId| e_rm[e as usize];
    let mf = |f: FactIdx| f_rm[f];

    let mapped_ctors: Vec<CustomInductiveCtorWitness> = ctor_wits
        .into_iter()
        .map(|c| CustomInductiveCtorWitness {
            ctor_id: c.ctor_id,
            ctor_type_expr: me(c.ctor_type_expr),
            param_ctxs: c
                .param_ctxs
                .into_iter()
                .map(|pc| CustomInductiveParamCtx {
                    ctx_fact: mf(pc.ctx_fact),
                    open_links: pc
                        .open_links
                        .into_iter()
                        .map(|lk| CustomInductiveOpenLink {
                            ctx_fact: mf(lk.ctx_fact),
                            abs_fact: lk.abs_fact.map(&mf),
                        })
                        .collect(),
                })
                .collect(),
            init_ctx_fact: c.init_ctx_fact.map(&mf),
            fields: c
                .fields
                .into_iter()
                .map(|f| CustomInductiveFieldWitness {
                    field_ty_expr: me(f.field_ty_expr),
                    is_rec: f.is_rec,
                    exp_n_ys: f.exp_n_ys,
                    in_res_idx_bit: f.in_res_idx_bit,
                    in_res_idx_pos: f.in_res_idx_pos,
                    u_j_lvl: ml(f.u_j_lvl),
                    cur_ctx_fact: f.cur_ctx_fact.map(&mf),
                    field_sort_fact: mf(f.field_sort_fact),
                    open_links: f
                        .open_links
                        .into_iter()
                        .map(|lk| CustomInductiveOpenLink {
                            ctx_fact: mf(lk.ctx_fact),
                            abs_fact: lk.abs_fact.map(&mf),
                        })
                        .collect(),
                    next_ctx_fact: f.next_ctx_fact.map(&mf),
                })
                .collect(),
            res_idx_exprs: c.res_idx_exprs.into_iter().map(&me).collect(),
            rec_fields: c.rec_fields,
            ctor_res_expr: me(c.ctor_res_expr),
        })
        .collect();

    let mapped_rec_insts: Vec<CustomInductiveRecInstWitness> = rec_inst_wits
        .into_iter()
        .map(|ri| CustomInductiveRecInstWitness {
            motive_lvl: ml(ri.motive_lvl),
            rec_ulst: ml(ri.rec_ulst),
            rec_type_expr: me(ri.rec_type_expr),
            rec_num_us: ri.rec_num_us,
            rhs_exprs: ri.rhs_exprs.into_iter().map(&me).collect(),
            minor_lifts: ri
                .minor_lifts
                .into_iter()
                .map(|rl| rl.into_iter().map(|opt| opt.map(&mf)).collect())
                .collect(),
        })
        .collect();

    // 9. Build `ext_env = base_env U delta_entries` and compile the target theorem in `ext_env`!
    let mut ext_env = base_env.clone();
    ext_env.name_to_const_id.insert(ind_name.to_owned(), ind_id);
    ext_env.const_id_to_name.insert(ind_id, ind_name.to_owned());
    ext_env.name_to_const_id.insert(rec_name.to_owned(), rec_id);
    ext_env.const_id_to_name.insert(rec_id, rec_name.to_owned());
    for (r, (cname, _, _, _)) in ctor_specs.iter().enumerate() {
        ext_env.name_to_const_id.insert(cname.clone(), ctor_ids[r]);
        ext_env.const_id_to_name.insert(ctor_ids[r], cname.clone());
    }

    let (ext_holo, delta_base) = base_env.holo.extend_with_delta_leaves(&delta_entries)?;
    ext_env.holo = ext_holo;

    // Register `ind`, `ctors`, `rec`, and `RecRuleSchema` into `ext_env`'s tables at exact `delta_base` offsets!
    let ind_ty_poly_ext = ext_env.arena.copy_expr_from(&tmp_env.arena, ind_type_poly_env);
    let ind_ty_ext = ext_env.arena.copy_expr_from(&tmp_arena_snapshot, ind_type_expr);
    ext_env.decls.insert(
        ind_id,
        CompiledDecl {
            name: ind_name.to_owned(),
            const_id: ind_id,
            num_lparams: ind_num_lparams,
            ty: ind_ty_poly_ext,
            kind: CompiledDeclKind::Inductive(CompiledIndInfo {
                num_params: num_params as u16,
                num_indices: num_indices as u16,
                ctors: ctor_ids.clone(),
                is_rec: true,
                rec_id: Some(rec_id),
            }),
        },
    );
    ext_env.typing_table.insert(
        (ind_id, ind_lvl_vals.clone()),
        EnvTypingRef {
            env_idx: delta_base,
            decl_kind: ZoleanDeclKind::Inductive,
            raw_hash: ind_raw_hash,
            inst_ty: ind_ty_ext,
        },
    );

    for (r, (cname, _, nfields, _)) in ctor_specs.iter().enumerate() {
        let cty_poly_ext = ext_env.arena.copy_expr_from(&tmp_arena_snapshot, ctor_type_poly_env[r]);
        let cty_ext = ext_env.arena.copy_expr_from(&tmp_arena_snapshot, ctor_type_exprs_env[r]);
        ext_env.decls.insert(
            ctor_ids[r],
            CompiledDecl {
                name: cname.clone(),
                const_id: ctor_ids[r],
                num_lparams: ind_num_lparams,
                ty: cty_poly_ext,
                kind: CompiledDeclKind::Ctor(CompiledCtorInfo { num_fields: *nfields as u16 }),
            },
        );
        let raw_h = match delta_entries[1 + r] {
            ZoleanEnvEntry::DeclTyping { raw_hash, .. } => raw_hash,
            _ => [0; 4],
        };
        ext_env.typing_table.insert(
            (ctor_ids[r], ind_lvl_vals.clone()),
            EnvTypingRef {
                env_idx: delta_base + 1 + r,
                decl_kind: ZoleanDeclKind::Ctor,
                raw_hash: raw_h,
                inst_ty: cty_ext,
            },
        );
    }

    let rec_ty_ext_poly = ext_env.arena.copy_expr_from(&tmp_arena_snapshot, rec_ty_poly);
    let compiled_rules_ext: Vec<CompiledRecRule> = rec_rules_poly
        .iter()
        .map(|&(cid, nf, rhs_p)| CompiledRecRule {
            ctor_id: cid,
            num_fields: nf,
            rhs: ext_env.arena.copy_expr_from(&tmp_arena_snapshot, rhs_p),
        })
        .collect();
    ext_env.decls.insert(
        rec_id,
        CompiledDecl {
            name: rec_name.to_owned(),
            const_id: rec_id,
            num_lparams: rec_lparams.len() as u8,
            ty: rec_ty_ext_poly,
            kind: CompiledDeclKind::Recursor(CompiledRecInfo {
                num_params: num_params as u16,
                num_indices: num_indices as u16,
                num_motives: 1,
                num_minors: num_ctors as u16,
                is_k: rec_is_k,
                rules: compiled_rules_ext,
                keep_pre_override: None,
                before_major_override: None,
            }),
        },
    );

    let n_keep_pre = (num_params + 1 + num_ctors) as u16;
    let n_before_major = n_keep_pre + num_indices as u16;
    for (u_idx, (us_vals, rec_ty_e, rec_raw_h, rr_list)) in ext_rec_entries.into_iter().enumerate() {
        let leaf_base = delta_base + 1 + num_ctors + u_idx * (1 + num_ctors);
        let rec_ty_inst_ext = ext_env.arena.copy_expr_from(&tmp_arena_snapshot, rec_ty_e);
        ext_env.typing_table.insert(
            (rec_id, us_vals.clone()),
            EnvTypingRef {
                env_idx: leaf_base,
                decl_kind: ZoleanDeclKind::Rec,
                raw_hash: rec_raw_h,
                inst_ty: rec_ty_inst_ext,
            },
        );
        for (r, (rr_cid, rr_nf, rhs_e, raw_rhs_h)) in rr_list.into_iter().enumerate() {
            let rhs_inst_ext = ext_env.arena.copy_expr_from(&tmp_arena_snapshot, rhs_e);
            ext_env.rec_rule_table.insert(
                (rec_id, us_vals.clone(), rr_cid),
                EnvRecRuleRef {
                    env_idx: leaf_base + 1 + r,
                    raw_rhs_hash: raw_rhs_h,
                    inst_rhs: rhs_inst_ext,
                    n_before_major,
                    n_ctor_args: num_params as u16 + rr_nf,
                    n_keep_pre,
                    n_drop_params: num_params as u16,
                },
            );
        }
    }

    let compiled_thm = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
        &ext_env,
        file,
        thm_name,
        thm_lvl_args,
        export_salt,
        true,
    )?;

    let witness = CustomInductiveWitness {
        ind_id,
        rec_id,
        ind_ulst: ml(ind_ulst),
        ind_num_lparams,
        num_params: num_params_u8,
        num_indices: num_indices_u8,
        ind_type_expr: me(ind_type_expr),
        u_res_lvl: ml(u_res_lvl),
        ind_type_sort_fact: mf(ind_type_sort_fact),
        param_ty_exprs: param_ty_exprs.into_iter().map(&me).collect(),
        idx_ty_exprs: idx_ty_exprs.into_iter().map(&me).collect(),
        res_swar,
        small_only,
        ctors: mapped_ctors,
        rec_insts: mapped_rec_insts,
        delta_entries,
        tmp_witness,
        ext_witness: compiled_thm.witness,
    };
    let ext_env_root = ext_env.env_root();

    Ok(CompiledCustomInductive {
        ind_name: ind_name.to_owned(),
        thm_name: thm_name.to_owned(),
        ind_id,
        rec_id,
        ctor_ids,
        base_env_root: base_env.env_root(),
        ext_env_root,
        ext_env,
        goal_expr_hash: compiled_thm.goal_expr_hash,
        witness,
        tmp_stats,
        ext_stats: compiled_thm.stats,
    })
}

// ------------------------------------------------------------------------------------------------
// 4b. Multiplier M1 — Sound Off-Circuit `InhabitedProp` Proof-Object Shrinking & `Prop`-DAG Pass
// ------------------------------------------------------------------------------------------------

type PureCtxId = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct PureDecl {
    x: u32,
    ty: ExprId,
    val: Option<ExprId>,
}

#[derive(Clone, Copy, Debug)]
struct PureCtxNode {
    parent: Option<PureCtxId>,
    decl: Option<PureDecl>,
    next_fvar: u32,
}

/// Conservative off-circuit kernel validator and `Prop`-proof shrinker (`Multiplier M1`,
/// `PanZk.ZkLean.ClosureNbeAndPropErasure`):
/// * Uses hash-consed `PureCtxId` (`u32`, zero `Vec` clones) and `const_ty_cache` for O(1) lookups;
/// * Validates every candidate subterm with full dependent typechecking (`pure_infer_checked` +
///   `pure_is_def_eq`) BEFORE rewriting, so poisoned or ill-typed proof terms are never repaired;
/// * Runs structural / lazy-delta equality BEFORE fallback `ProofIrrel` (`0` speculative type
///   inferences on matching data/type expressions);
/// * Collapses `Prop`-level convertible equations `@Eq.{u} α lhs rhs` (`lhs ≡ rhs`) to minimal
///   `@Eq.refl.{u} α w` witnesses (`LitNat(n)` / closed `Nat.zero` / goal-shared `rhs`), erasing
///   redundant `@congrArg`, `@Eq.trans`, `@Quot.sound`, `@rfl`, and `OfNat` dictionary subtrees;
/// * Reuses active `Prop` hypotheses (`Fvar(x)`) and deduplicates identical `Prop` sub-obligations
///   in the same context (`prop_dag_memo`), plus Clairvoyant dead-`LetE` & beta-redex pruning.
struct PureM1Optimizer<'a> {
    env: &'a HolographicExportEnv,
    arena: &'a mut DagArena,
    eq_id: Option<u64>,
    eq_refl_id: Option<u64>,
    goal_subterms: HashSet<ExprId>,
    ctxs: Vec<PureCtxNode>,
    ctx_ext: HashMap<(PureCtxId, PureDecl), PureCtxId>,
    const_ty_cache: HashMap<(u64, LvlId), Option<ExprId>>,
    infer_cache: HashMap<(PureCtxId, ExprId), Option<ExprId>>,
    is_prop_cache: HashMap<(PureCtxId, ExprId), bool>,
    whnf_core_cache: HashMap<(PureCtxId, ExprId), ExprId>,
    whnf_cache: HashMap<(PureCtxId, ExprId), ExprId>,
    def_eq_cache: HashMap<(PureCtxId, ExprId, ExprId), bool>,
    in_def_eq: HashSet<(PureCtxId, ExprId, ExprId)>,
    prop_dag_memo: HashMap<(PureCtxId, ExprId), ExprId>,
    pub rewrites: usize,
    pub dag_hits: usize,
}

impl<'a> PureM1Optimizer<'a> {
    fn new(env: &'a HolographicExportEnv, arena: &'a mut DagArena, goal_ty: ExprId) -> Self {
        let mut opt = Self {
            env,
            arena,
            eq_id: env.const_id("Eq"),
            eq_refl_id: env.const_id("Eq.refl"),
            goal_subterms: HashSet::new(),
            ctxs: vec![PureCtxNode {
                parent: None,
                decl: None,
                next_fvar: 0,
            }],
            ctx_ext: HashMap::new(),
            const_ty_cache: HashMap::new(),
            infer_cache: HashMap::new(),
            is_prop_cache: HashMap::new(),
            whnf_core_cache: HashMap::new(),
            whnf_cache: HashMap::new(),
            def_eq_cache: HashMap::new(),
            in_def_eq: HashSet::new(),
            prop_dag_memo: HashMap::new(),
            rewrites: 0,
            dag_hits: 0,
        };
        opt.seed_goal_subterms(goal_ty);
        opt
    }

    /// Collect all subterms of `goal_ty` opened under canonical `Fvar(0), Fvar(1), ...` binder IDs
    /// matching `ZoleanDerivationCompiler::ensure_sort`, so M1 prefers subterms already in `infer_memo`.
    fn seed_goal_subterms(&mut self, goal_ty: ExprId) {
        let mut cur = goal_ty;
        let mut next_x = 0u32;
        loop {
            self.collect_subterms_rec(cur);
            if let ZoleanExprKind::ForallE(dom, body) = self.arena.exprs[cur as usize].kind {
                self.collect_subterms_rec(dom);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(next_x as u64));
                next_x += 1;
                cur = self.arena.inst_at_pure(0, fv, body);
            } else {
                break;
            }
        }
    }

    fn collect_subterms_rec(&mut self, e: ExprId) {
        if !self.goal_subterms.insert(e) {
            return;
        }
        match self.arena.exprs[e as usize].kind {
            ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
                self.collect_subterms_rec(f);
                self.collect_subterms_rec(a);
            }
            ZoleanExprKind::LetE(t, v, b) => {
                self.collect_subterms_rec(t);
                self.collect_subterms_rec(v);
                self.collect_subterms_rec(b);
            }
            ZoleanExprKind::Proj { expr, .. } => self.collect_subterms_rec(expr),
            _ => {}
        }
    }

    #[inline]
    fn next_fvar(&self, ctx: PureCtxId) -> u32 {
        self.ctxs[ctx as usize].next_fvar
    }

    fn push_decl(&mut self, ctx: PureCtxId, decl: PureDecl) -> PureCtxId {
        if let Some(&id) = self.ctx_ext.get(&(ctx, decl)) {
            return id;
        }
        let id = self.ctxs.len() as PureCtxId;
        let nf = self.ctxs[ctx as usize].next_fvar.max(decl.x + 1);
        self.ctxs.push(PureCtxNode {
            parent: Some(ctx),
            decl: Some(decl),
            next_fvar: nf,
        });
        self.ctx_ext.insert((ctx, decl), id);
        id
    }

    fn lookup_decl(&self, mut ctx: PureCtxId, x: u32) -> Option<PureDecl> {
        loop {
            let node = self.ctxs[ctx as usize];
            if let Some(d) = node.decl {
                if d.x == x {
                    return Some(d);
                }
            }
            ctx = node.parent?;
        }
    }

    fn collect_ctx_decls(&self, mut ctx: PureCtxId) -> Vec<PureDecl> {
        let mut out = Vec::new();
        while let Some(d) = self.ctxs[ctx as usize].decl {
            out.push(d);
            let Some(p) = self.ctxs[ctx as usize].parent else {
                break;
            };
            ctx = p;
        }
        out
    }

    fn optimize_root(&mut self, pf: ExprId, goal_ty: ExprId) -> ExprId {
        let ctx0: PureCtxId = 0;
        // Anti-forgery gate: only optimize if `pf` genuinely typechecks against `goal_ty`!
        let Some(pf_ty) = self.pure_infer_checked(ctx0, pf) else {
            return pf;
        };
        if !self.pure_is_def_eq(ctx0, pf_ty, goal_ty) {
            return pf;
        }
        self.shrink_verified(ctx0, pf, goal_ty)
    }

    fn count_bvar_uses(&self, root: ExprId, target: u16) -> usize {
        fn rec(arena: &DagArena, e: ExprId, cut: u16, acc: &mut usize) {
            if *acc >= 2 || arena.exprs[e as usize].bvar_range <= cut {
                return;
            }
            match arena.exprs[e as usize].kind {
                ZoleanExprKind::Bvar(i) if i == cut as u64 => *acc += 1,
                ZoleanExprKind::App(f, a) => {
                    rec(arena, f, cut, acc);
                    rec(arena, a, cut, acc);
                }
                ZoleanExprKind::Lam(t, b) | ZoleanExprKind::ForallE(t, b) => {
                    rec(arena, t, cut, acc);
                    rec(arena, b, cut + 1, acc);
                }
                ZoleanExprKind::LetE(t, v, b) => {
                    rec(arena, t, cut, acc);
                    rec(arena, v, cut, acc);
                    rec(arena, b, cut + 1, acc);
                }
                ZoleanExprKind::Proj { expr, .. } => rec(arena, expr, cut, acc),
                _ => {}
            }
        }
        let mut acc = 0;
        rec(self.arena, root, target, &mut acc);
        acc
    }

    fn expr_dag_size_at_most(&self, root: ExprId, limit: usize) -> bool {
        self.expr_dag_size_capped(root, limit) <= limit
    }

    /// Stop on the first distinct node over budget. usize::MAX requests the exact size.
    fn expr_dag_size_capped(&self, root: ExprId, limit: usize) -> usize {
        let mut seen = HashSet::new();
        let mut stack = vec![root];
        while let Some(e) = stack.pop() {
            if !seen.insert(e) {
                continue;
            }
            if seen.len() > limit {
                break;
            }
            match self.arena.exprs[e as usize].kind {
                ZoleanExprKind::App(f, a)
                | ZoleanExprKind::Lam(f, a)
                | ZoleanExprKind::ForallE(f, a) => {
                    stack.push(f);
                    stack.push(a);
                }
                ZoleanExprKind::LetE(t, v, b) => {
                    stack.push(t);
                    stack.push(v);
                    stack.push(b);
                }
                ZoleanExprKind::Proj { expr, .. } => stack.push(expr),
                _ => {}
            }
        }
        seen.len()
    }

    fn is_eq_refl_app(&self, e: ExprId) -> bool {
        let Some(eq_refl_id) = self.eq_refl_id else {
            return false;
        };
        let (head, _) = self.arena.get_app_fn_args(e);
        matches!(
            self.arena.exprs[head as usize].kind,
            ZoleanExprKind::Const { const_id, .. } if const_id == eq_refl_id
        )
    }

    fn shrink_verified(&mut self, ctx: PureCtxId, pf: ExprId, expected_ty: ExprId) -> ExprId {
        // 1. Peel leading `Lam` telescopes under `ForallE` expected types (valid for both `Prop` and `Type` Pis).
        let exp_w = self.pure_whnf(ctx, expected_ty);
        if let (ZoleanExprKind::Lam(dom, body), ZoleanExprKind::ForallE(pi_dom, pi_body)) =
            (self.arena.exprs[pf as usize].kind, self.arena.exprs[exp_w as usize].kind)
        {
            let dom_opt = if dom != pi_dom
                && self.goal_subterms.contains(&pi_dom)
                && self.pure_is_def_eq(ctx, dom, pi_dom)
            {
                self.rewrites += 1;
                pi_dom
            } else {
                dom
            };
            let x = self.next_fvar(ctx);
            let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
            let body_open = self.arena.inst_at_pure(0, fv, body);
            let pi_body_open = self.arena.inst_at_pure(0, fv, pi_body);
            let ctx2 = self.push_decl(ctx, PureDecl { x, ty: dom_opt, val: None });
            let body_shrunk = self.shrink_verified(ctx2, body_open, pi_body_open);
            let body_abs = self.arena.abstract_at_pure(x, 0, body_shrunk);
            return self.arena.intern_expr(ZoleanExprKind::Lam(dom_opt, body_abs));
        }

        // 2. Clairvoyant dead-`LetE` elimination & DAG-safe `LetE` inlining inside private proofs.
        if let ZoleanExprKind::LetE(ty, val, body) = self.arena.exprs[pf as usize].kind {
            if self.arena.exprs[body as usize].bvar_range == 0 {
                self.rewrites += 1;
                return self.shrink_verified(ctx, body, expected_ty);
            }
            if self.count_bvar_uses(body, 0) <= 1 || self.expr_dag_size_at_most(val, 6) {
                let inlined = self.arena.inst_at_pure(0, val, body);
                if let Some(in_ty) = self.pure_infer_checked(ctx, inlined) {
                    if self.pure_is_def_eq(ctx, in_ty, expected_ty) {
                        self.rewrites += 1;
                        return self.shrink_verified(ctx, inlined, expected_ty);
                    }
                }
            } else {
                let val_shrunk = self.shrink_verified(ctx, val, ty);
                let x = self.next_fvar(ctx);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body);
                let ctx2 = self.push_decl(ctx, PureDecl { x, ty, val: Some(val_shrunk) });
                let body_shrunk = self.shrink_verified(ctx2, body_open, expected_ty);
                let body_abs = self.arena.abstract_at_pure(x, 0, body_shrunk);
                return self.arena.intern_expr(ZoleanExprKind::LetE(ty, val_shrunk, body_abs));
            }
        }

        // 3. Direct beta-redex `(fun x => body) arg` reduction inside private proof terms
        //    (preserving multi-use shared opaque proof closures without duplicating `arg`).
        if let ZoleanExprKind::App(f, a) = self.arena.exprs[pf as usize].kind {
            if let ZoleanExprKind::Lam(dom, body) = self.arena.exprs[f as usize].kind {
                let uses = self.count_bvar_uses(body, 0);
                if uses <= 1 || self.expr_dag_size_at_most(a, 6) {
                    let reduced = self.arena.inst_at_pure(0, a, body);
                    if let Some(r_ty) = self.pure_infer_checked(ctx, reduced) {
                        if self.pure_is_def_eq(ctx, r_ty, expected_ty) {
                            self.rewrites += 1;
                            return self.shrink_verified(ctx, reduced, expected_ty);
                        }
                    }
                } else {
                    let a_shrunk = self.shrink_verified(ctx, a, dom);
                    let x = self.next_fvar(ctx);
                    let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                    let body_open = self.arena.inst_at_pure(0, fv, body);
                    let ctx2 = self.push_decl(ctx, PureDecl { x, ty: dom, val: None });
                    let body_shrunk = self.shrink_verified(ctx2, body_open, expected_ty);
                    let body_abs = self.arena.abstract_at_pure(x, 0, body_shrunk);
                    let lam = self.arena.intern_expr(ZoleanExprKind::Lam(dom, body_abs));
                    return self.arena.mk_app(lam, a_shrunk);
                }
            }
        }

        // 4. `InhabitedProp` proof-object erasure & `Prop`-DAG quotienting (`expected_ty : Prop`):
        //    Note: Fordism guard (`tooth_fordism_data_witness_cannot_erase`) — NEVER erase `Type u` (`u >= 1`)!
        if self.pure_is_prop(ctx, expected_ty) {
            let key = (ctx, exp_w);
            if let Some(&cached_pf) = self.prop_dag_memo.get(&key) {
                if cached_pf != pf {
                    self.dag_hits += 1;
                    self.rewrites += 1;
                }
                return cached_pf;
            }

            // 4a. Direct local `Prop` hypothesis reuse (`Fvar(x)` = 1 `TyFVar` step).
            if !matches!(self.arena.exprs[pf as usize].kind, ZoleanExprKind::Fvar(_)) {
                let hyps = self.collect_ctx_decls(ctx);
                for d in hyps {
                    if self.pure_is_def_eq(ctx, d.ty, exp_w) {
                        let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(d.x as u64));
                        self.rewrites += 1;
                        self.prop_dag_memo.insert(key, fv);
                        return fv;
                    }
                }
            }

            // 4b. Convertible equation `@Eq.{u} α lhs rhs` (`lhs ≡ rhs`) -> `@Eq.refl.{u} α w`!
            if let (Some(eq_id), Some(eq_refl_id)) = (self.eq_id, self.eq_refl_id) {
                let (head, args) = self.arena.get_app_fn_args(exp_w);
                if args.len() == 3 {
                    if let ZoleanExprKind::Const { const_id, ulst, .. } =
                        self.arena.exprs[head as usize].kind
                    {
                        if const_id == eq_id {
                            let (alpha, lhs, rhs) = (args[0], args[1], args[2]);
                            if self.pure_is_def_eq(ctx, lhs, rhs) {
                                let w = self.pick_minimal_refl_witness(ctx, alpha, lhs, rhs);
                                let refl_c = self.arena.mk_const(eq_refl_id, ulst);
                                let cand = self.arena.mk_apps(refl_c, &[alpha, w]);
                                // A tie wins only against a non-refl proof. The candidate has at least one node.
                                let worth_it = cand != pf && {
                                    let size = self.expr_dag_size_capped(cand, usize::MAX);
                                    let threshold = if self.is_eq_refl_app(pf) { size } else { size - 1 };
                                    !self.expr_dag_size_at_most(pf, threshold)
                                };
                                if worth_it {
                                    if let Some(cand_ty) = self.pure_infer_checked(ctx, cand) {
                                        if self.pure_is_def_eq(ctx, cand_ty, exp_w) {
                                            self.rewrites += 1;
                                            self.prop_dag_memo.insert(key, cand);
                                            return cand;
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            // 4c. Recurse into application arguments so nested `Prop` subproofs (e.g. `@rfl` inside
            //     `Eq.rec`/`congrArg`, or proof branches of `And.intro`/`Iff.intro`/`propext`) also shrink!
            let shrunk = self.shrink_app_spine(ctx, pf);
            self.prop_dag_memo.insert(key, shrunk);
            return shrunk;
        }

        pf
    }

    fn shrink_app_spine(&mut self, ctx: PureCtxId, e: ExprId) -> ExprId {
        let ZoleanExprKind::App(_, _) = self.arena.exprs[e as usize].kind else {
            return e;
        };
        let (head, args) = self.arena.get_app_fn_args(e);
        let Some(mut cur_ty) = self.pure_infer_checked(ctx, head) else {
            return e;
        };
        let mut new_args = Vec::with_capacity(args.len());
        let mut changed = false;
        for &arg in &args {
            let pi = self.pure_whnf(ctx, cur_ty);
            let ZoleanExprKind::ForallE(dom, body) = self.arena.exprs[pi as usize].kind else {
                return e;
            };
            let arg_opt = if self.pure_is_prop(ctx, dom)
                || matches!(self.arena.exprs[arg as usize].kind, ZoleanExprKind::Lam(..))
            {
                let s = self.shrink_verified(ctx, arg, dom);
                if s != arg {
                    changed = true;
                }
                s
            } else {
                arg
            };
            new_args.push(arg_opt);
            cur_ty = self.arena.inst_at_pure(0, arg_opt, body);
        }
        if changed {
            let cand = self.arena.mk_apps(head, &new_args);
            if self.pure_infer_checked(ctx, cand).is_some() {
                return cand;
            }
        }
        e
    }

    /// Select the lowest-circuit-cost witness `w : alpha` for `@Eq.refl.{u} alpha w` when `lhs ≡ rhs`.
    fn pick_minimal_refl_witness(
        &mut self,
        ctx: PureCtxId,
        alpha: ExprId,
        lhs: ExprId,
        rhs: ExprId,
    ) -> ExprId {
        if lhs == rhs {
            return lhs;
        }
        let lhs_core = self.pure_whnf_core(ctx, lhs);
        let rhs_core = self.pure_whnf_core(ctx, rhs);

        if self.goal_subterms.contains(&rhs)
            && !self.arena.exprs[rhs as usize].has_fvar
            && lhs_core == rhs
        {
            return rhs;
        }
        if self.goal_subterms.contains(&lhs)
            && !self.arena.exprs[lhs as usize].has_fvar
            && rhs_core == lhs
        {
            return lhs;
        }

        if lhs_core == rhs_core && !self.arena.exprs[lhs_core as usize].has_fvar {
            if let Some(cty) = self.pure_infer_checked(ctx, lhs_core) {
                if self.pure_is_def_eq(ctx, cty, alpha) {
                    return lhs_core;
                }
            }
        }

        if let Some((_, [nat_id, zero_id, _, _, _])) = self.env.nat_config {
            let alpha_w = self.pure_whnf(ctx, alpha);
            let is_nat = matches!(
                self.arena.exprs[alpha_w as usize].kind,
                ZoleanExprKind::Const { const_id, ulst, .. }
                    if const_id == nat_id && !self.arena.levels[ulst as usize].has_param
            );
            if is_nat {
                if let Some(n) = self.pure_eval_nat_lit(ctx, rhs) {
                    if n == 0 {
                        let nil = self.arena.nil_ulst;
                        let zc = self.arena.mk_const(zero_id, nil);
                        if self.goal_subterms.contains(&zc) {
                            return zc;
                        }
                    }
                    if !self.goal_subterms.contains(&rhs) || self.arena.exprs[rhs as usize].has_fvar {
                        return self.arena.intern_expr(ZoleanExprKind::LitNat(n));
                    }
                }
            }
        }

        if self.goal_subterms.contains(&rhs) && !self.arena.exprs[rhs as usize].has_fvar {
            return rhs;
        }
        if self.goal_subterms.contains(&lhs) && !self.arena.exprs[lhs as usize].has_fvar {
            return lhs;
        }
        rhs
    }

    fn pure_is_prop(&mut self, ctx: PureCtxId, ty: ExprId) -> bool {
        if let Some(&cached) = self.is_prop_cache.get(&(ctx, ty)) {
            return cached;
        }
        let res = (|| -> bool {
            let Some(k_ty) = self.pure_infer_checked(ctx, ty) else {
                return false;
            };
            let kw = self.pure_whnf(ctx, k_ty);
            let ZoleanExprKind::Sort(u) = self.arena.exprs[kw as usize].kind else {
                return false;
            };
            let al = self.arena.levels[u as usize];
            !al.has_param && al.lval == 0
        })();
        self.is_prop_cache.insert((ctx, ty), res);
        res
    }

    fn pure_definitely_not_prop_proof(&self, e: ExprId) -> bool {
        let (head, _) = self.arena.get_app_fn_args(e);
        match self.arena.exprs[head as usize].kind {
            ZoleanExprKind::Sort(_)
            | ZoleanExprKind::ForallE(..)
            | ZoleanExprKind::LitNat(_)
            | ZoleanExprKind::OpaqueSubterm { .. } => true,
            ZoleanExprKind::Const { const_id, .. } => {
                if let Some((_, [nat_id, zero_id, succ_id, add_id, mul_id])) = self.env.nat_config {
                    if [nat_id, zero_id, succ_id, add_id, mul_id].contains(&const_id) {
                        return true;
                    }
                }
                if let Some(d) = self.env.decls.get(&const_id) {
                    if matches!(d.kind, CompiledDeclKind::Inductive(_) | CompiledDeclKind::QuotType) {
                        return true;
                    }
                }
                false
            }
            _ => false,
        }
    }

    fn pure_eval_nat_lit(&mut self, ctx: PureCtxId, e: ExprId) -> Option<u64> {
        let (_, [_, zero_id, succ_id, _, _]) = self.env.nat_config?;
        let w = self.pure_whnf(ctx, e);
        match self.arena.exprs[w as usize].kind {
            ZoleanExprKind::LitNat(v) => Some(v),
            ZoleanExprKind::Const { const_id, ulst, .. }
                if const_id == zero_id
                    && matches!(self.arena.levels[ulst as usize].kind, ZoleanLevelKind::ListNil) =>
            {
                Some(0)
            }
            ZoleanExprKind::App(f_e, inner) => {
                if let ZoleanExprKind::Const { const_id, ulst, .. } =
                    self.arena.exprs[f_e as usize].kind
                {
                    if const_id == succ_id
                        && matches!(self.arena.levels[ulst as usize].kind, ZoleanLevelKind::ListNil)
                    {
                        return self.pure_eval_nat_lit(ctx, inner)?.checked_add(1);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn pure_whnf_core(&mut self, ctx: PureCtxId, e: ExprId) -> ExprId {
        if let Some(&cached) = self.whnf_core_cache.get(&(ctx, e)) {
            return cached;
        }
        let mut cur = e;
        for _ in 0..256 {
            let (head, args) = self.arena.get_app_fn_args(cur);
            match self.arena.exprs[head as usize].kind {
                ZoleanExprKind::Lam(_, body) if !args.is_empty() => {
                    let next_h = self.arena.inst_at_pure(0, args[0], body);
                    cur = self.arena.mk_apps(next_h, &args[1..]);
                }
                ZoleanExprKind::LetE(_, val, body) => {
                    let next_h = self.arena.inst_at_pure(0, val, body);
                    cur = self.arena.mk_apps(next_h, &args);
                }
                ZoleanExprKind::Fvar(x) => {
                    if let Some(PureDecl { val: Some(v), .. }) = self.lookup_decl(ctx, x as u32) {
                        cur = self.arena.mk_apps(v, &args);
                    } else {
                        break;
                    }
                }
                ZoleanExprKind::Const { const_id, ulst, .. } => {
                    if let Some((_, [_, _, _, add_id, mul_id])) = self.env.nat_config {
                        if (const_id == add_id || const_id == mul_id)
                            && matches!(self.arena.levels[ulst as usize].kind, ZoleanLevelKind::ListNil)
                            && args.len() >= 2
                        {
                            if let (Some(va), Some(vb)) = (
                                self.pure_eval_nat_lit(ctx, args[0]),
                                self.pure_eval_nat_lit(ctx, args[1]),
                            ) {
                                let res_opt = if const_id == mul_id {
                                    va.checked_mul(vb)
                                } else {
                                    va.checked_add(vb)
                                };
                                if let Some(rv) = res_opt {
                                    let lit = self.arena.intern_expr(ZoleanExprKind::LitNat(rv));
                                    cur = self.arena.mk_apps(lit, &args[2..]);
                                    continue;
                                }
                            }
                        }
                    }
                    let rec_opt = self.env.decls.get(&const_id).and_then(|d| match &d.kind {
                        CompiledDeclKind::Recursor(ri) | CompiledDeclKind::QuotLift(ri) => {
                            Some(ri.clone())
                        }
                        _ => None,
                    });
                    if let Some(ri) = rec_opt {
                        let n_before = ri.n_before_major() as usize;
                        if args.len() >= n_before + 1 {
                            let mut maj_w = self.pure_whnf(ctx, args[n_before]);
                            if let ZoleanExprKind::LitNat(n) = self.arena.exprs[maj_w as usize].kind {
                                if let Some((_, [_, zero_id, succ_id, _, _])) = self.env.nat_config {
                                    if ri.rules.iter().any(|r| r.ctor_id == zero_id || r.ctor_id == succ_id) {
                                        let nil = self.arena.nil_ulst;
                                        maj_w = if n == 0 {
                                            self.arena.mk_const(zero_id, nil)
                                        } else {
                                            let sc = self.arena.mk_const(succ_id, nil);
                                            let prev = self.arena.intern_expr(ZoleanExprKind::LitNat(n - 1));
                                            self.arena.mk_app(sc, prev)
                                        };
                                    }
                                }
                            }
                            let (mhead, margs) = self.arena.get_app_fn_args(maj_w);
                            if let ZoleanExprKind::Const { const_id: k_id, .. } =
                                self.arena.exprs[mhead as usize].kind
                            {
                                if let Some(rule) = ri.rules.iter().find(|r| r.ctor_id == k_id) {
                                    let expected = (ri.num_params + rule.num_fields) as usize;
                                    if margs.len() == expected {
                                        let rec_lvls = self.arena.ulst_to_vec(ulst);
                                        let rhs_inst = self.arena.inst_levels_expr(rule.rhs, &rec_lvls);
                                        let n_keep = ri.n_keep_pre() as usize;
                                        let mut r_app = self.arena.mk_apps(rhs_inst, &args[..n_keep]);
                                        r_app = self.arena.mk_apps(r_app, &margs[ri.num_params as usize..]);
                                        cur = self.arena.mk_apps(r_app, &args[n_before + 1..]);
                                        continue;
                                    }
                                }
                            }
                        }
                    }
                    break;
                }
                _ => break,
            }
        }
        self.whnf_core_cache.insert((ctx, e), cur);
        cur
    }

    fn unfold_delta_once(&mut self, e: ExprId) -> Option<ExprId> {
        let (head, args) = self.arena.get_app_fn_args(e);
        let ZoleanExprKind::Const { const_id, ulst, .. } = self.arena.exprs[head as usize].kind else {
            return None;
        };
        let d = self.env.decls.get(&const_id)?;
        let CompiledDeclKind::Def { val, hint } = d.kind else {
            return None;
        };
        hint.unfold_priority()?;
        let lvls = self.arena.ulst_to_vec(ulst);
        let unfolded = self.arena.inst_levels_expr(val, &lvls);
        Some(self.arena.mk_apps(unfolded, &args))
    }

    fn pure_whnf(&mut self, ctx: PureCtxId, e: ExprId) -> ExprId {
        if let Some(&cached) = self.whnf_cache.get(&(ctx, e)) {
            return cached;
        }
        let mut cur = e;
        for _ in 0..256 {
            cur = self.pure_whnf_core(ctx, cur);
            if let Some(next) = self.unfold_delta_once(cur) {
                cur = next;
            } else {
                break;
            }
        }
        self.whnf_cache.insert((ctx, e), cur);
        cur
    }

    fn delta_priority(&self, e: ExprId) -> Option<(u64, (u8, u32))> {
        let (head, _) = self.arena.get_app_fn_args(e);
        if let ZoleanExprKind::Const { const_id, .. } = self.arena.exprs[head as usize].kind {
            if let Some(d) = self.env.decls.get(&const_id) {
                if let CompiledDeclKind::Def { hint, .. } = d.kind {
                    return hint.unfold_priority().map(|p| (const_id, p));
                }
            }
        }
        None
    }

    fn is_nat_ctor(&self, e: ExprId) -> bool {
        let Some((_, [_, zero_id, succ_id, _, _])) = self.env.nat_config else {
            return false;
        };
        match self.arena.exprs[e as usize].kind {
            ZoleanExprKind::Const { const_id, .. } => const_id == zero_id,
            ZoleanExprKind::App(f, _) => {
                matches!(self.arena.exprs[f as usize].kind, ZoleanExprKind::Const { const_id, .. } if const_id == succ_id)
            }
            _ => false,
        }
    }

    fn pure_is_def_eq(&mut self, ctx: PureCtxId, a: ExprId, b: ExprId) -> bool {
        if a == b || self.arena.exprs[a as usize].digest48 == self.arena.exprs[b as usize].digest48 {
            return true;
        }
        let key = (ctx, a, b);
        if let Some(&res) = self.def_eq_cache.get(&key) {
            return res;
        }
        if !self.in_def_eq.insert(key) {
            return false;
        }
        let res = self.pure_is_def_eq_inner(ctx, a, b);
        self.in_def_eq.remove(&key);
        self.def_eq_cache.insert(key, res);
        res
    }

    fn pure_is_def_eq_inner(&mut self, ctx: PureCtxId, a: ExprId, b: ExprId) -> bool {
        let mut t = self.pure_whnf_core(ctx, a);
        let mut s = self.pure_whnf_core(ctx, b);
        if t == s {
            return true;
        }

        // 1. Lazy-delta + structural comparison FIRST (`0` speculative type inference on matching
        //    types/data terms!).
        let t0 = t;
        let s0 = s;
        for _ in 0..256 {
            if t == s {
                return true;
            }
            match (self.delta_priority(t), self.delta_priority(s)) {
                (None, None) => break,
                (Some((c1, p1)), Some((c2, p2))) => {
                    if c1 == c2 {
                        if self.pure_is_def_eq_struct(ctx, t, s) {
                            return true;
                        }
                        if let Some(t2) = self.unfold_delta_once(t) {
                            t = self.pure_whnf_core(ctx, t2);
                        }
                        if let Some(s2) = self.unfold_delta_once(s) {
                            s = self.pure_whnf_core(ctx, s2);
                        }
                    } else if p1 >= p2 {
                        let Some(t2) = self.unfold_delta_once(t) else { break };
                        t = self.pure_whnf_core(ctx, t2);
                    } else {
                        let Some(s2) = self.unfold_delta_once(s) else { break };
                        s = self.pure_whnf_core(ctx, s2);
                    }
                }
                (Some(_), None) => {
                    let Some(t2) = self.unfold_delta_once(t) else { break };
                    t = self.pure_whnf_core(ctx, t2);
                }
                (None, Some(_)) => {
                    let Some(s2) = self.unfold_delta_once(s) else { break };
                    s = self.pure_whnf_core(ctx, s2);
                }
            }
        }
        if self.pure_is_def_eq_struct(ctx, t, s) {
            return true;
        }

        // 2. Fallback proof irrelevance check ONLY when structural/delta equality returned `false`!
        if !self.pure_definitely_not_prop_proof(t0) && !self.pure_definitely_not_prop_proof(s0) {
            if let Some(t_ty) = self.pure_infer_checked(ctx, t0) {
                if self.pure_is_prop(ctx, t_ty) {
                    if let Some(s_ty) = self.pure_infer_checked(ctx, s0) {
                        if self.pure_is_def_eq(ctx, s_ty, t_ty) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    }

    fn pure_is_def_eq_struct(&mut self, ctx: PureCtxId, t: ExprId, s: ExprId) -> bool {
        if t == s {
            return true;
        }
        let kt = self.arena.exprs[t as usize].kind;
        let ks = self.arena.exprs[s as usize].kind;
        match (kt, ks) {
            (ZoleanExprKind::Sort(u), ZoleanExprKind::Sort(v)) => self.arena.lvl_equiv(u, v),
            (
                ZoleanExprKind::Const { const_id: c1, ulst: u1, .. },
                ZoleanExprKind::Const { const_id: c2, ulst: u2, .. },
            ) if c1 == c2 => self.arena.ulst_equiv(u1, u2),
            (ZoleanExprKind::LitNat(n), _) if self.is_nat_ctor(s) => {
                self.pure_eval_nat_lit(ctx, s) == Some(n)
            }
            (_, ZoleanExprKind::LitNat(n)) if self.is_nat_ctor(t) => {
                self.pure_eval_nat_lit(ctx, t) == Some(n)
            }
            (ZoleanExprKind::App(f1, a1), ZoleanExprKind::App(f2, a2)) => {
                self.pure_is_def_eq(ctx, f1, f2) && self.pure_is_def_eq(ctx, a1, a2)
            }
            (
                ZoleanExprKind::Proj { struct_id: s1, field_idx: i1, expr: e1 },
                ZoleanExprKind::Proj { struct_id: s2, field_idx: i2, expr: e2 },
            ) if s1 == s2 && i1 == i2 => self.pure_is_def_eq(ctx, e1, e2),
            (ZoleanExprKind::Lam(a1, b1), ZoleanExprKind::Lam(a2, b2))
            | (ZoleanExprKind::ForallE(a1, b1), ZoleanExprKind::ForallE(a2, b2)) => {
                if !self.pure_is_def_eq(ctx, a1, a2) {
                    return false;
                }
                let x = self.next_fvar(ctx);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let b1_o = self.arena.inst_at_pure(0, fv, b1);
                let b2_o = self.arena.inst_at_pure(0, fv, b2);
                let ctx2 = self.push_decl(ctx, PureDecl { x, ty: a1, val: None });
                self.pure_is_def_eq(ctx2, b1_o, b2_o)
            }
            (ZoleanExprKind::Lam(..), _) => self.pure_try_eta(ctx, t, s),
            (_, ZoleanExprKind::Lam(..)) => self.pure_try_eta(ctx, s, t),
            _ => false,
        }
    }

    fn pure_try_eta(&mut self, ctx: PureCtxId, lam_e: ExprId, other_e: ExprId) -> bool {
        let Some(other_ty) = self.pure_infer_checked(ctx, other_e) else {
            return false;
        };
        let pi = self.pure_whnf(ctx, other_ty);
        let ZoleanExprKind::ForallE(dom_e, _) = self.arena.exprs[pi as usize].kind else {
            return false;
        };
        let lifted = self.arena.lift_loose_pure(0, 1, other_e);
        let b0 = self.arena.intern_expr(ZoleanExprKind::Bvar(0));
        let app_e = self.arena.mk_app(lifted, b0);
        let eta_lam = self.arena.intern_expr(ZoleanExprKind::Lam(dom_e, app_e));
        self.pure_is_def_eq_struct(ctx, lam_e, eta_lam)
    }

    fn pure_ensure_sort(&mut self, ctx: PureCtxId, e: ExprId) -> Option<LvlId> {
        let ty = self.pure_infer_checked(ctx, e)?;
        let ty_w = self.pure_whnf(ctx, ty);
        match self.arena.exprs[ty_w as usize].kind {
            ZoleanExprKind::Sort(u) => Some(u),
            _ => None,
        }
    }

    fn pure_infer_checked(&mut self, ctx: PureCtxId, e: ExprId) -> Option<ExprId> {
        if let Some(&cached) = self.infer_cache.get(&(ctx, e)) {
            return cached;
        }
        let res = match self.arena.exprs[e as usize].kind {
            ZoleanExprKind::Bvar(_)
            | ZoleanExprKind::Proj { .. }
            | ZoleanExprKind::OpaqueSubterm { .. } => None,
            ZoleanExprKind::Fvar(x) => self.lookup_decl(ctx, x as u32).map(|d| d.ty),
            ZoleanExprKind::Sort(u) => {
                let su = self.arena.intern_lvl(ZoleanLevelKind::Succ(u));
                Some(self.arena.intern_expr(ZoleanExprKind::Sort(su)))
            }
            ZoleanExprKind::Const { const_id, ulst, .. } => {
                if let Some(&cty) = self.const_ty_cache.get(&(const_id, ulst)) {
                    cty
                } else if self.arena.levels[ulst as usize].has_param {
                    self.const_ty_cache.insert((const_id, ulst), None);
                    None
                } else {
                    let vals: Vec<u64> = self
                        .arena
                        .ulst_to_vec(ulst)
                        .into_iter()
                        .map(|l| self.arena.levels[l as usize].lval)
                        .collect();
                    let cty = self
                        .env
                        .typing_table
                        .get(&(const_id, vals))
                        .map(|tref| self.arena.copy_expr_from(&self.env.arena, tref.inst_ty));
                    self.const_ty_cache.insert((const_id, ulst), cty);
                    cty
                }
            }
            ZoleanExprKind::LitNat(_) => {
                let (_, [nat_id, _, _, _, _]) = self.env.nat_config?;
                let nil = self.arena.nil_ulst;
                Some(self.arena.mk_const(nat_id, nil))
            }
            ZoleanExprKind::App(f, a) => {
                let f_ty = self.pure_infer_checked(ctx, f)?;
                let pi = self.pure_whnf(ctx, f_ty);
                let ZoleanExprKind::ForallE(dom, body) = self.arena.exprs[pi as usize].kind else {
                    return None;
                };
                let a_ty = self.pure_infer_checked(ctx, a)?;
                if !self.pure_is_def_eq(ctx, a_ty, dom) {
                    return None;
                }
                Some(self.arena.inst_at_pure(0, a, body))
            }
            ZoleanExprKind::Lam(dom, body) => {
                self.pure_ensure_sort(ctx, dom)?;
                let x = self.next_fvar(ctx);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body);
                let ctx2 = self.push_decl(ctx, PureDecl { x, ty: dom, val: None });
                let body_ty = self.pure_infer_checked(ctx2, body_open)?;
                let body_ty_abs = self.arena.abstract_at_pure(x, 0, body_ty);
                Some(self.arena.intern_expr(ZoleanExprKind::ForallE(dom, body_ty_abs)))
            }
            ZoleanExprKind::ForallE(dom, body) => {
                let u = self.pure_ensure_sort(ctx, dom)?;
                let x = self.next_fvar(ctx);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body);
                let ctx2 = self.push_decl(ctx, PureDecl { x, ty: dom, val: None });
                let v = self.pure_ensure_sort(ctx2, body_open)?;
                let im = self.arena.intern_lvl(ZoleanLevelKind::Imax(u, v));
                Some(self.arena.intern_expr(ZoleanExprKind::Sort(im)))
            }
            ZoleanExprKind::LetE(ty, val, body) => {
                self.pure_ensure_sort(ctx, ty)?;
                let val_ty = self.pure_infer_checked(ctx, val)?;
                if !self.pure_is_def_eq(ctx, val_ty, ty) {
                    return None;
                }
                let x = self.next_fvar(ctx);
                let fv = self.arena.intern_expr(ZoleanExprKind::Fvar(x as u64));
                let body_open = self.arena.inst_at_pure(0, fv, body);
                let ctx2 = self.push_decl(ctx, PureDecl { x, ty, val: Some(val) });
                let body_ty = self.pure_infer_checked(ctx2, body_open)?;
                let body_ty_abs = self.arena.abstract_at_pure(x, 0, body_ty);
                Some(self.arena.inst_at_pure(0, val, body_ty_abs))
            }
        };
        self.infer_cache.insert((ctx, e), res);
        res
    }
}

// ------------------------------------------------------------------------------------------------
// 5. Multi-ZKP Incremental Theorem Linking (`ZoleanCert::prove_modus_ponens_link`)
// ------------------------------------------------------------------------------------------------

impl ZoleanCert {
    /// Link two exported `#THM` `.zolean` certificates (`cert_imp : ⊢ P -> Q` and `cert_hyp : ⊢ P`)
    /// over a shared [`HolographicEnv`] (`env_root`) into a hiding `.zolean` certificate for `⊢ Q`
    /// (`ZKU1`) via `R_8: BusImportHyp` + `R_10: ModusPonens` ($O(1)$ `bvarRange == 0`),
    /// without re-proving `cert_hyp` or revealing either private proof witness!
    #[allow(clippy::too_many_arguments)]
    pub fn prove_modus_ponens_link(
        env: &HolographicEnv,
        cert_imp: &ZoleanCert,
        cert_hyp: &ZoleanCert,
        levels: Vec<ZoleanLevelKind>,
        exprs: Vec<ZoleanExprKind>,
        p_expr_idx: u32,
        q_expr_idx: u32,
        salt_imp: [u64; 4],
        salt_hyp: [u64; 4],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        if cert_imp.env_root != env.env_root || cert_hyp.env_root != env.env_root {
            return Err(ZoleanError::LinkMismatch(
                "linked certificates must share the exact 48B EnvRoot",
            ));
        }
        let wit_link = build_modus_ponens_linker_witness(
            levels,
            exprs,
            p_expr_idx,
            q_expr_idx,
            salt_imp,
            salt_hyp,
        )?;
        // A derived theorem can import several parents before exporting
        // its own conclusion. Look up the exact requested export by value.
        for (cert, import) in [cert_imp, cert_hyp].into_iter().zip(&wit_link.bus_ports) {
            let want = import.to_public();
            if !cert.bus_port_commits.iter().any(|p| {
                p.direction == BusPortDir::Export && p.schema == want.schema && p.commit == want.commit
            }) {
                return Err(ZoleanError::LinkMismatch("missing matching proposition export"));
            }
        }
        ZoleanCert::prove_zklean_zk(env, &wit_link, profile, seed)
    }
}

impl HolographicExportEnv {
    /// High-level linker helper: extract `(P, Q)` directly from the exported implication theorem
    /// `imp_thm_name : P -> Q` in `file` and link `cert_imp` + `cert_hyp` via
    /// [`ZoleanCert::prove_modus_ponens_link`].
    #[allow(clippy::too_many_arguments)]
    pub fn link_exported_theorems_modus_ponens(
        &self,
        file: &LeanExportFile,
        imp_thm_name: &str,
        cert_imp: &ZoleanCert,
        cert_hyp: &ZoleanCert,
        salt_imp: [u64; 4],
        salt_hyp: [u64; 4],
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<ZoleanCert, ZoleanError> {
        let decl = file.find_decl(imp_thm_name).ok_or_else(|| {
            ZoleanError::InvalidWitness(format!("implication theorem '{imp_thm_name}' not found"))
        })?;
        let (ty_id, lparams) = match decl {
            ExportDecl::Thm { ty, lparams, .. } | ExportDecl::Def { ty, lparams, .. } => {
                (*ty, lparams.as_slice())
            }
            _ => {
                return Err(ZoleanError::InvalidWitness(format!(
                    "'{imp_thm_name}' is not a #THM/#DEF"
                )));
            }
        };
        if !lparams.is_empty() {
            return Err(ZoleanError::InvalidWitness(
                "linked implication theorem must be closed (0 level params)".into(),
            ));
        }
        let mut local = DagArena::new();
        for (&eh, &ei) in &self.opaque_entries {
            local.register_opaque_subterm(eh, ei, None);
        }
        let imp_e = lower_export_expr(file, ty_id, &[], &self.name_to_const_id, &mut local)?;
        let ZoleanExprKind::ForallE(p_e, q_e) = local.exprs[imp_e as usize].kind else {
            return Err(ZoleanError::InvalidWitness(format!(
                "'{imp_thm_name}' type is not an implication P -> Q"
            )));
        };
        let levels: Vec<ZoleanLevelKind> = local.levels.iter().map(|l| l.kind).collect();
        let exprs: Vec<ZoleanExprKind> = local.exprs.iter().map(|e| e.kind).collect();
        ZoleanCert::prove_modus_ponens_link(
            &self.holo,
            cert_imp,
            cert_hyp,
            levels,
            exprs,
            p_e,
            q_e,
            salt_imp,
            salt_hyp,
            profile,
            seed,
        )
    }
}

// ------------------------------------------------------------------------------------------------
// 6. End-to-End Real Lean 4.17.0 `.export` Corpus Tests & Negative Soundness Refuters
// ------------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use dsig_binfield::BinTarget;

    use super::*;
    use crate::sem_vm::SemOutcome;
    use crate::zolean::{ZoleanProof, verify_linked_modus_ponens_chain};

    const REAL_LEAN4_CORPUS: &str = include_str!("zolean_corpus.export");

    fn seed(tag: u8) -> [u8; 32] {
        [tag; 32]
    }

    fn assert_uniform_zk(cert: &ZoleanCert) {
        assert!(
            matches!(
                &cert.proof,
                ZoleanProof::Zk(pf) if matches!(pf.opening, dsig_slab::zk::ZkSlabOpening::Uniform(_))
            ),
            "ZoleanCert must use the uniform hiding opening"
        );
    }

    #[test]
    fn shared_levels_visit_each_node_once_per_substitution() {
        let mut arena = DagArena::new();
        let mut u = arena.intern_lvl(ZoleanLevelKind::Param(0));
        let mut file = LeanExportFile::parse("0.1.4").unwrap();
        file.levels.insert(1, ExportLevel::Succ(0));
        for i in 2..=65 {
            u = arena.intern_lvl(ZoleanLevelKind::Max(u, u));
            file.levels.insert(i, ExportLevel::Max(i - 1, i - 1));
        }
        let mut memo = HashMap::new();
        let one = arena.intern_lvl_nat(1);
        assert_eq!(arena.inst_lvl_memo(u, &[one], &mut memo), one);
        assert_eq!(memo.len(), 65);
        let zero = arena.zero_lvl;
        assert_eq!(arena.inst_lvl(u, &[zero]), zero);
        let mut closed = HashMap::new();
        assert_eq!(eval_export_lvls_closed(&file, &[65, 64], &mut closed), Some(vec![1, 1]));
        assert_eq!(closed.len(), 66);
        file.levels.insert(66, ExportLevel::Succ(66));
        file.levels.insert(67, ExportLevel::IMax(66, 0));
        assert_eq!(eval_export_lvl_closed_guarded(&file, 66, &mut closed), None);
        assert_eq!(eval_export_lvl_closed_guarded(&file, 67, &mut closed), Some(0));
    }

    #[test]
    fn projection_stack_unwinds_and_dag_size_stops_at_seven() {
        let mut ctx = ProjectionCtx::default();
        let mut arena = DagArena::new();
        let prop = arena.prop_expr;
        let mut bad = arena.intern_expr(ZoleanExprKind::Proj { struct_id: 1, field_idx: 0, expr: prop });
        for _ in 0..64 {
            bad = arena.intern_expr(ZoleanExprKind::Lam(prop, bad));
        }
        let mut next = 1;
        assert!(desugar_projs_memo(&mut arena, &HashMap::new(), bad, &mut ctx, 0, &mut next,
            &mut HashMap::new(), &mut HashMap::new()).is_err());
        assert!(ctx.decls.is_empty());
        assert_eq!(ctx.next_fvar, 64);
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).unwrap();
        let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1")).unwrap();
        let opt = PureM1Optimizer::new(&env, &mut arena, prop);
        assert_eq!(opt.expr_dag_size_capped(bad, 6), 7);
        assert!(!opt.expr_dag_size_at_most(bad, 6));
        assert!(opt.expr_dag_size_at_most(bad, 66));
        assert!(!opt.expr_dag_size_at_most(bad, 65));
    }

    #[test]
    fn zolean_export_real_lean4_corpus_proves_and_verifies_uniform_zk_e80_and_s128() {
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse real Lean 4.17.0 .export");
        assert_eq!(file.format_version.as_deref(), Some("0.1.4"));

        // Build ambient HolographicEnv (`env_root_0`) from the whole corpus prefix before `lemma1`:
        // note that un-cited ambient defs cost 0 circuit rows!
        let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1"))
            .expect("build ambient HolographicExportEnv under StdOnly policy");

        let corpus_theorems: &[(&str, &str)] = &[
            ("ZoleanCorpus.thm_poly_id_comp", "poly MyId/MyComp at Type 0"),
            ("ZoleanCorpus.thm_poly_prop_id", "poly MyId at Prop (0)"),
            ("ZoleanCorpus.thm_poly_type1_id", "poly MyId at Type 1 (2)"),
            ("ZoleanCorpus.thm_eq_trans_congr", "Eq.trans + congrArg"),
            ("ZoleanCorpus.thm_nat_iota", "Nat.rec iota + NatLit (myDouble 3 = 6)"),
            ("ZoleanCorpus.thm_nat_rec_zero", "Nat.rec zero iota"),
            ("ZoleanCorpus.thm_propext_comm", "propext StdAxiom + Iff/And"),
            ("ZoleanCorpus.thm_quot_lift_iota", "Quot.lift + Quot.mk iota"),
            ("ZoleanCorpus.thm_quot_sound_congr", "Quot.sound StdAxiom + congrArg"),
            ("ZoleanCorpus.thm_classical_choice_nonempty", "Classical.choice StdAxiom"),
            ("ZoleanCorpus.thm_nat_mul_lit", "R_14 Nat.mul 60000*70000=4200000000"),
            ("ZoleanCorpus.thm_nat_add_mul_lit", "R_14 Nat.add + Nat.mul"),
            ("ZoleanCorpus.thm_zeta_eta_proj", "Let zeta + Prod.fst"),
            ("ZoleanCorpus.thm_proj_reduce", "#EJ Prod.fst -> Prod.rec iota"),
            ("ZoleanCorpus.thm_eta_eq", "EtaLam (fun x => f x) = f"),
            ("ZoleanCorpus.thm_proof_irrel", "ProofIrrel (h1 h2 : P) => h1 = h2"),
        ];

        for (i, &(thm_name, desc)) in corpus_theorems.iter().enumerate() {
            let compiled = ZoleanDerivationCompiler::compile_theorem(&env, &file, thm_name)
                .unwrap_or_else(|e| panic!("compile {thm_name} ({desc}) failed: {e:?}"));

            // Check specific kernel rules actually fired where expected!
            match thm_name {
                "ZoleanCorpus.thm_nat_iota" => assert!(compiled.stats.iota_steps >= 3, "expected Nat.rec iota"),
                "ZoleanCorpus.thm_quot_lift_iota" => assert!(compiled.stats.iota_steps >= 1, "expected Quot.lift iota"),
                "ZoleanCorpus.thm_nat_mul_lit" => assert!(compiled.stats.nat_arith_steps >= 1, "expected R_14 Nat.mul"),
                "ZoleanCorpus.thm_nat_add_mul_lit" => assert!(compiled.stats.nat_arith_steps >= 2, "expected R_14 Nat.add + Nat.mul"),
                "ZoleanCorpus.thm_zeta_eta_proj" => assert!(compiled.stats.zeta_steps >= 1, "expected ZetaLet"),
                "ZoleanCorpus.thm_proj_reduce" => assert!(compiled.stats.iota_steps >= 1, "expected Prod.rec iota"),
                "ZoleanCorpus.thm_eta_eq" => assert!(compiled.stats.eta_steps >= 1, "expected EtaLam"),
                "ZoleanCorpus.thm_proof_irrel" => assert!(compiled.stats.proof_irrel_steps >= 1, "expected ProofIrrel"),
                _ => {}
            }

            // Verify native `sem_vm` execution succeeds cleanly.
            let (_exec, goal_h) = compiled
                .witness
                .execute(&env.holo)
                .unwrap_or_else(|e| panic!("execute {thm_name} failed: {e:?}"));
            assert_eq!(goal_h, compiled.goal_expr_hash);

            // Prove & verify hiding `.zolean` (`ZKU1`) on BOTH Everyday80 and Standard128!
            let t0 = Instant::now();
            let cert_e80 = ZoleanCert::prove_zklean_zk(
                &env.holo,
                &compiled.witness,
                BinZkProfile::Everyday80,
                seed(0x10 + i as u8),
            )
            .unwrap_or_else(|e| panic!("prove E80 {thm_name} failed: {e:?}"));
            let prove_e80_ms = t0.elapsed().as_millis();
            assert_uniform_zk(&cert_e80);
            let bytes_e80 = cert_e80.to_bytes();
            let dec_e80 = ZoleanCert::from_bytes(&bytes_e80).expect("decode E80 .zolean");
            assert_eq!(dec_e80, cert_e80);
            let tv0 = Instant::now();
            dec_e80
                .verify_closed(&env.holo.env_root, &compiled.goal_expr_hash, BinZkProfile::Everyday80, BinTarget::Qrom128)
                .unwrap_or_else(|e| panic!("verify E80 {thm_name} failed: {e:?}"));
            let ver_e80_ms = tv0.elapsed().as_millis();

            let t1 = Instant::now();
            let cert_s128 = ZoleanCert::prove_zklean_zk(
                &env.holo,
                &compiled.witness,
                BinZkProfile::Standard128,
                seed(0x40 + i as u8),
            )
            .unwrap_or_else(|e| panic!("prove S128 {thm_name} failed: {e:?}"));
            let prove_s128_ms = t1.elapsed().as_millis();
            assert_uniform_zk(&cert_s128);
            let bytes_s128 = cert_s128.to_bytes();
            let dec_s128 = ZoleanCert::from_bytes(&bytes_s128).expect("decode S128 .zolean");
            assert_eq!(dec_s128, cert_s128);
            let tv1 = Instant::now();
            dec_s128
                .verify_closed(&env.holo.env_root, &compiled.goal_expr_hash, BinZkProfile::Standard128, BinTarget::Qrom128)
                .unwrap_or_else(|e| panic!("verify S128 {thm_name} failed: {e:?}"));
            let ver_s128_ms = tv1.elapsed().as_millis();

            eprintln!(
                "[zolean_export] {thm_name}: lvls={} exprs={} facts={} (raw {}) cuts={} | E80={}B ({prove_e80_ms}ms/{ver_e80_ms}ms) | S128={}B ({prove_s128_ms}ms/{ver_s128_ms}ms)",
                compiled.stats.levels,
                compiled.stats.exprs,
                compiled.stats.facts_pruned,
                compiled.stats.facts_emitted_raw,
                compiled.stats.cuts,
                bytes_e80.len(),
                bytes_s128.len(),
            );
        }

        // Also prove Lean 4's real `Init.Prelude` universe-polymorphic `Eq.trans.{1}` and
        // `congrArg.{1, 1}` directly from their `.export` proof terms!
        for (poly_name, lvls, tag) in [
            ("Eq.trans", &[1u64][..], 0x58u8),
            ("congrArg", &[1u64, 1u64][..], 0x59u8),
        ] {
            let compiled = ZoleanDerivationCompiler::compile_poly_theorem_with_export_port(
                &env, &file, poly_name, lvls, None,
            )
            .unwrap_or_else(|e| panic!("compile {poly_name}.{lvls:?} failed: {e:?}"));
            let t0 = Instant::now();
            let cert_s128 = ZoleanCert::prove_zklean_zk(
                &env.holo,
                &compiled.witness,
                BinZkProfile::Standard128,
                seed(tag),
            )
            .unwrap_or_else(|e| panic!("prove {poly_name} S128 failed: {e:?}"));
            let prove_ms = t0.elapsed().as_millis();
            assert_uniform_zk(&cert_s128);
            let bytes = cert_s128.to_bytes();
            let dec = ZoleanCert::from_bytes(&bytes).expect("decode poly .zolean");
            let tv = Instant::now();
            dec.verify_closed(&env.holo.env_root, &compiled.goal_expr_hash, BinZkProfile::Standard128, BinTarget::Qrom128)
                .unwrap_or_else(|e| panic!("verify {poly_name} S128 failed: {e:?}"));
            let ver_ms = tv.elapsed().as_millis();
            eprintln!(
                "[zolean_export] {poly_name}.{lvls:?}: lvls={} exprs={} facts={} cuts={} | S128={}B ({prove_ms}ms/{ver_ms}ms)",
                compiled.stats.levels,
                compiled.stats.exprs,
                compiled.stats.facts_pruned,
                compiled.stats.cuts,
                bytes.len(),
            );
        }
    }

    #[test]
    fn zolean_export_incremental_multi_lemma_zk_linking_without_reproving_lemma1() {
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse corpus");
        // Ambient `env_root_0` stops BEFORE `lemma1` & `lemma2`: neither theorem is in `EnvRoot`!
        let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1"))
            .expect("build ambient env_root_0");
        assert!(env.const_id("ZoleanCorpus.lemma1").is_none());
        assert!(env.const_id("ZoleanCorpus.lemma2").is_none());

        let salt_hyp = [0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888];
        let salt_imp = [0xAAAA_BBBB, 0xCCCC_DDDD, 0xEEEE_FFFF, 0x1234_5678];

        // 1. Party A compiles & proves `#THM lemma1 : ChainP` independently against `env_root_0`.
        let comp1 = ZoleanDerivationCompiler::compile_theorem_with_export_port(
            &env,
            &file,
            "ZoleanCorpus.lemma1",
            Some(salt_hyp),
        )
        .expect("compile lemma1");
        assert!(comp1.stats.nat_arith_steps >= 1);

        // 2. Party B compiles & proves `#THM lemma2 : ChainP -> ChainQ` independently against `env_root_0`.
        let comp2 = ZoleanDerivationCompiler::compile_theorem_with_export_port(
            &env,
            &file,
            "ZoleanCorpus.lemma2",
            Some(salt_imp),
        )
        .expect("compile lemma2");
        assert!(comp2.stats.nat_arith_steps >= 1);

        eprintln!(
            "[zolean_export link stats] env_entries={} lemma1(lvls={} exprs={} facts={} cuts={}) lemma2(lvls={} exprs={} facts={} cuts={})",
            env.holo.entries.len(),
            comp1.stats.levels,
            comp1.stats.exprs,
            comp1.stats.facts_pruned,
            comp1.stats.cuts,
            comp2.stats.levels,
            comp2.stats.exprs,
            comp2.stats.facts_pruned,
            comp2.stats.cuts,
        );

        for (profile, tag_base, label) in [
            (BinZkProfile::Everyday80, 0x70u8, "Everyday80"),
            (BinZkProfile::Standard128, 0x80u8, "Standard128"),
        ] {
            let t1 = Instant::now();
            let cert_hyp = ZoleanCert::prove_zklean_zk(&env.holo, &comp1.witness, profile, seed(tag_base))
                .expect("prove lemma1");
            let ms1 = t1.elapsed().as_millis();

            let t2 = Instant::now();
            let cert_imp = ZoleanCert::prove_zklean_zk(&env.holo, &comp2.witness, profile, seed(tag_base + 1))
                .expect("prove lemma2");
            let ms2 = t2.elapsed().as_millis();

            // 3. Linker proves `⊢ ChainQ` in ZK using `ZoleanCert::prove_modus_ponens_link`
            // WITHOUT re-proving `lemma1` or inspecting either private proof witness!
            let t3 = Instant::now();
            let cert_q = env
                .link_exported_theorems_modus_ponens(
                    &file,
                    "ZoleanCorpus.lemma2",
                    &cert_imp,
                    &cert_hyp,
                    salt_imp,
                    salt_hyp,
                    profile,
                    seed(tag_base + 2),
                )
                .expect("prove ModusPonens link cert_q");
            let ms3 = t3.elapsed().as_millis();

            assert_uniform_zk(&cert_hyp);
            assert_uniform_zk(&cert_imp);
            assert_uniform_zk(&cert_q);

            let b1 = cert_hyp.to_bytes();
            let b2 = cert_imp.to_bytes();
            let b3 = cert_q.to_bytes();
            let d1 = ZoleanCert::from_bytes(&b1).expect("decode cert_hyp");
            let d2 = ZoleanCert::from_bytes(&b2).expect("decode cert_imp");
            let d3 = ZoleanCert::from_bytes(&b3).expect("decode cert_q");

            // The goal the chain must prove: the canonical 48B `exprHash` of `Const(ChainQ, [])`,
            // built here from the environment alone.
            let cid_q = env.const_id("ZoleanCorpus.ChainQ").unwrap();
            let mut qa = DagArena::new();
            let q_nil = qa.nil_ulst;
            let cq = qa.mk_const(cid_q, q_nil);
            let chain_q_hash = qa.exprs[cq as usize].digest48;

            let tv = Instant::now();
            verify_linked_modus_ponens_chain(
                &d2,
                &d1,
                &d3,
                &env.holo.env_root,
                &chain_q_hash,
                profile,
                BinTarget::Qrom128,
            )
            .expect("verify linked 3-cert ModusPonens chain");
            let ver_ms = tv.elapsed().as_millis();

            // A second producer needs a reusable Q export, while the first
            // consumer only needs the terminal claim. Both share the same
            // checked implication and hypothesis under this receiver's pins.
            use crate::dag_pcd::{DAG_PCD_BUS_SCHEMA, DagPcdSecurityBudget, TheoremDag};
            let p = qa.mk_const(env.const_id("ZoleanCorpus.ChainP").unwrap(), q_nil);
            let mut linked = build_modus_ponens_linker_witness(
                qa.levels.iter().map(|l| l.kind).collect(),
                qa.exprs.iter().map(|e| e.kind).collect(),
                p, cq, salt_imp, salt_hyp,
            ).unwrap();
            linked.bus_ports.push(ZoleanBusWitness {
                direction: BusPortDir::Export,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: qa.exprs[cq as usize].hash256,
                salt: [17, 19, 23, 29],
            });
            let q_port = linked.bus_ports.last().unwrap().commit48();
            let exported = ZoleanCert::prove_zklean_zk(&env.holo, &linked, profile, seed(tag_base + 3)).unwrap();
            let mut dag = match profile {
                BinZkProfile::Standard128 => TheoremDag::with_budget(
                    env.holo.env_root, DagPcdSecurityBudget::new(126, 2),
                ).unwrap(),
                _ => TheoremDag::hiding(env.holo.env_root, profile),
            };
            let p_hash = env.decl_type_hash_in_file(&file, "ZoleanCorpus.lemma1").unwrap();
            let imp_hash = env.decl_type_hash_in_file(&file, "ZoleanCorpus.lemma2").unwrap();
            assert!(dag.verify(&chain_q_hash, &exported).is_err());
            assert_eq!(dag.exported_goal(&q_port), None);
            assert!(dag.verify(&chain_q_hash, &d1).is_err());
            let mut other = d1.clone();
            other.env_root[0] ^= 1;
            assert!(dag.verify(&p_hash, &other).is_err());
            other = d1.clone();
            other.bus_port_commits[0].schema = DAG_PCD_BUS_SCHEMA;
            assert!(dag.verify(&p_hash, &other).is_err());
            assert_eq!(dag.checked_nodes(), 0);
            dag.verify(&p_hash, &d1).unwrap();
            assert!(dag.verify(&p_hash, &d1).is_err());
            assert!(dag.verify(&chain_q_hash, &d3).is_err());
            dag.verify(&imp_hash, &d2).unwrap();
            let (hyp_bytes, imp_bytes) = (b1.len(), b2.len());
            drop((other, cert_hyp, cert_imp, d1, d2, b1, b2));
            let mut reordered = exported.clone();
            reordered.bus_port_commits.swap(0, 1);
            assert!(dag.verify(&chain_q_hash, &reordered).is_err());
            assert_eq!(dag.checked_nodes(), 2);
            assert_eq!(dag.exported_goal(&q_port), None);
            let reuse = Instant::now();
            dag.verify(&chain_q_hash, &d3).unwrap();
            dag.verify(&chain_q_hash, &exported).unwrap();
            let reuse_ms = reuse.elapsed().as_millis();
            assert_eq!(dag.checked_nodes(), 4);
            assert_eq!(dag.exported_goal(&q_port), Some(&chain_q_hash));
            if profile == BinZkProfile::Standard128 {
                assert_eq!(dag.verify(&chain_q_hash, &d3),
                    Err(ZoleanError::LinkMismatch("theorem DAG exceeds verification budget")));
            }
            eprintln!(
                "[theorem DAG {label}] 2 shared parents={}B, terminal={}B, reusable={}B, both downstream checks={reuse_ms}ms",
                hyp_bytes + imp_bytes, b3.len(), exported.to_bytes().len(),
            );
            eprintln!(
                "[zolean_export link {label}] lemma1={}B ({ms1}ms) lemma2={}B ({ms2}ms) link={}B ({ms3}ms) chain_verify={ver_ms}ms",
                hyp_bytes,
                imp_bytes,
                b3.len(),
            );
        }
    }

    #[test]
    fn zolean_export_10k_opaque_subterm_stays_o1_in_circuit() {
        // Construct a 10,000-node closed ambient Nat expression `f (f (... 0 ...))` in `DagArena`,
        // commit ONLY its 256-bit `exprHash` as an `OpaqueSubterm` leaf in `HolographicEnv`, and
        // prove `Eq Nat big_term big_term` via `Eq.refl` using O(1) `R_6/R_7` expression rows!
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse corpus");
        let base_env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1"))
            .expect("base env");
        let nat_id = base_env.const_id("Nat").unwrap();
        let zero_id = base_env.const_id("Nat.zero").unwrap();
        let succ_id = base_env.const_id("Nat.succ").unwrap();
        let eq_id = base_env.const_id("Eq").unwrap();
        let eq_refl_id = base_env.const_id("Eq.refl").unwrap();

        let mut off_arena = DagArena::new();
        let nil = off_arena.nil_ulst;
        let succ_c = off_arena.mk_const(succ_id, nil);
        let mut big = off_arena.mk_const(zero_id, nil);
        for _ in 0..10_000 {
            big = off_arena.mk_app(succ_c, big);
        }
        let big_hash256 = off_arena.exprs[big as usize].hash256;

        let env = HolographicExportEnv::from_trusted_lean_export_with_config(
            &file,
            ExportEnvConfig {
                stop_before: Some("ZoleanCorpus.lemma1".to_owned()),
                opaque_subterms: vec![big_hash256],
                ..ExportEnvConfig::default()
            },
        )
        .expect("build env with 10k OpaqueSubterm");
        let op_env_idx = env.opaque_env_idx(&big_hash256).expect("opaque registered");

        // Build theorem `Eq.{1} Nat big_opaque big_opaque` with proof `Eq.refl.{1} Nat big_opaque`
        // where `big_opaque` is a single O(1) `OpaqueSubterm` leaf (and its type is `Nat` via a
        // helper axiom-free `Eq.refl`-style checked application on an opaque `Prop` hypothesis:
        // `∀ (x : Nat), Eq Nat big_opaque big_opaque`? Wait: `Eq.refl` needs `big_opaque : Nat`!
        // In Lean 4, `∀ (h : Eq Nat big_opaque big_opaque), Eq Nat big_opaque big_opaque := fun h => h`
        // uses `big_opaque` inside the goal & `TyLam`/`TyFVar`/`OpKeep`/`Refl` with ZERO AST hydration!).
        let mut compiler = ZoleanDerivationCompiler::new(&env);
        let u1 = compiler.arena.intern_lvl_nat(1);
        let ulst1 = compiler.arena.intern_ulst(&[u1]);
        let nil_u = compiler.arena.nil_ulst;
        let nat_e = compiler.arena.mk_const(nat_id, nil_u);
        let eq_c = compiler.arena.mk_const(eq_id, ulst1);
        let _ = eq_refl_id;
        let big_leaf = compiler.arena.register_opaque_subterm(big_hash256, op_env_idx, None);
        // Also declare an ambient `big_term : Nat`? Even cleaner: `∀ (P : Nat → Prop) (h : P big_leaf), P big_leaf`
        //Wait: `P big_leaf` would check `big_leaf : Nat` inside `ensure_sort`! Instead, wrap a `Prop`
        // `big_prop` (or prove `P big_leaf → P big_leaf` when `big_prop : Prop` is a closed `OpaqueSubterm`
        // or test `OpKeep` + `Refl` directly on `big_leaf` inside a closed `Eq` proof where `big_leaf` is
        // cited from a closed ambient `DeclTyping`!).
        let prop_big_e = compiler.arena.mk_apps(eq_c, &[nat_e, big_leaf, big_leaf]);
        // Build an extended env that commits a closed typing fact `big_eq_pf : Eq Nat big_leaf big_leaf`
        // OR even better: `Const(big_term_id) : Nat` isn't needed if `big_term` is inside `DeclTyping`
        // of an ambient theorem `big_thm : Eq Nat big_term big_term` (e.g., an already-verified library
        // theorem!). Let's verify BOTH: `big_leaf` is 1 single `OpaqueSubterm` leaf in `exprs`, AND
        // `Eq.trans big_thm big_thm` / `fun (h : Eq Nat big_leaf big_leaf) => h` compiles in O(1)!
        let big_prop_hash256 = compiler.arena.exprs[prop_big_e as usize].hash256;
        let mut entries: Vec<_> = env.holo.entries.iter().cloned().collect();
        let big_thm_const_id = 99_001u64;
        let big_thm_ei = entries.len();
        entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: big_thm_const_id,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: big_prop_hash256,
        });
        let env2 = HolographicEnv::build(entries);
        // Compile `big_thm : Eq Nat big_leaf big_leaf` directly using `big_leaf` (10,000-node AST = 1 leaf!):
        let levels = compiler.arena.levels.iter().map(|l| l.kind).collect();
        let big_thm_e = compiler.arena.mk_const(big_thm_const_id, nil_u);
        let exprs = compiler.arena.exprs.iter().map(|e| e.kind).collect();
        let wit = ZoleanWitness {
            levels,
            exprs,
            facts: vec![
                ZoleanFactStep {
                    rank: 1,
                    cls: 8,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: big_thm_e,
                    b_expr: prop_big_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CiteEnv {
                        sub: 0,
                        decl_kind: ZoleanDeclKind::Axiom,
                        env_idx: big_thm_ei,
                        raw_hash: big_prop_hash256,
                        poly_prem: None,
                    },
                },
                ZoleanFactStep {
                    rank: 2,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: big_thm_e,
                    b_expr: prop_big_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
                },
            ],
            goal_fact_idx: 1,
            goal_expr_idx: prop_big_e,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let (exec, _) = wit.execute(&env2).expect("execute 10k opaque subterm");
        let r67 = exec.activation_counts[6] + exec.activation_counts[7];
        assert!(
            r67 <= 12,
            "10,000-node opaque subterm must stay O(1) in R_6+R_7 (got {r67})"
        );
        let t0 = Instant::now();
        let cert = ZoleanCert::prove_zklean_zk(&env2, &wit, BinZkProfile::Everyday80, seed(0x91))
            .expect("prove 10k opaque E80");
        let p_ms = t0.elapsed().as_millis();
        assert_uniform_zk(&cert);
        let bytes = cert.to_bytes();
        let tv = Instant::now();
        let goal = wit.compute_goal_hash().expect("goal hash");
        cert.verify_closed(&env2.env_root, &goal, BinZkProfile::Everyday80, BinTarget::Qrom128)
            .expect("verify 10k opaque E80");
        let v_ms = tv.elapsed().as_millis();
        eprintln!(
            "[zolean_export 10k_opaque] expr_rows={} R6+R7_activations={r67} facts={} E80={}B ({p_ms}ms/{v_ms}ms)",
            wit.exprs.len(),
            wit.facts.len(),
            bytes.len(),
        );
    }

    #[test]
    fn zolean_export_negative_poisoned_proof_rejected_by_compiler_and_semvm() {
        // Poisoned `.export`: theorem claims `Nat.mul 2 3 = 7` with bogus proof `Eq.refl 7`!
        let poisoned = format!(
            "{REAL_LEAN4_CORPUS}\n\
             900 #NS 2 poisoned_bad_mul\n\
             901 #ELN 2\n\
             902 #ELN 3\n\
             903 #ELN 7\n\
             904 #EA 623 901\n\
             905 #EA 904 902\n\
             906 #EA 141 905\n\
             907 #EA 906 903\n\
             908 #EA 161 903\n\
             #THM 900 907 908\n"
        );
        let file = LeanExportFile::parse(&poisoned).expect("parse poisoned .export");
        let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.poisoned_bad_mul"))
            .expect("ambient env");

        // 1. `ZoleanDerivationCompiler` MUST reject the poisoned proof term!
        let err = ZoleanDerivationCompiler::compile_theorem(&env, &file, "ZoleanCorpus.poisoned_bad_mul")
            .expect_err("poisoned proof term (2 * 3 = 7) must be rejected by ZoleanDerivationCompiler");
        assert!(matches!(err, ZoleanError::InvalidWitness(_)), "got {err:?}");

        // 2. Hand-inject a forged witness into `zklean_semvm.sembook` claiming `Nat.mul 2 3 ≡ 7`
        //    via `R_14: NatArith` (starting from the genuine `thm_nat_mul_lit` witness and
        //    corrupting its target RHS literal!): `zklean_semvm.sembook` MUST trap!
        let honest = ZoleanDerivationCompiler::compile_theorem(&env, &file, "ZoleanCorpus.thm_nat_mul_lit")
            .expect("honest thm_nat_mul_lit");
        let mut forged = honest.witness.clone();
        let bad_lit_idx = forged.exprs.len() as u32;
        forged.exprs.push(ZoleanExprKind::LitNat(4_200_000_001)); // off-by-1 forgery!
        let mut patched = false;
        for step in &mut forged.facts {
            if matches!(step.rule, ZoleanFactRule::NatArith { is_mul: true, .. }) {
                step.b_expr = bad_lit_idx;
                patched = true;
                break;
            }
        }
        assert!(patched, "honest witness uses R_14 NatArith");
        assert_eq!(
            forged.execute(&env.holo).err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "hand-injected forged Nat.mul result must trap in zklean_semvm.sembook"
        );
    }

    #[test]
    fn zolean_export_negative_custom_axiom_and_sorry_and_spoofed_propext_rejected() {
        // 1. Non-standard custom `#AX bad : False` rejected by `HolographicExportEnv` (`StdOnly`)!
        let custom_ax_export = "\
0.1.4
1 #NS 0 False
0 #ES 0
#IND 1 0 0 0 1 1 0 0 0 0 0
2 #NS 0 bad
1 #EC 1
2 #EC 2
#AX 2 1
3 #NS 0 thm_from_bad
#THM 3 1 2
";
        let file_bad = LeanExportFile::parse(custom_ax_export).expect("parse custom_ax");
        let err_bad = HolographicExportEnv::from_trusted_lean_export(&file_bad)
            .expect_err("custom #AX bad : False must be rejected under StdOnly");
        assert!(
            matches!(&err_bad, ZoleanError::InvalidWitness(m) if m.contains("bad")),
            "expected bad axiom rejection, got {err_bad:?}"
        );

        // Even if we stop before `#AX bad` so `HolographicEnv` only contains `False` (no `bad`),
        // compiling `#THM thm_from_bad` fails in compiler AND hand-forging a `CiteEnv` traps in `sem_vm`!
        let honest_env = HolographicExportEnv::from_trusted_lean_export_prefix(&file_bad, Some("bad"))
            .expect("honest env before bad");
        assert!(
            ZoleanDerivationCompiler::compile_theorem(&honest_env, &file_bad, "thm_from_bad").is_err(),
            "thm_from_bad referencing unadmitted custom axiom must fail compilation"
        );
        // Hand-forge a `CiteEnv` claiming `const_id = 999` (`bad`) has type `False` in `honest_env`:
        let false_id = honest_env.const_id("False").unwrap();
        let mut a = DagArena::new();
        let nil = a.nil_ulst;
        let false_e = a.mk_const(false_id, nil);
        let bad_e = a.mk_const(999, nil);
        let false_h = a.exprs[false_e as usize].hash256;
        let forged_ax_wit = ZoleanWitness {
            levels: a.levels.iter().map(|l| l.kind).collect(),
            exprs: a.exprs.iter().map(|e| e.kind).collect(),
            facts: vec![
                ZoleanFactStep {
                    rank: 1,
                    cls: 8,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: bad_e,
                    b_expr: false_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::CiteEnv {
                        sub: 0,
                        decl_kind: ZoleanDeclKind::StdAxiom,
                        env_idx: 0,
                        raw_hash: false_h,
                        poly_prem: None,
                    },
                },
                ZoleanFactStep {
                    rank: 2,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: bad_e,
                    b_expr: false_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
                },
            ],
            goal_fact_idx: 1,
            goal_expr_idx: false_e,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        assert_eq!(
            forged_ax_wit.execute(&honest_env.holo).err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "forged CiteEnv for unadmitted custom axiom must trap in R_8 Merkle opening"
        );

        // 2. `#AX sorryAx : ∀ α : Sort u, α` unconditionally refused with `SorryAxiomRefused`!
        let sorry_export = "\
0.1.4
1 #NS 0 u
2 #NS 0 sorryAx
1 #UP 1
0 #ES 1
1 #EV 0
2 #EP #BD 0 0 1
#AX 2 2 1
";
        let file_sorry = LeanExportFile::parse(sorry_export).expect("parse sorryAx");
        assert_eq!(
            HolographicExportEnv::from_trusted_lean_export(&file_sorry).unwrap_err(),
            ZoleanError::SorryAxiomRefused
        );

        // 3. Spoofed `#AX propext : False` (real standard name, forged type!) rejected!
        let spoof_propext = "\
0.1.4
1 #NS 0 False
2 #NS 0 Iff
3 #NS 0 Eq
4 #NS 0 propext
0 #ES 0
#IND 1 0 0 0 1 1 0 0 0 0 0
#IND 2 0 0 0 1 2 0 0 0 0 0
#IND 3 0 0 0 1 3 0 0 0 0 0
1 #EC 1
#AX 4 1
";
        let file_spoof = LeanExportFile::parse(spoof_propext).expect("parse spoofed propext");
        assert!(
            HolographicExportEnv::from_trusted_lean_export(&file_spoof).is_err(),
            "spoofed #AX propext : False must be rejected by structural StdAxiom type check"
        );
    }

    #[test]
    fn zolean_export_m01_opaque_vs_hydrated_lhs_ne_rhs_composes_in_trans_and_tyconv() {
        // `[M-01]` Regression test for `is_def_eq` when `lhs != rhs` share `digest48`
        // (`OpaqueSubterm` leaf vs hydrated AST): previously `emit_refl(ctx, lhs)` emitted
        // `b_expr = lhs != rhs`, causing downstream `Trans` / `TyConv` (`R_9`) to trap!
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse corpus");
        let base_env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1"))
            .expect("base env");
        let true_id = base_env.const_id("Nat").unwrap();
        let trivial_id = base_env.const_id("Nat.zero").unwrap();

        let mut off_arena = DagArena::new();
        let nil = off_arena.nil_ulst;
        let true_off = off_arena.mk_const(true_id, nil);
        let true_hash256 = off_arena.exprs[true_off as usize].hash256;

        let env = HolographicExportEnv::from_trusted_lean_export_with_config(
            &file,
            ExportEnvConfig {
                stop_before: Some("ZoleanCorpus.lemma1".to_owned()),
                opaque_subterms: vec![true_hash256],
                ..ExportEnvConfig::default()
            },
        )
        .expect("build env with opaque True");
        let op_idx = env.opaque_env_idx(&true_hash256).expect("opaque registered");

        let mut compiler = ZoleanDerivationCompiler::new(&env);
        let nil_u = compiler.arena.nil_ulst;
        let hydrated_true = compiler.arena.mk_const(true_id, nil_u);
        let opaque_true = compiler.arena.register_opaque_subterm(true_hash256, op_idx, None);
        assert_ne!(hydrated_true, opaque_true, "distinct ExprIds");
        assert_eq!(
            compiler.arena.exprs[hydrated_true as usize].digest48,
            compiler.arena.exprs[opaque_true as usize].digest48,
            "identical digest48"
        );
        let ctx0 = compiler.ctx_nil;
        let trivial_e = compiler.arena.mk_const(trivial_id, nil_u);
        let (ty_f, inferred_ty) = compiler.infer_type(ctx0, trivial_e).expect("infer Nat.zero");
        assert_eq!(inferred_ty, opaque_true);

        // `is_def_eq(opaque_true, hydrated_true)` with `lhs != rhs`, followed by `Trans` + `TyConv` + `CloseEmptyCtx`:
        let eq_oh = compiler
            .is_def_eq(ctx0, opaque_true, hydrated_true)
            .expect("is_def_eq opaque vs hydrated");
        assert_eq!(compiler.facts[eq_oh].a_expr, opaque_true);
        assert_eq!(compiler.facts[eq_oh].b_expr, hydrated_true);
        let refl_h = compiler.emit_refl(ctx0, hydrated_true);
        let trans_oh = compiler.emit_trans(ctx0, eq_oh, refl_h);
        let conv_f = compiler.emit_ty_conv(ctx0, ty_f, trans_oh);
        let nil_f = compiler.ctx_fact(ctx0);
        let closed_f = compiler.push_fact(ZoleanFactStep {
            rank: 0,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: trivial_e,
            b_expr: hydrated_true,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 4, p1: Some(conv_f), p2: Some(nil_f) },
        });
        let (wit, _) = compiler
            .finish_pruned(closed_f, hydrated_true, Vec::new())
            .expect("finish_pruned");
        wit.execute(&env.holo)
            .expect("[M-01] OpaqueSubterm <-> hydrated AST HashEquiv + Trans + TyConv must execute cleanly");

        // Negative: tampering `R_10 sub = 10` (`HashEquiv`) to equate unequal expressions MUST trap!
        let mut bad_wit = wit;
        let bad_sort = bad_wit.exprs.len() as u32;
        bad_wit.exprs.push(ZoleanExprKind::Sort(0));
        let mut mutated = false;
        for f in &mut bad_wit.facts {
            if let ZoleanFactRule::CongSubstApp { sub: 10, ref mut e2, .. } = f.rule {
                f.b_expr = bad_sort;
                *e2 = Some(bad_sort);
                f.force_cut = true;
                mutated = true;
                break;
            }
        }
        assert!(mutated);
        assert_eq!(
            bad_wit.execute(&env.holo).err(),
            Some(ZoleanError::ExecutionTrapped(SemOutcome::Trap)),
            "R_10 sub=10 HashEquiv with mismatched exprHash must trap"
        );
    }

    #[test]
    fn zolean_m4_swar128_level_equiv_exact_and_goal_monomorphization_guard() {
        let mut a = DagArena::new();
        let z = a.zero_lvl;
        let one = a.intern_lvl_nat(1);
        let two = a.intern_lvl_nat(2);
        let u0 = a.intern_lvl(ZoleanLevelKind::Param(0));
        let u1 = a.intern_lvl(ZoleanLevelKind::Param(1));
        let u2 = a.intern_lvl(ZoleanLevelKind::Param(2));
        let u3 = a.intern_lvl(ZoleanLevelKind::Param(3)); // fallback path (> 3 params)

        let su0 = a.intern_lvl(ZoleanLevelKind::Succ(u0));
        let su1 = a.intern_lvl(ZoleanLevelKind::Succ(u1));

        // 1. `imax u 0 ≡ 0`
        let imax_u0_0 = a.intern_lvl(ZoleanLevelKind::Imax(u0, z));
        assert_eq!(a.levels[imax_u0_0 as usize].swar128, Some((0, 0)));
        assert!(a.lvl_equiv(imax_u0_0, z));

        // 2. `imax u (succ v) ≡ max u (succ v)` (`succ v != 0` across all zero-sets!)
        let imax_u_sv = a.intern_lvl(ZoleanLevelKind::Imax(u0, su1));
        let max_u_sv = a.intern_lvl(ZoleanLevelKind::Max(u0, su1));
        assert!(a.levels[imax_u_sv as usize].swar128.is_some());
        assert_eq!(
            a.levels[imax_u_sv as usize].swar128,
            a.levels[max_u_sv as usize].swar128
        );
        assert!(a.lvl_equiv(imax_u_sv, max_u_sv));

        // 3. Nested `imax` law: `imax u (imax v w) ≡ imax (max u v) w`? Wait:
        //    At `v = 0, w = 1, u = 2`: LHS = `imax 2 (imax 0 1) = imax 2 1 = 2`,
        //    RHS = `imax (max 2 0) 1 = imax 2 1 = 2`.
        //    At `v = 0, w = 0, u = 2`: LHS = `0`, RHS = `0`.
        //    At `v = 1, w = 0, u = 2`: LHS = `imax 2 0 = 0`, RHS = `imax 2 0 = 0`!
        //    Check `imax u (imax v w) ≡ imax (imax u w) (imax v w)`:
        let imax_vw = a.intern_lvl(ZoleanLevelKind::Imax(u1, u2));
        let lhs_nested = a.intern_lvl(ZoleanLevelKind::Imax(u0, imax_vw));
        let imax_uw = a.intern_lvl(ZoleanLevelKind::Imax(u0, u2));
        let rhs_nested = a.intern_lvl(ZoleanLevelKind::Imax(imax_uw, imax_vw));
        assert!(a.levels[lhs_nested as usize].swar128.is_some());
        assert_eq!(
            a.levels[lhs_nested as usize].swar128,
            a.levels[rhs_nested as usize].swar128
        );
        assert!(a.lvl_equiv(lhs_nested, rhs_nested));
        assert_eq!(
            a.lvl_equiv(lhs_nested, rhs_nested),
            a.lvl_leq(lhs_nested, rhs_nested) && a.lvl_leq(rhs_nested, lhs_nested)
        );

        // 4. Non-equivalence (`M4` goal-monomorphization guard: `imax 1 u != max 1 u` because at `u = 0`,
        //    `imax 1 0 = 0` (`Prop`, `ProofIrrel` holds!) while `max 1 0 = 1` (`Type 0`, `0 != 1`)!).
        let imax_1_u = a.intern_lvl(ZoleanLevelKind::Imax(one, u0));
        let max_1_u = a.intern_lvl(ZoleanLevelKind::Max(one, u0));
        assert_ne!(
            a.levels[imax_1_u as usize].swar128,
            a.levels[max_1_u as usize].swar128
        );
        assert!(!a.lvl_equiv(imax_1_u, max_1_u));
        assert!(!a.lvl_equiv(su0, two));

        // 5. Fallback exactness when `p >= 3` (`swar128 == None`).
        assert!(a.levels[u3 as usize].swar128.is_none());
        let max_u3_0 = a.intern_lvl(ZoleanLevelKind::Max(u3, z));
        assert!(a.lvl_equiv(max_u3_0, u3));
    }

    #[test]
    fn zolean_m6_fvar_bloom_zero_false_negatives_and_pruning_rate() {
        let mut a = DagArena::new();
        let c1 = a.mk_const(1, a.nil_ulst);

        // 1. Comparative tooth (`tooth_fvarBloom_prunes_where_fvb_fails`):
        //    `e = App(Fvar(100), Const(1))` has `fvb == 101 > 0`, yet `abstract_at_pure(0, 0, e)`
        //    prunes in O(1) via `fvar_bloom` (`fvar_bloom_shortcuts == 1`)!
        let fv100 = a.intern_expr(ZoleanExprKind::Fvar(100));
        let e = a.mk_app(fv100, c1);
        assert_eq!(a.exprs[e as usize].fvb, 101);
        assert!(!a.may_contain_fvar(e, 0));
        assert!(a.may_contain_fvar(e, 100));
        let before_shortcuts = a.fvar_bloom_shortcuts;
        let abs0 = a.abstract_at_pure(0, 0, e);
        assert_eq!(abs0, e);
        assert_eq!(a.fvar_bloom_shortcuts - before_shortcuts, 1);

        // 2. Zero false negatives + empirical >96% pruning rate across 1,024 distinct free variables.
        let mut non_occ_queries = 0usize;
        let mut pruned_queries = 0usize;
        for y in 1..=32u32 {
            let fvy = a.intern_expr(ZoleanExprKind::Fvar((y * 17) as u64));
            let term = a.mk_app(fvy, c1);
            // Zero false negatives: occurring variable MUST return `may_contain_fvar == true`
            // and abstract to `App(Bvar(0), Const(1))`.
            assert!(a.may_contain_fvar(term, y * 17));
            let abstracted = a.abstract_at_pure(y * 17, 0, term);
            let b0 = a.intern_expr(ZoleanExprKind::Bvar(0));
            assert_eq!(abstracted, a.mk_app(b0, c1));

            for x in 0..(y * 17) {
                non_occ_queries += 1;
                if (a.exprs[term as usize].fvar_bloom & fvar_bit_mask(x as u64)) == 0 {
                    pruned_queries += 1;
                }
                assert_eq!(a.abstract_at_pure(x, 0, term), term);
            }
        }
        let prune_rate = (pruned_queries as f64) / (non_occ_queries as f64);
        eprintln!(
            "[zolean M6 fvarBloom] non_occ_queries={non_occ_queries} pruned={pruned_queries} rate={:.2}%",
            prune_rate * 100.0
        );
        assert!(
            prune_rate >= 0.96,
            "expected >=96% single-fvar Bloom branch pruning (~98.4%), got {:.2}%",
            prune_rate * 100.0
        );
    }

    #[test]
    fn zolean_m1_m4_m6_corpus_ab_compression_and_soundness() {
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse corpus");
        let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1"))
            .expect("build ambient env");

        let bench_decls = [
            "ZoleanCorpus.thm_poly_id_comp",
            "ZoleanCorpus.thm_poly_prop_id",
            "ZoleanCorpus.thm_poly_type1_id",
            "ZoleanCorpus.thm_eq_trans_congr",
            "ZoleanCorpus.thm_nat_iota",
            "ZoleanCorpus.thm_nat_rec_zero",
            "ZoleanCorpus.thm_propext_comm",
            "ZoleanCorpus.thm_quot_lift_iota",
            "ZoleanCorpus.thm_quot_sound_congr",
            "ZoleanCorpus.thm_classical_choice_nonempty",
            "ZoleanCorpus.thm_nat_mul_lit",
            "ZoleanCorpus.thm_nat_add_mul_lit",
            "ZoleanCorpus.thm_zeta_eta_proj",
            "ZoleanCorpus.thm_proj_reduce",
            "ZoleanCorpus.thm_eta_eq",
            "ZoleanCorpus.thm_proof_irrel",
            "ZoleanCorpus.lemma1",
            "ZoleanCorpus.lemma2",
        ];

        let mut total_base_exprs = 0usize;
        let mut total_opt_exprs = 0usize;
        let mut total_base_facts = 0usize;
        let mut total_opt_facts = 0usize;
        let mut total_base_raw = 0usize;
        let mut total_opt_raw = 0usize;
        let mut total_base_cuts = 0usize;
        let mut total_opt_cuts = 0usize;

        for name in bench_decls {
            let base = ZoleanDerivationCompiler::compile_theorem_unoptimized_baseline(&env, &file, name)
                .unwrap_or_else(|e| panic!("baseline {name} failed: {e:?}"));
            let opt = ZoleanDerivationCompiler::compile_theorem(&env, &file, name)
                .unwrap_or_else(|e| panic!("M1+M4+M6 {name} failed: {e:?}"));

            // Public statement (`env_root`, `goal_expr_hash`) MUST be bit-for-bit identical!
            assert_eq!(base.env_root, opt.env_root);
            assert_eq!(base.goal_expr_hash, opt.goal_expr_hash);
            let (_exec, exec_goal) = opt.witness.execute(&env.holo).expect("sem_vm execute opt");
            assert_eq!(exec_goal, opt.goal_expr_hash);

            assert!(
                opt.stats.facts_pruned <= base.stats.facts_pruned,
                "{name}: M1 regressed facts ({} > {})",
                opt.stats.facts_pruned,
                base.stats.facts_pruned
            );

            total_base_exprs += base.stats.exprs;
            total_opt_exprs += opt.stats.exprs;
            total_base_facts += base.stats.facts_pruned;
            total_opt_facts += opt.stats.facts_pruned;
            total_base_raw += base.stats.facts_emitted_raw;
            total_opt_raw += opt.stats.facts_emitted_raw;
            total_base_cuts += base.stats.cuts;
            total_opt_cuts += opt.stats.cuts;

            eprintln!(
                "[zolean A/B] {name}: exprs {}->{} | facts {}->{} (raw {}->{}) | cuts {}->{} | m1_rewrites={} bloom_shortcuts={}",
                base.stats.exprs,
                opt.stats.exprs,
                base.stats.facts_pruned,
                opt.stats.facts_pruned,
                base.stats.facts_emitted_raw,
                opt.stats.facts_emitted_raw,
                base.stats.cuts,
                opt.stats.cuts,
                opt.stats.m1_prop_rewrites,
                opt.stats.fvar_bloom_shortcuts,
            );
        }

        // Check `congrArg.{1, 1}` `@rfl -> @Eq.refl` M1 collapse too!
        let base_ca = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
            &env,
            &file,
            "congrArg",
            &[1, 1],
            None,
            false,
        )
        .expect("baseline congrArg");
        let opt_ca = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
            &env,
            &file,
            "congrArg",
            &[1, 1],
            None,
            true,
        )
        .expect("opt congrArg");
        assert_eq!(base_ca.goal_expr_hash, opt_ca.goal_expr_hash);
        opt_ca.witness.execute(&env.holo).expect("execute opt congrArg");
        assert!(
            opt_ca.stats.exprs < base_ca.stats.exprs
                && opt_ca.stats.facts_pruned <= base_ca.stats.facts_pruned,
            "expected M1 @rfl->@Eq.refl collapse on congrArg (exprs {}->{}, facts {}->{})",
            base_ca.stats.exprs,
            opt_ca.stats.exprs,
            base_ca.stats.facts_pruned,
            opt_ca.stats.facts_pruned
        );
        eprintln!(
            "[zolean A/B] congrArg.[1,1]: exprs {}->{} | facts {}->{} | cuts {}->{}",
            base_ca.stats.exprs,
            opt_ca.stats.exprs,
            base_ca.stats.facts_pruned,
            opt_ca.stats.facts_pruned,
            base_ca.stats.cuts,
            opt_ca.stats.cuts,
        );
        eprintln!(
            "[zolean A/B TOTAL (18 decls)] exprs {}->{} | facts {}->{} (raw {}->{}) | cuts {}->{}",
            total_base_exprs,
            total_opt_exprs,
            total_base_facts,
            total_opt_facts,
            total_base_raw,
            total_opt_raw,
            total_base_cuts,
            total_opt_cuts,
        );

        // M1 chooses the smaller proof term. On `thm_quot_sound_congr` that trades a proof for a
        // conversion, whose every subterm needs a typing row, so the fact table shrinks by little;
        // where a proof is erased outright (`thm_classical_choice_nonempty`) it shrinks by half.
        let qsc_base = ZoleanDerivationCompiler::compile_theorem_unoptimized_baseline(
            &env,
            &file,
            "ZoleanCorpus.thm_quot_sound_congr",
        )
        .unwrap();
        let qsc_opt =
            ZoleanDerivationCompiler::compile_theorem(&env, &file, "ZoleanCorpus.thm_quot_sound_congr")
                .unwrap();
        assert!(
            qsc_opt.stats.facts_pruned < qsc_base.stats.facts_pruned
                && qsc_opt.stats.exprs < qsc_base.stats.exprs,
            "expected fewer facts and expressions on thm_quot_sound_congr (facts {} -> {}, exprs {} -> {})",
            qsc_base.stats.facts_pruned,
            qsc_opt.stats.facts_pruned,
            qsc_base.stats.exprs,
            qsc_opt.stats.exprs
        );

        let cc_base = ZoleanDerivationCompiler::compile_theorem_unoptimized_baseline(
            &env,
            &file,
            "ZoleanCorpus.thm_classical_choice_nonempty",
        )
        .unwrap();
        let cc_opt = ZoleanDerivationCompiler::compile_theorem(
            &env,
            &file,
            "ZoleanCorpus.thm_classical_choice_nonempty",
        )
        .unwrap();
        assert!(
            cc_opt.stats.facts_pruned * 2 <= cc_base.stats.facts_pruned,
            "expected >=50% fact reduction on thm_classical_choice_nonempty ({} -> {})",
            cc_base.stats.facts_pruned,
            cc_opt.stats.facts_pruned
        );

        let l2_base = ZoleanDerivationCompiler::compile_theorem_unoptimized_baseline(
            &env,
            &file,
            "ZoleanCorpus.lemma2",
        )
        .unwrap();
        let l2_opt =
            ZoleanDerivationCompiler::compile_theorem(&env, &file, "ZoleanCorpus.lemma2").unwrap();
        assert!(
            l2_opt.stats.facts_pruned < l2_base.stats.facts_pruned,
            "expected strict fact reduction on lemma2 ({} -> {})",
            l2_base.stats.facts_pruned,
            l2_opt.stats.facts_pruned
        );

        // Anti-forgery negative guard: even when the GOAL `Nat.mul 2 3 = 6` is TRUE, a malformed
        // proof term `Eq.refl 7` MUST NOT be "repaired" by M1 — `compile_theorem` MUST reject it!
        let true_goal_bad_proof = format!(
            "{REAL_LEAN4_CORPUS}\n\
             910 #NS 2 true_goal_bad_pf\n\
             911 #ELN 2\n\
             912 #ELN 3\n\
             913 #ELN 6\n\
             914 #ELN 7\n\
             915 #EA 623 911\n\
             916 #EA 915 912\n\
             917 #EA 141 916\n\
             918 #EA 917 913\n\
             919 #EA 161 914\n\
             #THM 910 918 919\n"
        );
        let file_tgbp = LeanExportFile::parse(&true_goal_bad_proof).expect("parse true_goal_bad_pf");
        let env_tgbp =
            HolographicExportEnv::from_trusted_lean_export_prefix(&file_tgbp, Some("ZoleanCorpus.true_goal_bad_pf"))
                .expect("ambient env");
        assert!(
            ZoleanDerivationCompiler::compile_theorem(
                &env_tgbp,
                &file_tgbp,
                "ZoleanCorpus.true_goal_bad_pf"
            )
            .is_err(),
            "M1 must never repair a bogus proof witness (Eq.refl 7) even when goal (2 * 3 = 6) is true!"
        );
    }

    /// Compact programmatic `.export` builder starting IDs at 10_000 (disjoint from `REAL_LEAN4_CORPUS`)
    /// so custom-inductive tests construct exact Lean 4 `.export` declarations cleanly.
    struct ExportSnippetBuilder {
        buf: String,
        next_n: u32,
        next_u: u32,
        next_e: u32,
        next_rr: u32,
    }

    impl ExportSnippetBuilder {
        fn new(prefix: &str) -> Self {
            Self::new_at(prefix, 10_000)
        }

        fn new_at(prefix: &str, start_id: u32) -> Self {
            let mut buf = String::from(prefix);
            if !buf.ends_with('\n') {
                buf.push('\n');
            }
            Self { buf, next_n: start_id, next_u: start_id, next_e: start_id, next_rr: start_id }
        }

        fn ns(&mut self, parent: u32, s: &str) -> u32 {
            let id = self.next_n;
            self.next_n += 1;
            self.buf.push_str(&format!("{id} #NS {parent} {s}\n"));
            id
        }

        fn u_succ(&mut self, u: u32) -> u32 {
            let id = self.next_u;
            self.next_u += 1;
            self.buf.push_str(&format!("{id} #US {u}\n"));
            id
        }

        fn u_max(&mut self, a: u32, b: u32) -> u32 {
            let id = self.next_u;
            self.next_u += 1;
            self.buf.push_str(&format!("{id} #UM {a} {b}\n"));
            id
        }

        fn u_param(&mut self, name_id: u32) -> u32 {
            let id = self.next_u;
            self.next_u += 1;
            self.buf.push_str(&format!("{id} #UP {name_id}\n"));
            id
        }

        fn bvar(&mut self, i: u64) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #EV {i}\n"));
            id
        }

        fn sort(&mut self, u: u32) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #ES {u}\n"));
            id
        }

        fn cnst(&mut self, name: u32, us: &[u32]) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #EC {name}"));
            for &u in us {
                self.buf.push_str(&format!(" {u}"));
            }
            self.buf.push('\n');
            id
        }

        fn app(&mut self, f: u32, a: u32) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #EA {f} {a}\n"));
            id
        }

        fn apps(&mut self, mut f: u32, args: &[u32]) -> u32 {
            for &a in args {
                f = self.app(f, a);
            }
            f
        }

        fn lam(&mut self, bname: u32, ty: u32, body: u32) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #EL #BD {bname} {ty} {body}\n"));
            id
        }

        fn pi(&mut self, bname: u32, ty: u32, body: u32) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #EP #BD {bname} {ty} {body}\n"));
            id
        }

        fn lit_nat(&mut self, n: u64) -> u32 {
            let id = self.next_e;
            self.next_e += 1;
            self.buf.push_str(&format!("{id} #ELN {n}\n"));
            id
        }

        fn rr(&mut self, ctor: u32, nfields: u16, rhs: u32) -> u32 {
            let id = self.next_rr;
            self.next_rr += 1;
            self.buf.push_str(&format!("{id} #RR {ctor} {nfields} {rhs}\n"));
            id
        }

        fn ind(&mut self, name: u32, ty: u32, np: u16, ni: u16, ctors: &[u32], is_rec: bool, lps: &[u32]) {
            self.buf.push_str(&format!("#IND {name} {ty} {np} {ni} 1 {name} {}", ctors.len()));
            for &c in ctors {
                self.buf.push_str(&format!(" {c}"));
            }
            self.buf.push_str(&format!(" {} 0 0 0", u8::from(is_rec)));
            for &lp in lps {
                self.buf.push_str(&format!(" {lp}"));
            }
            self.buf.push('\n');
        }

        fn ctor(&mut self, name: u32, ty: u32, ind: u32, cidx: u16, np: u16, nf: u16, lps: &[u32]) {
            self.buf.push_str(&format!("#CTOR {name} {ty} {ind} {cidx} {np} {nf}"));
            for &lp in lps {
                self.buf.push_str(&format!(" {lp}"));
            }
            self.buf.push('\n');
        }

        fn rec(
            &mut self,
            name: u32,
            ty: u32,
            ind: u32,
            np: u16,
            ni: u16,
            nminors: u16,
            rrs: &[u32],
            lps: &[u32],
        ) {
            self.buf.push_str(&format!(
                "#REC {name} {ty} 1 {ind} {np} {ni} 1 {nminors} {}",
                rrs.len()
            ));
            for &r in rrs {
                self.buf.push_str(&format!(" {r}"));
            }
            self.buf.push_str(" 0");
            for &lp in lps {
                self.buf.push_str(&format!(" {lp}"));
            }
            self.buf.push('\n');
        }

        fn defn(&mut self, name: u32, ty: u32, val: u32, lps: &[u32]) {
            self.buf.push_str(&format!("#DEF {name} {ty} {val} R 1"));
            for &lp in lps {
                self.buf.push_str(&format!(" {lp}"));
            }
            self.buf.push('\n');
        }

        fn thm(&mut self, name: u32, ty: u32, val: u32) {
            self.buf.push_str(&format!("#THM {name} {ty} {val}\n"));
        }

        fn finish(self) -> String {
            self.buf
        }
    }

    #[test]
    fn zolean_custom_inductive_escrow_mynat_box_propunit_zk_e2e() {
        use std::time::Instant;
        use dsig_binfield::{BinTarget, BinZkProfile};
        use crate::zolean::{ZoleanEntryMode, zklean_semvm_program};

        // Base ambient environment: REAL_LEAN4_CORPUS ONLY — ZERO custom inductive entries!
        let corpus_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse corpus");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&corpus_file).expect("base env");
        assert!(base_env.const_id("CustomEscrowState").is_none());
        assert!(base_env.const_id("CustomMyNat").is_none());
        assert!(base_env.const_id("CustomBox").is_none());
        assert!(base_env.const_id("CustomPropUnit").is_none());

        // --- HONEST #1: `inductive CustomEscrowState : Type | Open (bal : Nat) | Locked (bal deadline : Nat) | Settled` ---
        let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        // Existing IDs in REAL_LEAN4_CORPUS:
        // names: Eq=20, Eq.refl=26, Nat=31, Nat.succ=33, u_mot=1 (`u`), x=5, motive=28, t=29
        // levels: 0=Zero, 5=Succ(0)=1, 1=Param(u=1)
        // exprs: 29=Sort 0 (Prop), 64=Sort 1 (Type), 0=Sort u, 65=Nat, 71=Nat.succ
        let n_esc = b.ns(0, "CustomEscrowState");
        let n_open = b.ns(n_esc, "Open");
        let n_lock = b.ns(n_esc, "Locked");
        let n_set = b.ns(n_esc, "Settled");
        let n_rec = b.ns(n_esc, "rec");
        let n_thm = b.ns(0, "thm_escrow_locked_bal");
        let e_esc = b.cnst(n_esc, &[]);
        let e_open = b.cnst(n_open, &[]);
        let e_lock = b.cnst(n_lock, &[]);
        let e_set = b.cnst(n_set, &[]);
        let e_nat = 65u32;
        let e_type = 64u32;
        let e_sort_u = 0u32;
        let bv0 = b.bvar(0);
        let bv1 = b.bvar(1);
        let bv2 = b.bvar(2);
        let bv3 = b.bvar(3);
        let bv4 = b.bvar(4);

        // Ctor types:
        let ty_open = b.pi(5, e_nat, e_esc);
        let ty_lock_1 = b.pi(5, e_nat, e_esc);
        let ty_lock = b.pi(5, e_nat, ty_lock_1);
        let ty_set = e_esc;
        b.ind(n_esc, e_type, 0, 0, &[n_open, n_lock, n_set], false, &[]);
        b.ctor(n_open, ty_open, n_esc, 0, 0, 1, &[]);
        b.ctor(n_lock, ty_lock, n_esc, 1, 0, 2, &[]);
        b.ctor(n_set, ty_set, n_esc, 2, 0, 0, &[]);

        // Canonical `CustomEscrowState.rec.{u}`:
        let ty_mot = b.pi(29, e_esc, e_sort_u);
        // minor_0 (Open): forall (bal : Nat), motive (Open bal)
        let open_bv0 = b.app(e_open, bv0);
        let m0_ret = b.app(bv1, open_bv0);
        let ty_m0 = b.pi(5, e_nat, m0_ret);
        // minor_1 (Locked): forall (bal dl : Nat), motive (Locked bal dl)
        let lock_b1_b0 = b.apps(e_lock, &[bv1, bv0]);
        let m1_ret = b.app(bv3, lock_b1_b0);
        let ty_m1_1 = b.pi(5, e_nat, m1_ret);
        let ty_m1 = b.pi(5, e_nat, ty_m1_1);
        // minor_2 (Settled): motive Settled
        let ty_m2 = b.app(bv2, e_set);
        // major & result: forall (t : CustomEscrowState), motive t
        let fin_ret = b.app(bv4, bv0);
        let rec_ty_0 = b.pi(29, e_esc, fin_ret);
        let rec_ty_1 = b.pi(5, ty_m2, rec_ty_0);
        let rec_ty_2 = b.pi(5, ty_m1, rec_ty_1);
        let rec_ty_3 = b.pi(5, ty_m0, rec_ty_2);
        let rec_ty = b.pi(28, ty_mot, rec_ty_3);

        // Canonical `#RR` RHSs:
        // Open: fun mot m0 m1 m2 bal => m0 bal  (m0 = bv3, bal = bv0)
        let rhs0_b = b.app(bv3, bv0);
        let rhs0_1 = b.lam(5, e_nat, rhs0_b);
        let rhs0_2 = b.lam(5, ty_m2, rhs0_1);
        let rhs0_3 = b.lam(5, ty_m1, rhs0_2);
        let rhs0_4 = b.lam(5, ty_m0, rhs0_3);
        let rhs0 = b.lam(28, ty_mot, rhs0_4);
        // Locked: fun mot m0 m1 m2 bal dl => m1 bal dl (m1 = bv3, bal = bv1, dl = bv0)
        let rhs1_b = b.apps(bv3, &[bv1, bv0]);
        let rhs1_1 = b.lam(5, e_nat, rhs1_b);
        let rhs1_2 = b.lam(5, e_nat, rhs1_1);
        let rhs1_3 = b.lam(5, ty_m2, rhs1_2);
        let rhs1_4 = b.lam(5, ty_m1, rhs1_3);
        let rhs1_5 = b.lam(5, ty_m0, rhs1_4);
        let rhs1 = b.lam(28, ty_mot, rhs1_5);
        // Settled: fun mot m0 m1 m2 => m2 (m2 = bv0)
        let rhs2_1 = b.lam(5, ty_m2, bv0);
        let rhs2_2 = b.lam(5, ty_m1, rhs2_1);
        let rhs2_3 = b.lam(5, ty_m0, rhs2_2);
        let rhs2 = b.lam(28, ty_mot, rhs2_3);
        let rr0 = b.rr(n_open, 1, rhs0);
        let rr1 = b.rr(n_lock, 2, rhs1);
        let rr2 = b.rr(n_set, 0, rhs2);
        b.rec(n_rec, rec_ty, n_esc, 0, 0, 3, &[rr0, rr1, rr2], &[1]);

        // Theorem: `@Eq.{1} Nat (CustomEscrowState.rec.{1} (fun _ => Nat) (fun b => b) (fun b _ => b) 0 (Locked 42 100)) 42 := @Eq.refl.{1} Nat 42`
        let e_rec_1 = b.cnst(n_rec, &[5]);
        let mot_nat = b.lam(29, e_esc, e_nat);
        let fn_id = b.lam(5, e_nat, bv0);
        let fn_fst_1 = b.lam(5, e_nat, bv1);
        let fn_fst = b.lam(5, e_nat, fn_fst_1);
        let lit0 = b.lit_nat(0);
        let lit42 = b.lit_nat(42);
        let lit100 = b.lit_nat(100);
        let locked_42_100 = b.apps(e_lock, &[lit42, lit100]);
        let lhs = b.apps(e_rec_1, &[mot_nat, fn_id, fn_fst, lit0, locked_42_100]);
        let eq_1 = b.cnst(20, &[5]);
        let refl_1 = b.cnst(26, &[5]);
        let thm_ty = b.apps(eq_1, &[e_nat, lhs, lit42]);
        let thm_pf = b.apps(refl_1, &[e_nat, lit42]);
        b.thm(n_thm, thm_ty, thm_pf);

        let escrow_file = LeanExportFile::parse(&b.finish()).expect("parse escrow");
        let compiled_escrow = compile_custom_inductive_and_theorem(
            &base_env,
            &escrow_file,
            "CustomEscrowState",
            "CustomEscrowState.rec",
            &[1],
            "thm_escrow_locked_bal",
            None,
        )
        .expect("compile CustomEscrowState + theorem");

        let (exec_esc, goal_esc) = compiled_escrow
            .witness
            .execute(&base_env.holo)
            .expect("R_23 custom_ind_root executes CustomEscrowState cleanly");
        assert_eq!(goal_esc, compiled_escrow.goal_expr_hash);
        assert_eq!(exec_esc.statement.entry_region, 23);

        // Prove & verify real hiding `ZoleanCert` at BOTH `Everyday80` & `Standard128` + wire roundtrip!
        let t0 = Instant::now();
        let cert_ev80 = ZoleanCert::prove_zklean_custom_inductive_zk(
            &base_env.holo,
            &compiled_escrow.witness,
            BinZkProfile::Everyday80,
            [0x51; 32],
        )
        .expect("prove CustomEscrowState Everyday80");
        let prove_ev80_ms = t0.elapsed().as_secs_f64() * 1e3;
        let ev80_bytes = cert_ev80.to_bytes();
        let cert_ev80_rt = ZoleanCert::from_bytes(&ev80_bytes).expect("decode CustomEscrowState Everyday80");
        assert_eq!(cert_ev80_rt.entry_mode, ZoleanEntryMode::CustomInductive);
        let tv0 = Instant::now();
        cert_ev80_rt
            .verify_with_declared_inductive(
                &base_env.env_root(),
                &compiled_escrow.goal_expr_hash,
                BinZkProfile::Everyday80,
                BinTarget::Qrom128,
            )
            .expect("verify_closed CustomEscrowState Everyday80 against base_env ONLY");
        let verify_ev80_ms = tv0.elapsed().as_secs_f64() * 1e3;

        let t1 = Instant::now();
        let cert_std128 = ZoleanCert::prove_zklean_custom_inductive_zk(
            &base_env.holo,
            &compiled_escrow.witness,
            BinZkProfile::Standard128,
            [0x52; 32],
        )
        .expect("prove CustomEscrowState Standard128");
        let prove_std128_ms = t1.elapsed().as_secs_f64() * 1e3;
        let std128_bytes = cert_std128.to_bytes();
        let tv1 = Instant::now();
        cert_std128
            .verify_with_declared_inductive(
                &base_env.env_root(),
                &compiled_escrow.goal_expr_hash,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .expect("verify_closed CustomEscrowState Standard128 against base_env ONLY");
        let verify_std128_ms = tv1.elapsed().as_secs_f64() * 1e3;

        // Also test smooth-bucket padded ZK (`Fable T6`)!
        let cert_pad = ZoleanCert::prove_zklean_custom_inductive_zk_padded(
            &base_env.holo,
            &compiled_escrow.witness,
            BinZkProfile::Everyday80,
            [0x53; 32],
        )
        .expect("prove padded CustomEscrowState");
        cert_pad
            .verify_with_declared_inductive(
                &base_env.env_root(),
                &compiled_escrow.goal_expr_hash,
                BinZkProfile::Everyday80,
                BinTarget::Qrom128,
            )
            .expect("verify_closed padded CustomEscrowState");

        // No receiver of closed theorems takes it.
        assert!(matches!(
            cert_ev80_rt.verify_closed(
                &base_env.env_root(),
                &compiled_escrow.goal_expr_hash,
                BinZkProfile::Everyday80,
                BinTarget::Qrom128,
            ),
            Err(ZoleanError::StatementMismatch(_))
        ));
        // Wrong goal hash or wrong base env root must be rejected!
        let mut bad_goal = compiled_escrow.goal_expr_hash;
        bad_goal[0] ^= 0xFF;
        assert!(matches!(
            cert_ev80_rt.verify_with_declared_inductive(&base_env.env_root(), &bad_goal, BinZkProfile::Everyday80, BinTarget::Qrom128),
            Err(ZoleanError::StatementMismatch(_))
        ));

        eprintln!(
            "[CustomEscrowState] regions={:?} | hash_ops={} | ev80={} B (prove={:.1}ms, ver={:.1}ms) | std128={} B (prove={:.1}ms, ver={:.1}ms)",
            &exec_esc.activation_counts[17..24],
            exec_esc.hash_ops.len(),
            ev80_bytes.len(),
            prove_ev80_ms,
            verify_ev80_ms,
            std128_bytes.len(),
            prove_std128_ms,
            verify_std128_ms,
        );

        // --- HONEST #2: Recursive `inductive CustomMyNat : Type | zero | succ (n : CustomMyNat)` ---
        let mut bn = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_mn = bn.ns(0, "CustomMyNat");
        let n_z = bn.ns(n_mn, "zero");
        let n_s = bn.ns(n_mn, "succ");
        let n_mn_rec = bn.ns(n_mn, "rec");
        let n_mn_thm = bn.ns(0, "thm_mynat_double_two");
        let e_mn = bn.cnst(n_mn, &[]);
        let e_z = bn.cnst(n_z, &[]);
        let e_s = bn.cnst(n_s, &[]);
        let ty_s = bn.pi(5, e_mn, e_mn);
        bn.ind(n_mn, 64, 0, 0, &[n_z, n_s], true, &[]);
        bn.ctor(n_z, e_mn, n_mn, 0, 0, 0, &[]);
        bn.ctor(n_s, ty_s, n_mn, 1, 0, 1, &[]);
        let b0 = bn.bvar(0);
        let b1 = bn.bvar(1);
        let b2 = bn.bvar(2);
        let b3 = bn.bvar(3);
        let mn_mot = bn.pi(29, e_mn, 0);
        let mn_m0 = bn.app(b0, e_z);
        // succ minor: forall (n : CustomMyNat) (ih : motive n), motive (succ n)
        let s_ih_ty = bn.app(b2, b0);
        let s_app = bn.app(e_s, b1);
        let s_ret = bn.app(b3, s_app);
        let mn_m1_1 = bn.pi(5, s_ih_ty, s_ret);
        let mn_m1 = bn.pi(5, e_mn, mn_m1_1);
        let mn_fin = bn.app(b3, b0);
        let mn_rt0 = bn.pi(29, e_mn, mn_fin);
        let mn_rt1 = bn.pi(5, mn_m1, mn_rt0);
        let mn_rt2 = bn.pi(5, mn_m0, mn_rt1);
        let mn_rt = bn.pi(28, mn_mot, mn_rt2);
        // rhs zero: fun mot m0 m1 => m0 (m0 = b1)
        let rz1 = bn.lam(5, mn_m1, b1);
        let rz2 = bn.lam(5, mn_m0, rz1);
        let rz = bn.lam(28, mn_mot, rz2);
        // rhs succ: fun mot m0 m1 n => m1 n (CustomMyNat.rec.{u} mot m0 m1 n)
        let rec_u = bn.cnst(n_mn_rec, &[1]);
        let ih_val = bn.apps(rec_u, &[b3, b2, b1, b0]);
        let rs_body = bn.apps(b1, &[b0, ih_val]);
        let rs1 = bn.lam(5, e_mn, rs_body);
        let rs2 = bn.lam(5, mn_m1, rs1);
        let rs3 = bn.lam(5, mn_m0, rs2);
        let rs = bn.lam(28, mn_mot, rs3);
        let rrz = bn.rr(n_z, 0, rz);
        let rrs = bn.rr(n_s, 1, rs);
        bn.rec(n_mn_rec, mn_rt, n_mn, 0, 0, 2, &[rrz, rrs], &[1]);
        // Theorem: `double (succ (succ zero)) = 4`
        let mn_rec_1 = bn.cnst(n_mn_rec, &[5]);
        let mn_mot_nat = bn.lam(29, e_mn, 65);
        let lit0n = bn.lit_nat(0);
        let lit4n = bn.lit_nat(4);
        let s1_ih = bn.app(71, b0);
        let s2_ih = bn.app(71, s1_ih);
        let step_1 = bn.lam(5, 65, s2_ih);
        let step_fn = bn.lam(5, e_mn, step_1);
        let one_mn = bn.app(e_s, e_z);
        let two_mn = bn.app(e_s, one_mn);
        let mn_lhs = bn.apps(mn_rec_1, &[mn_mot_nat, lit0n, step_fn, two_mn]);
        let eq1n = bn.cnst(20, &[5]);
        let rfl1n = bn.cnst(26, &[5]);
        let mn_thm_ty = bn.apps(eq1n, &[65, mn_lhs, lit4n]);
        let mn_thm_pf = bn.apps(rfl1n, &[65, lit4n]);
        bn.thm(n_mn_thm, mn_thm_ty, mn_thm_pf);

        let mynat_file = LeanExportFile::parse(&bn.finish()).expect("parse mynat");
        let compiled_mynat = compile_custom_inductive_and_theorem(
            &base_env,
            &mynat_file,
            "CustomMyNat",
            "CustomMyNat.rec",
            &[1],
            "thm_mynat_double_two",
            None,
        )
        .expect("compile CustomMyNat + recursive iota theorem");
        let (exec_mn, _) = compiled_mynat
            .witness
            .execute(&base_env.holo)
            .expect("R_23 executes CustomMyNat recursive IH iota cleanly");
        let cert_mn = ZoleanCert::prove_zklean_custom_inductive_zk(
            &base_env.holo,
            &compiled_mynat.witness,
            BinZkProfile::Everyday80,
            [0x54; 32],
        )
        .expect("prove CustomMyNat ZK");
        cert_mn
            .verify_with_declared_inductive(
                &base_env.env_root(),
                &compiled_mynat.goal_expr_hash,
                BinZkProfile::Everyday80,
                BinTarget::Qrom128,
            )
            .expect("verify_closed CustomMyNat against base_env ONLY");
        eprintln!(
            "[CustomMyNat] regions={:?} | hash_ops={} | ev80={} B",
            &exec_mn.activation_counts[17..24],
            exec_mn.hash_ops.len(),
            cert_mn.to_bytes().len(),
        );

        // --- HONEST #3: Parameterized `inductive CustomBox (α : Type) : Type | mk (x : α)` (`np = 1`, `ABS_CHAIN` + `minor_lifts`!) ---
        let mut bx = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_box = bx.ns(0, "CustomBox");
        let n_bmk = bx.ns(n_box, "mk");
        let n_brec = bx.ns(n_box, "rec");
        let n_bthm = bx.ns(0, "thm_box_get");
        let e_box = bx.cnst(n_box, &[]);
        let e_bmk = bx.cnst(n_bmk, &[]);
        let xb0 = bx.bvar(0);
        let xb1 = bx.bvar(1);
        let xb2 = bx.bvar(2);
        let ty_box = bx.pi(4, 64, 64);
        let box_b1 = bx.app(e_box, xb1);
        let ty_bmk_1 = bx.pi(5, xb0, box_b1);
        let ty_bmk = bx.pi(4, 64, ty_bmk_1);
        bx.ind(n_box, ty_box, 1, 0, &[n_bmk], false, &[]);
        bx.ctor(n_bmk, ty_bmk, n_box, 0, 1, 1, &[]);
        // `CustomBox.rec.{u} : ∀ (α : Type) (motive : CustomBox α → Sort u) (mk : ∀ (x : α), motive (CustomBox.mk α x)) (t : CustomBox α), motive t`
        let box_b0 = bx.app(e_box, xb0);
        let bx_mot = bx.pi(29, box_b0, 0);
        let bmk_a_x = bx.apps(e_bmk, &[xb2, xb0]);
        let bx_m0_ret = bx.app(xb1, bmk_a_x);
        let bx_m0 = bx.pi(5, xb1, bx_m0_ret);
        let box_b2 = bx.app(e_box, xb2);
        let bx_fin = bx.app(xb2, xb0);
        let bx_rt0 = bx.pi(29, box_b2, bx_fin);
        let bx_rt1 = bx.pi(5, bx_m0, bx_rt0);
        let bx_rt2 = bx.pi(28, bx_mot, bx_rt1);
        let bx_rt = bx.pi(4, 64, bx_rt2);
        // rhs mk: fun α mot mk x => mk x (mk = b1, x = b0)
        let bx_rhs_b = bx.app(xb1, xb0);
        let bx_rhs_1 = bx.lam(5, xb2, bx_rhs_b);
        let bx_rhs_2 = bx.lam(5, bx_m0, bx_rhs_1);
        let bx_rhs_3 = bx.lam(28, bx_mot, bx_rhs_2);
        let bx_rhs = bx.lam(4, 64, bx_rhs_3);
        let bx_rr = bx.rr(n_bmk, 1, bx_rhs);
        bx.rec(n_brec, bx_rt, n_box, 1, 0, 1, &[bx_rr], &[1]);
        let bx_rec_1 = bx.cnst(n_brec, &[5]);
        let box_nat = bx.app(e_box, 65);
        let bx_mot_nat = bx.lam(29, box_nat, 65);
        let bx_id_nat = bx.lam(5, 65, xb0);
        let lit7 = bx.lit_nat(7);
        let bmk_nat_7 = bx.apps(e_bmk, &[65, lit7]);
        let bx_lhs = bx.apps(bx_rec_1, &[65, bx_mot_nat, bx_id_nat, bmk_nat_7]);
        let eq1x = bx.cnst(20, &[5]);
        let rfl1x = bx.cnst(26, &[5]);
        let bx_thm_ty = bx.apps(eq1x, &[65, bx_lhs, lit7]);
        let bx_thm_pf = bx.apps(rfl1x, &[65, lit7]);
        bx.thm(n_bthm, bx_thm_ty, bx_thm_pf);

        let box_file = LeanExportFile::parse(&bx.finish()).expect("parse CustomBox");
        let compiled_box = compile_custom_inductive_and_theorem(
            &base_env,
            &box_file,
            "CustomBox",
            "CustomBox.rec",
            &[1],
            "thm_box_get",
            None,
        )
        .expect("compile parameterized CustomBox (np=1)");
        compiled_box
            .witness
            .execute(&base_env.holo)
            .expect("R_23 executes parameterized CustomBox (np=1, ABS_CHAIN + minor_lifts) cleanly");

        // --- HONEST #4: Single-ctor `Prop` inductive `inductive CustomPropUnit : Prop | mk` (large elim allowed!) ---
        let mut bp = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_pu = bp.ns(0, "CustomPropUnit");
        let n_pumk = bp.ns(n_pu, "mk");
        let n_purec = bp.ns(n_pu, "rec");
        let n_puthm = bp.ns(0, "thm_propunit_elim");
        let e_pu = bp.cnst(n_pu, &[]);
        let e_pumk = bp.cnst(n_pumk, &[]);
        let pb0 = bp.bvar(0);
        let pb2 = bp.bvar(2);
        bp.ind(n_pu, 29, 0, 0, &[n_pumk], false, &[]);
        bp.ctor(n_pumk, e_pu, n_pu, 0, 0, 0, &[]);
        let pu_mot = bp.pi(29, e_pu, 0);
        let pu_m0 = bp.app(pb0, e_pumk);
        let pu_fin = bp.app(pb2, pb0);
        let pu_rt0 = bp.pi(29, e_pu, pu_fin);
        let pu_rt1 = bp.pi(5, pu_m0, pu_rt0);
        let pu_rt = bp.pi(28, pu_mot, pu_rt1);
        let pu_rhs_1 = bp.lam(5, pu_m0, pb0);
        let pu_rhs = bp.lam(28, pu_mot, pu_rhs_1);
        let pu_rr = bp.rr(n_pumk, 0, pu_rhs);
        bp.rec(n_purec, pu_rt, n_pu, 0, 0, 1, &[pu_rr], &[1]);
        let pu_rec_1 = bp.cnst(n_purec, &[5]);
        let pu_mot_nat = bp.lam(29, e_pu, 65);
        let lit9 = bp.lit_nat(9);
        let pu_lhs = bp.apps(pu_rec_1, &[pu_mot_nat, lit9, e_pumk]);
        let eq1p = bp.cnst(20, &[5]);
        let rfl1p = bp.cnst(26, &[5]);
        let pu_thm_ty = bp.apps(eq1p, &[65, pu_lhs, lit9]);
        let pu_thm_pf = bp.apps(rfl1p, &[65, lit9]);
        bp.thm(n_puthm, pu_thm_ty, pu_thm_pf);

        let pu_file = LeanExportFile::parse(&bp.finish()).expect("parse CustomPropUnit");
        let compiled_pu = compile_custom_inductive_and_theorem(
            &base_env,
            &pu_file,
            "CustomPropUnit",
            "CustomPropUnit.rec",
            &[1],
            "thm_propunit_elim",
            None,
        )
        .expect("compile 1-ctor Prop CustomPropUnit with large elimination");
        compiled_pu
            .witness
            .execute(&base_env.holo)
            .expect("R_23 permits large elimination on 1-ctor Prop CustomPropUnit");

        // Ensure `zklean_semvm_program` has 25 regions (`R_0..R_24`).
        assert_eq!(zklean_semvm_program().regions().len(), 25);
    }

    #[test]
    fn zolean_custom_inductive_adversarial_soundness_kill_refuters() {
        use crate::sem_vm::SemOutcome;
        use crate::zolean::{ZoleanDeclKind, ZoleanEnvEntry, zklean_semvm_program};

        // Ambient base env containing `REAL_LEAN4_CORPUS` + `False : Prop` + `Hide (α : Type) := α -> False`.
        let mut base_b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_false = base_b.ns(0, "TestFalse");
        let n_frec = base_b.ns(n_false, "rec");
        let e_false = base_b.cnst(n_false, &[]);
        let fb0 = base_b.bvar(0);
        let fb1 = base_b.bvar(1);
        base_b.ind(n_false, 29, 0, 0, &[], false, &[]);
        let f_mot = base_b.pi(29, e_false, 0);
        let f_fin = base_b.app(fb1, fb0);
        let f_rt0 = base_b.pi(29, e_false, f_fin);
        let f_rt = base_b.pi(28, f_mot, f_rt0);
        base_b.rec(n_frec, f_rt, n_false, 0, 0, 0, &[], &[1]);
        let n_hide = base_b.ns(0, "Hide");
        let ty_hide = base_b.pi(4, 64, 29);
        let val_hide_b = base_b.pi(5, fb0, e_false);
        let val_hide = base_b.lam(4, 64, val_hide_b);
        base_b.defn(n_hide, ty_hide, val_hide, &[]);
        let base_prefix = base_b.finish();
        let base_file = LeanExportFile::parse(&base_prefix).expect("parse base with TestFalse + Hide");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&base_file).expect("build base_env");
        let prog = zklean_semvm_program();

        // --- REFUTER #1a: Non-positive `inductive Bad : Type | mk : (Bad -> TestFalse) -> Bad` ---
        let mut r1 = ExportSnippetBuilder::new_at(&base_prefix, 20_000);
        let n_bad = r1.ns(0, "Bad");
        let n_bmk = r1.ns(n_bad, "mk");
        let n_brec = r1.ns(n_bad, "rec");
        let n_bthm = r1.ns(0, "thm_bad_dummy");
        let e_bad = r1.cnst(n_bad, &[]);
        let e_bmk = r1.cnst(n_bmk, &[]);
        let e_tf = r1.cnst(n_false, &[]);
        let b0 = r1.bvar(0);
        let b1 = r1.bvar(1);
        let b2 = r1.bvar(2);
        let bad_to_false = r1.pi(5, e_bad, e_tf);
        let ty_bad_mk = r1.pi(5, bad_to_false, e_bad);
        r1.ind(n_bad, 64, 0, 0, &[n_bmk], true, &[]);
        r1.ctor(n_bmk, ty_bad_mk, n_bad, 0, 0, 1, &[]);
        let bad_mot = r1.pi(29, e_bad, 0);
        let bad_mk_b0 = r1.app(e_bmk, b0);
        let bad_m0_ret = r1.app(b1, bad_mk_b0);
        let bad_m0 = r1.pi(5, bad_to_false, bad_m0_ret);
        let bad_fin = r1.app(b2, b0);
        let bad_rt0 = r1.pi(29, e_bad, bad_fin);
        let bad_rt1 = r1.pi(5, bad_m0, bad_rt0);
        let bad_rt = r1.pi(28, bad_mot, bad_rt1);
        let bad_rhs_b = r1.app(b1, b0);
        let bad_rhs_1 = r1.lam(5, bad_to_false, bad_rhs_b);
        let bad_rhs_2 = r1.lam(5, bad_m0, bad_rhs_1);
        let bad_rhs = r1.lam(28, bad_mot, bad_rhs_2);
        let bad_rr = r1.rr(n_bmk, 1, bad_rhs);
        r1.rec(n_brec, bad_rt, n_bad, 0, 0, 1, &[bad_rr], &[1]);
        let lit0 = r1.lit_nat(0);
        let eq1 = r1.cnst(20, &[5]);
        let rfl1 = r1.cnst(26, &[5]);
        let dummy_ty = r1.apps(eq1, &[65, lit0, lit0]);
        let dummy_pf = r1.apps(rfl1, &[65, lit0]);
        r1.thm(n_bthm, dummy_ty, dummy_pf);
        let bad_file = LeanExportFile::parse(&r1.finish()).expect("parse Bad");
        assert!(
            compile_custom_inductive_and_theorem(&base_env, &bad_file, "Bad", "Bad.rec", &[1], "thm_bad_dummy", None)
                .is_err(),
            "exporter must reject non-positive `(Bad -> False) -> Bad`!"
        );
        let mut forged_bad = compile_custom_inductive_unchecked(
            &base_env, &bad_file, "Bad", "Bad.rec", &[1], "thm_bad_dummy", None,
        )
        .expect("build unchecked forged Bad witness");
        // Try BOTH `is_rec = false` (plain) AND `is_rec = true` (recursive) hints — BOTH must trap in R_18!
        for is_rec in [false, true] {
            forged_bad.witness.ctors[0].fields[0].is_rec = is_rec;
            forged_bad.witness.ctors[0].rec_fields = if is_rec { vec![(0, 1)] } else { vec![] };
            let (exec, _) = forged_bad.witness.execute_on(prog, &base_env.holo).expect("run forged Bad");
            assert_eq!(
                exec.statement.outcome,
                SemOutcome::Trap,
                "in-circuit R_18 MUST trap on forged `(Bad -> False) -> Bad` (is_rec={is_rec})!"
            );
        }

        // --- REFUTER #1b: Negative alias `inductive BadAlias : Type | mk : Hide BadAlias -> BadAlias` ---
        let mut r1b = ExportSnippetBuilder::new_at(&base_prefix, 20_000);
        let n_ba = r1b.ns(0, "BadAlias");
        let n_bamk = r1b.ns(n_ba, "mk");
        let n_barec = r1b.ns(n_ba, "rec");
        let n_bathm = r1b.ns(0, "thm_ba_dummy");
        let e_ba = r1b.cnst(n_ba, &[]);
        let e_bamk = r1b.cnst(n_bamk, &[]);
        let e_hide = r1b.cnst(n_hide, &[]);
        let ba_hide = r1b.app(e_hide, e_ba);
        let ty_ba_mk = r1b.pi(5, ba_hide, e_ba);
        let ab0 = r1b.bvar(0);
        let ab1 = r1b.bvar(1);
        let ab2 = r1b.bvar(2);
        r1b.ind(n_ba, 64, 0, 0, &[n_bamk], true, &[]);
        r1b.ctor(n_bamk, ty_ba_mk, n_ba, 0, 0, 1, &[]);
        let ba_mot = r1b.pi(29, e_ba, 0);
        let ba_mk_ab0 = r1b.app(e_bamk, ab0);
        let ba_m0_ret = r1b.app(ab1, ba_mk_ab0);
        let ba_m0 = r1b.pi(5, ba_hide, ba_m0_ret);
        let ba_fin = r1b.app(ab2, ab0);
        let ba_rt0 = r1b.pi(29, e_ba, ba_fin);
        let ba_rt1 = r1b.pi(5, ba_m0, ba_rt0);
        let ba_rt = r1b.pi(28, ba_mot, ba_rt1);
        let ba_rhs_b = r1b.app(ab1, ab0);
        let ba_rhs_1 = r1b.lam(5, ba_hide, ba_rhs_b);
        let ba_rhs_2 = r1b.lam(5, ba_m0, ba_rhs_1);
        let ba_rhs = r1b.lam(28, ba_mot, ba_rhs_2);
        let ba_rr = r1b.rr(n_bamk, 1, ba_rhs);
        r1b.rec(n_barec, ba_rt, n_ba, 0, 0, 1, &[ba_rr], &[1]);
        let lit0b = r1b.lit_nat(0);
        let eq1b = r1b.cnst(20, &[5]);
        let rfl1b = r1b.cnst(26, &[5]);
        let dty_b = r1b.apps(eq1b, &[65, lit0b, lit0b]);
        let dpf_b = r1b.apps(rfl1b, &[65, lit0b]);
        r1b.thm(n_bathm, dty_b, dpf_b);
        let ba_file = LeanExportFile::parse(&r1b.finish()).expect("parse BadAlias");
        assert!(
            compile_custom_inductive_and_theorem(&base_env, &ba_file, "BadAlias", "BadAlias.rec", &[1], "thm_ba_dummy", None)
                .is_err(),
            "exporter must reject `Hide BadAlias -> BadAlias`!"
        );
        let forged_ba = compile_custom_inductive_unchecked(
            &base_env, &ba_file, "BadAlias", "BadAlias.rec", &[1], "thm_ba_dummy", None,
        )
        .expect("build unchecked forged BadAlias");
        let (exec_ba, _) = forged_ba.witness.execute_on(prog, &base_env.holo).expect("run forged BadAlias");
        assert_eq!(
            exec_ba.statement.outcome,
            SemOutcome::Trap,
            "in-circuit R_18 MUST trap on forged `Hide BadAlias -> BadAlias`!"
        );

        // --- REFUTER #2: `PropBool : Prop | tt | ff` large elimination into `Type` (`true = false` exploit!) ---
        let mut r2 = ExportSnippetBuilder::new_at(&base_prefix, 20_000);
        let n_pb = r2.ns(0, "PropBool");
        let n_tt = r2.ns(n_pb, "tt");
        let n_ff = r2.ns(n_pb, "ff");
        let n_pbrec = r2.ns(n_pb, "rec");
        let n_pbthm = r2.ns(0, "thm_pb_dummy");
        let e_pb = r2.cnst(n_pb, &[]);
        let e_tt = r2.cnst(n_tt, &[]);
        let e_ff = r2.cnst(n_ff, &[]);
        let pb0 = r2.bvar(0);
        let pb1 = r2.bvar(1);
        let pb3 = r2.bvar(3);
        r2.ind(n_pb, 29, 0, 0, &[n_tt, n_ff], false, &[]);
        r2.ctor(n_tt, e_pb, n_pb, 0, 0, 0, &[]);
        r2.ctor(n_ff, e_pb, n_pb, 1, 0, 0, &[]);
        let pb_mot = r2.pi(29, e_pb, 0);
        let pb_m0 = r2.app(pb0, e_tt);
        let pb_m1 = r2.app(pb1, e_ff);
        let pb_fin = r2.app(pb3, pb0);
        let pb_rt0 = r2.pi(29, e_pb, pb_fin);
        let pb_rt1 = r2.pi(5, pb_m1, pb_rt0);
        let pb_rt2 = r2.pi(5, pb_m0, pb_rt1);
        let pb_rt = r2.pi(28, pb_mot, pb_rt2);
        let pb_r0_1 = r2.lam(5, pb_m1, pb1);
        let pb_r0_2 = r2.lam(5, pb_m0, pb_r0_1);
        let pb_r0 = r2.lam(28, pb_mot, pb_r0_2);
        let pb_r1_1 = r2.lam(5, pb_m1, pb0);
        let pb_r1_2 = r2.lam(5, pb_m0, pb_r1_1);
        let pb_r1 = r2.lam(28, pb_mot, pb_r1_2);
        let pb_rr0 = r2.rr(n_tt, 0, pb_r0);
        let pb_rr1 = r2.rr(n_ff, 0, pb_r1);
        r2.rec(n_pbrec, pb_rt, n_pb, 0, 0, 2, &[pb_rr0, pb_rr1], &[1]);
        let lit0p = r2.lit_nat(0);
        let eq1p = r2.cnst(20, &[5]);
        let rfl1p = r2.cnst(26, &[5]);
        let dty_p = r2.apps(eq1p, &[65, lit0p, lit0p]);
        let dpf_p = r2.apps(rfl1p, &[65, lit0p]);
        r2.thm(n_pbthm, dty_p, dpf_p);
        let pb_file = LeanExportFile::parse(&r2.finish()).expect("parse PropBool");
        assert!(
            compile_custom_inductive_and_theorem(&base_env, &pb_file, "PropBool", "PropBool.rec", &[1], "thm_pb_dummy", None)
                .is_err(),
            "exporter must reject 2-ctor Prop large elimination `PropBool.rec.{{1}}`!"
        );
        let mut forged_pb = compile_custom_inductive_unchecked(
            &base_env, &pb_file, "PropBool", "PropBool.rec", &[1], "thm_pb_dummy", None,
        )
        .expect("build unchecked forged PropBool");
        // Both honest `small_only = true` (traps in R_21) AND lying `small_only = false` (traps in R_23) MUST trap!
        for lie_small_only in [true, false] {
            forged_pb.witness.small_only = lie_small_only;
            let (exec_pb, _) = forged_pb.witness.execute_on(prog, &base_env.holo).expect("run forged PropBool");
            assert_eq!(
                exec_pb.statement.outcome,
                SemOutcome::Trap,
                "in-circuit R_21/R_23 MUST trap on forged `PropBool.rec.{{1}}` (small_only={lie_small_only})!"
            );
        }

        // --- REFUTER #3: Universe-bump smuggling `inductive BadUniv : Type 0 | mk : Type 1 -> BadUniv` ---
        let mut r3 = ExportSnippetBuilder::new_at(&base_prefix, 20_000);
        let n_bu = r3.ns(0, "BadUniv");
        let n_bumk = r3.ns(n_bu, "mk");
        let n_burec = r3.ns(n_bu, "rec");
        let n_buthm = r3.ns(0, "thm_bu_dummy");
        let u2 = r3.u_succ(5); // level 2 (`Type 1` = `Sort 2`)
        let e_type1 = r3.sort(u2);
        let e_bu = r3.cnst(n_bu, &[]);
        let e_bumk = r3.cnst(n_bumk, &[]);
        let ub0 = r3.bvar(0);
        let ub1 = r3.bvar(1);
        let ub2 = r3.bvar(2);
        let ty_bu_mk = r3.pi(5, e_type1, e_bu);
        r3.ind(n_bu, 64, 0, 0, &[n_bumk], false, &[]);
        r3.ctor(n_bumk, ty_bu_mk, n_bu, 0, 0, 1, &[]);
        let bu_mot = r3.pi(29, e_bu, 0);
        let bu_mk_ub0 = r3.app(e_bumk, ub0);
        let bu_m0_ret = r3.app(ub1, bu_mk_ub0);
        let bu_m0 = r3.pi(5, e_type1, bu_m0_ret);
        let bu_fin = r3.app(ub2, ub0);
        let bu_rt0 = r3.pi(29, e_bu, bu_fin);
        let bu_rt1 = r3.pi(5, bu_m0, bu_rt0);
        let bu_rt = r3.pi(28, bu_mot, bu_rt1);
        let bu_rhs_b = r3.app(ub1, ub0);
        let bu_rhs_1 = r3.lam(5, e_type1, bu_rhs_b);
        let bu_rhs_2 = r3.lam(5, bu_m0, bu_rhs_1);
        let bu_rhs = r3.lam(28, bu_mot, bu_rhs_2);
        let bu_rr = r3.rr(n_bumk, 1, bu_rhs);
        r3.rec(n_burec, bu_rt, n_bu, 0, 0, 1, &[bu_rr], &[1]);
        let lit0u = r3.lit_nat(0);
        let eq1u = r3.cnst(20, &[5]);
        let rfl1u = r3.cnst(26, &[5]);
        let dty_u = r3.apps(eq1u, &[65, lit0u, lit0u]);
        let dpf_u = r3.apps(rfl1u, &[65, lit0u]);
        r3.thm(n_buthm, dty_u, dpf_u);
        let bu_file = LeanExportFile::parse(&r3.finish()).expect("parse BadUniv");
        assert!(
            compile_custom_inductive_and_theorem(&base_env, &bu_file, "BadUniv", "BadUniv.rec", &[1], "thm_bu_dummy", None)
                .is_err(),
            "exporter must reject universe-bump smuggling (`Type 1` inside `Type 0`)!"
        );
        let forged_bu = compile_custom_inductive_unchecked(
            &base_env, &bu_file, "BadUniv", "BadUniv.rec", &[1], "thm_bu_dummy", None,
        )
        .expect("build unchecked forged BadUniv");
        let (exec_bu, _) = forged_bu.witness.execute_on(prog, &base_env.holo).expect("run forged BadUniv");
        assert_eq!(
            exec_bu.statement.outcome,
            SemOutcome::Trap,
            "in-circuit R_19 SWAR check MUST trap on `Type 1` field inside `Type 0` inductive!"
        );

        // --- REFUTER #4: Tampered valid witness (const-ID shadowing, forged iota RHS, smuggled axiom leaf) ---
        let mut r4 = ExportSnippetBuilder::new_at(&base_prefix, 20_000);
        let n_ok = r4.ns(0, "GoodPair");
        let n_omk = r4.ns(n_ok, "mk");
        let n_orec = r4.ns(n_ok, "rec");
        let n_othm = r4.ns(0, "thm_ok_dummy");
        let e_ok = r4.cnst(n_ok, &[]);
        let e_omk = r4.cnst(n_omk, &[]);
        let ob0 = r4.bvar(0);
        let ob1 = r4.bvar(1);
        let ob2 = r4.bvar(2);
        let ty_omk = r4.pi(5, 65, e_ok);
        r4.ind(n_ok, 64, 0, 0, &[n_omk], false, &[]);
        r4.ctor(n_omk, ty_omk, n_ok, 0, 0, 1, &[]);
        let o_mot = r4.pi(29, e_ok, 0);
        let o_mk_0 = r4.app(e_omk, ob0);
        let o_m0_r = r4.app(ob1, o_mk_0);
        let o_m0 = r4.pi(5, 65, o_m0_r);
        let o_fin = r4.app(ob2, ob0);
        let o_rt0 = r4.pi(29, e_ok, o_fin);
        let o_rt1 = r4.pi(5, o_m0, o_rt0);
        let o_rt = r4.pi(28, o_mot, o_rt1);
        let o_rhs_b = r4.app(ob1, ob0);
        let o_rhs_1 = r4.lam(5, 65, o_rhs_b);
        let o_rhs_2 = r4.lam(5, o_m0, o_rhs_1);
        let o_rhs = r4.lam(28, o_mot, o_rhs_2);
        let o_rr = r4.rr(n_omk, 1, o_rhs);
        r4.rec(n_orec, o_rt, n_ok, 0, 0, 1, &[o_rr], &[1]);
        let l0 = r4.lit_nat(0);
        let e1 = r4.cnst(20, &[5]);
        let rf1 = r4.cnst(26, &[5]);
        let ok_ty = r4.apps(e1, &[65, l0, l0]);
        let ok_pf = r4.apps(rf1, &[65, l0]);
        r4.thm(n_othm, ok_ty, ok_pf);
        let ok_file = LeanExportFile::parse(&r4.finish()).expect("parse GoodPair");
        let good = compile_custom_inductive_and_theorem(
            &base_env, &ok_file, "GoodPair", "GoodPair.rec", &[1], "thm_ok_dummy", None,
        )
        .expect("compile GoodPair");
        good.witness.execute(&base_env.holo).expect("honest GoodPair passes");

        // 4a. Constant-ID shadowing (`ind_id = 31 < CUSTOM_IND_CONST_ID_BASE`) traps in R_23!
        let mut w_shadow = good.witness.clone();
        w_shadow.ind_id = 31;
        let (ex_s, _) = w_shadow.execute_on(prog, &base_env.holo).expect("run shadow");
        assert_eq!(ex_s.statement.outcome, SemOutcome::Trap, "R_23 must trap on ind_id < 2^48!");

        // 4b. Smuggled extra axiom leaf appended to `delta_entries` traps in R_23!
        let mut w_smuggle = good.witness.clone();
        w_smuggle.delta_entries.push(ZoleanEnvEntry::DeclTyping {
            const_id: 999_999,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: [7; 4],
        });
        let (ex_ax, _) = w_smuggle.execute_on(prog, &base_env.holo).expect("run smuggle");
        assert_eq!(ex_ax.statement.outcome, SemOutcome::Trap, "R_23 must trap on smuggled axiom leaf!");

        // 4c. Forged `ι`-reduction RHS (`rhs_exprs[0]` swapped to `ind_type_expr`) traps in R_20!
        let mut w_iota = good.witness.clone();
        w_iota.rec_insts[0].rhs_exprs[0] = w_iota.ind_type_expr;
        let (ex_io, _) = w_iota.execute_on(prog, &base_env.holo).expect("run forged iota");
        assert_eq!(ex_io.statement.outcome, SemOutcome::Trap, "R_20 must trap on forged iota RHS!");
    }

    /// A later declaration of a name would replace the value that earlier theorems were checked against.
    #[test]
    fn an_export_declares_each_name_once() {
        let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let c = b.ns(0, "twice");
        let (zero, one) = (b.lit_nat(0), b.lit_nat(1));
        b.defn(c, 65, zero, &[]);
        let once = b.buf.clone();
        assert!(LeanExportFile::parse(&once).is_ok());
        // The same name under another number.
        let again = b.ns(0, "twice");
        b.defn(again, 65, one, &[]);
        assert!(matches!(LeanExportFile::parse(&b.finish()), Err(ZoleanError::InvalidWitness(e)) if e.contains("twice")));
    }

    #[test]
    fn zolean_seal_higher_order_recursive_field_rejected_early() {
        // `inductive HOTree : Type | leaf : HOTree | node : (Nat -> HOTree) -> HOTree`
        // Strictly positive, but higher-order (`n_ys = 1 != 0`), so compiler MUST reject early
        // (matching `R_20`'s first-order `n_ys == 0` guard) rather than building a trapping witness!
        let base_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse base");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&base_file).expect("base env");
        let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_ho = b.ns(0, "HOTree");
        let n_leaf = b.ns(n_ho, "leaf");
        let n_node = b.ns(n_ho, "node");
        let n_rec = b.ns(n_ho, "rec");
        let n_thm = b.ns(0, "thm_ho_dummy");
        let e_ho = b.cnst(n_ho, &[]);
        let e_leaf = b.cnst(n_leaf, &[]);
        let e_node = b.cnst(n_node, &[]);
        let nat_to_ho = b.pi(5, 65, e_ho);
        let ty_node = b.pi(5, nat_to_ho, e_ho);
        b.ind(n_ho, 64, 0, 0, &[n_leaf, n_node], true, &[]);
        b.ctor(n_leaf, e_ho, n_ho, 0, 0, 0, &[]);
        b.ctor(n_node, ty_node, n_ho, 1, 0, 1, &[]);
        let b0 = b.bvar(0);
        let b1 = b.bvar(1);
        let b3 = b.bvar(3);
        let mot = b.pi(29, e_ho, 0);
        let m0 = b.app(b0, e_leaf);
        let ih_dom = b.app(b1, b0);
        let ih_ret = b.app(b3, ih_dom);
        let ih_ty = b.pi(5, 65, ih_ret);
        let node_b1 = b.app(e_node, b1);
        let m1_ret = b.app(b3, node_b1);
        let m1_inner = b.pi(5, ih_ty, m1_ret);
        let m1 = b.pi(5, nat_to_ho, m1_inner);
        let fin = b.app(b3, b0);
        let rt0 = b.pi(29, e_ho, fin);
        let rt1 = b.pi(5, m1, rt0);
        let rt2 = b.pi(5, m0, rt1);
        let rt = b.pi(28, mot, rt2);
        let r0_1 = b.lam(5, m1, b1);
        let r0_2 = b.lam(5, m0, r0_1);
        let r0 = b.lam(28, mot, r0_2);
        let r1_0 = b.lam(5, nat_to_ho, b0);
        let r1_1 = b.lam(5, m1, r1_0);
        let r1_2 = b.lam(5, m0, r1_1);
        let r1 = b.lam(28, mot, r1_2);
        let rr0 = b.rr(n_leaf, 0, r0);
        let rr1 = b.rr(n_node, 1, r1);
        b.rec(n_rec, rt, n_ho, 0, 0, 2, &[rr0, rr1], &[1]);
        let lit0 = b.lit_nat(0);
        let eq1 = b.cnst(20, &[5]);
        let rfl1 = b.cnst(26, &[5]);
        let ty = b.apps(eq1, &[65, lit0, lit0]);
        let pf = b.apps(rfl1, &[65, lit0]);
        b.thm(n_thm, ty, pf);

        let file = LeanExportFile::parse(&b.finish()).expect("parse HOTree");
        let err = compile_custom_inductive_and_theorem(&base_env, &file, "HOTree", "HOTree.rec", &[1], "thm_ho_dummy", None)
            .expect_err("higher-order recursive field (n_ys = 1) must be rejected early");
        assert!(
            format!("{err:?}").contains("higher-order"),
            "expected explicit higher-order rejection message, got: {err:?}"
        );
    }

    #[test]
    fn zolean_seal_universe_polymorphic_custom_inductive_nonzero_level_e2e() {
        // Universe-polymorphic `inductive PolyBox.{u} : Sort (u + 1) | mk : PolyBox.{u}`
        // instantiated at NONZERO concrete universe `u = 1` (`PolyBox.{1} : Type 1`) with
        // motive universe `2` (`PolyBox.rec.{2, 1}`), proving `PolyBox.rec.{2, 1} (fun _ => Nat) 7 PolyBox.mk.{1} = 7`!
        let base_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse base");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&base_file).expect("base env");
        let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_u = b.ns(0, "u_poly");
        let n_m = b.ns(0, "m_poly");
        let up_u = b.u_param(n_u);
        let up_m = b.u_param(n_m);
        let up_u_p1 = b.u_succ(up_u);
        let sort_u_p1 = b.sort(up_u_p1);
        let sort_m = b.sort(up_m);

        let n_pb = b.ns(0, "PolyBox");
        let n_mk = b.ns(n_pb, "mk");
        let n_rec = b.ns(n_pb, "rec");
        let n_thm = b.ns(0, "thm_polybox_u1");
        let e_pb_u = b.cnst(n_pb, &[up_u]);
        let e_mk_u = b.cnst(n_mk, &[up_u]);
        b.ind(n_pb, sort_u_p1, 0, 0, &[n_mk], false, &[n_u]);
        b.ctor(n_mk, e_pb_u, n_pb, 0, 0, 0, &[n_u]);

        // `PolyBox.rec.{m, u} : (motive : PolyBox.{u} -> Sort m) -> motive PolyBox.mk.{u} -> (t : PolyBox.{u}) -> motive t`
        let b0 = b.bvar(0);
        let b2 = b.bvar(2);
        let mot_ty = b.pi(29, e_pb_u, sort_m);
        let m0_ty = b.app(b0, e_mk_u);
        let fin = b.app(b2, b0);
        let rt0 = b.pi(29, e_pb_u, fin);
        let rt1 = b.pi(5, m0_ty, rt0);
        let rt = b.pi(28, mot_ty, rt1);
        let rhs0_1 = b.lam(5, m0_ty, b0);
        let rhs0 = b.lam(28, mot_ty, rhs0_1);
        let rr0 = b.rr(n_mk, 0, rhs0);
        b.rec(n_rec, rt, n_pb, 0, 0, 1, &[rr0], &[n_m, n_u]);

        // Theorem at closed level `u = 1` (`u1 = 5`): `PolyBox.rec.{1, 1} (fun _ => Nat) 7 PolyBox.mk.{1} = 7`.
        let u1 = 5u32;
        let e_pb_1 = b.cnst(n_pb, &[u1]);
        let e_mk_1 = b.cnst(n_mk, &[u1]);
        let e_rec_1_1 = b.cnst(n_rec, &[u1, u1]);
        let lit7 = b.lit_nat(7);
        let mot_nat = b.lam(29, e_pb_1, 65);
        let lhs = b.apps(e_rec_1_1, &[mot_nat, lit7, e_mk_1]);
        let eq1 = b.cnst(20, &[u1]);
        let rfl1 = b.cnst(26, &[u1]);
        let thm_ty = b.apps(eq1, &[65, lhs, lit7]);
        let thm_pf = b.apps(rfl1, &[65, lit7]);
        b.thm(n_thm, thm_ty, thm_pf);

        let file = LeanExportFile::parse(&b.finish()).expect("parse PolyBox");
        let compiled = compile_custom_inductive_and_theorem_with_levels(
            &base_env,
            &file,
            "PolyBox",
            &[1],
            "PolyBox.rec",
            &[1],
            "thm_polybox_u1",
            &[],
            None,
        )
        .expect("compile universe-polymorphic PolyBox.{1} at nonzero concrete universe");
        compiled
            .witness
            .execute(&base_env.holo)
            .expect("R_23 must accept universe-polymorphic PolyBox.{1} at nonzero level u = 1");
    }

    #[test]
    fn zolean_seal_noncanonical_const_universe_list_typing_and_r8_r16() {
        // Construct a theorem using `@Eq.{max 1 0} Nat 5 5` (non-canonical closed universe list
        // `[max 1 0]` equivalent to `[1]`!). `infer_type` MUST emit `CiteEnvCanon` with `a_expr`
        // equal to the ORIGINAL non-canonical `Const` node, and `zklean_semvm.sembook` (`R_8` +
        // `R_16`) MUST verify it cleanly!
        let base_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse base");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&base_file).expect("base env");
        let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_thm = b.ns(0, "thm_noncanon_ulst");
        let u_max_1_0 = b.u_max(5, 0); // `max 1 0` (non-canonical closed equivalent of `1`!)
        let eq_nc = b.cnst(20, &[u_max_1_0]);
        let rfl_nc = b.cnst(26, &[u_max_1_0]);
        let lit5 = b.lit_nat(5);
        let ty = b.apps(eq_nc, &[65, lit5, lit5]);
        let pf = b.apps(rfl_nc, &[65, lit5]);
        b.thm(n_thm, ty, pf);

        let file = LeanExportFile::parse(&b.finish()).expect("parse noncanon");
        let compiled = ZoleanDerivationCompiler::compile_theorem(&base_env, &file, "thm_noncanon_ulst")
            .expect("compile theorem with non-canonical Const level list [max 1 0]");
        assert!(
            compiled
                .witness
                .facts
                .iter()
                .any(|f| matches!(f.rule, crate::zolean::ZoleanFactRule::CiteEnvCanon { .. })),
            "compiler must emit CiteEnvCanon for non-canonical closed Const level list"
        );
        compiled
            .witness
            .execute(&base_env.holo)
            .expect("R_8 CiteEnvCanon + R_16 must verify theorem with Const c [max 1 0]");
    }

    #[test]
    fn zolean_seal_export_level_and_expr_cycle_guards_return_err() {
        // 1. Self-referential level cycle `999 #US 999` MUST return `Err`, never stack-overflow!
        let cyc_lvl_txt = format!(
            "{REAL_LEAN4_CORPUS}\n9000 #NS 0 cyc_lvl_thm\n9000 #US 9000\n9000 #ES 9000\n#THM 9000 9000 9000\n"
        );
        let cyc_lvl_file = LeanExportFile::parse(&cyc_lvl_txt).expect("parse cyc lvl");
        assert!(
            HolographicExportEnv::from_trusted_lean_export(&cyc_lvl_file).is_err(),
            "cyclic #US level graph must fail with Err, never stack-overflow"
        );

        // 2. Mutual expression cycle `9001 #EA 9002 9002`, `9002 #EA 9001 9001` MUST return `Err`!
        let cyc_expr_txt = format!(
            "{REAL_LEAN4_CORPUS}\n9001 #NS 0 cyc_expr_thm\n9001 #EA 9002 9002\n9002 #EA 9001 9001\n#THM 9001 9001 9001\n"
        );
        let cyc_expr_file = LeanExportFile::parse(&cyc_expr_txt).expect("parse cyc expr");
        assert!(
            HolographicExportEnv::from_trusted_lean_export(&cyc_expr_file).is_err(),
            "cyclic #EA expr graph must fail with Err, never stack-overflow"
        );
    }

    fn cap_unit(name: &str) -> LeanExportFile {
        let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_u = b.ns(0, name);
        let n_mk = b.ns(n_u, "mk");
        let n_rec = b.ns(n_u, "rec");
        let n_thm = b.ns(0, "thm_cap");
        let e_u = b.cnst(n_u, &[]);
        let e_mk = b.cnst(n_mk, &[]);
        b.ind(n_u, 64, 0, 0, &[n_mk], false, &[]);
        b.ctor(n_mk, e_u, n_u, 0, 0, 0, &[]);
        let b0 = b.bvar(0);
        let b2 = b.bvar(2);
        let mot = b.pi(29, e_u, 0);
        let m0 = b.app(b0, e_mk);
        let fin = b.app(b2, b0);
        let rt0 = b.pi(29, e_u, fin);
        let rt1 = b.pi(5, m0, rt0);
        let rt = b.pi(28, mot, rt1);
        let rhs0_1 = b.lam(5, m0, b0);
        let rhs0 = b.lam(28, mot, rhs0_1);
        let rr0 = b.rr(n_mk, 0, rhs0);
        b.rec(n_rec, rt, n_u, 0, 0, 1, &[rr0], &[1]);
        let lit0 = b.lit_nat(0);
        let eq1 = b.cnst(20, &[5]);
        let rfl1 = b.cnst(26, &[5]);
        let cap_ty = b.apps(eq1, &[65, lit0, lit0]);
        let cap_pf = b.apps(rfl1, &[65, lit0]);
        b.thm(n_thm, cap_ty, cap_pf);
        LeanExportFile::parse(&b.finish()).expect("parse CapUnit")
    }

    #[test]
    fn custom_inductive_cannot_shadow_a_base_constant() {
        // Distinct export files: the parser sees each name exactly once.
        let file = cap_unit("CapUnit");
        let compile = |base: &HolographicExportEnv| {
            compile_custom_inductive_and_theorem(base, &file, "CapUnit", "CapUnit.rec", &[1], "thm_cap", None)
        };
        for name in ["CapUnit", "CapUnit.rec", "CapUnit.mk"] {
            let mut b = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
            let parent = b.ns(0, "CapUnit");
            let id = name.split_once('.').map_or(parent, |(_, field)| b.ns(parent, field));
            let zero = b.lit_nat(0);
            b.defn(id, 65, zero, &[]);
            let base = HolographicExportEnv::from_trusted_lean_export(&LeanExportFile::parse(&b.finish()).unwrap()).unwrap();
            let existing = base.const_id(name).unwrap();
            assert_eq!(compile(&base).unwrap_err(), ZoleanError::InvalidWitness(format!(
                "custom declaration '{name}' shadows base constant {existing}"
            )));
        }

        let base_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).unwrap();
        let mut base = HolographicExportEnv::from_trusted_lean_export(&base_file).unwrap();
        // An interface can name an ID for which no declaration was lowered.
        let reserved = base.next_custom_const_id();
        base.const_id_to_name.insert(reserved, "Reserved".into());
        base.name_to_const_id.insert("Reserved".into(), reserved);
        let good = compile(&base).unwrap();
        assert_eq!(good.ind_id, reserved + 1);
        assert_eq!(good.ext_env.const_name(reserved), Some("Reserved"));
        assert!(compile(&good.ext_env).is_err());
        base.const_id_to_name.insert(u64::MAX - 1, "Last".into());
        assert!(matches!(compile(&base), Err(ZoleanError::InvalidWitness(s)) if s.contains("ID space exhausted")));
    }

    #[test]
    fn sixteen_custom_inductives_share_their_holographic_prefixes() {
        let file = LeanExportFile::parse(REAL_LEAN4_CORPUS).unwrap();
        let base = HolographicExportEnv::from_trusted_lean_export(&file).unwrap();
        let count = base.holo.entries.len();
        let mut chain = vec![base];
        for i in 1..=16 {
            let prev = chain.last().unwrap();
            let name = format!("CapUnit{i}");
            let next = compile_custom_inductive_and_theorem(
                prev, &cap_unit(&name), &name, &format!("{name}.rec"), &[1], "thm_cap", None,
            ).unwrap();
            assert_eq!(next.base_env_root, prev.env_root());
            let env = &next.ext_env.holo;
            assert_eq!(env.entries.len(), (1usize << prev.holo.depth()) + 4);
            assert_eq!(env.entries.stored().count(), count + 4 * i);
            assert!(std::ptr::eq(&env.entries[0], &chain[0].holo.entries[0]));
            assert_eq!(next.witness.execute(&prev.holo).unwrap().1, next.goal_expr_hash);
            chain.push(next.ext_env);
        }
    }

    #[test]
    fn zolean_seal_custom_inductive_wire_capacity_bounds_rejected_early() {
        let base_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse base");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&base_file).expect("base env");
        let file = cap_unit("CapUnit");

        // 4 motive levels (boundary max) succeeds; 5 motive levels (> 4) is rejected early!
        compile_custom_inductive_and_theorem(&base_env, &file, "CapUnit", "CapUnit.rec", &[0, 1, 2, 3], "thm_cap", None)
            .expect("4 motive levels is at the exact R_23 capacity limit");
        let err5 = compile_custom_inductive_and_theorem(
            &base_env, &file, "CapUnit", "CapUnit.rec", &[0, 1, 2, 3, 4], "thm_cap", None,
        )
        .expect_err("5 motive levels (> 4) must be rejected early");
        assert!(format!("{err5:?}").contains("at most 4"), "unexpected error: {err5:?}");

        // 256 constructors (`> u8::MAX`) is rejected early by `compile_custom_inductive_and_theorem`!
        let mut b256 = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_big = b256.ns(0, "Big256");
        let n_brec = b256.ns(n_big, "rec");
        let n_bthm = b256.ns(0, "thm_big256");
        let e_big = b256.cnst(n_big, &[]);
        let mut ctor_ids = Vec::with_capacity(256);
        for i in 0..256u16 {
            let nc = b256.ns(n_big, &format!("c{i}"));
            ctor_ids.push(nc);
        }
        b256.ind(n_big, 64, 0, 0, &ctor_ids, false, &[]);
        for (i, &nc) in ctor_ids.iter().enumerate() {
            b256.ctor(nc, e_big, n_big, i as u16, 0, 0, &[]);
        }
        b256.rec(n_brec, e_big, n_big, 0, 0, 256, &[], &[1]);
        let l0 = b256.lit_nat(0);
        let eq1b = b256.cnst(20, &[5]);
        let rfl1b = b256.cnst(26, &[5]);
        let big_ty = b256.apps(eq1b, &[65, l0, l0]);
        let big_pf = b256.apps(rfl1b, &[65, l0]);
        b256.thm(n_bthm, big_ty, big_pf);
        let f256 = LeanExportFile::parse(&b256.finish()).expect("parse Big256");
        assert!(
            compile_custom_inductive_and_theorem(&base_env, &f256, "Big256", "Big256.rec", &[1], "thm_big256", None)
                .is_err(),
            "256 constructors (> u8::MAX) must be rejected early without u8 truncation"
        );
    }

    #[test]
    fn zolean_seal_two_block_chained_custom_inductive_composition_e2e() {
        use dsig_binfield::{BinTarget, BinZkProfile};

        // End-to-end 2-block custom-inductive composition:
        //   Block A: `inductive BlockA : Type | mkA : Nat -> BlockA`
        //   Block B: `inductive BlockB : Type | mkB : BlockA -> BlockB` (references Block A!)
        //   Theorem B: `BlockB.rec (fun _ => Nat) (fun a => BlockA.rec (fun _ => Nat) (fun n => n) a) (BlockB.mkB (BlockA.mkA 42)) = 42`
        // Verifies:
        //   1. Block A compiles against `base_env`, executes on `R_23`, and returns `compiled_a.ext_env`;
        //   2. Block B compiles against `&compiled_a.ext_env`, allocates strictly disjoint IDs
        //      (`compiled_b.ind_id > *compiled_a.ctor_ids.last().unwrap()`), executes on `R_23`
        //      (with `R_18` allowing `BlockA` `< compiled_b.ind_id`), AND verifies a real hiding ZK
        //      proof anchored directly on `compiled_a.ext_env_root`!
        let base_file = LeanExportFile::parse(REAL_LEAN4_CORPUS).expect("parse base");
        let base_env = HolographicExportEnv::from_trusted_lean_export(&base_file).expect("base env");

        // --- Block A ---
        let mut ba = ExportSnippetBuilder::new(REAL_LEAN4_CORPUS);
        let n_a = ba.ns(0, "BlockA");
        let n_mka = ba.ns(n_a, "mkA");
        let n_reca = ba.ns(n_a, "rec");
        let n_thma = ba.ns(0, "thm_block_a");
        let e_a = ba.cnst(n_a, &[]);
        let e_mka = ba.cnst(n_mka, &[]);
        let e_reca1 = ba.cnst(n_reca, &[5]);
        let b0 = ba.bvar(0);
        let b1 = ba.bvar(1);
        let b2 = ba.bvar(2);
        let ty_mka = ba.pi(5, 65, e_a);
        ba.ind(n_a, 64, 0, 0, &[n_mka], false, &[]);
        ba.ctor(n_mka, ty_mka, n_a, 0, 0, 1, &[]);
        let a_mot = ba.pi(29, e_a, 0);
        let a_mka_0 = ba.app(e_mka, b0);
        let a_m0_ret = ba.app(b1, a_mka_0);
        let a_m0 = ba.pi(5, 65, a_m0_ret);
        let a_fin = ba.app(b2, b0);
        let a_rt0 = ba.pi(29, e_a, a_fin);
        let a_rt1 = ba.pi(5, a_m0, a_rt0);
        let a_rt = ba.pi(28, a_mot, a_rt1);
        let a_rhs_b = ba.app(b1, b0);
        let a_rhs_1 = ba.lam(5, 65, a_rhs_b);
        let a_rhs_2 = ba.lam(5, a_m0, a_rhs_1);
        let a_rhs = ba.lam(28, a_mot, a_rhs_2);
        let a_rr = ba.rr(n_mka, 1, a_rhs);
        ba.rec(n_reca, a_rt, n_a, 0, 0, 1, &[a_rr], &[1]);
        let lit42 = ba.lit_nat(42);
        let a_mot_nat = ba.lam(29, e_a, 65);
        let a_id_nat = ba.lam(5, 65, b0);
        let mka_42 = ba.app(e_mka, lit42);
        let a_lhs = ba.apps(e_reca1, &[a_mot_nat, a_id_nat, mka_42]);
        let eq1 = ba.cnst(20, &[5]);
        let rfl1 = ba.cnst(26, &[5]);
        let a_ty = ba.apps(eq1, &[65, a_lhs, lit42]);
        let a_pf = ba.apps(rfl1, &[65, lit42]);
        ba.thm(n_thma, a_ty, a_pf);
        let prefix_with_a = ba.finish();
        let file_a = LeanExportFile::parse(&prefix_with_a).expect("parse BlockA");

        let compiled_a = compile_custom_inductive_and_theorem(
            &base_env,
            &file_a,
            "BlockA",
            "BlockA.rec",
            &[1],
            "thm_block_a",
            None,
        )
        .expect("compile BlockA");
        compiled_a
            .witness
            .execute(&base_env.holo)
            .expect("BlockA must pass R_23 against base_env");
        assert_eq!(compiled_a.ext_env.holo.env_root, compiled_a.ext_env_root);

        // --- Block B (references `BlockA` directly in `mkB : BlockA -> BlockB`!) ---
        let mut bb = ExportSnippetBuilder::new_at(&prefix_with_a, 30_000);
        let n_b = bb.ns(0, "BlockB");
        let n_mkb = bb.ns(n_b, "mkB");
        let n_recb = bb.ns(n_b, "rec");
        let n_thmb = bb.ns(0, "thm_block_b_uses_a");
        let e_b = bb.cnst(n_b, &[]);
        let e_mkb = bb.cnst(n_mkb, &[]);
        let e_recb1 = bb.cnst(n_recb, &[5]);
        let blk_b_bv0 = bb.bvar(0);
        let blk_b_bv1 = bb.bvar(1);
        let blk_b_bv2 = bb.bvar(2);
        let ty_mkb = bb.pi(5, e_a, e_b);
        bb.ind(n_b, 64, 0, 0, &[n_mkb], false, &[]);
        bb.ctor(n_mkb, ty_mkb, n_b, 0, 0, 1, &[]);
        let b_mot = bb.pi(29, e_b, 0);
        let b_mkb_0 = bb.app(e_mkb, blk_b_bv0);
        let b_m0_ret = bb.app(blk_b_bv1, b_mkb_0);
        let b_m0 = bb.pi(5, e_a, b_m0_ret);
        let b_fin = bb.app(blk_b_bv2, blk_b_bv0);
        let b_rt0 = bb.pi(29, e_b, b_fin);
        let b_rt1 = bb.pi(5, b_m0, b_rt0);
        let b_rt = bb.pi(28, b_mot, b_rt1);
        let b_rhs_b = bb.app(blk_b_bv1, blk_b_bv0);
        let b_rhs_1 = bb.lam(5, e_a, b_rhs_b);
        let b_rhs_2 = bb.lam(5, b_m0, b_rhs_1);
        let b_rhs = bb.lam(28, b_mot, b_rhs_2);
        let b_rr = bb.rr(n_mkb, 1, b_rhs);
        bb.rec(n_recb, b_rt, n_b, 0, 0, 1, &[b_rr], &[1]);

        let b_mot_nat = bb.lam(29, e_b, 65);
        let unwrap_body = bb.apps(e_reca1, &[a_mot_nat, a_id_nat, blk_b_bv0]);
        let unwrap_a = bb.lam(5, e_a, unwrap_body);
        let mka_42_b = bb.app(e_mka, lit42);
        let val_ab = bb.app(e_mkb, mka_42_b);
        let b_lhs = bb.apps(e_recb1, &[b_mot_nat, unwrap_a, val_ab]);
        let eq1b = bb.cnst(20, &[5]);
        let rfl1b = bb.cnst(26, &[5]);
        let b_ty = bb.apps(eq1b, &[65, b_lhs, lit42]);
        let b_pf = bb.apps(rfl1b, &[65, lit42]);
        bb.thm(n_thmb, b_ty, b_pf);
        let file_b = LeanExportFile::parse(&bb.finish()).expect("parse BlockB");

        let compiled_b = compile_custom_inductive_and_theorem(
            &compiled_a.ext_env,
            &file_b,
            "BlockB",
            "BlockB.rec",
            &[1],
            "thm_block_b_uses_a",
            None,
        )
        .expect("compile BlockB referencing BlockA on compiled_a.ext_env");
        assert!(
            compiled_b.ind_id > *compiled_a.ctor_ids.last().unwrap(),
            "BlockB IDs ({}) must be strictly above BlockA IDs ({:?})",
            compiled_b.ind_id,
            compiled_a.ctor_ids
        );
        compiled_b
            .witness
            .execute(&compiled_a.ext_env.holo)
            .expect("BlockB referencing BlockA MUST pass R_23 on compiled_a.ext_env!");

        // Full hiding ZK proof + closed verification of Block B chained onto Block A's `ext_env_root`!
        let cert_b = crate::zolean::ZoleanCert::prove_zklean_custom_inductive_zk(
            &compiled_a.ext_env.holo,
            &compiled_b.witness,
            BinZkProfile::Standard128,
            [0xB2u8; 32],
        )
        .expect("prove BlockB hiding ZK cert");
        cert_b
            .verify_with_declared_inductive(
                &compiled_a.ext_env_root,
                &cert_b.goal_expr_hash,
                BinZkProfile::Standard128,
                BinTarget::Qrom128,
            )
            .expect("BlockB hiding ZK cert must verify against BlockA's ext_env_root!");
        assert!(
            cert_b
                .verify_with_declared_inductive(
                    &base_env.holo.env_root,
                    &cert_b.goal_expr_hash,
                    BinZkProfile::Standard128,
                    BinTarget::Qrom128,
                )
                .is_err(),
            "BlockB cert must NOT verify against base_env without BlockA!"
        );
    }

    #[cfg(feature = "full")]
    #[test]
    fn zolean_cert_dag_sharded_compile_prove_verify_and_refusal_teeth() {
        use crate::vk_registry::check_certificate;
        use crate::zolean::ZoleanCertDag;

        let mut b = ExportSnippetBuilder::new_at(REAL_LEAN4_CORPUS, 10_000);
        let n_sink = b.ns(2, "thm_dag_sink");
        let e_l1 = b.cnst(150, &[]);
        let e_l2 = b.cnst(151, &[]);
        let e_app = b.app(e_l2, e_l1);
        b.thm(n_sink, 789, e_app);
        let file = LeanExportFile::parse(&b.finish()).expect("parse extended corpus");

        let env = HolographicExportEnv::from_trusted_lean_export_prefix(&file, Some("ZoleanCorpus.lemma1"))
            .expect("build ambient env_root_0");
        let salt1 = [0x1111_2222, 0x3333_4444, 0x5555_6666, 0x7777_8888];
        let salt2 = [0xAAAA_BBBB, 0xCCCC_DDDD, 0xEEEE_FFFF, 0x1234_5678];

        let s1 = ZoleanDerivationCompiler::compile_sharded_theorem(
            &env,
            &file,
            "ZoleanCorpus.lemma1",
            &[],
            Some(salt1),
            true,
        )
        .expect("compile shard lemma1");
        let s2 = ZoleanDerivationCompiler::compile_sharded_theorem(
            &env,
            &file,
            "ZoleanCorpus.lemma2",
            &[],
            Some(salt2),
            true,
        )
        .expect("compile shard lemma2");
        let sink = ZoleanDerivationCompiler::compile_sharded_theorem(
            &env,
            &file,
            "ZoleanCorpus.thm_dag_sink",
            &[("ZoleanCorpus.lemma1", salt1), ("ZoleanCorpus.lemma2", salt2)],
            None,
            true,
        )
        .expect("compile shard sink");
        // Sink uses 2 `BusImportHyp` + 2 `TyApp` (`ModusPonens` 0-OP fast path) instead of re-proving lemma1/lemma2!
        assert!(sink.witness.facts.len() < 64, "sink shard should be tiny, got {}", sink.witness.facts.len());

        let c1 = ZoleanCert::prove_zklean_zk_padded(&env.holo, &s1.witness, BinZkProfile::Standard128, seed(0xA1))
            .expect("prove padded shard 1");
        let c2 = ZoleanCert::prove_zklean_zk_padded(&env.holo, &s2.witness, BinZkProfile::Standard128, seed(0xA2))
            .expect("prove padded shard 2");
        let csink = ZoleanCert::prove_zklean_zk_padded(&env.holo, &sink.witness, BinZkProfile::Standard128, seed(0xA3))
            .expect("prove padded sink shard");

        let dag = ZoleanCertDag { shards: vec![c1.clone(), c2.clone(), csink.clone()] };
        let wire = dag.to_bytes();
        let dec = ZoleanCertDag::from_bytes(&wire).expect("decode ZOLDAG01");
        assert_eq!(dec.shards.len(), 3);
        dec.verify_closed(
            &env.holo.env_root,
            &sink.goal_expr_hash,
            true,
            BinZkProfile::Standard128,
            None,
        )
        .expect("valid 3-shard padded DAG must verify");

        // Receiver `vk_registry::check_certificate` accepts `ZOLDAG01` (and caches shard verifications).
        assert_eq!(
            check_certificate(&env.holo.env_root, &sink.goal_expr_hash, &wire, true, BinZkProfile::Standard128)
                .expect("check_certificate accepts padded ZOLDAG01"),
            true
        );

        // The receiver can hash each original frame for its cache without
        // encoding a second copy. Each slice must borrow the original wire.
        let parts = ZoleanCertDag::shard_bytes(&wire).unwrap();
        assert_eq!(parts.len(), dec.shards.len());
        for (bytes, cert) in parts.iter().zip(&dec.shards) {
            assert!(wire.as_ptr_range().contains(&bytes.as_ptr()));
            assert_eq!(*bytes, cert.to_bytes().as_slice());
        }
        let receive = |bytes: &[u8], goal: &BinDigest| {
            check_certificate(&env.holo.env_root, goal, bytes, true, BinZkProfile::Standard128)
        };
        assert!(receive(&wire, &s1.goal_expr_hash).unwrap_err().is_no_proof());

        // Trailing byte refused.
        let mut with_tail = wire.clone();
        with_tail.push(0x00);
        assert!(ZoleanCertDag::from_bytes(&with_tail).is_none());
        assert!(receive(&with_tail, &sink.goal_expr_hash).unwrap_err().is_no_certificate());

        // Missing parent shard refused.
        let missing_parent = ZoleanCertDag { shards: vec![c1.clone(), csink.clone()] };
        assert!(matches!(
            missing_parent.verify_closed(&env.holo.env_root, &sink.goal_expr_hash, true, BinZkProfile::Standard128, None),
            Err(ZoleanError::LinkMismatch(_))
        ));

        // Swapped order (consumer before producer) refused.
        let swapped = ZoleanCertDag { shards: vec![csink.clone(), c1.clone(), c2.clone()] };
        assert!(matches!(
            swapped.verify_closed(&env.holo.env_root, &sink.goal_expr_hash, true, BinZkProfile::Standard128, None),
            Err(ZoleanError::LinkMismatch(_))
        ));

        // Duplicate export shard refused.
        let dup = ZoleanCertDag { shards: vec![c1.clone(), c1.clone(), c2.clone(), csink.clone()] };
        assert!(matches!(
            dup.verify_closed(&env.holo.env_root, &sink.goal_expr_hash, true, BinZkProfile::Standard128, None),
            Err(ZoleanError::LinkMismatch(_))
        ));

        // Cached shards are still checked in the context of this DAG.
        for other in [&missing_parent, &swapped, &dup] {
            assert!(receive(&other.to_bytes(), &sink.goal_expr_hash).unwrap_err().is_no_proof());
        }

        // Wrong goal refused.
        assert!(matches!(
            dec.verify_closed(&env.holo.env_root, &s1.goal_expr_hash, true, BinZkProfile::Standard128, None),
            Err(ZoleanError::StatementMismatch(_))
        ));

        // Wrong env_root refused.
        let mut bad_root = env.holo.env_root;
        bad_root[0] ^= 0xFF;
        assert!(matches!(
            dec.verify_closed(&bad_root, &sink.goal_expr_hash, true, BinZkProfile::Standard128, None),
            Err(ZoleanError::StatementMismatch(_))
        ));

        // Unpadded shard refused when `padded == true` (and flagged as `is_no_certificate()`!).
        let c1_unpadded = ZoleanCert::prove_zklean_zk(&env.holo, &s1.witness, BinZkProfile::Standard128, seed(0xA4))
            .expect("prove unpadded shard 1");
        let unpadded_dag = ZoleanCertDag { shards: vec![c1_unpadded, c2.clone(), csink.clone()] };
        assert!(matches!(
            unpadded_dag.verify_closed(&env.holo.env_root, &sink.goal_expr_hash, true, BinZkProfile::Standard128, None),
            Err(ZoleanError::LinkMismatch(_))
        ));
        let err = check_certificate(
            &env.holo.env_root,
            &sink.goal_expr_hash,
            &unpadded_dag.to_bytes(),
            true,
            BinZkProfile::Standard128,
        )
        .unwrap_err();
        assert!(err.is_no_certificate(), "unpadded ZOLDAG01 must report is_no_certificate(): {err:?}");

        // Transparent BinPcs shard refused by `check_certificate` as `is_no_certificate()`.
        let c1_binpcs = ZoleanCert::prove_zklean_binpcs(&env.holo, &s1.witness, BinTarget::Qrom128, seed(0xA5))
            .expect("prove binpcs shard 1");
        let binpcs_dag = ZoleanCertDag { shards: vec![c1_binpcs, c2, csink] };
        let err = check_certificate(
            &env.holo.env_root,
            &sink.goal_expr_hash,
            &binpcs_dag.to_bytes(),
            true,
            BinZkProfile::Standard128,
        )
        .unwrap_err();
        assert!(err.is_no_certificate(), "transparent ZOLDAG01 must report is_no_certificate(): {err:?}");

        // `ProofCompiler::with_reflective_tactic_cut` replaces a matching closed sub-goal with 1-row `BusImportHyp`.
        let mut tactic_wit = s1.witness.clone();
        let goal_h256 = s1.witness.bus_ports[0].payload_words;
        tactic_wit.bus_ports = vec![ZoleanBusWitness {
            direction: BusPortDir::ImportHyp,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: goal_h256,
            salt: [0x99; 4],
        }];
        let (cut_wit, cut_stats) = ProofCompiler::new()
            .with_reflective_tactic_cut(goal_h256, 0)
            .compile(&env.holo, &tactic_wit)
            .expect("compile with reflective tactic cut");
        assert!(cut_stats.cert_cuts_applied >= 1);
        assert_eq!(cut_wit.facts.len(), 1, "reflective tactic cut collapses closed goal to 1 BusImportHyp row");
        cut_wit.execute(&env.holo).expect("reflective tactic cut witness executes Ok");
    }
}
