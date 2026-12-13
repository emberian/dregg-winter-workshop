//! Floor checkers for `MetaBushel` upgrades that verify hiding zero-knowledge `.zolean` proofs of
//! a Lean theorem ([`ZkLeanFloorChecker`], `zklean_semvm.sembook` + [`UpgradeFloorGate`]) or of a
//! HOL sequent ([`ZkHolFloorChecker`], universal rule-hiding `zkhol_semvm.sembook`) under
//! `ZkPcsMode::Uniform`.
//!
//! **A ZkLean floor** is an interface of public Lean declarations: the floor's reference
//! transition, `Refines`, `Live`, the step-code type `Code` and its interpreter `evalStep`, and
//! the statement former `FloorStatement code := Refines (evalStep code) ∧ Live (evalStep code)`
//! of `PanZk.ZkLean.UpgradeFloor` ("the code makes only transitions the floor allows, and every
//! live tab can still be closed and drawn on"). Its `ZLFACE` interface compiles into a single
//! 48-byte holographic [`HolographicEnv`] root (`env_root`), replacing per-statement unrolled
//! circuits and large public-input prefixes.
//!
//! **A statement** over the floor is a closed constructor term `code` whose goal is
//! `FloorStatement code`, identified by its deterministic **code commitment** ([`code_commitment`])
//! and canonical 48-byte `.zolean` goal digest (`goal_hash`). When the floor enables reflection
//! (`ZkLeanFloor::upgrade_gate`), proving runs `R_15: reflect_upgrade` enforcing `isCtorNF == 1`
//! and verification delegates directly to [`UpgradeFloorGate::verify_and_install`].
//!
//! **What binds the code to the proof.** Every method of a certified table names the circuit
//! digest [`code_circuit`]`(floor, code)`. The checker finds the statement whose code that is
//! and verifies the hiding `.zolean` proof (`ZkPcsMode::Uniform`) against that statement's
//! 48-byte `(env_root, goal_hash)` alone. A proof about other code (the floor's own reference
//! code, the regression, a statement of another floor) does not verify against it, and a table
//! naming code no admitted statement is about is refused.

use std::collections::{BTreeMap, BTreeSet};

use crate::bushel_host::{Digest50, FloorChecker, MethodEntry, digest50, table_digest};
use crate::floor_hol::HolGateStatement;
use crate::zkhol::Dag;
use crate::zklean::{ZkLeanError, ZkLeanTables, parse_zlpub};
use crate::zolean::{
    HolographicEnv, UPGRADE_ACT_IDS, UPGRADE_CODE_MK_ID, UPGRADE_FLOOR_HEAD_ID, UpgradeAct,
    UpgradeCode, UpgradeFloorGate, ZoleanCert, ZoleanDomain, ZoleanEntryMode, ZoleanError,
    ZoleanExprKind, ZoleanLevelKind, ZoleanProof, ZoleanWitness, attach_upgrade_reflection,
    upgrade_ctor_set, zkhol_semvm_program, zklean_semvm_program,
};
use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use dsig_realcrypto::sha256::sha256;

/// Context label for ZkLean floor certificates.
pub const ZKLEAN_FLOOR_CONTEXT: &[u8] = b"panzk-zklean/floor-v1";
/// Context label for zkHOL floor certificates.
pub const ZKHOL_FLOOR_CONTEXT: &[u8] = b"panzk-zkhol/floor-v1";

/// The digest of a lone ZkLean statement committed by its 48-byte `env_root` and `goal_hash`
/// under `zklean_semvm.sembook`.
pub fn zklean_floor_digest(env_root: &BinDigest, goal_hash: &BinDigest) -> Digest50 {
    digest50(
        b"bushel.floor.zklean",
        &[zklean_semvm_program().book_digest(), env_root, goal_hash],
    )
}

/// The digest of the ZkLean floor whose interface prefix is the `ZLFACE` text `face`.
pub fn zklean_face_digest(face: &str) -> Digest50 {
    digest50(b"bushel.floor.zklean.face", &[&sha256(face.as_bytes())])
}

/// The circuit digest every method of a table certified for `code` under `floor` names.
pub fn code_circuit(floor: &Digest50, code: &Digest50) -> Digest50 {
    digest50(b"bushel.floor.code", &[floor, code])
}

/// A closed constructor term: the code a statement is about.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CodeTerm {
    /// A constant (ZkLean id) at universe levels (their values).
    Const(u64, Vec<u64>),
    App(Box<CodeTerm>, Box<CodeTerm>),
}

impl CodeTerm {
    fn bytes(&self, out: &mut Vec<u8>) {
        match self {
            CodeTerm::Const(c, us) => {
                out.push(3);
                out.extend_from_slice(&c.to_le_bytes());
                out.push(us.len() as u8);
                for u in us {
                    out.extend_from_slice(&u.to_le_bytes());
                }
            }
            CodeTerm::App(f, a) => {
                out.push(4);
                f.bytes(out);
                a.bytes(out);
            }
        }
    }

    /// The head constant and the arguments of an application spine.
    pub fn spine(&self) -> (&CodeTerm, Vec<&CodeTerm>) {
        match self {
            CodeTerm::App(f, a) => {
                let (h, mut args) = f.spine();
                args.push(a);
                (h, args)
            }
            c => (c, Vec::new()),
        }
    }

    /// Decode a closed `UpgradeFloor.Code.mk a0 a1 a2 a3` constructor term into [`UpgradeCode`].
    pub fn to_upgrade_code(&self) -> Option<UpgradeCode> {
        let (head, args) = self.spine();
        if *head != CodeTerm::Const(UPGRADE_CODE_MK_ID, vec![]) || args.len() != 4 {
            return None;
        }
        let act = |t: &CodeTerm| -> Option<UpgradeAct> {
            let CodeTerm::Const(cid, us) = t else { return None };
            if !us.is_empty() {
                return None;
            }
            let idx = UPGRADE_ACT_IDS.iter().position(|&id| id == *cid)?;
            UpgradeAct::from_u8(idx as u8)
        };
        Some(UpgradeCode {
            on_settle: act(args[0])?,
            on_close: act(args[1])?,
            on_spend: act(args[2])?,
            on_expired: act(args[3])?,
        })
    }
}

/// The code commitment of a code term: a hash of its canonical bytes.
pub fn code_commitment(code: &CodeTerm) -> Digest50 {
    let mut b = Vec::new();
    code.bytes(&mut b);
    digest50(b"bushel.floor.zklean.code", &[&b])
}

/// Compute the canonical 48-byte `.zolean` goal digest for `App(Const(head, []), code)`.
pub fn floor_statement_goal_hash(
    head: u64,
    code: &CodeTerm,
    ctor_const_ids: &BTreeSet<u64>,
) -> Result<BinDigest, ZoleanError> {
    fn max_lvl(t: &CodeTerm) -> u64 {
        match t {
            CodeTerm::Const(_, us) => us.iter().copied().max().unwrap_or(0),
            CodeTerm::App(f, a) => max_lvl(f).max(max_lvl(a)),
        }
    }
    let max_v = max_lvl(code) as usize;
    let mut levels = Vec::with_capacity(max_v + 4);
    levels.push(ZoleanLevelKind::Zero);
    for i in 0..max_v {
        levels.push(ZoleanLevelKind::Succ(i as u32));
    }
    let nil_ulst = levels.len() as u32;
    levels.push(ZoleanLevelKind::ListNil);

    let mut exprs = Vec::new();
    let head_idx = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const {
        const_id: head,
        ulst: nil_ulst,
        is_ctor_nf: ctor_const_ids.contains(&head),
        ctor_env_idx: None,
    });

    fn lower(
        t: &CodeTerm,
        nil_ulst: u32,
        ctor_const_ids: &BTreeSet<u64>,
        levels: &mut Vec<ZoleanLevelKind>,
        exprs: &mut Vec<ZoleanExprKind>,
    ) -> u32 {
        match t {
            CodeTerm::Const(cid, us) => {
                let mut ulst = nil_ulst;
                for &u in us.iter().rev() {
                    let id = levels.len() as u32;
                    levels.push(ZoleanLevelKind::ListCons(u as u32, ulst));
                    ulst = id;
                }
                let idx = exprs.len() as u32;
                exprs.push(ZoleanExprKind::Const {
                    const_id: *cid,
                    ulst,
                    is_ctor_nf: us.is_empty() && ctor_const_ids.contains(cid),
                    ctor_env_idx: None,
                });
                idx
            }
            CodeTerm::App(f, a) => {
                let fi = lower(f, nil_ulst, ctor_const_ids, levels, exprs);
                let ai = lower(a, nil_ulst, ctor_const_ids, levels, exprs);
                let idx = exprs.len() as u32;
                exprs.push(ZoleanExprKind::App(fi, ai));
                idx
            }
        }
    }

    let code_idx = lower(code, nil_ulst, ctor_const_ids, &mut levels, &mut exprs);
    let goal_idx = exprs.len() as u32;
    exprs.push(ZoleanExprKind::App(head_idx, code_idx));

    let wit = ZoleanWitness {
        levels,
        exprs,
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: goal_idx,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    wit.compute_goal_hash()
}

/// The term of public expression entry `h` (`ew`: entries of `10` words, `lw`: level entries of
/// `4` words, the value at word `3`), when it is built from constants and applications only, each
/// child at a smaller handle.
fn decode_term(ew: &[u64], lw: &[u64], h: u64) -> Option<CodeTerm> {
    let r = ew.get((h as usize).checked_mul(10)?..)?.get(..10)?;
    let lvl = |l: u64| lw.get((l as usize).checked_mul(4)?.checked_add(3)?).copied();
    match r[0] {
        3 => {
            let us = match r[5] {
                0 => vec![],
                1 => vec![lvl(r[6])?],
                2 => vec![lvl(r[6])?, lvl(r[7])?],
                _ => return None,
            };
            Some(CodeTerm::Const(r[1], us))
        }
        4 if r[2] < h && r[3] < h => {
            Some(CodeTerm::App(Box::new(decode_term(ew, lw, r[2])?), Box::new(decode_term(ew, lw, r[3])?)))
        }
        _ => None,
    }
}

/// The public prefix of a ZkLean floor (`ZLFACE` v1).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanFace {
    /// The ZkLean id of the statement former at the head of every goal.
    pub head: u64,
    /// Level entries (`4` words each), expression entries (`10`), public fact rows (`17`).
    pub l: Vec<u64>,
    pub e: Vec<u64>,
    pub f: Vec<u64>,
}

impl ZkLeanFace {
    pub fn parse(s: &str) -> Result<Self, ZkLeanError> {
        let bad = |m: &str| ZkLeanError::Parse(format!("ZLFACE: {m}"));
        let mut it = s.split_whitespace();
        let mut word = |what: &str| it.next().ok_or_else(|| bad(what));
        if word("magic")? != "ZLFACE" || word("version")? != "1" || word("head")? != "head" {
            return Err(bad("header"));
        }
        let num = |w: &str| w.parse::<u64>().map_err(|_| bad("number"));
        let head = num(word("head id")?)?;
        let mut section = |name: &str, width: usize| -> Result<Vec<u64>, ZkLeanError> {
            if word(name)? != name {
                return Err(bad("section"));
            }
            let n = num(word("count")?)? as usize;
            let len = n.checked_mul(width).ok_or_else(|| bad("count"))?;
            (0..len).map(|_| num(word("word")?)).collect()
        };
        let l = section("L", 4)?;
        let e = section("E", 10)?;
        let f = section("F", 17)?;
        if it.next().is_some() {
            return Err(bad("trailing words"));
        }
        Ok(ZkLeanFace { head, l, e, f })
    }

    /// Build the canonical 48-byte [`HolographicEnv`] for all declarations in this `ZLFACE`.
    pub fn holographic_env(&self, ctor_const_ids: &BTreeSet<u64>) -> Result<HolographicEnv, ZoleanError> {
        HolographicEnv::from_zlface_tables(&self.l, &self.e, &self.f, ctor_const_ids)
    }

    /// Decode the code of a statement from its `ZLPUB` public words `pub_io` over this interface
    /// (without requiring a legacy per-statement circuit shape).
    pub fn statement_code_pub(&self, pub_io: &[u64]) -> Result<CodeTerm, ZkLeanError> {
        let bad = |m: &'static str| Err(ZkLeanError::Artifact(m));
        let nl = self.l.len();
        let nf = self.f.len();
        if pub_io.len() < nl + self.e.len() + nf + 1 {
            return bad("public words shorter than the floor's interface");
        }
        let ne = pub_io.len() - 1 - nl - nf;
        if !ne.is_multiple_of(10) {
            return bad("public words of another shape");
        }
        let shape = [0, 0, 0, nl / 4, ne / 10, nf / 17];
        self.statement_code(&shape, pub_io)
    }

    /// Decode the code of a statement over this interface: the public words `pub_io` of shape
    /// `[_, _, _, pubL, pubE, pubF]` must extend the prefix, and their goal must be `head code`.
    pub fn statement_code(&self, shape: &[usize; 6], pub_io: &[u64]) -> Result<CodeTerm, ZkLeanError> {
        let bad = |m: &'static str| Err(ZkLeanError::Artifact(m));
        let [_, _, _, pub_l, pub_e, pub_f] = *shape;
        let (nl, ne) = (pub_l * 4, pub_e * 10);
        if pub_io.len() != nl + ne + pub_f * 17 + 1 {
            return bad("public words of another shape");
        }
        let (lw, rest) = pub_io.split_at(nl);
        let (ew, rest) = rest.split_at(ne);
        let (fw, goal) = rest.split_at(pub_f * 17);
        if !lw.starts_with(&self.l) || !ew.starts_with(&self.e) || fw != self.f.as_slice() {
            return bad("the statement does not extend the floor's interface");
        }
        let g = goal[0];
        if g < (self.e.len() / 10) as u64 {
            return bad("the goal is an interface expression");
        }
        match decode_term(ew, lw, g) {
            Some(CodeTerm::App(f, code)) if *f == CodeTerm::Const(self.head, vec![]) => Ok(*code),
            _ => bad("the goal is not the floor's statement about one closed code term"),
        }
    }
}

/// The certificate of an upgrade: the new method table and its hiding `.zolean` proof
/// (`ZkPcsMode::Uniform`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloorCert {
    pub table: Vec<MethodEntry>,
    pub proof: ZoleanCert,
}

const CERT_TAG: &[u8; 4] = b"ZKFC";
const ENTRY_BYTES: usize = 8 + 50 + 2;

impl FloorCert {
    /// `ZKFC`, the number of methods, each method (selector, circuit, two flags), then the
    /// `.zolean` (`ZOLN0001`) hiding proof.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = CERT_TAG.to_vec();
        out.extend_from_slice(&(self.table.len() as u32).to_le_bytes());
        for m in &self.table {
            out.extend_from_slice(&m.selector.to_le_bytes());
            out.extend_from_slice(&m.circuit);
            out.push(m.confluent as u8);
            out.push(m.reads_era as u8);
        }
        out.extend_from_slice(&self.proof.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let rest = bytes.strip_prefix(CERT_TAG.as_slice())?;
        let (n, mut rest) = rest.split_at_checked(4)?;
        let n = u32::from_le_bytes(n.try_into().ok()?) as usize;
        if n.checked_mul(ENTRY_BYTES)? > rest.len() {
            return None;
        }
        let flag = |b: u8| match b {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        };
        let mut table = Vec::with_capacity(n);
        for _ in 0..n {
            let (e, tail) = rest.split_at(ENTRY_BYTES);
            rest = tail;
            table.push(MethodEntry {
                selector: u64::from_le_bytes(e[..8].try_into().ok()?),
                circuit: e[8..58].try_into().ok()?,
                confluent: flag(e[58])?,
                reads_era: flag(e[59])?,
            });
        }
        Some(FloorCert { table, proof: ZoleanCert::from_bytes(rest)? })
    }

    /// The one circuit every method of the table names, when the table is not empty, names one
    /// circuit, and has digest `vk`.
    fn named_circuit(&self, vk: &Digest50) -> Option<Digest50> {
        let c = self.table.first()?.circuit;
        (self.table.iter().all(|m| m.circuit == c) && &table_digest(&self.table) == vk).then_some(c)
    }
}

/// Methods of a table to be certified: `(selector, confluent, reads_era)`.
pub type MethodShape = (u64, bool, bool);

/// The table of `methods`, each naming `circuit`.
pub fn table_naming(circuit: Digest50, methods: &[MethodShape]) -> Vec<MethodEntry> {
    methods
        .iter()
        .map(|&(selector, confluent, reads_era)| MethodEntry { selector, circuit, confluent, reads_era })
        .collect()
}

/// One statement a ZkLean floor admits: `FloorStatement code`, committed by its code term and
/// 48-byte `.zolean` goal digest (no per-statement `SLBC` circuit).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkLeanStatement {
    pub code: CodeTerm,
    /// [`code_commitment`] of `code`.
    pub commitment: Digest50,
    /// Canonical 48-byte `.zolean` goal expression hash.
    pub goal_hash: BinDigest,
    /// Decoded `UpgradeFloor` step code when `code` is a closed `Code.mk` constructor term.
    pub upgrade_code: Option<UpgradeCode>,
    /// Optional `ZLPUB` public words (retained when admitted from a `ZLPUB` artifact).
    pub pub_io: Vec<u64>,
}

/// A floor stated in ZkLean: one 48-byte [`HolographicEnv`] root over `zklean_semvm.sembook`, and
/// the statements over it that it admits.
pub struct ZkLeanFloor {
    pub digest: Digest50,
    /// `None` for a lone statement used as a floor of its own ([`ZkLeanFloor::single`]).
    face: Option<ZkLeanFace>,
    /// 48-byte holographic environment committed into every `.zolean` proof on this floor.
    pub env: HolographicEnv,
    ctor_const_ids: BTreeSet<u64>,
    reflect_floor_head: Option<u64>,
    statements: Vec<ZkLeanStatement>,
}

impl ZkLeanFloor {
    /// The floor of the `ZLFACE` interface `face`, admitting no statement yet.
    pub fn new(face: &str) -> Result<Self, ZkLeanError> {
        Self::with_ctors(face, BTreeSet::new(), None)
    }

    /// The floor of the `ZLFACE` interface `face` with explicit constructor constants (for
    /// `isCtorNF == 1` reflection checks) and optional `R_15: reflect_upgrade` head constant.
    pub fn with_ctors(
        face: &str,
        ctor_const_ids: BTreeSet<u64>,
        reflect_floor_head: Option<u64>,
    ) -> Result<Self, ZkLeanError> {
        let parsed = ZkLeanFace::parse(face)?;
        let env = parsed
            .holographic_env(&ctor_const_ids)
            .map_err(|e| ZkLeanError::Parse(format!("ZLFACE holographic env: {e:?}")))?;
        Ok(ZkLeanFloor {
            digest: zklean_face_digest(face),
            face: Some(parsed),
            env,
            ctor_const_ids,
            reflect_floor_head,
            statements: Vec::new(),
        })
    }

    /// A lone ZkLean theorem witness as a floor of its own: its 48-byte `(env_root, goal_hash)` is
    /// derived directly from `tab` via `ZoleanWitness::from_zlwit`.
    pub fn single(tab: &ZkLeanTables) -> Result<Self, ZoleanError> {
        let (env, wit) = ZoleanWitness::from_zlwit(tab, &BTreeSet::new())?;
        let goal_hash = wit.compute_goal_hash()?;
        let digest = zklean_floor_digest(&env.env_root, &goal_hash);
        let code = CodeTerm::Const(0, vec![]);
        let commitment = digest50(b"bushel.floor.zklean.single", &[&digest]);
        Ok(ZkLeanFloor {
            digest,
            face: None,
            env,
            ctor_const_ids: BTreeSet::new(),
            reflect_floor_head: None,
            statements: vec![ZkLeanStatement {
                code,
                commitment,
                goal_hash,
                upgrade_code: None,
                pub_io: tab.pub_io.clone(),
            }],
        })
    }

    /// Admit a closed constructor term `code` directly over this floor's `ZLFACE` interface.
    pub fn admit_code(&mut self, code: CodeTerm) -> Result<Digest50, ZkLeanError> {
        self.admit_code_with_pub_io(code, Vec::new())
    }

    /// Admit the statement whose `ZLPUB` public words are `pub_io`: they must extend the floor's
    /// interface and state `FloorStatement code`. Returns the code's commitment.
    pub fn admit_pub_io(&mut self, pub_io: Vec<u64>) -> Result<Digest50, ZkLeanError> {
        let face = self.face.as_ref().ok_or(ZkLeanError::Artifact("a lone statement admits no other"))?;
        let code = face.statement_code_pub(&pub_io)?;
        self.admit_code_with_pub_io(code, pub_io)
    }

    fn admit_code_with_pub_io(&mut self, code: CodeTerm, pub_io: Vec<u64>) -> Result<Digest50, ZkLeanError> {
        let face = self.face.as_ref().ok_or(ZkLeanError::Artifact("a lone statement admits no other"))?;
        let commitment = code_commitment(&code);
        if self.statement(&commitment).is_some() {
            return Err(ZkLeanError::Artifact("a statement about this code is already admitted"));
        }
        let goal_hash = floor_statement_goal_hash(face.head, &code, &self.ctor_const_ids)
            .map_err(|_| ZkLeanError::Artifact("cannot hash goal statement"))?;
        let upgrade_code = code.to_upgrade_code();
        self.statements.push(ZkLeanStatement {
            code,
            commitment,
            goal_hash,
            upgrade_code,
            pub_io,
        });
        Ok(commitment)
    }

    /// The pinned floor of `PanZk.ZkLean.UpgradeFloor` on universal `zklean_semvm.sembook` +
    /// [`UpgradeFloorGate`] (`R_15: reflect_upgrade`), admitting its two pinned statements: the
    /// new code (`floor_upgraded`) and the floor's own code (`floor_self`).
    pub fn upgrade_gate() -> Result<Self, ZkLeanError> {
        use crate::zklean::{
            FLOOR_FACE, FLOOR_FACE_SHA256, FLOORREF_PUB, FLOORREF_PUB_SHA256, UPGRADE_PUB,
            UPGRADE_PUB_SHA256,
        };
        if crate::zklean::hex(&sha256(FLOOR_FACE.as_bytes())) != FLOOR_FACE_SHA256 {
            return Err(ZkLeanError::Artifact("the floor interface does not match its pin"));
        }
        if crate::zklean::hex(&sha256(UPGRADE_PUB.as_bytes())) != UPGRADE_PUB_SHA256
            || crate::zklean::hex(&sha256(FLOORREF_PUB.as_bytes())) != FLOORREF_PUB_SHA256
        {
            return Err(ZkLeanError::Artifact("the upgrade statement does not match its pin"));
        }
        let mut f = Self::with_ctors(FLOOR_FACE, upgrade_ctor_set(), Some(UPGRADE_FLOOR_HEAD_ID))?;
        f.admit_pub_io(parse_zlpub(UPGRADE_PUB)?)?;
        f.admit_pub_io(parse_zlpub(FLOORREF_PUB)?)?;
        Ok(f)
    }

    /// Construct the [`UpgradeFloorGate`] corresponding to this floor when reflection is enabled.
    pub fn upgrade_floor_gate(&self) -> Option<UpgradeFloorGate> {
        self.reflect_floor_head?;
        let mut admitted_goal_hashes = BTreeMap::new();
        for s in &self.statements {
            if let Some(uc) = s.upgrade_code {
                admitted_goal_hashes.insert(uc, s.goal_hash);
            }
        }
        Some(UpgradeFloorGate {
            expected_env_root: self.env.env_root,
            admitted_goal_hashes,
        })
    }

    pub fn statements(&self) -> &[ZkLeanStatement] {
        &self.statements
    }

    pub fn statement(&self, commitment: &Digest50) -> Option<&ZkLeanStatement> {
        self.statements.iter().find(|s| &s.commitment == commitment)
    }

    /// The circuit digest a table certified for the code with `commitment` names.
    pub fn circuit_for(&self, commitment: &Digest50) -> Digest50 {
        code_circuit(&self.digest, commitment)
    }

    /// Convert `tab` into a `.zolean` witness pinned to `self.env` (attaching `R_15` reflection
    /// when enabled on this floor) and match it to its admitted [`ZkLeanStatement`].
    pub fn witness_for(&self, tab: &ZkLeanTables) -> Result<(&ZkLeanStatement, ZoleanWitness), ZoleanError> {
        let mut wit = ZoleanWitness::from_zlwit_in_env(tab, &self.env, &self.ctor_const_ids)?;
        let goal_hash = wit.compute_goal_hash()?;
        let s = self
            .statements
            .iter()
            .find(|s| s.goal_hash == goal_hash)
            .ok_or(ZoleanError::UpgradeRefused(
                "the tables prove a statement the floor does not admit",
            ))?;
        if let (Some(head), Some(uc)) = (self.reflect_floor_head, s.upgrade_code) {
            attach_upgrade_reflection(&mut wit, uc.pack_cmd(false), head)?;
        }
        Ok((s, wit))
    }

    /// Prove the statement the tables `tab` are a witness of on `zklean_semvm.sembook` under
    /// `ZkPcsMode::Uniform` and certify a table of `methods` naming its code, at [`FLOOR_PROFILE`].
    /// Refuses tables of a statement the floor does not admit.
    pub fn certify(
        &self,
        tab: &ZkLeanTables,
        methods: &[MethodShape],
        seed: [u8; 32],
    ) -> Result<FloorCert, ZoleanError> {
        self.certify_with_profile(FLOOR_PROFILE, tab, methods, seed)
    }

    /// [`Self::certify`] at `profile`. Only a checker at the same profile takes the certificate;
    /// reduced-profile checkers are available explicitly through
    /// [`ZkLeanFloorChecker::with_profile_for_testing`].
    pub fn certify_with_profile(
        &self,
        profile: BinZkProfile,
        tab: &ZkLeanTables,
        methods: &[MethodShape],
        seed: [u8; 32],
    ) -> Result<FloorCert, ZoleanError> {
        let (s, wit) = self.witness_for(tab)?;
        let proof = ZoleanCert::prove_zklean_zk_padded(&self.env, &wit, profile, seed)?;
        Ok(FloorCert { table: table_naming(self.circuit_for(&s.commitment), methods), proof })
    }

    fn accepts(&self, vk: &Digest50, cert: &FloorCert, profile: BinZkProfile) -> bool {
        let Some(c) = cert.named_circuit(vk) else { return false };
        let Some(s) = self.statements.iter().find(|s| self.circuit_for(&s.commitment) == c) else {
            return false;
        };
        if cert.proof.domain != ZoleanDomain::ZkLean
            || !matches!(cert.proof.proof, ZoleanProof::Zk(_))
            || cert.proof.smooth_bucket.is_none()
        {
            return false;
        }
        if let (Some(uc), Some(gate)) = (s.upgrade_code, self.upgrade_floor_gate()) {
            gate.verify_and_install(&cert.proof, profile, BinTarget::Qrom128)
                .is_ok_and(|installed| installed == uc)
        } else {
            matches!(cert.proof.entry_mode, ZoleanEntryMode::Theorem)
                && cert
                    .proof
                    .verify_closed(&self.env.env_root, &s.goal_hash, profile, BinTarget::Qrom128)
                    .is_ok()
        }
    }
}

/// The security profile production floor certificates are proved and checked at.
pub const FLOOR_PROFILE: BinZkProfile = BinZkProfile::Standard128;

/// A [`FloorChecker`] over ZkLean floors. Production checkers verify every certificate at
/// [`FLOOR_PROFILE`]; a certificate proved at another profile is refused.
pub struct ZkLeanFloorChecker {
    floors: Vec<ZkLeanFloor>,
    profile: BinZkProfile,
}

impl Default for ZkLeanFloorChecker {
    fn default() -> Self {
        Self { floors: Vec::new(), profile: FLOOR_PROFILE }
    }
}

impl ZkLeanFloorChecker {
    pub fn new() -> Self {
        Self::default()
    }

    /// An explicitly reduced-profile checker for tests that need small, fast proofs.
    ///
    /// # Panics
    ///
    /// Panics unless `profile` is `Everyday80`; production construction uses [`Self::new`].
    #[doc(hidden)]
    pub fn with_profile_for_testing(profile: BinZkProfile) -> Self {
        assert_eq!(profile, BinZkProfile::Everyday80, "the testing checker is deliberately reduced-profile");
        ZkLeanFloorChecker { floors: Vec::new(), profile }
    }

    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    /// Add a floor; returns its digest.
    pub fn add(&mut self, floor: ZkLeanFloor) -> Digest50 {
        let d = floor.digest;
        self.floors.push(floor);
        d
    }

    pub fn floor(&self, digest: &Digest50) -> Option<&ZkLeanFloor> {
        self.floors.iter().find(|f| &f.digest == digest)
    }
}

impl FloorChecker for ZkLeanFloorChecker {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        let (Some(f), Some(cert)) = (self.floor(floor), FloorCert::from_bytes(cert)) else {
            return false;
        };
        f.accepts(vk, &cert, self.profile)
    }
}

/// The digest of a zkHOL floor committed by its 48-byte `HolTheory` root and 48-byte semantic
/// sequent digest under universal `zkhol_semvm.sembook`.
pub fn zkhol_floor_digest(theory_root: &BinDigest, goal_hash: &BinDigest) -> Digest50 {
    digest50(
        b"bushel.floor.zkhol",
        &[zkhol_semvm_program().book_digest(), theory_root, goal_hash],
    )
}

/// A floor stated as a universal rule-hiding `zkhol_semvm.sembook` sequent statement. Unlike
/// legacy per-shape circuit unrolling, the proof hides the derivation's rule sequence behind the
/// 48-byte `(theory_root, goal_hash)`.
pub struct ZkHolFloor {
    pub digest: Digest50,
    pub code: Digest50,
    pub gate: HolGateStatement,
}

impl ZkHolFloor {
    pub fn new(gate: HolGateStatement) -> Self {
        let code = digest50(
            b"bushel.floor.zkhol.code",
            &[&gate.theory.theory_root, &gate.goal_hash],
        );
        let digest = zkhol_floor_digest(&gate.theory.theory_root, &gate.goal_hash);
        ZkHolFloor { digest, code, gate }
    }

    /// The universal `zkhol_semvm.sembook` case table of the upgrade gate
    /// ([`crate::floor_hol::upgrade_gate_statement`]).
    pub fn upgrade_gate() -> Result<Self, ZoleanError> {
        Ok(Self::new(crate::floor_hol::upgrade_gate_statement()?))
    }

    /// The circuit digest every certified method names.
    pub fn circuit_name(&self) -> Digest50 {
        code_circuit(&self.digest, &self.code)
    }

    /// Prove that step `target` of `d` derives the floor's sequent in rule-hiding zero knowledge
    /// under `ZkPcsMode::Uniform` and certify a table of `methods` naming the floor's code, at
    /// [`FLOOR_PROFILE`].
    pub fn certify(
        &self,
        d: &Dag,
        target: u32,
        methods: &[MethodShape],
        seed: [u8; 32],
    ) -> Result<FloorCert, ZoleanError> {
        self.certify_with_profile(FLOOR_PROFILE, d, target, methods, seed)
    }

    /// [`Self::certify`] at `profile`. Production checkers use [`FLOOR_PROFILE`]; tests can build
    /// a deliberately reduced checker with [`ZkHolFloorChecker::with_profile_for_testing`].
    pub fn certify_with_profile(
        &self,
        profile: BinZkProfile,
        d: &Dag,
        target: u32,
        methods: &[MethodShape],
        seed: [u8; 32],
    ) -> Result<FloorCert, ZoleanError> {
        let proof = self.gate.prove(d, target, profile, seed)?;
        Ok(FloorCert { table: table_naming(self.circuit_name(), methods), proof })
    }

    fn accepts(&self, vk: &Digest50, cert: &FloorCert, profile: BinZkProfile) -> bool {
        cert.named_circuit(vk) == Some(self.circuit_name())
            && self.gate.verify(&cert.proof, profile).is_ok()
    }
}

/// A [`FloorChecker`] over zkHOL floors, verifying every certificate at its own profile like
/// [`ZkLeanFloorChecker`].
pub struct ZkHolFloorChecker {
    floors: Vec<ZkHolFloor>,
    profile: BinZkProfile,
}

impl Default for ZkHolFloorChecker {
    fn default() -> Self {
        Self { floors: Vec::new(), profile: FLOOR_PROFILE }
    }
}

impl ZkHolFloorChecker {
    pub fn new() -> Self {
        Self::default()
    }

    /// An explicitly reduced-profile checker for tests that need small, fast proofs.
    ///
    /// # Panics
    ///
    /// Panics unless `profile` is `Everyday80`; production construction uses [`Self::new`].
    #[doc(hidden)]
    pub fn with_profile_for_testing(profile: BinZkProfile) -> Self {
        assert_eq!(profile, BinZkProfile::Everyday80, "the testing checker is deliberately reduced-profile");
        ZkHolFloorChecker { floors: Vec::new(), profile }
    }

    pub fn profile(&self) -> BinZkProfile {
        self.profile
    }

    /// Add a floor; returns its digest.
    pub fn add(&mut self, floor: ZkHolFloor) -> Digest50 {
        let d = floor.digest;
        self.floors.push(floor);
        d
    }

    pub fn floor(&self, digest: &Digest50) -> Option<&ZkHolFloor> {
        self.floors.iter().find(|f| &f.digest == digest)
    }
}

impl FloorChecker for ZkHolFloorChecker {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        let (Some(f), Some(cert)) = (self.floor(floor), FloorCert::from_bytes(cert)) else {
            return false;
        };
        f.accepts(vk, &cert, self.profile)
    }
}
