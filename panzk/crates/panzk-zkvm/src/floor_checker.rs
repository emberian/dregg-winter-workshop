//! Floor checkers for `MetaBushel` upgrades that verify zero-knowledge proofs of a Lean theorem
//! ([`ZkLeanFloorChecker`]) or of a HOL sequent ([`ZkHolFloorChecker`]).
//!
//! **A ZkLean floor** is an interface of public Lean declarations: the floor's reference
//! transition, `Refines`, `Live`, the step-code type `Code` and its interpreter `evalStep`, and
//! the statement former `FloorStatement code := Refines (evalStep code) ∧ Live (evalStep code)`
//! of `PanZk.ZkLean.UpgradeFloor` ("the code makes only transitions the floor allows, and every
//! live tab can still be closed and drawn on"). Its `ZLFACE` is the public prefix (levels,
//! expressions, public fact rows) that every statement over the interface starts with; the floor's
//! digest is that prefix's hash.
//!
//! **A statement** over the floor is a pinned ZkLean circuit and its public words whose goal is
//! `FloorStatement code` for one closed constructor term `code`. [`ZkLeanFloor::admit`] checks
//! that the words extend the floor's prefix, that the goal is the floor's statement former
//! applied to one argument, and decodes that argument: a tree of constants and applications. Its
//! canonical bytes give the **code commitment** ([`code_commitment`]): deterministic, the same
//! for every proof of the statement, different for different code. The proof term stays private.
//!
//! **What binds the code to the proof.** Every method of a certified table names the circuit
//! digest [`code_circuit`]`(floor, code)`. The checker finds the statement whose code that is
//! and verifies the proof against that statement alone. A proof about other code (the floor's
//! own reference code, the regression, a statement of another floor) does not verify against it,
//! and a table naming code no admitted statement is about is refused. Dead code (refusing every
//! call) refines the floor but is not live, so it has no statement: Lean refuses to emit one.
//!
//! **What the checker does.** [`ZkLeanFloorChecker::check`] looks up the floor, decodes the
//! certificate, checks that the table's digest is the `vk` being installed and that every method
//! names one admitted statement's code, and verifies the proof against that statement. The
//! statement's public words were checked by Lean's `statementOk` when emitted; the soundness
//! theorem `zkLeanSlabCircuit_sat_implies_hasType` turns an accepted proof into a ZkLean typing
//! derivation of the goal in the floor's environment.

use crate::bushel_host::{Digest50, FloorChecker, MethodEntry, digest50, table_digest, words_bytes};
use crate::zkhol::Dag;
use crate::zkhol_circuit::{ZkHolCircuit, ZkHolError};
use crate::zklean::{ZkLeanCircuit, ZkLeanError, ZkLeanTables};
use dsig_binfield::BinZkProfile;
use dsig_realcrypto::sha256::sha256;
use dsig_slab::slab_circuit::SlabCircuitProof;

/// Context bound into the transcript of every ZkLean floor proof.
pub const ZKLEAN_FLOOR_CONTEXT: &[u8] = b"panzk-zklean/floor-v1";
/// Context bound into the transcript of every zkHOL floor proof.
pub const ZKHOL_FLOOR_CONTEXT: &[u8] = b"panzk-zkhol/floor-v1";

/// The digest of a lone ZkLean statement (the circuit `slbc` with public words `pub_io`) used as
/// a floor of its own.
pub fn zklean_floor_digest(slbc: &[u8], pub_io: &[u64]) -> Digest50 {
    digest50(b"bushel.floor.zklean", &[&sha256(slbc), &words_bytes(pub_io)])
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
}

/// The code commitment of a code term: a hash of its canonical bytes.
pub fn code_commitment(code: &CodeTerm) -> Digest50 {
    let mut b = Vec::new();
    code.bytes(&mut b);
    digest50(b"bushel.floor.zklean.code", &[&b])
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

    /// Decode the code of a statement over this interface: the public words `pub_io` of a circuit
    /// of shape `[bitsL, bitsE, bitsF, pubL, pubE, pubF]` must extend the prefix, and their goal
    /// must be `head code`.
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

/// The certificate of an upgrade: the new method table and the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloorCert {
    pub table: Vec<MethodEntry>,
    pub proof: SlabCircuitProof,
}

const CERT_TAG: &[u8; 4] = b"ZKFC";
const ENTRY_BYTES: usize = 8 + 50 + 2;

impl FloorCert {
    /// `ZKFC`, the number of methods, each method (selector, circuit, two flags), then the `SLP1`
    /// proof.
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
        Some(FloorCert { table, proof: SlabCircuitProof::from_bytes(rest)? })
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
    methods.iter().map(|&(selector, confluent, reads_era)| MethodEntry { selector, circuit, confluent, reads_era }).collect()
}

/// One statement a ZkLean floor admits: `FloorStatement code`, its circuit and public words.
pub struct ZkLeanStatement {
    pub code: CodeTerm,
    /// [`code_commitment`] of `code`.
    pub commitment: Digest50,
    pub circuit: ZkLeanCircuit,
    pub pub_io: Vec<u64>,
}

/// A floor stated in ZkLean: an interface, and the statements over it that it admits.
pub struct ZkLeanFloor {
    pub digest: Digest50,
    /// `None` for a lone statement used as a floor of its own ([`ZkLeanFloor::single`]).
    face: Option<ZkLeanFace>,
    statements: Vec<ZkLeanStatement>,
}

impl ZkLeanFloor {
    /// The floor of the `ZLFACE` interface `face`, admitting no statement yet.
    pub fn new(face: &str) -> Result<Self, ZkLeanError> {
        Ok(ZkLeanFloor { digest: zklean_face_digest(face), face: Some(ZkLeanFace::parse(face)?), statements: Vec::new() })
    }

    /// A lone statement (the circuit `slbc` with public words `pub_io`) as a floor of its own: its
    /// code is the statement itself.
    pub fn single(slbc: &[u8], circuit: ZkLeanCircuit, pub_io: Vec<u64>) -> Self {
        let digest = zklean_floor_digest(slbc, &pub_io);
        let code = CodeTerm::Const(0, vec![]);
        let commitment = digest50(b"bushel.floor.zklean.single", &[&digest]);
        ZkLeanFloor { digest, face: None, statements: vec![ZkLeanStatement { code, commitment, circuit, pub_io }] }
    }

    /// Admit the statement of `circuit` with public words `pub_io`: they must extend the floor's
    /// interface and state `FloorStatement code`. Returns the code's commitment.
    pub fn admit(&mut self, circuit: ZkLeanCircuit, pub_io: Vec<u64>) -> Result<Digest50, ZkLeanError> {
        let face = self.face.as_ref().ok_or(ZkLeanError::Artifact("a lone statement admits no other"))?;
        let code = face.statement_code(&circuit.program.shape, &pub_io)?;
        let commitment = code_commitment(&code);
        if self.statement(&commitment).is_some() {
            return Err(ZkLeanError::Artifact("a statement about this code is already admitted"));
        }
        self.statements.push(ZkLeanStatement { code, commitment, circuit, pub_io });
        Ok(commitment)
    }

    /// The pinned floor of `PanZk.ZkLean.UpgradeFloor`, admitting its two pinned statements: the
    /// new code (`floor_upgraded`) and the floor's own code (`floor_self`).
    pub fn upgrade_gate() -> Result<Self, ZkLeanError> {
        use crate::zklean::{FLOOR_FACE, FLOOR_FACE_SHA256};
        if crate::zklean::hex(&sha256(FLOOR_FACE.as_bytes())) != FLOOR_FACE_SHA256 {
            return Err(ZkLeanError::Artifact("the floor interface does not match its pin"));
        }
        let mut f = Self::new(FLOOR_FACE)?;
        let (c, pub_io) = ZkLeanCircuit::upgrade_pinned()?;
        f.admit(c, pub_io)?;
        let (c, pub_io) = ZkLeanCircuit::floorref_pinned()?;
        f.admit(c, pub_io)?;
        Ok(f)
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

    /// Prove the statement the tables `tab` are a witness of and certify a table of `methods`
    /// naming its code, at [`FLOOR_PROFILE`]. Refuses tables of a statement the floor does not admit.
    pub fn certify(&self, tab: &ZkLeanTables, methods: &[MethodShape], seed: [u8; 32]) -> Result<FloorCert, ZkLeanError> {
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
    ) -> Result<FloorCert, ZkLeanError> {
        let s = self
            .statements
            .iter()
            .find(|s| s.pub_io == tab.pub_io)
            .ok_or(ZkLeanError::Artifact("the tables prove a statement the floor does not admit"))?;
        let proof = s.circuit.prove_with(ZKLEAN_FLOOR_CONTEXT, profile, tab, seed)?;
        Ok(FloorCert { table: table_naming(self.circuit_for(&s.commitment), methods), proof })
    }

    fn accepts(&self, vk: &Digest50, cert: &FloorCert, profile: BinZkProfile) -> bool {
        let Some(c) = cert.named_circuit(vk) else { return false };
        let Some(s) = self.statements.iter().find(|s| self.circuit_for(&s.commitment) == c) else {
            return false;
        };
        s.circuit.verify_with(ZKLEAN_FLOOR_CONTEXT, profile, &s.pub_io, &cert.proof).is_ok()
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

/// The digest of the floor whose statement is the zkHOL circuit `slbc` of the public shape
/// `shape` (`ZHSH` bytes: the target sequent, the tables and the derivation's tape).
pub fn zkhol_floor_digest(slbc: &[u8], shape: &[u8]) -> Digest50 {
    digest50(b"bushel.floor.zkhol", &[&sha256(slbc), shape])
}

/// A floor stated as a zkHOL circuit. Its statement is a HOL sequent, public with the shape;
/// unlike a ZkLean floor it names the step it is about inside the sequent (see
/// [`crate::floor_hol`]), so the shape is the code: a table certified by it names
/// [`code_circuit`]`(floor, H(shape))`, the same for every proof.
pub struct ZkHolFloor {
    pub digest: Digest50,
    pub code: Digest50,
    pub circuit: ZkHolCircuit,
}

impl ZkHolFloor {
    pub fn new(circuit: ZkHolCircuit) -> Self {
        let (slbc, shape) = circuit.artifacts();
        let code = digest50(b"bushel.floor.zkhol.code", &[&sha256(shape)]);
        ZkHolFloor { digest: zkhol_floor_digest(slbc, shape), code, circuit }
    }

    /// The pinned case table of the upgrade gate ([`crate::floor_hol::upgrade_gate_circuit`]).
    pub fn upgrade_gate() -> Result<Self, ZkHolError> {
        Ok(Self::new(crate::floor_hol::upgrade_gate_circuit()?))
    }

    /// The circuit digest every certified method names.
    pub fn circuit_name(&self) -> Digest50 {
        code_circuit(&self.digest, &self.code)
    }

    /// Prove that step `target` of `d` derives the floor's sequent and certify a table of
    /// `methods` naming the floor's code, at [`FLOOR_PROFILE`].
    pub fn certify(&self, d: &Dag, target: u32, methods: &[MethodShape], seed: [u8; 32]) -> Result<FloorCert, ZkHolError> {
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
    ) -> Result<FloorCert, ZkHolError> {
        let proof = self.circuit.prove_with(ZKHOL_FLOOR_CONTEXT, profile, d, target, seed)?;
        Ok(FloorCert { table: table_naming(self.circuit_name(), methods), proof })
    }

    fn accepts(&self, vk: &Digest50, cert: &FloorCert, profile: BinZkProfile) -> bool {
        cert.named_circuit(vk) == Some(self.circuit_name())
            && self.circuit.verify_with(ZKHOL_FLOOR_CONTEXT, profile, &cert.proof).is_ok()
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
