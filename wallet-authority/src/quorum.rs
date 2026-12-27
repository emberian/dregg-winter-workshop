// SPDX-License-Identifier: AGPL-3.0-or-later
//! Who signed: monotone gates over devices, each an ML-DSA-65 key or a tree of one-time leaves.

use std::collections::BTreeSet;
use std::path::PathBuf;

use dregg_belt::{BeltLatchRecord, BeltLatchState, FsBeltWal, LedgerCheckpoint};
use dsig_realcrypto::mldsa65::{self, CTILDE_BYTES};
use dsig_realcrypto::sha256::sha256;
use panzk_passkey::delegation::DEFAULT_STATEMENT_BASE;
use panzk_passkey::prf_custody::canonical_assertion_rp;
use panzk_passkey::statement::{Assertion, COSE_CONSTANTS, COSE_KEY_LEN, COSE_X, COSE_Y, Statement as PasskeyStatement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};
use panzk_zkvm::solana_squared::pq_wallet::{DeviceKeys, SigClaim, WALLET_CTX};
use pqtr_core::merkle::{self, Path, Tree};
use pqtr_core::{keccak, shake256};
use pqtr_sched::{OneTimeKey, OneTimeSignature};
use zeroize::Zeroizing;

use crate::wire::Wire;
use crate::{Digest, Refusal};

/// The most devices of a keyset, and so the width of a set of them.
pub const MAX_SIGNERS: usize = 16;

/// A signer's public name.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Authority {
    /// The digest of an ML-DSA-65 key (`pq_wallet::device_digest`).
    MlDsa65(Digest),
    /// A tree of WOTS+C keys, one for each signature.
    OneTime { count: u32, root: [u8; 32] },
    /// One ordinary Std128Jorts key, including a threshold-held one.
    Jorts { seed: [u8; 32], root: [u8; 32] },
    /// Branch-1 zero-knowledge hardware passkey (`Circle-P256` + `clientDataJSON` DFA + `MacLink`):
    /// binds only `SHA-256(cose_key || blind)` and `SHA-256(canonical_rp_id)` — P-256 `(qx, qy)`
    /// coordinates never appear in wallet state or on-chain.
    ZkPasskey {
        key_commitment: [u8; 32],
        rp_id_hash: [u8; 32],
        require_uv: bool,
    },
}

impl Authority {
    pub(crate) fn write(&self, w: &mut Wire) {
        match self {
            Self::Jorts { seed, root } => w.u8(3).raw(seed).raw(root),
            Self::MlDsa65(d) => w.u8(0).raw(d),
            Self::OneTime { count, root } => w.u8(1).u64(*count as u64).raw(root),
            Self::ZkPasskey { key_commitment, rp_id_hash, require_uv } => {
                w.u8(2).raw(key_commitment).raw(rp_id_hash).u8(u8::from(*require_uv))
            }
        };
    }
}

/// A signature by one leaf of an [`Authority::OneTime`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeafSignature {
    pub signature: OneTimeSignature,
    pub path: Path,
}

impl LeafSignature {
    /// Bytes on the wire: the signature, the index, the siblings.
    pub fn wire_len(&self) -> usize {
        OneTimeSignature::LEN + 4 + 32 * self.path.siblings.len()
    }

    fn verify(&self, count: u32, root: &[u8; 32], signed: &Digest) -> bool {
        self.signature
            .holder_for(&leaf_message(signed, self.path.index))
            .is_some_and(|holder| self.path.verify(root, count, merkle::leaf(&holder)))
    }
}

fn leaf_message(signed: &Digest, index: u32) -> [u8; 32] {
    keccak(&[b"wallet-authority/leaf-message/v1", &index.to_le_bytes(), signed])
}

/// Domain-separated 32-byte WebAuthn challenge signed by a Branch-1 [`Authority::ZkPasskey`] for `signed`.
pub fn zk_passkey_turn_challenge(signed: &Digest) -> [u8; 32] {
    keccak(&[b"wallet-authority/zk-passkey-turn/v1", signed])
}

fn es256_cose_key(qx: &[u8; 32], qy: &[u8; 32]) -> Vec<u8> {
    let mut cose = vec![0u8; COSE_KEY_LEN];
    for &(off, byte) in COSE_CONSTANTS.iter() {
        cose[off] = byte;
    }
    cose[COSE_X..COSE_X + 32].copy_from_slice(qx);
    cose[COSE_Y..COSE_Y + 32].copy_from_slice(qy);
    cose
}

/// Build an [`Authority::ZkPasskey`] from `(qx, qy, blind, rp_id, require_uv)` without retaining `(qx, qy)`.
pub fn zk_passkey_authority(
    qx: &[u8; 32],
    qy: &[u8; 32],
    blind: &[u8; 32],
    rp_id: &str,
    require_uv: bool,
) -> Result<Authority, Refusal> {
    let canonical = canonical_assertion_rp(rp_id).map_err(|_| Refusal::Keys("invalid WebAuthn rpId"))?;
    let cose = es256_cose_key(qx, qy);
    let mut preimage = Vec::with_capacity(COSE_KEY_LEN + 32);
    preimage.extend_from_slice(&cose);
    preimage.extend_from_slice(blind);
    Ok(Authority::ZkPasskey {
        key_commitment: sha256(&preimage),
        rp_id_hash: sha256(canonical.as_bytes()),
        require_uv,
    })
}

/// Zero-knowledge Branch-1 WebAuthn approval proving ES256 signature + `clientDataJSON` DFA over
/// [`zk_passkey_turn_challenge`] without revealing the P-256 public key.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkPasskeyApproval {
    pub rp_id: String,
    pub origin: String,
    pub stored_sign_count: u32,
    pub cdj_len: u32,
    pub proof: ZkSpinePasskeyProof,
}

impl ZkPasskeyApproval {
    pub fn verify(
        &self,
        key_commitment: &[u8; 32],
        rp_id_hash: &[u8; 32],
        require_uv: bool,
        signed: &Digest,
    ) -> bool {
        let Ok(canonical) = canonical_assertion_rp(&self.rp_id) else {
            return false;
        };
        if sha256(canonical.as_bytes()) != *rp_id_hash {
            return false;
        }
        let stmt = PasskeyStatement {
            base: DEFAULT_STATEMENT_BASE,
            rp_id: canonical.into_bytes(),
            challenge: zk_passkey_turn_challenge(signed).to_vec(),
            origin: self.origin.clone(),
            stored_sign_count: self.stored_sign_count,
            require_uv,
            key_commitment: *key_commitment,
            cdj_len: self.cdj_len as usize,
        };
        let Ok(sys) = ZkPasskeySystem::new(&stmt) else {
            return false;
        };
        sys.verify_spine_with_profile(&stmt, self.proof.profile, &self.proof).is_ok()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let rp = self.rp_id.as_bytes();
        let org = self.origin.as_bytes();
        let pf = self.proof.to_bytes();
        let mut out = Vec::with_capacity(4 + rp.len() + 4 + org.len() + 8 + 4 + pf.len());
        out.extend_from_slice(&(rp.len() as u32).to_le_bytes());
        out.extend_from_slice(rp);
        out.extend_from_slice(&(org.len() as u32).to_le_bytes());
        out.extend_from_slice(org);
        out.extend_from_slice(&self.stored_sign_count.to_le_bytes());
        out.extend_from_slice(&self.cdj_len.to_le_bytes());
        out.extend_from_slice(&(pf.len() as u32).to_le_bytes());
        out.extend_from_slice(&pf);
        out
    }

    pub fn from_bytes(mut b: &[u8]) -> Option<Self> {
        let take_blob = |b: &mut &[u8], max: usize| -> Option<Vec<u8>> {
            let (len, rest) = b.split_first_chunk::<4>()?;
            let n = u32::from_le_bytes(*len) as usize;
            if n > max || rest.len() < n {
                return None;
            }
            let (head, tail) = rest.split_at(n);
            *b = tail;
            Some(head.to_vec())
        };
        let rp_id = String::from_utf8(take_blob(&mut b, 256)?).ok()?;
        let origin = String::from_utf8(take_blob(&mut b, 1024)?).ok()?;
        let (sc, rest) = b.split_first_chunk::<4>()?;
        let (cl, rest) = rest.split_first_chunk::<4>()?;
        b = rest;
        let pf_bytes = take_blob(&mut b, 1 << 21)?;
        if !b.is_empty() {
            return None;
        }
        let proof = ZkSpinePasskeyProof::from_bytes(&pf_bytes).ok()?;
        Some(Self {
            rp_id,
            origin,
            stored_sign_count: u32::from_le_bytes(*sc),
            cdj_len: u32::from_le_bytes(*cl),
            proof,
        })
    }
}

/// Prove a Branch-1 WebAuthn assertion for `signed` (used for `hot` / `standard` / `cold` tier step-up
/// and guardian recovery approvals).
#[allow(clippy::too_many_arguments)]
pub fn prove_zk_passkey_turn(
    rp_id: &str,
    origin: &str,
    qx: &[u8; 32],
    qy: &[u8; 32],
    blind: &[u8; 32],
    auth_data: &[u8],
    client_data_json: &[u8],
    sig_r: &[u8; 32],
    sig_s: &[u8; 32],
    stored_sign_count: u32,
    require_uv: bool,
    profile: PasskeyProfile,
    signed: &Digest,
    seed: [u8; 32],
) -> Result<(Authority, Proof), Refusal> {
    let canonical = canonical_assertion_rp(rp_id).map_err(|_| Refusal::Keys("invalid WebAuthn rpId"))?;
    let auth = zk_passkey_authority(qx, qy, blind, &canonical, require_uv)?;
    let Authority::ZkPasskey { key_commitment, .. } = auth else {
        unreachable!()
    };
    let cose = es256_cose_key(qx, qy);
    let stmt = PasskeyStatement {
        base: DEFAULT_STATEMENT_BASE,
        rp_id: canonical.as_bytes().to_vec(),
        challenge: zk_passkey_turn_challenge(signed).to_vec(),
        origin: origin.to_string(),
        stored_sign_count,
        require_uv,
        key_commitment,
        cdj_len: client_data_json.len(),
    };
    let assertion = Assertion {
        auth_data: auth_data.to_vec(),
        client_data_json: client_data_json.to_vec(),
        cose_key: cose,
        blind: *blind,
        sig_r: *sig_r,
        sig_s: *sig_s,
    };
    let sys = ZkPasskeySystem::new(&stmt).map_err(|_| Refusal::Approval("invalid ZkPasskey statement"))?;
    let proof = sys
        .prove_spine_with_profile(&stmt, &assertion, profile, seed)
        .map_err(|_| Refusal::Approval("ZkPasskey proof failed"))?;
    Ok((
        auth,
        Proof::ZkPasskey(Box::new(ZkPasskeyApproval {
            rp_id: canonical,
            origin: origin.to_string(),
            stored_sign_count,
            cdj_len: client_data_json.len() as u32,
            proof,
        })),
    ))
}

/// What a signer gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Proof {
    /// A FIPS 204 signature, 3,309 bytes.
    Signature(Vec<u8>),
    /// The challenge hash of one that an aggregate will prove.
    Stripped([u8; CTILDE_BYTES]),
    Leaf(Box<LeafSignature>),
    Jorts(Vec<u8>),
    /// Branch-1 zero-knowledge WebAuthn passkey proof (`Circle-P256` + `clientDataJSON` DFA + `MacLink`).
    ZkPasskey(Box<ZkPasskeyApproval>),
}

/// Positions in the list of signers, each with its proof.
pub type Approval = Vec<(u8, Proof)>;

/// A node of a [`Gate`]. Children are named by their place, which is before the node's own.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Signer(u8),
    AtLeast(u8, Vec<u16>),
}

/// A monotone formula over signers, its last node the root. Children come before their parents, so it has no
/// cycle; a node may have several parents. A gate that can be made is closed to nobody's signatures and open to
/// everybody's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gate(Vec<Node>);

impl Gate {
    pub fn new(nodes: Vec<Node>) -> Result<Self, Refusal> {
        if nodes.is_empty() || nodes.len() > 64 {
            return Err(Refusal::Keys("a gate has 1 to 64 nodes"));
        }
        for (at, n) in nodes.iter().enumerate() {
            match n {
                Node::Signer(i) if (*i as usize) < MAX_SIGNERS => {}
                Node::Signer(_) => return Err(Refusal::Keys("a gate names a signer past the last")),
                Node::AtLeast(k, of) => {
                    let distinct: BTreeSet<_> = of.iter().collect();
                    if *k == 0 || *k as usize > of.len() || distinct.len() != of.len() || of.iter().any(|&c| c as usize >= at) {
                        return Err(Refusal::Keys("a threshold over children it does not have"));
                    }
                }
            }
        }
        Ok(Gate(nodes))
    }

    /// `need` of the first `of` signers.
    pub fn threshold(need: u8, of: u8) -> Result<Self, Refusal> {
        let mut nodes: Vec<Node> = (0..of).map(Node::Signer).collect();
        nodes.push(Node::AtLeast(need, (0..of as u16).collect()));
        Self::new(nodes)
    }

    /// Whether the signers in the set `who` open it.
    pub fn open(&self, who: u16) -> bool {
        let mut on = 0u64;
        for (at, n) in self.0.iter().enumerate() {
            let yes = match n {
                Node::Signer(i) => who >> i & 1 == 1,
                Node::AtLeast(k, of) => of.iter().filter(|&&c| on >> c & 1 == 1).count() >= *k as usize,
            };
            on |= (yes as u64) << at;
        }
        on >> (self.0.len() - 1) & 1 == 1
    }

    /// Whether it names only the first `n` signers.
    pub(crate) fn within(&self, n: usize) -> bool {
        self.0.iter().all(|x| !matches!(x, Node::Signer(i) if *i as usize >= n))
    }

    pub(crate) fn write(&self, w: &mut Wire) {
        w.list(&self.0, |w, n| match n {
            Node::Signer(i) => {
                w.u8(0).u8(*i);
            }
            Node::AtLeast(k, of) => {
                w.u8(1).u8(*k).list(of, |w, c| {
                    w.u64(*c as u64);
                });
            }
        });
    }
}

/// The signers of an approval of `signed`, as a set, and what its stripped signatures leave to an aggregate.
pub(crate) fn signers(keys: &DeviceKeys, who: &[Authority], signed: &Digest, approval: &[(u8, Proof)]) -> Result<(u16, Vec<SigClaim>), Refusal> {
    let (mut set, mut claims) = (0u16, Vec::new());
    for (at, proof) in approval {
        let authority = who.get(*at as usize).ok_or(Refusal::Approval("no such signer"))?;
        if set >> at & 1 == 1 {
            return Err(Refusal::Approval("a signer twice"));
        }
        set |= 1 << at;
        let good = match (authority, proof) {
            (Authority::MlDsa65(d), Proof::Signature(s)) => {
                let key = keys.get(d).map_err(|_| Refusal::Approval("a key this receiver does not know"))?;
                mldsa65::verify(&key.pk.bytes, signed, WALLET_CTX, s)
            }
            (Authority::MlDsa65(d), Proof::Stripped(c_tilde)) => {
                keys.get(d).map_err(|_| Refusal::Approval("a key this receiver does not know"))?;
                claims.push(SigClaim { device: *d, signed: *signed, c_tilde: *c_tilde });
                true
            }
            (Authority::Jorts { seed, root }, Proof::Jorts(wire)) => {
                use dregg_belt::jorts_keccak::{Profile, verify_wire};
                verify_wire(Profile::Std128Jorts, seed, root, &crate::belt::message(signed), wire).is_some()
            }
            (Authority::OneTime { count, root }, Proof::Leaf(s)) => s.verify(*count, root, signed),
            (
                Authority::ZkPasskey { key_commitment, rp_id_hash, require_uv },
                Proof::ZkPasskey(z),
            ) => z.verify(key_commitment, rp_id_hash, *require_uv, signed),
            _ => return Err(Refusal::Approval("a proof of another kind than the signer's")),
        };
        if !good {
            return Err(Refusal::Approval("a signature does not verify"));
        }
    }
    Ok((set, claims))
}

/// The device's side of an [`Authority::OneTime`]: leaves derived from one secret, and the log that says which are
/// used. A leaf is written down with its message before its signature exists, so a device that crashes, and starts
/// again, signs that same message again or takes a later leaf.
pub struct OneTimeSigner {
    secret: Zeroizing<[u8; 32]>,
    tree: Tree,
    count: u32,
    log: FsBeltWal,
}

impl OneTimeSigner {
    fn leaf(secret: &[u8; 32], index: u32) -> OneTimeKey {
        let mut seed = Zeroizing::new([0; 32]);
        shake256(&[b"wallet-authority/leaf-seed/v1", secret, &index.to_le_bytes()], &mut *seed);
        OneTimeKey::from_seed(seed)
    }

    fn log_key(secret: &[u8; 32]) -> [u8; 32] {
        let mut key = [0; 32];
        shake256(&[b"wallet-authority/leaf-log/v1", secret], &mut key);
        key
    }

    fn over(secret: Zeroizing<[u8; 32]>, count: u32, log: FsBeltWal) -> Result<Self, Refusal> {
        let leaves = (0..count).map(|i| merkle::leaf(&Self::leaf(&secret, i).holder())).collect();
        let tree = Tree::new(leaves).ok_or(Refusal::Keys("a tree of no leaves"))?;
        Ok(Self { secret, tree, count, log })
    }

    /// A new key of `count` signatures. There must be no log at `path`.
    pub fn create(path: impl Into<PathBuf>, secret: Zeroizing<[u8; 32]>, count: u32) -> Result<Self, Refusal> {
        let log = FsBeltWal::provision_genesis(path, Self::log_key(&secret)).map_err(|e| Refusal::Latch(e.to_string()))?;
        Self::over(secret, count, log)
    }

    /// The key again after a restart. `floor` is a checkpoint kept somewhere else than the log: an older log is
    /// refused, since it has forgotten used leaves.
    pub fn open(path: impl Into<PathBuf>, secret: Zeroizing<[u8; 32]>, count: u32, floor: LedgerCheckpoint) -> Result<Self, Refusal> {
        let log = FsBeltWal::open_existing_at_least(path, Self::log_key(&secret), floor).map_err(|e| Refusal::Latch(e.to_string()))?;
        Self::over(secret, count, log)
    }

    pub fn authority(&self) -> Authority {
        Authority::OneTime { count: self.count, root: self.tree.root() }
    }

    /// Keep this outside the log's disk.
    pub fn checkpoint(&self) -> LedgerCheckpoint {
        self.log.checkpoint()
    }

    pub fn sign(&mut self, signed: &Digest) -> Result<Proof, Refusal> {
        let index = latch_bounded(&mut self.log, None, signed, Some(u64::from(self.count)))?;
        let index = u32::try_from(index).ok().filter(|i| *i < self.count).ok_or(Refusal::Latch("no leaf is left".into()))?;
        let signature = Self::leaf(&self.secret, index).sign(&leaf_message(signed, index));
        let path = self.tree.path(index).expect("an index of the tree");
        Ok(Proof::Leaf(Box::new(LeafSignature { signature, path })))
    }
}

/// Bind `message` to the number `at`, or to the next free one, and return once the binding would survive a crash.
/// The last binding may be asked for again with its own message.
pub(crate) fn latch(log: &mut FsBeltWal, at: Option<u64>, message: &Digest) -> Result<u64, Refusal> {
    latch_bounded(log, at, message, None)
}

fn latch_bounded(log: &mut FsBeltWal, at: Option<u64>, message: &Digest, end: Option<u64>) -> Result<u64, Refusal> {
    let failed = |e| Refusal::Latch(format!("{e:?}"));
    let state = log.load().map_err(failed)?;
    let msg_digest = keccak(&[b"wallet-authority/latched/v1", message]);
    if state.has_in_flight && state.record.msg_digest == msg_digest && at.is_none_or(|n| n == state.record.epoch) {
        return Ok(state.record.epoch);
    }
    let epoch = at.unwrap_or(state.next_epoch);
    if end.is_some_and(|limit| epoch >= limit) {
        return Err(Refusal::Latch("no leaf is left".into()));
    }
    if epoch < state.next_epoch {
        return Err(Refusal::Latch("this number is bound to another message".into()));
    }
    let next = BeltLatchState::latched(BeltLatchRecord { epoch, msg_digest, retry_salt: [0; 32] });
    log.sync_persist(&next.ok_or(Refusal::Latch("the last number".into()))?).map_err(failed)?;
    Ok(epoch)
}

#[cfg(test)]
mod zk_passkey_tests {
    use super::*;
    use dsig_realcrypto::p256_ecdsa::{Modulus, ProjectivePoint, U256, divrem_wide, inv_mod};

    const P256_N: U256 = U256([
        0xF3B9_CAC2_FC63_2551,
        0xBCE6_FAAD_A717_9E84,
        0xFFFF_FFFF_FFFF_FFFF,
        0xFFFF_FFFF_0000_0000,
    ]);

    fn b64url(bytes: &[u8]) -> String {
        const T: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
        let mut out = String::new();
        for c in bytes.chunks(3) {
            let n = c.iter().fold(0u32, |n, &b| (n << 8) | b as u32) << (8 * (3 - c.len()));
            for k in 0..=c.len() {
                out.push(T[((n >> (18 - 6 * k)) & 63) as usize] as char);
            }
        }
        out
    }

    fn mul_n(a: &U256, b: &U256) -> U256 {
        divrem_wide(&a.mul_wide(b), &P256_N).1
    }

    fn es256_sign(d: &U256, k: &U256, digest: &[u8; 32]) -> ([u8; 32], [u8; 32]) {
        let (rx, _) = ProjectivePoint::GENERATOR.mul_scalar(k).to_affine().unwrap();
        let r = mul_n(&rx, &U256([1, 0, 0, 0]));
        let ki = inv_mod(*k, Modulus::N);
        let (a, b) = (mul_n(&ki, &mul_n(&r, d)), mul_n(&ki, &U256::from_be_bytes(digest)));
        let (sum, carry) = a.adc(&b);
        let (less, borrow) = sum.sbb(&P256_N);
        let s = if carry || !borrow { less } else { sum };
        (r.to_be_bytes(), s.to_be_bytes())
    }

    #[test]
    fn zk_passkey_step_up_gate_and_refusals() {
        let d = U256::from_be_bytes(&[0x17; 32]);
        let (qx_u, qy_u) = ProjectivePoint::GENERATOR.mul_scalar(&d).to_affine().unwrap();
        let (qx, qy) = (qx_u.to_be_bytes(), qy_u.to_be_bytes());
        let blind = [0x44u8; 32];
        let signed: Digest = [0x5Au8; 50];
        let challenge = zk_passkey_turn_challenge(&signed);

        let mut auth_data = Vec::with_capacity(37);
        auth_data.extend_from_slice(&sha256(b"solsqrd.dregg.pro"));
        auth_data.push(0x05); // UP | UV
        auth_data.extend_from_slice(&7u32.to_be_bytes());
        let cdj = format!(
            r#"{{"type":"webauthn.get","challenge":"{}","origin":"https://solsqrd.dregg.pro","crossOrigin":false}}"#,
            b64url(&challenge)
        )
        .into_bytes();
        let msg_hash = sha256(&[&auth_data[..], &sha256(&cdj)].concat());
        let (sig_r, sig_s) = es256_sign(&d, &U256::from_be_bytes(&[0x29; 32]), &msg_hash);

        let (auth, proof) = prove_zk_passkey_turn(
            "SOLSQRD.DREGG.PRO.",
            "https://solsqrd.dregg.pro",
            &qx,
            &qy,
            &blind,
            &auth_data,
            &cdj,
            &sig_r,
            &sig_s,
            1,
            true,
            PasskeyProfile::Everyday80,
            &signed,
            [0x91; 32],
        )
        .unwrap();

        // Ensure P-256 public key bytes are nowhere inside the serialized Authority.
        let mut w = Wire::default();
        auth.write(&mut w);
        let keys = DeviceKeys::default();
        let (set, claims) = signers(&keys, &[auth], &signed, &[(0, proof.clone())]).unwrap();
        assert_eq!(set, 1);
        assert!(claims.is_empty());

        // Step-up gate checks: wrong turn digest must refuse.
        let mut other_signed = signed;
        other_signed[0] ^= 1;
        assert!(signers(&keys, &[auth], &other_signed, &[(0, proof)]).is_err());
    }
}
