// SPDX-License-Identifier: AGPL-3.0-or-later
//! The node admits signed operations in the existing Name envelope. Only
//! certified state can authorize a release. The WAL is never touched by a
//! draft, a speculative seal or replay.
use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD as B64};
use std::sync::OnceLock;
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::{Signature, VerifyingKey};
use oblivious_naming::{DirectoryRoot, remote::compact::CompactServer};
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::toprf::ToprfPublicParams;
use oblivious_naming::vpir::*;
use panzk_zkvm::solana_squared::oblivious_directory_account::{self as od, Judge as _};
use panzk_zkvm::solana_squared::step;
use pqtr_sched::Tag;
use serde::{Serialize, Deserialize};
use serde_json::{Value, json};
use crate::wire::{PaidNote, ShieldedRecordWire};
use crate::config::decode_hex_exact;

use panzk_zkvm::solana_squared::step::closed::directory::Replay;
use panzk_zkvm::solana_squared::step::closing::directory::DirectoryMeta;

pub const MAGIC: &[u8; 8] = b"DRGNAM02";
/// Least price of a global handle's lease:
/// Solana's 0-byte account rent-exempt minimum (`890,880` lamports) so L1 treasury exits
/// are always claimable even into a fresh treasury account (`P4` / `D1`).
pub const MIN_DIRECTORY_LEASE_LAMPORTS: u64 = 890_880;
pub type Hash = [u8; 32];
pub type Digest = [u8; 50];

pub(crate) fn err(e: impl std::fmt::Debug) -> String { format!("{e:?}") }
pub(crate) fn bytes<const N: usize>(s: &str) -> Result<[u8; N], String> { decode_hex_exact("directory field", s) }
pub(crate) fn signed(pk: &Hash, msg: &Digest, sig: &str) -> Result<(), String> {
    VerifyingKey::from_bytes(pk).map_err(err)?.verify_strict(msg, &Signature::from_bytes(&bytes(sig)?)).map_err(err)
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Schedule {
    pub commitment: String,
    pub auth_pk: String,
}

/// Threshold handshake and record proof pins, signed once at configuration.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WebPolicy {
    pub threshold: usize,
    pub relay_hashes: Vec<String>,
    /// When present, pin DER roots and require pqtlsn-receipt/6 with
    /// ML-DSA-87 seat pins. Otherwise require ZTS1. Never try both.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub public_profile_roots: Option<Vec<String>>,
    pub earliest: u64,
    pub latest: u64,
}

impl WebPolicy {
    fn public_policy(&self, roots: &[String]) -> Result<panzk_zkvm::zktls_oracle::PublicProfilePolicy, String> {
        Ok(panzk_zkvm::zktls_oracle::PublicProfilePolicy {
            threshold: self.threshold,
            seats: self.relay_hashes.iter().map(|s| bytes(s)).collect::<Result<_, _>>()?,
            roots: roots.iter().map(|s| hex::decode(s).map_err(err)).collect::<Result<_, _>>()?,
            earliest: self.earliest, latest: self.latest,
        })
    }

    fn validate(&self) -> Result<(), String> {
        match &self.public_profile_roots {
            Some(roots) => self.public_policy(roots)?.check(),
            None => self.policy()?.check(),
        }.map_err(err)
    }

    fn policy(&self) -> Result<panzk_zkvm::zktls_oracle::ProfilePolicy, String> {
        Ok(panzk_zkvm::zktls_oracle::ProfilePolicy {
            threshold: self.threshold,
            relays: self.relay_hashes.iter().map(|s| bytes(s)).collect::<Result<_, _>>()?,
            earliest: self.earliest,
            latest: self.latest,
        })
    }
}

/// Proof that a public profile published the challenge. Redemption
/// discloses the origin, handle, lookup tag, policy salt and any HTTP fields
/// left unredacted. The challenge binds the record or the claim destination.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WebProof {
    pub origin: String,
    pub handle: String,
    pub tag: String,
    pub transcript: String,
}

pub fn web_challenge(message: &Digest) -> String {
    hex::encode(short_digest(b"solana-squared.web-challenge/v1", &[message]))
}

impl WebProof {
    fn endpoint(&self) -> Result<(WebOrigin, String, String, &'static [u8]), String> {
        use oblivious_naming::living::NameLocator;
        let handle = &self.handle;
        NameLocator::WebAttested { origin: self.origin.clone(), handle: handle.clone() }.validate().map_err(err)?;
        Ok(match self.origin.as_str() {
            "github.com" => (WebOrigin::Github(self.origin.clone()), "api.github.com".into(),
                format!("/users/{handle}"), b"bio"),
            "bsky.network" => (WebOrigin::BlueskyPds(self.origin.clone()), "public.api.bsky.app".into(),
                format!("/xrpc/app.bsky.actor.getProfile?actor={handle}"), b"description"),
            _ => (WebOrigin::Domain(self.origin.clone()), self.origin.clone(),
                format!("/.well-known/dregg/{handle}.json"), b"challenge"),
        })
    }

    pub(crate) fn verify(&self, setup: &Setup, key: &Digest, msg: &Digest) -> Result<Digest, String> {
        use panzk_zkvm::zktls_oracle::ZkTlsSessionTranscript;
        let (_, host, path, field) = self.endpoint()?;
        if *key != oblivious_naming::toprf::web_name_key(&self.origin, &self.handle, &bytes(&self.tag)?) {
            return Err("profile and directory key differ".into());
        }
        let pins = setup.web_policy()?;
        let raw = B64.decode(&self.transcript).map_err(err)?;
        if let Some(roots) = &pins.public_profile_roots {
            let transcript = panzk_zkvm::zktls_oracle::PqTlsnOracleTranscript { receipt: raw };
            pins.public_policy(roots)?.verify_get(&transcript, &host, &path, field, web_challenge(msg).as_bytes()).map_err(err)?;
            return Ok(transcript.wire_commitment());
        }
        let policy = pins.policy()?;
        let transcript = ZkTlsSessionTranscript::from_wire_bytes(&raw).map_err(err)?;
        policy.verify_get(&transcript, &host, &path, field, web_challenge(msg).as_bytes()).map_err(err)?;
        Ok(transcript.wire_commitment())
    }
}

pub(crate) struct VerifiedOrigin { pin: Hash, request: Hash }

impl OriginVerifier for VerifiedOrigin {
    fn pin(&self) -> Hash { self.pin }

    fn verify_authorization(&self, req: &ModeEClaimRequest) -> Result<(), SilentPreOnboardError> {
        if !req.zk_witness.notary_signature.is_empty() || req.authorization_digest() != self.request {
            return Err(SilentPreOnboardError::PolicyProofRejected("mismatched web claim"));
        }
        Ok(())
    }
}

fn is_zero_u64(v: &u64) -> bool {
    *v == 0
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lease {
    pub treasury: Hash,
    pub lamports: u64,
    pub slots: u64,
    #[serde(default, skip_serializing_if = "is_zero_u64")]
    pub grace_slots: u64,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Setup {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lease: Option<Lease>,
    pub authority: Hash,
    /// Omit to disable WebAttested registrations and silent gifts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub web: Option<WebPolicy>,
    pub toprf_key_commit: String,
    pub params: String,
    pub threshold: usize,
    pub schedules: Vec<Schedule>,
}

impl Setup {
    fn web_policy(&self) -> Result<&WebPolicy, String> {
        self.web.as_ref().ok_or_else(|| "no web transcript policy".into())
    }

    pub fn message(&self, scope: &Hash) -> Digest {
        digest50_framed(b"solana-squared.directory-setup/v3", &[scope, &serde_json::to_vec(self).unwrap()])
    }

    pub fn committee(&self) -> Result<Option<ToprfPublicParams>, String> {
        let pin = bytes(&self.toprf_key_commit)?;
        if self.params.is_empty() && pin == [0; 50] { return Ok(None); }
        #[cfg(test)]
        COMMITTEE_DECODES.set(COMMITTEE_DECODES.get() + 1);
        ToprfPublicParams::from_pinned_bytes(&hex::decode(&self.params).map_err(err)?, &pin)
            .map(Some).ok_or_else(|| "invalid TOPRF commitment".into())
    }
}

/// Manifest pins enforced on `Op::Configure` and state validation when present.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct ManifestPins {
    pub toprf_key_commit: Option<Digest>,
    pub epoch: u64,
    pub lease: Option<Lease>,
    pub receipt_roster: Option<Hash>,
}

impl ManifestPins {
    pub(crate) fn from_manifest(m: &crate::config::NetworkManifest) -> Result<Self, String> {
        let toprf_key_commit = m
            .directory_toprf_key_commit_hex
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .map(bytes::<50>)
            .transpose()?;
        let receipt_roster = m
            .directory_receipt_roster_hex
            .as_deref()
            .filter(|s| !s.trim().is_empty())
            .map(bytes::<32>)
            .transpose()?;
        Ok(Self {
            toprf_key_commit,
            epoch: m.directory_epoch,
            lease: m.directory_lease.clone(),
            receipt_roster,
        })
    }

    pub(crate) fn check(&self, setup: &Setup) -> Result<(), String> {
        let committee = setup.committee()?;
        let epoch = committee.as_ref().map_or(0, |p| p.epoch());
        let roster = committee.as_ref().and_then(crate::cli::directory_receipt_roster);
        self.check_resolved(setup, epoch, roster)
    }

    pub(crate) fn check_resolved(&self, setup: &Setup, epoch: u64, roster: Option<Hash>) -> Result<(), String> {
        if let Some(pin) = self.toprf_key_commit {
            if bytes::<50>(&setup.toprf_key_commit)? != pin {
                return Err("directory setup TOPRF commitment differs from manifest pin".into());
            }
        }
        if self.epoch != 0 && epoch != self.epoch {
            return Err("directory setup epoch differs from manifest pin".into());
        }
        if let Some(lease) = &self.lease {
            if setup.lease.as_ref() != Some(lease) {
                return Err("directory setup lease differs from manifest pin".into());
            }
        }
        if let Some(expected) = self.receipt_roster {
            if roster != Some(expected) {
                return Err("directory setup receipt roster differs from manifest pin".into());
            }
        }
        Ok(())
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Lock {
    pub gate: Hash,
    pub incarnation: u64,
    pub tag: String,
    pub policy: String,
    pub ciphertext: String,
    pub seed_commit: Hash,
    pub published: Vec<String>,
    pub note: PaidNote,
    pub memo: Hash,
    /// First refundable ledger slot. Omitted on original perpetual invoices.
    /// The gate signature and the funded address both bind these terms.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub expires_at: Option<u64>,
}

/// Wallet-side derivation only. Use a fresh 32-byte seed for each gift.
/// The depositor and the beneficiary can each reconstruct the discovery
/// ciphertext without publishing the seed or the spend key to the node.
pub struct Gift {
    pub gate: ed25519_dalek::SigningKey,
    pub spend: Hash,
    pub wallet: dsig_realcrypto::mlkem_diversified::Wallet,
    pub note: PaidNote,
    pub memo: Hash,
    pub discovery: ShieldedRecordWire,
}

impl Gift {
    pub fn derive(scope: &Hash, seed: &Hash, value: u64) -> Result<Self, String> {
        use dsig_realcrypto::mlkem_diversified::Wallet;
        use dreggference_wire::pool5::pool5_pk_prf;
        use panzk_zkvm::solana_squared::{NATIVE, shielded_amm, evm_onboarding::memo_digest};
        let key = |part: &[u8]| short_digest(b"solana-squared.silent-gift/v2", &[part, scope, seed, &value.to_le_bytes()]);
        let gate = ed25519_dalek::SigningKey::from_bytes(&key(b"gate"));
        let spend = key(b"spend");
        let wallet = Wallet::from_seed(&key(b"discovery"), &pool5_pk_prf(&spend));
        let recipient = wallet.address(&wallet.index(&[1; 8]));
        let (n, r) = shielded_amm::pay_to(&recipient, NATIVE, value, &key(b"encapsulation"))?;
        Ok(Self {
            gate, spend, wallet,
            note: PaidNote { asset: NATIVE, amount: value, owner_hex: hex::encode(n.owner_root), salt_hex: hex::encode(n.salt) },
            memo: memo_digest(&r.kem[..], &r.body),
            discovery: ShieldedRecordWire { leaf_index: 0, commitment_hex: hex::encode(r.cm), ciphertext_hex: hex::encode(&r.kem[..]), body_hex: hex::encode(r.body), sealed_hex: None },
        })
    }
}

impl Lock {
    /// A gift's depositor keeps the seed until approval or refund. Before
    /// approval only the depositor has the fixed note's discovery and spend
    /// keys. Its owner root is the sender address on the release board.
    pub fn refund_terms(&self) -> Result<Option<RefundTerms>, String> {
        let Some(expires_at) = self.expires_at else { return Ok(None) };
        Ok(Some(RefundTerms { sender: self.note.note()?.owner_root, expires_at }))
    }

    pub fn anchor(&self) -> Result<SilentPreOnboardAnchor, String> {
        let ct = hex::decode(&self.ciphertext).map_err(err)?;
        if ct.is_empty() { return Err("no encrypted seed".into()); }
        let mut ct_da_digest = [0; 32];
        dsig_field::keccak::turboshake256(&[b"DRGPONB/CT-DA/v2".as_slice(), &ct].concat(), 0x1f, &mut ct_da_digest);
        Ok(SilentPreOnboardAnchor {
            slot_tag: Tag::decode(&hex::decode(&self.tag).map_err(err)?).map_err(err)?,
            claim_policy_commit: bytes(&self.policy)?, ct_da_digest, drgpool5_note_cm: self.seed_commit, value: self.note.amount,
        })
    }

    pub fn message(&self, scope: &Hash) -> Digest {
        digest50_framed(b"solana-squared.preonboard-lock/v2", &[scope, &serde_json::to_vec(self).unwrap()])
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Approval {
    pub gate: Hash,
    pub incarnation: u64,
    pub tag: String,
    pub policy: String,
    pub ek_r: String,
    pub principal: Hash,
    pub nf: Hash,
    pub ct_da_digest: Hash,
    pub note_cm: Hash,
    pub fact: Hash,
    /// Revealed only at redemption to match the verified public profile
    /// to the sender's previously hidden origin and handle.
    pub policy_salt: Hash,
    pub proof: String,
    pub name_key: String,
    pub web: WebProof,
}

impl Approval {
    pub fn request(&self) -> Result<ModeEClaimRequest, String> {
        Ok(ModeEClaimRequest {
            gate_key: self.gate, incarnation: self.incarnation,
            slot_tag: Tag::decode(&hex::decode(&self.tag).map_err(err)?).map_err(err)?,
            ct_da_digest: self.ct_da_digest, note_cm: self.note_cm,
            claim_policy_commit: bytes(&self.policy)?, ek_r: bytes(&self.ek_r)?,
            new_principal_pin: self.principal, claim_nullifier: self.nf,
            zk_witness: PreOnboardZkWitness { notary_fact_digest: self.fact,
                notary_signature: vec![], proof_bytes: B64.decode(&self.proof).map_err(err)? },
        })
    }

    pub fn message(&self, scope: &Hash) -> Result<Digest, String> {
        Ok(digest50_framed(b"solana-squared.preonboard-authorization/v2",
            &[scope, &self.request()?.authorization_digest(), &bytes::<50>(&self.name_key)?]))
    }

    pub(crate) fn verifier(&self, scope: &Hash, setup: &Setup) -> Result<VerifiedOrigin, String> {
        let request = self.request()?;
        let (origin, ..) = self.web.endpoint()?;
        let opening = SilentPreOnboardPolicy::new(origin, &self.web.handle, self.policy_salt).map_err(err)?;
        if opening.claim_policy_commit() != request.claim_policy_commit
            || opening.derive_notary_fact_digest(&self.nf, &self.principal, &derive_ek_r_digest(&request.ek_r)) != self.fact {
            return Err("web identity differs from the locked policy".into());
        }
        let message = self.message(scope)?;
        let wire = self.web.verify(setup, &bytes(&self.name_key)?, &message)?;
        Ok(VerifiedOrigin {
            pin: short_digest(b"solana-squared.web-approval/v1", &[&setup.message(scope), &message, &wire]),
            request: request.authorization_digest(),
        })
    }
}

/// Optional atomic one-time key rollover paired with a direct L2 [`LeasePayment`].
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeaseKeyChange {
    pub next: String,
    pub auth: String,
}

/// Atomic 2-leg `[payer, directory]` + 1-exit `StepBook` payment accompanying a direct
/// `POST /names/v2/submit` global-handle registration (`F3` / `F6(b)`) or paid renewal (`F6(a)`).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeasePayment {
    pub payer: String,
    pub pay_salt_seed: String,
    pub auth: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub change: Option<LeaseKeyChange>,
    pub until: u64,
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Op {
    Configure { setup: Setup, signature: String },
    Register {
        record: String,
        signature: String,
        attestation: Option<String>,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        lease_payment: Option<LeasePayment>,
    },
}

impl Op {
    /// The operation in a file that `keygen` wrote.
    pub(crate) fn from_file(f: &std::path::Path) -> Result<Self, String> {
        let b = std::fs::read(f).map_err(|e| format!("{}: {e}", f.display()))?;
        serde_json::from_slice(&b).map_err(|e| format!("{}: {e}", f.display()))
    }

    pub fn encode(&self) -> Vec<u8> {
        [MAGIC.as_slice(), &serde_json::to_vec(self).unwrap()].concat()
    }

    pub fn decode(b: &[u8]) -> Result<Self, String> {
        if b.len() > MAX_TX_BYTES { return Err("directory operation too large".into()); }
        serde_json::from_slice(b.strip_prefix(MAGIC).ok_or("not a v2 directory operation")?).map_err(err)
    }
}

/// What the owner of a new record signs. Whoever tells the owner the record's bytes signs those bytes and no others.
pub fn registration_message(scope: &Hash, record: &[u8]) -> Digest {
    digest50_framed(b"solana-squared.living-record/v2", &[scope, record, &[]])
}

pub(crate) fn header(record: &[u8]) -> Result<CompactRecordHeaderRow, String> {
    let (b, blob) = record.split_at_checked(COMPACT_RECORD_ROW_BYTES).ok_or("short living record")?;
    let h = CompactRecordHeaderRow::from_bytes(b).map_err(err)?;
    let inline = &h.inline_aead_ct;
    let valid = if h.flags == ROW_FLAG_LIVING_RECORD {
        let n = u32::from_le_bytes(inline[..4].try_into().unwrap()) as usize;
        blob.is_empty() && h.blob_digest == [0; 32] && matches!(n, 64 | 128) && inline[n+4..].iter().all(|b| *b == 0)
    } else {
        h.flags == (ROW_FLAG_HAS_BLOB | ROW_FLAG_LIVING_RECORD) && inline.iter().all(|b| *b == 0)
            && blob.len() > 128 && blob.len() % 64 == 0 && blob.len() <= oblivious_naming::living::MAX_LIVING_RECORD_BYTES + 64
            && h.blob_digest == CapabilityBlobStore::compute_digest(blob)
    };
    if !valid || h.present != 1 || h.mode_tag > 3 || h.record_seq == 0 { return Err("invalid living header or blob".into()); }
    Ok(h)
}

/// The principal signs the initial registration and custody account creation
/// under this context. The wire is hex(public key || signature || opening).
/// The opening is empty for handles, web names and all updates.
pub const OWNER_CONTEXT: &[u8] = b"solana-squared.directory-owner/v3";
pub(crate) fn owner_signed(pin: &Hash, msg: &Digest, sig: &str) -> Result<(), String> {
    use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};
    let bytes = hex::decode(sig).map_err(err)?;
    let (pk, signature) = bytes.split_at_checked(MLDSA44_PK_LEN).ok_or("short owner key")?;
    if signature.len() != MLDSA44_SIG_LEN || oblivious_naming::principal_pin(pk) != *pin
        || !mldsa44_verify(pk, msg, OWNER_CONTEXT, signature) {
        return Err("invalid principal signature".into());
    }
    Ok(())
}

pub fn home(scope: &Hash) -> Digest {
    digest50_framed(b"solana-squared.directory-home/v3", &[scope])
}

pub mod answer;

/// Open the owner signature and extract the exact certificate the bound
/// directory program checks. Admission and the escrow witness share this
/// decoder. Decoding alone never establishes that a certificate is valid.
fn certificate(r: &od::Registration, message: &Digest, sig: &str, attest: Option<&str>) -> Result<Vec<u8>, String> {
    use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
    const SIGNED: usize = MLDSA44_PK_LEN + MLDSA44_SIG_LEN;
    Ok(match r.mode {
        od::Mode::ScopedSecret => {
            if attest.is_some() { return Err("unexpected locator attestation".into()); }
            let (owner, opening) = sig.split_at_checked(2 * SIGNED).ok_or("short principal signature")?;
            owner_signed(&r.owner_pin, message, owner)?;
            let opening = hex::decode(opening).map_err(err)?;
            if opening.len() != SIGNED { return Err("the scope does not authorize this name".into()); }
            let (pk, by) = opening.split_at(MLDSA44_PK_LEN);
            od::NotarylessJudge::encode_scoped_secret(pk, by)
        }
        od::Mode::ScopedPublic => {
            if attest.is_some() { return Err("unexpected locator attestation".into()); }
            let raw_sig = hex::decode(sig).map_err(err)?;
            if raw_sig.len() != SIGNED + 50 { return Err("the scope does not authorize this name".into()); }
            let (pk, rest) = raw_sig.split_at(MLDSA44_PK_LEN);
            let (by, path) = rest.split_at(MLDSA44_SIG_LEN);
            if oblivious_naming::principal_pin(pk) != r.owner_pin { return Err("invalid principal signature".into()); }
            od::NotarylessJudge::encode_scoped_public(pk, by, path.try_into().expect("50 bytes"))
        }
        od::Mode::GlobalHandle => {
            let (owner, opening) = sig.split_at_checked(2 * SIGNED).ok_or("short principal signature")?;
            owner_signed(&r.owner_pin, message, owner)?;
            if !opening.is_empty() { return Err("unexpected scoped opening".into()); }
            let token = hex::decode(attest.ok_or("missing blind evaluation token")?).map_err(err)?;
            od::NotarylessJudge::encode_global_handle(&token)
        }
        od::Mode::WebAttested => return Err("web registration requires the web receiver".into()),
    })
}

fn registration(scope: &Hash, raw: &[u8]) -> Result<od::Registration, String> {
    let h = header(raw)?;
    let msg = registration_message(scope, raw);
    let mode = [od::Mode::ScopedSecret, od::Mode::ScopedPublic, od::Mode::GlobalHandle, od::Mode::WebAttested][h.mode_tag as usize];
    Ok(od::Registration {
        name_key: h.name_key, mode, owner_pin: h.owner_principal_commit,
        ciphertext_digest: h.living_ciphertext_digest(&raw[COMPACT_RECORD_ROW_BYTES..]).map_err(err)?,
        blob_digest: h.blob_digest, lease_expiry: h.lease_expiry,
        fee_nullifier: short_digest(b"solana-squared.name-use/v2", &[&msg]),
    })
}

/// The complete statement a web proof must authorize.
pub fn locator_message(scope: &Hash, top: &Digest, raw: &[u8]) -> Result<Digest, String> {
    Ok(registration(scope, raw)?.statement(&home(scope), top))
}

/// Sign the replacement (including its new owner pin) with the current
/// owner's key under od::UPDATE_CONTEXT.
pub fn update(scope: &Hash, raw: &[u8]) -> Result<od::Update, String> {
    let r = registration(scope, raw)?;
    Ok(od::Update { name_key: r.name_key, seq: header(raw)?.record_seq, owner_pin: r.owner_pin,
        ciphertext_digest: r.ciphertext_digest, blob_digest: r.blob_digest, lease_expiry: r.lease_expiry })
}

struct Clock(Digest);
impl od::Judge for Clock {
    fn home(&self) -> Digest { self.0 }
    fn certified_key(&self, _: &Digest, _: &Digest, _: &[u8]) -> Option<(od::Mode, Digest)> { None }
}

/// What a reader takes from the directory of a settled state: the committee, and the state that the records of a snapshot have to be of.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pins {
    pub descriptor: Hash,
    pub root: DirectoryRoot,
    pub directory: Digest,
    pub committee: Digest,
}

impl Pins {
    /// Read [`Names::view`] against `state`, the commitment of the directory's account, which the caller has opened under a settled root. The hash of the snapshot is what the node says:
    /// whoever takes a snapshot compares its records with `directory`.
    pub fn read(view: &Value, scope: &Hash, state: &[u8; 50]) -> Result<Self, String> {
        let v = &view["v2"];
        let get = |key: &str| v[key].as_str().ok_or_else(|| format!("missing {key}"));
        let raw: [u8; od::PREIMAGE] = bytes(get("preimage")?)?;
        let mut directory = [0; 50];
        dsig_field::keccak::turboshake256(&raw, 0x1f, &mut directory);
        let at = 15 + 4 * 50;
        let committee: Digest = raw[at..at + 50].try_into().expect("50 bytes");
        if !raw.starts_with(b"DRGDIR/STATE/v3") || scope != &bytes::<32>(get("scope")?)? {
            return Err("wrong directory or instance".into());
        }
        super::bound::opened(&view["boundFrame"], scope, &directory, &committee, state)?;
        let root = DirectoryRoot::from_bytes(&hex::decode(get("root")?).map_err(err)?).ok_or("invalid compact root")?;
        if &root.directory_scope != scope { return Err("wrong compact directory".into()); }
        Ok(Self { descriptor: bytes(get("snapshot")?)?, root, directory, committee })
    }
}

/// Slots that a registration by L1's queue may be sealed ahead of the next. Its owner signs the slot when the upload is sent, and cannot know how many names register before its last
/// part is taken in: sealed for the next slot alone, one registration by anybody ended it. Whoever would end it now registers as many names as it is ahead, in the batches before that
/// one. The bound keeps one registration from using up the numbers.
pub const AHEAD: u64 = 1 << 32;

/// How an operation came: in a batch, or by L1's queue; and whether its payer signed for the lease. A paid operation is one transaction with the payment, so a name that is taken costs
/// nothing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Came {
    Batch = 0,
    DirectPaid = 1,
    L1 = 2,
    OrderedPaid = 3,
}

impl Came {
    /// By L1's queue.
    fn ordered(self) -> bool {
        matches!(self, Came::L1 | Came::OrderedPaid)
    }

    /// Through the account's own queue, which answers a name that is taken with a receipt. A paid one needs none: its transaction does not happen.
    fn forced(self) -> bool {
        self == Came::L1
    }

    fn paid(self) -> bool {
        matches!(self, Came::DirectPaid | Came::OrderedPaid)
    }

    fn read(b: u8) -> Option<Self> {
        [Came::Batch, Came::DirectPaid, Came::L1, Came::OrderedPaid].into_iter().find(|c| *c as u8 == b)
    }
}

/// One executed `DirectoryEdit` transition captured for bound-key lane-18 proving.
pub(crate) struct RecordedEdit {
    pub before_dir: od::Directory,
    pub after_dir: od::Directory,
    pub before_meta: DirectoryMeta,
    pub after_meta: DirectoryMeta,
    pub replay: Replay,
    pub action: od::Action,
    /// Statement bound into `lease_paid_tx` on paid global registrations (`F3`/`F6(b)`)
    /// or paid grace renewals (`F6(a)`).
    pub paid_stmt: Option<Digest>,
}

/// The two inputs to `Setup::committee` and its validated result. The roster
/// digest belongs to these same keys. No authorization decision is cached.
struct Committee {
    pin: String,
    params: String,
    public: ToprfPublicParams,
    roster: OnceLock<Option<Hash>>,
}

#[derive(Clone)]
pub struct State {
    pub setup: Option<Setup>,
    pub machine: od::Directory,
    pub records: Vec<Vec<u8>>,
    next_slot: u64,
    log: Vec<(u64, Came, Arc<[u8]>)>,
    pub(crate) bound_v2_chain: Root,
    pub(crate) bound_meta_slot: u64,
    pins: OnceLock<Result<(Hash, DirectoryRoot), String>>,
    committee: Arc<OnceLock<Arc<Committee>>>,
    closed: Closed,
}

/// A state as its batch leaves it when it closes in one slot, with its pins,
/// kept beside the state it closes. A copy of a state starts without one: it
/// is copied to be changed.
#[derive(Default)]
struct Closed(std::sync::Mutex<Option<(u64, Arc<State>)>>);

impl Clone for Closed {
    fn clone(&self) -> Self { Self::default() }
}

#[cfg(test)]
thread_local! {
    static COMMITTEE_DECODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    pub(crate) static WATCH_INSERT: std::cell::Cell<Option<Box<dyn FnOnce(&od::Directory, &panzk_zkvm::solana_squared::step::closed::directory::Replay)>>> =
        const { std::cell::Cell::new(None) };
    pub(crate) static CHANGE_DRAIN_WORD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl State {
    /// The directory that the ledger begins with, which nobody has set up.
    pub(crate) fn genesis(machine: od::Directory) -> Self {
        Self {
            setup: None, machine, records: vec![], next_slot: 0, log: vec![], bound_v2_chain: step::ZERO, bound_meta_slot: 0,
            pins: OnceLock::new(), committee: Arc::default(), closed: Closed::default(),
        }
    }

    /// Pin checking and application parse separate copies of the operation.
    /// Share one entry across trial clones, even when the batch does not fit.
    /// Only the genesis committee can occupy it. A different input always
    /// goes through the original decoder, including its errors and empty case.
    fn committee(&self, setup: &Setup) -> Result<Option<Arc<Committee>>, String> {
        if let Some(c) = self.committee.get() {
            if c.pin == setup.toprf_key_commit && c.params == setup.params {
                return Ok(Some(c.clone()));
            }
        }
        let Some(public) = setup.committee()? else { return Ok(None) };
        let c = Arc::new(Committee {
            pin: setup.toprf_key_commit.clone(),
            params: setup.params.clone(),
            public,
            roster: OnceLock::new(),
        });
        if self.machine.toprf_key() == c.public.key_commit() && self.machine.epoch == c.public.epoch() {
            // Another trial may have filled the cell. Return our own checked result.
            let _ = self.committee.set(c.clone());
        }
        Ok(Some(c))
    }

    pub(crate) fn check_setup_pins(&self, pins: &ManifestPins, setup: &Setup) -> Result<(), String> {
        let committee = self.committee(setup)?;
        let epoch = committee.as_ref().map_or(0, |c| c.public.epoch());
        let roster = committee.as_ref().and_then(|c| {
            *c.roster.get_or_init(|| crate::cli::directory_receipt_roster(&c.public))
        });
        pins.check_resolved(setup, epoch, roster)
    }

    /// Check the configured directory against the current manifest.
    pub(crate) fn check_manifest_pins(&self, pins: &ManifestPins) -> Result<(), String> {
        let Some(setup) = self.setup.as_ref() else { return Ok(()) };
        if pins.toprf_key_commit.is_none() && pins.epoch == 0 && pins.lease.is_none() && pins.receipt_roster.is_none() {
            return Ok(());
        }
        self.check_setup_pins(pins, setup)
    }

    /// Canonical bound-account `DirectoryMeta` matching `DirectoryEditChild.lean`.
    /// Note: `SealBatch` advances `machine.slot()` without mutating `DirectoryMeta`
    /// (`metadata[0] == metadata[1]`), so `meta_slot` tracks `bound_meta_slot` (updated
    /// on every `DirectoryEdit`, preserved across `SealBatch` per B1).
    pub(crate) fn bound_meta(&self) -> DirectoryMeta {
        let mut m = DirectoryMeta::of_directory(&self.machine, 0, step::ZERO, self.bound_v2_chain);
        m.meta_slot = self.bound_meta_slot;
        m
    }

    /// Reconstruct the pinned certifying TOPRF receipt-key roster from `self.setup`.
    pub(crate) fn receipt_roster(&self) -> Result<od::ReceiptRoster, String> {
        let Some(setup) = self.setup.as_ref() else {
            return Ok(od::ReceiptRoster::EMPTY);
        };
        let Some(c) = self.committee(setup)? else {
            return Ok(od::ReceiptRoster::EMPTY);
        };
        if !c.public.certifies() {
            return Ok(od::ReceiptRoster::EMPTY);
        }
        od::ReceiptRoster::from_params(&c.public)
            .ok_or_else(|| "invalid certifying TOPRF receipt roster".into())
    }

    /// Proposer, member, script replay and snapshot restoration all use
    /// this path. Only a checked candidate becomes the live machine.
    fn step_recorded(
        &mut self,
        judge: &impl od::Judge,
        action: &od::Action,
        paid_stmt: Option<Digest>,
        edits: &mut Vec<RecordedEdit>,
    ) -> Result<Option<od::Receipt>, String> {
        let before_dir = self.machine.clone();
        let before_meta = self.bound_meta();
        let replay = Replay::new(&self.machine, judge, action)?;
        #[cfg(test)]
        let replay = {
            let mut replay = replay;
            if matches!(action, od::Action::Register(..) | od::Action::DrainForced(_)) {
                if let Some(check) = WATCH_INSERT.take() { check(&self.machine, &replay); }
            }
            if matches!(action, od::Action::DrainForced(_)) && CHANGE_DRAIN_WORD.replace(false) {
                replay.witness[12] ^= 1; // selected refusal
            }
            replay
        };
        let is_seal = matches!(action, od::Action::SealBatch(_));
        if !is_seal {
            let edit_dg: Option<Root> = {
                let (_, opening) = replay.opening()?;
                (opening.len() == 28).then(|| opening[16..20].try_into().unwrap())
            };
            let mut next_dir = before_dir.clone();
            let receipt = next_dir.step(judge, action).map_err(err)?;
            if let Some(dg) = edit_dg {
                self.bound_v2_chain = step::h(self.bound_v2_chain, dg);
            }
            self.machine = next_dir;
            self.bound_meta_slot = self.machine.slot();
            let after_meta = self.bound_meta();
            edits.push(RecordedEdit {
                before_dir,
                after_dir: self.machine.clone(),
                before_meta,
                after_meta,
                replay,
                action: action.clone(),
                paid_stmt,
            });
            Ok(receipt)
        } else {
            let (after, receipt) = replay.verify()?;
            self.machine = after;
            Ok(receipt)
        }
    }

    /// Whether somebody has the name that `op` registers.
    pub(crate) fn has(&self, op: &[u8]) -> bool {
        let Ok(Op::Register { record, .. }) = Op::decode(op) else { return false };
        hex::decode(record).ok().and_then(|raw| header(&raw).ok()).is_some_and(|h| self.machine.entry_raw(&h.name_key).is_some())
    }

    pub fn expires(&self, slot: u64) -> bool {
        let prev = self.machine.slot();
        self.records.iter().any(|b| header(b).is_ok_and(|h| h.mode_tag == 2 && prev < h.lease_expiry && h.lease_expiry <= slot))
    }

    fn advance(&mut self, scope: &Hash, slot: u64, edits: &mut Vec<RecordedEdit>) -> Result<(), String> {
        // A second act or the seal at this slot has no new expiry to process.
        if self.machine.slot() == slot { return Ok(()); }
        self.step_recorded(&Clock(home(scope)), &od::Action::AdvanceClock(slot), None, edits)?;
        Ok(())
    }

    /// Register a name, replace one whose lease lapsed long ago, or change a record.
    fn register(&mut self, scope: &Hash, came: Came, record: &str, sig: &str, attest: Option<&str>, edits: &mut Vec<RecordedEdit>) -> Result<(), String> {
        let (forced, paid) = (came.forced(), came.paid());
        let raw = hex::decode(record).map_err(err)?;
        let h = header(&raw)?;
        let setup = self.setup.as_ref().ok_or("no directory setup")?;
        if h.mode_tag >= 2 && setup.params.is_empty() { return Err("missing TOPRF committee".into()); }
        let top = bytes(&setup.toprf_key_commit)?;
        let r = registration(scope, &raw)?;
        if r.mode == od::Mode::WebAttested {
            return Err(format!("a name attested by a web origin {}", super::NOT_BUILT));
        }
        let policy = setup.lease.as_ref().map_or(od::LeasePolicy::DISABLED, |l| od::LeasePolicy {
            treasury: key_of(&l.treasury),
            price: l.lamports,
            max_term: l.slots,
            grace_slots: l.grace_slots,
        });
        let grace_slots = policy.grace_slots;
        let existing_pos = self.records.iter().position(|b| header(b).is_ok_and(|x| x.name_key == h.name_key));
        let old_entry = self.machine.entry_raw(&r.name_key).cloned();
        let is_replacement = r.mode == od::Mode::GlobalHandle
            && h.record_seq > 1
            && attest.is_some()
            && old_entry.as_ref().is_some_and(|old| {
                old.seq.checked_add(1) == Some(h.record_seq)
                    && self.machine.is_lapsed_global(old, grace_slots)
            });

        let (at, slot) = if h.record_seq == 1 {
            (self.records.len(), self.next_slot)
        } else {
            let at = existing_pos.ok_or("no such registration")?;
            (at, header(&self.records[at])?.slot_idx)
        };
        // What L1 ordered was sealed before the names of the batches since: it may be ahead of the next slot, and the slots in between stay empty.
        let ahead = came.ordered() && h.record_seq == 1 && h.slot_idx.checked_sub(slot).is_some_and(|n| n <= AHEAD);
        // A duplicate ordered by L1 still earns a committed refusal receipt,
        // even if another upload has already occupied its proposed slot.
        let occupied = forced && self.machine.entry_raw(&h.name_key).is_some();
        if h.slot_idx != slot && !ahead && !occupied {
            return Err("seal for the current registration slot".into());
        }

        let dir_home = home(scope);
        let judge = od::NotarylessJudge::with_lease_and_roster(dir_home, policy, self.receipt_roster()?);

        if h.record_seq == 1 || is_replacement {
            let message = registration_message(scope, &raw);
            let stmt = r.statement(&dir_home, &top);
            if paid && r.mode != od::Mode::GlobalHandle { return Err("only global handles take a lease payment".into()); }
            // What the directory's program checks the registration by: a certificate over `stmt`, under the scope's key or of the committee.
            let certificate = certificate(&r, &message, sig, attest)?;
            if r.mode == od::Mode::GlobalHandle {
                let fee = setup.lease.as_ref().ok_or("global leases disabled")?;
                if !paid || h.lease_expiry <= self.machine.slot() || h.lease_expiry - self.machine.slot() > fee.slots {
                    return Err("global lease requires a paid lease payment and a bounded term".into());
                }
                let token = &certificate[1..];
                let c = self.committee(setup)?.ok_or("no issuance committee")?;
                if !oblivious_naming::toprf::GlobalToken::verify(&c.public, &r.name_key, &stmt, token) {
                    return Err("invalid global lease token".into());
                }
            }
            if !judge.certifies(&top, &r, &certificate) {
                return Err("the certificate does not authorize this name".into());
            }

            let paid_stmt = paid.then_some(stmt);
            if forced {
                let f = od::Forced { enqueued_slot: self.machine.slot(), of: r.clone(), payload_digest: od::Forced::digest(&certificate) };
                self.step_recorded(&judge, &od::Action::EnqueueForced(f, certificate.clone(), paid), paid_stmt, edits)?;
                if self.step_recorded(&judge, &od::Action::DrainForced(certificate), None, edits)?.is_some() {
                    // Keep the refusal in the account and replay log. It does
                    // not consume a record slot or publish a living row.
                    return Ok(());
                }
            } else {
                self.step_recorded(&judge, &od::Action::Register(r.clone(), certificate, paid), paid_stmt, edits)?;
            }
            if is_replacement {
                self.records[at] = raw;
            } else {
                if occupied && !self.machine.is_lapsed_global(old_entry.as_ref().unwrap(), grace_slots) {
                    return Err("inconsistent directory key index".into());
                }
                if let Some(pos) = existing_pos {
                    self.records[pos] = raw;
                } else {
                    self.next_slot = h.slot_idx.checked_add(1).ok_or("no more record slots")?;
                    self.records.push(raw);
                }
            }
            return Ok(());
        }

        // A change by the owner, or the paid renewal of a lease that has not lapsed for good.
        if forced {
            return Err("only a registration can be forced".into());
        }
        if attest.is_some() {
            return Err("name is still active or within its grace window and cannot be replaced yet".into());
        }
        let old = old_entry.ok_or("unknown living record")?;
        if old.mode != r.mode {
            return Err("cannot change the name mode".into());
        }
        if old.mode == od::Mode::GlobalHandle {
            if paid {
                let fee = setup.lease.as_ref().ok_or("global leases disabled")?;
                if self.machine.slot() > old.lease_expiry.saturating_add(grace_slots)
                    || r.lease_expiry <= self.machine.slot()
                    || r.lease_expiry > self.machine.slot().saturating_add(fee.slots)
                {
                    return Err("global renewal requires an active or in-grace handle and a bounded term".into());
                }
            } else {
                if old.lease_expiry <= self.machine.slot() {
                    return Err("cannot update an expired global handle without a paid renewal".into());
                }
                if r.lease_expiry != old.lease_expiry {
                    return Err("an owner update cannot change a paid lease".into());
                }
            }
        } else if paid {
            return Err("only global handles take a lease payment".into());
        }
        let upd = update(scope, &raw)?;
        let paid_stmt = paid.then(|| upd.digest(&dir_home));
        // The account checks the signer against the stored pin before installing the signed replacement.
        self.step_recorded(&judge, &od::Action::Update(upd, hex::decode(sig).map_err(err)?, paid), paid_stmt, edits)?;
        self.records[at] = raw;
        Ok(())
    }

    /// Run an operation on a private copy, and record each change of the directory for the claim that proves it.
    pub(crate) fn apply(&mut self, scope: &Hash, authority: &Hash, slot: u64, payload: &[u8], came: Came, edits: &mut Vec<RecordedEdit>) -> Result<(), String> {
        let op = Op::decode(payload)?;
        if op.encode() != payload { return Err("non-canonical directory operation".into()); }
        if came.ordered() && !matches!(op, Op::Register { .. }) { return Err("not a registration".into()); }
        match op {
            Op::Configure { setup, signature } => {
                if self.setup.is_some() || &setup.authority != authority { return Err("wrong directory authority or repeated setup".into()); }
                signed(authority, &setup.message(scope), &signature)?;
                if let Some(web) = &setup.web { web.validate()?; }
                if !setup.schedules.is_empty() { setup.web_policy()?; }
                let committee = self.committee(&setup)?;
                if let Some(lease) = &setup.lease {
                    if lease.treasury == [0; 32] || lease.lamports < MIN_DIRECTORY_LEASE_LAMPORTS || lease.slots == 0
                        || committee.as_ref().is_none_or(|c| !c.public.certifies()) {
                        return Err(format!("a global lease requires a treasury, a fee of {MIN_DIRECTORY_LEASE_LAMPORTS} lamports or more, a term and threshold TOPRF receipt keys"));
                    }
                }
                let epoch = committee.map_or(0, |c| c.public.epoch());
                if setup.schedules.len() > 128 || setup.threshold > setup.schedules.len()
                    || (setup.threshold == 0) != setup.schedules.is_empty() { return Err("invalid release quorum".into()); }
                let mut members = std::collections::BTreeSet::new();
                for s in &setup.schedules {
                    let c = decode_schedule_commitment_56(&bytes(&s.commitment)?);
                    if !members.insert(c.member) || c.count == 0 || hex::decode(&s.auth_pk).map_err(err)?.len() != 1952 {
                        return Err("bad release seat".into());
                    }
                }
                // The account's key names the committee from genesis.
                if self.machine.toprf_key() != &bytes(&setup.toprf_key_commit)? || self.machine.epoch != epoch {
                    return Err("the setup names another TOPRF committee or epoch than the network began with".into());
                }
                self.setup = Some(setup);
            }
            Op::Register { record, signature, attestation, lease_payment } => {
                self.advance(scope, slot, edits)?;
                // A replayed operation says itself how it was paid.
                if came.paid() != lease_payment.is_some() { return Err("an operation that is paid otherwise than it says".into()); }
                self.register(scope, came, &record, &signature, attestation.as_deref(), edits)?;
            }
        }
        self.append(slot, came, payload);
        Ok(())
    }

    fn append(&mut self, slot: u64, came: Came, payload: &[u8]) {
        self.log.push((slot, came, Arc::from(payload)));
        self.pins.take();
    }

    /// Close a batch: the seal moves the slot, and nothing of [`Self::bound_meta`].
    fn close(&mut self, scope: &Hash, slot: u64) -> Result<(), String> {
        self.step_recorded(&Clock(home(scope)), &od::Action::SealBatch(slot), None, &mut vec![])?;
        self.append(slot, Came::Batch, &[]);
        Ok(())
    }

    /// The state after its batch closes in `slot`, with its pins. It is made
    /// once for a state and a slot: by the act that produced the state, then
    /// read by every later act's trial seal and installed by the batch's own.
    pub(crate) fn closed(&self, scope: &Hash, slot: u64) -> Result<Arc<State>, String> {
        let mut kept = self.closed.0.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((_, state)) = kept.as_ref().filter(|(at, _)| *at == slot) {
            return Ok(state.clone());
        }
        let mut next = self.clone();
        next.close(scope, slot)?;
        if next.setup.is_some() {
            next.pins(scope)?;
        }
        let next = Arc::new(next);
        *kept = Some((slot, next.clone()));
        Ok(next)
    }

    /// The descriptor's hash and the compact root, from one pass over the
    /// records. The tables are checked to fit and compiled where they are served.
    fn pins(&self, scope: &Hash) -> Result<(Hash, DirectoryRoot), String> {
        self.pins.get_or_init(|| {
            let setup = self.setup.as_ref().ok_or("no directory setup")?;
            let committee = self.committee(setup)?;
            let d = CompactServer::describe(*scope, &self.machine.preimage(), committee.as_ref().map(|c| &c.public), &self.records).map_err(err)?;
            if d.state != self.machine.commitment() {
                return Err("compact records disagree with directory account".into());
            }
            Ok((sha256(&d.descriptor), d.root))
        }).clone()
    }

    /// The directory for whoever reads it. [`Pins::read`] opens it against the account; the records of a snapshot are the ones of `preimage`.
    pub fn metadata(&self, scope: &Hash, whole: bool) -> Result<Value, String> {
        let Some(setup) = self.setup.as_ref() else { return Ok(Value::Null) };
        let (descriptor, root) = self.pins(scope)?;
        let mut value = json!({
            "scope": hex::encode(scope),
            "slot": self.machine.slot(), "nextSlot": self.next_slot, "count": self.records.len(), "dirStateCommit": hex::encode(self.machine.commitment()),
            "preimage": hex::encode(self.machine.preimage()), "snapshot": hex::encode(descriptor), "root": hex::encode(root.to_bytes()),
            "web": setup.web.is_some(),
            "epoch": self.machine.epoch, "batchSeq": self.machine.batch_seq(), "queueHead": hex::encode(self.machine.queue_head()),
            "lease": setup.lease.as_ref().map(|l| json!({
                "treasury": l.treasury,
                "lamports": l.lamports.to_string(),
                "slots": l.slots.to_string(),
                "graceSlots": l.grace_slots.to_string(),
            })),
            "toprfKeyCommit": setup.toprf_key_commit,
            "gapBytes": COMPACT_GAP_ITEM_BYTES, "headerBytes": COMPACT_RECORD_ROW_BYTES,
        });
        if whole {
            value["setup"] = json!(setup);
            value["records"] = json!(self.records.iter().map(hex::encode).collect::<Vec<_>>());
        }
        Ok(value)
    }

    pub(super) fn write(&self, w: &mut BinWriter) {
        if self.log.is_empty() { return; }
        w.fixed(MAGIC);
        for (slot, came, bytes) in &self.log {
            w.u64(*slot);
            w.u8(*came as u8);
            w.bytes(bytes);
        }
    }

    /// Run the log again over the directory of genesis.
    pub(super) fn read(scope: &Hash, r: &mut BinReader<'_>, genesis: od::Directory) -> Option<Self> {
        let mut state = Self::genesis(genesis);
        if r.is_empty() { return Some(state); }
        if r.fixed::<8>()? != *MAGIC { return None; }
        while !r.is_empty() {
            let (slot, came, payload) = (r.u64()?, Came::read(r.u8()?)?, r.slice(MAX_TX_BYTES)?);
            if payload.is_empty() {
                if came != Came::Batch { return None; }
                state.close(scope, slot).ok()?;
            } else {
                let authority = match Op::decode(payload).ok()? {
                    Op::Configure { setup, .. } => setup.authority,
                    _ => state.setup.as_ref()?.authority,
                };
                state.apply(scope, &authority, slot, payload, came, &mut vec![]).ok()?;
            }
        }
        // Every batch leaves the directory at its slot, by its acts or by a seal.
        let (slot, _, payload) = state.log.last()?;
        if !payload.is_empty() && state.machine.slot() != *slot { return None; }
        if state.setup.is_some() {
            state.pins(scope).ok()?;
        }
        Some(state)
    }
}

impl Book {
    /// Run an operation, and have each change of the directory that it makes. `ordered` is whether L1's queue brought it: then it takes no room from the batch's own.
    pub(crate) fn v2(&mut self, names: &mut Arc<Names>, authority: &Hash, slot: u64, payload: &[u8], ordered: bool) -> Result<Vec<RecordedEdit>, String> {
        if !ordered { self.room()?; }
        let (configuring, paid) = match Op::decode(payload)? {
            Op::Configure { .. } => (true, false),
            Op::Register { lease_payment, .. } => (false, lease_payment.is_some()),
        };
        let came = match (ordered, paid) {
            (false, false) => Came::Batch,
            (false, true) => Came::DirectPaid,
            (true, false) => Came::L1,
            (true, true) => Came::OrderedPaid,
        };
        let mut edits = Vec::new();
        let mut next = (*names.v2).clone();
        next.apply(names.here(), authority, slot, payload, came, &mut edits)?;
        if !ordered && next.machine.receipts().len() != names.v2.machine.receipts().len() {
            return Err("registration refused".into());
        }
        // No act leaves a state its batch cannot close. A key or a sidecar that
        // the pinned tables cannot hold is refused here, with the act that
        // brings it, whether it registers or updates.
        let next = Arc::new(next);
        next.closed(names.here(), slot)?;
        Arc::make_mut(names).v2 = next;
        if configuring { self.setup_bytes = payload.len(); }
        self.v2_ops.push(payload.to_vec());
        if !ordered { self.acts += 1; }
        Ok(edits)
    }

    pub(crate) fn expire(&mut self, names: &Names, slot: u64) {
        self.v2_expiry = names.v2.expires(slot);
    }
}

#[test]
fn committee_is_shared_only_for_identical_inputs() {
    use ed25519_dalek::{Signer, SigningKey};
    use oblivious_naming::toprf::ToprfCommitteeSetup;

    let key = SigningKey::from_bytes(&[1; 32]);
    let scope = [2; 32];
    let public = ToprfCommitteeSetup::deal_deterministic(7, 2, 3, &[3; 32]).unwrap().public;
    let setup = Setup {
        authority: key.verifying_key().to_bytes(), lease: None, web: None,
        toprf_key_commit: hex::encode(public.key_commit()), params: hex::encode(public.to_bytes()),
        threshold: 0, schedules: vec![],
    };
    let pins = ManifestPins {
        toprf_key_commit: Some(*public.key_commit()), epoch: public.epoch(), lease: None,
        receipt_roster: crate::cli::directory_receipt_roster(&public),
    };
    let mut machine = od::Directory::genesis(*public.key_commit(), od::FORCE_WINDOW);
    machine.epoch = public.epoch();
    let state = State::genesis(machine);
    let message = setup.message(&scope);
    let payload = Op::Configure {
        setup: setup.clone(), signature: hex::encode(key.sign(&message).to_bytes()),
    }.encode();

    COMMITTEE_DECODES.set(0);
    for _ in 0..2 {
        // A discarded trial and its retry each parse the signed bytes afresh.
        let mut trial = state.clone();
        trial.check_setup_pins(&pins, &setup).unwrap();
        trial.apply(&scope, &setup.authority, 1, &payload, Came::Batch, &mut vec![]).unwrap();
        let closed = trial.closed(&scope, 1).unwrap();
        closed.check_manifest_pins(&pins).unwrap();
        assert_eq!(closed.receipt_roster().unwrap(), od::ReceiptRoster::from_params(&public).unwrap());
        assert_eq!(closed.setup.as_ref().unwrap().message(&scope), message);
        assert_eq!(Op::decode(&payload).unwrap().encode(), payload);
    }
    assert_eq!(COMMITTEE_DECODES.get(), 1);
    assert!(state.setup.is_none());

    // A pin alone cannot identify the submitted bytes, nor can the bytes
    // identify the submitted pin. Change each independently on a warm state.
    let mut changed = setup.clone();
    changed.params.replace_range(..2, "ff");
    assert_eq!(state.check_setup_pins(&pins, &changed).unwrap_err(), "invalid TOPRF commitment");
    changed = setup.clone();
    changed.toprf_key_commit = hex::encode([0; 50]);
    assert_eq!(state.check_setup_pins(&pins, &changed).unwrap_err(), "invalid TOPRF commitment");
    changed.params.clear();
    assert!(state.committee(&changed).unwrap().is_none());

    let other = ToprfCommitteeSetup::deal_deterministic(8, 2, 3, &[4; 32]).unwrap().public;
    changed.toprf_key_commit = hex::encode(other.key_commit());
    changed.params = hex::encode(other.to_bytes());
    assert_eq!(state.committee(&changed).unwrap().unwrap().public.key_commit(), other.key_commit());
    assert_eq!(state.check_setup_pins(&pins, &changed), pins.check(&changed));
    let wrong_epoch = ManifestPins { epoch: 8, ..pins.clone() };
    assert_eq!(state.check_setup_pins(&wrong_epoch, &setup).unwrap_err(), "directory setup epoch differs from manifest pin");
}
