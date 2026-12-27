// SPDX-License-Identifier: AGPL-3.0-or-later
//! The node admits signed operations in the existing Name envelope. Only
//! certified state can authorize a release. The WAL is never touched by a
//! draft, a speculative seal or replay.
use super::*;
use base64::{Engine as _, engine::general_purpose::STANDARD as B64};
use std::collections::BTreeMap;
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::{Signature, VerifyingKey};
use oblivious_naming::{DirectoryRoot, remote::compact::CompactServer};
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::toprf::ToprfPublicParams;
use oblivious_naming::vpir::*;
use panzk_zkvm::solana_squared::oblivious_directory_account::{self as od, Judge as _};
use panzk_zkvm::solana_squared::note_box::NoteBox;
use pqtr_sched::{PublishedKey, Tag};
use serde::{Serialize, Deserialize};
use serde_json::{Value, json};
use crate::wire::{PaidNote, ShieldedRecordWire};
use crate::config::decode_hex_exact;

use panzk_zkvm::solana_squared::step::closed::directory::Replay;
use panzk_zkvm::solana_squared::step::closing::directory::DirectoryMeta;

pub const MAGIC: &[u8; 8] = b"DRGNAM02";
/// Minimum non-free global handle lease price on proof-settled (`L1ZkProof`) networks:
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

    pub fn invoice(&self, scope: &Hash, notes: Root) -> Result<NoteBox, String> {
        let n = self.note.note()?;
        if self.note.asset != panzk_zkvm::solana_squared::NATIVE || n.amount == 0 || self.memo == [0; 32] {
            return Err("a funded native note with a discovery memo is required".into());
        }
        // A different address from an ordinary invoice, even if the
        // depositor publishes the opening before the beneficiary arrives.
        let memo = short_digest(b"solana-squared.mode-e-invoice/v2", &[&self.message(scope)]);
        Ok(NoteBox { notes, note: n.commitment(), lamports: n.amount, fee: 0, memo })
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
    Lock { lock: Lock, signature: String },
    Approve { claim: Approval },
    /// Supply the original discovery record. No destination or amount is chosen here.
    Refund { tag: String, discovery: ShieldedRecordWire },
    Graduate { nf: Hash, record: String, signature: String, gate_sig: String, discovery: ShieldedRecordWire },
}

impl Op {
    pub fn encode(&self) -> Vec<u8> {
        [MAGIC.as_slice(), &serde_json::to_vec(self).unwrap()].concat()
    }

    pub fn decode(b: &[u8]) -> Result<Self, String> {
        if b.len() > MAX_TX_BYTES { return Err("directory operation too large".into()); }
        serde_json::from_slice(b.strip_prefix(MAGIC).ok_or("not a v2 directory operation")?).map_err(err)
    }
}

/// Bind the authenticated ciphertext and optional claim to this instance.
/// Sign the exact header and sidecar returned by the SDK.
pub fn registration_message(scope: &Hash, record: &[u8], claim: Option<&Hash>) -> Digest {
    digest50_framed(b"solana-squared.living-record/v2", &[scope, record, claim.map_or(&[][..], |n| &n[..])])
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

fn registration(scope: &Hash, raw: &[u8], claim: Option<&Hash>) -> Result<od::Registration, String> {
    let h = header(raw)?;
    let msg = registration_message(scope, raw, claim);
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
    Ok(registration(scope, raw, None)?.statement(&home(scope), top))
}

/// Sign the replacement (including its new owner pin) with the current
/// owner's key under od::UPDATE_CONTEXT.
pub fn update(scope: &Hash, raw: &[u8]) -> Result<od::Update, String> {
    let r = registration(scope, raw, None)?;
    Ok(od::Update { name_key: r.name_key, seq: header(raw)?.record_seq, owner_pin: r.owner_pin,
        ciphertext_digest: r.ciphertext_digest, blob_digest: r.blob_digest, lease_expiry: r.lease_expiry })
}

// Constructed only after verifying the locator and principal (or an
// approved name, claimant and escrow authorization for graduation).
struct Checked<'a> {
    home: Digest,
    top: Digest,
    registration: od::Registration,
    payload: &'a [u8],
    max_lease_term: u64,
    grace_slots: u64,
}

impl od::Judge for Checked<'_> {
    fn home(&self) -> Digest { self.home }
    fn certified_key(&self, top: &Digest, statement: &Digest, payload: &[u8]) -> Option<(od::Mode, Digest)> {
        let r = &self.registration;
        (top == &self.top && *statement == r.statement(&self.home, top) && payload == self.payload)
            .then_some((r.mode, r.name_key))
    }
    fn max_lease_term(&self) -> u64 { self.max_lease_term }
    fn grace_slots(&self) -> u64 { self.grace_slots }
}

struct Clock(Digest);
impl od::Judge for Clock {
    fn home(&self) -> Digest { self.0 }
    fn certified_key(&self, _: &Digest, _: &Digest, _: &[u8]) -> Option<(od::Mode, Digest)> { None }
}

/// Pins for the common three-table descriptor and the blind committee.
/// The caller first authenticates the v1 opening (including letters_chain_hex)
/// against the account proof. The raw mail chain alone is not a trusted input.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pins {
    pub descriptor: Hash,
    pub root: DirectoryRoot,
    pub directory: Digest,
    pub committee: Digest,
}

use oblivious_naming::ledger::{directory_binding, registration_terms};

impl Pins {
    pub fn read(v: &Value, scope: &Hash, authenticated_chain: &Hash) -> Result<Self, String> {
        let get = |key: &str| v[key].as_str().ok_or_else(|| format!("missing {key}"));
        let raw: [u8; od::PREIMAGE] = bytes(get("preimage")?)?;
        let mut directory = [0; 50];
        dsig_field::keccak::turboshake256(&raw, 0x1f, &mut directory);
        let committee = bytes::<50>(get("toprfKeyCommit")?)?;
        let at = 15 + 4 * 50;
        if raw[at..at+50] != committee || !raw.starts_with(b"DRGDIR/STATE/v3")
            || directory != bytes(get("dirStateCommit")?)? || scope != &bytes::<32>(get("scope")?)? {
            return Err("wrong directory, instance or committee".into());
        }
        let descriptor = bytes(get("snapshot")?)?;
        let root = DirectoryRoot::from_bytes(&hex::decode(get("root")?).map_err(err)?).ok_or("invalid compact root")?;
        if &root.directory_scope != scope { return Err("wrong compact directory".into()); }
        let terms = v["terms"].as_str().map(hex::decode).transpose().map_err(err)?;
        let chain = directory_binding(scope, &bytes(get("mail")?)?, &bytes(get("chain")?)?, &directory, &descriptor, &root, terms.as_deref());
        if &chain != authenticated_chain { return Err("snapshot is not in the certified account".into()); }
        Ok(Self { descriptor, root, directory, committee })
    }
}

/// Slots that a registration by L1's queue may be sealed ahead of the next. Its owner signs the slot when the upload is sent, and cannot know how many names register before its last
/// part is taken in: sealed for the next slot alone, one registration by anybody ended it. Whoever would end it now registers as many names as it is ahead, in the batches before that
/// one. The bound keeps one registration from using up the numbers.
pub const AHEAD: u64 = 1 << 32;

/// How an operation came: in a batch, in a batch and through the account's queue as every first registration goes, by L1's queue, or directly with an atomic L2 lease payment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Came {
    Batch = 0,
    Queued = 1,
    L1 = 3,
    Paid = 4,
    DirectPaid = 5,
}

impl Came {
    fn forced(self) -> bool {
        matches!(self, Came::Queued | Came::L1 | Came::Paid)
    }

    fn paid(self) -> bool {
        matches!(self, Came::Paid | Came::DirectPaid)
    }

    fn read(b: u8) -> Option<Self> {
        [Came::Batch, Came::Queued, Came::L1, Came::Paid, Came::DirectPaid]
            .into_iter()
            .find(|c| *c as u8 == b)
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

#[derive(Clone)]
pub struct State {
    pub setup: Option<Setup>,
    pub machine: od::Directory,
    pub records: Vec<Vec<u8>>,
    next_slot: u64,
    pub locks: BTreeMap<Tag, Lock>,
    pub approvals: BTreeMap<Hash, Approval>,
    board: PreOnboardIncarnationBoard,
    log: Vec<(u64, Came, Arc<[u8]>)>,
    chain: Hash,
    pub(crate) bound_v2_chain: Root,
    pub(crate) bound_meta_slot: u64,
    pins: OnceLock<Result<(Hash, DirectoryRoot, bool), String>>,
    roster: OnceLock<Result<(u64, Option<Hash>), String>>,
    closed: Closed,
}

/// A state as its batch leaves it when it closes in one slot, with its pins,
/// kept beside the state it closes. A copy of a state starts without one: it
/// is copied to be changed.
#[derive(Default)]
struct Closed(std::sync::Mutex<Option<(u64, bool, Arc<State>)>>);

impl Clone for Closed {
    fn clone(&self) -> Self { Self::default() }
}

impl Default for State {
    fn default() -> Self {
        Self {
            setup: None, machine: od::Directory::genesis([0; 50], od::FORCE_WINDOW), records: vec![], next_slot: 0, locks: BTreeMap::new(),
            approvals: BTreeMap::new(), board: Default::default(), log: vec![], chain: [0; 32], bound_v2_chain: step::ZERO, bound_meta_slot: 0, pins: OnceLock::new(), roster: OnceLock::new(), closed: Closed::default(),
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(crate) static WATCH_INSERT: std::cell::Cell<Option<Box<dyn FnOnce(&od::Directory, &panzk_zkvm::solana_squared::step::closed::directory::Replay)>>> =
        const { std::cell::Cell::new(None) };
    pub(crate) static CHANGE_DRAIN_WORD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl State {
    /// Check manifest pins against `self.setup` without re-decoding `params` or re-hashing
    /// the receipt-key roster on repeated `DeskState::holds` calls.
    pub(crate) fn check_manifest_pins(&self, pins: &ManifestPins) -> Result<(), String> {
        let Some(setup) = self.setup.as_ref() else { return Ok(()) };
        if pins.toprf_key_commit.is_none() && pins.epoch == 0 && pins.lease.is_none() && pins.receipt_roster.is_none() {
            return Ok(());
        }
        let (epoch, roster) = self
            .roster
            .get_or_init(|| {
                let committee = setup.committee()?;
                let epoch = committee.as_ref().map_or(0, |p| p.epoch());
                let roster = committee.as_ref().and_then(crate::cli::directory_receipt_roster);
                Ok((epoch, roster))
            })
            .clone()?;
        pins.check_resolved(setup, epoch, roster)
    }

    /// Includes the previous chain, slot, ingress and exact operation bytes.
    pub(crate) fn action_root(&self) -> Root { key_of(&self.chain) }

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
        let Some(params) = setup.committee()? else {
            return Ok(od::ReceiptRoster::EMPTY);
        };
        if !params.certifies() {
            return Ok(od::ReceiptRoster::EMPTY);
        }
        od::ReceiptRoster::from_params(&params)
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

    fn step(&mut self, judge: &impl od::Judge, action: &od::Action) -> Result<Option<od::Receipt>, String> {
        let mut ignored = Vec::new();
        self.step_recorded(judge, action, None, &mut ignored)
    }

    pub fn expires(&self, slot: u64) -> bool {
        let prev = self.machine.slot();
        self.records.iter().any(|b| header(b).is_ok_and(|h| h.mode_tag == 2 && prev < h.lease_expiry && h.lease_expiry <= slot))
    }

    fn advance_recorded(&mut self, scope: &Hash, slot: u64, edits: &mut Vec<RecordedEdit>) -> Result<(), String> {
        self.board.advance_clock(slot).map_err(err)?;
        // A second action or seal at this slot has no new expiry to process.
        if self.machine.slot() == slot { return Ok(()); }
        self.step_recorded(&Clock(home(scope)), &od::Action::AdvanceClock(slot), None, edits)?;
        Ok(())
    }

    fn advance(&mut self, scope: &Hash, slot: u64) -> Result<(), String> {
        let mut ignored = Vec::new();
        self.advance_recorded(scope, slot, &mut ignored)
    }

    #[allow(clippy::too_many_arguments)]
    fn register(
        &mut self,
        scope: &Hash,
        payload: &[u8],
        came: Came,
        record: &str,
        sig: &str,
        claim: Option<&Approval>,
        attest: Option<&str>,
        bound_mode: bool,
        edits: &mut Vec<RecordedEdit>,
    ) -> Result<(), String> {
        let forced = came.forced();
        let paid = came.paid();
        let raw = hex::decode(record).map_err(err)?;
        let h = header(&raw)?;
        let setup = self.setup.as_ref().ok_or("no directory setup")?;
        if h.mode_tag >= 2 && setup.params.is_empty() { return Err("missing TOPRF committee".into()); }
        let top = bytes(&setup.toprf_key_commit)?;
        let r = registration(scope, &raw, claim.map(|c| &c.nf))?;
        if bound_mode && r.mode == od::Mode::WebAttested {
            return Err("WebAttested (mode 3) registrations are refused on L1ZkProof directories".into());
        }
        let max_lease_term = setup.lease.as_ref().map_or(0, |l| l.slots);
        let grace_slots = setup.lease.as_ref().map_or(0, |l| l.grace_slots);
        let existing_pos = self.records.iter().position(|b| header(b).is_ok_and(|x| x.name_key == h.name_key));
        let old_entry = self.machine.entry_raw(&r.name_key).cloned();
        let is_replacement = claim.is_none()
            && r.mode == od::Mode::GlobalHandle
            && h.record_seq > 1
            && attest.is_some()
            && old_entry.as_ref().is_some_and(|old| {
                old.seq.checked_add(1) == Some(h.record_seq)
                    && self.machine.is_lapsed_global(old, grace_slots)
            });
        let is_registration = h.record_seq == 1 || is_replacement;

        let at = if h.record_seq == 1 {
            self.records.len()
        } else {
            existing_pos.ok_or("no such registration")?
        };
        let slot = if h.record_seq == 1 {
            self.next_slot
        } else {
            header(&self.records[at])?.slot_idx
        };
        // What L1 ordered was sealed before the names of the batches since: it may be ahead of the next slot, and the slots in between stay empty.
        let ahead = matches!(came, Came::L1 | Came::Paid)
            && h.record_seq == 1
            && h.slot_idx.checked_sub(slot).is_some_and(|n| n <= AHEAD);
        // A duplicate ordered by L1 still earns a committed refusal receipt,
        // even if another upload has already occupied its proposed slot.
        let occupied = forced && self.machine.entry_raw(&h.name_key).is_some();
        if h.slot_idx != slot && !ahead && !occupied {
            return Err("seal for the current registration slot".into());
        }

        let dir_home = home(scope);
        let lease_policy = setup.lease.as_ref().map_or(od::LeasePolicy::DISABLED, |l| od::LeasePolicy {
            treasury: key_of(&l.treasury),
            price: l.lamports,
            max_term: l.slots,
            grace_slots: l.grace_slots,
        });
        let roster = self.receipt_roster()?;
        let notaryless = od::NotarylessJudge::with_lease_and_roster(dir_home, lease_policy, roster);

        if is_registration {
            use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
            let message = registration_message(scope, &raw, claim.map(|c| &c.nf));
            let stmt = r.statement(&dir_home, &top);
            let mut notaryless_payload: Option<Vec<u8>> = None;

            if let Some(c) = claim {
                let (owner, opening) = sig
                    .split_at_checked(2 * (MLDSA44_PK_LEN + MLDSA44_SIG_LEN))
                    .ok_or("short principal signature")?;
                owner_signed(&r.owner_pin, &message, owner)?;
                if !opening.is_empty() {
                    return Err("unexpected scoped opening".into());
                }
                if h.mode_tag != 3 || h.name_key != bytes(&c.name_key)? || h.owner_principal_commit != c.principal || h.record_seq != 1 {
                    return Err("not the approved name and owner".into());
                }
            } else {
                match r.mode {
                    od::Mode::ScopedSecret => {
                        if attest.is_some() { return Err("unexpected locator attestation".into()); }
                        if paid { return Err("only global handles take a lease payment".into()); }
                        let (owner, opening) = sig
                            .split_at_checked(2 * (MLDSA44_PK_LEN + MLDSA44_SIG_LEN))
                            .ok_or("short principal signature")?;
                        owner_signed(&r.owner_pin, &message, owner)?;
                        let opening_bytes = hex::decode(opening).map_err(err)?;
                        if opening_bytes.len() == MLDSA44_PK_LEN + MLDSA44_SIG_LEN {
                            let (ssec_pk, ssec_sig) = opening_bytes.split_at(MLDSA44_PK_LEN);
                            let cand = od::NotarylessJudge::encode_scoped_secret(ssec_pk, ssec_sig);
                            if notaryless.certifies(&top, &r, &cand) {
                                notaryless_payload = Some(cand);
                            }
                        }
                        if notaryless_payload.is_none() {
                            if bound_mode {
                                return Err("scoped secret registration failed NotarylessJudge over Registration::statement".into());
                            }
                            if !oblivious_naming::living::ScopeOpening::verify(0, &r.owner_pin, &r.name_key, &message, &opening_bytes) {
                                return Err("the scope does not authorize this name".into());
                            }
                        }
                    }
                    od::Mode::ScopedPublic => {
                        if attest.is_some() { return Err("unexpected locator attestation".into()); }
                        if paid { return Err("only global handles take a lease payment".into()); }
                        let raw_sig = hex::decode(sig).map_err(err)?;
                        if raw_sig.len() == MLDSA44_PK_LEN + MLDSA44_SIG_LEN + 50 {
                            let (pk, rest) = raw_sig.split_at(MLDSA44_PK_LEN);
                            let (spub_sig, path_slice) = rest.split_at(MLDSA44_SIG_LEN);
                            let path: Digest = path_slice.try_into().unwrap();
                            let cand = od::NotarylessJudge::encode_scoped_public(pk, spub_sig, &path);
                            if oblivious_naming::principal_pin(pk) == r.owner_pin
                                && notaryless.certifies(&top, &r, &cand)
                            {
                                notaryless_payload = Some(cand);
                            }
                        }
                        if notaryless_payload.is_none() {
                            if bound_mode {
                                return Err("scoped public registration failed NotarylessJudge over Registration::statement".into());
                            }
                            let (owner, opening) = sig
                                .split_at_checked(2 * (MLDSA44_PK_LEN + MLDSA44_SIG_LEN))
                                .ok_or("short principal signature")?;
                            owner_signed(&r.owner_pin, &message, owner)?;
                            if !oblivious_naming::living::ScopeOpening::verify(
                                1,
                                &r.owner_pin,
                                &r.name_key,
                                &message,
                                &hex::decode(opening).map_err(err)?,
                            ) {
                                return Err("the scope does not authorize this name".into());
                            }
                        }
                    }
                    od::Mode::GlobalHandle => {
                        let (owner, opening) = sig
                            .split_at_checked(2 * (MLDSA44_PK_LEN + MLDSA44_SIG_LEN))
                            .ok_or("short principal signature")?;
                        owner_signed(&r.owner_pin, &message, owner)?;
                        if !opening.is_empty() {
                            return Err("unexpected scoped opening".into());
                        }
                        let fee = setup.lease.as_ref().ok_or("global leases disabled")?;
                        if !paid || h.lease_expiry <= self.machine.slot()
                            || h.lease_expiry - self.machine.slot() > fee.slots
                        {
                            return Err("global lease requires a paid lease payment and a bounded term".into());
                        }
                        let token = hex::decode(attest.ok_or("missing blind evaluation token")?).map_err(err)?;
                        let params = setup.committee()?.ok_or("no issuance committee")?;
                        if !oblivious_naming::toprf::GlobalToken::verify(&params, &r.name_key, &stmt, &token) {
                            return Err("invalid global lease token".into());
                        }
                        let cand = od::NotarylessJudge::encode_global_handle(&token);
                        if !notaryless.certifies(&top, &r, &cand) {
                            return Err("global handle failed NotarylessJudge DRGCER04 verification".into());
                        }
                        notaryless_payload = Some(cand);
                    }
                    od::Mode::WebAttested => {
                        let (owner, opening) = sig
                            .split_at_checked(2 * (MLDSA44_PK_LEN + MLDSA44_SIG_LEN))
                            .ok_or("short principal signature")?;
                        owner_signed(&r.owner_pin, &message, owner)?;
                        if !opening.is_empty() {
                            return Err("unexpected scoped opening".into());
                        }
                        let proof: WebProof = serde_json::from_str(attest.ok_or("missing web proof")?).map_err(err)?;
                        proof.verify(setup, &r.name_key, &stmt)?;
                    }
                }
            }

            let paid_stmt = (paid && r.mode == od::Mode::GlobalHandle).then_some(stmt);
            let check_receipt = |this: &mut Self, edits: &mut Vec<RecordedEdit>| -> Result<bool, String> {
                if let Some(nl_bytes) = notaryless_payload {
                    if forced {
                        let f = od::Forced { enqueued_slot: this.machine.slot(), of: r.clone(), payload_digest: od::Forced::digest(&nl_bytes) };
                        this.step_recorded(&notaryless, &od::Action::EnqueueForced(f, nl_bytes.clone(), paid), paid_stmt, edits)?;
                        if this.step_recorded(&notaryless, &od::Action::DrainForced(nl_bytes), None, edits)?.is_some() {
                            return Ok(true);
                        }
                    } else {
                        this.step_recorded(&notaryless, &od::Action::Register(r.clone(), nl_bytes, paid), paid_stmt, edits)?;
                    }
                } else {
                    let judge = Checked { home: dir_home, top, registration: r.clone(), payload, max_lease_term, grace_slots };
                    if forced {
                        let f = od::Forced { enqueued_slot: this.machine.slot(), of: r.clone(), payload_digest: od::Forced::digest(payload) };
                        this.step_recorded(&judge, &od::Action::EnqueueForced(f, payload.to_vec(), paid), paid_stmt, edits)?;
                        if this.step_recorded(&judge, &od::Action::DrainForced(payload.to_vec()), None, edits)?.is_some() {
                            return Ok(true);
                        }
                    } else {
                        this.step_recorded(&judge, &od::Action::Register(r.clone(), payload.to_vec(), paid), paid_stmt, edits)?;
                    }
                }
                Ok(false)
            };

            if check_receipt(self, edits)? {
                // Keep the refusal in the account and replay log. It does
                // not consume a record slot or publish a living row.
                return Ok(());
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

        // Update or F6(a) paid grace renewal (`h.record_seq > 1` and not a post-grace replacement).
        if forced {
            return Err("only a registration can be forced".into());
        }
        if r.mode == od::Mode::WebAttested {
            let msg = r.statement(&dir_home, &top);
            let proof: WebProof = serde_json::from_str(attest.ok_or("missing web proof")?).map_err(err)?;
            proof.verify(setup, &r.name_key, &msg)?;
        } else if attest.is_some() {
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
        self.step_recorded(&notaryless, &od::Action::Update(upd, hex::decode(sig).map_err(err)?, paid), paid_stmt, edits)?;
        self.records[at] = raw;
        Ok(())
    }

    /// Execute on a private copy. Caller checks the live funding leg and
    /// submits the returned payout in the very same draft.
    pub(crate) fn apply(&mut self, scope: &Hash, authority: &Hash, slot: u64, payload: &[u8], came: Came)
        -> Result<Option<(Lock, ShieldedRecordWire)>, String> {
        let mut ignored = Vec::new();
        self.apply_recorded(scope, authority, slot, payload, came, false, &mut ignored)
    }

    /// Execute on a private copy and record every `DirectoryEdit` step for bound-key proving.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn apply_recorded(
        &mut self,
        scope: &Hash,
        authority: &Hash,
        slot: u64,
        payload: &[u8],
        came: Came,
        bound_mode: bool,
        edits: &mut Vec<RecordedEdit>,
    ) -> Result<Option<(Lock, ShieldedRecordWire)>, String> {
        let forced = came.forced();
        let op = Op::decode(payload)?;
        if op.encode() != payload { return Err("non-canonical directory operation".into()); }
        if forced && !matches!(op, Op::Register { .. }) { return Err("not a registration".into()); }
        let mut payout = None;
        match op {
            Op::Configure { setup, signature } => {
                if self.setup.is_some() || &setup.authority != authority { return Err("wrong directory authority or repeated setup".into()); }
                signed(authority, &setup.message(scope), &signature)?;
                if let Some(web) = &setup.web { web.validate()?; }
                if !setup.schedules.is_empty() { setup.web_policy()?; }
                let committee = setup.committee()?;
                if let Some(lease) = &setup.lease {
                    if lease.treasury == [0; 32] || lease.lamports == 0 || lease.slots == 0
                        || committee.as_ref().is_none_or(|p| !p.certifies()) {
                        return Err("a global lease requires a treasury, positive fee, term and threshold TOPRF receipt keys".into());
                    }
                    if bound_mode && lease.lamports < MIN_DIRECTORY_LEASE_LAMPORTS {
                        return Err(format!(
                            "global lease price ({}) must be at least {MIN_DIRECTORY_LEASE_LAMPORTS} lamports on L1ZkProof",
                            lease.lamports
                        ));
                    }
                }
                let epoch = committee.map_or(0, |p| p.epoch());
                if setup.schedules.len() > 128 || setup.threshold > setup.schedules.len()
                    || (setup.threshold == 0) != setup.schedules.is_empty() { return Err("invalid release quorum".into()); }
                let mut members = std::collections::BTreeSet::new();
                for s in &setup.schedules {
                    let c = decode_schedule_commitment_56(&bytes(&s.commitment)?);
                    if !members.insert(c.member) || c.count == 0 || hex::decode(&s.auth_pk).map_err(err)?.len() != 1952 {
                        return Err("bad release seat".into());
                    }
                }
                let top = bytes(&setup.toprf_key_commit)?;
                if self.machine.toprf_key() != &top || self.machine.epoch != epoch {
                    if bound_mode {
                        return Err("directory setup TOPRF commitment or epoch differs from genesis bound directory".into());
                    }
                    self.machine = od::Directory::genesis(top, od::FORCE_WINDOW);
                    self.machine.epoch = epoch;
                    self.bound_v2_chain = step::ZERO;
                    self.bound_meta_slot = 0;
                }
                self.setup = Some(setup);
                self.roster.take();
                if !bound_mode {
                    self.advance_recorded(scope, slot, edits)?;
                }
            }
            Op::Register { record, signature, attestation, lease_payment } => {
                self.advance_recorded(scope, slot, edits)?;
                let effective_came = match (came, lease_payment.is_some()) {
                    (Came::Batch | Came::Queued, true) => Came::DirectPaid,
                    (c, _) => c,
                };
                self.register(scope, payload, effective_came, &record, &signature, None, attestation.as_deref(), bound_mode, edits)?;
            }
            Op::Lock { lock, signature } => {
                if bound_mode {
                    return Err("WebAttested pre-onboarding locks are not supported on L1ZkProof directories".into());
                }
                self.advance_recorded(scope, slot, edits)?;
                let setup = self.setup.as_ref().ok_or("missing schedule")?;
                let anchor = lock.anchor()?;
                signed(&lock.gate, &lock.message(scope), &signature)?;
                if lock.published.len() != setup.schedules.len() { return Err("wrong release committee".into()); }
                let seats = setup.schedules.iter().zip(&lock.published).map(|(s, pk)| {
                    Ok((decode_schedule_commitment_56(&bytes(&s.commitment)?), PublishedKey::decode(&hex::decode(pk).map_err(err)?).map_err(err)?))
                }).collect::<Result<_, String>>()?;
                SilentPreOnboardEscrow::new(anchor.slot_tag, setup.threshold, anchor.claim_policy_commit, seats).map_err(err)?;
                if self.locks.contains_key(&anchor.slot_tag) { return Err("duplicate escrow".into()); }
                self.board.lock_escrow(lock.gate, lock.incarnation, anchor, lock.refund_terms()?).map_err(err)?;
                self.locks.insert(anchor.slot_tag, lock);
            }
            Op::Refund { tag, discovery } => {
                if bound_mode {
                    return Err("WebAttested pre-onboarding refunds are not supported on L1ZkProof directories".into());
                }
                self.advance_recorded(scope, slot, edits)?;
                let tag = Tag::decode(&bytes::<41>(&tag)?).map_err(err)?;
                let lock = self.locks.remove(&tag).ok_or("no pending escrow")?;
                let credit = self.board.refund_expired(tag).map_err(err)?;
                let note = lock.note.note()?;
                if credit.sender != note.owner_root || credit.value != note.amount || credit.note_cm != lock.seed_commit {
                    return Err("refund disagrees with the funded gift".into());
                }
                // Draft::onboard uses the original box, memo and amount. A failed
                // payout discards this draft, including the board consumption.
                payout = Some((lock, discovery));
            }
            Op::Approve { claim } => {
                if bound_mode {
                    return Err("WebAttested pre-onboarding approvals are not supported on L1ZkProof directories".into());
                }
                self.advance_recorded(scope, slot, edits)?;
                let verifier = claim.verifier(scope, self.setup.as_ref().ok_or("no directory setup")?)?;
                self.board.approve_claim(claim.request()?, &verifier).map_err(err)?;
                self.approvals.insert(claim.nf, claim);
            }
            Op::Graduate { nf, record, signature, gate_sig, discovery } => {
                if bound_mode {
                    return Err("WebAttested graduations are not supported on L1ZkProof directories".into());
                }
                self.advance_recorded(scope, slot, edits)?;
                let c = self.approvals.remove(&nf).ok_or("not approved or already swept")?;
                let req = c.request()?;
                let lock = self.locks.remove(&req.slot_tag).ok_or("no escrow")?;
                let msg = registration_message(scope, &hex::decode(&record).map_err(err)?, Some(&nf));
                signed(&lock.gate, &digest50_framed(b"solana-squared.graduate/v2", &[&msg, &lock.message(scope)]), &gate_sig)?;
                self.register(scope, payload, Came::Batch, &record, &signature, Some(&c), None, bound_mode, edits)?;
                self.board.mark_swept(&nf).map_err(err)?;
                payout = Some((lock, discovery));
            }
        }
        self.append(slot, came, payload);
        Ok(payout)
    }

    fn append(&mut self, slot: u64, came: Came, payload: &[u8]) {
        self.chain = short_digest(b"solana-squared.directory-action/v2", &[&self.chain, &slot.to_le_bytes(), &[came as u8], payload]);
        self.log.push((slot, came, Arc::from(payload)));
        self.pins.take();
    }

    fn close(&mut self, scope: &Hash, slot: u64) -> Result<(), String> {
        self.advance(scope, slot)?;
        self.step(&Clock(home(scope)), &od::Action::SealBatch(slot))?;
        self.append(slot, Came::Batch, &[]);
        Ok(())
    }

    /// Close a batch on a bound-key (`L1ZkProof`) directory: `Action::SealBatch(slot)`
    /// natively advances `machine.slot()` to `slot` without emitting an extra `AdvanceClock`
    /// `DirectoryEdit` (and without requiring seat roster keys before `Op::Configure`),
    /// leaving `bound_meta_slot` and `bound_v2_chain` unchanged (`metadata[0] == metadata[1]`).
    fn close_bound(&mut self, scope: &Hash, slot: u64) -> Result<(), String> {
        self.board.advance_clock(slot).map_err(err)?;
        self.step(&Clock(home(scope)), &od::Action::SealBatch(slot))?;
        self.append(slot, Came::Batch, &[]);
        Ok(())
    }

    /// The state after its batch closes in `slot`, with its pins. It is made
    /// once for a state and a slot: by the act that produced the state, then
    /// read by every later act's trial seal and installed by the batch's own.
    pub(crate) fn closed(&self, scope: &Hash, slot: u64) -> Result<Arc<State>, String> {
        self.closed_for(scope, slot, false)
    }

    pub(crate) fn closed_bound(&self, scope: &Hash, slot: u64) -> Result<Arc<State>, String> {
        self.closed_for(scope, slot, true)
    }

    fn closed_for(&self, scope: &Hash, slot: u64, bound_mode: bool) -> Result<Arc<State>, String> {
        let mut kept = self.closed.0.lock().unwrap_or_else(|e| e.into_inner());
        if let Some((_, _, state)) = kept.as_ref().filter(|(at, bm, _)| *at == slot && *bm == bound_mode) {
            return Ok(state.clone());
        }
        let mut next = self.clone();
        if bound_mode {
            next.close_bound(scope, slot)?;
        } else {
            next.close(scope, slot)?;
        }
        if next.setup.is_some() {
            next.pins(scope)?;
        }
        let next = Arc::new(next);
        *kept = Some((slot, bound_mode, next.clone()));
        Ok(next)
    }

    /// The descriptor's hash and the compact root, from one pass over the
    /// records. The tables are checked to fit and compiled where they are served.
    fn pins(&self, scope: &Hash) -> Result<(Hash, DirectoryRoot, bool), String> {
        self.pins.get_or_init(|| {
            let setup = self.setup.as_ref().ok_or("no directory setup")?;
            let params = setup.committee()?;
            let d = CompactServer::describe(*scope, &self.machine.preimage(), params.as_ref(), &self.records).map_err(err)?;
            if d.state != self.machine.commitment() {
                return Err("compact records disagree with directory account".into());
            }
            Ok((sha256(&d.descriptor), d.root, params.as_ref().is_some_and(|p| p.certifies())))
        }).clone()
    }

    fn terms(&self, certified: bool) -> Option<Vec<u8>> {
        let setup = self.setup.as_ref()?;
        certified.then(|| registration_terms(self.next_slot, self.machine.slot(), setup.web.is_some(),
            setup.lease.as_ref().map(|l| (l.treasury,l.lamports,l.slots))))
    }

    pub(crate) fn mail(&self, scope: &Hash, mail: &Hash) -> Hash {
        if self.setup.is_none() { return *mail; }
        let (descriptor, root, certified) = self.pins(scope).expect("checked at seal or restore");
        directory_binding(scope, mail, &self.chain, &self.machine.commitment(), &descriptor, &root, self.terms(certified).as_deref())
    }

    /// A light reader checks the binding above with the account proof and
    /// the v1 opening. No reader has to trust a mirror's descriptor hash.
    pub fn metadata(&self, scope: &Hash, mail: &Hash, whole: bool) -> Result<Value, String> {
        if self.setup.is_none() { return Ok(Value::Null); }
        let (descriptor, root, certified) = self.pins(scope)?;
        let mut value = json!({
            "scope": hex::encode(scope), "chain": hex::encode(self.chain), "mail": hex::encode(mail),
            "slot": self.machine.slot(), "nextSlot": self.next_slot, "count": self.records.len(), "dirStateCommit": hex::encode(self.machine.commitment()),
            "preimage": hex::encode(self.machine.preimage()), "snapshot": hex::encode(descriptor), "root": hex::encode(root.to_bytes()),
            "epoch": self.machine.epoch, "batchSeq": self.machine.batch_seq(), "queueHead": hex::encode(self.machine.queue_head()),
            "terms": self.terms(certified).map(hex::encode),
            "lease": self.setup.as_ref().and_then(|s| s.lease.as_ref()).map(|l| json!({
                "treasury": l.treasury,
                "lamports": l.lamports.to_string(),
                "slots": l.slots.to_string(),
                "graceSlots": l.grace_slots.to_string(),
            })),
            "toprfKeyCommit": self.setup.as_ref().map(|s| &s.toprf_key_commit),
            "gapBytes": COMPACT_GAP_ITEM_BYTES, "headerBytes": COMPACT_RECORD_ROW_BYTES,
        });
        if whole {
            value["setup"] = json!(self.setup);
            value["records"] = json!(self.records.iter().map(hex::encode).collect::<Vec<_>>());
            value["approved"] = json!(self.approvals.values().collect::<Vec<_>>());
            // A ledger attester signs only digests from a verified finalized snapshot.
            let mut authorizations = serde_json::Map::new();
            for nf in self.approvals.keys() {
                let digest = self.board.approval_digest(nf).map_err(err)?;
                authorizations.insert(hex::encode(nf), json!(hex::encode(digest)));
            }
            value["approvalDigests"] = Value::Object(authorizations);
            value["locks"] = json!(self.locks.values().collect::<Vec<_>>());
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

    pub(super) fn read(scope: &Hash, r: &mut BinReader<'_>) -> Option<Self> {
        Self::read_for(scope, r, None)
    }

    pub(super) fn read_for(scope: &Hash, r: &mut BinReader<'_>, initial: Option<od::Directory>) -> Option<Self> {
        let bound_mode = initial.is_some();
        let mut state = Self::default();
        if let Some(dir) = initial {
            state.machine = dir;
        }
        if r.is_empty() { return Some(state); }
        if r.fixed::<8>()? != *MAGIC { return None; }
        let mut ignored = Vec::new();
        while !r.is_empty() {
            let (slot, came, payload) = (r.u64()?, Came::read(r.u8()?)?, r.slice(MAX_TX_BYTES)?);
            if payload.is_empty() {
                if came.forced() { return None; }
                if bound_mode {
                    state.close_bound(scope, slot).ok()?;
                } else {
                    state.close(scope, slot).ok()?;
                }
            } else {
                let authority = match Op::decode(payload).ok()? {
                    Op::Configure { setup, .. } => setup.authority,
                    _ => state.setup.as_ref()?.authority,
                };
                state.apply_recorded(scope, &authority, slot, payload, came, bound_mode, &mut ignored).ok()?;
            }
        }
        if !state.log.last()?.2.is_empty() { return None; }
        if state.setup.is_some() {
            state.pins(scope).ok()?;
        }
        Some(state)
    }
}

impl Book {
    /// Match the shield transaction against the consumed lock independently
    /// of its builder. The action roots distinguish refund from graduation.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn bind_payout(&mut self, prior: Root, next: &State, invoice: &NoteBox,
        nonce: u64, pool_nonce: u64, before: Root, after: Root, tx: &Transaction) -> Result<(), String> {
        let [debit, credit] = tx.legs.as_slice() else { return Err("expected a two-leg payout".into()) };
        let amount = invoice.takes().ok_or("invalid payout amount")?;
        let salt = key_of(&short_digest(b"solana-squared.shield/v1", &[&invoice.note, &nonce.to_le_bytes()]));
        if invoice.fee != 0 || tx.fee != 0 || tx.salt != salt
            || !tx.exits.is_empty() || !tx.writes.is_empty()
            || !matches!(debit.auth, Auth::Claimed) || !matches!(credit.auth, Auth::Claimed)
            || tx.digest() != tx_of(&salt, &[], [invoice.address(), invoice.notes].into_iter())
            || debit.key != invoice.address() || debit.commitment != invoice.commitment()
            || debit.moves != Moves::lamports(-amount) || credit.key != invoice.notes
            || credit.commitment != after || credit.moves != Moves::lamports(amount)
        {
            return Err("payout does not settle the funded invoice".into());
        }
        self.payouts.push(step::chain(&[
            [u64::from_le_bytes(*b"SSQGIFT1"), nonce, pool_nonce, amount as u64],
            prior, next.action_root(), invoice.commitment(), tx.digest(), before, after,
            debit.key, debit.commitment, credit.key, credit.commitment,
        ]));
        Ok(())
    }

    pub(crate) fn v2(&mut self, names: &mut Arc<Names>, authority: &Hash, slot: u64, payload: &[u8], ingress: Option<Came>)
        -> Result<Option<(Lock, ShieldedRecordWire)>, String> {
        let mut ignored = Vec::new();
        self.v2_recorded(names, authority, slot, payload, ingress, false, &mut ignored)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn v2_recorded(
        &mut self,
        names: &mut Arc<Names>,
        authority: &Hash,
        slot: u64,
        payload: &[u8],
        ingress: Option<Came>,
        bound_mode: bool,
        edits: &mut Vec<RecordedEdit>,
    ) -> Result<Option<(Lock, ShieldedRecordWire)>, String> {
        let inbox = ingress.is_some();
        if !inbox { self.room()?; }
        let decoded = Op::decode(payload)?;
        let came = if let Some(c) = ingress {
            c
        } else if bound_mode {
            match &decoded {
                Op::Register { lease_payment: Some(_), .. } => Came::DirectPaid,
                _ => Came::Batch,
            }
        } else {
            match &decoded {
                Op::Register { lease_payment: Some(_), .. } => Came::DirectPaid,
                Op::Register { record, .. }
                    if header(&hex::decode(record).map_err(err)?)?.record_seq == 1 => Came::Queued,
                _ => Came::Batch,
            }
        };
        let mut next = (*names.v2).clone();
        let output = next.apply_recorded(
            &names.dir.directory_scope(),
            authority,
            slot,
            payload,
            came,
            bound_mode,
            edits,
        )?;
        if !inbox && next.machine.receipts().len() != names.v2.machine.receipts().len() {
            return Err("registration refused".into());
        }
        // No act leaves a state its batch cannot close. A key or a sidecar that
        // the pinned tables cannot hold is refused here, with the act that
        // brings it, whether it registers or updates.
        let next = Arc::new(next);
        if bound_mode {
            next.closed_bound(&names.dir.directory_scope(), slot)?;
        } else {
            next.closed(&names.dir.directory_scope(), slot)?;
        }
        Arc::make_mut(names).v2 = next;
        self.v2_ops.push(payload.to_vec());
        self.acts += 1;
        Ok(output)
    }

    pub(crate) fn expire(&mut self, names: &Names, slot: u64) {
        self.v2_expiry = names.v2.expires(slot);
    }

    pub(super) fn close_v2(&self, names: &mut Arc<Names>, slot: u64) -> Result<(), String> {
        if !self.v2_ops.is_empty() || self.v2_expiry {
            let next = names.v2.closed(&names.dir.directory_scope(), slot)?;
            Arc::make_mut(names).v2 = next;
        }
        Ok(())
    }
}
