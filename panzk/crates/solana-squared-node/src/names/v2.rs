// SPDX-License-Identifier: AGPL-3.0-or-later
//! The node admits signed operations in the existing Name envelope. Only
//! certified state can authorize a release. The WAL is never touched by a
//! draft, a speculative seal or replay.
use super::*;
use std::collections::BTreeMap;
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::{Signature, VerifyingKey};
use oblivious_naming::{DirectoryRoot, remote::compact::CompactServer};
use oblivious_naming::silent_preonboard::*;
use oblivious_naming::toprf::ToprfPublicParams;
use oblivious_naming::vpir::*;
use panzk_zkvm::solana_squared::oblivious_directory_account as od;
use panzk_zkvm::solana_squared::note_box::NoteBox;
use pqtr_sched::{PublishedKey, Tag};
use serde::{Serialize, Deserialize};
use serde_json::{Value, json};
use crate::wire::{PaidNote, ShieldedRecordWire};
use crate::config::decode_hex_exact;

pub const MAGIC: &[u8; 8] = b"DRGNAM02";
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

/// Independent authorizations of the same web locator or Mode E claim.
/// The setup authority signs the ordered roster. Release seats, TOPRF shares
/// and the ML-DSA origin witness have separate roles and never count as votes.
#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WebNotaries {
    pub threshold: usize,
    pub keys: Vec<Hash>,
}

impl WebNotaries {
    fn validate(&self) -> Result<(), String> {
        if !(2..=self.keys.len()).contains(&self.threshold) || self.keys.len() > 128 {
            return Err("invalid web notary threshold".into());
        }
        let mut seen = std::collections::BTreeSet::new();
        for key in &self.keys {
            if VerifyingKey::from_bytes(key).map_err(err)?.is_weak() || !seen.insert(*key) {
                return Err("invalid or repeated web notary".into());
            }
        }
        Ok(())
    }

    /// Hex of (zero-based seat byte, Ed25519 signature) pairs in ascending
    /// seat order. Every supplied share must verify, including any beyond t.
    pub fn verify(&self, msg: &Digest, proof: &str) -> Result<(), String> {
        self.validate()?;
        if proof.len() % 130 != 0 || !(self.threshold..=self.keys.len()).contains(&(proof.len() / 130)) {
            return Err("missing web notary quorum".into());
        }
        let mut last = None;
        for vote in hex::decode(proof).map_err(err)?.chunks_exact(65) {
            let seat = vote[0] as usize;
            if last.is_some_and(|i| i >= seat) { return Err("unordered web notary votes".into()); }
            let key = self.keys.get(seat).ok_or("unknown web notary")?;
            VerifyingKey::from_bytes(key).map_err(err)?.verify_strict(msg, &Signature::from_slice(&vote[1..]).map_err(err)?).map_err(err)?;
            last = Some(seat);
        }
        Ok(())
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Setup {
    pub authority: Hash,
    /// Locator signer for scoped and global names only.
    pub notary: Hash,
    /// Omit to disable WebAttested registrations and silent gifts.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub web_notaries: Option<WebNotaries>,
    /// ML-DSA-65 key for origin facts, covered by the signed setup.
    #[serde(default, skip_serializing_if = "String::is_empty")]
    pub fact_notary: String,
    pub toprf_key_commit: String,
    pub params: String,
    pub threshold: usize,
    pub schedules: Vec<Schedule>,
}

impl Setup {
    fn web_quorum(&self) -> Result<&WebNotaries, String> {
        self.web_notaries.as_ref().ok_or_else(|| "no web notary committee".into())
    }

    pub fn message(&self, scope: &Hash) -> Digest {
        digest50_framed(b"solana-squared.directory-setup/v2", &[scope, &serde_json::to_vec(self).unwrap()])
    }

    pub fn committee(&self) -> Result<Option<ToprfPublicParams>, String> {
        let pin = bytes(&self.toprf_key_commit)?;
        if self.params.is_empty() && pin == [0; 50] { return Ok(None); }
        ToprfPublicParams::from_pinned_bytes(&hex::decode(&self.params).map_err(err)?, &pin)
            .map(Some).ok_or_else(|| "invalid TOPRF commitment".into())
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
    pub fact_signature: String,
    pub proof: String,
    pub name_key: String,
    pub notary_sig: String,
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
                notary_signature: hex::decode(&self.fact_signature).map_err(err)?, proof_bytes: hex::decode(&self.proof).map_err(err)? },
        })
    }

    pub fn message(&self, scope: &Hash) -> Result<Digest, String> {
        Ok(digest50_framed(b"solana-squared.preonboard-authorization/v2",
            &[scope, &self.request()?.authorization_digest(), &bytes::<50>(&self.name_key)?]))
    }

    pub fn verifier(&self, scope: &Hash, setup: &Setup) -> Result<NotaryFactVerifier, String> {
        setup.web_quorum()?.verify(&self.message(scope)?, &self.notary_sig)?;
        NotaryFactVerifier::new(hex::decode(&setup.fact_notary).map_err(err)?).map_err(err)
    }
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case", deny_unknown_fields)]
pub enum Op {
    Configure { setup: Setup, signature: String },
    Register { record: String, signature: String, attestation: Option<String> },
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
/// under this context. The wire encoding is hex(public key || signature).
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

/// Each web notary verifies the locator and the derived mode and key
/// before signing a registration or replacement. For other modes the
/// setup locator signer signs only the initial registration.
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

// Constructed only after verifying the notary and the principal (or an
// approved name, claimant and escrow authorization for graduation).
struct Checked<'a> {
    home: Digest,
    top: Digest,
    registration: od::Registration,
    payload: &'a [u8],
}

impl od::Judge for Checked<'_> {
    fn home(&self) -> Digest { self.home }
    fn certified_key(&self, top: &Digest, statement: &Digest, payload: &[u8]) -> Option<(od::Mode, Digest)> {
        let r = &self.registration;
        (top == &self.top && *statement == r.statement(&self.home, top) && payload == self.payload)
            .then_some((r.mode, r.name_key))
    }
}

struct Clock;
impl od::Judge for Clock {
    fn home(&self) -> Digest { [0; 50] }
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

fn binding(scope: &Hash, mail: &Hash, chain: &Hash, state: &Digest, descriptor: &Hash, root: &DirectoryRoot) -> Hash {
    short_digest(b"solana-squared.directory-binding/v2", &[scope, mail, chain, state, descriptor, &root.to_bytes()])
}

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
        let chain = binding(scope, &bytes(get("mail")?)?, &bytes(get("chain")?)?, &directory, &descriptor, &root);
        if &chain != authenticated_chain { return Err("snapshot is not in the certified account".into()); }
        Ok(Self { descriptor, root, directory, committee })
    }
}

/// Slots that a registration by L1's queue may be sealed ahead of the next. Its owner signs the slot when the upload is sent, and cannot know how many names register before its last
/// part is taken in: sealed for the next slot alone, one registration by anybody ended it. Whoever would end it now registers as many names as it is ahead, in the batches before that
/// one. The bound keeps one registration from using up the numbers.
pub const AHEAD: u64 = 1 << 32;

/// How an operation came: in a batch, in a batch and through the account's queue as every first registration goes, or by L1's queue.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub(crate) enum Came {
    Batch = 0,
    Queued = 1,
    L1 = 3,
}

impl Came {
    fn forced(self) -> bool {
        self != Came::Batch
    }

    fn read(b: u8) -> Option<Self> {
        [Came::Batch, Came::Queued, Came::L1].into_iter().find(|c| *c as u8 == b)
    }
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
    pins: OnceLock<Result<(Hash, DirectoryRoot), String>>,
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

impl Default for State {
    fn default() -> Self {
        Self {
            setup: None, machine: od::Directory::genesis([0; 50], od::FORCE_WINDOW), records: vec![], next_slot: 0, locks: BTreeMap::new(),
            approvals: BTreeMap::new(), board: Default::default(), log: vec![], chain: [0; 32], pins: OnceLock::new(), closed: Closed::default(),
        }
    }
}

#[cfg(test)]
thread_local! {
    pub(crate) static CHANGE_DRAIN_WORD: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

impl State {
    /// Proposer, member, script replay and snapshot restoration all use
    /// this path. Only a checked candidate becomes the live machine.
    fn step(&mut self, judge: &impl od::Judge, action: &od::Action) -> Result<Option<od::Receipt>, String> {
        let replay = panzk_zkvm::solana_squared::step::closed::directory::Replay::new(&self.machine, judge, action)?;
        #[cfg(test)]
        let replay = {
            let mut replay = replay;
            if matches!(action, od::Action::DrainForced(_)) && CHANGE_DRAIN_WORD.replace(false) {
                replay.witness[12] ^= 1; // selected refusal
            }
            replay
        };
        let (after, receipt) = replay.verify()?;
        self.machine = after;
        Ok(receipt)
    }

    pub fn expires(&self, slot: u64) -> bool {
        self.records.iter().any(|b| header(b).is_ok_and(|h| h.mode_tag == 2 && h.lease_expiry <= slot))
    }

    fn advance(&mut self, slot: u64) -> Result<(), String> {
        self.board.advance_clock(slot).map_err(err)?;
        // A second action or seal at this slot has no new expiry to process.
        if self.machine.slot() == slot { return Ok(()); }
        self.step(&Clock, &od::Action::AdvanceClock(slot))?;
        self.records.retain(|b| header(b).is_ok_and(|h| self.machine.entry(&h.name_key).is_some()));
        Ok(())
    }

    fn register(&mut self, scope: &Hash, payload: &[u8], came: Came, record: &str, sig: &str,
                claim: Option<&Approval>, attest: Option<&str>) -> Result<(), String> {
        let forced = came.forced();
        let raw = hex::decode(record).map_err(err)?;
        let h = header(&raw)?;
        let at = if h.record_seq == 1 { self.records.len() } else {
            self.records.iter().position(|b| header(b).is_ok_and(|r| r.name_key == h.name_key)).ok_or("no such registration")?
        };
        let slot = if h.record_seq == 1 { self.next_slot } else { header(&self.records[at])?.slot_idx };
        // What L1 ordered was sealed before the names of the batches since: it may be ahead of the next slot, and the slots in between stay empty.
        let ahead = came == Came::L1 && h.record_seq == 1 && h.slot_idx.checked_sub(slot).is_some_and(|n| n <= AHEAD);
        // A duplicate ordered by L1 still earns a committed refusal receipt,
        // even if another upload has already occupied its proposed slot.
        let occupied = forced && self.machine.entry(&h.name_key).is_some();
        if h.slot_idx != slot && !ahead && !occupied { return Err("seal for the current registration slot".into()); }
        let setup = self.setup.as_ref().ok_or("no directory setup")?;
        if h.mode_tag >= 2 && setup.params.is_empty() { return Err("missing TOPRF committee".into()); }
        let top = bytes(&setup.toprf_key_commit)?;
        let r = registration(scope, &raw, claim.map(|c| &c.nf))?;
        if h.record_seq == 1 {
            owner_signed(&r.owner_pin, &registration_message(scope, &raw, claim.map(|c| &c.nf)), sig)?;
        }
        if let Some(c) = claim {
            if h.mode_tag != 3 || h.name_key != bytes(&c.name_key)? || h.owner_principal_commit != c.principal || h.record_seq != 1 {
                return Err("not the approved name and owner".into());
            }
        } else if h.record_seq == 1 || r.mode == od::Mode::WebAttested {
            let msg = r.statement(&home(scope), &top);
            let proof = attest.ok_or("missing locator authorization")?;
            if r.mode == od::Mode::WebAttested {
                setup.web_quorum()?.verify(&msg, proof)?;
            } else {
                signed(&setup.notary, &msg, proof)?;
            }
        }
        let judge = Checked { home: home(scope), top, registration: r.clone(), payload };
        if forced {
            if h.record_seq != 1 { return Err("only a registration can be forced".into()); }
            let f = od::Forced { enqueued_slot: self.machine.slot(), of: r, payload_digest: od::Forced::digest(payload) };
            self.step(&judge, &od::Action::EnqueueForced(f))?;
            if self.step(&judge, &od::Action::DrainForced(payload.to_vec()))?.is_some() {
                // Keep the refusal in the account and replay log. It does
                // not consume a record slot or publish a living row.
                return Ok(());
            }
            if occupied { return Err("inconsistent directory key index".into()); }
        } else if h.record_seq == 1 {
            self.step(&judge, &od::Action::Register(r, payload.to_vec()))?;
        } else {
            let old = self.machine.entry(&r.name_key).ok_or("unknown living record")?;
            if old.mode != r.mode { return Err("cannot change the name mode".into()); }
            // The account checks the signer against the stored pin before installing the signed replacement.
            self.step(&judge, &od::Action::Update(update(scope, &raw)?, hex::decode(sig).map_err(err)?))?;
        }
        if h.record_seq == 1 {
            self.next_slot = h.slot_idx.checked_add(1).ok_or("no more record slots")?;
            self.records.push(raw);
        } else {
            self.records[at] = raw;
        }
        Ok(())
    }

    /// Execute on a private copy. Caller checks the live funding leg and
    /// submits the returned payout in the very same draft.
    pub(crate) fn apply(&mut self, scope: &Hash, authority: &Hash, slot: u64, payload: &[u8], came: Came)
        -> Result<Option<(Lock, ShieldedRecordWire)>, String> {
        let forced = came.forced();
        let op = Op::decode(payload)?;
        if op.encode() != payload { return Err("non-canonical directory operation".into()); }
        if forced && !matches!(op, Op::Register { .. }) { return Err("not a registration".into()); }
        self.advance(slot)?;
        let mut payout = None;
        match op {
            Op::Configure { setup, signature } => {
                if self.setup.is_some() || &setup.authority != authority { return Err("wrong directory authority or repeated setup".into()); }
                signed(authority, &setup.message(scope), &signature)?;
                if let Some(web) = &setup.web_notaries { web.validate()?; }
                if !setup.schedules.is_empty() {
                    setup.web_quorum()?;
                    NotaryFactVerifier::new(hex::decode(&setup.fact_notary).map_err(err)?).map_err(err)?;
                }
                let epoch = setup.committee()?.map_or(0, |p| p.epoch());
                if setup.schedules.len() > 128 || setup.threshold > setup.schedules.len()
                    || (setup.threshold == 0) != setup.schedules.is_empty() { return Err("invalid release quorum".into()); }
                let mut members = std::collections::BTreeSet::new();
                for s in &setup.schedules {
                    let c = decode_schedule_commitment_56(&bytes(&s.commitment)?);
                    if !members.insert(c.member) || c.count == 0 || hex::decode(&s.auth_pk).map_err(err)?.len() != 1952 {
                        return Err("bad release seat".into());
                    }
                }
                self.machine = od::Directory::genesis(bytes(&setup.toprf_key_commit)?, od::FORCE_WINDOW);
                self.machine.epoch = epoch;
                self.advance(slot)?;
                self.setup = Some(setup);
            }
            Op::Register { record, signature, attestation } =>
                self.register(scope, payload, came, &record, &signature, None, attestation.as_deref())?,
            Op::Lock { lock, signature } => {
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
                let verifier = claim.verifier(scope, self.setup.as_ref().ok_or("no notary")?)?;
                self.board.approve_claim(claim.request()?, &verifier).map_err(err)?;
                self.approvals.insert(claim.nf, claim);
            }
            Op::Graduate { nf, record, signature, gate_sig, discovery } => {
                let c = self.approvals.remove(&nf).ok_or("not approved or already swept")?;
                let req = c.request()?;
                let lock = self.locks.remove(&req.slot_tag).ok_or("no escrow")?;
                let msg = registration_message(scope, &hex::decode(&record).map_err(err)?, Some(&nf));
                signed(&lock.gate, &digest50_framed(b"solana-squared.graduate/v2", &[&msg, &lock.message(scope)]), &gate_sig)?;
                self.register(scope, payload, Came::Batch, &record, &signature, Some(&c), None)?;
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

    fn close(&mut self, slot: u64) -> Result<(), String> {
        self.advance(slot)?;
        self.step(&Clock, &od::Action::SealBatch(slot))?;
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
        next.close(slot)?;
        next.pins(scope)?;
        let next = Arc::new(next);
        *kept = Some((slot, next.clone()));
        Ok(next)
    }

    /// The descriptor's hash and the compact root, from one pass over the
    /// records. The tables are checked to fit and compiled where they are served.
    fn pins(&self, scope: &Hash) -> Result<(Hash, DirectoryRoot), String> {
        self.pins.get_or_init(|| {
            let setup = self.setup.as_ref().ok_or("no directory setup")?;
            let d = CompactServer::describe(*scope, &self.machine.preimage(), setup.committee()?.as_ref(), &self.records).map_err(err)?;
            if d.state != self.machine.commitment() {
                return Err("compact records disagree with directory account".into());
            }
            Ok((sha256(&d.descriptor), d.root))
        }).clone()
    }

    pub(crate) fn mail(&self, scope: &Hash, mail: &Hash) -> Hash {
        if self.setup.is_none() { return *mail; }
        let (descriptor, root) = self.pins(scope).expect("checked at seal or restore");
        binding(scope, mail, &self.chain, &self.machine.commitment(), &descriptor, &root)
    }

    /// A light reader checks the binding above with the account proof and
    /// the v1 opening. No reader has to trust a mirror's descriptor hash.
    pub fn metadata(&self, scope: &Hash, mail: &Hash, whole: bool) -> Result<Value, String> {
        if self.setup.is_none() { return Ok(Value::Null); }
        let (descriptor, root) = self.pins(scope)?;
        let mut value = json!({
            "scope": hex::encode(scope), "chain": hex::encode(self.chain), "mail": hex::encode(mail),
            "slot": self.machine.slot(), "nextSlot": self.next_slot, "count": self.records.len(), "dirStateCommit": hex::encode(self.machine.commitment()),
            "preimage": hex::encode(self.machine.preimage()), "snapshot": hex::encode(descriptor), "root": hex::encode(root.to_bytes()),
            "epoch": self.machine.epoch, "batchSeq": self.machine.batch_seq(), "queueHead": hex::encode(self.machine.queue_head()),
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
        let mut state = Self::default();
        if r.is_empty() { return Some(state); }
        if r.fixed::<8>()? != *MAGIC { return None; }
        while !r.is_empty() {
            let (slot, came, payload) = (r.u64()?, Came::read(r.u8()?)?, r.slice(MAX_TX_BYTES)?);
            if payload.is_empty() {
                if came.forced() { return None; }
                state.close(slot).ok()?;
            } else {
                let authority = match Op::decode(payload).ok()? {
                    Op::Configure { setup, .. } => setup.authority,
                    _ => state.setup.as_ref()?.authority,
                };
                state.apply(scope, &authority, slot, payload, came).ok()?;
            }
        }
        if !state.log.last()?.2.is_empty() { return None; }
        state.pins(scope).ok()?;
        Some(state)
    }
}

impl Book {
    pub(crate) fn v2(&mut self, names: &mut Arc<Names>, authority: &Hash, slot: u64, payload: &[u8], forced: bool)
        -> Result<Option<(Lock, ShieldedRecordWire)>, String> {
        let inbox = forced;
        if !inbox { self.room()?; }
        // FOCIL and ordinary first registrations follow the same FIFO
        // transition as completed uploads, including its refusal semantics.
        let first = matches!(Op::decode(payload)?, Op::Register { ref record, .. }
            if header(&hex::decode(record).map_err(err)?)?.record_seq == 1);
        let came = if inbox { Came::L1 } else if first { Came::Queued } else { Came::Batch };
        let mut next = (*names.v2).clone();
        let output = next.apply(&names.dir.directory_scope(), authority, slot, payload, came)?;
        if !inbox && next.machine.receipts().len() != names.v2.machine.receipts().len() {
            return Err("registration refused".into());
        }
        // No act leaves a state its batch cannot close. A key or a sidecar that
        // the pinned tables cannot hold is refused here, with the act that
        // brings it, whether it registers or updates.
        let next = Arc::new(next);
        next.closed(&names.dir.directory_scope(), slot)?;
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
