// SPDX-License-Identifier: AGPL-3.0-or-later
//! Accounts under a post-quantum wallet's key: `need` of a keyset's ML-DSA-65 devices sign what a leg
//! states (Lean `PanZk.Bushel.PqSmartWallet`: `Keyset`, `quorum`, `walletCtx`).
//!
//! A leg of such an account comes in one of two forms.
//!
//! * **Signed** ([`check_signed`]): device positions, each with its 3,309-byte FIPS 204 signature,
//!   checked one by one as an L1 receiver checks them (`quorum mldsa65`).
//! * **Stripped** ([`claims_of`]): device positions, each with the 48-byte challenge hash `c̃` of a
//!   signature the leg does not carry. The kernel runs the leg and leaves a [`SigClaim`] per position
//!   (Lean `runStripped` collecting its statements); the batch carries one [`Aggregate`], a
//!   `dsig_realcrypto::mldsa65_dovetail` proof that for every claim there are `z, h` with
//!   `verifyDecoded 2 (ExpandA ρ) t1 μ c̃ z h`, and the receiver accepts the batch only with it
//!   ([`Aggregate::verify`]; Lean `DecodedBatchProof`, `stripped_run_sound_decoded`).
//!
//! The devices' keys are not in a leg or a batch: a receiver knows them by digest ([`DeviceKeys`]),
//! as it knows the instances it may meet, and keeps each key's expanded matrix for every batch.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex, OnceLock};

use dsig_binfield::BinTranscript;
use dsig_realcrypto::mldsa65::{self, CTILDE_BYTES, Signature};
use dsig_realcrypto::mldsa65_dovetail::{
    KeyData, MlDsaBatchProof, OuterLab71Commitment, OuterLab71Params, PublicRecord, SecurityTier, Statement, params, prove,
    verify,
};

use super::Digest;
use dregg_authmesh::digest50;
use dsig_field::keccak::shake256;

/// What a device goes by: the first 32 of the 64 bytes that FIPS 204 hashes its key to, as the ledger names a digest (Lean `deviceName`).
pub fn device_name(pk: &[u8]) -> Digest {
    let mut tr = [0; 64];
    shake256(pk, &mut tr);
    let mut d = [0; 50];
    d[..32].copy_from_slice(&tr[..32]);
    d
}

/// Lean `walletCtx`: the FIPS 204 context string of every wallet signature.
pub const WALLET_CTX: &[u8] = b"dregg/pq-wallet/v1";

/// The digest a device's key goes by.
pub fn device_digest(pk: &[u8]) -> Digest {
    digest50(b"solana-squared.pq-device/v1", &[pk])
}

/// Lean `Keyset` with its quorum: the devices by their keys' digests, and how many must sign.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Keyset {
    pub need: u8,
    pub devices: Vec<Digest>,
}

impl Keyset {
    pub fn digest(&self) -> Digest {
        let devices: Vec<u8> = self.devices.iter().flatten().copied().collect();
        digest50(b"solana-squared.vk.pq-wallet/v1", &[&[self.need], &devices])
    }

    /// Lean `quorum` without the signatures: at least `need` positions, no two the same, each a
    /// device of the keyset. The devices' digests, in the approval's order.
    fn signers(&self, positions: impl Iterator<Item = u8>) -> Result<Vec<Digest>, String> {
        let positions: Vec<u8> = positions.collect();
        if self.need == 0 || positions.len() < self.need as usize {
            return Err("fewer devices than the wallet needs".into());
        }
        let mut seen = positions.clone();
        seen.sort_unstable();
        seen.dedup();
        if seen.len() != positions.len() {
            return Err("a device signs twice".into());
        }
        positions.iter().map(|&p| self.devices.get(p as usize).copied().ok_or_else(|| "no such device".to_string())).collect()
    }
}

/// The device keys a receiver knows, each with what the batch verifier needs of it.
#[derive(Clone, Debug, Default)]
pub struct DeviceKeys(BTreeMap<Digest, Arc<KeyData>>);

impl DeviceKeys {
    /// Know the key `pk` (1,952 bytes), and return the digest it goes by. In wallets under a book's key it goes by its name ([`device_name`]), and is known by that too.
    pub fn add(&mut self, pk: &[u8]) -> Option<Digest> {
        let d = device_digest(pk);
        if !self.0.contains_key(&d) {
            let key = KeyData::new(pk)?;
            self.0.insert(device_name(pk), key.clone());
            self.0.insert(d, key);
        }
        Some(d)
    }

    pub fn get(&self, d: &Digest) -> Result<&Arc<KeyData>, String> {
        self.0.get(d).ok_or_else(|| "a device key this receiver does not know".to_string())
    }
}

/// Device positions, each with a FIPS 204 signature (Lean `Approval`).
pub type SignedApproval = Vec<(u8, Vec<u8>)>;

/// Device positions, each with the challenge hash `c̃` of a signature the batch's aggregate proves.
pub type StrippedApproval = Vec<(u8, [u8; CTILDE_BYTES])>;

/// One signature a stripped leg leaves to the batch's aggregate: the device, the signed digest and
/// the signature's `c̃`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct SigClaim {
    pub device: Digest,
    pub signed: Digest,
    pub c_tilde: [u8; CTILDE_BYTES],
}

/// Check a signed approval of the digest `signed` (a leg statement's, or a handover's).
pub fn check_signed(keys: &DeviceKeys, ks: &Keyset, signed: &Digest, approval: &SignedApproval) -> Result<(), String> {
    let devices = ks.signers(approval.iter().map(|a| a.0))?;
    for (d, (_, signature)) in devices.iter().zip(approval) {
        if !mldsa65::verify(&keys.get(d)?.pk.bytes, signed, WALLET_CTX, signature) {
            return Err("a device's signature".into());
        }
    }
    Ok(())
}

/// What a stripped approval of the digest `signed` leaves to be proved.
pub fn claims_of(keys: &DeviceKeys, ks: &Keyset, signed: &Digest, approval: &StrippedApproval) -> Result<Vec<SigClaim>, String> {
    let devices = ks.signers(approval.iter().map(|a| a.0))?;
    devices
        .into_iter()
        .zip(approval)
        .map(|(device, &(_, c_tilde))| {
            keys.get(&device)?;
            Ok(SigClaim { device, signed: *signed, c_tilde })
        })
        .collect()
}

/// A device's signature of `signed` as a stripped approval carries it, and as the aggregate's prover
/// needs it. `None` when the signature does not verify, or its `SampleInBall` needs a third block
/// (the aggregate proves two): such a signature goes in a signed approval.
pub fn strip(pk: &[u8], signed: &Digest, signature: &[u8]) -> Option<([u8; CTILDE_BYTES], Signature)> {
    if !mldsa65::verify(pk, signed, WALLET_CTX, signature) {
        return None;
    }
    let s = Signature::from_bytes(signature)?;
    mldsa65::sample_in_ball_blocks(&s.c_tilde, 2)?;
    Some((s.c_tilde, s))
}

/// Claims an aggregate was verified for. Only [`Aggregate::proven`] makes one that holds any.
#[derive(Clone, Debug, Default)]
pub struct Proven(BTreeSet<SigClaim>);

impl Proven {
    pub fn holds(&self, claim: &SigClaim) -> bool {
        self.0.contains(claim)
    }
}

/// One proof of every signature a batch's stripped legs left out.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Aggregate {
    pub root: OuterLab71Commitment,
    pub proof: MlDsaBatchProof,
}

/// The `Ring71` tier of an [`Aggregate`]'s opening. A stripped leg is accepted on the aggregate in
/// place of its ML-DSA-65 signatures (NIST category 3), so the aggregate is opened at the stronger
/// of the two tiers: `delta_0 <= 1.003409`, `145.7`-bit classical / `128.2`-bit quantum Core-SVP,
/// `2^-131.69` a fold round. An aggregate of 32 signatures is 183,780 B and verifies in 36 ms at
/// this tier, against 168,159 B and 21 ms at `Everyday80` (12 threads, Apple M2 Max, 2026-12-23).
pub const AGGREGATE_TIER: SecurityTier = SecurityTier::Standard128;

/// The opening's parameters for `records` signatures at [`AGGREGATE_TIER`], made once for each size.
fn params_for(records: usize) -> Result<Arc<OuterLab71Params>, String> {
    static PARAMS: OnceLock<Mutex<BTreeMap<usize, Arc<OuterLab71Params>>>> = OnceLock::new();
    let mut made = PARAMS.get_or_init(Default::default).lock().expect("no holder panics");
    if let Some(p) = made.get(&records) {
        return Ok(p.clone());
    }
    let seed = *digest50(b"solana-squared.pq-aggregate.params/v1", &[]).first_chunk::<32>().expect("32 bytes");
    let p = Arc::new(params(records, AGGREGATE_TIER, seed).ok_or("a batch of signatures too large for the opening")?);
    made.insert(records, p.clone());
    Ok(p)
}

/// The record of a signature by `key` on `message` under the FIPS 204 context `ctx`.
pub(super) fn record(key: &Arc<KeyData>, message: &[u8], ctx: &[u8], c_tilde: [u8; CTILDE_BYTES]) -> Result<PublicRecord, String> {
    let m_prime = mldsa65::format_message(message, ctx).ok_or("a context of more than 255 bytes")?;
    PublicRecord::for_key(key, &m_prime, c_tilde).ok_or_else(|| "a challenge hash the aggregate cannot prove".to_string())
}

fn records(keys: &DeviceKeys, claims: &[SigClaim]) -> Result<Vec<PublicRecord>, String> {
    claims.iter().map(|c| record(keys.get(&c.device)?, &c.signed, WALLET_CTX, c.c_tilde)).collect()
}

/// The aggregate's statement: the records, the last repeated up to a power of two.
fn statement(mut records: Vec<PublicRecord>) -> Result<Statement, String> {
    let last = records.last().ok_or("no claims")?.clone();
    records.resize(records.len().next_power_of_two(), last);
    Ok(Statement::new(records))
}

fn transcript() -> BinTranscript {
    BinTranscript::new(b"solana-squared/pq-aggregate/v1")
}

impl Aggregate {
    /// Prove `claims` from the signatures they are of, in their order.
    pub fn prove(keys: &DeviceKeys, claims: &[SigClaim], signatures: &[Signature], seed: [u8; 32]) -> Result<Self, String> {
        Self::prove_records(records(keys, claims)?, signatures, seed)
    }

    /// [`Self::prove`] of any records: a wallet's, or votes of a committee ([`super::blind_seq`]).
    pub(super) fn prove_records(records: Vec<PublicRecord>, signatures: &[Signature], seed: [u8; 32]) -> Result<Self, String> {
        if signatures.len() != records.len() {
            return Err("a signature for each claim".into());
        }
        let st = statement(records)?;
        let mut signatures = signatures.to_vec();
        let last = signatures.last().ok_or("no claims")?.clone();
        signatures.resize(st.len(), last);
        let prm = params_for(st.len())?;
        let (root, proof) = prove(&prm, &st, &signatures, seed, &mut transcript()).map_err(|e| format!("the aggregate's witness: {e:?}"))?;
        Ok(Aggregate { root, proof })
    }

    /// Every claim's signature exists: for each, `z` and `h` that FIPS 204 verification accepts
    /// with the claim's `c̃` under its device's key.
    pub fn verify(&self, keys: &DeviceKeys, claims: &[SigClaim]) -> Result<(), String> {
        self.verify_records(records(keys, claims)?)
    }

    /// [`Self::verify`] of any records.
    pub(super) fn verify_records(&self, records: Vec<PublicRecord>) -> Result<(), String> {
        let st = statement(records)?;
        let prm = params_for(st.len())?;
        verify(&prm, &self.root, &st, &self.proof, &mut transcript()).map_err(|e| format!("the signatures' aggregate: {e:?}"))
    }

    /// [`Self::verify`], keeping what was proved: a court that judges one step of the batch accepts
    /// its stripped legs by it ([`super::evidence::Verifier::proven`]).
    pub fn proven(&self, keys: &DeviceKeys, claims: &[SigClaim]) -> Result<Proven, String> {
        self.verify(keys, claims)?;
        Ok(Proven(claims.iter().cloned().collect()))
    }

    /// The bytes a batch carries for it.
    pub fn wire_len(&self) -> usize {
        self.root.to_wire_bytes().len() + self.proof.to_bytes().len()
    }
}
