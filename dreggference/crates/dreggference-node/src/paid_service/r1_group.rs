//! A funded private buyer's R1 consumption policy. A group has one fixed
//! price, 24 sequential Bushel calls and one D12 PayWord release. Only the
//! buyer checks decryption. The trusted local buyer seals its own decision
//! for restart. No recipient treats this checkpoint as a proof of arithmetic.
pub mod evidence;
mod funding;
mod host;
mod publication;
mod schedule;

use super::{r1, REGISTERED};
use crate::{
    dpw_packed_gpu::{DpwPackedGpuClient, DPW_MSG_QUERY_PACKED_MULTI, DPW_MSG_STREAM_PACKED_QUERY},
    inference::InferenceError,
    worker_ed448::WorkerQueryAuth,
};
use aes_gcm_siv::{
    aead::{Aead, KeyInit, Payload},
    Aes256GcmSiv, Nonce,
};
use dreggference_wire::{pool5_payword::Pool5PayWordChannelTerms as Terms, receipt::sha256};
use evidence::GroupEvidence;
use host::GroupHost;
use std::time::{Duration, Instant};
use std::{
    path::PathBuf,
    sync::{Arc, Mutex},
};
use zeroize::Zeroizing;

type Word = [u8; 32];
const ZERO: Word = [0; 32];

/// Absolute matrix position and cumulative D12 settlement for one group.
/// The primary retains a refund even after the terminal group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupPlan {
    pub first: u32,
    pub terminal: bool,
    pub earned: u64,
    pub refund: u64,
}

/// First match in the table emitted by Dreggference.R1Session.Policy.
/// This checks numeric terms only. The caller must authenticate the
/// channel and its evidence before using an answer to release or collect.
pub fn plan(terms: &Terms, tick: u32) -> Result<GroupPlan, String> {
    let key = (terms.max_ticks, terms.unit_price, terms.expiry_slot, tick);
    schedule::ROWS
        .iter()
        .find(|(k, _)| *k == key)
        .map(|(_, row)| *row)
        .ok_or_else(|| "unexpected R1 schedule or exhausted work".into())
}

struct Active {
    host: GroupHost,
    evidence: GroupEvidence,
    spent: Duration,
}

pub struct Buyer {
    outbox: PathBuf,
    key: Zeroizing<Word>,
    leaf: Word,
    scope: Word,
    terms: Terms,
    funding: Word,
    worker: [u8; 57],
    pq: Word,
    request: Word,
    next: Option<(u32, GroupPlan)>,
    prior: Word,
    live: Arc<Mutex<Option<Active>>>,
}

// An exact retry must generate the same portal candidate. The key is
// specific to this decision and AES-GCM-SIV tolerates nonce reuse if two
// honest processes propose different images for the same tick.
fn cipher(key: &Word, binding: &Word) -> Aes256GcmSiv {
    let mut h = blake3::Hasher::new_derive_key("Dregg R1 checkpoint encryption v1");
    h.update(key);
    h.update(binding);
    Aes256GcmSiv::new(h.finalize().as_bytes().into())
}

fn sign(key: &Word, binding: &Word) -> blake3::Hash {
    blake3::keyed_hash(key, binding)
}

/// Fail closed on a mismatched older buyer before crediting its frame.
/// This checks publication only. The private buyer authenticates the
/// image and authorizes the tick, and the SDK verifies the PayWord.
pub fn require_publication(outbox: &std::path::Path, leaf: Word, tick: u32) -> Result<(), String> {
    let image =
        publication::recover(outbox, leaf, tick)?.ok_or("missing selected R1 buyer image")?;
    if image.len() <= 164 + 16 {
        return Err("no payable R1 checkpoint".into());
    }
    Ok(())
}

/// Exclude issuance before declaring a stopped order idle. The owner
/// must hold the local order lock and check the original lease and expiry.
/// A selected first group wins even when its voucher hasn't been sent.
pub fn retire_unissued(outbox: &std::path::Path, leaf: Word, funding: Word) -> Result<(), String> {
    let idle = idle_digest(outbox, leaf, funding)?;
    publication::commit(outbox, leaf, 1, &idle)?;
    Ok(())
}

/// A cold receipt reader checks the chosen successor without publishing it.
pub fn require_retirement(outbox: &std::path::Path, leaf: Word, funding: Word) -> Result<(), String> {
    let idle = idle_digest(outbox, leaf, funding)?;
    if publication::recover(outbox, leaf, 1)?.as_deref() != Some(idle.as_slice()) {
        return Err("missing selected R1 retirement".into());
    }
    Ok(())
}

fn idle_digest(outbox: &std::path::Path, leaf: Word, funding: Word) -> Result<Word, String> {
    let mandate = r1::read(&outbox.join("r1-mandate-1"), 32)?;
    if mandate.len() != 32
        || outbox
            .join("authorized")
            .try_exists()
            .map_err(|e| e.to_string())?
    {
        return Err("missing R1 mandate or existing authorization".into());
    }
    Ok(sha256(&[b"R1/idle/v1", &leaf, &funding, &mandate]))
}

fn encrypt(key: &Word, binding: &Word, image: &[u8]) -> Result<Vec<u8>, String> {
    cipher(key, binding)
        .encrypt(
            &Nonce::default(),
            Payload {
                msg: image,
                aad: binding,
            },
        )
        .map_err(|_| "R1 checkpoint encryption failed".into())
}

fn decrypt(key: &Word, binding: &Word, image: &[u8]) -> Result<Zeroizing<Vec<u8>>, String> {
    cipher(key, binding)
        .decrypt(
            &Nonce::default(),
            Payload {
                msg: image,
                aad: binding,
            },
        )
        .map(Zeroizing::new)
        .map_err(|_| "R1 checkpoint authentication failed".into())
}

impl Buyer {
    #[allow(clippy::too_many_arguments)]
    pub fn open(
        outbox: PathBuf,
        key: Zeroizing<Word>,
        scope: Word,
        leaf: Word,
        terms: Terms,
        worker: [u8; 57],
        pq: Word,
        prompt: Word,
    ) -> Result<Self, String> {
        let funding = funding::check(&outbox, &terms, scope, leaf)?;
        let initial = plan(&terms, 1)?;
        let request = sha256(&[
            b"R1/buyer/v1",
            &scope,
            &leaf,
            &terms.app_tag(),
            &funding,
            &worker,
            &pq,
            &REGISTERED,
            &prompt,
            &initial.first.to_le_bytes(),
        ]);
        Ok(Self {
            outbox,
            key,
            leaf,
            scope,
            terms,
            funding,
            worker,
            pq,
            request,
            next: Some((1, initial)),
            prior: ZERO,
            live: Arc::new(Mutex::new(None)),
        })
    }

    fn current(&self) -> Result<(u32, GroupPlan), String> {
        self.next.ok_or_else(|| "R1 work exhausted".into())
    }

    fn binding(&self, tick: u32) -> Word {
        sha256(&[
            b"R1/authority/v1",
            &self.request,
            &self.prior,
            &tick.to_le_bytes(),
        ])
    }

    fn check_live(&self) -> Result<(), String> {
        if funding::check(&self.outbox, &self.terms, self.scope, self.leaf)? != self.funding {
            return Err("R1 funding changed".into());
        }
        Ok(())
    }

    fn begin(&self) -> Result<(), String> {
        let (tick, row) = self.current()?;
        self.check_live()?;
        if publication::recover(&self.outbox, self.leaf, tick)?.is_some() {
            return Err("R1 decision already committed, recover it before dispatch".into());
        }
        let binding = self.binding(tick);
        // Persist the exact funding and job mandate before the first query.
        let tag = sign(&self.key, &binding);
        r1::immutable(
            &self.outbox.join(format!("r1-mandate-{tick}")),
            tag.as_bytes(),
        )?;
        let host = GroupHost::new(*self.key, binding, u64::from(row.first + 1))?;
        let evidence = GroupEvidence::new(self.leaf, self.worker, self.pq, row.first)?;
        *self.live.lock().map_err(|_| "R1 lock")? = Some(Active {
            host,
            evidence,
            spent: Duration::ZERO,
        });
        Ok(())
    }

    pub fn attach(&self, client: &mut DpwPackedGpuClient) -> Result<(), String> {
        self.begin()?;
        let gate = self.live.clone();
        let (leaf, pq) = (self.leaf, self.pq);
        client
            .set_before_send(move |op, frame| {
                if op == DPW_MSG_STREAM_PACKED_QUERY {
                    return Err(InferenceError::Gguf("expected managed R1 barrier".into()));
                }
                if op != DPW_MSG_QUERY_PACKED_MULTI {
                    return Ok(());
                }
                let start = Instant::now();
                let q = authorization(frame).map_err(InferenceError::Gguf)?;
                if q.channel != leaf {
                    return Err(InferenceError::Gguf(
                        "R1 authorization for different lease".into(),
                    ));
                }
                let mut current = gate
                    .lock()
                    .map_err(|_| InferenceError::Gguf("R1 lock".into()))?;
                let live = current
                    .as_mut()
                    .ok_or_else(|| InferenceError::Gguf("no live R1 group".into()))?;
                live.host
                    .suspend(leaf, 1, q.seq, q.query_root, pq)
                    .map_err(InferenceError::Gguf)?;
                live.spent += start.elapsed();
                Ok(())
            })
            .map_err(|e| e.to_string())
    }

    pub fn accept(&self, client: &mut DpwPackedGpuClient) -> Result<(), String> {
        let start = Instant::now();
        let (receipt, payment) = client
            .take_verified_projection()
            .ok_or("missing checked R1 response")?;
        let mut current = self.live.lock().map_err(|_| "R1 lock")?;
        // Any failure retires the in-memory group. An accepted Bushel
        // turn must never be retried against a half-updated accumulator.
        let mut live = current.take().ok_or("no live R1 group")?;
        live.host.accept(&receipt, &payment)?;
        live.evidence.push(receipt, payment)?;
        live.spent += start.elapsed();
        *current = Some(live);
        Ok(())
    }

    fn delivery(&self, row: GroupPlan) -> Result<Word, String> {
        if !row.terminal {
            return Ok(ZERO);
        }
        // private_step has already compared the local replay, published
        // the answer and synced its pin. Never publish a terminal approval earlier.
        let bytes = r1::read(&self.outbox.join("result.bin"), 144)?;
        if bytes.len() != 144 || &bytes[..8] != b"DRGBUY01" || bytes[8..40] != self.leaf {
            return Err("R1 delivery for wrong channel".into());
        }
        Ok(sha256(&[&bytes]))
    }

    pub fn commit(&self, tick: u32) -> Result<(), String> {
        let start = Instant::now();
        let (expected, row) = self.current()?;
        if tick != expected {
            return Err("out of order R1 commit".into());
        }
        let active = self
            .live
            .lock()
            .map_err(|_| "R1 lock")?
            .take()
            .ok_or("missing active R1 group")?;
        let group = active.evidence.finish()?;
        let (image, pin, root) = active.host.seal()?;
        self.check_live()?;
        let mut bytes = Zeroizing::new(Vec::with_capacity(image.len() + 164));
        bytes.extend_from_slice(&group.digest());
        bytes.extend_from_slice(&self.delivery(row)?);
        bytes.extend_from_slice(&pin);
        bytes.extend_from_slice(&root);
        bytes.extend_from_slice(&image);
        let bytes = encrypt(&self.key, &self.binding(tick), &bytes)?;
        publication::commit(&self.outbox, self.leaf, tick, &bytes)?;
        eprintln!(
            "R1 committed tick={tick} first={} count=24 bytes={} terminal={} turns_us={} commit_us={}",
            row.first + 1, bytes.len(), row.terminal, active.spent.as_micros(), start.elapsed().as_micros()
        );
        Ok(())
    }

    /// Re-read the winner even on the unbroken path. Only its exact tick
    /// may be sent to the existing D12 payer. Keys and outbox are private.
    pub fn authorize(&mut self, tick: u32) -> Result<(), String> {
        let start = Instant::now();
        let (expected, row) = self.current()?;
        if tick != expected {
            return Err("out of order R1 release".into());
        }
        let binding = self.binding(tick);
        let mandate = r1::read(&self.outbox.join(format!("r1-mandate-{tick}")), 32)?;
        if mandate.as_slice() != sign(&self.key, &binding).as_bytes() {
            return Err("R1 mandate mismatch".into());
        }
        let bytes =
            publication::recover(&self.outbox, self.leaf, tick)?.ok_or("no committed R1 group")?;
        let body = decrypt(&self.key, &binding, &bytes)?;
        // evidence digest, delivery digest, host pin, boundary, image
        if body.len() <= 164 || body[..32] == ZERO || body[32..64] != self.delivery(row)? {
            return Err("R1 decision or delivery mismatch".into());
        }
        let pin = body[64..114].try_into().unwrap();
        let root = GroupHost::recover(
            *self.key,
            binding,
            u64::from(row.first + 1),
            &body[164..],
            &pin,
        )?;
        if root != body[114..164] {
            return Err("R1 checkpoint root mismatch".into());
        }
        self.check_live()?;
        self.next = if row.terminal {
            None
        } else {
            Some((tick + 1, plan(&self.terms, tick + 1)?))
        };
        self.prior = sha256(&[&bytes]);
        eprintln!(
            "R1 restored tick={tick} authorize_us={}",
            start.elapsed().as_micros()
        );
        Ok(())
    }

    /// Only an armed, unselected group can be abandoned on controller
    /// recovery. Corrupt or missing selected bytes are always an error.
    pub fn incomplete(&self) -> Result<bool, String> {
        let (tick, _) = self.current()?;
        self.check_live()?;
        let tag = r1::read(&self.outbox.join(format!("r1-mandate-{tick}")), 32)?;
        if tag.as_slice() != sign(&self.key, &self.binding(tick)).as_bytes() {
            return Err("R1 recovery mandate mismatch".into());
        }
        Ok(publication::recover(&self.outbox, self.leaf, tick)?.is_none())
    }

    pub fn advance(&self) -> Result<(), String> {
        if self.next.is_some() {
            self.begin()?;
        }
        Ok(())
    }
}

// Parse the one-entry, inline-QAUTH R1 barrier produced by the packed client.
// Reject other geometries before the worker sees the query.
fn authorization(frame: &[u8]) -> Result<WorkerQueryAuth, String> {
    if frame.len() <= 339
        || frame[..4] != [0, 1, 0, 0]
        || frame[4..12] != [0; 8]
        || u32::from_le_bytes(frame[12..16].try_into().unwrap()) as usize != frame.len() - 16
    {
        return Err("expected one R1 barrier".into());
    }
    let inner = &frame[16..];
    if inner[19] & 3 != 3
        || inner[311..315] != [0; 4]
        || inner[315..319] != 1u32.to_le_bytes()
        || u32::from_le_bytes(inner[319..323].try_into().unwrap()) as usize != inner.len() - 323
    {
        return Err("expected inline authenticated R1 slice".into());
    }
    let q = WorkerQueryAuth::from_bytes(&inner[20..311]).ok_or("missing R1 query authorization")?;
    if q.fee != 0 || !q.verify() {
        return Err("invalid R1 authorization".into());
    }
    Ok(q)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn planned_groups_agree_with_payword_settlement_outputs() {
        use dreggference_wire::{
            pool5::{pool5_owner_root, pool5_pk_prf, SparsePool5Tree, POOL5_QUAD_DEPTH},
            pool5_payword::{
                Pool5PayWordSettleWitness, ShieldedPayWordPayer, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            },
        };
        let owner = pool5_owner_root(&pool5_pk_prf(&[3; 32]), &[4; 32]);
        for (capacity, start) in [(5, 0), (3, 24), (2, 48), (1, 72)] {
            let mut payer =
                ShieldedPayWordPayer::new([1; 32], [2; 32], capacity, 2, 500, owner, [5; 32])
                    .unwrap();
            let terms = *payer.terms();
            let deposit_amt = terms.registered_amount().unwrap();
            let note = terms.channel_note([6; 32], deposit_amt, &[7; 32], [8; 24]);
            let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
            let (index, pool_root) = tree.insert(note.commitment()).unwrap();
            let mut tick = 1;
            for first in (start..96).step_by(24) {
                let row = plan(&terms, tick).unwrap();
                assert_eq!((row.first, row.terminal), (first, first == 72));
                let witness = Pool5PayWordSettleWitness {
                    depth: tree.depth(),
                    max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
                    pool_root,
                    pool_scope: [2; 32],
                    asset_id: note.asset_id,
                    deposit_amt,
                    salt_in: note.salt,
                    leaf_idx: index.into(),
                    chan_secret: [7; 32],
                    terms,
                    path: tree.opening(index).unwrap().0,
                    k: tick.into(),
                    tick_preimage: payer.issue_tick(tick).unwrap().preimage,
                    payee_salt: [9; 24],
                    auth_sk: [3; 32],
                    auth_guardian_policy_root: [4; 32],
                    binding: [10; 32],
                };
                let (stmt, _) = witness.build_statement_and_trace().unwrap();
                let proceeds =
                    terms.payee_proceeds_note(note.asset_id, row.earned, witness.payee_salt);
                assert_eq!(stmt.payee_proceeds_cm, proceeds.commitment());
                let refund = terms.payer_refund_note(note.asset_id, row.refund, note.salt);
                let expected = if row.refund == 0 {
                    ZERO
                } else {
                    refund.commitment()
                };
                assert_eq!(stmt.payer_refund_cm, expected);
                tick += 1;
            }
            // Only the primary still has a valid hash preimage here.
            assert_eq!(payer.issue_tick(tick).is_ok(), capacity == 5);
            assert!(plan(&terms, tick).is_err());
        }
    }

    #[test]
    fn before_send_accepts_only_one_signed_zero_fee_row() {
        let key = dregg_id::ed448::Ed448SigningKey::from_seed([7; 57]);
        let frame = |fee| {
            let auth = WorkerQueryAuth::sign([1; 32], 25, [2; 32], [3; 32], 20, fee, &key);
            let mut f = vec![0u8; 340];
            f[1] = 1;
            f[12..16].copy_from_slice(&324u32.to_le_bytes());
            f[35] = 3;
            f[36..327].copy_from_slice(&auth.to_bytes());
            f[331] = 1;
            f[335] = 1;
            f
        };
        let good = frame(0);
        assert_eq!(authorization(&good).unwrap().seq, 25);
        assert!(authorization(&frame(1)).is_err());
        for n in 0..good.len() {
            assert!(authorization(&good[..n]).is_err());
        }
        for i in [0, 1, 4, 12, 35, 36, 326, 327, 331, 335] {
            let mut bad = good.clone();
            bad[i] ^= 1;
            assert!(authorization(&bad).is_err());
        }
    }
    #[test]
    fn restart_requires_the_same_payer_group_and_image() {
        let key = [1; 32];
        let binding = [2; 32];
        let image = [42; 512];
        let mut bytes = encrypt(&key, &binding, &image).unwrap();
        assert_eq!(bytes, encrypt(&key, &binding, &image).unwrap());
        assert_eq!(&**decrypt(&key, &binding, &bytes).unwrap(), &image);
        assert!(decrypt(&[0; 32], &binding, &bytes).is_err());
        assert!(decrypt(&key, &[3; 32], &bytes).is_err());
        assert!(decrypt(&key, &binding, &bytes[1..]).is_err());
        bytes[35] ^= 1;
        assert!(decrypt(&key, &binding, &bytes).is_err());
    }
}
