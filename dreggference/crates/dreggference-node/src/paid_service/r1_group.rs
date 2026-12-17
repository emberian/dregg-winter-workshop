//! A funded private buyer's R1 consumption policy. A group has one fixed
//! price, 24 sequential Bushel calls and one D12 PayWord release. Only the
//! buyer checks decryption. The trusted local buyer seals its own decision
//! for restart. No recipient treats this checkpoint as a proof of arithmetic.
pub mod evidence;
mod funding;
mod host;
mod publication;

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
const GROUP: u32 = 24;
const ZERO: Word = [0; 32];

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
    offset: u32,
    next: u32,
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
    let mandate = r1::read(&outbox.join("r1-mandate-1"), 32)?;
    if mandate.len() != 32
        || outbox
            .join("authorized")
            .try_exists()
            .map_err(|e| e.to_string())?
    {
        return Err("missing R1 mandate or existing authorization".into());
    }
    let idle = sha256(&[b"R1/idle/v1", &leaf, &funding, &mandate]);
    publication::commit(outbox, leaf, 1, &idle)?;
    Ok(())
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
        let offset = match terms.max_ticks {
            5 => 0,
            n @ 1..=3 => (4 - n as u32) * GROUP,
            _ => return Err("unexpected R1 channel capacity".into()),
        };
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
            &offset.to_le_bytes(),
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
            offset,
            next: 1,
            prior: ZERO,
            live: Arc::new(Mutex::new(None)),
        })
    }

    fn first(&self) -> u32 {
        self.offset + (self.next - 1) * GROUP
    }

    fn binding(&self) -> Word {
        sha256(&[
            b"R1/authority/v1",
            &self.request,
            &self.prior,
            &self.next.to_le_bytes(),
        ])
    }

    fn check_live(&self) -> Result<(), String> {
        if self.first() >= 96
            || funding::check(&self.outbox, &self.terms, self.scope, self.leaf)? != self.funding
        {
            return Err("R1 funding changed or work exhausted".into());
        }
        Ok(())
    }

    fn begin(&self) -> Result<(), String> {
        self.check_live()?;
        if publication::recover(&self.outbox, self.leaf, self.next)?.is_some() {
            return Err("R1 decision already committed, recover it before dispatch".into());
        }
        let binding = self.binding();
        // Persist the exact funding and job mandate before the first query.
        let tag = sign(&self.key, &binding);
        r1::immutable(
            &self.outbox.join(format!("r1-mandate-{}", self.next)),
            tag.as_bytes(),
        )?;
        let host = GroupHost::new(*self.key, binding, u64::from(self.first() + 1))?;
        let evidence = GroupEvidence::new(self.leaf, self.worker, self.pq, self.first())?;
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

    fn delivery(&self) -> Result<Word, String> {
        if self.first() + GROUP != 96 {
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
        if tick != self.next {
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
        bytes.extend_from_slice(&self.delivery()?);
        bytes.extend_from_slice(&pin);
        bytes.extend_from_slice(&root);
        bytes.extend_from_slice(&image);
        let bytes = encrypt(&self.key, &self.binding(), &bytes)?;
        publication::commit(&self.outbox, self.leaf, tick, &bytes)?;
        eprintln!("R1 committed tick={tick} first={} count=24 bytes={} terminal={} turns_us={} commit_us={}",self.first()+1,bytes.len(),self.first()+GROUP==96,active.spent.as_micros(),start.elapsed().as_micros());
        Ok(())
    }

    /// Re-read the winner even on the unbroken path. Only its exact tick
    /// may be sent to the existing D12 payer. Keys and outbox are private.
    pub fn authorize(&mut self, tick: u32) -> Result<(), String> {
        let start = Instant::now();
        if tick != self.next {
            return Err("out of order R1 release".into());
        }
        let binding = self.binding();
        let mandate = r1::read(&self.outbox.join(format!("r1-mandate-{tick}")), 32)?;
        if mandate.as_slice() != sign(&self.key, &binding).as_bytes() {
            return Err("R1 mandate mismatch".into());
        }
        let bytes =
            publication::recover(&self.outbox, self.leaf, tick)?.ok_or("no committed R1 group")?;
        let body = decrypt(&self.key, &binding, &bytes)?;
        // evidence digest, delivery digest, host pin, boundary, image
        if body.len() <= 164 || body[..32] == ZERO || body[32..64] != self.delivery()? {
            return Err("R1 decision or delivery mismatch".into());
        }
        let pin = body[64..114].try_into().unwrap();
        let root = GroupHost::recover(
            *self.key,
            binding,
            u64::from(self.first() + 1),
            &body[164..],
            &pin,
        )?;
        if root != body[114..164] {
            return Err("R1 checkpoint root mismatch".into());
        }
        self.check_live()?;
        self.prior = sha256(&[&bytes]);
        self.next += 1;
        eprintln!(
            "R1 restored tick={tick} authorize_us={}",
            start.elapsed().as_micros()
        );
        Ok(())
    }

    /// Only an armed, unselected group can be abandoned on controller
    /// recovery. Corrupt or missing selected bytes are always an error.
    pub fn incomplete(&self) -> Result<bool, String> {
        self.check_live()?;
        let tag = r1::read(&self.outbox.join(format!("r1-mandate-{}", self.next)), 32)?;
        if tag.as_slice() != sign(&self.key, &self.binding()).as_bytes() {
            return Err("R1 recovery mandate mismatch".into());
        }
        Ok(publication::recover(&self.outbox, self.leaf, self.next)?.is_none())
    }

    pub fn advance(&self) -> Result<(), String> {
        if self.first() < 96 {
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
