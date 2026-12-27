// SPDX-License-Identifier: AGPL-3.0-or-later
//! Transport only. A frame carries the ordinary JSON envelope with empty
//! payload fields, followed by those fields in binary. Public parts and
//! scripts can interleave literal spans and references to whole Flow actions.
//! The exact original bytes reach the same admission, seal and replay checks.
//! No reference is stored in the WAL or in the body store.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::Arc;

use bytes::Bytes;
use serde::de::IgnoredAny;

use super::MAX_PEER_BODY;
use crate::wire::{BinReader, BinWriter, HexBytes, MempoolAction, PayloadBytes, PeerId, WireMsg, packed};

pub(super) const MIME: &str = "application/vnd.solsq.peer-v2";
pub(super) const FULL: &str = "application/vnd.solsq.peer-v2; full=1";
pub(super) const OLD: &str = "application/vnd.solsq.peer-v1";
pub(super) const OLD_FULL: &str = "application/vnd.solsq.peer-v1; full=1";
const MAGIC: &[u8; 8] = b"SSQPEER2";
const V1: &[u8; 8] = b"SSQPEER1";

pub(super) fn content_type(body: &[u8]) -> Option<&'static str> {
    if body.starts_with(MAGIC) { Some(MIME) } else { body.starts_with(V1).then_some(OLD) }
}
const FLOW: &[u8] = br#"{"kind":"flow_curve_order","#;
const MAX_ORDERS: usize = 4096;
type Id = [u8; 32];

#[derive(Default)]
pub(super) struct Cache {
    orders: BTreeMap<Id, Bytes>,
    fifo: VecDeque<Id>,
    bytes: usize,
}

impl Cache {
    pub(super) fn keep(&mut self, order: Bytes) {
        if !order.starts_with(FLOW) || order.len() > crate::book::MOST_ITEMS {
            return;
        }
        self.keep_verified(*blake3::hash(&order).as_bytes(), order);
    }

    fn keep_verified(&mut self, id: Id, order: Bytes) {
        if self.orders.contains_key(&id) {
            return;
        }
        while self.bytes + order.len() > MAX_PEER_BODY || self.fifo.len() >= MAX_ORDERS {
            let old = self.fifo.pop_front().expect("an order to evict");
            self.bytes -= self.orders.remove(&old).expect("queued order").len();
        }
        self.bytes += order.len();
        self.fifo.push_back(id);
        self.orders.insert(id, order);
    }
}

/// What a node has of the orders that others send by their digest, for whoever reckons how much it is sent: a simulator, which passes messages on as they are.
#[derive(Default)]
pub struct Receiver(Cache);

impl Receiver {
    /// The bytes that `msg` of `from` is to this node: its frame, and those of its orders that are not here. `None`: it goes as JSON.
    pub fn is_sent(&mut self, from: PeerId, msg: &WireMsg) -> Option<usize> {
        if !hot(msg) {
            return None;
        }
        let first = encode(Some(from), vec![msg.clone()], Include::References).ok()?;
        let Read::Missing(ids) = decode(&first, Some(from), &mut self.0)? else { return Some(first.len()) };
        let whole = encode(Some(from), vec![msg.clone()], Include::Missing(&ids)).ok()?;
        decode(&whole, Some(from), &mut self.0)?;
        Some(first.len() + whole.len())
    }
}

/// Serialize exactly the action that Draft publishes. The capability stays
/// on the producer path and is never passed to a seat.
pub(super) fn public_order(action: &mut MempoolAction) -> Option<Bytes> {
    let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = action else { return None };
    let private = keeper_cap_hex.take();
    let bytes = serde_json::to_vec(&*action);
    if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = action {
        *keeper_cap_hex = private;
    }
    bytes.ok().map(Bytes::from)
}

/// Only canonical action boundaries are candidates. Everything else,
/// including whitespace, stays literal. Never deserialize the proof strings.
fn orders<'a>(mut bytes: &'a [u8], mut take: impl FnMut(&'a [u8], &'a [u8])) -> &'a [u8] {
    let mut offset = 0;
    while let Some(i) = bytes[offset..].iter().position(|b| *b == b'{') {
        offset += i;
        let tail = &bytes[offset..];
        if tail.starts_with(FLOW) {
            let mut read = serde_json::Deserializer::from_slice(tail).into_iter::<IgnoredAny>();
            if let Some(Ok(_)) = read.next() {
                let (order, rest) = tail.split_at(read.byte_offset());
                // An order larger than a cache entry could never be
                // repaired. Leave its exact bytes in the literal span.
                if order.len() > crate::book::MOST_ITEMS {
                    offset += order.len();
                    continue;
                }
                take(&bytes[..offset], order);
                bytes = rest;
                offset = 0;
                continue;
            }
            break;
        }
        offset += 1;
    }
    bytes
}

/// Single definition of payload order for both directions. Only public
/// parts and the public prefix of a script can contain Flow actions.
fn fields(msg: &mut WireMsg, mut visit: impl FnMut(&mut PayloadBytes, bool) -> Option<()>) -> Option<()> {
    match msg {
        WireMsg::ProposeBlind { public_hex: Some(public), .. } | WireMsg::RequestTicketRelease { public_hex: Some(public), .. } => visit(public, true)?,
        WireMsg::BatchBody { body }
        | WireMsg::ProposeBlock { body: Some(body), .. }
        | WireMsg::LockedBlock { body: Some(body), .. } => {
            visit(&mut body.availability_wire_hex, false)?;
            visit(&mut body.public_hex, true)?;
        }
        WireMsg::CertifySettledBatch { settled_wire_hex, sequencing, .. } => {
            visit(settled_wire_hex, false)?;
            visit(&mut Arc::make_mut(sequencing).public_hex, true)?;
        }
        WireMsg::PublishDaStrip { data_hex, availability_wire_hex, script_hex, .. } => {
            visit(data_hex, false)?;
            visit(availability_wire_hex, false)?;
            if let Some(s) = script_hex {
                visit(s, true)?;
            }
        }
        _ => {}
    }
    Some(())
}

/// V2 appends the payment or certificate after the other fields.
fn proof(msg: &mut WireMsg) -> Option<&mut HexBytes> {
    let seal = match msg {
        WireMsg::FlowPaidIs { paid_hex, .. } => return Some(paid_hex),
        WireMsg::BatchBody { body }
        | WireMsg::ProposeBlock { body: Some(body), .. }
        | WireMsg::LockedBlock { body: Some(body), .. } => body.shows.seal.as_mut(),
        WireMsg::CertifySettledBatch { sequencing, .. } => Arc::make_mut(sequencing).seal.as_mut(),
        _ => None,
    };
    match seal? {
        crate::anchor::SealWire::QAx { qax_cert_hex, .. } => Some(qax_cert_hex),
        _ => None,
    }
}

pub(super) fn hot(msg: &WireMsg) -> bool {
    matches!(msg, WireMsg::FlowPaidIs { .. } | WireMsg::ProposeBlind { public_hex: Some(_), .. } | WireMsg::RequestTicketRelease { public_hex: Some(_), .. }
        | WireMsg::BatchBody { .. }
        | WireMsg::ProposeBlock { body: Some(_), .. } | WireMsg::LockedBlock { body: Some(_), .. }
        | WireMsg::CertifySettledBatch { .. } | WireMsg::PublishDaStrip { .. })
}

pub(super) enum Include<'a> {
    References,
    Missing(&'a BTreeSet<Id>),
    All,
}

fn header(from: Option<PeerId>, messages: &[WireMsg], v2: bool) -> Result<BinWriter, String> {
    let meta = serde_json::to_vec(&(from, messages)).map_err(|e| e.to_string())?;
    let mut w = BinWriter::new();
    w.fixed(if v2 { MAGIC } else { V1 });
    w.bytes(&meta);
    Ok(w)
}

pub(super) fn prime(from: PeerId, order: &[u8]) -> Result<Bytes, String> {
    if !order.starts_with(FLOW) || order.len() > crate::book::MOST_ITEMS {
        return Err("oversized or malformed Flow action".into());
    }
    let mut w = header(Some(from), &[], false)?;
    w.bytes(order);
    Ok(w.finish().into())
}

/// The limit includes all framing, even if every cached order has to
/// travel in the self-contained retry. Each span has two lengths and an id.
fn charge(left: &mut usize, spans: usize, bytes: usize) -> Option<()> {
    *left = left.checked_sub(8 + 40 * spans)?.checked_sub(bytes)?;
    Some(())
}

pub(super) fn encode(from: Option<PeerId>, messages: Vec<WireMsg>, include: Include<'_>) -> Result<Bytes, String> {
    encode_version(from, messages, include, true)
}

pub(super) fn encode_version(from: Option<PeerId>, mut messages: Vec<WireMsg>, include: Include<'_>, v2: bool) -> Result<Bytes, String> {
    // A raw proof loses spelling. Keep V1 metadata if an older sender
    // supplied uppercase digits or whitespace that replay can observe.
    let v2 = v2 && messages.iter_mut().filter_map(proof).all(|b| b.canonical());
    let mut parts = Vec::new();
    let mut proofs = Vec::new();
    for msg in &mut messages {
        fields(msg, |bytes, split| {
            parts.push((std::mem::take(bytes), split));
            Some(())
        }).expect("infallible visitor");
        if v2 && let Some(bytes) = proof(msg) {
            proofs.push(std::mem::take(bytes));
        }
    }
    let mut w = header(from, &messages, v2)?;
    let mut budget = MAX_PEER_BODY.checked_sub(w.0.len()).ok_or("peer metadata too large")?;
    let mut planned = Vec::with_capacity(parts.len());
    let mut extra = 0usize;
    for (part, split) in &parts {
        let bytes = part.as_slice();
        let mut spans = Vec::new();
        let end = if *split {
            orders(bytes, |before, order| spans.push((before, order)))
        } else {
            bytes
        };
        if spans.len() > MAX_ORDERS {
            return Err("too many Flow orders".into());
        }
        charge(&mut budget, spans.len(), bytes.len()).ok_or("expanded peer payload too large")?;
        let chunk_len = |s: &[u8]| if v2 && *split { packed::encoded_len(s) } else { 4 + s.len() };
        extra = extra.saturating_add(4);
        let mut prepared = Vec::with_capacity(spans.len());
        for (literal, order) in spans {
            let id = *blake3::hash(order).as_bytes();
            let send = match include {
                Include::All => true,
                Include::References => false,
                Include::Missing(ids) => ids.contains(&id),
            };
            let sent = if send { order } else { &[] };
            extra = extra
                .saturating_add(chunk_len(literal))
                .saturating_add(32)
                .saturating_add(chunk_len(sent));
            prepared.push((literal, id, sent));
        }
        extra = extra.saturating_add(chunk_len(end));
        planned.push((*split, prepared, end));
    }
    for proof in &proofs {
        budget = budget.checked_sub(4 + proof.len()).ok_or("peer proof too large")?;
        extra = extra.saturating_add(4 + proof.len());
    }
    let start_len = w.0.len();
    if start_len.saturating_add(extra) > MAX_PEER_BODY {
        return Err("peer frame too large".into());
    }
    w.0.reserve_exact(extra);
    for (split, spans, end) in planned {
        let write = |w: &mut BinWriter, literal: &[u8]| {
            if v2 && split { packed::write(&mut w.0, literal) } else { w.bytes(literal) }
        };
        w.u32(spans.len() as u32);
        for (literal, id, sent) in spans {
            write(&mut w, literal);
            w.fixed(&id);
            write(&mut w, sent);
        }
        write(&mut w, end);
    }
    for proof in proofs {
        w.bytes(&proof);
    }
    debug_assert_eq!(w.0.len(), start_len + extra);
    let bytes = w.finish();
    Ok(bytes.into())
}

pub(super) enum Read {
    Message(PeerId, WireMsg),
    Answer(Vec<WireMsg>),
    Primed,
    Missing(BTreeSet<Id>),
}

/// `sender` is checked before access to the dictionary. Cache entries are
/// keyed solely by the hash of their bytes, including on a recovery retry.
pub(super) fn decode(body: &[u8], sender: Option<PeerId>, cache: &mut Cache) -> Option<Read> {
    if body.len() > MAX_PEER_BODY {
        return None;
    }
    let v2 = content_type(body)? == MIME;
    let mut r = BinReader::new(&body[MAGIC.len()..]);
    let meta = r.slice(MAX_PEER_BODY)?;
    let (from, mut messages): (Option<PeerId>, Vec<WireMsg>) = serde_json::from_slice(meta).ok()?;
    if from != sender || from.is_some() && messages.len() > 1 {
        return None;
    }
    if from.is_some() && messages.is_empty() {
        let order = r.slice(crate::book::MOST_ITEMS)?;
        if !r.is_empty() || !order.starts_with(FLOW) {
            return None;
        }
        cache.keep(Bytes::copy_from_slice(order));
        return Some(Read::Primed);
    }
    let mut missing = BTreeSet::new();
    let mut learned = Vec::new();
    let mut budget = MAX_PEER_BODY.checked_sub(MAGIC.len() + 4 + meta.len())?;
    for msg in &mut messages {
        fields(msg, |payload, split| {
            if !payload.as_slice().is_empty() {
                return None;
            }
            let n = r.u32()? as usize;
            if n > MAX_ORDERS || n != 0 && !split {
                return None;
            }
            charge(&mut budget, n, 0)?;
            // Pre-scan the `n` spans + trailing `end` to compute the exact expanded byte length
            // and detect whether any referenced order is missing. This allocates `raw` once on
            // warm hits and skips allocating/expanding megabytes of `raw` on cold misses while
            // preserving identical run, hash, budget, and `learned` validation.
            let mut scan = BinReader::new(r.0);
            let mut scan_budget = budget;
            let mut total_raw = 0usize;
            let mut any_missing = !missing.is_empty();
            for _ in 0..n {
                let lit_len = if v2 && split {
                    packed::skip(&mut scan, &mut scan_budget)?
                } else {
                    let literal = scan.slice(scan_budget)?;
                    scan_budget -= literal.len();
                    literal.len()
                };
                let id = scan.fixed::<32>()?;
                let max = crate::book::MOST_ITEMS.min(scan_budget);
                let sup_len = if v2 {
                    let mut m = max;
                    packed::skip(&mut scan, &mut m)?
                } else {
                    scan.slice(max)?.len()
                };
                if sup_len == 0 {
                    if let Some(order) = cache.orders.get(&id) {
                        scan_budget = scan_budget.checked_sub(order.len())?;
                        total_raw = total_raw.checked_add(order.len())?;
                    } else {
                        any_missing = true;
                    }
                } else {
                    scan_budget = scan_budget.checked_sub(sup_len)?;
                    total_raw = total_raw.checked_add(sup_len)?;
                }
                total_raw = total_raw.checked_add(lit_len)?;
            }
            let end_len = if v2 && split {
                packed::skip(&mut scan, &mut scan_budget)?
            } else {
                let literal = scan.slice(scan_budget)?;
                scan_budget -= literal.len();
                literal.len()
            };
            total_raw = total_raw.checked_add(end_len)?;

            let mut raw = if any_missing { Vec::new() } else { Vec::with_capacity(total_raw) };
            let read = |r: &mut BinReader<'_>, raw: &mut Vec<u8>, budget: &mut usize, skip_write: bool| {
                if skip_write {
                    if v2 && split {
                        packed::skip(r, budget).map(|_| ())
                    } else {
                        let literal = r.slice(*budget)?;
                        *budget -= literal.len();
                        Some(())
                    }
                } else if v2 && split {
                    packed::append(r, raw, budget)
                } else {
                    let literal = r.slice(*budget)?;
                    *budget -= literal.len();
                    raw.extend_from_slice(literal);
                    Some(())
                }
            };
            for _ in 0..n {
                read(&mut r, &mut raw, &mut budget, any_missing)?;
                let id = r.fixed::<32>()?;
                let max = crate::book::MOST_ITEMS.min(budget);
                let supplied = if v2 {
                    Bytes::from(packed::read(&mut r, max)?)
                } else {
                    Bytes::copy_from_slice(r.slice(max)?)
                };
                if supplied.is_empty() {
                    let Some(order) = cache.orders.get(&id) else {
                        missing.insert(id);
                        continue;
                    };
                    budget = budget.checked_sub(order.len())?;
                    if !any_missing {
                        raw.extend_from_slice(order);
                    }
                } else {
                    if !supplied.starts_with(FLOW) || *blake3::hash(&supplied).as_bytes() != id {
                        return None;
                    }
                    budget -= supplied.len();
                    if !any_missing {
                        raw.extend_from_slice(&supplied);
                    }
                    learned.push((id, supplied));
                }
            }
            read(&mut r, &mut raw, &mut budget, any_missing)?;
            if !any_missing {
                debug_assert_eq!(raw.len(), total_raw);
                *payload = raw.into();
            }
            Some(())
        })?;
    }
    if v2 {
        for field in messages.iter_mut().filter_map(proof) {
            if !field.is_empty() || !field.canonical() {
                return None;
            }
            budget = budget.checked_sub(4)?;
            let raw = r.slice(budget)?;
            budget -= raw.len();
            *field = raw.into();
        }
    }
    if !r.is_empty() {
        return None;
    }
    for (id, order) in learned {
        cache.keep_verified(id, order);
    }
    if !missing.is_empty() {
        return Some(Read::Missing(missing));
    }
    Some(match from {
        None => Read::Answer(messages),
        Some(p) => Read::Message(p, messages.pop()?),
    })
}

pub(super) fn sender(body: &[u8]) -> Option<PeerId> {
    content_type(body)?;
    let mut r = BinReader::new(&body[MAGIC.len()..]);
    let (from, _): (PeerId, IgnoredAny) = serde_json::from_slice(r.slice(MAX_PEER_BODY)?).ok()?;
    Some(from)
}

#[cfg(test)]
pub(super) fn burst() {
    use crate::book::PublicPart;
    use crate::wire::{BodyWire, Sequencing, ShieldedRecordWire};
    use std::time::{Duration, Instant};
    let from = PeerId::Producer(3);
    let mut left = MAX_PEER_BODY;
    assert_eq!(charge(&mut left, 2, MAX_PEER_BODY - 88), Some(()));
    assert_eq!(charge(&mut left, 0, 0), None);
    let mut warm = Cache::default();
    let (mut pre, mut old, mut new) = (0usize, 0usize, 0usize);
    let (mut prep, mut before, mut after) = (Duration::ZERO, Duration::ZERO, Duration::ZERO);
    // Eight batches within the hard byte limit. 2 MiB of binary proof per action becomes 4 MiB
    // in its JSON, so the burst crosses the hard batch limit several times.
    for i in 0..8 {
        let mut public = PublicPart::default();
        for j in 0..2 {
            let mut order = MempoolAction::FlowCurveOrder {
                venue_id_hex: String::new(), until: 2 * i + j, spend_wire_hex: "12".repeat(1 << 20),
                flow_ciphertext_wire_hex: "ab".repeat(96), flow_admit_hex: Some("34".repeat(1 << 20)),
                payout: ShieldedRecordWire { commitment_hex: String::new(), leaf_index: 0, ciphertext_hex: String::new(), body_hex: String::new(), sealed_hex: None },
                change: None, keeper_cap_hex: Some("private".into()), admission_hex: None, crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private,
            };
            let start = Instant::now();
            let raw = public_order(&mut order).unwrap();
            assert!(!std::str::from_utf8(&raw).unwrap().contains("private"));
            let b = prime(from, &raw).unwrap();
            assert!(matches!(decode(&b, Some(from), &mut warm), Some(Read::Primed)));
            prep += start.elapsed();
            pre += b.len();
            if let MempoolAction::FlowCurveOrder { keeper_cap_hex, .. } = &mut order {
                assert_eq!(keeper_cap_hex.take().as_deref(), Some("private"));
            }
            public.items.push(order.into());
        }
        let raw = public.to_bytes();
        let part: PayloadBytes = raw.clone().into();
        let body = BodyWire { public_hex: part.clone(), batch_wire_hex: "ab".into(), availability_wire_hex: vec![4; 512].into(), shows: Default::default() };
        let sequencing = Sequencing {
            batch_wire_hex: "08".into(), lock_cert_hex: "09".into(), public_hex: part.clone(),
            ticket_keys: vec![], releases: vec![], slot_part_hex: None, seal: None, tickets_hex: vec![], after_hex: "0a".into(),
        };
        let mut script = BinWriter::new();
        script.bytes(&raw);
        script.u32(0);
        let msgs = [
            WireMsg::ProposeBlind { lane_hex: "01".into(), batch_wire_hex: "02".into(), availability_wire_hex: "03".into(), valid_polka_hex: None, public_hex: Some(part.clone()) },
            WireMsg::RequestTicketRelease { batch_wire_hex: "02".into(), lock_cert_hex: "03".into(), public_hex: Some(part) },
            WireMsg::ProposeBlock { number: i, round: 0, block_hex: "01".into(), body: Some(body.clone()), polka_hex: None, proof: None },
            WireMsg::LockedBlock { lock_cert_hex: "02".into(), block_hex: "01".into(), body: Some(body.clone()) },
            WireMsg::BatchBody { body },
            WireMsg::CertifySettledBatch {
                at_instance_hex: "01".into(), at_epoch: 2, at_seq: i, at_inbox_chain_hex: "04".into(), inbox: 5,
                pre_state_hex: "06".into(), settled_wire_hex: vec![7; 1024].into(), sequencing: Arc::new(sequencing),
            },
            WireMsg::PublishDaStrip {
                seq: i, header_bytes_hex: "01".into(), cert_wire_hex: "02".into(), data_hex: vec![3; 512].into(),
                availability_wire_hex: vec![4; 512].into(), operator_sig_hex: "05".into(), after_hex: "06".into(),
                after_cert_hex: "07".into(), records: Default::default(), script_hex: Some(script.finish().into()), shown: None,
            },
        ];
        for msg in msgs {
            let start = Instant::now();
            let legacy = serde_json::to_vec(&crate::peers::Out { from, msg: &msg }).unwrap();
            let _: super::PeerEnvelope = serde_json::from_slice(&legacy).unwrap();
            before += start.elapsed();
            let start = Instant::now();
            let b = encode(Some(from), vec![msg.clone()], Include::References).unwrap();
            let Some(Read::Message(who, decoded)) = decode(&b, Some(from), &mut warm) else { panic!("warm miss") };
            after += start.elapsed();
            assert_eq!(who, from);
            assert_eq!(serde_json::to_vec(&crate::peers::Out { from, msg: &decoded }).unwrap(), legacy);
            assert!(b.len() < 4096);
            old += legacy.len();
            new += b.len();
            if i == 0 {
                let mut cold = Cache::default();
                let Some(Read::Missing(ids)) = decode(&b, Some(from), &mut cold) else { panic!("expected miss") };
                assert_eq!(ids.len(), 2);
                let mut full = encode(Some(from), vec![msg.clone()], Include::Missing(&ids)).unwrap().to_vec();
                assert!(matches!(decode(&full, Some(from), &mut cold), Some(Read::Message(..))));
                assert!(matches!(decode(&b, Some(from), &mut cold), Some(Read::Message(..))));
                let pos = full.windows(FLOW.len()).position(|s| s == FLOW).unwrap() + FLOW.len() + 20;
                full[pos] ^= 1;
                assert!(decode(&full, Some(from), &mut cold).is_none());
                assert!(decode(&b[..b.len() - 1], Some(from), &mut cold).is_none());
                assert!(decode(&b, Some(PeerId::Sequencer), &mut cold).is_none());
                // Even on a cold miss (missing orders), a truncated or corrupted trailer must still be rejected.
                assert!(decode(&b[..b.len() - 1], Some(from), &mut Cache::default()).is_none());
                let cached = encode(None, vec![msg.clone()], Include::References).unwrap();
                assert!(cached.len() < 4096);
                assert!(matches!(decode(&cached, None, &mut warm), Some(Read::Answer(_))));
                assert!(matches!(decode(&cached, None, &mut Cache::default()), Some(Read::Missing(_))));
                let reply = encode(None, vec![msg], Include::All).unwrap();
                assert!(matches!(decode(&reply, None, &mut cold), Some(Read::Answer(_))));
            }
        }
    }
    eprintln!("16 x 2 MiB, 56 messages, legacy {old} bytes {before:?}, precache {pre} bytes {prep:?}, warm {new} bytes {after:?}");
    assert!(5 * (pre + new) < old);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::book::PublicPart;
    use crate::wire::{BodyWire, ShieldedRecordWire};

    #[test]
    fn exact_presize_and_cold_miss_preserve_peer_frame_wire_and_validation() {
        let from = PeerId::Producer(1);
        let mut public = PublicPart::default();
        for j in 0..2u64 {
            let order = MempoolAction::FlowCurveOrder {
                venue_id_hex: String::new(),
                until: 10 + j,
                spend_wire_hex: format!("{:02x}", j as u8 + 1).repeat(128),
                flow_ciphertext_wire_hex: "ab".repeat(96),
                flow_admit_hex: Some(format!("{:02x}", j as u8 + 3).repeat(128)),
                payout: ShieldedRecordWire {
                    commitment_hex: String::new(),
                    leaf_index: 0,
                    ciphertext_hex: String::new(),
                    body_hex: String::new(),
                    sealed_hex: None,
                },
                change: None,
                keeper_cap_hex: None,
                admission_hex: None,
                crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private,
            };
            public.items.push(order.into());
        }
        public.opened_ggm_hex.push(vec![0xee; 4096].into());
        let raw = public.to_bytes();
        let msg = WireMsg::BatchBody {
            body: BodyWire {
                public_hex: raw.clone().into(),
                batch_wire_hex: "ab".into(),
                availability_wire_hex: vec![4; 256].into(),
                shows: Default::default(),
            },
        };

        let refs_frame = encode(Some(from), vec![msg.clone()], Include::References).unwrap();
        let mut cold = Cache::default();
        let Some(Read::Missing(ids)) = decode(&refs_frame, Some(from), &mut cold) else {
            panic!("expected missing order ids on cold cache");
        };
        assert_eq!(ids.len(), 2);

        // A truncated or corrupted packed trailer must still be rejected even when earlier orders miss.
        assert!(decode(&refs_frame[..refs_frame.len() - 1], Some(from), &mut Cache::default()).is_none());

        // Partial miss: supplying only 1 of 2 missing orders learns that 1 and reports the other missing.
        let one: BTreeSet<Id> = ids.iter().copied().take(1).collect();
        let partial = encode(Some(from), vec![msg.clone()], Include::Missing(&one)).unwrap();
        let Some(Read::Missing(still_missing)) = decode(&partial, Some(from), &mut cold) else {
            panic!("expected remaining missing order id");
        };
        assert_eq!(still_missing.len(), 1);
        assert_eq!(cold.orders.len(), 1);

        // Supplying the remaining missing order succeeds and reproduces the exact original public bytes.
        let rest = encode(Some(from), vec![msg.clone()], Include::Missing(&still_missing)).unwrap();
        let Some(Read::Message(sender, WireMsg::BatchBody { body })) = decode(&rest, Some(from), &mut cold) else {
            panic!("expected full decoded message");
        };
        assert_eq!(sender, from);
        assert_eq!(body.public_hex.as_slice(), raw.as_slice());

        // Warm cache now decodes the tiny reference frame identically.
        let Some(Read::Message(_, WireMsg::BatchBody { body: warm_body })) = decode(&refs_frame, Some(from), &mut cold) else {
            panic!("expected warm decode");
        };
        assert_eq!(warm_body.public_hex.as_slice(), raw.as_slice());
    }
}
