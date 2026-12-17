//! Canonical persistence of suspended continuations. An outer journal or
//! snapshot authenticates these bytes. Boundary roots alone deliberately
//! cannot distinguish an opened subtree from a blinded view of it.
//!
//! Use the settlement byte limit. Cap the number of materialized nodes
//! independently because an empty leaf occupies just one wire byte. The
//! path budget accommodates a full 400-bit digest trie. Neither walker
//! recurses on the host stack.

use super::*;
use crate::prefix_umem::digest50_of_umem_root;
use crate::wire::{MAX_WIRE_BYTES, WireError, WireReader, WireWriter};
use dsig_twist::UmemRoot;
use panzk_zktls::pqtlsn_receipt::{pqtlsn_wire::statement::MAX_SEATS as MAX_SEATS_U8, seat_pins_digest};

const MAX_DEPTH: usize = 512;
const MAX_NODES: usize = 65_535;
const MAX_COHORT: usize = 4096;
const MAX_JSON_SEGMENTS: usize = 4096;
const MAX_SEATS: usize = MAX_SEATS_U8 as usize;
const MAX_GROUPS: usize = 16;
const MAX_ANCHORS: usize = 16;
const MAX_ANCHOR_BYTES: usize = 16 * 1024;

fn finish(w: WireWriter) -> Result<Vec<u8>, String> {
    if w.bytes.len() > MAX_WIRE_BYTES {
        return Err("agent object exceeds wire limit".into());
    }
    Ok(w.finish())
}

fn put_blob(w: &mut WireWriter, bytes: &[u8]) -> Result<(), String> {
    if bytes.len() > MAX_WIRE_BYTES.saturating_sub(w.bytes.len() + 4) {
        return Err("agent field exceeds wire limit".into());
    }
    w.blob(bytes);
    Ok(())
}

fn get_profile(r: &mut WireReader<'_>) -> Result<BinZkProfile, WireError> {
    BinZkProfile::from_id(r.u8()?).ok_or(WireError::Invalid("agent profile"))
}

fn get_leaf(r: &mut WireReader<'_>) -> Result<UmemRegionSlot, WireError> {
    Ok(match r.u8()? {
        0 => {
            let log_words = r.u8()?;
            let page_commit = r.arr()?;
            let twist_root = match r.u8()? {
                0 => None,
                UmemRoot::TAG_D32 => Some(UmemRoot::D32(r.arr()?)),
                UmemRoot::TAG_D48 => Some(UmemRoot::D48(r.arr()?)),
                _ => return Err(WireError::Invalid("Twist root width")),
            };
            if twist_root.as_ref().is_some_and(|root| digest50_of_umem_root(root) != page_commit) {
                return Err(WireError::Invalid("inconsistent Twist root"));
            }
            UmemRegionSlot::RwTwistPage { log_words, page_commit, twist_root }
        }
        1 => UmemRegionSlot::RoShoutPage { log_words: r.u8()?, table_commit: r.arr()? },
        2 => UmemRegionSlot::ConfluentJoin { carrier_digest: r.arr()? },
        3 => UmemRegionSlot::SaltedSparseMap { map_root: r.arr()? },
        4 => {
            let functor = match r.u8()? {
                0 => SealFunctor::OpaqueFrame,
                1 => SealFunctor::LocalZk { prover: r.u64()? },
                2 => SealFunctor::FheGraded { owner: r.u64()?, noise_grade: r.u32()? },
                3 => {
                    let threshold = r.u16()?;
                    let count = r.usize()?;
                    if count > MAX_COHORT {
                        return Err(WireError::Limit("agent cohort"));
                    }
                    SealFunctor::MpcThreshold { threshold, cohort: r.words(count)? }
                }
                _ => return Err(WireError::Invalid("agent seal")),
            };
            functor.validate().map_err(WireError::nested)?;
            let regime = match r.u8()? {
                0 => CertRegime::ZkProof,
                1 => CertRegime::OptimisticCourt { bond_min: r.u64()?, challenge_eras: r.u64()? },
                _ => return Err(WireError::Invalid("agent certification regime")),
            };
            UmemRegionSlot::SealedRegion(SealCarrier {
                functor,
                regime,
                payload_commit: r.arr()?,
                aux_witness_digest: r.flag()?.then(|| r.arr()).transpose()?,
            })
        }
        _ => return Err(WireError::Invalid("agent memory leaf")),
    })
}

fn put_leaf(w: &mut WireWriter, leaf: &UmemRegionSlot) -> Result<(), String> {
    match leaf {
        UmemRegionSlot::RwTwistPage { log_words, page_commit, twist_root } => {
            w.u8(0);
            w.u8(*log_words);
            w.raw(page_commit);
            if let Some(root) = twist_root {
                if digest50_of_umem_root(root) != *page_commit {
                    return Err("inconsistent Twist root".into());
                }
                w.u8(root.tag());
                w.raw(root.as_bytes());
            } else {
                w.u8(0);
            }
        }
        UmemRegionSlot::RoShoutPage { log_words, table_commit } => {
            w.u8(1);
            w.u8(*log_words);
            w.raw(table_commit);
        }
        UmemRegionSlot::ConfluentJoin { carrier_digest } => {
            w.u8(2);
            w.raw(carrier_digest);
        }
        UmemRegionSlot::SaltedSparseMap { map_root } => {
            w.u8(3);
            w.raw(map_root);
        }
        UmemRegionSlot::SealedRegion(seal) => {
            if matches!(&seal.functor, SealFunctor::MpcThreshold { cohort, .. } if cohort.len() > MAX_COHORT) {
                return Err("agent cohort exceeds wire limit".into());
            }
            seal.functor.validate().map_err(|e| e.to_string())?;
            w.u8(4);
            w.raw(&seal.functor.canonical_bytes());
            w.raw(&seal.regime.canonical_bytes());
            w.raw(&seal.payload_commit);
            w.flag(seal.aux_witness_digest.is_some());
            if let Some(d) = &seal.aux_witness_digest {
                w.raw(d);
            }
        }
    }
    Ok(())
}

impl UmemBoundary {
    /// Preorder tags preserve opened and blind regions. Branch hashes are
    /// reconstructed and never accepted as independent input.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, String> {
        let mut w = WireWriter::new();
        w.raw(b"AUM1");
        w.raw(&self.c_membrane);
        w.u64(self.spent);
        let mut stack = vec![(&self.store, 0usize)];
        let mut count = 0;
        while let Some((node, depth)) = stack.pop() {
            count += 1;
            if count > MAX_NODES || depth > MAX_DEPTH || w.bytes.len() >= MAX_WIRE_BYTES {
                return Err("agent memory tree exceeds wire limit".into());
            }
            match node {
                PrefixRadixUmem::Empty => w.u8(0),
                PrefixRadixUmem::BlindSibling(root) => {
                    w.u8(1);
                    w.raw(root);
                }
                PrefixRadixUmem::Leaf(leaf) => {
                    w.u8(2);
                    put_leaf(&mut w, leaf)?;
                }
                PrefixRadixUmem::Branch { left, right, cached_root } => {
                    if *cached_root != crate::prefix_umem::umem_node_digest(&left.root(), &right.root()) {
                        return Err("inconsistent agent memory branch cache".into());
                    }
                    w.u8(3);
                    stack.push((right, depth + 1));
                    stack.push((left, depth + 1));
                }
            }
        }
        finish(w)
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, String> {
        Self::decode(bytes).map_err(|e| e.to_string())
    }

    fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"AUM1" {
            return Err(WireError::Invalid("agent boundary magic"));
        }
        let c_membrane = r.arr()?;
        let spent = r.u64()?;
        // Each open branch is waiting for its left child (None) or its right.
        let mut stack = Vec::new();
        for _ in 0..MAX_NODES {
            let mut child = match r.u8()? {
                0 => PrefixRadixUmem::Empty,
                1 => PrefixRadixUmem::BlindSibling(r.arr()?),
                2 => PrefixRadixUmem::Leaf(get_leaf(&mut r)?),
                3 if stack.len() < MAX_DEPTH => {
                    stack.push(None);
                    continue;
                }
                3 => return Err(WireError::Limit("agent memory depth")),
                _ => return Err(WireError::Invalid("agent memory tag")),
            };
            loop {
                match stack.pop() {
                    Some(Some(left)) => child = PrefixRadixUmem::branch(left, child),
                    Some(None) => {
                        stack.push(Some(child));
                        break;
                    }
                    None => {
                        r.end()?;
                        return Ok(Self { c_membrane, spent, store: child });
                    }
                }
            }
        }
        Err(WireError::Limit("agent memory nodes"))
    }
}

fn put_spec(w: &mut WireWriter, spec: &ToolCallSpec) -> Result<(), String> {
    match spec {
        ToolCallSpec::CallTree(spec) => {
            w.u8(6);
            spec.encode(w);
        }
        ToolCallSpec::Kernel { kernel, args } => {
            if args.len() > MAX_WIRE_BYTES / 8 {
                return Err("kernel arguments exceed wire limit".into());
            }
            w.u8(0);
            w.raw(kernel);
            w.usize(args.len());
            w.words(args);
        }
        ToolCallSpec::ChainedLearning { kernel, examples, steps, initial_weights } => {
            w.u8(1);
            w.raw(kernel);
            w.raw(examples);
            w.u64(*steps);
            w.flag(initial_weights.is_some());
            if let Some(d) = initial_weights {
                w.raw(d);
            }
        }
        ToolCallSpec::NotarizedHttps(https) => {
            w.u8(2);
            w.raw(&https.bytes());
        }
        ToolCallSpec::PqTlsnHttps(https) => {
            if https.json_path.len() > MAX_JSON_SEGMENTS {
                return Err("JSON path exceeds wire limit".into());
            }
            if https.seat_pins.is_empty() || https.seat_pins.len() > MAX_SEATS {
                return Err("seat pin count outside 1..=MAX_SEATS".into());
            }
            if https.allowed_groups.len() > MAX_GROUPS {
                return Err("too many allowed groups".into());
            }
            if https.trust_anchors.len() > MAX_ANCHORS || https.trust_anchors.iter().any(|a| a.len() > MAX_ANCHOR_BYTES) {
                return Err("trust anchors exceed their limits".into());
            }
            // Distinct framing keeps an absent template from consuming the
            // first field of the continuation following the tool spec.
            if let Some(t) = &https.request_template {
                if t.slots.len() > t.body.len() || t.body.len() > MAX_WIRE_BYTES {
                    return Err("invalid request template length".into());
                }
                w.u8(5);
            } else {
                w.u8(3);
            }
            w.u8(https.seat_pins.len() as u8);
            for pin in &https.seat_pins {
                w.raw(pin);
            }
            w.raw(&https.bytes());
        }
        ToolCallSpec::ModelReceipt { channel, model_id, seq, query_root, mldsa44_pk_hash } => {
            w.u8(4);
            w.raw(channel);
            w.u64(*model_id);
            w.u64(*seq);
            w.raw(query_root);
            w.raw(mldsa44_pk_hash);
        }
    }
    Ok(())
}

fn bytes64(r: &mut WireReader<'_>) -> Result<Vec<u8>, WireError> {
    let n = r.usize()?;
    Ok(r.take(n)?.to_vec())
}

fn get_spec(r: &mut WireReader<'_>) -> Result<ToolCallSpec, WireError> {
    Ok(match r.u8()? {
        6 => ToolCallSpec::CallTree(Box::new(CallTreeSpec::decode(r)?)),
        0 => {
            let kernel = r.arr()?;
            let n = r.usize()?;
            ToolCallSpec::Kernel { kernel, args: r.words(n)? }
        }
        1 => ToolCallSpec::ChainedLearning {
            kernel: r.arr()?,
            examples: r.arr()?,
            steps: r.u64()?,
            initial_weights: r.flag()?.then(|| r.arr()).transpose()?,
        },
        2 => ToolCallSpec::NotarizedHttps(HttpsToolSpec {
            proxy_key_hash: r.arr()?,
            sni_hostname: bytes64(r)?,
            min_timestamp: r.u64()?,
            max_timestamp: r.u64()?,
            request_commitment: r.arr()?,
            record_seq: r.flag()?.then(|| r.u64()).transpose()?,
            response_slice_offset: r.u64()?,
            max_result_len: r.u32()?,
            profile: get_profile(r)?,
        }),
        kind @ (3 | 5) => {
            let n = usize::from(r.u8()?);
            if n == 0 || n > MAX_SEATS {
                return Err(WireError::Invalid("seat pin count"));
            }
            let seat_pins: Vec<[u8; 32]> = (0..n).map(|_| r.arr()).collect::<Result<_, _>>()?;
            if r.arr::<32>()? != seat_pins_digest(&seat_pins) {
                return Err(WireError::Invalid("seat pins digest"));
            }
            let g = r.usize()?;
            if g > MAX_GROUPS {
                return Err(WireError::Limit("allowed groups"));
            }
            let allowed_groups = (0..g).map(|_| r.u16()).collect::<Result<_, _>>()?;
            let sni_hostname = bytes64(r)?;
            let a = r.usize()?;
            if a > MAX_ANCHORS {
                return Err(WireError::Limit("trust anchors"));
            }
            let mut trust_anchors = Vec::with_capacity(a);
            for _ in 0..a {
                let n = r.usize()?;
                if n > MAX_ANCHOR_BYTES {
                    return Err(WireError::Limit("trust anchor bytes"));
                }
                trust_anchors.push(r.take(n)?.to_vec());
            }
            let min_timestamp = r.u64()?;
            let max_timestamp = r.u64()?;
            let request_commitment = r.arr()?;
            let len = r.usize()?;
            let mut path = WireReader::new(r.take(len)?)?;
            let mut json_path = Vec::new();
            while path.end().is_err() {
                if json_path.len() >= MAX_JSON_SEGMENTS {
                    return Err(WireError::Limit("JSON path segments"));
                }
                json_path.push(match path.u8()? {
                    0 => CaveatJsonSegment::Key(bytes64(&mut path)?),
                    1 => CaveatJsonSegment::Index(path.u64()?),
                    _ => return Err(WireError::Invalid("JSON segment")),
                });
            }
            ToolCallSpec::PqTlsnHttps(PqTlsnHttpsToolSpec {
                seat_pins, allowed_groups, sni_hostname, trust_anchors, min_timestamp, max_timestamp,
                request_commitment, json_path, require_peek_resistant: r.flag()?,
                max_result_len: r.u32()?,
                request_template: if kind == 5 {
                    let body = bytes64(r)?;
                    let n = r.usize()?;
                    if n > body.len() {
                        return Err(WireError::Limit("request template slots"));
                    }
                    let slots = r.take(n * 2)?.chunks_exact(2)
                        .map(|b| u16::from_le_bytes([b[0], b[1]])).collect();
                    Some(crate::zktls_oracle::PqTlsnJsonTemplate { body, slots })
                } else {
                    None
                },
            })
        }
        4 => ToolCallSpec::ModelReceipt {
            channel: r.arr()?, model_id: r.u64()?, seq: r.u64()?,
            query_root: r.arr()?, mldsa44_pk_hash: r.arr()?,
        },
        _ => return Err(WireError::Invalid("agent tool kind")),
    })
}

impl AgentPendingForm {
    /// Encode the public continuation, including a residual circuit if the
    /// owner armed an action. Only the commitment to hidden state is carried.
    pub fn to_wire_bytes(&self) -> Result<Vec<u8>, String> {
        let mut w = WireWriter::new();
        w.raw(b"APF1");
        w.words(&[self.owner, self.bushel_id, self.instance_id]);
        put_blob(&mut w, &self.pre_boundary.to_wire_bytes()?)?;
        put_blob(&mut w, &self.tool_use_id)?;
        put_spec(&mut w, &self.spec)?;
        if self.result_cell.len() > MAX_DEPTH {
            return Err("result cell exceeds wire depth".into());
        }
        w.raw(&self.result_cell.canonical_bytes());
        w.raw(&self.hole_predicate.to_bytes());
        match (&self.membrane_vk, &self.bounds) {
            (Some(vk), Some(b)) => {
                w.flag(true);
                let key = vk.to_wire_bytes();
                if ResidualCircuitVk::from_wire_bytes(&key).map_err(|e| e.to_string())? != *vk {
                    return Err("inconsistent residual key".into());
                }
                put_blob(&mut w, &key)?;
                w.u32(b.cap_slot);
                w.words(&[b.target.0, b.target.1]);
                w.u32(b.op_bit);
                w.u64(b.asset);
                w.u64(b.max_spend);
            }
            (None, None) => w.flag(false),
            _ => return Err("action bounds and residual key must occur together".into()),
        }
        w.flag(self.expiry_era.is_some());
        if let Some(epoch) = self.expiry_era {
            w.u64(epoch);
        }
        w.flag(self.parent.is_some());
        if let Some(parent) = self.parent {
            w.raw(&parent);
        }
        w.u8(self.profile.id());
        w.u8(dsig_slab::zk::UNIFORM_OPENING_WIRE_TAG);
        finish(w)
    }

    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, String> {
        Self::decode(bytes).map_err(|e| e.to_string())
    }

    fn decode(bytes: &[u8]) -> Result<Self, WireError> {
        let mut r = WireReader::new(bytes)?;
        if r.take(4)? != b"APF1" {
            return Err(WireError::Invalid("agent form magic"));
        }
        let owner = r.u64()?;
        let bushel_id = r.u64()?;
        let instance_id = r.u64()?;
        let pre_boundary = UmemBoundary::decode(r.blob(MAX_WIRE_BYTES)?)?;
        let tool_use_id = r.blob(MAX_WIRE_BYTES)?.to_vec();
        let spec = get_spec(&mut r)?;
        let depth = r.usize()?;
        if depth > MAX_DEPTH {
            return Err(WireError::Limit("result cell depth"));
        }
        let result_cell = BitPrefix((0..depth).map(|_| r.flag()).collect::<Result<_,_>>()?);
        let hole_predicate = HolePredicate {
            require_accept_word: r.u64()?,
            max_secondary_output: r.flag()?.then(|| r.u64()).transpose()?,
            port_amount_hole_idx: r.flag()?.then(|| r.usize()).transpose()?,
        };
        let (membrane_vk, bounds) = if r.flag()? {
            let vk = ResidualCircuitVk::from_wire_bytes(r.blob(MAX_WIRE_BYTES)?)?;
            let b = ActionBounds {
                cap_slot: r.u32()?, target: (r.u64()?, r.u64()?), op_bit: r.u32()?,
                asset: r.u64()?, max_spend: r.u64()?,
            };
            (Some(vk), Some(b))
        } else {
            (None, None)
        };
        let expiry_era = r.flag()?.then(|| r.u64()).transpose()?;
        let parent = r.flag()?.then(|| r.arr()).transpose()?;
        let profile = get_profile(&mut r)?;
        if r.u8()? != dsig_slab::zk::UNIFORM_OPENING_WIRE_TAG {
            return Err(WireError::Invalid("agent PCS mode"));
        }
        r.end()?;
        Ok(Self {
            owner, bushel_id, instance_id, pre_boundary, tool_use_id, spec, result_cell,
            membrane_vk, hole_predicate, bounds, expiry_era, parent, profile,
        })
    }
}
