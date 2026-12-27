// SPDX-License-Identifier: AGPL-3.0-or-later
//! Consensus, ledger and prover binary formats shared by node services.
use dsig_solana_wire::ledger_run::Crossing;
use dsig_binfield::{TensorZodaPlan, ZodaSampleProof, ZodaSecurityTarget};
use dsig_solana_wire::bridge_vault::{HEADER_BYTES, HANDOFF_BODY, HANDOFF_BYTES, HANDOFF_TAG, Handoff, Header};
use panzk_zkvm::sem_vm::SemVmZkProof;
use panzk_zkvm::solana_squared::batch::Availability;
use panzk_zkvm::solana_squared::blind_seq::{self, Ballot, BlindBatch, Lane, Phase, Registration, Reservation, Round, Seal, SealedOrder, Tick, Vote};
use panzk_zkvm::solana_squared::bounty_hunter::Weights as KernelWeights;
use panzk_zkvm::solana_squared::bounty;
use panzk_zkvm::solana_squared::fission::{PoolKey, Rate, Terms as PoolTerms};
use panzk_zkvm::solana_squared::operator;
use panzk_zkvm::solana_squared::shielded_amm::{ShieldedKey, WayOut};
use panzk_zkvm::solana_squared::polytope_margin::settlement::{Cover, Destination, Position};
use panzk_zkvm::solana_squared::step::claims::{Claim, EvItem};
use panzk_zkvm::solana_squared::step::{BatchZk, Moves, ProvingTape, Root};
use panzk_zkvm::solana_squared::vault::{FloorSpec};
use panzk_zkvm::solana_squared::{Account};
use panzk_zkvm::vk_refine::CircuitDesc;
use pqtr_core::merkle::Path as MerklePath;
use pqtr_sched::{Commitment};
use serde::{Deserialize, Serialize};

/// Upper bound shared with the core's round messages.
pub const MOST_ROUND_BYTES: usize = 1 << 20;

/// The header in `bytes`, as a node of a network gave it, which may be of another version than this program.
pub fn read_header(bytes: &[u8]) -> Result<Header, String> {
    let b: &[u8; HEADER_BYTES] = bytes.try_into().map_err(|_| {
        format!("a header of {} bytes, and this program reads those of {HEADER_BYTES}: the network's nodes are of another version. Use a build of the version that they run (docs/guide/following.md names the public network's)", bytes.len())
    })?;
    Ok(Header::from_bytes(b))
}

/// Logical peer address across both `chaos_netsim` and TCP/HTTP daemons.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PeerId {
    Sequencer,
    /// In a network of many producers there is no [`PeerId::Sequencer`], and these are its sequencers.
    Producer(u32),
    Committee(u32),
    Prover(u32),
    Watchtower(u32),
    LightClient(u32),
    Client(u64),
}

// ============================================================================
// Low-level Bounds-Checked Binary Cursor (`BinWriter` / `BinReader`)
// ============================================================================

pub struct BinWriter(pub Vec<u8>);

// The cover preimage and its opening are shared by settlement proofs and
// snapshots. Bound both dimensions before allocating untrusted signed rows.
pub fn read_cover(r: &mut BinReader<'_>) -> Option<Cover> {
    let owner = r.root()?;
    let count = r.u32()? as usize;
    if !(1..=panzk_zkvm::solana_squared::portfolio::MOST_MARKETS).contains(&count) {
        return None;
    }
    Some(Cover {
        owner, markets: (0..count).map(|_| r.root()).collect::<Option<_>>()?,
        posted: r.u64()?, separable_collateral: r.u64()?, bands_sets: r.opt(BinReader::u64)?,
        cert_digest: r.fixed()?, position: r.root()?,
    })
}

pub fn write_position(w: &mut BinWriter, p: &Position) {
    w.root(&p.salt);
    w.bool(p.prompt);
    for row in &p.coef {
        w.u32(row.len() as u32);
        row.iter().for_each(|n| w.i64(*n));
    }
    w.opt(p.destinations.as_ref(), |w, to| {
        for d in to {
            w.root(&d.key());
            match d {
                Destination::Account(_) => w.u8(0),
                Destination::Note { address, .. } => {
                    w.u8(1);
                    w.fixed(address.as_ref());
                }
            }
        }
    });
}

pub fn read_position(r: &mut BinReader<'_>, c: &Cover) -> Option<Position> {
    let (salt, prompt) = (r.root()?, r.bool()?);
    let coef = c.markets.iter().map(|_| {
        let n = r.u32()? as usize;
        if !(2..=panzk_zkvm::solana_squared::partition_key::MAX_LEGS).contains(&n) {
            return None;
        }
        (0..n).map(|_| r.i64()).collect::<Option<_>>()
    }).collect::<Option<_>>()?;
    let one = |r: &mut BinReader<'_>| {
        let k = r.root()?;
        match r.u8()? {
            0 => Some(Destination::Account(k)),
            1 => Some(Destination::Note { pool: k, address: Box::new(r.fixed()?) }),
            _ => None,
        }
    };
    let destinations = r.opt(|r| Some([one(r)?, one(r)?]))?;
    let p = Position { salt, prompt, coef, destinations };
    (p.digest() == c.position).then_some(p)
}

impl BinWriter {
    pub fn new() -> Self {
        BinWriter(Vec::new())
    }

    pub fn with_capacity(cap: usize) -> Self {
        BinWriter(Vec::with_capacity(cap))
    }

    pub fn u8(&mut self, v: u8) {
        self.0.push(v);
    }

    pub fn bool(&mut self, v: bool) {
        self.0.push(u8::from(v));
    }

    pub fn u16(&mut self, v: u16) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    pub fn u32(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    pub fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    pub fn i64(&mut self, v: i64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    pub fn fixed<const N: usize>(&mut self, b: &[u8; N]) {
        self.0.extend_from_slice(b);
    }

    pub fn root(&mut self, r: &Root) {
        for w in r {
            self.u64(*w);
        }
    }

    /// Bytes whose length whoever reads them knows.
    pub fn raw(&mut self, b: &[u8]) {
        self.0.extend_from_slice(b);
    }

    pub fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
    }

    pub fn u64_slice(&mut self, s: &[u64]) {
        self.u32(s.len() as u32);
        for &w in s {
            self.u64(w);
        }
    }

    pub fn opt<T>(&mut self, v: Option<&T>, f: impl FnOnce(&mut Self, &T)) {
        match v {
            None => self.u8(0),
            Some(x) => {
                self.u8(1);
                f(self, x);
            }
        }
    }

    pub fn finish(self) -> Vec<u8> {
        self.0
    }
}

impl Default for BinWriter {
    fn default() -> Self {
        Self::new()
    }
}

pub struct BinReader<'a>(pub &'a [u8]);

impl<'a> BinReader<'a> {
    pub fn new(b: &'a [u8]) -> Self {
        BinReader(b)
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn fixed<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (head, tail) = self.0.split_first_chunk::<N>()?;
        self.0 = tail;
        Some(*head)
    }

    pub fn u8(&mut self) -> Option<u8> {
        Some(self.fixed::<1>()?[0])
    }

    pub fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    pub fn u16(&mut self) -> Option<u16> {
        Some(u16::from_le_bytes(self.fixed::<2>()?))
    }

    pub fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.fixed::<4>()?))
    }

    pub fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.fixed::<8>()?))
    }

    pub fn i64(&mut self) -> Option<i64> {
        Some(i64::from_le_bytes(self.fixed::<8>()?))
    }

    pub fn root(&mut self) -> Option<Root> {
        Some([self.u64()?, self.u64()?, self.u64()?, self.u64()?])
    }

    pub fn slice(&mut self, max_len: usize) -> Option<&'a [u8]> {
        let len = self.u32()? as usize;
        if len > max_len {
            return None;
        }
        let (chunk, rest) = self.0.split_at_checked(len)?;
        self.0 = rest;
        Some(chunk)
    }

    pub fn vec(&mut self, max_len: usize) -> Option<Vec<u8>> {
        Some(self.slice(max_len)?.to_vec())
    }

    pub fn u64_vec(&mut self, max_elems: usize) -> Option<Vec<u64>> {
        let n = self.u32()? as usize;
        if n > max_elems || self.0.len() < n.saturating_mul(8) {
            return None;
        }
        (0..n).map(|_| self.u64()).collect()
    }

    pub fn opt<T>(&mut self, f: impl FnOnce(&mut Self) -> Option<T>) -> Option<Option<T>> {
        match self.u8()? {
            0 => Some(None),
            1 => f(self).map(Some),
            _ => None,
        }
    }
}

// ============================================================================
// Core Protocol Binary Codecs
// ============================================================================

pub fn write_lane(w: &mut BinWriter, lane: &Lane) {
    w.fixed(&lane.bytes());
}

pub fn read_lane(r: &mut BinReader<'_>) -> Option<Lane> {
    let b = r.fixed::<49>()?;
    Some(Lane {
        instance: b[..32].try_into().expect("32 bytes"),
        epoch: u64::from_le_bytes(b[32..40].try_into().expect("8 bytes")),
        seq: u64::from_le_bytes(b[40..48].try_into().expect("8 bytes")),
        round: b[48],
    })
}

pub fn write_commitment(w: &mut BinWriter, c: &Commitment) {
    w.u32(c.member);
    w.u64(c.chain_id);
    w.u64(c.epoch);
    w.u32(c.count);
    w.fixed(&c.root);
}

pub fn read_commitment(r: &mut BinReader<'_>) -> Option<Commitment> {
    Some(Commitment {
        member: r.u32()?,
        chain_id: r.u64()?,
        epoch: r.u64()?,
        count: r.u32()?,
        root: r.fixed::<32>()?,
    })
}

pub fn encode_registration(reg: &Registration) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_commitment(&mut w, &reg.schedule);
    w.bytes(&reg.votes);
    w.bytes(&reg.seal);
    w.fixed(&reg.signature);
    w.finish()
}

pub fn decode_registration(b: &[u8]) -> Option<Registration> {
    let mut r = BinReader::new(b);
    let schedule = read_commitment(&mut r)?;
    let votes = r.vec(16_384)?;
    let seal = r.vec(256)?;
    let signature = r.fixed::<64>()?;
    r.is_empty().then_some(Registration { schedule, votes, seal, signature })
}

pub fn write_availability(w: &mut BinWriter, a: &Availability) {
    w.u8(a.word_vars);
    w.fixed(&a.published);
    w.bytes(&a.sample.to_bytes());
}

pub fn read_availability(r: &mut BinReader<'_>) -> Option<Availability> {
    let word_vars = r.u8()?;
    let published = r.fixed::<50>()?;
    let sample_bytes = r.slice(16 << 20)?;
    let plan = TensorZodaPlan::for_word_table(word_vars as usize, 2, ZodaSecurityTarget::Das128).ok()?;
    let sample = ZodaSampleProof::from_bytes(&plan, sample_bytes)?;
    Some(Availability { word_vars, published, sample })
}

pub fn encode_availability(a: &Availability) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_availability(&mut w, a);
    w.finish()
}

pub fn decode_availability(b: &[u8]) -> Option<Availability> {
    let mut r = BinReader::new(b);
    let a = read_availability(&mut r)?;
    r.is_empty().then_some(a)
}

pub fn write_sealed_order(w: &mut BinWriter, o: &SealedOrder) {
    w.raw(&o.to_bytes());
}

pub fn read_sealed_order(r: &mut BinReader<'_>) -> Option<SealedOrder> {
    Some(SealedOrder {
        ticket: r.u32()?,
        payer: r.fixed::<32>()?,
        ciphertext: r.vec(4 << 20)?,
        bits: r.u64()?,
        tip: r.u64()?,
        fee: r.vec(65_536)?,
        fee_signature: r.fixed::<64>()?,
        void: r.opt(|r| Some((r.vec(65_536)?, r.fixed::<64>()?)))?,
        signature: r.fixed::<64>()?,
    })
}

pub fn write_blind_batch(w: &mut BinWriter, b: &BlindBatch) {
    write_lane(w, &b.lane);
    w.fixed(&b.prev);
    w.u32(b.orders.len() as u32);
    for o in &b.orders {
        write_sealed_order(w, o);
    }
    w.u32(b.pair);
    w.u32(b.next.len() as u32);
    for res in &b.next {
        w.fixed(&res.payer);
        w.fixed(&res.signature);
    }
    w.fixed(&b.public);
    w.fixed(&b.zoda);
}

pub fn read_blind_batch(r: &mut BinReader<'_>) -> Option<BlindBatch> {
    let lane = read_lane(r)?;
    let prev = r.fixed::<50>()?;
    let n_orders = r.u32()? as usize;
    if n_orders > 4096 {
        return None;
    }
    let orders = (0..n_orders).map(|_| read_sealed_order(r)).collect::<Option<Vec<_>>>()?;
    let pair = r.u32()?;
    let n_next = r.u32()? as usize;
    if n_next > 4096 {
        return None;
    }
    let next = (0..n_next)
        .map(|_| Some(Reservation { payer: r.fixed::<32>()?, signature: r.fixed::<64>()? }))
        .collect::<Option<Vec<_>>>()?;
    let public = r.fixed::<50>()?;
    let zoda = r.fixed::<144>()?;
    Some(BlindBatch { lane, prev, orders, pair, next, public, zoda })
}

pub fn encode_blind_batch(b: &BlindBatch) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_blind_batch(&mut w, b);
    w.finish()
}

pub fn decode_blind_batch(b: &[u8]) -> Option<BlindBatch> {
    let mut r = BinReader::new(b);
    let batch = read_blind_batch(&mut r)?;
    r.is_empty().then_some(batch)
}

pub fn write_ballot(w: &mut BinWriter, b: &Ballot) {
    w.fixed(&b.lane.bytes());
    w.u8(b.phase as u8);
    w.fixed(&b.batch);
}

pub fn read_ballot(r: &mut BinReader<'_>) -> Option<Ballot> {
    let lane = Round { instance: r.fixed()?, epoch: r.u64()?, seq: r.u64()?, round: r.u64()? };
    let phase = match r.u8()? {
        0 => Phase::Prevote,
        1 => Phase::Precommit,
        _ => return None,
    };
    let batch = r.fixed::<50>()?;
    Some(Ballot { lane, phase, batch })
}

pub fn write_merkle_path(w: &mut BinWriter, p: &MerklePath) {
    w.u32(p.index);
    w.u32(p.siblings.len() as u32);
    for s in &p.siblings {
        w.fixed(s);
    }
}

pub fn read_merkle_path(r: &mut BinReader<'_>) -> Option<MerklePath> {
    let index = r.u32()?;
    let n = r.u32()? as usize;
    if n > 64 {
        return None;
    }
    let siblings = (0..n).map(|_| r.fixed::<32>()).collect::<Option<Vec<_>>>()?;
    Some(MerklePath { index, siblings })
}

pub fn write_vote(w: &mut BinWriter, v: &Vote) {
    write_ballot(w, &v.ballot);
    w.u32(v.signed.member);
    w.u32(v.signed.count);
    w.fixed(&v.signed.root);
    write_merkle_path(w, &v.path);
    w.bytes(&v.signature);
}

pub fn read_vote(r: &mut BinReader<'_>) -> Option<Vote> {
    let ballot = read_ballot(r)?;
    let signed = Tick {
        member: r.u32()?,
        count: r.u32()?,
        root: r.fixed::<32>()?,
    };
    let path = read_merkle_path(r)?;
    let signature = r.vec(16_384)?;
    Some(Vote { ballot, signed, path, signature })
}

pub fn encode_vote(v: &Vote) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_vote(&mut w, v);
    w.finish()
}

pub fn decode_vote(b: &[u8]) -> Option<Vote> {
    vote_and_layer(b).map(|v| v.0)
}

/// The signed ballot remains byte-for-byte the one in the certificate.
/// The optional suffix is authenticated separately by the seed tree and batch binding.
pub fn vote_and_layer(b: &[u8]) -> Option<(Vote, Option<&[u8]>)> {
    let mut r = BinReader::new(b);
    let v = read_vote(&mut r)?;
    if r.is_empty() {
        return Some((v, None));
    }
    let layer = r.0.strip_prefix(b"SSQRLY01")?;
    (v.ballot.phase == Phase::Precommit && !layer.is_empty() && layer.len() <= MOST_ROUND_BYTES).then_some((v, Some(layer)))
}

pub fn with_layer(vote: &[u8], layer: &[u8]) -> Vec<u8> {
    [vote, b"SSQRLY01", layer].concat()
}

pub fn write_blind_cert(w: &mut BinWriter, c: &blind_seq::Certificate) -> Result<(), String> {
    write_ballot(w, &c.ballot);
    w.u32(c.votes.len() as u32);
    for (tick, path) in &c.votes {
        w.u32(tick.member);
        w.u32(tick.count);
        w.fixed(&tick.root);
        write_merkle_path(w, path);
    }
    match &c.seal {
        Seal::Signed(sigs) => {
            w.u8(0);
            w.u32(sigs.len() as u32);
            for s in sigs {
                w.bytes(s);
            }
            Ok(())
        }
        Seal::Proved(_) => Err("Seal::Proved wire serialization uses Signed certificates for committee locks".into()),
    }
}

pub fn read_blind_cert(r: &mut BinReader<'_>) -> Option<blind_seq::Certificate> {
    let ballot = read_ballot(r)?;
    let n_votes = r.u32()? as usize;
    if n_votes > 512 {
        return None;
    }
    let mut votes = Vec::with_capacity(n_votes);
    for _ in 0..n_votes {
        let tick = Tick {
            member: r.u32()?,
            count: r.u32()?,
            root: r.fixed::<32>()?,
        };
        let path = read_merkle_path(r)?;
        votes.push((tick, path));
    }
    let tag = r.u8()?;
    if tag != 0 {
        return None;
    }
    let n_sigs = r.u32()? as usize;
    if n_sigs != n_votes {
        return None;
    }
    let sigs = (0..n_sigs).map(|_| r.vec(16_384)).collect::<Option<Vec<_>>>()?;
    Some(blind_seq::Certificate {
        ballot,
        votes,
        seal: Seal::Signed(sigs),
    })
}

pub fn encode_blind_cert(c: &blind_seq::Certificate) -> Result<Vec<u8>, String> {
    let mut w = BinWriter::new();
    write_blind_cert(&mut w, c)?;
    Ok(w.finish())
}

pub fn decode_blind_cert(b: &[u8]) -> Option<blind_seq::Certificate> {
    let mut r = BinReader::new(b);
    let c = read_blind_cert(&mut r)?;
    r.is_empty().then_some(c)
}

pub fn write_op_cert(w: &mut BinWriter, c: &operator::Certificate) {
    w.u32(c.members.len() as u32);
    for m in &c.members {
        w.fixed(m);
    }
    w.u32(c.stakes.len() as u32);
    c.stakes.iter().for_each(|s| w.u64(*s));
    w.u32(c.signatures.len() as u32);
    for (idx, sig) in &c.signatures {
        w.u32(*idx);
        w.fixed(sig);
    }
}

pub fn read_op_cert(r: &mut BinReader<'_>) -> Option<operator::Certificate> {
    let n_m = r.u32()? as usize;
    if n_m > 256 {
        return None;
    }
    let members = (0..n_m).map(|_| r.fixed::<32>()).collect::<Option<Vec<_>>>()?;
    let staked = r.u32()? as usize;
    if staked != 0 && staked != n_m {
        return None;
    }
    let stakes = (0..staked).map(|_| r.u64()).collect::<Option<Vec<_>>>()?;
    let n_s = r.u32()? as usize;
    if n_s > n_m {
        return None;
    }
    let signatures = (0..n_s).map(|_| Some((r.u32()?, r.fixed::<64>()?))).collect::<Option<Vec<_>>>()?;
    Some(operator::Certificate { members, stakes, signatures })
}

pub fn write_handoff_step(w: &mut BinWriter, s: &operator::Step) {
    w.fixed(&s.next.to_bytes());
    w.fixed(&s.closing);
    write_op_cert(w, &s.cert);
}

pub fn read_handoff_step(r: &mut BinReader<'_>) -> Option<operator::Step> {
    let raw = r.fixed::<HANDOFF_BYTES>()?;
    if raw[..8] != HANDOFF_TAG[..] {
        return None;
    }
    let instance: [u8; 32] = raw[8..40].try_into().expect("32 bytes");
    let body: &[u8; HANDOFF_BODY] = raw[40..].try_into().expect("body");
    let next = Handoff::from_body(instance, body);
    let closing = r.fixed::<32>()?;
    let cert = read_op_cert(r)?;
    Some(operator::Step { next, closing, cert })
}

pub fn write_moves(w: &mut BinWriter, m: &Moves) {
    w.i64(m.lamports);
    w.u64(m.asset);
    w.i64(m.amount);
}

pub fn read_moves(r: &mut BinReader<'_>) -> Option<Moves> {
    Some(Moves {
        lamports: r.i64()?,
        asset: r.u64()?,
        amount: r.i64()?,
    })
}

pub fn write_claim(w: &mut BinWriter, c: &Claim) {
    match c {
        Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } => {
            w.u8(0);
            w.root(tx);
            w.root(key);
            w.root(commitment);
            write_moves(w, moves);
            w.root(before);
            w.root(vk);
            w.u64(*nonce);
            w.u64(*slot);
        }
        Claim::Consent { vk, key, next, nonce } => {
            w.u8(1);
            w.root(vk);
            w.root(key);
            w.root(next);
            w.u64(*nonce);
        }
        Claim::Floor { floor, vk } => {
            w.u8(2);
            w.root(floor);
            w.root(vk);
        }
        Claim::Stuck { root, to, what, lamports, kind } => {
            w.u8(4);
            [root, to, what].into_iter().for_each(|x| w.root(x));
            w.u64(*lamports);
            w.u64(*kind);
        }
        Claim::Evidence { tx, slot, fee, items } => {
            w.u8(3);
            w.root(tx);
            w.u64(*slot);
            w.u64(*fee);
            w.u32(items.len() as u32);
            for item in items {
                match item {
                    EvItem::Write { key, old, new } => {
                        w.u8(0);
                        w.root(key);
                        w.opt(old.as_ref(), |w, a| w.bytes(&a.to_bytes()));
                        w.bytes(&new.to_bytes());
                    }
                    EvItem::Call { key, commitment, moves } => {
                        w.u8(1);
                        w.root(key);
                        w.root(commitment);
                        write_moves(w, moves);
                    }
                    EvItem::Exit(x) => {
                        w.u8(2);
                        w.fixed(&x.to_bytes());
                    }
                    EvItem::Posted => w.u8(3),
                    EvItem::Sent(x, asset) => {
                        w.u8(4);
                        w.fixed(&x.to_bytes());
                        w.u64(*asset);
                    }
                }
            }
        }
    }
}

pub fn read_claim(r: &mut BinReader<'_>) -> Option<Claim> {
    match r.u8()? {
        0 => Some(Claim::Leg {
            tx: r.root()?,
            key: r.root()?,
            commitment: r.root()?,
            moves: read_moves(r)?,
            before: r.root()?,
            vk: r.root()?,
            nonce: r.u64()?,
            slot: r.u64()?,
        }),
        1 => Some(Claim::Consent {
            vk: r.root()?,
            key: r.root()?,
            next: r.root()?,
            nonce: r.u64()?,
        }),
        2 => Some(Claim::Floor {
            floor: r.root()?,
            vk: r.root()?,
        }),
        4 => Some(Claim::Stuck { root: r.root()?, to: r.root()?, what: r.root()?, lamports: r.u64()?, kind: r.u64()? }),
        3 => {
            let tx = r.root()?;
            let slot = r.u64()?;
            let fee = r.u64()?;
            let n = r.u32()? as usize;
            if n > 4096 {
                return None;
            }
            let mut items = Vec::with_capacity(n);
            for _ in 0..n {
                items.push(match r.u8()? {
                    0 => {
                        let key = r.root()?;
                        let old = r.opt(|r| {
                            let mut s = r.slice(1 << 20)?;
                            let a = Account::read(&mut s)?;
                            s.is_empty().then_some(a)
                        })?;
                        let mut ns = r.slice(1 << 20)?;
                        let new = Account::read(&mut ns)?;
                        if !ns.is_empty() {
                            return None;
                        }
                        EvItem::Write { key, old, new }
                    }
                    1 => EvItem::Call {
                        key: r.root()?,
                        commitment: r.root()?,
                        moves: read_moves(r)?,
                    },
                    2 => EvItem::Exit(Crossing::from_bytes(&r.fixed()?)),
                    3 => EvItem::Posted,
                    4 => EvItem::Sent(Crossing::from_bytes(&r.fixed()?), r.u64()?),
                    _ => return None,
                });
            }
            Some(Claim::Evidence { tx, slot, fee, items })
        }
        _ => None,
    }
}

pub fn write_proving_tape(w: &mut BinWriter, t: &ProvingTape) {
    w.root(&t.inst);
    w.root(&t.pre);
    w.root(&t.post);
    w.u64_slice(&t.tape);
    w.u32(t.far.len() as u32);
    for f in &t.far {
        w.root(f);
    }
    for refs in [&t.refs, &t.far_refs] {
        w.u32(refs.len() as u32);
        for &idx in refs {
            w.u64(idx as u64);
        }
    }
    w.u32(t.claims.len() as u32);
    for c in &t.claims {
        write_claim(w, c);
    }
    w.u32(t.deposits.len() as u32);
    t.deposits.iter().for_each(|x| w.fixed(&x.to_bytes()));
    w.u32(t.exits.len() as u32);
    t.exits.iter().for_each(|x| w.fixed(&x.to_bytes()));
    w.u64(t.acts);
}

pub fn read_proving_tape(r: &mut BinReader<'_>) -> Option<ProvingTape> {
    let inst = r.root()?;
    let pre = r.root()?;
    let post = r.root()?;
    let tape = r.u64_vec(8 << 20)?;
    let n_far = r.u32()? as usize;
    if n_far > 4 << 20 {
        return None;
    }
    let far = (0..n_far).map(|_| r.root()).collect::<Option<Vec<_>>>()?;
    let mut pointers = || {
        let n = r.u32()? as usize;
        if n > 4 << 20 {
            return None;
        }
        (0..n).map(|_| r.u64().and_then(|v| usize::try_from(v).ok())).collect::<Option<Vec<_>>>()
    };
    let (refs, far_refs) = (pointers()?, pointers()?);
    let n_claims = r.u32()? as usize;
    if n_claims > 65_536 {
        return None;
    }
    let claims = (0..n_claims).map(|_| read_claim(r)).collect::<Option<Vec<_>>>()?;
    let n_dep = r.u32()? as usize;
    if n_dep > 65_536 {
        return None;
    }
    let deposits = (0..n_dep).map(|_| Some(Crossing::from_bytes(&r.fixed()?))).collect::<Option<Vec<_>>>()?;
    let n_ex = r.u32()? as usize;
    if n_ex > 65_536 {
        return None;
    }
    let exits = (0..n_ex).map(|_| Some(Crossing::from_bytes(&r.fixed()?))).collect::<Option<Vec<_>>>()?;
    let acts = r.u64()?;
    Some(ProvingTape { inst, pre, post, tape, far, refs, far_refs, claims, deposits, exits, acts })
}

pub fn encode_proving_tape(t: &ProvingTape) -> Vec<u8> {
    let mut w = BinWriter::new();
    write_proving_tape(&mut w, t);
    w.finish()
}

pub fn decode_proving_tape(b: &[u8]) -> Option<ProvingTape> {
    let mut r = BinReader::new(b);
    let t = read_proving_tape(&mut r)?;
    r.is_empty().then_some(t)
}

pub fn write_batch_zk(w: &mut BinWriter, b: &BatchZk) {
    w.root(&b.post);
    w.u64(b.acts);
    w.u32(b.claims.len() as u32);
    for c in &b.claims {
        write_claim(w, c);
    }
    w.u64(b.ret0);
    w.u64(b.fuel_out);
    w.bytes(&b.proof.to_bytes());
}

pub fn read_batch_zk(r: &mut BinReader<'_>) -> Option<BatchZk> {
    let post = r.root()?;
    let acts = r.u64()?;
    let n_claims = r.u32()? as usize;
    if n_claims > 65_536 {
        return None;
    }
    let claims = (0..n_claims).map(|_| read_claim(r)).collect::<Option<Vec<_>>>()?;
    let ret0 = r.u64()?;
    let fuel_out = r.u64()?;
    let proof_bytes = r.slice(32 << 20)?;
    let proof = SemVmZkProof::from_bytes(proof_bytes)?;
    Some(BatchZk { post, acts, claims, ret0, fuel_out, proof })
}

pub fn write_pool_key(w: &mut BinWriter, k: &PoolKey) {
    w.u64(k.terms.fee.parts);
    w.u64(k.terms.fee.cap);
    w.u64(k.terms.transfer.parts);
    w.u64(k.terms.transfer.cap);
    w.u64(k.asset);
}

pub fn read_pool_key(r: &mut BinReader<'_>) -> Option<PoolKey> {
    Some(PoolKey {
        terms: PoolTerms {
            fee: Rate { parts: r.u64()?, cap: r.u64()? },
            transfer: Rate { parts: r.u64()?, cap: r.u64()? },
        },
        asset: r.u64()?,
    })
}

pub fn write_shielded_key(w: &mut BinWriter, k: &ShieldedKey) {
    w.u64(k.asset);
    w.fixed(&k.pool);
    w.u64(k.slack[0]);
    w.u64(k.slack[1]);
    w.u64(k.floor);
    w.u64(k.epoch_slots);
    match &k.out {
        Some(o) => {
            w.u8(1);
            w.fixed(&o.verifier);
            w.fixed(&o.key);
            w.u8(o.tier);
            w.bool(o.legs);
        }
        None => w.u8(0),
    }
}

pub fn read_shielded_key(r: &mut BinReader<'_>) -> Option<ShieldedKey> {
    Some(ShieldedKey {
        asset: r.u64()?,
        pool: r.fixed::<50>()?,
        slack: [r.u64()?, r.u64()?],
        floor: r.u64()?,
        epoch_slots: r.u64()?,
        out: match r.u8()? {
            0 => None,
            1 => Some(WayOut { verifier: r.fixed::<32>()?, key: r.fixed::<32>()?, tier: r.u8()?, legs: r.bool()? }),
            _ => return None,
        },
    })
}

/// The largest code of a circuit that a contract may have.
pub const MOST_CIRCUIT: usize = 1 << 14;
/// The largest move of an account whose verifier can be replaced: two certificates.
pub const MOST_VERIFIER: usize = 16 << 20;

pub fn write_bounty_terms(w: &mut BinWriter, t: &bounty::Terms) {
    w.fixed(&t.owner);
    [t.floor.unit, t.floor.count, t.reward].into_iter().for_each(|n| w.u64(n));
    [&t.genesis, &t.admits, &t.ratchets].into_iter().for_each(|d| w.fixed(d));
    w.u64(t.number);
}

pub fn read_bounty_terms(r: &mut BinReader<'_>) -> Option<bounty::Terms> {
    Some(bounty::Terms {
        owner: r.fixed()?,
        floor: FloorSpec { unit: r.u64()?, count: r.u64()? },
        reward: r.u64()?,
        genesis: r.fixed()?,
        admits: r.fixed()?,
        ratchets: r.fixed()?,
        number: r.u64()?,
    })
}

pub fn read_circuit(r: &mut BinReader<'_>) -> Option<CircuitDesc> {
    CircuitDesc::from_code(r.slice(MOST_CIRCUIT)?)
}

/// The largest leg of an agent: its mind, 48 letters in the inbox, 48 in the cut and 48 payments, of 64 words each, 48 payments of other assets, and a move with a brain's proof.
pub const MOST_AGENT: usize = 1 << 20;

pub fn write_contract(w: &mut BinWriter, c: &bounty::Contract) {
    w.bytes(&c.circuit.code());
    [c.released, c.principal, c.bounty].into_iter().for_each(|n| w.u64(n));
}

pub fn read_contract(r: &mut BinReader<'_>) -> Option<bounty::Contract> {
    Some(bounty::Contract { circuit: read_circuit(r)?, released: r.u64()?, principal: r.u64()?, bounty: r.u64()? })
}


/// Largest `(SLBC, SLRN)` or supercompiler certificate payload accepted on the wire (`16 MiB`).
pub const MOST_KERNEL: usize = 16 << 20;

pub fn write_kernel_bounty_terms(w: &mut BinWriter, t: &bounty::KernelTerms) {
    w.fixed(&t.owner);
    w.fixed(&t.sponsor);
    [t.reward, t.given, t.weights.mul, t.weights.and, t.weights.shifted, t.weights.shout, t.max_steps, t.max_nodes, t.number]
        .into_iter()
        .for_each(|n| w.u64(n));
}

pub fn read_kernel_bounty_terms(r: &mut BinReader<'_>) -> Option<bounty::KernelTerms> {
    Some(bounty::KernelTerms {
        owner: r.fixed()?,
        sponsor: r.fixed()?,
        reward: r.u64()?,
        given: r.u64()?,
        weights: KernelWeights { mul: r.u64()?, and: r.u64()?, shifted: r.u64()?, shout: r.u64()? },
        max_steps: r.u64()?,
        max_nodes: r.u64()?,
        number: r.u64()?,
    })
}

pub fn write_kernel_contract(w: &mut BinWriter, c: &bounty::KernelContract) {
    w.bytes(&c.slbc);
    w.bytes(&c.slrn);
    w.u64(c.principal);
    w.u64(c.bounty);
}

pub fn read_kernel_contract(r: &mut BinReader<'_>) -> Option<bounty::KernelContract> {
    Some(bounty::KernelContract { slbc: r.vec(MOST_KERNEL)?, slrn: r.vec(MOST_KERNEL)?, principal: r.u64()?, bounty: r.u64()? })
}
