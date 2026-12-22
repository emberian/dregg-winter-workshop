// SPDX-License-Identifier: AGPL-3.0-or-later
//! The receivers `Solana.SlotReceipt.receiveBytes` (`panzk/lean/Solana/SlotReceive.lean`) and
//! `Solana.SpanReceipt.receiveBytes` (`SpanReceive.lean`) in Rust: the shared fields read in place,
//! every hash by the CPU's SHA-256. [`rust_slot_receive`] and [`rust_span_receive`] return the
//! statement the Lean definitions return and refuse what they refuse, with the same reason.
//!
//! **Obligation.** No theorem covers this module: its specification is the Lean code, of which
//! `Solana.SlotReceipt.receive_sound` and `Solana.SpanReceipt.receive_span_sound` speak. With the
//! feature `lean-native` the compiled Lean is linked beside it ([`super::lean_receive`],
//! [`super::span::lean_receive_span`]), and the tests hold the two equal, statement for statement
//! and reason for reason, on mainnet blocks and on altered ones.
//!
//! One difference is of cost, not of verdict: an entry's `num_hashes` is checked before the chain is
//! hashed (`Poh.SlotOk` asks for both), where the compiled Lean first hashes as often as the entry
//! says, up to `2^64` times.
use std::collections::HashMap;
use std::ops::Range;

use sha2::{Digest, Sha256};

use super::span::{LinkStatement, Signature, SpanParts, SpanStatement};
use super::{Held, Statement, le32};

type Hash = [u8; 32];

fn sha256(parts: &[&[u8]]) -> Hash {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// A little-endian number of at most eight bytes.
fn le(b: &[u8]) -> u64 {
    b.iter().rev().fold(0, |a, &x| a << 8 | u64::from(x))
}

/// The unread input: `base` bytes the Lean receiver reads before `bytes`.
struct Input<'a> {
    bytes: &'a [u8],
    at: usize,
    base: usize,
}

impl<'a> Input<'a> {
    fn new(bytes: &'a [u8], base: usize) -> Self {
        Self { bytes, at: 0, base }
    }

    fn bytes(&mut self, n: usize) -> Result<&'a [u8], String> {
        let rest = &self.bytes[self.at..];
        if n > rest.len() {
            return Err(format!("input ends at byte {}, {n} bytes wanted at {}", self.base + self.bytes.len(), self.base + self.at));
        }
        self.at += n;
        Ok(&rest[..n])
    }

    fn array<const N: usize>(&mut self) -> Result<&'a [u8; N], String> {
        self.bytes(N).map(|b| b.try_into().expect("N bytes"))
    }

    fn le(&mut self, n: usize) -> Result<u64, String> {
        self.bytes(n).map(le)
    }

    fn count(&mut self) -> Result<usize, String> {
        self.le(4).map(|n| n as usize)
    }

    /// One byte, `0` or `1`.
    fn flag(&mut self) -> Result<bool, String> {
        match self.le(1)? {
            b @ 0..=1 => Ok(b == 1),
            b => Err(format!("a flag byte is {b}, not 0 or 1")),
        }
    }

    fn end(&self, after: &str) -> Result<(), String> {
        if self.at == self.bytes.len() { Ok(()) } else { Err(format!("bytes after {after}")) }
    }
}

/// An aggregate: its bitmap, a byte `0` or `1` a bit, and its signature.
struct Aggregate<'a> {
    bits: Vec<bool>,
    signature: &'a [u8; 96],
}

impl<'a> Aggregate<'a> {
    fn read(r: &mut Input<'a>) -> Result<Self, String> {
        let n = r.count()?;
        let bits = (0..n).map(|_| r.flag()).collect::<Result<_, _>>()?;
        Ok(Self { bits, signature: r.array()? })
    }
}

/// A data shred without its signatures.
struct Packet<'a> {
    header: &'a [u8; 24],
    body: &'a [u8],
    chained: &'a Hash,
    path: [&'a [u8; 20]; 6],
}

impl<'a> Packet<'a> {
    fn read(r: &mut Input<'a>) -> Result<Self, String> {
        let header = r.array()?;
        let len = r.count()?;
        let body = r.bytes(len)?;
        let chained = r.array()?;
        let mut path = [&[0u8; 20]; 6];
        for s in &mut path {
            *s = r.array()?;
        }
        Ok(Self { header, body, chained, path })
    }
}

/// A block's entries: each its hash count, its hash and which of the transactions are its.
struct Entries<'a> {
    entries: Vec<(u64, &'a Hash, Range<usize>)>,
    transactions: Vec<&'a [u8]>,
}

impl<'a> Entries<'a> {
    fn read(r: &mut Input<'a>) -> Result<Self, String> {
        let n = r.count()?;
        let mut out = Entries { entries: Vec::with_capacity(n.min(r.bytes.len() / 44)), transactions: Vec::new() };
        for _ in 0..n {
            let hashes = r.le(8)?;
            let hash = r.array()?;
            let first = out.transactions.len();
            for _ in 0..r.count()? {
                let len = r.le(2)? as usize;
                out.transactions.push(r.bytes(len)?);
            }
            out.entries.push((hashes, hash, first..out.transactions.len()));
        }
        Ok(out)
    }
}

/// A receipt's shared fields (`Solana.SlotReceipt.shared`).
struct Shared<'a> {
    slot: u64,
    block: &'a Hash,
    notar: Aggregate<'a>,
    finalize: Option<Aggregate<'a>>,
    parent_slot: u64,
    parent: &'a Hash,
    roots: Vec<&'a [u8; 20]>,
    /// The last shred before the final FEC set pair, that pair's first and last, the tick batch's
    /// first and last.
    shreds: [Packet<'a>; 5],
    entries: Entries<'a>,
}

impl<'a> Shared<'a> {
    fn read(r: &mut Input<'a>) -> Result<Self, String> {
        let slot = r.le(8)?;
        let block = r.array()?;
        let notar = Aggregate::read(r)?;
        let finalize = if r.flag()? { Some(Aggregate::read(r)?) } else { None };
        let parent_slot = r.le(8)?;
        let parent = r.array()?;
        let roots = (0..r.count()?).map(|_| r.array()).collect::<Result<_, _>>()?;
        let shreds = [Packet::read(r)?, Packet::read(r)?, Packet::read(r)?, Packet::read(r)?, Packet::read(r)?];
        Ok(Self { slot, block, notar, finalize, parent_slot, parent, roots, shreds, entries: Entries::read(r)? })
    }
}

// ---- Transactions (`Solana.SlotReceipt.layout`)

/// `short_vec` at `i`: its value and the index after it; bytes past the end read zero.
fn short_vec(t: &[u8], i: usize) -> (usize, usize) {
    let b = |k: usize| usize::from(t.get(i + k).copied().unwrap_or(0));
    match (b(0), b(1)) {
        (b0 @ 0..128, _) => (b0, i + 1),
        (b0, b1 @ 0..128) => (b0 % 128 + 128 * b1, i + 2),
        (b0, b1) => (b0 % 128 + 128 * (b1 % 128) + 16384 * (b(2) % 128), i + 3),
    }
}

/// A transaction's signed message, its signers' keys and their signatures (as many of each, at
/// least one).
struct Signed<'a> {
    message: &'a [u8],
    keys: &'a [u8],
    signatures: &'a [u8],
}

fn parse(t: &[u8]) -> Option<Signed<'_>> {
    let at = |i: usize| usize::from(t.get(i).copied().unwrap_or(0));
    if at(0) == 0x81 {
        let (n, keys) = (at(1), at(41));
        if n == 0 || n > keys || 42 + 32 * keys + 64 * n > t.len() {
            return None;
        }
        let (message, signatures) = t.split_at(t.len() - 64 * n);
        return Some(Signed { message, keys: &t[42..42 + 32 * n], signatures });
    }
    let (n, first) = short_vec(t, 0);
    let message = first + 64 * n;
    let header = if at(message) == 0x80 { message + 1 } else { message };
    let (keys, q) = short_vec(t, header + 3);
    if n == 0 || at(header) != n || n > keys || q + 32 * keys > t.len() {
        return None;
    }
    Some(Signed { message: &t[message..], keys: &t[q..q + 32 * n], signatures: &t[first..message] })
}

// ---- Proof of history (`PanZk.Solana.Poh`, the Alpenglow regime)

/// `solana-merkle-tree`'s root of `nodes`, the leaves' hashes (at least one), in their place.
fn merkle_root(nodes: &mut Vec<Hash>) -> Hash {
    while nodes.len() > 1 {
        let n = nodes.len();
        for i in 0..n.div_ceil(2) {
            nodes[i] = sha256(&[&[1], &nodes[2 * i], &nodes[(2 * i + 1).min(n - 1)]]);
        }
        nodes.truncate(n.div_ceil(2));
    }
    nodes[0]
}

/// A block's entries received from the last blockhash `start`: the hash they end at and their
/// signatures in block order. Every entry counts one hash, exactly one is a tick and it is the last,
/// each hash follows from the one before, and every transaction parses.
fn entries_from(start: &Hash, block: &Entries<'_>) -> Option<(Hash, Vec<Signature>)> {
    let (last, before) = block.entries.split_last()?;
    if !last.2.is_empty() || before.iter().any(|e| e.2.is_empty()) || block.entries.iter().any(|e| e.0 != 1) {
        return None;
    }
    let mut items: Vec<Signature> = Vec::with_capacity(block.transactions.len());
    let mut nodes: Vec<Hash> = Vec::new();
    let mut hash = *start;
    for (_, claimed, txs) in &block.entries {
        nodes.clear();
        for t in &block.transactions[txs.clone()] {
            let s = parse(t)?;
            for (key, signature) in s.keys.chunks_exact(32).zip(s.signatures.chunks_exact(64)) {
                nodes.push(sha256(&[&[0], signature]));
                items.push((key.try_into().expect("a key"), signature.try_into().expect("a signature"), s.message.to_vec()));
            }
        }
        hash = if txs.is_empty() { sha256(&[&hash]) } else { sha256(&[&hash, &merkle_root(&mut nodes)]) };
        if hash != **claimed {
            return None;
        }
    }
    Some((hash, items))
}

/// The bank step's public words (`pubWords`): the 72-byte inner message `parent ‖ LE64 count ‖ last`,
/// then the bank hash, as big-endian 32-bit words.
fn bank_words(parent: &Hash, count: u64, last: &Hash, bank: &Hash) -> Vec<u64> {
    let count = count.to_le_bytes();
    [&parent[..], &count, last, bank]
        .iter()
        .flat_map(|part| part.chunks_exact(4))
        .map(|w| u64::from(u32::from_be_bytes(w.try_into().expect("four bytes"))))
        .collect()
}

// ---- The opening of a BlockId (`Solana.AlpenglowBlock.opens`)

const LEAF: &[u8] = b"\x00SOLANA_MERKLE_SHREDS_LEAF";
const NODE: &[u8] = b"\x01SOLANA_MERKLE_SHREDS_NODE";

fn pair(l: &[u8], r: &[u8]) -> Hash {
    sha256(&[NODE, &l[..20], &r[..20]])
}

impl Packet<'_> {
    /// The FEC-set root the shred proves as data shred `index` of `slot`, with completion bits
    /// `completion`.
    fn root(&self, slot: u64, version: u64, index: u64, completion: u8) -> Option<Hash> {
        let h = self.header;
        let capacity = match h[0] {
            0x96 => 963,
            0xb6 => 899,
            _ => return None,
        };
        let (parent_offset, size) = (le(&h[19..21]), le(&h[22..24]) as usize);
        let ok = h[1..9] == slot.to_le_bytes()
            && h[9..13] == (index as u32).to_le_bytes()
            && h[13..15] == (version as u16).to_le_bytes()
            && h[15..19] == ((index - index % 32) as u32).to_le_bytes()
            && parent_offset != 0
            && parent_offset <= slot
            && h[21] & 0xc0 == completion
            && size <= 88 + capacity
            && self.body.len() + 88 == size;
        if !ok {
            return None;
        }
        let zeros = [0u8; 963];
        let leaf = sha256(&[LEAF, h, self.body, &zeros[..capacity - self.body.len()], self.chained]);
        let mut at = index % 32;
        Some(self.path.iter().fold(leaf, |node, s| {
            let up = if at % 2 == 0 { pair(&node, *s) } else { pair(*s, &node) };
            at /= 2;
            up
        }))
    }
}

/// What a certified BlockId opens to: the bank hash, the last blockhash and the producer's time.
fn opening(s: &Shared<'_>, version: u64) -> Option<(Hash, Hash, u64)> {
    let count = s.roots.len() as u64 + 3;
    let start = (count - 2) * 32;
    let [before, first, stop, tick, last] = &s.shreds;
    let before = before.root(s.slot, version, start - 1, 0x40)?;
    let marker_root = first.root(s.slot, version, start, 0)?;
    let tick_root = tick.root(s.slot, version, start + 32, 0)?;
    if stop.root(s.slot, version, start + 31, 0x40)? != marker_root || last.root(s.slot, version, start + 63, 0xc0)? != tick_root {
        return None;
    }
    if count > 1024 || s.parent_slot >= s.slot {
        return None;
    }
    let link = sha256(&[&s.parent_slot.to_le_bytes(), s.parent, &(count as u32).to_le_bytes()]);
    let short = |h: &Hash| -> [u8; 20] { h[..20].try_into().expect("20 bytes") };
    let mut nodes: Vec<[u8; 20]> = s.roots.iter().map(|r| **r).collect();
    nodes.extend([&before, &marker_root, &tick_root, &link].map(short));
    let mut root = [0; 32];
    while nodes.len() > 1 {
        let n = nodes.len();
        for i in 0..n.div_ceil(2) {
            root = pair(&nodes[2 * i], &nodes[(2 * i + 1).min(n - 1)]);
            nodes[i] = short(&root);
        }
        nodes.truncate(n.div_ceil(2));
    }
    if root != *s.block {
        return None;
    }
    // The footer marker, then the final tick's entry batch.
    let (marker, entry) = (first.body, tick.body);
    let one = 1u64.to_le_bytes();
    let ok = marker.len() >= 58
        && marker[..11] == [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]
        && le(&marker[11..13]) as usize + 13 == marker.len()
        && marker[13] == 1
        && entry.len() == 56
        && entry[..8] == one
        && entry[8..16] == one
        && entry[48..] == [0; 8];
    ok.then(|| (marker[14..46].try_into().expect("32 bytes"), entry[16..48].try_into().expect("32 bytes"), le(&marker[46..54])))
}

// ---- The epoch's voters and the certificate (`admitted`, `Solana.Votor`)

/// A voter: stake, vote account, node and BLS key.
struct Voter<'a> {
    stake: u64,
    vote: &'a [u8],
    node: &'a [u8],
    key: &'a [u8; 48],
}

fn distinct<'a>(of: impl Iterator<Item = &'a [u8]>) -> bool {
    let mut seen: Vec<&[u8]> = of.collect();
    seen.sort_unstable();
    seen.windows(2).all(|w| w[0] != w[1])
}

/// The held schedule's voters in rank order with their stake together; `None` when the schedule is
/// not well formed (`Votor.wellFormed`).
fn ranks(held: &Held) -> Option<(Vec<Voter<'_>>, u128)> {
    // `SOLCAP01` rows: vote 32, node 32, stake 8, key 48, whether the key decompresses 1.
    let rows: Vec<Voter<'_>> = held
        .rows
        .chunks_exact(121)
        .map(|r| (Voter { stake: le(&r[64..72]), vote: &r[..32], node: &r[32..64], key: r[72..120].try_into().expect("a key") }, r[120]))
        .filter(|(v, ok)| v.stake > 0 && *ok == 1 && *v.key != [0; 48])
        .map(|(v, _)| v)
        .collect();
    let (mut keys, mut nodes): (HashMap<&[u8], u32>, HashMap<&[u8], u32>) = Default::default();
    for v in &rows {
        *keys.entry(v.key).or_default() += 1;
        *nodes.entry(v.node).or_default() += 1;
    }
    let mut voters: Vec<Voter<'_>> = rows.into_iter().filter(|v| keys[&v.key[..]] == 1 && nodes[v.node] == 1).collect();
    let weight: u128 = voters.iter().map(|v| u128::from(v.stake)).sum();
    let formed = held.width > 0
        && held.version < 1 << 16
        && (1..=2000).contains(&voters.len())
        && distinct(voters.iter().map(|v| v.vote))
        && distinct(voters.iter().map(|v| v.node))
        && distinct(voters.iter().map(|v| &v.key[..]))
        && weight < 1 << 64;
    if !formed {
        return None;
    }
    // Stake descending, then key ascending: keys are distinct, so this is an order.
    voters.sort_unstable_by(|a, b| b.stake.cmp(&a.stake).then_with(|| a.key.cmp(b.key)));
    Some((voters, weight))
}

/// `Votor.threshold`: the bitmap names no rank past the voters, and its voters hold `fifths` fifths of
/// the stake.
fn threshold(voters: &[Voter<'_>], weight: u128, bits: &[bool], fifths: u128) -> bool {
    let signed: u128 = voters.iter().zip(bits).filter(|(_, b)| **b).map(|(v, _)| u128::from(v.stake)).sum();
    bits.len() <= voters.len() && weight > 0 && fifths * weight <= 5 * signed
}

/// `Votor.quorum` with the BLS check answered as the receiver answers it (`query`): the certificate
/// proof is of the notarize aggregate alone, so an aggregate of finalize votes, whose own check
/// nothing answers, refuses the certificate.
fn quorum(voters: &[Voter<'_>], weight: u128, s: &Shared<'_>) -> bool {
    let notarized = threshold(voters, weight, &s.notar.bits, if s.finalize.is_some() { 3 } else { 4 });
    notarized && s.finalize.is_none()
}

/// `Solana.SlotReceipt.receive` from the parent bank hash `parent` and last blockhash `parent_last`.
fn receive(held: &Held, parent: &Hash, parent_last: &Hash, s: &Shared<'_>) -> Option<Statement> {
    let (bank, last, nanos) = opening(s, held.version)?;
    let (voters, weight) = ranks(held)?;
    if held.epoch != s.slot / held.width || !quorum(&voters, weight, s) {
        return None;
    }
    let (end, items) = entries_from(parent_last, &s.entries)?;
    if end != last {
        return None;
    }
    let signatures = items.len() as u64;
    let payload = [&[1][..], &s.slot.to_le_bytes(), s.block, &(held.version as u16).to_le_bytes()].concat();
    Some(Statement {
        slot: s.slot,
        block: *s.block,
        bank,
        last,
        nanos,
        payload,
        keys: voters.iter().map(|v| *v.key).collect(),
        bits: (0..voters.len()).map(|i| s.notar.bits.get(i).copied().unwrap_or(false)).collect(),
        sig: *s.notar.signature,
        signatures,
        pub_io: bank_words(parent, signatures, &last, &bank),
        items,
    })
}

const WHO: &str = "the receiver: ";

/// The receiver of a slot's receipt on its shared fields: what `held` holds and `shared` received
/// (`Solana.SlotReceipt.receiveBytes`).
pub fn rust_slot_receive(held: &Held, shared: &[u8]) -> Result<Statement, String> {
    held.row_count()?;
    let mut r = Input::new(shared, held.byte_len());
    let read = Shared::read(&mut r).and_then(|s| r.end("the entries").map(|()| s));
    let s = read.map_err(|e| format!("{WHO}decode: {e}"))?;
    receive(held, &held.parent, &held.parent_last, &s).ok_or_else(|| format!("{WHO}receive refuses the receipt"))
}

/// The links of a span, each its claimed bank hash and entries, and its tip's shared fields.
type Span<'a> = (Vec<(&'a Hash, Entries<'a>)>, Shared<'a>);

/// `Solana.SpanReceipt.input` after what the receiver holds.
fn read_span<'a>(r: &mut Input<'a>) -> Result<Span<'a>, String> {
    let n = r.count()?;
    let mut links = Vec::with_capacity(n.min(r.bytes.len() / 36));
    for _ in 0..n {
        links.push((r.array()?, Entries::read(r)?));
    }
    let tip = Shared::read(r)?;
    r.end("the tip's entries")?;
    Ok((links, tip))
}

/// `parts` read where they lie; `None` unless each link's entries end where its part does. The Lean
/// receiver reads the parts joined, which then is the same reading.
fn read_parts<'a>(parts: &SpanParts<'a>) -> Option<Span<'a>> {
    let mut links = Vec::with_capacity(parts.links.len());
    for l in &parts.links {
        let mut r = Input::new(l.entries, 0);
        links.push((l.bank.try_into().ok()?, Entries::read(&mut r).ok()?));
        r.end("the entries").ok()?;
    }
    let mut r = Input::new(parts.tip, 0);
    let tip = Shared::read(&mut r).ok()?;
    r.end("the entries").ok()?;
    Some((links, tip))
}

/// The receiver of a span on its shared fields: what `held` holds and `parts`' links and tip received
/// (`Solana.SpanReceipt.receiveBytes`).
pub fn rust_span_receive(held: &Held, parts: &SpanParts<'_>) -> Result<SpanStatement, String> {
    held.row_count()?;
    le32(parts.links.len(), "the span's link count")?;
    let refused = || format!("{WHO}receive refuses the span");
    if let Some(span) = read_parts(parts) {
        return receive_span(held, &span).ok_or_else(refused);
    }
    // Some part is not exactly its fields: the parts joined are what is read.
    let joined = parts.receiver_fields()?;
    let span = read_span(&mut Input::new(&joined, held.byte_len())).map_err(|e| format!("{WHO}decode: {e}"))?;
    receive_span(held, &span).ok_or_else(refused)
}

fn receive_span(held: &Held, (links, tip): &Span<'_>) -> Option<SpanStatement> {
    let (mut parent, mut last) = (held.parent, held.parent_last);
    let mut out = Vec::with_capacity(links.len());
    for (bank, entries) in links {
        let (end, items) = entries_from(&last, entries)?;
        let signatures = items.len() as u64;
        out.push(LinkStatement { bank: **bank, last: end, signatures, pub_io: bank_words(&parent, signatures, &end, bank), items });
        (parent, last) = (**bank, end);
    }
    Some(SpanStatement { links: out, tip: receive(held, &parent, &last, tip)? })
}
