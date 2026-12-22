// SPDX-License-Identifier: AGPL-3.0-or-later
//! The receiver of a slot's and a span's shared fields (`solana_slot::rust_receive`): on a small
//! block made here, certified by a small epoch, and on mainnet blocks. With the feature
//! `lean-native` every case goes through the compiled Lean receivers as well
//! (`Solana.SlotReceipt.receiveBytes`, `Solana.SpanReceipt.receiveBytes`), and the two answers must be
//! equal: the same statement, or the same reason for a refusal.
//!
//! ```text
//! cargo test --locked -p panzk-zkvm --features lean-native --test slot_receive
//! SOLANA_SPAN_ROOT=... cargo test ... --test slot_receive -- --ignored mainnet_span
//! ```
use std::path::PathBuf;

use panzk_zkvm::solana_slot::rust_receive::{rust_slot_receive, rust_span_receive};
use panzk_zkvm::solana_slot::span::{LinkParts, SpanCapture, SpanParts, SpanStatement};
use panzk_zkvm::solana_slot::{Capture, Held, Statement};
use sha2::{Digest, Sha256};

type Hash = [u8; 32];

fn sha(parts: &[&[u8]]) -> Hash {
    parts.iter().fold(Sha256::new(), |h, p| h.chain_update(p)).finalize().into()
}

/// A deterministic stream (splitmix64).
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ self.0 >> 30).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ z >> 27).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ z >> 31
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn bytes<const N: usize>(&mut self) -> [u8; N] {
        core::array::from_fn(|_| self.next() as u8)
    }
}

// ---- Both receivers

/// The Rust receiver's answer, equal to the Lean one's where that is linked.
fn slot(what: &str, held: &Held, shared: &[u8]) -> Result<Statement, String> {
    let rust = rust_slot_receive(held, shared).map_err(reason);
    #[cfg(feature = "lean-native")]
    assert_eq!(rust, panzk_zkvm::solana_slot::lean_receive(held, shared).map_err(reason), "{what}");
    let _ = what;
    rust
}

fn span(what: &str, held: &Held, parts: &SpanParts<'_>) -> Result<SpanStatement, String> {
    let rust = rust_span_receive(held, parts).map_err(reason);
    #[cfg(feature = "lean-native")]
    assert_eq!(rust, panzk_zkvm::solana_slot::span::lean_receive_span(held, parts).map_err(reason), "{what}");
    let _ = what;
    rust
}

/// A refusal's reason without the name of who refused.
fn reason(e: String) -> String {
    e.trim_start_matches("the Lean receiver: ").trim_start_matches("the receiver: ").to_string()
}

// ---- A small block and its epoch

const SLOT: u64 = 1_000_123;
const VERSION: u64 = 777;
const WIDTH: u64 = 1000;

/// Transactions of every version: `keys` account keys, `n` of them signers.
fn transaction(rng: &mut Rng, version: u8, n: usize, keys: usize) -> Vec<u8> {
    let accounts: Vec<u8> = (0..32 * keys).map(|_| rng.next() as u8).collect();
    let signatures: Vec<u8> = (0..64 * n).map(|_| rng.next() as u8).collect();
    let rest: Vec<u8> = (0..rng.below(300)).map(|_| rng.next() as u8).collect();
    // The key count as a short_vec, of two bytes from 128 on.
    let count = if keys < 128 { vec![keys as u8] } else { vec![keys as u8 | 0x80, (keys >> 7) as u8] };
    match version {
        1 => [&[0x81, n as u8][..], &[7; 39], &[keys as u8], &accounts, &rest, &signatures].concat(),
        0 => [&[n as u8][..], &signatures, &[0x80, n as u8, 0, 1], &count, &accounts, &rest].concat(),
        _ => [&[n as u8][..], &signatures, &[n as u8, 0, 1], &count, &accounts, &rest].concat(),
    }
}

/// `solana-merkle-tree`'s root of the signatures.
fn mixin(signatures: &[&[u8]]) -> Hash {
    let mut level: Vec<Hash> = signatures.iter().map(|s| sha(&[&[0], s])).collect();
    while level.len() > 1 {
        level = level.chunks(2).map(|p| sha(&[&[1], &p[0], p.last().unwrap()])).collect();
    }
    level[0]
}

/// Entries of the transactions `txs` (their versions and signature counts known) from `start`, a tick
/// last: their bytes and the hash they end at.
fn entries(start: Hash, txs: &[Vec<(Vec<u8>, u8, usize)>]) -> (Vec<u8>, Hash) {
    let mut out = (txs.len() as u32 + 1).to_le_bytes().to_vec();
    let mut hash = start;
    for entry in txs {
        let signatures: Vec<&[u8]> = entry
            .iter()
            .flat_map(|(t, version, n)| if *version == 1 { t[t.len() - 64 * n..].chunks(64) } else { t[1..1 + 64 * n].chunks(64) })
            .collect();
        hash = sha(&[&hash, &mixin(&signatures)]);
        out.extend([&1u64.to_le_bytes()[..], &hash, &(entry.len() as u32).to_le_bytes()].concat());
        for (t, ..) in entry {
            out.extend([&(t.len() as u16).to_le_bytes()[..], t].concat());
        }
    }
    hash = sha(&[&hash]);
    out.extend([&1u64.to_le_bytes()[..], &hash, &0u32.to_le_bytes()].concat());
    (out, hash)
}

/// A FEC set's tree over 64 shreds, those given at their positions and the rest random: the paths of
/// the given ones and the root.
fn fec(rng: &mut Rng, leaves: &[(usize, Hash)]) -> (Vec<Vec<u8>>, Hash) {
    let node = |l: &Hash, r: &Hash| sha(&[b"\x01SOLANA_MERKLE_SHREDS_NODE", &l[..20], &r[..20]]);
    let mut level: Vec<Hash> = (0..64).map(|_| rng.bytes()).collect();
    leaves.iter().for_each(|&(i, h)| level[i] = h);
    let mut paths = vec![Vec::new(); leaves.len()];
    let mut shift = 0;
    while level.len() > 1 {
        for (path, (i, _)) in paths.iter_mut().zip(leaves) {
            path.extend_from_slice(&level[(i >> shift) ^ 1][..20]);
        }
        level = level.chunks(2).map(|p| node(&p[0], &p[1])).collect();
        shift += 1;
    }
    (paths, level[0])
}

/// A shred of `body` at `index`: its header, body length, body and chained root, and its leaf.
fn shred(rng: &mut Rng, slot: u64, index: u32, flags: u8, body: &[u8], variant: u8) -> (Vec<u8>, Hash) {
    let header = [
        &[variant][..],
        &slot.to_le_bytes(),
        &index.to_le_bytes(),
        &(VERSION as u16).to_le_bytes(),
        &(index & !31).to_le_bytes(),
        &1u16.to_le_bytes(),
        &[flags],
        &(88 + body.len() as u16).to_le_bytes(),
    ]
    .concat();
    let chained: Hash = rng.bytes();
    let capacity = if variant == 0x96 { 963 } else { 899 };
    let leaf = sha(&[b"\x00SOLANA_MERKLE_SHREDS_LEAF", &header, body, &vec![0; capacity - body.len()], &chained]);
    ([&header[..], &(body.len() as u32).to_le_bytes(), body, &chained].concat(), leaf)
}

/// A certified block: what its receiver holds and its receipt's shared fields, with where some lie.
struct Block {
    held: Held,
    shared: Vec<u8>,
    bank: Hash,
    /// Where the entries begin.
    entries: usize,
}

const VOTERS: usize = 7;

/// Stake rows of seven admitted voters (the stakes 40, 20, 10, 10, 8, 7, 5) among rows that are not
/// admitted: no stake, a key that does not decompress, the zero key, two rows of one node.
fn rows(rng: &mut Rng) -> Vec<u8> {
    let mut row = |stake: u64, key: Option<[u8; 48]>, node: Option<Hash>, ok: u8| {
        let (vote, own, k): (Hash, Hash, [u8; 48]) = (rng.bytes(), rng.bytes(), rng.bytes());
        [&vote[..], &node.unwrap_or(own), &stake.to_le_bytes(), &key.unwrap_or(k), &[ok]].concat()
    };
    let shared = Some([9; 32]);
    [
        row(10, None, None, 1),
        row(0, None, None, 1),
        row(40, None, None, 1),
        row(90, None, None, 0),
        row(5, None, None, 1),
        row(20, None, None, 1),
        row(90, Some([0; 48]), None, 1),
        row(10, None, None, 1),
        row(30, None, shared, 1),
        row(8, None, None, 1),
        row(30, None, shared, 1),
        row(7, None, None, 1),
    ]
    .concat()
}

fn block(seed: u64, slot: u64, parent: Hash, parent_last: Hash, txs: &[Vec<(Vec<u8>, u8, usize)>], roots: usize, bits: &[u8]) -> Block {
    let rng = &mut Rng(seed);
    let rows = rows(&mut Rng(5));
    let held = Held { version: VERSION, width: WIDTH, epoch: slot / WIDTH, rows, parent, parent_last };
    let (entry_bytes, last) = entries(parent_last, txs);
    let bank: Hash = rng.bytes();
    let count = roots as u32 + 3;
    let start = (count - 2) * 32;
    let marker = [&[0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0][..], &60u16.to_le_bytes(), &[1], &bank, &1_234_567_890_123u64.to_le_bytes(), &[3; 19]].concat();
    let tick = [&1u64.to_le_bytes()[..], &1u64.to_le_bytes(), &last, &[0; 8]].concat();
    let (before, l0) = shred(rng, slot, start - 1, 0x40, &[5; 100], 0x96);
    let (first, l1) = shred(rng, slot, start, 0x05, &marker, 0x96);
    let (stop, l2) = shred(rng, slot, start + 31, 0x40, &[], 0xb6);
    let (tick, l3) = shred(rng, slot, start + 32, 0, &tick, 0xb6);
    let (end, l4) = shred(rng, slot, start + 63, 0xc0, &[8; 899], 0xb6);
    let (p0, r0) = fec(rng, &[(31, l0)]);
    let (p1, r1) = fec(rng, &[(0, l1), (31, l2)]);
    let (p2, r2) = fec(rng, &[(0, l3), (31, l4)]);
    let prefix: Vec<[u8; 20]> = (0..roots).map(|_| rng.bytes()).collect();
    let parent_id: Hash = rng.bytes();
    let link = sha(&[&(slot - 1).to_le_bytes(), &parent_id, &count.to_le_bytes()]);
    let mut level: Vec<Vec<u8>> = prefix.iter().map(|r| r.to_vec()).chain([r0, r1, r2, link].map(|r| r.to_vec())).collect();
    while level.len() > 1 {
        let node = |p: &[Vec<u8>]| sha(&[b"\x01SOLANA_MERKLE_SHREDS_NODE", &p[0][..20], &p[p.len() - 1][..20]]).to_vec();
        level = level.chunks(2).map(node).collect();
    }
    let mut shared = [&slot.to_le_bytes()[..], &level[0], &(bits.len() as u32).to_le_bytes(), bits, &[6; 96], &[0]].concat();
    shared.extend([&(slot - 1).to_le_bytes()[..], &parent_id, &(roots as u32).to_le_bytes(), &prefix.concat()].concat());
    for (s, p) in [(before, &p0[0]), (first, &p1[0]), (stop, &p1[1]), (tick, &p2[0]), (end, &p2[1])] {
        shared.extend([&s[..], p].concat());
    }
    let at = shared.len();
    shared.extend(entry_bytes);
    Block { held, shared, bank, entries: at }
}

/// Transactions of each version and several signature counts, in three entries.
fn transactions(rng: &mut Rng) -> Vec<Vec<(Vec<u8>, u8, usize)>> {
    let mut tx = |version: u8, n: usize, keys: usize| (transaction(rng, version, n, keys), version, n);
    vec![vec![tx(2, 1, 3), tx(0, 2, 5), tx(1, 1, 4)], vec![tx(1, 3, 3)], vec![tx(0, 1, 130), tx(2, 3, 200)]]
}

/// Ranked, the stakes are 40, 20, 10, 10, 8, 7, 5: all but the last three are exactly four fifths.
const FOUR_FIFTHS: [u8; 4] = [1, 1, 1, 1];

fn small_block() -> Block {
    let rng = &mut Rng(1);
    let (parent, parent_last) = (rng.bytes(), rng.bytes());
    let txs = transactions(rng);
    block(2, SLOT, parent, parent_last, &txs, 5, &FOUR_FIFTHS)
}

/// The hash counts of the entries at `at`, as far as they read; the compiled Lean receiver hashes as
/// often as one says before it refuses it, so a case that says more than a few goes to Rust alone.
fn hash_counts(shared: &[u8], at: usize) -> Vec<u64> {
    let le = |at: usize, n: usize| shared.get(at..at + n).map(|b| b.iter().rev().fold(0u64, |a, &x| a << 8 | u64::from(x)));
    let mut out = Vec::new();
    let Some(n) = le(at, 4) else { return out };
    let mut at = at + 4;
    for _ in 0..n {
        let (Some(hashes), Some(txs)) = (le(at, 8), le(at + 40, 4)) else { return out };
        out.push(hashes);
        at += 44;
        for _ in 0..txs {
            let Some(len) = le(at, 2) else { return out };
            at += 2 + len as usize;
        }
    }
    out
}

/// Where the entries begin in shared fields that read that far.
fn entries_at(s: &[u8]) -> Option<usize> {
    let le = |o: usize| Some(s.get(o..o + 4)?.iter().rev().fold(0, |a, &x| a << 8 | usize::from(x)));
    let mut o = 44usize.checked_add(le(40)?)? + 96;
    o += 1 + if *s.get(o)? == 1 { 4 + le(o + 1)? + 96 } else { 0 };
    o += 40;
    o += 4 + 20 * le(o)?;
    for _ in 0..5 {
        o += 28 + le(o + 24)? + 152;
    }
    Some(o)
}

fn answer(what: &str, held: &Held, shared: &[u8]) -> Result<Statement, String> {
    match entries_at(shared) {
        Some(at) if hash_counts(shared, at).iter().any(|&n| n > 1 << 10) => rust_slot_receive(held, shared).map_err(reason),
        _ => slot(what, held, shared),
    }
}

const REFUSED: &str = "receive refuses the receipt";

/// The small block is received, and its statement is the block's: every signature with its signer
/// and message, the public words of its bank step, the ranked keys and the bitmap padded to them.
#[test]
fn a_small_block_is_received() {
    let b = small_block();
    let st = slot("the block", &b.held, &b.shared).unwrap();
    assert_eq!((st.slot, st.bank, st.nanos), (SLOT, b.bank, 1_234_567_890_123));
    assert_eq!((st.signatures, st.items.len()), (11, 11));
    assert_eq!((st.keys.len(), &st.bits[..]), (VOTERS, &[true, true, true, true, false, false, false][..]));
    assert_eq!(st.pub_io.len(), 26);
    assert_eq!(st.pub_io[0], u64::from(u32::from_be_bytes(b.held.parent[..4].try_into().unwrap())));
    assert_eq!(st.pub_io[8], 11 << 24, "the count is little-endian in big-endian words");
    assert_eq!(st.payload.len(), 1 + 8 + 32 + 2);
    // Each message is its transaction without its signatures.
    let t = &transactions(&mut { let mut r = Rng(1); let _: (Hash, Hash) = (r.bytes(), r.bytes()); r })[0];
    assert_eq!(st.items[0].2, t[0].0[65..]);
    assert_eq!(st.items[3].2, t[2].0[..t[2].0.len() - 64]);
}

/// Every named way a receipt goes wrong, by both receivers.
#[test]
fn altered_receipts_are_refused() {
    let b = small_block();
    let at = b.entries;
    let edit = |f: &dyn Fn(&mut Vec<u8>)| {
        let mut s = b.shared.clone();
        f(&mut s);
        s
    };
    let refused = |what: &str, s: &[u8], why: &str| {
        let e = answer(what, &b.held, s).expect_err(what);
        assert!(e.contains(why), "{what}: {e}");
    };
    // The bitmap and its flags: bytes 44.. are the bits, then the signature and the finalize flag.
    let flag = 44 + FOUR_FIFTHS.len() + 96;
    refused("a bit of 2", &edit(&|s| s[45] = 2), "a flag byte is 2, not 0 or 1");
    refused("a bit of 255", &edit(&|s| s[47] = 255), "a flag byte is 255");
    refused("a finalize flag of 2", &edit(&|s| s[flag] = 2), "a flag byte is 2");
    refused("a finalize flag with no aggregate", &edit(&|s| s[flag] = 1), "");
    // The quorum: four fifths of the stake exactly is enough, a voter fewer is not.
    refused("under four fifths", &edit(&|s| s[47] = 0), REFUSED);
    refused("no voter", &edit(&|s| s[44..48].fill(0)), REFUSED);
    let bitmap = |bits: &[u8]| edit(&|s| {
        s.splice(40..48, [&(bits.len() as u32).to_le_bytes()[..], bits].concat());
    });
    refused("a bitmap past the voters", &bitmap(&[1, 1, 1, 1, 0, 0, 0, 0]), REFUSED);
    refused("no bitmap", &bitmap(&[]), REFUSED);
    let all = answer("every voter", &b.held, &bitmap(&[1; VOTERS])).unwrap();
    assert_eq!(all.bits, [true; VOTERS]);
    assert!(answer("other voters of four fifths", &b.held, &bitmap(&[1, 1, 1, 0, 1, 0, 1])).is_ok());
    refused("79 of 100", &bitmap(&[1, 1, 0, 1, 0, 1, 0]), REFUSED);
    // A finalize aggregate: nothing in the receipt proves its signature.
    for (notar, fin) in [([1u8, 1, 0, 0], [1u8, 1, 0, 0]), ([1; 4], [1; 4]), ([1, 0, 0, 0], [1; 4])] {
        let s = edit(&|s| {
            s[44..48].copy_from_slice(&notar);
            s.splice(flag..flag + 1, [&[1][..], &4u32.to_le_bytes(), &fin, &[4; 96]].concat());
        });
        refused("a finalize aggregate", &s, REFUSED);
    }
    // The ends.
    refused("a trailing byte", &edit(&|s| s.push(0)), "bytes after the entries");
    refused("the last byte dropped", &edit(&|s| s.truncate(s.len() - 1)), "input ends at byte");
    refused("nothing", &[], "input ends at byte");
    // The certified slot and BlockId, the parent, a batch root.
    refused("another slot", &edit(&|s| s[0] ^= 1), REFUSED);
    refused("another BlockId", &edit(&|s| s[8] ^= 1), REFUSED);
    refused("another parent slot", &edit(&|s| s[flag + 1] ^= 1), REFUSED);
    refused("another parent BlockId", &edit(&|s| s[flag + 9] ^= 1), REFUSED);
    refused("another batch root", &edit(&|s| s[flag + 45 + 30] ^= 1), REFUSED);
    // The entries: `at` holds their count, the first at `at + 4`: hashes 8, hash 32, transactions 4.
    let tx = at + 4 + 44;
    refused("an entry of no hash", &edit(&|s| s[at + 4] = 0), REFUSED);
    refused("an entry of two hashes", &edit(&|s| s[at + 4] = 2), REFUSED);
    refused("an entry of 2^63 hashes", &edit(&|s| s[at + 11] = 0x80), REFUSED);
    refused("an entry's hash", &edit(&|s| s[at + 12] ^= 1), REFUSED);
    refused("a signature's bit", &edit(&|s| s[tx + 3] ^= 1), REFUSED);
    refused("a transaction of no signature", &edit(&|s| s[tx + 2] = 0), REFUSED);
    refused("an entry more", &edit(&|s| s[at] += 1), "input ends at byte");
    refused("an entry fewer", &edit(&|s| s[at] -= 1), "bytes after the entries");
    let n = b.shared.len();
    refused("the tick left out", &edit(&|s| {
        s.truncate(n - 44);
        s[at] -= 1;
    }), REFUSED);
    refused("a second tick", &edit(&|s| {
        let last: Hash = s[n - 36..n - 4].try_into().unwrap();
        s.extend([&1u64.to_le_bytes()[..], &sha(&[&last]), &0u32.to_le_bytes()].concat());
        s[at] += 1;
    }), REFUSED);
    refused("no entry", &edit(&|s| {
        s.truncate(at);
        s.extend([0; 4]);
    }), REFUSED);
    // What an unsigned message holds is not the proof of history's: received, with that message.
    let moved = answer("a message's bit", &b.held, &edit(&|s| s[tx + 2 + 65 + 60] ^= 1)).unwrap();
    assert_ne!(moved.items[0], answer("the block", &b.held, &b.shared).unwrap().items[0]);

    // What the receiver holds.
    let held = |what: &str, f: &dyn Fn(&mut Held)| {
        let mut h = b.held.clone();
        f(&mut h);
        answer(what, &h, &b.shared)
    };
    let row = |k: usize| 121 * k;
    type Edit<'a> = &'a dyn Fn(&mut Held);
    let refusing: [(&str, Edit<'_>); 9] = [
        ("another last blockhash", &|h| h.parent_last[0] ^= 1),
        ("another shred version", &|h| h.version += 1),
        ("a shred version past 16 bits", &|h| h.version += 1 << 16),
        ("another epoch", &|h| h.epoch += 1),
        ("no epoch width", &|h| h.width = 0),
        ("no rows", &|h| h.rows.clear()),
        ("two votes of one account", &|h| h.rows.copy_within(0..32, row(2))),
        ("stakes past 64 bits", &|h| (0..12).for_each(|k| h.rows[row(k) + 71] = 0x7f)),
        ("a heavier voter who did not sign", &|h| h.rows[row(4) + 64] = 10),
    ];
    for (what, f) in refusing {
        assert_eq!(held(what, f).expect_err(what), REFUSED, "{what}");
    }
    let rows = held("a partial row", &|h| h.rows.truncate(h.rows.len() - 1)).unwrap_err();
    assert!(rows.contains("not whole 121-byte rows"), "{rows}");
    let st = held("another parent bank hash", &|h| h.parent[0] ^= 1).unwrap();
    assert_ne!(st.pub_io[0], all.pub_io[0], "the bank step is what refuses it");
    // Rows not admitted change nothing, whatever their flag byte.
    for flag in [0, 2, 255] {
        assert!(held("a row whose key does not decompress", &|h| h.rows[row(3) + 120] = flag).is_ok());
    }
    // A voter not admitted moves the ranks: the bitmap then names other voters. Where those hold four
    // fifths the statement has their keys, and the certificate proof on them is what refuses it.
    let dropping: [(&str, usize, Edit<'_>); 3] = [
        ("a signer whose key does not decompress", 1, &|h| h.rows[row(2) + 120] = 0),
        ("a voter's node held twice", 2, &|h| h.rows.copy_within(row(2) + 32..row(2) + 64, 32)),
        ("a voter's key held twice", 2, &|h| h.rows.copy_within(row(2) + 72..row(2) + 120, 72)),
    ];
    for (what, dropped, f) in dropping {
        let moved = held(what, f).unwrap();
        assert_eq!(moved.keys.len(), VOTERS - dropped, "{what}");
        assert_ne!(moved.keys[0], all.keys[0], "{what}: the first rank was dropped");
    }
    // More than 2,000 voters.
    let rng = &mut Rng(8);
    let many: Vec<u8> = (0..2001).flat_map(|_| [&rng.bytes::<64>()[..], &1u64.to_le_bytes(), &rng.bytes::<48>(), &[1]].concat()).collect();
    held("2,001 voters", &|h| h.rows = many.clone()).unwrap_err();
}

/// Random alterations of the small block: bytes changed, inserted and dropped, runs copied over
/// others, the end cut. Both receivers answer the same on every one.
#[test]
fn random_alterations_have_one_answer() {
    let b = small_block();
    let rng = &mut Rng(0xa17);
    let (mut ok, mut decode, mut refused) = (0, 0, 0);
    let cases: usize = std::env::var("SLOT_RECEIVE_CASES").map_or(1500, |n| n.parse().unwrap());
    for case in 0..cases {
        let (mut held, mut s) = (b.held.clone(), b.shared.clone());
        for _ in 0..1 + rng.below(2) {
            // Half of the changes in the entries, whose bytes are most of a block's.
            let from = if rng.below(2) == 0 { b.entries.min(s.len() - 1) } else { 0 };
            let i = from + rng.below(s.len() - from);
            match rng.below(9) {
                0..=2 => s[i] ^= 1 << rng.below(8),
                3 => s[i] = [0, 1, 2, 0x7f, 0x80, 0x81, 0xff][rng.below(7)],
                4 => s.insert(i, rng.next() as u8),
                5 => drop(s.remove(i)),
                6 => s.truncate(i + 1),
                7 => {
                    let (len, to) = ([1, 4, 20, 32, 64][rng.below(5)], rng.below(s.len()));
                    let run: Vec<u8> = s[i..(i + len).min(s.len())].to_vec();
                    let end = (to + run.len()).min(s.len());
                    s[to..end].copy_from_slice(&run[..end - to]);
                }
                _ => {
                    let i = rng.below(held.rows.len());
                    held.rows[i] ^= 1 << rng.below(8);
                }
            }
        }
        match answer(&format!("case {case}"), &held, &s) {
            Ok(_) => ok += 1,
            Err(e) if e.starts_with("decode: ") => decode += 1,
            Err(_) => refused += 1,
        }
    }
    println!("{cases} alterations: {ok} received, {decode} do not read, {refused} refused");
    assert!(ok > cases / 50 && decode > cases / 50 && refused > cases / 20, "{ok} {decode} {refused}");
}

/// A span of three small blocks: received, each block from the one before; and refused with a link
/// moved, swapped, left out or altered. Parts whose borders do not lie where their fields end are
/// read joined, as the Lean receiver reads them.
#[test]
fn a_small_span_is_received_and_its_alterations_refused() {
    let rng = &mut Rng(21);
    let (parent, first_last): (Hash, Hash) = (rng.bytes(), rng.bytes());
    let mut last = first_last;
    let mut links: Vec<(Hash, Vec<u8>)> = Vec::new();
    for _ in 0..2 {
        let (bytes, end) = entries(last, &transactions(rng));
        links.push((rng.bytes(), bytes));
        last = end;
    }
    let txs = transactions(rng);
    let tip = block(3, SLOT, links[1].0, last, &txs, 2, &FOUR_FIFTHS);
    let held = Held { parent, parent_last: first_last, ..tip.held.clone() };
    let parts = |links: &[(Hash, Vec<u8>)], tip: &[u8], f: &mut dyn FnMut(&SpanParts<'_>)| {
        let links = links.iter().map(|(bank, entries)| LinkParts { bank, entries, shape: b"", proof: b"" }).collect();
        f(&SpanParts { level: 0, signatures: 0, links, tip, epoch: b"", cert: b"", sigs: vec![], tip_shape: b"", tip_bank: b"", seam: b"", partial: b"" });
    };
    let run = |what: &str, held: &Held, links: &[(Hash, Vec<u8>)], tip: &[u8]| {
        let mut out = None;
        parts(links, tip, &mut |p| out = Some(span(what, held, p)));
        out.unwrap()
    };
    let st = run("the span", &held, &links, &tip.shared).unwrap();
    assert_eq!((st.links.len(), st.items().count()), (2, 33));
    assert_eq!((st.links[0].bank, st.links[1].last), (links[0].0, last));
    assert_eq!(st.links[1].pub_io[..8], st.links[0].pub_io[18..], "a block's parent is the bank hash before it");
    assert_eq!(st.tip, slot("the tip alone", &tip.held, &tip.shared).unwrap());
    assert!(run("the tip as a span of one", &tip.held, &[], &tip.shared).is_ok());

    let refused = |what: &str, held: &Held, links: &[(Hash, Vec<u8>)], tip: &[u8], why: &str| {
        let e = run(what, held, links, tip).expect_err(what);
        assert!(e.contains(why), "{what}: {e}");
    };
    const NO: &str = "receive refuses the span";
    let mut swapped = links.clone();
    swapped.swap(0, 1);
    refused("the links exchanged", &held, &swapped, &tip.shared, NO);
    refused("a link left out", &held, &links[1..], &tip.shared, NO);
    refused("a link twice", &held, &[links[0].clone(), links[0].clone(), links[1].clone()], &tip.shared, NO);
    refused("another parent", &tip.held, &links, &tip.shared, NO);
    refused("the tip's last byte dropped", &held, &links, &tip.shared[..tip.shared.len() - 1], "input ends at byte");
    refused("a byte after the tip", &held, &links, &[&tip.shared[..], &[0]].concat(), "bytes after the tip's entries");
    refused("a short quorum", &held, &links, &{
        let mut s = tip.shared.clone();
        s[47] = 0;
        s
    }, NO);
    let mut altered = links.clone();
    altered[1].1[4 + 44 + 3] ^= 1;
    refused("a link's signature", &held, &altered, &tip.shared, NO);
    altered = links.clone();
    altered[0].1.pop();
    refused("a link's entries cut", &held, &altered, &tip.shared, "");
    altered[0].1.extend([0, 0]);
    refused("a byte after a link's entries", &held, &altered, &tip.shared, "");
    // A claimed bank hash is the bank steps' to check: the words of the steps on both its sides move.
    altered = links.clone();
    altered[0].0[0] ^= 1;
    let moved = run("a link's bank hash", &held, &altered, &tip.shared).unwrap();
    assert!(moved.links[0].pub_io[18] != st.links[0].pub_io[18] && moved.links[1].pub_io[0] != st.links[1].pub_io[0]);
    // The same fields cut elsewhere: the first link's entries end 5 bytes into the next bank hash.
    let mut cut = links.clone();
    let next = [&links[1].0[..], &links[1].1].concat();
    cut[0].1.extend_from_slice(&next[..5]);
    (cut[1].0, cut[1].1) = (next[5..37].try_into().unwrap(), next[37..].to_vec());
    assert_eq!(run("the parts cut elsewhere", &held, &cut, &tip.shared).unwrap(), st);
}

// ---- Mainnet

fn root() -> PathBuf {
    PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").unwrap_or_else(|_| env!("CARGO_MANIFEST_DIR").to_string())).join("../../..")
}

/// Alterations of a mainnet block's shared fields, their entries at `at`.
fn mainnet_alterations(shared: &[u8], at: usize) -> Vec<(&'static str, Vec<u8>)> {
    let n = shared.len();
    let bits = u32::from_le_bytes(shared[40..44].try_into().unwrap()) as usize;
    let first_tx = {
        let mut o = at + 4;
        while shared[o + 40..o + 44] == [0; 4] {
            o += 44;
        }
        o + 44
    };
    let edit = |f: &dyn Fn(&mut Vec<u8>)| {
        let mut s = shared.to_vec();
        f(&mut s);
        s
    };
    vec![
        ("a bit of 2", edit(&|s| s[44] = 2)),
        ("a short quorum", edit(&|s| s[44..44 + bits / 2].fill(0))),
        ("a finalize flag of 2", edit(&|s| s[44 + bits + 96] = 2)),
        ("another BlockId", edit(&|s| s[8] ^= 1)),
        ("a signature's bit", edit(&|s| s[first_tx + 3] ^= 1)),
        ("a transaction of no signature", edit(&|s| s[first_tx + 2] = 0)),
        ("an entry's hash", edit(&|s| s[at + 12] ^= 1)),
        ("the last tick's hash", edit(&|s| s[n - 5] ^= 1)),
        ("a trailing byte", edit(&|s| s.push(0))),
        ("the last byte dropped", edit(&|s| s.truncate(s.len() - 1))),
        ("half the block", edit(&|s| s.truncate(n / 2))),
    ]
}

/// Mainnet slot 482,658,308 from the captures in the repository.
#[test]
fn a_mainnet_block_is_received_and_its_alterations_refused() {
    let capture = Capture { root: root(), slot: 482_658_308, carrier: 482_658_310, bank_dirs: String::new() };
    let ranks = capture.ranks().unwrap();
    let cert = capture.certificate(capture.carrier, ranks).unwrap();
    let held = capture.held(cert.shred_version.into()).unwrap();
    let shared = capture.shared(&cert, |_, _| ()).unwrap();
    let t = std::time::Instant::now();
    let st = rust_slot_receive(&held, &shared).unwrap();
    println!("{} bytes, {} signatures: received in {:.3} ms", shared.len(), st.signatures, t.elapsed().as_secs_f64() * 1e3);
    assert_eq!(slot("the block", &held, &shared).unwrap(), st);
    assert_eq!((st.slot, st.keys.len(), st.payload.clone()), (482_658_308, ranks, cert.payload()));
    for (what, s) in mainnet_alterations(&shared, entries_at(&shared).unwrap()) {
        slot(what, &held, &s).expect_err(what);
    }
    let mut parent = held.clone();
    parent.parent_last[0] ^= 1;
    slot("another last blockhash", &parent, &shared).unwrap_err();
}

/// Mainnet slots 482,658,306 to 308 as one span, each also as a tip's parent chain.
#[test]
#[ignore = "needs SOLANA_SPAN_ROOT holding the captures of slots 482658305..=482658308"]
fn mainnet_span_is_received_and_its_alterations_refused() {
    let root = PathBuf::from(std::env::var("SOLANA_SPAN_ROOT").expect("SOLANA_SPAN_ROOT"));
    let capture = SpanCapture { root, first: 482_658_306, slots: 3, carrier: 482_658_310, bank_dirs: String::new() };
    let cert = capture.certificate(capture.ranks().unwrap()).unwrap();
    let held = capture.held(cert.shred_version.into()).unwrap();
    let tip = capture.tip().shared(&cert, |_, _| ()).unwrap();
    // A link's claimed bank hash is not the receiver's to check: the entries are.
    let links: Vec<(Hash, Vec<u8>)> = (0..2).map(|k| ([k as u8 + 1; 32], capture.entries(482_658_306 + k, |_, _| ()).unwrap())).collect();
    let run = |what: &str, links: &[(Hash, Vec<u8>)], tip: &[u8]| {
        let links = links.iter().map(|(bank, entries)| LinkParts { bank, entries, shape: b"", proof: b"" }).collect();
        let parts = SpanParts { level: 0, signatures: 0, links, tip, epoch: b"", cert: b"", sigs: vec![], tip_shape: b"", tip_bank: b"", seam: b"", partial: b"" };
        let t = std::time::Instant::now();
        let ok = rust_span_receive(&held, &parts).is_ok();
        println!("{what}: {ok} in {:.3} ms", t.elapsed().as_secs_f64() * 1e3);
        span(what, &held, &parts)
    };
    let st = run("the span", &links, &tip).unwrap();
    assert_eq!((st.links.len(), st.tip.slot), (2, 482_658_308));
    for (what, s) in mainnet_alterations(&tip, entries_at(&tip).unwrap()) {
        run(what, &links, &s).expect_err(what);
    }
    let mut swapped = links.clone();
    swapped.swap(0, 1);
    run("the links exchanged", &swapped, &tip).unwrap_err();
    run("the first link left out", &links[1..], &tip).unwrap_err();
    let mut cut = links.clone();
    cut[1].1.pop();
    run("a link's entries cut", &cut, &tip).unwrap_err();
}

/// The bank steps of a stored span receipt (`SOLANA_SPAN_RECEIPT`, `span-receipt prove`'s file for
/// slots 482,658,306 to 308), each verified up to its opening by the Rust receivers and by the
/// compiled Lean ones (`FlatC.verify`, `WordRowsC.receive`, `WiringC.receive`): the same claims,
/// runs and transcript on the proof, the same refusal with an element of any of its messages or a
/// public word changed; and the whole verification, from the circuit's kept key, on each.
#[cfg(feature = "lean-native")]
#[test]
#[ignore = "needs SOLANA_SPAN_RECEIPT and SOLANA_SPAN_ROOT"]
fn stored_bank_steps_have_one_answer() {
    use dsig_binfield::pcs_plan::Destination;
    use dsig_binfield::{BinExt, ChallengeField};
    use dsig_slab::slab_circuit::{
        LoadedSlabCircuit, Receivers, SlabCircuitTransparentProof, transparent_trace, verify_slab_circuit_transparent,
    };
    use panzk_zkvm::solana_slot::{BANK_WORDS, CONTEXT, Everyday80, Level, lean_open_key};

    let bytes = std::fs::read(std::env::var("SOLANA_SPAN_RECEIPT").expect("SOLANA_SPAN_RECEIPT")).unwrap();
    let parts = SpanParts::read(&bytes).unwrap();
    assert_eq!(parts.level, Everyday80::tag());
    let root = PathBuf::from(std::env::var("SOLANA_SPAN_ROOT").expect("SOLANA_SPAN_ROOT"));
    let capture = SpanCapture { root, first: 482_658_306, slots: parts.links.len() + 1, carrier: 482_658_310, bank_dirs: String::new() };
    let cert = capture.certificate(capture.ranks().unwrap()).unwrap();
    let held = capture.held(cert.shred_version.into()).unwrap();
    let st = span("the stored span", &held, &parts).unwrap();
    let steps: Vec<(&[u8], &[u8])> = parts.links.iter().map(|l| (l.shape, l.proof)).chain([(parts.tip_shape, parts.tip_bank)]).collect();
    for (k, ((shape, proof), io)) in steps.iter().zip(st.pub_ios()).enumerate() {
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&lean_open_key(shape, BANK_WORDS).unwrap()).unwrap();
        let proof = SlabCircuitTransparentProof::from_bytes(proof).unwrap();
        let both = |what: &str, io: &[u64], proof: &SlabCircuitTransparentProof| {
            let by = |r| transparent_trace(&circuit, io, CONTEXT, Everyday80::BANK, Destination::Offchain, proof, r);
            let rust = by(Receivers::Rust);
            assert_eq!(rust, by(Receivers::Lean), "block {k}: {what}");
            let whole = verify_slab_circuit_transparent(&circuit, io, CONTEXT, Everyday80::BANK, Destination::Offchain, proof);
            println!("block {k}, {what}: {}", if whole.is_ok() { "accepted" } else { "refused" });
            match rust {
                Ok(_) => whole.is_ok(),
                Err(e) => {
                    assert_eq!(whole, Err(e), "block {k}: {what}");
                    false
                }
            }
        };
        assert!(both("the proof", io, &proof));
        let mut moved = io.to_vec();
        moved[25] ^= 1;
        assert!(!both("the bank hash", &moved, &proof));
        let one = BinExt::ONE;
        assert_eq!(BinExt::WORDS, 5);
        let last = proof.wiring_proof.parts.len() - 1;
        type Edit<'a> = &'a dyn Fn(&mut SlabCircuitTransparentProof);
        let edits: [(&str, Edit<'_>); 9] = [
            ("an outer round", &|p| p.word_proof.outer[7][2] ^= one),
            ("a final", &|p| p.word_proof.finals[1] ^= one),
            ("an inner round", &|p| p.word_proof.inner[9][0] ^= one),
            ("the word segment's value", &|p| p.word_proof.seg_val ^= one),
            ("the first block's share", &|p| p.wiring_proof.parts[0].sum ^= one),
            ("a round of the last block", &|p| p.wiring_proof.parts[last].rounds[3][1] ^= one),
            ("the first block's value", &|p| p.wiring_proof.parts[0].value ^= one),
            ("the last block's value", &|p| p.wiring_proof.parts[last].value ^= one),
            ("two shares together", &|p| [0, last].iter().for_each(|&b| p.wiring_proof.parts[b].sum ^= one)),
        ];
        // Every element on the first block; the others with one edit each of the two receivers.
        for (what, f) in edits.iter().enumerate().filter(|(i, _)| k == 0 || i % 5 == 3).map(|(_, e)| e) {
            let mut p = proof.clone();
            f(&mut p);
            assert!(!both(what, io, &p), "block {k}: {what} accepted");
        }
    }
}
