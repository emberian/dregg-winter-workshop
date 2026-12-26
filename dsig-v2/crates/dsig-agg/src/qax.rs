//! qAx votes (`Solana.QAx`) and a certificate that is one proof of a slot's votes.
//!
//! qAx is the one-time hash-based vote signature of `panzk/lean/Solana/QAx.lean`: per validator
//! and epoch one Merkle tree whose leaves are target-sum Winternitz keys (`v` chains of radix
//! `w = 2^log_w` whose digits sum to `target`) or zero-bit commitments (one secret), every hash a
//! tweakable `th(seed, adrs, x) = H(seed || adrs || x)[..n]` over Keccak-256 or TurboSHAKE256
//! ([`Hash`]). [`verify`] is `Solana.QAx.verify` and [`KeyPair::sign`] is `Solana.QAx.sign`, byte
//! for byte: `tests/qax_vectors.rs` runs both over the signatures and verdicts the Lean emitter
//! `qax-vectors-emit` writes (`scripts/emit-all panzk/qax-vectors`).
//!
//! # The certificate ([`prove_certificate`] / [`verify_certificate`])
//!
//! The statement ([`CertStatement`]) is `(slot, kind, payload, bitmap, roster commitment)` and
//! the threshold `num / den` (Votor's fifths: `4 / 5` for fast finalisation, `3 / 5` otherwise).
//! The roster ([`Roster`]) is the epoch's table in rank order: each voter's qAx key
//! `seed || root` and stake. The verifier reads the roster, checks it against the commitment,
//! and checks the threshold as `Solana.Consensus.signed` states it
//! (`num * total <= den * signed`, `total > 0`, the bitmap no longer than the table) from the
//! public stakes. The proof shows that every voter with a set bit has a signature [`verify`]
//! accepts on `message(kind, slot, payload)` under its key: the prover traces all their
//! permutations, commits the `Input || Output` table, proves the pairs with the batched
//! `Keccak-GKR` (24 rounds for Keccak-256 votes, 12 for TurboSHAKE256 ones), and proves with the [`crate::wiring`] sumcheck that the permutations
//! are wired as those verifications ([`calls::append`]). A full vote carries a public 32-byte
//! hint, its message digest, which fixes every chain's start; a zero-bit vote carries none (its
//! leaf index, like every address, follows from the slot and kind).
//!
//! The verifier's work is linear in the signers (it lays out their call graph). The proof is not
//! zero knowledge: the hints reveal each full vote's digest. The stake tally is the verifier's,
//! over the public roster, not a statement inside the proof.

use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTarget, BinTranscript, Destination};
use dsig_field::keccak::{RATE, State, hash_leaf, keccak_f, keccak_p12, keccak256};
use dsig_keccak_gkr::{BatchCommitProof, Variant, prove_committed_with, verify_committed_with};

use crate::sphincs::hash::KeccakTrace;
use crate::symphony_tick::TickError;
use crate::wiring::{self, Call, Seg, WiringProof};

/// The sponge every hash of a parameter set calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Hash {
    /// Keccak-256 (FIPS 202's Keccak, Solana's `sol_keccak256`): `Keccak-f[1600]`, pad `0x01`.
    Keccak256,
    /// TurboSHAKE256 at domain byte `0x51`, 32 bytes out: `Keccak-p[1600, 12]`.
    TurboShake256,
}

impl Hash {
    fn pad(self) -> u8 {
        match self {
            Hash::Keccak256 => 0x01,
            Hash::TurboShake256 => 0x51,
        }
    }

    fn permute(self, s: &mut State) {
        match self {
            Hash::Keccak256 => keccak_f(s),
            Hash::TurboShake256 => keccak_p12(s),
        }
    }

    /// One sponge call on the concatenation of `parts` (rate 136), 32 bytes out, every
    /// permutation input state recorded in `t`.
    pub fn eval(self, parts: &[&[u8]], t: &mut impl KeccakTrace) -> [u8; 32] {
        let mut s: State = [0; 25];
        let mut pos = 0;
        let xor = |s: &mut State, i: usize, b: u8| s[i / 8] ^= u64::from(b) << (8 * (i % 8));
        for p in parts {
            for &b in *p {
                xor(&mut s, pos, b);
                pos += 1;
                if pos == RATE {
                    t.record(&s);
                    self.permute(&mut s);
                    pos = 0;
                }
            }
        }
        xor(&mut s, pos, self.pad());
        xor(&mut s, RATE - 1, 0x80);
        t.record(&s);
        self.permute(&mut s);
        core::array::from_fn(|k| (s[k / 8] >> (8 * (k % 8))) as u8)
    }
}

/// A qAx parameter set (`Solana.QAx.Params`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Params {
    pub hash: Hash,
    /// Bytes per chain value, tree node and seed.
    pub n: usize,
    pub log_w: u32,
    /// Chains of a full vote.
    pub v: usize,
    /// Digit sum of every accepted digest.
    pub target: usize,
    pub height: usize,
    pub epoch_slots: u64,
    pub keys_per_slot: u64,
}

impl Params {
    pub const fn w(&self) -> usize {
        1 << self.log_w
    }

    /// Chain steps every accepted full vote completes (`verifySteps`).
    pub const fn verify_steps(&self) -> usize {
        self.v * (self.w() - 1) - self.target
    }

    /// Bytes of a full vote's signature with its path (`pathBytes`).
    pub const fn full_sig_bytes(&self) -> usize {
        8 + (self.v + self.height) * self.n
    }

    /// Bytes of a zero-bit vote's signature with its path.
    pub const fn zero_bit_sig_bytes(&self) -> usize {
        8 + (1 + self.height) * self.n
    }

    /// Sponge calls (= permutations) of one full vote's verification on a message of
    /// `msg_len` bytes (`callsFull`).
    pub const fn calls_full(&self, msg_len: usize) -> usize {
        blocks(1 + 2 * self.n + 4 + msg_len) + self.verify_steps() + blocks(self.n + 16 + self.v * self.n) + self.height
    }

    /// Sponge calls of one zero-bit vote's verification (`callsZeroBit`).
    pub const fn calls_zero_bit(&self) -> usize {
        1 + self.height
    }

    /// The leaf a vote of `kind` at `slot` uses (`leafOf`).
    pub fn leaf_of(&self, slot: u64, kind: u64) -> u128 {
        let s = if self.epoch_slots == 0 { u128::from(slot) } else { u128::from(slot % self.epoch_slots) };
        s * u128::from(self.keys_per_slot) + u128::from(kind)
    }
}

const fn blocks(len: usize) -> usize {
    len / RATE + 1
}

/// `Solana.QAx.tiny`: 16-byte values, `w = 4`, 8 chains, target 12, 4 leaves.
pub const fn tiny() -> Params {
    Params { hash: Hash::Keccak256, n: 16, log_w: 2, v: 8, target: 12, height: 2, epoch_slots: 2, keys_per_slot: 2 }
}

/// `Solana.QAx.ax192`: Ax's shape (24-byte values, `w = 32`, 39 chains, target 781, height 18,
/// 18,000 slots of 13 keys).
pub const fn ax192(hash: Hash) -> Params {
    Params { hash, n: 24, log_w: 5, v: 39, target: 781, height: 18, epoch_slots: 18000, keys_per_slot: 13 }
}

/// `Solana.QAx.q160`: `w = 16`, 40 chains, target 406 (a 160-bit digest).
pub const fn q160(hash: Hash) -> Params {
    Params { hash, n: 24, log_w: 4, v: 40, target: 406, height: 18, epoch_slots: 18000, keys_per_slot: 13 }
}

/// `Solana.QAx.q128`: 16-byte values, `w = 4`, 64 chains, target 131 (a 128-bit digest, the
/// level of the `Common128` proof tier; 88 calls a full vote).
pub const fn q128(hash: Hash) -> Params {
    Params { hash, n: 16, log_w: 2, v: 64, target: 131, height: 18, epoch_slots: 18000, keys_per_slot: 13 }
}

/// A notarisation message: kind, slot, 32-byte block hash.
pub const NOTAR_MSG_LEN: usize = 41;

const _: () = assert!(ax192(Hash::Keccak256).verify_steps() == 428 && ax192(Hash::Keccak256).calls_full(NOTAR_MSG_LEN) == 455);
const _: () = assert!(q160(Hash::Keccak256).calls_full(NOTAR_MSG_LEN) == 221 && ax192(Hash::Keccak256).calls_zero_bit() == 19);
const _: () = assert!(q128(Hash::Keccak256).verify_steps() == 61 && q128(Hash::Keccak256).calls_full(NOTAR_MSG_LEN) == 88);

/// Which kinds sign no payload (`Solana.QAx.Kinds`): bit `k` set when kind `k` is zero-bit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Kinds {
    pub zero_bit: u64,
}

impl Kinds {
    pub fn is_zero_bit(&self, kind: u64) -> bool {
        kind < 64 && (self.zero_bit >> kind) & 1 == 1
    }
}

/// `Solana.QAx.tinyKinds`: kind 1 is zero-bit.
pub const TINY_KINDS: Kinds = Kinds { zero_bit: 2 };

fn le32(x: u128) -> [u8; 4] {
    (x as u32).to_le_bytes()
}

/// A 16-byte address: role, three zero bytes, three little-endian 32-bit fields (`adrs`).
pub fn adrs(role: u8, a: u128, b: u128, c: u128) -> [u8; 16] {
    let mut out = [0; 16];
    out[0] = role;
    out[4..8].copy_from_slice(&le32(a));
    out[8..12].copy_from_slice(&le32(b));
    out[12..16].copy_from_slice(&le32(c));
    out
}

const ROLE_SECRET: u8 = 0;
const ROLE_CHAIN: u8 = 1;
const ROLE_LEAF: u8 = 2;
const ROLE_NODE: u8 = 3;
const ROLE_ZERO: u8 = 4;
const DIGEST_TAG: u8 = 0x44;

/// The tweakable hash `H(seed || adrs || x)[..n]` (`th`).
pub fn th(p: &Params, seed: &[u8], adr: &[u8; 16], x: &[u8], t: &mut impl KeccakTrace) -> Vec<u8> {
    p.hash.eval(&[seed, adr, x], t)[..p.n].to_vec()
}

/// A vote message: kind, little-endian slot, payload (`message`).
pub fn message(kind: u8, slot: u64, payload: &[u8]) -> Vec<u8> {
    [&[kind][..], &slot.to_le_bytes(), payload].concat()
}

/// The digest a full vote's digits come from (`digest`).
pub fn digest(p: &Params, seed: &[u8], root: &[u8], msg: &[u8], counter: u32, t: &mut impl KeccakTrace) -> [u8; 32] {
    p.hash.eval(&[&[DIGEST_TAG], seed, root, &counter.to_le_bytes(), msg], t)
}

/// Digit `j < v` of a digest read as a little-endian number, base `w` (`digits`).
pub fn digits(p: &Params, d: &[u8; 32]) -> Vec<usize> {
    digit_iter(p, d).collect()
}

fn digit_iter<'a>(p: &'a Params, d: &'a [u8; 32]) -> impl Iterator<Item = usize> + 'a {
    (0..p.v).map(move |j| {
        let bit = j * p.log_w as usize;
        (0..p.log_w as usize).filter(|&k| bit + k < 256 && (d[(bit + k) / 8] >> ((bit + k) % 8)) & 1 == 1).map(|k| 1 << k).sum()
    })
}

/// Chain `j` of `leaf` from position `pos` for `k` steps (`chain`).
fn chain(p: &Params, seed: &[u8], leaf: u128, j: usize, pos: usize, k: usize, x: &mut [u8], t: &mut impl KeccakTrace) {
    for i in pos..pos + k {
        let a = adrs(ROLE_CHAIN, leaf, j as u128, i as u128);
        let next = p.hash.eval(&[seed, &a, x], t);
        x.copy_from_slice(&next[..p.n]);
    }
}

/// The root a leaf value and its path reach (`climb` from level 0).
fn climb<'a>(p: &Params, seed: &[u8], leaf: u128, node: Vec<u8>, path: impl Iterator<Item = &'a [u8]>, t: &mut impl KeccakTrace) -> Vec<u8> {
    let (mut idx, mut node) = (leaf, node);
    for (lvl, sib) in path.enumerate() {
        let a = adrs(ROLE_NODE, lvl as u128, idx / 2, 0);
        let (left, right) = if idx % 2 == 0 { (node.as_slice(), sib) } else { (sib, node.as_slice()) };
        let next = p.hash.eval(&[seed, &a, left, right], t);
        node.copy_from_slice(&next[..p.n]);
        idx /= 2;
    }
    node
}

fn read_le(b: &[u8]) -> u128 {
    b.iter().rev().fold(0u128, |a, &x| a << 8 | u128::from(x))
}

/// The receiver's check of one vote, hashing in the order the certificate's calls are laid out
/// (the digest, each chain's steps in chain order, the leaf, the path upwards) and recording
/// every permutation input in `t`. On acceptance, the full vote's message digest (`None` for a
/// zero-bit vote).
fn verify_opened(p: &Params, ks: &Kinds, msg: &[u8], key: &[u8], sig: &[u8], t: &mut impl KeccakTrace) -> Option<Hint> {
    let n = p.n;
    if key.len() != 2 * n || msg.len() < 9 || sig.len() < 8 {
        return None;
    }
    let (seed, root) = key.split_at(n);
    let kind = u64::from(msg[0]);
    let slot = read_le(&msg[1..9]) as u64;
    let leaf = read_le(&sig[..4]);
    let counter = read_le(&sig[4..8]) as u32;
    let body = &sig[8..];
    if kind >= p.keys_per_slot || leaf != p.leaf_of(slot, kind) || (p.height < 128 && leaf >> p.height != 0) {
        return None;
    }
    if ks.is_zero_bit(kind) {
        if msg.len() != 9 || counter != 0 || sig.len() != p.zero_bit_sig_bytes() {
            return None;
        }
        let path = body[n..].chunks_exact(n);
        let node = th(p, seed, &adrs(ROLE_ZERO, leaf, 0, 0), &body[..n], t);
        (climb(p, seed, leaf, node, path, t) == root).then_some(None)
    } else {
        if sig.len() != p.full_sig_bytes() {
            return None;
        }
        let d = digest(p, seed, root, msg, counter, t);
        let ds = digits(p, &d);
        if ds.iter().sum::<usize>() != p.target {
            return None;
        }
        let mut ends = Vec::with_capacity(p.v * n);
        for (j, (&x, val)) in ds.iter().zip(body.chunks_exact(n)).enumerate() {
            ends.extend_from_slice(val);
            chain(p, seed, leaf, j, x, p.w() - 1 - x, &mut ends[j * n..], t);
        }
        let node = th(p, seed, &adrs(ROLE_LEAF, leaf, 0, 0), &ends, t);
        let path = body[p.v * n..].chunks_exact(n);
        (climb(p, seed, leaf, node, path, t) == root).then_some(Some(d))
    }
}

/// `Solana.QAx.verify`: the receiver's check of one vote under the epoch key `seed || root`. A
/// full vote's signature is `leaf, counter, v chain values, height path nodes`; a zero-bit
/// vote's is `leaf, 0, secret, path`.
pub fn verify(p: &Params, ks: &Kinds, msg: &[u8], key: &[u8], sig: &[u8]) -> bool {
    verify_opened(p, ks, msg, key, sig, &mut ()).is_some()
}

/// The hint a certificate carries for a vote [`verify`] accepts: its message digest for a full
/// vote, nothing for a zero-bit one (`None` if the vote does not verify).
pub fn hint_of(p: &Params, ks: &Kinds, msg: &[u8], key: &[u8], sig: &[u8]) -> Option<Hint> {
    verify_opened(p, ks, msg, key, sig, &mut ())
}

/// [`verify`], recording the input state of every permutation into `t`.
pub fn verify_traced(p: &Params, ks: &Kinds, msg: &[u8], key: &[u8], sig: &[u8], t: &mut impl KeccakTrace) -> bool {
    verify_opened(p, ks, msg, key, sig, t).is_some()
}

/// A validator's epoch secret and public seed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyPair {
    pub params: Params,
    pub kinds: Kinds,
    pub sk: Vec<u8>,
    pub seed: Vec<u8>,
}

impl KeyPair {
    /// The first `n` bytes are chain `j`'s start value of `leaf` (`secretOf`).
    fn secret(&self, leaf: u128, j: usize) -> [u8; 32] {
        self.params.hash.eval(&[&self.sk, &adrs(ROLE_SECRET, leaf, j as u128, 0)], &mut ())
    }

    fn append_chain(&self, out: &mut Vec<u8>, leaf: u128, j: usize, steps: usize) {
        let p = &self.params;
        let mut start = self.secret(leaf, j);
        let x = &mut start[..p.n];
        chain(p, &self.seed, leaf, j, 0, steps, x, &mut ());
        out.extend_from_slice(x);
    }

    /// The value of `leaf` in the tree: a full one-time key or a zero-bit commitment
    /// (`leafValue`).
    pub fn leaf_value(&self, leaf: u128) -> Vec<u8> {
        let p = &self.params;
        let kps = u128::from(p.keys_per_slot);
        let kind = if kps == 0 { leaf } else { leaf % kps };
        if kind < 64 && self.kinds.is_zero_bit(kind as u64) {
            th(p, &self.seed, &adrs(ROLE_ZERO, leaf, 0, 0), &self.secret(leaf, 0)[..p.n], &mut ())
        } else {
            let mut ends = Vec::with_capacity(p.v * p.n);
            for j in 0..p.v {
                self.append_chain(&mut ends, leaf, j, p.w() - 1);
            }
            th(p, &self.seed, &adrs(ROLE_LEAF, leaf, 0, 0), &ends, &mut ())
        }
    }

    /// Every level of the whole tree, leaves first (`tree`): `2^height` leaf values, so only for
    /// small heights.
    pub fn tree(&self) -> Vec<Vec<Vec<u8>>> {
        let p = &self.params;
        let mut levels = vec![(0..1u128 << p.height).map(|l| self.leaf_value(l)).collect::<Vec<_>>()];
        for lvl in 0..p.height {
            let below = &levels[lvl];
            let parents = below
                .chunks_exact(2)
                .enumerate()
                .map(|(i, ab)| {
                    let a = adrs(ROLE_NODE, lvl as u128, i as u128, 0);
                    p.hash.eval(&[&self.seed, &a, &ab[0], &ab[1]], &mut ())[..p.n].to_vec()
                })
                .collect();
            levels.push(parents);
        }
        levels
    }

    /// The epoch key `seed || root` of the whole tree, and the tree (`rootOf`).
    pub fn key_and_tree(&self) -> (Vec<u8>, Vec<Vec<Vec<u8>>>) {
        let tree = self.tree();
        ([&self.seed[..], &tree[self.params.height][0]].concat(), tree)
    }

    /// The siblings of `leaf` in `tree`, bottom up (`pathOf`).
    pub fn path_of(tree: &[Vec<Vec<u8>>], leaf: u128) -> Vec<Vec<u8>> {
        (0..tree.len() - 1).map(|i| tree[i][((leaf >> i) ^ 1) as usize].clone()).collect()
    }

    /// The epoch key of a tree whose leaf `leaf` is this key pair's and whose path is `path`:
    /// the root `leaf_value(leaf)` climbs to.
    pub fn key_with_path(&self, leaf: u128, path: &[Vec<u8>]) -> Vec<u8> {
        let root = climb(&self.params, &self.seed, leaf, self.leaf_value(leaf), path.iter().map(Vec::as_slice), &mut ());
        [&self.seed[..], &root].concat()
    }

    /// The first counter below `bound` whose digest has the target digit sum (`grind`).
    pub fn grind(&self, root: &[u8], msg: &[u8], bound: u64) -> Option<u32> {
        self.grind_digest(root, msg, bound).map(|(c, _)| c)
    }

    fn grind_digest(&self, root: &[u8], msg: &[u8], bound: u64) -> Option<(u32, [u8; 32])> {
        let p = &self.params;
        (0..bound.min(1 << 32)).map(|c| c as u32).find_map(|c| {
            let d = digest(p, &self.seed, root, msg, c, &mut ());
            (digit_iter(p, &d).try_fold(p.target, usize::checked_sub) == Some(0)).then_some((c, d))
        })
    }

    /// The signature of a vote of `kind` at `slot` on `payload`, authenticated by `path` under
    /// the key whose root is `root`, if grinding below `bound` finds a counter.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_with_path(&self, root: &[u8], path: &[Vec<u8>], kind: u8, slot: u64, payload: &[u8], bound: u64) -> Option<Vec<u8>> {
        let p = &self.params;
        let leaf = p.leaf_of(slot, u64::from(kind));
        let path = path.concat();
        if self.kinds.is_zero_bit(u64::from(kind)) {
            return Some([&le32(leaf)[..], &le32(0), &self.secret(leaf, 0)[..p.n], &path].concat());
        }
        let msg = message(kind, slot, payload);
        let (c, d) = self.grind_digest(root, &msg, bound)?;
        let mut sig = Vec::with_capacity(p.full_sig_bytes());
        sig.extend_from_slice(&le32(leaf));
        sig.extend_from_slice(&c.to_le_bytes());
        for (j, steps) in digit_iter(p, &d).enumerate() {
            self.append_chain(&mut sig, leaf, j, steps);
        }
        sig.extend_from_slice(&path);
        Some(sig)
    }

    /// `Solana.QAx.sign`: the signature under the whole tree's key.
    pub fn sign(&self, kind: u8, slot: u64, payload: &[u8], bound: u64) -> Option<Vec<u8>> {
        let (key, tree) = self.key_and_tree();
        let path = Self::path_of(&tree, self.params.leaf_of(slot, u64::from(kind)));
        self.sign_with_path(&key[self.params.n..], &path, kind, slot, payload, bound)
    }
}

pub mod calls {
    //! One qAx verification as [`Call`]s, in the order [`super::verify_traced`] hashes.

    use super::*;

    fn prefix(seed: &[u8], adr: [u8; 16]) -> Seg {
        Seg::Const([seed, &adr].concat())
    }

    /// Append the calls of one verification of `msg` under `key`, laid out by the vote's
    /// message digest `hint` (`None` for a zero-bit kind). `None` if the message or hint
    /// cannot describe an accepted vote (a kind out of range, a hint whose digits miss the
    /// target, a hint on a zero-bit kind or none on a full one); `calls` is then unchanged.
    ///
    /// This is `Solana.QAxCert.qaxCalls` (`panzk/lean/Solana/QAxCert.lean`), whose
    /// `qaxCalls_sound` proves that calls laid out this way, holding under the sponge, give a
    /// signature `verify` accepts; `tests/qax_vectors.rs` compares the two layouts' encodings.
    pub fn append(calls: &mut Vec<Call>, p: &Params, ks: &Kinds, msg: &[u8], key: &[u8], hint: Option<&[u8; 32]>) -> Option<()> {
        let at = calls.len();
        append_at(calls, at, p, ks, msg, key, hint)
    }

    /// [`append`] for calls that will sit at index `at` of the full list (their digest
    /// references are offset by `at - calls.len()`): one vote's calls laid out on their own.
    pub fn append_at(calls: &mut Vec<Call>, at: usize, p: &Params, ks: &Kinds, msg: &[u8], key: &[u8], hint: Option<&[u8; 32]>) -> Option<()> {
        let n = p.n;
        if key.len() != 2 * n || msg.len() < 9 || n % 8 != 0 || n > wiring::DIGEST_BYTES {
            return None;
        }
        let (seed, root) = key.split_at(n);
        let kind = u64::from(msg[0]);
        let slot = read_le(&msg[1..9]) as u64;
        let leaf = p.leaf_of(slot, kind);
        if kind >= p.keys_per_slot || (p.height < 128 && leaf >> p.height != 0) || leaf >> 32 != 0 {
            return None;
        }
        let start = calls.len();
        // The index in the full list of the last call pushed.
        let last = |calls: &Vec<Call>| at + calls.len() - start - 1;
        let node = match (ks.is_zero_bit(kind), hint) {
            (true, None) if msg.len() == 9 => {
                calls.push(Call { data: vec![prefix(seed, adrs(ROLE_ZERO, leaf, 0, 0)), Seg::Free(n)], expect: None });
                last(calls)
            }
            (false, Some(d)) => {
                let ds = digits(p, d);
                if ds.iter().sum::<usize>() != p.target {
                    return None;
                }
                calls.push(Call {
                    data: vec![Seg::Const([&[DIGEST_TAG][..], seed, root].concat()), Seg::Free(4), Seg::Const(msg.to_vec())],
                    expect: Some(d.to_vec()),
                });
                let mut ends = Vec::with_capacity(p.v);
                for (j, &x) in ds.iter().enumerate() {
                    let mut prev: Option<usize> = None;
                    for pos in x..p.w() - 1 {
                        let value = prev.map_or(Seg::Free(n), |c| Seg::Digest(c, n));
                        calls.push(Call { data: vec![prefix(seed, adrs(ROLE_CHAIN, leaf, j as u128, pos as u128)), value], expect: None });
                        prev = Some(last(calls));
                    }
                    ends.push(prev);
                }
                let mut data = vec![prefix(seed, adrs(ROLE_LEAF, leaf, 0, 0))];
                data.extend(ends.iter().map(|e| e.map_or(Seg::Free(n), |c| Seg::Digest(c, n))));
                calls.push(Call { data, expect: None });
                last(calls)
            }
            _ => return None,
        };
        let (mut idx, mut cur) = (leaf, node);
        for lvl in 0..p.height {
            let children = if idx % 2 == 0 { [Seg::Digest(cur, n), Seg::Free(n)] } else { [Seg::Free(n), Seg::Digest(cur, n)] };
            let mut data = vec![prefix(seed, adrs(ROLE_NODE, lvl as u128, idx / 2, 0))];
            data.extend(children);
            calls.push(Call { data, expect: None });
            cur = last(calls);
            idx /= 2;
        }
        calls[start + (cur - at)].expect = Some(root.to_vec());
        debug_assert!(calls.len() > start);
        Some(())
    }
}

/// The epoch's voters in rank order: each one's qAx key `seed || root` and stake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Roster {
    pub keys: Vec<Vec<u8>>,
    pub stakes: Vec<u64>,
}

const ROSTER_TAG: &[u8] = b"dsig-agg/qax-roster/v1";

impl Roster {
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// `keccak256(tag || LE64 count || (LE64 key length || key || LE64 stake)*)`.
    pub fn commitment(&self) -> [u8; 32] {
        let mut b = Vec::with_capacity(ROSTER_TAG.len() + 8 + self.keys.len() * 72);
        b.extend_from_slice(ROSTER_TAG);
        b.extend_from_slice(&(self.keys.len() as u64).to_le_bytes());
        for (k, s) in self.keys.iter().zip(&self.stakes) {
            b.extend_from_slice(&(k.len() as u64).to_le_bytes());
            b.extend_from_slice(k);
            b.extend_from_slice(&s.to_le_bytes());
        }
        keccak256(&b)
    }

    /// The summed stake of the voters whose bit is set, and of all voters.
    pub fn tally(&self, bits: &[bool]) -> (u128, u128) {
        let signed = self.stakes.iter().zip(bits).filter(|&(_, &b)| b).map(|(&s, _)| u128::from(s)).sum();
        (signed, self.stakes.iter().map(|&s| u128::from(s)).sum())
    }
}

/// What a certificate proves: the voters of `bits` (by rank in the roster committed by
/// `roster`) voted `message(kind, slot, payload)` and hold at least `num / den` of the stake.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertStatement {
    pub params: Params,
    pub kinds: Kinds,
    pub slot: u64,
    pub kind: u8,
    /// The block hash, empty for a zero-bit kind.
    pub payload: Vec<u8>,
    pub bits: Vec<bool>,
    pub roster: [u8; 32],
    pub num: u64,
    pub den: u64,
}

/// One per voter with a set bit, in rank order: the message digest of a full vote.
pub type Hint = Option<[u8; 32]>;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertError {
    /// The roster does not match the statement's commitment, or its keys and stakes differ in
    /// number.
    Roster,
    /// The bitmap is longer than the roster, or names nobody.
    Bitmap,
    /// The included stake is below `num / den` of the roster's (or the roster holds none).
    Threshold { signed: u128, total: u128 },
    /// The signatures or hints do not match the included voters in number.
    Shape,
    /// The signature of the included voter of rank `rank` does not verify.
    InvalidSignature { rank: usize },
    /// The hint of the included voter of rank `rank` cannot lay out an accepted vote.
    Hint { rank: usize },
    Proof(TickError),
}

impl From<TickError> for CertError {
    fn from(e: TickError) -> Self {
        CertError::Proof(e)
    }
}

const PROTOCOL: &[u8] = b"dsig-agg/qax-certificate/v1";

impl CertStatement {
    pub fn message(&self) -> Vec<u8> {
        message(self.kind, self.slot, &self.payload)
    }

    fn encode(&self) -> Vec<u8> {
        let p = &self.params;
        let mut b = Vec::new();
        b.push(match p.hash {
            Hash::Keccak256 => 0,
            Hash::TurboShake256 => 1,
        });
        for x in [p.n as u64, u64::from(p.log_w), p.v as u64, p.target as u64, p.height as u64, p.epoch_slots, p.keys_per_slot, self.kinds.zero_bit, self.num, self.den] {
            b.extend_from_slice(&x.to_le_bytes());
        }
        b.extend_from_slice(&self.roster);
        let msg = self.message();
        b.extend_from_slice(&(msg.len() as u64).to_le_bytes());
        b.extend_from_slice(&msg);
        b.extend_from_slice(&(self.bits.len() as u64).to_le_bytes());
        b.extend(self.bits.iter().map(|&x| u8::from(x)));
        b
    }

    /// Canonical binary wire encoding of [`CertStatement`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let p = &self.params;
        let bit_bytes = self.bits.len().div_ceil(8);
        let mut out = Vec::with_capacity(8 + 1 + 5 * 4 + 6 * 8 + 1 + 4 + self.payload.len() + 4 + bit_bytes + 32);
        out.extend_from_slice(b"QAXSTMT1");
        out.push(match p.hash {
            Hash::Keccak256 => 0,
            Hash::TurboShake256 => 1,
        });
        for x in [p.n as u32, p.log_w, p.v as u32, p.target as u32, p.height as u32] {
            out.extend_from_slice(&x.to_le_bytes());
        }
        for x in [p.epoch_slots, p.keys_per_slot, self.kinds.zero_bit, self.slot] {
            out.extend_from_slice(&x.to_le_bytes());
        }
        out.push(self.kind);
        out.extend_from_slice(&(self.payload.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.payload);
        out.extend_from_slice(&(self.bits.len() as u32).to_le_bytes());
        let start = out.len();
        out.resize(start + bit_bytes, 0);
        for (i, &b) in self.bits.iter().enumerate() {
            if b {
                out[start + i / 8] |= 1u8 << (i % 8);
            }
        }
        out.extend_from_slice(&self.roster);
        out.extend_from_slice(&self.num.to_le_bytes());
        out.extend_from_slice(&self.den.to_le_bytes());
        out
    }

    /// Decode [`CertStatement::to_bytes`], rejecting trailing bytes or non-zero padding bits.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes.strip_prefix(b"QAXSTMT1")?;
        fn take<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = rest.split_at_checked(n)?;
            *rest = tail;
            Some(head)
        }
        fn read_u32(rest: &mut &[u8]) -> Option<u32> {
            Some(u32::from_le_bytes(take(rest, 4)?.try_into().unwrap()))
        }
        fn read_u64(rest: &mut &[u8]) -> Option<u64> {
            Some(u64::from_le_bytes(take(rest, 8)?.try_into().unwrap()))
        }
        let hash = match take(&mut rest, 1)?[0] {
            0 => Hash::Keccak256,
            1 => Hash::TurboShake256,
            _ => return None,
        };
        let n = read_u32(&mut rest)? as usize;
        let log_w = read_u32(&mut rest)?;
        let v = read_u32(&mut rest)? as usize;
        let target = read_u32(&mut rest)? as usize;
        let height = read_u32(&mut rest)? as usize;
        let epoch_slots = read_u64(&mut rest)?;
        let keys_per_slot = read_u64(&mut rest)?;
        let zero_bit = read_u64(&mut rest)?;
        let slot = read_u64(&mut rest)?;
        let kind = take(&mut rest, 1)?[0];
        let payload_len = read_u32(&mut rest)? as usize;
        let payload = take(&mut rest, payload_len)?.to_vec();
        let bit_len = read_u32(&mut rest)? as usize;
        if bit_len > 65_536 {
            return None;
        }
        let packed = take(&mut rest, bit_len.div_ceil(8))?;
        let extra = bit_len % 8;
        if extra != 0 && (packed[packed.len() - 1] >> extra) != 0 {
            return None;
        }
        let bits = (0..bit_len).map(|i| (packed[i / 8] >> (i % 8)) & 1 == 1).collect();
        let roster: [u8; 32] = take(&mut rest, 32)?.try_into().unwrap();
        let num = read_u64(&mut rest)?;
        let den = read_u64(&mut rest)?;
        if !rest.is_empty() {
            return None;
        }
        Some(CertStatement {
            params: Params { hash, n, log_w, v, target, height, epoch_slots, keys_per_slot },
            kinds: Kinds { zero_bit },
            slot,
            kind,
            payload,
            bits,
            roster,
            num,
            den,
        })
    }

    /// The ranks of the included voters.
    pub fn signers(&self) -> Vec<usize> {
        self.bits.iter().enumerate().filter(|&(_, &b)| b).map(|(i, _)| i).collect()
    }

    /// The receiver's checks on the public data: the roster against its commitment, the bitmap
    /// against the roster, and Votor's threshold (`Solana.Consensus.signed`:
    /// `bits.length <= ranks.length`, `0 < total`, `num * total <= den * signed`).
    pub fn check(&self, roster: &Roster) -> Result<(), CertError> {
        if roster.keys.len() != roster.stakes.len() || roster.commitment() != self.roster {
            return Err(CertError::Roster);
        }
        if self.bits.len() > roster.len() || !self.bits.contains(&true) {
            return Err(CertError::Bitmap);
        }
        let (signed, total) = roster.tally(&self.bits);
        // Compare exact 192-bit products as (high 128 bits, low 64 bits).
        let scaled = |stake: u128, factor: u64| {
            let factor = u128::from(factor);
            let low = u128::from(stake as u64) * factor;
            let high = (stake >> 64) * factor + (low >> 64);
            (high, low as u64)
        };
        if total == 0 || scaled(total, self.num) > scaled(signed, self.den) {
            return Err(CertError::Threshold { signed, total });
        }
        Ok(())
    }

    /// The statement's digest: parameters, kinds, threshold, roster commitment, message and
    /// bitmap.
    pub fn digest(&self) -> dsig_field::keccak::Digest {
        hash_leaf(&self.encode())
    }

    /// The transcript every proof of this statement starts from: it binds the statement and the
    /// hints, which determine the wired calls ([`Self::calls`]).
    pub fn transcript(&self, hints: &[Hint]) -> BinTranscript {
        let mut t = BinTranscript::new(PROTOCOL);
        t.absorb_app_digest(b"statement", &self.digest());
        let mut hb = Vec::with_capacity(33 * hints.len());
        for h in hints {
            match h {
                Some(d) => {
                    hb.push(1);
                    hb.extend_from_slice(d);
                }
                None => hb.push(0),
            }
        }
        t.absorb_count(b"hints", hints.len());
        t.absorb_app_digest(b"hints", &hash_leaf(&hb));
        t
    }

    /// The wired calls of every included voter's verification under `hints`, in rank order.
    pub fn calls(&self, roster: &Roster, hints: &[Hint]) -> Result<Vec<Call>, CertError> {
        let signers = self.signers();
        if hints.len() != signers.len() {
            return Err(CertError::Shape);
        }
        let msg = self.message();
        let p = &self.params;
        let per = if self.kinds.is_zero_bit(u64::from(self.kind)) {
            1 + p.height
        } else {
            2 + p.verify_steps() + p.height
        };
        // Every accepted vote of one kind has `per` calls (`steps_eq_verifySteps`): lay the votes
        // out in parallel at their indices, then check the count.
        let votes = dsig_field::par::map_range(signers.len(), 8, |i| -> Result<Vec<Call>, CertError> {
            let rank = signers[i];
            let mut one = Vec::with_capacity(per);
            calls::append_at(&mut one, i * per, p, &self.kinds, &msg, &roster.keys[rank], hints[i].as_ref()).ok_or(CertError::Hint { rank })?;
            if one.len() != per {
                return Err(CertError::Hint { rank });
            }
            Ok(one)
        });
        let mut calls = Vec::with_capacity(signers.len() * per);
        for v in votes {
            calls.extend(v?);
        }
        Ok(calls)
    }
}

/// One proof that the included voters of a statement voted.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CertificateProof {
    /// One per included voter, in rank order.
    pub hints: Vec<Hint>,
    /// The committed `Keccak-GKR`, whose `BinPcs` opening also carries the wiring claim.
    pub batch: BatchCommitProof,
    pub wiring: WiringProof,
}

/// Byte sizes of the parts of a [`CertificateProof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofBytes {
    pub hints: usize,
    pub gkr: usize,
    pub pcs: usize,
    pub wiring: usize,
}

impl ProofBytes {
    pub fn total(&self) -> usize {
        self.hints + self.gkr + self.pcs + self.wiring
    }
}

impl CertificateProof {
    pub fn bytes(&self) -> ProofBytes {
        let batch = self.batch.to_bytes().len();
        let gkr = self.batch.gkr_size_bytes();
        let hints = self.hints.iter().map(|h| h.map_or(0, |d| d.len())).sum();
        ProofBytes { hints, gkr, pcs: batch - gkr, wiring: self.wiring.byte_len() }
    }

    /// Canonical binary wire encoding of [`CertificateProof`] (hints, committed `Keccak-GKR` + `BinPcs` proof, and wiring sumcheck).
    pub fn to_bytes(&self) -> Vec<u8> {
        let batch = self.batch.to_bytes();
        let mut out = Vec::with_capacity(8 + 20 + self.hints.len() * 33 + batch.len() + self.wiring.byte_len());
        let put = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        out.extend_from_slice(b"QAXPRF1\0");
        put(&mut out, self.hints.len());
        for h in &self.hints {
            match h {
                None => out.push(0),
                Some(d) => {
                    out.push(1);
                    out.extend_from_slice(d);
                }
            }
        }
        put(&mut out, batch.len());
        out.extend_from_slice(&batch);
        put(&mut out, self.wiring.hi_rounds.len());
        put(&mut out, self.wiring.family_evals.len());
        put(&mut out, self.wiring.lo_rounds.len());
        let w = &self.wiring;
        let elements = w
            .hi_rounds
            .iter()
            .flatten()
            .chain(&w.family_evals)
            .chain(w.lo_rounds.iter().flatten())
            .chain([&w.table_eval]);
        elements.for_each(|e| out.extend_from_slice(&e.to_bytes()));
        out
    }

    /// Decode [`CertificateProof::to_bytes`] at `target`'s digest width.
    pub fn from_bytes(bytes: &[u8], target: BinTarget) -> Option<Self> {
        let mut rest = bytes.strip_prefix(b"QAXPRF1\0")?;
        fn take<'a>(rest: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (head, tail) = rest.split_at_checked(n)?;
            *rest = tail;
            Some(head)
        }
        fn count(rest: &mut &[u8]) -> Option<usize> {
            Some(u32::from_le_bytes(take(rest, 4)?.try_into().unwrap()) as usize)
        }
        fn ext(rest: &mut &[u8]) -> Option<BinExt> {
            Some(BinExt::from_bytes(take(rest, BIN_EXT_BYTES)?.try_into().unwrap()))
        }
        fn pairs(rest: &mut &[u8], n: usize) -> Option<Vec<[BinExt; 2]>> {
            (0..n).map(|_| Some([ext(rest)?, ext(rest)?])).collect()
        }
        let n_hints = count(&mut rest)?;
        if n_hints > 65_536 {
            return None;
        }
        let mut hints = Vec::with_capacity(n_hints);
        for _ in 0..n_hints {
            match take(&mut rest, 1)?[0] {
                0 => hints.push(None),
                1 => hints.push(Some(take(&mut rest, 32)?.try_into().unwrap())),
                _ => return None,
            }
        }
        let batch_len = count(&mut rest)?;
        let batch = BatchCommitProof::from_bytes(take(&mut rest, batch_len)?, target.digest_width())?;
        let (hi, families, lo) = (count(&mut rest)?, count(&mut rest)?, count(&mut rest)?);
        let elems = 2usize
            .checked_mul(hi)?
            .checked_add(families)?
            .checked_add(2usize.checked_mul(lo)?)?
            .checked_add(1)?;
        if rest.len() != BIN_EXT_BYTES.checked_mul(elems)? {
            return None;
        }
        let hi_rounds = pairs(&mut rest, hi)?;
        let family_evals = (0..families).map(|_| ext(&mut rest)).collect::<Option<_>>()?;
        let lo_rounds = pairs(&mut rest, lo)?;
        let table_eval = ext(&mut rest)?;
        Some(Self { hints, batch, wiring: WiringProof { hi_rounds, family_evals, lo_rounds, table_eval } })
    }
}

/// The permutations of the included voters' verifications, at least 4 (zero states after a
/// shorter list), and the hints; fails on the first included signature [`verify`] rejects.
pub fn trace_certificate(stmt: &CertStatement, roster: &Roster, sigs: &[Vec<u8>]) -> Result<(Vec<Hint>, Vec<State>), CertError> {
    let signers = stmt.signers();
    if sigs.len() != signers.len() {
        return Err(CertError::Shape);
    }
    let msg = stmt.message();
    let p = &stmt.params;
    let per: Vec<Option<(Hint, Vec<State>)>> = dsig_field::par::map_range(signers.len(), 4, |i| {
        let mut trace = Vec::new();
        let hint = verify_opened(p, &stmt.kinds, &msg, roster.keys.get(signers[i])?, &sigs[i], &mut trace)?;
        Some((hint, trace))
    });
    let total: usize = per.iter().map(|r| r.as_ref().map_or(0, |(_, t)| t.len())).sum();
    let mut hints = Vec::with_capacity(signers.len());
    let mut states = Vec::with_capacity(total.max(4));
    for (i, r) in per.into_iter().enumerate() {
        let (h, trace) = r.ok_or(CertError::InvalidSignature { rank: signers[i] })?;
        hints.push(h);
        states.extend(trace);
    }
    states.resize(total.max(4), [0u64; 25]);
    Ok((hints, states))
}

/// Prove the certificate `stmt` from the included voters' signatures (`sigs[i]` of the voter
/// of the `i`-th set bit). Checks the public data first ([`CertStatement::check`]). Keccak-256
/// votes are proved over the 24-round permutation, TurboSHAKE256 votes over the 12-round one.
/// `target` and `dest` choose the opening's row (`Destination::Chain`: fewest bytes, for a
/// certificate posted on chain or sent to light clients; `Offchain`: prover time first); the
/// verifier must be given the same two.
pub fn prove_certificate(stmt: &CertStatement, roster: &Roster, sigs: &[Vec<u8>], target: BinTarget, dest: Destination) -> Result<CertificateProof, CertError> {
    let st = crate::stages::Stages::start();
    stmt.check(roster)?;
    let (hints, inputs) = trace_certificate(stmt, roster, sigs)?;
    st.mark("trace");
    let calls = stmt.calls(roster, &hints)?;
    st.mark("calls");
    // The committed table's instances and the GKR's: the batch rounded up to a power of two.
    let instances = dsig_keccak_gkr::table_instances(inputs.len());
    debug_assert_eq!(wiring::total_permutations(&calls).max(4), inputs.len());
    let mut t = stmt.transcript(&hints);
    let wiring_ns = std::sync::atomic::AtomicU64::new(0);
    let pad = stmt.params.hash.pad();
    let digest = stmt.digest();
    let variant = match stmt.params.hash {
        Hash::Keccak256 => Variant::Keccak24,
        Hash::TurboShake256 => Variant::TurboShake12,
    };
    let (_, batch, wiring) = prove_committed_with(variant, &inputs, target, dest, &mut t, |t, words, _| {
        let t0 = std::time::Instant::now();
        let r = wiring::prove_calls(&digest, &calls, words, instances, pad, t);
        wiring_ns.fetch_add(t0.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
        let (proof, claim) = r.map_err(TickError::Wiring)?;
        Ok::<_, TickError>((vec![claim], proof))
    })?;
    st.mark_with("gkr+commit+open", "wiring", wiring_ns.into_inner());
    Ok(CertificateProof { hints, batch, wiring })
}

/// Accept `proof` for `stmt` over `roster`: the public checks ([`CertStatement::check`]), then
/// the wired proof that every included voter's vote verifies. Succinct in the signatures (none
/// are read), linear in the included voters.
pub fn verify_certificate(stmt: &CertStatement, roster: &Roster, proof: &CertificateProof, target: BinTarget, dest: Destination) -> Result<(), CertError> {
    let st = crate::stages::Stages::start();
    stmt.check(roster)?;
    st.mark("v.check");
    let calls = stmt.calls(roster, &proof.hints)?;
    st.mark("v.calls");
    let count = wiring::total_permutations(&calls).max(4);
    let instances = dsig_keccak_gkr::table_instances(count);
    let mut t = stmt.transcript(&proof.hints);
    let wiring_ns = std::sync::atomic::AtomicU64::new(0);
    let pad = stmt.params.hash.pad();
    let digest = stmt.digest();
    let variant = match stmt.params.hash {
        Hash::Keccak256 => Variant::Keccak24,
        Hash::TurboShake256 => Variant::TurboShake12,
    };
    verify_committed_with(variant, count, target, dest, &proof.batch.commitment, &proof.batch, &mut t, |t| {
        let t0 = std::time::Instant::now();
        let claim = wiring::verify_calls(&digest, &calls, instances, &proof.wiring, pad, t).map_err(TickError::Wiring);
        wiring_ns.fetch_add(t0.elapsed().as_nanos() as u64, std::sync::atomic::Ordering::Relaxed);
        Ok::<_, TickError>(vec![claim?])
    })?;
    st.mark_with("v.gkr+open", "v.wiring", wiring_ns.into_inner());
    Ok(())
}

/// An aggregator's statement from the votes it received (`(rank, signature)`, any order, any
/// number): it verifies each one natively and includes exactly the voters whose vote verifies
/// (a rank's first valid vote). Returns the statement and the included signatures, or the
/// tally when the included stake misses the threshold.
#[allow(clippy::too_many_arguments)]
pub fn collect(
    params: Params,
    kinds: Kinds,
    roster: &Roster,
    slot: u64,
    kind: u8,
    payload: &[u8],
    votes: &[(usize, Vec<u8>)],
    num: u64,
    den: u64,
) -> Result<(CertStatement, Vec<Vec<u8>>), CertError> {
    let msg = message(kind, slot, payload);
    let valid: Vec<bool> = dsig_field::par::map_range(votes.len(), 4, |i| {
        let (rank, sig) = &votes[i];
        roster.keys.get(*rank).is_some_and(|key| verify(&params, &kinds, &msg, key, sig))
    });
    let mut chosen: Vec<Option<&Vec<u8>>> = vec![None; roster.len()];
    for ((rank, sig), ok) in votes.iter().zip(valid) {
        if ok && chosen[*rank].is_none() {
            chosen[*rank] = Some(sig);
        }
    }
    let stmt = CertStatement {
        params,
        kinds,
        slot,
        kind,
        payload: payload.to_vec(),
        bits: chosen.iter().map(Option::is_some).collect(),
        roster: roster.commitment(),
        num,
        den,
    };
    stmt.check(roster)?;
    Ok((stmt, chosen.into_iter().flatten().cloned().collect()))
}

#[test]
fn certificate_and_signature_wire_bytes() {
    let kp = KeyPair { params: tiny(), kinds: TINY_KINDS, sk: vec![1; 16], seed: vec![2; 16] };
    let (key, tree) = kp.key_and_tree();
    let path = KeyPair::path_of(&tree, 2);
    let block = [0x5a; 32];
    let sig = kp.sign_with_path(&key[16..], &path, 0, 1, &block, 1 << 16).unwrap();
    let roster = Roster { keys: vec![key], stakes: vec![1] };
    let (stmt, sigs) = collect(tiny(), TINY_KINDS, &roster, 1, 0, &block, &[(0, sig)], 1, 1).unwrap();
    let proof = prove_certificate(&stmt, &roster, &sigs, BinTarget::Qrom128, Destination::Offchain).unwrap();
    assert_eq!(keccak256(&sigs[0]), [
        115, 156, 1, 41, 102, 200, 127, 13, 9, 194, 6, 249, 48, 31, 220, 194,
        138, 135, 12, 136, 49, 192, 4, 56, 105, 26, 6, 8, 82, 33, 60, 212,
    ]);
    assert_eq!(keccak256(&proof.to_bytes()), [
        231, 193, 36, 238, 12, 241, 100, 200, 185, 9, 19, 93, 172, 162, 174, 47,
        136, 141, 98, 10, 143, 51, 16, 68, 251, 85, 245, 155, 38, 137, 32, 232,
    ]);
}
