//! leanXMSS verification and its aggregation into one wired `Keccak-GKR` + `BinPcs` proof.
//!
//! leanXMSS is the stateful signature the lean Ethereum consensus proposal aggregates: two layers
//! of height-16 XMSS over WOTS+C one-time keys (`w = 2`, `v = 58` chains, target sum `106`, the
//! last six digits of the 64-digit digest ground to zero), every hash
//! `Th(P, A, M) = Trunc_16(Keccak-256(P | A | M))` with a 16-byte public parameter `P` and a
//! 16-byte address `A`. A leaf of the top tree signs the root of one bottom tree, so a key signs
//! at `2^32` leaf indices. A public key is 32 bytes, a signature [`SIG_SIZE`] = 2404 bytes, and a
//! verification [`VERIFY_PERMUTATIONS`] = 186 `Keccak-f[1600]` permutations.
//!
//! [`verify`] is byte-compatible with the reference implementation (the EthLib vectors under
//! `tests/vectors/leanxmss`). This module implements verification only; it does not sign.
//!
//! # Aggregation ([`prove_aggregate`] / [`verify_aggregate`])
//!
//! The statement is an anchor and a strictly ascending list of claims `(public key, message)`,
//! the same claim list the reference aggregator proves. The proof shows that every claim has a signature [`verify`]
//! accepts: the prover traces all `186 n` permutations, commits their `Input || Output` table
//! once, proves each pair with the batched 24-round `Keccak-GKR`, and proves with the
//! [`crate::wiring`] sumcheck that the committed permutations are wired as the stated
//! verifications. Per signature the proof carries a public [`Hint`] (the leaf index and the two
//! layers' digests, which fix every address and every chain's start position). The wiring binds
//! both: each digest is the expected output of its layer's message hash, and the leaf index is in
//! every address.
//!
//! The verifier's work is linear in the number of claims (it lays out the call graph), and the
//! proof is not zero knowledge: the hints reveal each signature's leaf index and digests.

use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTarget, BinTranscript};
use dsig_field::keccak::{Digest as Root, State, permutations};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{BatchCommitProof, ZkBatchCommitProof};

use crate::sphincs::hash::{Hasher, KeccakTrace, truncate};
use crate::symphony_tick::{
    TickError, ZkWiringProof, prove_wired_calls_at, prove_zk_wired_calls, verify_wired_calls_at, verify_zk_wired_calls,
};
use crate::wiring::{self, Call, Seg, WiringProof};

/// `n`: bytes of a hash value.
pub const N: usize = 16;
pub type Digest = [u8; N];
pub const MESSAGE_LEN: usize = 32;
pub type Message = [u8; MESSAGE_LEN];
pub const RANDOMIZER_LEN: usize = 16;
/// Digit width in bits, and the positions of a chain.
pub const W: usize = 2;
pub const CHAIN_LEN: usize = 1 << W;
/// Digits of a digest, and the trailing ones a codeword has at zero.
pub const DIGITS: usize = 8 * N / W;
pub const ZERO_DIGITS: usize = 6;
/// `v`: chains of a one-time key.
pub const V: usize = DIGITS - ZERO_DIGITS;
pub const TARGET_SUM: usize = 106;
/// Height of each of the two layers' trees.
pub const LAYER_HEIGHT: usize = 16;
pub const LAYERS: usize = 2;
pub const PUB_KEY_SIZE: usize = 2 * N;
pub const LAYER_SIG_SIZE: usize = RANDOMIZER_LEN + V * N + LAYER_HEIGHT * N;
pub const SIG_SIZE: usize = 4 + LAYERS * LAYER_SIG_SIZE;
/// Chain steps one layer's verification walks.
pub const CHAIN_HASHES: usize = V * (CHAIN_LEN - 1) - TARGET_SUM;

const PREFIX: usize = 2 * N;
const TWEAK_CHAIN: u8 = 1;
const TWEAK_LEAF: u8 = 2;
const TWEAK_NODE: u8 = 3;
const TWEAK_MSG: u8 = 12;
/// The top layer's flag in an address's `hi` field.
const TOP: u32 = 1 << 23;

/// Permutations of one verification: the two message digests, and per layer the chain steps, the
/// one-time leaf and the path.
pub const VERIFY_PERMUTATIONS: usize = permutations(PREFIX + MESSAGE_LEN + RANDOMIZER_LEN)
    + permutations(PREFIX + N + RANDOMIZER_LEN)
    + LAYERS * (CHAIN_HASHES * permutations(PREFIX + 2 * N) + permutations(PREFIX + V * N) + LAYER_HEIGHT * permutations(PREFIX + 2 * N));

const _: () = assert!(V == 58 && SIG_SIZE == 2404 && VERIFY_PERMUTATIONS == 186);

/// The 16 address bytes after `P`: `[lo:4 | hi:3 | type + 32 step:1 | zero:8]`, little endian.
fn address(t: u8, step: usize, hi: u32, lo: u32) -> [u8; N] {
    debug_assert!(t < 32 && step < 8 && hi < 1 << 24);
    let mut out = [0u8; N];
    out[..4].copy_from_slice(&lo.to_le_bytes());
    out[4..7].copy_from_slice(&hi.to_le_bytes()[..3]);
    out[7] = t | (step as u8) << 5;
    out
}

fn msg_address(layer: usize, e: u32) -> [u8; N] {
    address(TWEAK_MSG, 0, layer as u32 * TOP, e)
}

fn chain_address(layer: usize, e: u32, from: usize) -> [u8; N] {
    address(TWEAK_CHAIN, from, layer as u32 * TOP, e)
}

fn leaf_address(layer: usize, e: u32) -> [u8; N] {
    address(TWEAK_LEAF, 0, layer as u32 * TOP, e)
}

fn node_address(layer: usize, level: usize, j: u32) -> [u8; N] {
    address(TWEAK_NODE, 0, level as u32 | layer as u32 * TOP, j)
}

/// The chain index as it follows the value in a chain step's input.
fn chain_index(i: usize) -> [u8; N] {
    (i as u128).to_le_bytes()
}

/// The index of `leaf_index`'s one-time key on `layer`: the leaf index at the bottom, the bottom
/// tree's index at the top.
pub fn layer_index(leaf_index: u32, layer: usize) -> u32 {
    (leaf_index as u64 >> (layer * LAYER_HEIGHT)) as u32
}

/// The first `v` digits of `digest` if it is a codeword: digits `v..64` zero and the others
/// summing to [`TARGET_SUM`].
pub fn codeword(digest: &Digest) -> Option<[u8; V]> {
    let d = u128::from_le_bytes(*digest);
    let x: [u8; V] = core::array::from_fn(|i| ((d >> (W * i)) & (CHAIN_LEN as u128 - 1)) as u8);
    (d >> (W * V) == 0 && x.iter().map(|&v| v as usize).sum::<usize>() == TARGET_SUM).then_some(x)
}

/// A Merkle root and the public parameter every hash of the key is prefixed with.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PublicKey {
    pub merkle_root: Digest,
    pub public_param: Digest,
}

impl PublicKey {
    pub fn to_bytes(&self) -> [u8; PUB_KEY_SIZE] {
        let mut out = [0; PUB_KEY_SIZE];
        out[..N].copy_from_slice(&self.merkle_root);
        out[N..].copy_from_slice(&self.public_param);
        out
    }

    pub fn from_bytes(bytes: &[u8; PUB_KEY_SIZE]) -> Self {
        Self { merkle_root: bytes[..N].try_into().unwrap(), public_param: bytes[N..].try_into().unwrap() }
    }
}

/// One layer's signature: the randomizer, the chain values and the path from the leaf up.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LayerSignature {
    pub randomizer: [u8; RANDOMIZER_LEN],
    pub chain_values: [Digest; V],
    pub path: [Digest; LAYER_HEIGHT],
}

/// The leaf index, the bottom layer's signature of the message, and the top layer's signature of
/// the bottom tree's root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signature {
    pub leaf_index: u32,
    pub layers: [LayerSignature; LAYERS],
}

impl Signature {
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SIG_SIZE {
            return None;
        }
        let leaf_index = u32::from_le_bytes(bytes[..4].try_into().unwrap());
        let digest = |b: &[u8]| -> Digest { b.try_into().unwrap() };
        let layer = |b: &[u8]| LayerSignature {
            randomizer: digest(&b[..RANDOMIZER_LEN]),
            chain_values: core::array::from_fn(|i| digest(&b[RANDOMIZER_LEN + N * i..][..N])),
            path: core::array::from_fn(|z| digest(&b[RANDOMIZER_LEN + N * (V + z)..][..N])),
        };
        Some(Self { leaf_index, layers: [layer(&bytes[4..4 + LAYER_SIG_SIZE]), layer(&bytes[4 + LAYER_SIG_SIZE..])] })
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SIG_SIZE);
        out.extend_from_slice(&self.leaf_index.to_le_bytes());
        for l in &self.layers {
            out.extend_from_slice(&l.randomizer);
            out.extend_from_slice(l.chain_values.as_flattened());
            out.extend_from_slice(l.path.as_flattened());
        }
        out
    }
}

fn th(pp: &Digest, adrs: &[u8; N], parts: &[&[u8]], t: &mut impl KeccakTrace) -> Digest {
    let mut h = Hasher::new();
    h.update(pp, t).update(adrs, t);
    for p in parts {
        h.update(p, t);
    }
    truncate(h.finalize(t))
}

/// The digest key `e` of `layer` signs: `Th(P, A, M | R)`, `M` the message at the bottom and the
/// bottom tree's root at the top.
pub fn message_digest(pp: &Digest, layer: usize, e: u32, message: &[u8], randomizer: &[u8; RANDOMIZER_LEN], t: &mut impl KeccakTrace) -> Digest {
    th(pp, &msg_address(layer, e), &[message, randomizer], t)
}

/// The digest and the root the signature of `message` by key `e` of `layer` reaches, or `None` if
/// the digest is not a codeword. Hash order: the message digest, each chain's steps in chain
/// order, the leaf, then the path upwards ([`calls::append`] lays the calls out in this order).
pub fn layer_root(pp: &Digest, layer: usize, e: u32, message: &[u8], sig: &LayerSignature, t: &mut impl KeccakTrace) -> Option<(Digest, Digest)> {
    let digest = message_digest(pp, layer, e, message, &sig.randomizer, t);
    let x = codeword(&digest)?;
    let mut ends = sig.chain_values;
    for (i, end) in ends.iter_mut().enumerate() {
        for from in x[i] as usize..CHAIN_LEN - 1 {
            *end = th(pp, &chain_address(layer, e, from), &[&end[..], &chain_index(i)], t);
        }
    }
    let mut cur = th(pp, &leaf_address(layer, e), &[ends.as_flattened()], t);
    for (z, sibling) in sig.path.iter().enumerate() {
        let (l, r) = if (e >> z) & 1 == 0 { (&cur, sibling) } else { (sibling, &cur) };
        cur = th(pp, &node_address(layer, z + 1, e >> (z + 1)), &[&l[..], &r[..]], t);
    }
    Some((digest, cur))
}

/// The two layers' digests of an accepted signature, recording every permutation input state.
fn verify_digests(pk: &PublicKey, m: &Message, sig: &Signature, t: &mut impl KeccakTrace) -> Option<[Digest; LAYERS]> {
    let pp = &pk.public_param;
    let (d0, bottom_root) = layer_root(pp, 0, layer_index(sig.leaf_index, 0), m, &sig.layers[0], t)?;
    let (d1, root) = layer_root(pp, 1, layer_index(sig.leaf_index, 1), &bottom_root, &sig.layers[1], t)?;
    (root == pk.merkle_root).then_some([d0, d1])
}

/// Verification, recording the input state of each permutation into `trace`
/// ([`VERIFY_PERMUTATIONS`] states when it accepts).
pub fn verify_traced(pk: &PublicKey, m: &Message, sig: &Signature, trace: &mut impl KeccakTrace) -> bool {
    verify_digests(pk, m, sig, trace).is_some()
}

pub fn verify(pk: &PublicKey, m: &Message, sig: &Signature) -> bool {
    verify_traced(pk, m, sig, &mut ())
}

pub mod calls {
    //! One leanXMSS verification as [`Call`]s, in the order [`super::verify_traced`] hashes.

    use super::*;

    /// What a verifier needs to lay out one verification: the leaf index and each layer's message
    /// digest (whose digits fix every chain's start position).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct Hint {
        pub leaf_index: u32,
        pub digests: [Digest; LAYERS],
    }

    impl Hint {
        pub const BYTES: usize = 4 + LAYERS * N;

        /// The hint of a signature [`super::verify`] accepts (`None` otherwise).
        pub fn of(pk: &PublicKey, m: &Message, sig: &Signature) -> Option<Self> {
            verify_digests(pk, m, sig, &mut ()).map(|digests| Self { leaf_index: sig.leaf_index, digests })
        }

        pub fn to_bytes(&self) -> [u8; Self::BYTES] {
            let mut out = [0; Self::BYTES];
            out[..4].copy_from_slice(&self.leaf_index.to_le_bytes());
            out[4..4 + N].copy_from_slice(&self.digests[0]);
            out[4 + N..].copy_from_slice(&self.digests[1]);
            out
        }

        pub fn from_bytes(b: &[u8; Self::BYTES]) -> Self {
            Self {
                leaf_index: u32::from_le_bytes(b[..4].try_into().unwrap()),
                digests: [b[4..4 + N].try_into().unwrap(), b[4 + N..].try_into().unwrap()],
            }
        }
    }

    fn prefix(pp: &Digest, adrs: [u8; N]) -> Vec<u8> {
        [pp.as_slice(), &adrs].concat()
    }

    /// Append one layer: `message` is the segment its message digest hashes after `P | A`.
    /// Returns the index of the call producing the layer's root.
    fn append_layer(calls: &mut Vec<Call>, pp: &Digest, layer: usize, e: u32, message: Seg, digest: &Digest) -> Option<usize> {
        let x = codeword(digest)?;
        calls.push(Call {
            data: vec![Seg::Const(prefix(pp, msg_address(layer, e))), message, Seg::Free(RANDOMIZER_LEN)],
            expect: Some(digest.to_vec()),
        });
        let mut ends = Vec::with_capacity(V);
        for (i, &xi) in x.iter().enumerate() {
            let mut prev: Option<usize> = None;
            for from in xi as usize..CHAIN_LEN - 1 {
                let value = prev.map_or(Seg::Free(N), |c| Seg::Digest(c, N));
                calls.push(Call {
                    data: vec![Seg::Const(prefix(pp, chain_address(layer, e, from))), value, Seg::Const(chain_index(i).to_vec())],
                    expect: None,
                });
                prev = Some(calls.len() - 1);
            }
            ends.push(prev);
        }
        let mut leaf = vec![Seg::Const(prefix(pp, leaf_address(layer, e)))];
        leaf.extend(ends.iter().map(|end| end.map_or(Seg::Free(N), |c| Seg::Digest(c, N))));
        calls.push(Call { data: leaf, expect: None });
        let mut cur = calls.len() - 1;
        for z in 0..LAYER_HEIGHT {
            let children = if (e >> z) & 1 == 0 { [Seg::Digest(cur, N), Seg::Free(N)] } else { [Seg::Free(N), Seg::Digest(cur, N)] };
            let mut data = vec![Seg::Const(prefix(pp, node_address(layer, z + 1, e >> (z + 1))))];
            data.extend(children);
            calls.push(Call { data, expect: None });
            cur = calls.len() - 1;
        }
        Some(cur)
    }

    /// Append the calls of one verification of `(pk, m)` laid out by `hint`. `None` if a hinted
    /// digest is not a codeword, in which case `calls` is left as it was.
    pub fn append(calls: &mut Vec<Call>, pk: &PublicKey, m: &Message, hint: &Hint) -> Option<()> {
        let start = calls.len();
        let pp = &pk.public_param;
        let done = (|| {
            let bottom = append_layer(calls, pp, 0, layer_index(hint.leaf_index, 0), Seg::Const(m.to_vec()), &hint.digests[0])?;
            let top = append_layer(calls, pp, 1, layer_index(hint.leaf_index, 1), Seg::Digest(bottom, N), &hint.digests[1])?;
            calls[top].expect = Some(pk.merkle_root.to_vec());
            Some(())
        })();
        if done.is_none() {
            calls.truncate(start);
        }
        done
    }
}

pub use calls::Hint;

const PROTOCOL: &[u8] = b"dsig-agg/leanxmss-aggregate/v1";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AggregateError {
    Empty,
    /// Claim `entry` does not come strictly after the claim before it.
    Unsorted { entry: usize },
    /// The signatures, hints or traced states do not match the claims in number.
    Shape,
    /// [`verify`] rejects the signature of claim `entry`.
    InvalidSignature { entry: usize },
    /// The hint of claim `entry` is missing or names a digest that is not a codeword.
    Hint { entry: usize },
    /// The committed `Keccak-GKR`, the wiring or the opening failed.
    Proof(TickError),
}

impl From<TickError> for AggregateError {
    fn from(e: TickError) -> Self {
        AggregateError::Proof(e)
    }
}

/// The public statement: an anchor and the claims, each a public key and the message it signed,
/// strictly ascending in `(public key bytes, message)`. A claim therefore appears once, as in the
/// reference aggregator's claim list, so the number of claims counts distinct signings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateStatement {
    pub anchor: Root,
    pub claims: Vec<(PublicKey, Message)>,
}

fn claim_bytes((pk, m): &(PublicKey, Message)) -> [u8; PUB_KEY_SIZE + MESSAGE_LEN] {
    let mut out = [0; PUB_KEY_SIZE + MESSAGE_LEN];
    out[..PUB_KEY_SIZE].copy_from_slice(&pk.to_bytes());
    out[PUB_KEY_SIZE..].copy_from_slice(m);
    out
}

impl AggregateStatement {
    /// A statement over `claims` in the required order (sorted, duplicates removed).
    pub fn new(anchor: Root, mut claims: Vec<(PublicKey, Message)>) -> Self {
        claims.sort_unstable_by_key(claim_bytes);
        claims.dedup();
        Self { anchor, claims }
    }

    pub fn permutations(&self) -> usize {
        self.claims.len() * VERIFY_PERMUTATIONS
    }

    /// Instances of the committed table: the permutations padded to a power of two (at least 4).
    pub fn padded_permutations(&self) -> usize {
        self.permutations().next_power_of_two().max(4)
    }

    fn check(&self) -> Result<(), AggregateError> {
        if self.claims.is_empty() {
            return Err(AggregateError::Empty);
        }
        match self.claims.windows(2).position(|w| claim_bytes(&w[0]) >= claim_bytes(&w[1])) {
            Some(at) => Err(AggregateError::Unsorted { entry: at + 1 }),
            None => Ok(()),
        }
    }

    /// The transcript every proof of this statement starts from: it binds the anchor, the claims
    /// and the hints.
    pub fn transcript(&self, hints: &[Hint]) -> BinTranscript {
        let mut t = BinTranscript::new(PROTOCOL);
        t.absorb_app_digest(b"anchor", &self.anchor);
        t.absorb_count(b"claims", self.claims.len());
        for c in &self.claims {
            t.absorb_header(b"claim", &claim_bytes(c));
        }
        t.absorb_count(b"hints", hints.len());
        for h in hints {
            t.absorb_header(b"hint", &h.to_bytes());
        }
        t
    }

    /// The wired hash calls of every claim's verification under `hints`, in statement order.
    pub fn calls(&self, hints: &[Hint]) -> Result<Vec<Call>, AggregateError> {
        self.check()?;
        if hints.len() != self.claims.len() {
            return Err(AggregateError::Hint { entry: hints.len().min(self.claims.len()) });
        }
        let mut calls = Vec::with_capacity(self.claims.len() * (2 + LAYERS * (CHAIN_HASHES + 1 + LAYER_HEIGHT)));
        for (entry, ((pk, m), h)) in self.claims.iter().zip(hints).enumerate() {
            calls::append(&mut calls, pk, m, h).ok_or(AggregateError::Hint { entry })?;
        }
        debug_assert_eq!(wiring::total_permutations(&calls), self.permutations());
        Ok(calls)
    }
}

/// One proof that every claim of a statement has a valid signature.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregateProof {
    /// One hint per claim, in statement order.
    pub hints: Vec<Hint>,
    /// The committed `Keccak-GKR`, whose `BinPcs` opening also carries the wiring claim.
    pub batch: BatchCommitProof,
    pub wiring: WiringProof,
}

/// Byte sizes of the parts of an [`AggregateProof`].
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

impl AggregateProof {
    pub fn bytes(&self) -> ProofBytes {
        let batch = self.batch.to_bytes().len();
        let gkr = self.batch.gkr_size_bytes();
        ProofBytes { hints: Hint::BYTES * self.hints.len(), gkr, pcs: batch - gkr, wiring: self.wiring.byte_len() }
    }

    pub fn byte_len(&self) -> usize {
        self.bytes().total()
    }

    /// The hints, the batch proof and the wiring proof, each behind its `u32` count or length.
    /// Twelve bytes of framing longer than [`Self::byte_len`], plus the batch proof's own.
    pub fn to_bytes(&self) -> Vec<u8> {
        let batch = self.batch.to_bytes();
        let mut out = Vec::with_capacity(16 + self.byte_len());
        let put = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        put(&mut out, self.hints.len());
        self.hints.iter().for_each(|h| out.extend_from_slice(&h.to_bytes()));
        put(&mut out, batch.len());
        out.extend_from_slice(&batch);
        put(&mut out, self.wiring.hi_rounds.len());
        put(&mut out, self.wiring.family_evals.len());
        put(&mut out, self.wiring.lo_rounds.len());
        let w = &self.wiring;
        let elements = w.hi_rounds.iter().flatten().chain(&w.family_evals).chain(w.lo_rounds.iter().flatten()).chain([&w.table_eval]);
        elements.for_each(|e| out.extend_from_slice(&e.to_bytes()));
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut rest = bytes;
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
        let n = count(&mut rest)?;
        let hints = take(&mut rest, n.checked_mul(Hint::BYTES)?)?.as_chunks().0.iter().map(Hint::from_bytes).collect();
        let batch_len = count(&mut rest)?;
        let batch = BatchCommitProof::from_bytes(take(&mut rest, batch_len)?, BinTarget::Qrom128.digest_width())?;
        let (hi, families, lo) = (count(&mut rest)?, count(&mut rest)?, count(&mut rest)?);
        if rest.len() != BIN_EXT_BYTES.checked_mul(2usize.checked_mul(hi)?.checked_add(families)?.checked_add(2usize.checked_mul(lo)?)?.checked_add(1)?)? {
            return None;
        }
        let hi_rounds = pairs(&mut rest, hi)?;
        let family_evals = (0..families).map(|_| ext(&mut rest)).collect::<Option<_>>()?;
        let lo_rounds = pairs(&mut rest, lo)?;
        let table_eval = ext(&mut rest)?;
        Some(Self { hints, batch, wiring: WiringProof { hi_rounds, family_evals, lo_rounds, table_eval } })
    }
}

/// Trace every claim's verification into the padded instance list, with the hints. Fails on the
/// first signature [`verify`] rejects.
pub fn trace_aggregate(stmt: &AggregateStatement, signatures: &[Signature]) -> Result<(Vec<Hint>, Vec<State>), AggregateError> {
    stmt.check()?;
    if signatures.len() != stmt.claims.len() {
        return Err(AggregateError::Shape);
    }
    let per: Vec<Option<(Hint, Vec<State>)>> = dsig_field::par::map_range(signatures.len(), 8, |i| {
        let (pk, m) = &stmt.claims[i];
        let mut trace = Vec::with_capacity(VERIFY_PERMUTATIONS);
        let digests = verify_digests(pk, m, &signatures[i], &mut trace)?;
        Some((Hint { leaf_index: signatures[i].leaf_index, digests }, trace))
    });
    let mut hints = Vec::with_capacity(signatures.len());
    let mut states = Vec::with_capacity(stmt.padded_permutations());
    for (entry, r) in per.into_iter().enumerate() {
        let (h, trace) = r.ok_or(AggregateError::InvalidSignature { entry })?;
        debug_assert_eq!(trace.len(), VERIFY_PERMUTATIONS);
        hints.push(h);
        states.extend(trace);
    }
    states.resize(stmt.padded_permutations(), [0u64; 25]);
    Ok((hints, states))
}

/// Prove that every claim of `stmt` is signed by the signature at the same position, at the
/// 128-bit QROM target.
pub fn prove_aggregate(stmt: &AggregateStatement, signatures: &[Signature]) -> Result<AggregateProof, AggregateError> {
    let (hints, inputs) = trace_aggregate(stmt, signatures)?;
    prove_aggregate_traced(stmt, hints, &inputs, BinTarget::Qrom128)
}

/// [`prove_aggregate`] from the output of [`trace_aggregate`], without checking it: the proof
/// verifies only if `inputs` really are the hinted verifications. `target` is the soundness
/// target of the opening ([`BinTarget::Classical128`] is the classical random-oracle level the
/// reference aggregator targets; the default everywhere else is [`BinTarget::Qrom128`]).
pub fn prove_aggregate_traced(stmt: &AggregateStatement, hints: Vec<Hint>, inputs: &[State], target: BinTarget) -> Result<AggregateProof, AggregateError> {
    if inputs.len() != stmt.padded_permutations() {
        return Err(AggregateError::Shape);
    }
    let calls = stmt.calls(&hints)?;
    let mut t = stmt.transcript(&hints);
    let (batch, wiring) = prove_wired_calls_at(&calls, inputs, target, dsig_binfield::Destination::Offchain, &mut t)?;
    Ok(AggregateProof { hints, batch, wiring })
}

/// Succinct in the signatures (none are read), linear in the claims: accepts only if the claims
/// are strictly ascending and every claim has a signature [`verify`] accepts. Requires the
/// 128-bit QROM target.
pub fn verify_aggregate(stmt: &AggregateStatement, proof: &AggregateProof) -> Result<(), AggregateError> {
    verify_aggregate_at(stmt, proof, BinTarget::Qrom128)
}

/// [`verify_aggregate`] requiring the opening to meet `target` instead. A proof made for one
/// target does not verify under the other.
pub fn verify_aggregate_at(stmt: &AggregateStatement, proof: &AggregateProof, target: BinTarget) -> Result<(), AggregateError> {
    let calls = stmt.calls(&proof.hints)?;
    let mut t = stmt.transcript(&proof.hints);
    Ok(verify_wired_calls_at(&calls, stmt.padded_permutations(), target, dsig_binfield::Destination::Offchain, &proof.batch, &proof.wiring, &mut t)?)
}

/// Hiding Libra-masked leanXMSS aggregate proof (hiding `Keccak-GKR` + Libra-masked wiring over
/// hiding `ZkBitPcs` and `MaskBank` `ZkPcs`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkAggregateProof {
    pub hints: Vec<Hint>,
    pub batch: ZkBatchCommitProof,
    pub wiring: ZkWiringProof,
}

impl ZkAggregateProof {
    pub fn byte_len(&self) -> usize {
        Hint::BYTES * self.hints.len() + self.batch.byte_len() + self.wiring.byte_len()
    }
}

/// Prove a leanXMSS aggregate statement with hiding Libra-masked `Keccak-GKR` and wiring.
pub fn prove_zk_aggregate(
    stmt: &AggregateStatement,
    signatures: &[Signature],
    rng: &mut XofRng,
) -> Result<ZkAggregateProof, AggregateError> {
    let (hints, inputs) = trace_aggregate(stmt, signatures)?;
    prove_zk_aggregate_traced(stmt, hints, &inputs, rng)
}

/// [`prove_zk_aggregate`] from pre-traced inputs and hints.
pub fn prove_zk_aggregate_traced(
    stmt: &AggregateStatement,
    hints: Vec<Hint>,
    inputs: &[State],
    rng: &mut XofRng,
) -> Result<ZkAggregateProof, AggregateError> {
    if inputs.len() != stmt.padded_permutations() {
        return Err(AggregateError::Shape);
    }
    let calls = stmt.calls(&hints)?;
    let mut t = stmt.transcript(&hints);
    let (batch, wiring) = prove_zk_wired_calls(&calls, inputs, rng, &mut t)?;
    Ok(ZkAggregateProof { hints, batch, wiring })
}

/// Verify a hiding Libra-masked [`ZkAggregateProof`].
pub fn verify_zk_aggregate(stmt: &AggregateStatement, proof: &ZkAggregateProof) -> Result<(), AggregateError> {
    let calls = stmt.calls(&proof.hints)?;
    let mut t = stmt.transcript(&proof.hints);
    Ok(verify_zk_wired_calls(&calls, stmt.padded_permutations(), &proof.batch, &proof.wiring, &mut t)?)
}
