// SPDX-License-Identifier: AGPL-3.0-or-later
//! A hash signature whose verifier is Keccak-256 calls on one contiguous slice each, as Solana's
//! `sol_keccak256` hashes: Winternitz chains whose digits add up to a fixed sum (so there are no
//! checksum chains), under a Merkle tree of one-time leaves.
//!
//! Every call is `Keccak256(address || seed || payload)` cut to `n` bytes. The 16-byte address is
//! `profile, role, 0, 0, key_pair (4, LE), idx1 (4, LE), idx2 (4, LE)`, so two calls of different
//! profile, role or position never hash the same string. A signature is
//! `leaf (4, LE; absent at height 0) || ctr (4, LE) || salt (n) || one node per chain || the
//! sibling path`. The digits are not sent: they are the `log2 w`-bit digits, low-order first, of
//! `Keccak256(address(Grind, leaf, 0, ctr) || seed || Keccak256(address(MsgBind, leaf, 0, 0) ||
//! seed || root || salt || message))` cut to `n` bytes, and the signer searches `ctr` until they
//! add up to the profile's sum. Lean: `PanZk.Custody.JortsKeccak`.
//!
//! [`verify_wire`] is the receiver. [`Signer`] holds the secret and a [`LeafLog`]; it writes down
//! which leaf signs which message before it computes any secret node, so a leaf signs one message
//! whatever crashes or restored disks happen (`Dsig.Crypto.BeltLatch.one_message_per_epoch`).

// The workspace's two clippy allowances; this crate has its own lint table.
#![allow(clippy::needless_range_loop, clippy::too_many_arguments)]

use alloc::vec;
use alloc::vec::Vec;

use dsig_mldsa::ct::ct_eq_bytes;
use dsig_mldsa::keccak::{KeccakSponge, cshake256_framed_32, keccak_f1600};
use dsig_mldsa::wipe::{SecretBytes, volatile_fill};

use crate::{BeltLatchRecord, BeltLatchState};

/// Longest hash output of a profile, in bytes.
pub const MAX_N: usize = 32;
/// Most chains of a profile.
pub const MAX_CHAINS: usize = 64;

const TAG_SEED: &[u8] = b"DREGG.JORTS.KECCAK.SEED/v1";
const TAG_CHAINS: &[u8] = b"DREGG.JORTS.KECCAK.CHAINS/v1";
const TAG_SALT_KEY: &[u8] = b"DREGG.JORTS.KECCAK.SALTKEY/v1";
const TAG_SALT: &[u8] = b"DREGG.JORTS.KECCAK.SALT/v1";
const TAG_RELEASE: &[u8] = b"DREGG.JORTS.KECCAK.RELEASE/v1";

/// A parameter set. The public key names it; a signature does not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Profile {
    /// `n = 20, w = 32`, 32 chains summing to 640, 1,024 leaves: 868 bytes.
    Ev80OneTx,
    /// `n = 32, w = 16`, 64 chains summing to 560, 1,024 leaves: 2,408 bytes.
    Std128Jorts,
    /// `Std128Jorts` without a tree, one signature: 2,084 bytes.
    Std128Guard,
    /// `n = 16, w = 16`, 32 chains summing to 240, 1,024 leaves: 696 bytes.
    Cat1OneTx,
}

impl Profile {
    pub const ALL: [Self; 4] = [Self::Ev80OneTx, Self::Std128Jorts, Self::Std128Guard, Self::Cat1OneTx];

    /// Byte 0 of every address.
    pub const fn id(self) -> u8 {
        match self {
            Self::Ev80OneTx => 1,
            Self::Std128Jorts => 2,
            Self::Std128Guard => 3,
            Self::Cat1OneTx => 4,
        }
    }

    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            1 => Some(Self::Ev80OneTx),
            2 => Some(Self::Std128Jorts),
            3 => Some(Self::Std128Guard),
            4 => Some(Self::Cat1OneTx),
            _ => None,
        }
    }

    /// Bytes of a node, the seed and the root.
    pub const fn n(self) -> usize {
        match self {
            Self::Ev80OneTx => 20,
            Self::Std128Jorts | Self::Std128Guard => 32,
            Self::Cat1OneTx => 16,
        }
    }

    pub const fn log2_w(self) -> usize {
        match self {
            Self::Ev80OneTx => 5,
            _ => 4,
        }
    }

    /// A chain has `w - 1` steps.
    pub const fn w(self) -> usize {
        1 << self.log2_w()
    }

    pub const fn chains(self) -> usize {
        8 * self.n() / self.log2_w()
    }

    /// What the digits of an accepted signature add up to.
    pub const fn target_sum(self) -> usize {
        match self {
            Self::Ev80OneTx => 640,
            Self::Std128Jorts | Self::Std128Guard => 560,
            Self::Cat1OneTx => 240,
        }
    }

    pub const fn height(self) -> usize {
        match self {
            Self::Std128Guard => 0,
            _ => 10,
        }
    }

    /// Leaves of the tree.
    pub const fn capacity(self) -> usize {
        1 << self.height()
    }

    /// A counter at or above this is refused.
    pub const fn grind_limit(self) -> u32 {
        match self {
            Self::Cat1OneTx => 1 << 22,
            _ => 1 << 24,
        }
    }

    const fn leaf_bytes(self) -> usize {
        if self.height() == 0 { 0 } else { 4 }
    }

    pub(crate) const fn chains_off(self) -> usize {
        self.leaf_bytes() + 4 + self.n()
    }

    const fn path_off(self) -> usize {
        self.chains_off() + self.chains() * self.n()
    }

    /// Exact length of a signature.
    pub const fn wire_bytes(self) -> usize {
        self.path_off() + self.height() * self.n()
    }

    /// Chain steps every verification makes.
    pub const fn verify_steps(self) -> usize {
        self.chains() * (self.w() - 1) - self.target_sum()
    }
}

const _: () = {
    assert!(Profile::Ev80OneTx.wire_bytes() == 868 && Profile::Ev80OneTx.verify_steps() == 352);
    assert!(Profile::Std128Jorts.wire_bytes() == 2408 && Profile::Std128Jorts.verify_steps() == 400);
    assert!(Profile::Std128Guard.wire_bytes() == 2084);
    assert!(Profile::Cat1OneTx.wire_bytes() == 696 && Profile::Cat1OneTx.verify_steps() == 240);
    let mut i = 0;
    while i < 4 {
        let p = Profile::ALL[i];
        assert!(p.n() <= MAX_N && p.chains() <= MAX_CHAINS && p.chains() * p.log2_w() == 8 * p.n());
        // The longest secret call, a chain step, fits one 136-byte rate block.
        assert!(16 + p.n() + 32 < 136);
        i += 1;
    }
};

/// Byte 1 of an address: what the call computes.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// The start of a chain from the secret.
    Prf = 0,
    ChainStep = 1,
    /// The leaf: all chain ends in one call.
    TipFold = 2,
    Tree = 3,
    Grind = 4,
    MsgBind = 5,
    /// A leaf no key was made for.
    UnassignedLeaf = 6,
}

/// `profile, role, 0, 0, key_pair, idx1, idx2`, the three numbers little-endian.
pub const fn address(profile: Profile, role: Role, key_pair: u32, idx1: u32, idx2: u32) -> [u8; 16] {
    let (k, a, b) = (key_pair.to_le_bytes(), idx1.to_le_bytes(), idx2.to_le_bytes());
    [
        profile.id(), role as u8, 0, 0, k[0], k[1], k[2], k[3], a[0], a[1], a[2], a[3], b[0], b[1],
        b[2], b[3],
    ]
}

/// Keccak-256 with the original padding (domain byte `0x01`), as Ethereum and Solana have it.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    let mut sponge = KeccakSponge::<136>::new();
    sponge.absorb(data);
    sponge.finalize(0x01);
    let mut out = [0; 32];
    sponge.squeeze(&mut out);
    out
}

/// Where a verifier's Keccak-256 comes from: one call, one contiguous slice.
pub trait Keccak256 {
    fn keccak256(&self, data: &[u8]) -> [u8; 32];
}

/// [`keccak256`].
#[derive(Clone, Copy, Debug, Default)]
pub struct HostKeccak;

impl Keccak256 for HostKeccak {
    fn keccak256(&self, data: &[u8]) -> [u8; 32] {
        keccak256(data)
    }
}

/// Digit `i` of `cw`: bits `i * log2_w ..` of the bytes read as one little-endian number.
fn digit(cw: &[u8], i: usize, log2_w: usize) -> u8 {
    let bit = i * log2_w;
    let lo = u16::from(cw[bit / 8]);
    let hi = cw.get(bit / 8 + 1).map_or(0, |&b| u16::from(b));
    (((lo | hi << 8) >> (bit % 8)) & ((1 << log2_w) - 1)) as u8
}

/// The digits of an `n`-byte codeword and their sum.
pub fn digits_of(profile: Profile, cw: &[u8]) -> ([u8; MAX_CHAINS], usize) {
    let mut digits = [0; MAX_CHAINS];
    let mut sum = 0;
    for (i, d) in digits.iter_mut().enumerate().take(profile.chains()) {
        *d = digit(&cw[..profile.n()], i, profile.log2_w());
        sum += usize::from(*d);
    }
    (digits, sum)
}

/// `Keccak256(address(MsgBind, leaf, 0, 0) || seed || root || salt || msg)`, all 32 bytes.
fn bind_digest<H: Keccak256>(
    h: &H,
    profile: Profile,
    seed: &[u8],
    root: &[u8],
    leaf: u32,
    salt: &[u8],
    msg: &[u8; 32],
) -> [u8; 32] {
    let n = profile.n();
    let mut buf = [0u8; 16 + 3 * MAX_N + 32];
    buf[..16].copy_from_slice(&address(profile, Role::MsgBind, leaf, 0, 0));
    buf[16..16 + n].copy_from_slice(seed);
    buf[16 + n..16 + 2 * n].copy_from_slice(root);
    buf[16 + 2 * n..16 + 3 * n].copy_from_slice(salt);
    buf[16 + 3 * n..16 + 3 * n + 32].copy_from_slice(msg);
    h.keccak256(&buf[..16 + 3 * n + 32])
}

/// The digits a signature with this leaf, salt and counter must open, or `None` when they do not
/// add up to the profile's sum. `seed`, `root` and `salt` are `n` bytes.
pub fn codeword<H: Keccak256>(
    h: &H,
    profile: Profile,
    seed: &[u8],
    root: &[u8],
    leaf: u32,
    salt: &[u8],
    ctr: u32,
    msg: &[u8; 32],
) -> Option<[u8; MAX_CHAINS]> {
    let n = profile.n();
    let bind = bind_digest(h, profile, seed, root, leaf, salt, msg);
    let mut buf = [0u8; 16 + MAX_N + 32];
    buf[..16].copy_from_slice(&address(profile, Role::Grind, leaf, 0, ctr));
    buf[16..16 + n].copy_from_slice(seed);
    buf[16 + n..16 + n + 32].copy_from_slice(&bind);
    let (digits, sum) = digits_of(profile, &h.keccak256(&buf[..16 + n + 32]));
    (sum == profile.target_sum()).then_some(digits)
}

/// Walk chain `chain` of `leaf` for `count` steps from step `start`: `out` is `node` after them.
pub fn chain_steps<H: Keccak256>(
    h: &H,
    profile: Profile,
    seed: &[u8],
    leaf: u32,
    chain: u32,
    start: usize,
    count: usize,
    node: &[u8],
    out: &mut [u8],
) {
    let n = profile.n();
    let mut buf = [0u8; 16 + 2 * MAX_N];
    buf[..16].copy_from_slice(&address(profile, Role::ChainStep, leaf, chain, 0));
    buf[16..16 + n].copy_from_slice(seed);
    buf[16 + n..16 + 2 * n].copy_from_slice(node);
    for step in start..start + count {
        buf[12..16].copy_from_slice(&(step as u32).to_le_bytes());
        let mut next = h.keccak256(&buf[..16 + 2 * n]);
        buf[16 + n..16 + 2 * n].copy_from_slice(&next[..n]);
        volatile_fill(&mut next, 0);
    }
    out.copy_from_slice(&buf[16 + n..16 + 2 * n]);
    volatile_fill(&mut buf, 0);
}

/// The leaf of `leaf`: one call over its `chains * n` bytes of chain ends.
pub(crate) fn leaf_digest<H: Keccak256>(h: &H, profile: Profile, seed: &[u8], leaf: u32, tips: &[u8]) -> [u8; 32] {
    let n = profile.n();
    let mut buf = [0u8; 16 + MAX_N + MAX_CHAINS * MAX_N];
    buf[..16].copy_from_slice(&address(profile, Role::TipFold, leaf, 0, 0));
    buf[16..16 + n].copy_from_slice(seed);
    buf[16 + n..16 + n + tips.len()].copy_from_slice(tips);
    h.keccak256(&buf[..16 + n + tips.len()])
}

/// The parent at `level + 1`, position `parent`, of two `n`-byte children.
fn tree_node<H: Keccak256>(
    h: &H,
    profile: Profile,
    seed: &[u8],
    level: u32,
    parent: u32,
    left: &[u8],
    right: &[u8],
) -> [u8; 32] {
    let n = profile.n();
    let mut buf = [0u8; 16 + 3 * MAX_N];
    buf[..16].copy_from_slice(&address(profile, Role::Tree, 0, level, parent));
    buf[16..16 + n].copy_from_slice(seed);
    buf[16 + n..16 + 2 * n].copy_from_slice(left);
    buf[16 + 2 * n..16 + 3 * n].copy_from_slice(right);
    h.keccak256(&buf[..16 + 3 * n])
}

/// The receiver: the leaf `sig` signs `msg` with under `(seed, root)`, or `None`. It checks the
/// three lengths, that the leaf is in the tree, that the counter is below the profile's limit,
/// that the digits add up to the profile's sum, and that the chains and the path end in `root`.
pub fn verify_wire_with<H: Keccak256>(
    h: &H,
    profile: Profile,
    seed: &[u8],
    root: &[u8],
    msg: &[u8; 32],
    sig: &[u8],
) -> Option<u32> {
    let n = profile.n();
    if seed.len() != n || root.len() != n || sig.len() != profile.wire_bytes() {
        return None;
    }
    let lb = profile.leaf_bytes();
    let leaf = if lb == 0 { 0 } else { u32::from_le_bytes(sig[..4].try_into().ok()?) };
    let ctr = u32::from_le_bytes(sig[lb..lb + 4].try_into().ok()?);
    if (leaf as usize) >= profile.capacity() || ctr >= profile.grind_limit() {
        return None;
    }
    let digits = codeword(h, profile, seed, root, leaf, &sig[lb + 4..lb + 4 + n], ctr, msg)?;

    let chains = profile.chains();
    let mut tips = [0u8; MAX_CHAINS * MAX_N];
    for c in 0..chains {
        let d = usize::from(digits[c]);
        let at = profile.chains_off() + c * n;
        let (node, tip) = (&sig[at..at + n], &mut tips[c * n..(c + 1) * n]);
        chain_steps(h, profile, seed, leaf, c as u32, d, profile.w() - 1 - d, node, tip);
    }
    let mut cur = leaf_digest(h, profile, seed, leaf, &tips[..chains * n]);
    for level in 0..profile.height() {
        let at = profile.path_off() + level * n;
        let (sibling, idx) = (&sig[at..at + n], leaf >> level);
        cur = if idx & 1 == 0 {
            tree_node(h, profile, seed, level as u32, idx >> 1, &cur[..n], sibling)
        } else {
            tree_node(h, profile, seed, level as u32, idx >> 1, sibling, &cur[..n])
        };
    }
    ct_eq_bytes(&cur[..n], root).then_some(leaf)
}

/// [`verify_wire_with`] the host's Keccak-256.
pub fn verify_wire(profile: Profile, seed: &[u8], root: &[u8], msg: &[u8; 32], sig: &[u8]) -> Option<u32> {
    verify_wire_with(&HostKeccak, profile, seed, root, msg, sig)
}

/// `seed (n) || root (n)` under a profile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    pub profile: Profile,
    pub seed: Vec<u8>,
    pub root: Vec<u8>,
}

impl PublicKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.seed[..], &self.root[..]].concat()
    }

    pub fn from_bytes(profile: Profile, raw: &[u8]) -> Option<Self> {
        let n = profile.n();
        (raw.len() == 2 * n).then(|| Self { profile, seed: raw[..n].to_vec(), root: raw[n..].to_vec() })
    }

    /// [`verify_wire`] under this key.
    pub fn verify(&self, msg: &[u8; 32], sig: &[u8]) -> Option<u32> {
        verify_wire(self.profile, &self.seed, &self.root, msg, sig)
    }
}

/// A public key and the tree its signatures take their paths from. Nothing here is secret.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyMaterial {
    pub public: PublicKey,
    /// Leaves below this have chains; the others are [`Role::UnassignedLeaf`] digests no signature
    /// opens.
    pub active_leaves: usize,
    /// Levels below the root, which lives in `public`. Each node has `n` bytes.
    levels: Vec<Vec<u8>>,
}

impl KeyMaterial {
    /// The tree over `leaves` (`n` bytes each, at most the profile's capacity), filled up with
    /// unassigned leaves.
    pub fn from_leaves(profile: Profile, seed: &[u8], leaves: &[u8]) -> Option<Self> {
        let n = profile.n();
        let active_leaves = leaves.len() / n;
        if seed.len() != n || !leaves.len().is_multiple_of(n) || active_leaves == 0 || active_leaves > profile.capacity() {
            return None;
        }
        let mut level = leaves.to_vec();
        for leaf in active_leaves..profile.capacity() {
            let mut buf = [0u8; 16 + MAX_N];
            buf[..16].copy_from_slice(&address(profile, Role::UnassignedLeaf, leaf as u32, 0, 0));
            buf[16..16 + n].copy_from_slice(seed);
            level.extend_from_slice(&keccak256(&buf[..16 + n])[..n]);
        }
        let mut levels = Vec::with_capacity(profile.height());
        for l in 0..profile.height() {
            let mut next = Vec::with_capacity(level.len() / 2);
            for (parent, pair) in level.chunks_exact(2 * n).enumerate() {
                let node = tree_node(&HostKeccak, profile, seed, l as u32, parent as u32, &pair[..n], &pair[n..]);
                next.extend_from_slice(&node[..n]);
            }
            levels.push(core::mem::replace(&mut level, next));
        }
        let public = PublicKey { profile, seed: seed.to_vec(), root: level };
        Some(Self { public, active_leaves, levels })
    }

    /// The siblings of `leaf` from the bottom up, `height * n` bytes.
    pub fn auth_path(&self, leaf: u32) -> Vec<u8> {
        let n = self.public.profile.n();
        let mut path = Vec::with_capacity(self.public.profile.height() * n);
        for level in 0..self.public.profile.height() {
            let sibling = ((leaf >> level) ^ 1) as usize;
            path.extend_from_slice(&self.levels[level][sibling * n..(sibling + 1) * n]);
        }
        path
    }
}

/// The start of chain `chain` of `leaf`: `Keccak256(address(Prf, leaf, chain, 0) || seed ||
/// secret)` cut to `n` bytes.
pub(crate) fn chain_base(profile: Profile, seed: &[u8], secret: &[u8; 32], leaf: u32, chain: u32, out: &mut [u8]) {
    let n = profile.n();
    let mut buf = [0u8; 16 + MAX_N + 32];
    buf[..16].copy_from_slice(&address(profile, Role::Prf, leaf, chain, 0));
    buf[16..16 + n].copy_from_slice(seed);
    buf[16 + n..16 + n + 32].copy_from_slice(secret);
    let mut digest = keccak256(&buf[..16 + n + 32]);
    out.copy_from_slice(&digest[..n]);
    volatile_fill(&mut buf, 0);
    volatile_fill(&mut digest, 0);
}

/// The public seed and the two secrets a 32-byte key secret stands for under `profile`: the
/// chains' secret and the salts' key.
pub(crate) fn derive(profile: Profile, secret: &[u8; 32]) -> (Vec<u8>, SecretBytes<32>, SecretBytes<32>) {
    let id = [profile.id()];
    let seed = cshake256_framed_32(TAG_SEED, &[&id, secret])[..profile.n()].to_vec();
    (
        seed,
        SecretBytes::new(cshake256_framed_32(TAG_CHAINS, &[&id, secret])),
        SecretBytes::new(cshake256_framed_32(TAG_SALT_KEY, &[&id, secret])),
    )
}

/// The leaf digest of `leaf` (`n` bytes into `out`) from the chains' secret.
pub(crate) fn secret_leaf(profile: Profile, seed: &[u8], chains_secret: &[u8; 32], leaf: u32, out: &mut [u8]) {
    let n = profile.n();
    let mut tips = [0u8; MAX_CHAINS * MAX_N];
    let mut base = [0u8; MAX_N];
    for c in 0..profile.chains() {
        chain_base(profile, seed, chains_secret, leaf, c as u32, &mut base[..n]);
        let tip = &mut tips[c * n..(c + 1) * n];
        chain_steps(&HostKeccak, profile, seed, leaf, c as u32, 0, profile.w() - 1, &base[..n], tip);
    }
    volatile_fill(&mut base, 0);
    out.copy_from_slice(&leaf_digest(&HostKeccak, profile, seed, leaf, &tips[..profile.chains() * n])[..n]);
}

/// The key a 32-byte secret stands for, with chains for the first `active_leaves` leaves.
pub fn keygen(profile: Profile, secret: &[u8; 32], active_leaves: usize) -> Option<KeyMaterial> {
    if active_leaves == 0 || active_leaves > profile.capacity() {
        return None;
    }
    let n = profile.n();
    let (seed, chains_secret, _) = derive(profile, secret);
    let mut leaves = vec![0u8; active_leaves * n];
    for (leaf, out) in leaves.chunks_exact_mut(n).enumerate() {
        secret_leaf(profile, &seed, &chains_secret, leaf as u32, out);
    }
    KeyMaterial::from_leaves(profile, &seed, &leaves)
}

/// The salt of the signature of `msg` at `leaf`, `n` bytes.
pub(crate) fn salt_for(profile: Profile, salt_key: &[u8; 32], leaf: u32, msg: &[u8; 32]) -> [u8; 32] {
    let mut salt = cshake256_framed_32(TAG_SALT, &[salt_key, &leaf.to_le_bytes(), msg]);
    salt[profile.n()..].fill(0);
    salt
}

/// What a latch record holds for a release: with the record's epoch (the leaf) and salt it names
/// one message and one counter, hence one codeword.
pub fn release_binding(msg: &[u8; 32], ctr: u32) -> [u8; 32] {
    cshake256_framed_32(TAG_RELEASE, &[msg, &ctr.to_le_bytes()])
}

/// The search for a counter whose digits add up to the profile's sum. The grind input is one rate
/// block with the counter in the high half of lane 1, so a try is one permutation.
pub struct Grinder {
    profile: Profile,
    base: [u64; 25],
}

impl Grinder {
    pub fn new(public: &PublicKey, leaf: u32, salt: &[u8], msg: &[u8; 32]) -> Self {
        let (profile, n) = (public.profile, public.profile.n());
        let bind = bind_digest(&HostKeccak, profile, &public.seed, &public.root, leaf, &salt[..n], msg);
        let mut block = [0u8; 136];
        block[..16].copy_from_slice(&address(profile, Role::Grind, leaf, 0, 0));
        block[16..16 + n].copy_from_slice(&public.seed);
        block[16 + n..16 + n + 32].copy_from_slice(&bind);
        block[16 + n + 32] = 0x01;
        block[135] ^= 0x80;
        let mut base = [0u64; 25];
        for (lane, bytes) in base.iter_mut().zip(block.as_chunks::<8>().0) {
            *lane = u64::from_le_bytes(*bytes);
        }
        Self { profile, base }
    }

    /// The smallest counter below the profile's limit that works, and its digits.
    pub fn grind(&self) -> Option<(u32, [u8; MAX_CHAINS])> {
        for ctr in 0..self.profile.grind_limit() {
            let mut st = self.base;
            st[1] ^= u64::from(ctr) << 32;
            keccak_f1600(&mut st);
            let mut cw = [0u8; 32];
            for (bytes, lane) in cw.as_chunks_mut::<8>().0.iter_mut().zip(st) {
                *bytes = lane.to_le_bytes();
            }
            let (digits, sum) = digits_of(self.profile, &cw);
            if sum == self.profile.target_sum() {
                return Some((ctr, digits));
            }
        }
        None
    }
}

/// Where a signer keeps which leaf is bound to which message.
pub trait LeafLog {
    type Error;

    fn load(&self) -> Result<BeltLatchState, Self::Error>;

    /// Store `state`, returning only once it would survive a power loss and is the floor a
    /// reopening of the log is held to.
    fn persist(&mut self, state: &BeltLatchState) -> Result<(), Self::Error>;
}

/// A log that lives as long as the value: for tests, and for a caller that stores the state itself.
impl LeafLog for BeltLatchState {
    type Error = core::convert::Infallible;

    fn load(&self) -> Result<BeltLatchState, Self::Error> {
        Ok(*self)
    }

    fn persist(&mut self, state: &BeltLatchState) -> Result<(), Self::Error> {
        *self = *state;
        Ok(())
    }
}

/// An [`FsBeltWal`](crate::FsBeltWal) and where its checkpoints are kept off its disk: `keep` is
/// called with the checkpoint of every write before that write counts as stored, which is what
/// `Dsig.Crypto.BeltLatch.one_message_per_epoch` asks of the floor.
#[cfg(feature = "std")]
pub struct KeptWal<K: FnMut(crate::LedgerCheckpoint) -> Result<(), crate::WalError>> {
    pub wal: crate::FsBeltWal,
    pub keep: K,
}

#[cfg(feature = "std")]
impl<K: FnMut(crate::LedgerCheckpoint) -> Result<(), crate::WalError>> LeafLog for KeptWal<K> {
    type Error = crate::WalError;

    fn load(&self) -> Result<BeltLatchState, Self::Error> {
        self.wal.load()
    }

    fn persist(&mut self, state: &BeltLatchState) -> Result<(), Self::Error> {
        self.wal.sync_persist(state)?;
        // A retry can return an in-flight opening without writing again.
        // Do not let it pass an unacknowledged checkpoint on this handle.
        (self.keep)(self.wal.checkpoint()).map_err(|e| self.wal.fail(e))
    }
}

/// Bind `record` in `log`, whose stored state is `state`: clear what was in flight, then write the
/// record with every leaf up to its own consumed. The two writes are the latch's two moves.
pub(crate) fn bind<L: LeafLog>(log: &mut L, state: &BeltLatchState, record: BeltLatchRecord) -> Result<Option<BeltLatchState>, L::Error> {
    let Some(next) = BeltLatchState::latched(record) else {
        return Ok(None);
    };
    if state.has_in_flight {
        log.persist(&BeltLatchState::idle_at(state.next_epoch))?;
    }
    log.persist(&next)?;
    Ok(Some(next))
}

/// Why no signature was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignError<E> {
    /// The log could not be read or written; nothing was released.
    Log(E),
    /// Every leaf with chains is consumed.
    Exhausted,
    /// No counter below the profile's limit gives the sum.
    GrindExhausted,
    /// The signature made did not verify; its leaf is consumed.
    SelfCheck,
}

/// A signature and the leaf it used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Signed {
    pub leaf: u32,
    pub wire: Vec<u8>,
}

/// A salt, the counter found for it and the digits.
type Prepared = ([u8; 32], u32, [u8; MAX_CHAINS]);

/// One holder of a whole key.
pub struct Signer<L: LeafLog> {
    key: KeyMaterial,
    chains_secret: SecretBytes<32>,
    salt_key: SecretBytes<32>,
    log: L,
}

impl<L: LeafLog> Signer<L> {
    /// The signer of [`keygen`]`(profile, secret, active_leaves)` over `log`. A new key takes a
    /// log at its genesis; a reopened one continues after the leaves its log has consumed.
    pub fn new(profile: Profile, secret: &[u8; 32], active_leaves: usize, log: L) -> Option<Self> {
        let key = keygen(profile, secret, active_leaves)?;
        let (_, chains_secret, salt_key) = derive(profile, secret);
        Some(Self { key, chains_secret, salt_key, log })
    }

    pub fn key(&self) -> &KeyMaterial {
        &self.key
    }

    pub fn log(&self) -> &L {
        &self.log
    }

    pub fn into_log(self) -> L {
        self.log
    }

    /// Sign `msg` with the next leaf. The leaf, the message and the counter are stored in the log
    /// before any secret node is computed. Asked again for the message a crash interrupted, it
    /// returns the same bytes at the same leaf; any other message takes a new leaf.
    pub fn sign(&mut self, msg: &[u8; 32]) -> Result<Signed, SignError<L::Error>> {
        let state = self.log.load().map_err(SignError::Log)?;
        if state.has_in_flight && state.record.epoch < self.key.active_leaves as u64 {
            // The salt is a function of the leaf and the message, so it tells a retry apart before
            // the counter is searched again.
            let leaf = state.record.epoch as u32;
            if ct_eq_bytes(&state.record.retry_salt, &salt_for(self.key.public.profile, &self.salt_key, leaf, msg)) {
                let (salt, ctr, digits) = self.prepare(leaf, msg)?;
                if ct_eq_bytes(&state.record.msg_digest, &release_binding(msg, ctr)) {
                    return self.assemble(leaf, ctr, &salt, &digits, msg);
                }
            }
        }
        if state.next_epoch >= self.key.active_leaves as u64 {
            return Err(SignError::Exhausted);
        }
        let leaf = state.next_epoch as u32;
        let (salt, ctr, digits) = self.prepare(leaf, msg)?;
        let record = BeltLatchRecord { epoch: state.next_epoch, msg_digest: release_binding(msg, ctr), retry_salt: salt };
        bind(&mut self.log, &state, record).map_err(SignError::Log)?.ok_or(SignError::Exhausted)?;
        self.assemble(leaf, ctr, &salt, &digits, msg)
    }

    fn prepare(&self, leaf: u32, msg: &[u8; 32]) -> Result<Prepared, SignError<L::Error>> {
        let salt = salt_for(self.key.public.profile, &self.salt_key, leaf, msg);
        let (ctr, digits) =
            Grinder::new(&self.key.public, leaf, &salt, msg).grind().ok_or(SignError::GrindExhausted)?;
        Ok((salt, ctr, digits))
    }

    fn assemble(
        &self,
        leaf: u32,
        ctr: u32,
        salt: &[u8; 32],
        digits: &[u8; MAX_CHAINS],
        msg: &[u8; 32],
    ) -> Result<Signed, SignError<L::Error>> {
        let (profile, seed) = (self.key.public.profile, &self.key.public.seed[..]);
        let n = profile.n();
        let mut nodes = vec![0u8; profile.chains() * n];
        let mut base = [0u8; MAX_N];
        for (c, node) in nodes.chunks_exact_mut(n).enumerate() {
            chain_base(profile, seed, &self.chains_secret, leaf, c as u32, &mut base[..n]);
            chain_steps(&HostKeccak, profile, seed, leaf, c as u32, 0, usize::from(digits[c]), &base[..n], node);
        }
        volatile_fill(&mut base, 0);
        let wire = assemble_wire(&self.key, leaf, ctr, &salt[..n], &nodes);
        match self.key.public.verify(msg, &wire) {
            Some(found) if found == leaf => Ok(Signed { leaf, wire }),
            _ => Err(SignError::SelfCheck),
        }
    }
}

/// `leaf || ctr || salt || nodes || path`, the leaf absent at height 0.
pub(crate) fn assemble_wire(key: &KeyMaterial, leaf: u32, ctr: u32, salt: &[u8], nodes: &[u8]) -> Vec<u8> {
    let profile = key.public.profile;
    let mut wire = Vec::with_capacity(profile.wire_bytes());
    if profile.height() > 0 {
        wire.extend_from_slice(&leaf.to_le_bytes());
    }
    wire.extend_from_slice(&ctr.to_le_bytes());
    wire.extend_from_slice(salt);
    wire.extend_from_slice(nodes);
    wire.extend_from_slice(&key.auth_path(leaf));
    wire
}

#[cfg(test)]
mod tests;
