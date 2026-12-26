// SPDX-License-Identifier: AGPL-3.0-or-later
//! Experimental split-key fuzzy detection for ShieldedPay, following the
//! multi-server approach of <https://eprint.iacr.org/2025/2072>. This ring
//! construction has its own parameters and has no audited security level.
//!
//! Publish only [`MultiKeyFmdPublicKey::fmd_detect_tag`] in the directory.
//! Resolve and authenticate the full public key before flagging. Use a fresh
//! master per epoch, and send each detection key privately to a different
//! operator. A flag travels alongside a DRGDISC2 frame, never inside it.
//! The flag seed is [`note_flag_seed`] of the note plaintext that the frame
//! encrypts, so the recipient recovers it by opening the note and the frame
//! carries no extra field. Use [`FmdTag::flag_with_seed`] and [`ServerDetectionKey::test_for`] with the same
//! [`payment_digest`]. Keep the intersection and subsequent fetches private.
//! Giving a mirror the wallet's separate DRGDISC2 hint key or directory ID
//! can let it filter further. Only give it a [`ServerDetectionKey`].
//! After a hit, authenticate the note and check [`FmdTag::verify_sender`]
//! with the recomputed seed before reacting. A mirror cannot make that check.
//! The pads are keyed by the public key, so a mirror also accepts a flag that
//! anyone holding the public key moved to another payment, and it reads no
//! share but its own. Never expose a mirror's test as a reaction oracle.
//!
//! With independent uniform foreign residuals, gamma bits admit 1/2^gamma
//! unrelated frames. Colluding mirrors can intersect their results. A mirror
//! can inspect the residual, so honest residuals are dithered over the entire
//! safe interval. For a fixed error the two guard strips cost 2*GUARD/width
//! in statistical distance from uniform inside the bucket (1/16384 at three
//! bits). This is not perfect detection ambiguity. The model in
//! `Dsig.Crypto.PqMultiKeyFmd` separates deterministic completeness from
//! conditional privacy bounds. It supplies no concrete hardness or active
//! security guarantee. Version 2 keys, pins and flags must be regenerated. An untrusted
//! mirror can omit matches. Require complete, aligned epoch replies and
//! retain a full-scan recovery path.

#![forbid(unsafe_code)]

use alloc::vec;
use alloc::vec::Vec;
use dsig_field::keccak::TurboShake256;
#[cfg(feature = "std")]
use rand::{CryptoRng, RngCore};
use subtle::ConstantTimeEq;
use zeroize::Zeroizing;

/// Four independent three-bit tests. The client expects one false hit per 4096.
pub const SHIELDED_PAY_GAMMAS: [u8; 4] = [3; 4];
pub const MAX_SERVERS: usize = 32;
pub const MAX_GAMMA: u8 = 8;
const N: usize = 2048;
const VECTOR_BYTES: usize = 4 * N;
const GUARD: u32 = 8 * N as u32;
const PK_MAGIC: &[u8; 8] = b"DRGFMDK2";
const TAG_MAGIC: &[u8; 8] = b"DRGFMDF2";
const DK_MAGIC: &[u8; 8] = b"DRGFMDD2";
const UNBOUND: [u8; 32] = [0; 32];

fn valid_schedule(gammas: &[u8]) -> bool {
    (2..=MAX_SERVERS).contains(&gammas.len()) && gammas.iter().all(|g| (1..=MAX_GAMMA).contains(g))
}

// Each label has one input layout with fixed-sized fields, or one encoded object.
fn xof(label: &[u8], parts: &[&[u8]]) -> TurboShake256 {
    let mut h = TurboShake256::new(0x1f);
    h.absorb(b"DRG/FMD/v2/").absorb(label).absorb(&[0]);
    for part in parts {
        h.absorb(part);
    }
    h
}

fn hash(label: &[u8], parts: &[&[u8]]) -> [u8; 32] {
    xof(label, parts).digest32()
}

fn encode_words(out: &mut Vec<u8>, v: &[u32]) {
    for x in v {
        out.extend_from_slice(&x.to_le_bytes());
    }
}

fn decode_words(bytes: &[u8]) -> Vec<u32> {
    bytes
        .chunks_exact(4)
        .map(|b| u32::from_le_bytes(b.try_into().unwrap()))
        .collect()
}

fn header_hash(u: &[u32]) -> [u8; 32] {
    let mut h = xof(b"header", &[]);
    for &x in u {
        h.absorb_u32(x);
    }
    h.digest32()
}

// CBD_2, low nibble first, as in mlkem. Keep signed coefficients in two's complement.
fn short(label: &[u8], seed: &[u8; 32]) -> Zeroizing<Vec<u32>> {
    let mut buf = Zeroizing::new([0u8; N / 2]);
    xof(label, &[seed]).squeeze(&mut *buf);
    let mut out = Zeroizing::new(Vec::with_capacity(N));
    for &b in buf.iter() {
        for x in [b, b >> 4] {
            out.push((x & 3).count_ones().wrapping_sub(((x >> 2) & 3).count_ones()));
        }
    }
    out
}

// q = 2^32. In R_q = Z_q[X]/(X^N+1), A x = a(X) x(X^-1) is symmetric.
// Store both signs consecutively. Column j is the contiguous slice starting
// at j. The product uses fixed addresses and wrapping u32 operations throughout,
// including negative CBD coefficients. No signed lift or centered reduction.
struct Matrix(Vec<u32>);

impl Matrix {
    fn new(rho: &[u8; 32]) -> Self {
        let mut bytes = vec![0; VECTOR_BYTES];
        xof(b"matrix", &[rho]).squeeze(&mut bytes);
        let mut a = decode_words(&bytes);
        a.reserve_exact(N);
        for i in 0..N {
            a.push(a[i].wrapping_neg());
        }
        Self(a)
    }

    fn apply(&self, x: &[u32], e: &[u32]) -> Vec<u32> {
        debug_assert_eq!((x.len(), e.len()), (N, N));
        let mut out = e.to_vec();
        for (j, &coefficient) in x.iter().enumerate() {
            for (y, &a) in out.iter_mut().zip(&self.0[j..j + N]) {
                *y = y.wrapping_add(a.wrapping_mul(coefficient));
            }
        }
        out
    }
}

fn dot(a: &[u32], b: &[u32]) -> u32 {
    debug_assert_eq!(a.len(), N);
    debug_assert_eq!(b.len(), N);
    a.iter()
        .zip(b)
        .fold(0u32, |acc, (&x, &y)| acc.wrapping_add(x.wrapping_mul(y)))
}

/// Bind the sidecar to an epoch, pool and exact DRGDISC2 frame. Supply the
/// resulting digest to mirrors in the same ordered snapshot as the flags.
pub fn payment_digest(pool_home: &[u8; 32], epoch: u64, frame: &[u8]) -> [u8; 32] {
    hash(b"DRGPOOL5/DRGDISC2", &[pool_home, &epoch.to_le_bytes(), frame])
}

/// The flag seed of a payment: a digest of the note plaintext that its DRGDISC2 frame encrypts.
/// The plaintext must hold a secret that only the sender and the recipient know (a DRGPOOL5 note
/// has a 192-bit salt). Whoever learns the plaintext can recompute the flag and name its recipient.
pub fn note_flag_seed(note_plaintext: &[u8]) -> Zeroizing<[u8; 32]> {
    Zeroizing::new(hash(b"note-seed", &[note_plaintext]))
}

// Prehash the complete public pad context once. The mirror needs only
// this per-index digest, never the directory pin or another secret.
fn mask_key(pk: &MultiKeyFmdPublicKey, index: u8) -> [u8; 32] {
    hash(b"mask-key", &[&pk.digest, &[pk.gammas.len() as u8], &pk.gammas, &[index]])
}

fn pad(key: &[u8; 32], header: &[u8; 32], payment: &[u8; 32]) -> u32 {
    xof(b"pad", &[key, header, payment]).squeeze_u64() as u32
}

fn dither(coins: &[u8; 32], index: u8, gamma: u8) -> u32 {
    let width = 1u32 << (32 - gamma);
    let mut rng = xof(b"dither", &[coins, &[index]]);
    loop {
        let d = rng.squeeze_u64() as u32 & (width - 1);
        if (GUARD..width - GUARD).contains(&d) {
            return d;
        }
    }
}

/// Keep the independent 256-bit epoch seed in the wallet. Never use the note key.
pub struct MultiKeyFmdSecret {
    root: Zeroizing<[u8; 32]>,
    gammas: Vec<u8>,
}

impl MultiKeyFmdSecret {
    /// Reject single-server schedules and rates outside the supported range.
    pub fn from_seed(root: &[u8; 32], gammas: &[u8]) -> Option<Self> {
        valid_schedule(gammas).then(|| Self {
            root: Zeroizing::new(*root),
            gammas: gammas.to_vec(),
        })
    }

    #[cfg(feature = "std")]
    pub fn from_rng<R: RngCore + CryptoRng>(rng: &mut R, gammas: &[u8]) -> Option<Self> {
        let mut seed = Zeroizing::new([0u8; 32]);
        rng.fill_bytes(&mut *seed);
        Self::from_seed(&seed, gammas)
    }

    fn rho(&self) -> [u8; 32] {
        hash(b"rho", &[&*self.root, &[self.gammas.len() as u8], &self.gammas])
    }

    fn subkey(&self, label: &[u8], index: u8) -> Zeroizing<[u8; 32]> {
        Zeroizing::new(hash(label, &[&*self.root, &[self.gammas.len() as u8], &self.gammas, &[index]]))
    }

    pub fn detection_key(&self, m: usize) -> Option<ServerDetectionKey> {
        self.gammas.get(m)?;
        self.key_for(&self.public_key(), m)
    }

    /// Expand the common public key just once when provisioning all mirrors.
    pub fn detection_keys(&self) -> Vec<ServerDetectionKey> {
        let pk = self.public_key();
        (0..self.gammas.len()).map(|m| self.key_for(&pk, m).unwrap()).collect()
    }

    fn key_for(&self, pk: &MultiKeyFmdPublicKey, m: usize) -> Option<ServerDetectionKey> {
        let gamma = *self.gammas.get(m)?;
        let index = m as u8;
        let seed = self.subkey(b"secret", index);
        Some(ServerDetectionKey {
            count: self.gammas.len() as u8,
            index,
            gamma,
            mask: mask_key(pk, index),
            s: short(b"s", &seed),
            seed,
        })
    }

    /// Validate authenticated replies against the expected snapshot and record count.
    /// None means retry or recover by scanning. The caller authenticates the
    /// operator for each index. Shape checks cannot detect deliberate omissions.
    pub fn intersect_epoch(&self, snapshot: &[u8; 32], records: usize, replies: &[MirrorReply]) -> Option<Vec<usize>> {
        if replies.len() != self.gammas.len() {
            return None;
        }
        let mut seen = [false; MAX_SERVERS];
        let mut rows = Vec::with_capacity(replies.len());
        for reply in replies {
            if reply.server >= replies.len()
                || seen[reply.server]
                || reply.snapshot != *snapshot
                || reply.records != records
                || reply.words.len() != records.div_ceil(64)
                || (records % 64 != 0 && reply.words.last()? >> (records % 64) != 0)
            {
                return None;
            }
            seen[reply.server] = true;
            rows.push(reply.words.as_slice());
        }
        Some(intersect_server_bitsets(&rows))
    }

    pub fn public_key(&self) -> MultiKeyFmdPublicKey {
        let rho = self.rho();
        let a = Matrix::new(&rho);
        let t = (0..self.gammas.len())
            .map(|m| {
                let s = short(b"s", &self.subkey(b"secret", m as u8));
                let e = short(b"e", &self.subkey(b"error", m as u8));
                a.apply(&s, &e)
            })
            .collect();
        MultiKeyFmdPublicKey::new(rho, self.gammas.clone(), a, t)
    }
}

/// One 32-byte matrix seed, the rate schedule, and one public vector per server.
/// The expanded public matrix and digest are caches, excluded from the wire.
pub struct MultiKeyFmdPublicKey {
    rho: [u8; 32],
    gammas: Vec<u8>,
    a: Matrix,
    t: Vec<Vec<u32>>,
    digest: [u8; 32],
}

impl MultiKeyFmdPublicKey {
    fn new(rho: [u8; 32], gammas: Vec<u8>, a: Matrix, t: Vec<Vec<u32>>) -> Self {
        let mut pk = Self {
            rho,
            gammas,
            a,
            t,
            digest: [0; 32],
        };
        pk.digest = hash(b"directory", &[&pk.to_bytes()]);
        pk
    }

    /// The 32-byte `RoutedCapSlot::ShieldedPay` directory field. Never copy it into a flag.
    pub fn fmd_detect_tag(&self) -> [u8; 32] {
        self.digest
    }

    pub fn gammas(&self) -> &[u8] {
        &self.gammas
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(41 + self.t.len() * (1 + VECTOR_BYTES));
        out.extend_from_slice(PK_MAGIC);
        out.push(self.t.len() as u8);
        out.extend_from_slice(&self.gammas);
        out.extend_from_slice(&self.rho);
        for row in &self.t {
            encode_words(&mut out, row);
        }
        out
    }

    /// Verify the pinned directory digest and canonical lengths before matrix expansion.
    pub fn from_bytes(bytes: &[u8], fmd_detect_tag: &[u8; 32]) -> Option<Self> {
        let (&count, rest) = bytes.strip_prefix(PK_MAGIC)?.split_first()?;
        let count = count as usize;
        if count > MAX_SERVERS || rest.len() != 32 + count * (1 + VECTOR_BYTES) {
            return None;
        }
        let (gammas, rest) = rest.split_at(count);
        if !valid_schedule(gammas) || hash(b"directory", &[bytes]) != *fmd_detect_tag {
            return None;
        }
        let rho = rest[..32].try_into().ok()?;
        let t = rest[32..].chunks_exact(VECTOR_BYTES).map(decode_words).collect();
        Some(Self {
            rho,
            gammas: gammas.to_vec(),
            a: Matrix::new(&rho),
            t,
            digest: *fmd_detect_tag,
        })
    }
}

/// A bit per entry in a canonical ordered epoch snapshot, low bit first.
pub struct MirrorReply {
    pub server: usize,
    pub snapshot: [u8; 32],
    pub records: usize,
    pub words: Vec<u64>,
}

/// One mirror's capability. Contains only that index's seed and public pad information.
pub struct ServerDetectionKey {
    count: u8,
    index: u8,
    gamma: u8,
    mask: [u8; 32],
    seed: Zeroizing<[u8; 32]>,
    s: Zeroizing<Vec<u32>>,
}

impl ServerDetectionKey {
    /// Transmit only over an authenticated confidential channel.
    pub fn to_bytes(&self) -> Zeroizing<[u8; 75]> {
        let mut out = Zeroizing::new([0u8; 75]);
        out[..8].copy_from_slice(DK_MAGIC);
        out[8..11].copy_from_slice(&[self.count, self.index, self.gamma]);
        out[11..43].copy_from_slice(&self.mask);
        out[43..].copy_from_slice(&*self.seed);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let body = bytes.strip_prefix(DK_MAGIC)?;
        if body.len() != 67 {
            return None;
        }
        let (count, index, gamma) = (body[0], body[1], body[2]);
        if !(2..=MAX_SERVERS).contains(&(count as usize)) || index >= count || !(1..=MAX_GAMMA).contains(&gamma) {
            return None;
        }
        let mask = body[3..35].try_into().ok()?;
        let seed = Zeroizing::new(body[35..].try_into().ok()?);
        Some(Self {
            count,
            index,
            gamma,
            mask,
            s: short(b"s", &seed),
            seed,
        })
    }

    /// Build a reply for a complete snapshot of flags and payment digests.
    /// Other schedule sizes occupy their original positions as misses.
    pub fn scan_epoch<'a>(
        &self,
        snapshot: [u8; 32],
        entries: impl IntoIterator<Item = (&'a FmdTag, &'a [u8; 32])>,
    ) -> Option<MirrorReply> {
        Some(self.scan(snapshot, entries.into_iter().map(|(tag, payment)| self.test_for(tag, payment))))
    }

    /// Scan wire entries without losing the index of a malformed flag.
    pub fn scan_epoch_bytes<'a>(
        &self,
        snapshot: [u8; 32],
        entries: impl IntoIterator<Item = (&'a [u8], &'a [u8; 32])>,
    ) -> MirrorReply {
        self.scan(snapshot, entries.into_iter().map(|(bytes, payment)| {
            FmdTag::from_bytes(bytes).is_some_and(|tag| self.test_for(&tag, payment))
        }))
    }

    fn scan(&self, snapshot: [u8; 32], hits: impl Iterator<Item = bool>) -> MirrorReply {
        let mut words = Vec::new();
        let mut records = 0;
        for hit in hits {
            if records % 64 == 0 {
                words.push(0);
            }
            words[records / 64] |= u64::from(hit) << (records % 64);
            records += 1;
        }
        MirrorReply {
            server: self.index as usize,
            snapshot,
            records,
            words,
        }
    }

    pub fn test(&self, tag: &FmdTag) -> bool {
        self.test_for(tag, &UNBOUND)
    }

    /// One dot product and the high gamma bits of the unmasked residual.
    pub fn test_for(&self, tag: &FmdTag, payment: &[u8; 32]) -> bool {
        if tag.u.len() != N || tag.v.len() != self.count as usize {
            return false;
        }
        let v = tag.v[self.index as usize];
        let residual = v
            .wrapping_sub(pad(&self.mask, &tag.header, payment))
            .wrapping_sub(dot(&self.s, &tag.u));
        bool::from((residual >> (32 - self.gamma)).ct_eq(&0))
    }
}

/// Shared header u = Aᵀr + f, plus one 32-bit syndrome per server.
/// The header digest is recomputed on decode and never trusted from the wire.
pub struct FmdTag {
    u: Vec<u32>,
    v: Vec<u32>,
    header: [u8; 32],
}

impl FmdTag {
    #[cfg(feature = "std")]
    pub fn flag<R: RngCore + CryptoRng>(pk: &MultiKeyFmdPublicKey, rng: &mut R) -> Self {
        Self::flag_for(pk, &UNBOUND, rng)
    }

    /// Mirror-only convenience. This discards the seed. For a verifiable
    /// payment, encrypt a fresh seed first and call `flag_with_seed`.
    #[cfg(feature = "std")]
    pub fn flag_for<R: RngCore + CryptoRng>(pk: &MultiKeyFmdPublicKey, payment: &[u8; 32], rng: &mut R) -> Self {
        let mut seed = Zeroizing::new([0u8; 32]);
        rng.fill_bytes(&mut *seed);
        Self::flag_with_seed(pk, payment, &seed)
    }

    /// For callers supplying entropy directly. Use a fresh unpredictable seed for every frame.
    pub fn flag_with_seed(pk: &MultiKeyFmdPublicKey, payment: &[u8; 32], seed: &[u8; 32]) -> Self {
        let coins = Zeroizing::new(hash(b"coins", &[seed, &pk.digest, payment]));
        let r = short(b"r", &coins);
        let u = pk.a.apply(&r, &short(b"f", &coins));
        let header = header_hash(&u);
        let v =
            pk.t.iter()
                .enumerate()
                .map(|(m, t)| {
                    let key = mask_key(pk, m as u8);
                    // The public products cancel, leaving d + <r,e_m> - <s_m,f>.
                    // CBD_2 bounds each product by 4, hence the total error by 8*N.
                    dot(&r, t)
                        .wrapping_add(pad(&key, &header, payment))
                        .wrapping_add(dither(&coins, m as u8, pk.gammas[m]))
                })
                .collect();
        Self { u, v, header }
    }

    /// Recompute the flag from the seed of the authenticated plaintext ([`note_flag_seed`]) and
    /// compare the entire canonical flag: the header and the share of every mirror, under this
    /// public key, its schedule and this payment.
    pub fn verify_sender(&self, pk: &MultiKeyFmdPublicKey, payment: &[u8; 32], seed: &[u8; 32]) -> bool {
        let expected = Self::flag_with_seed(pk, payment, seed);
        bool::from(expected.to_bytes().ct_eq(&self.to_bytes()))
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(9 + VECTOR_BYTES + 4 * self.v.len());
        out.extend_from_slice(TAG_MAGIC);
        out.push(self.v.len() as u8);
        encode_words(&mut out, &self.u);
        encode_words(&mut out, &self.v);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let (&count, rest) = bytes.strip_prefix(TAG_MAGIC)?.split_first()?;
        let count = count as usize;
        if !(2..=MAX_SERVERS).contains(&count) || rest.len() != VECTOR_BYTES + 4 * count {
            return None;
        }
        let u = decode_words(&rest[..VECTOR_BYTES]);
        let v = decode_words(&rest[VECTOR_BYTES..]);
        Some(Self {
            header: header_hash(&u),
            u,
            v,
        })
    }
}

/// Intersect aligned reply words locally, bit 0 first, in increasing record order.
/// Empty input or inconsistent lengths yield no indices. Validate mirror count,
/// epoch, lengths and zero padding before treating a response as complete.
pub fn intersect_server_bitsets(replies: &[&[u64]]) -> Vec<usize> {
    let Some((first, rest)) = replies.split_first() else {
        return Vec::new();
    };
    if rest.iter().any(|row| row.len() != first.len()) {
        return Vec::new();
    }
    let mut hits = Vec::new();
    for (word, &bits) in first.iter().enumerate() {
        let mut common = rest.iter().fold(bits, |bits, row| bits & row[word]);
        while common != 0 {
            hits.push(word * 64 + common.trailing_zeros() as usize);
            common &= common - 1;
        }
    }
    hits
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use crate::mlkem1024;
    use rand::{SeedableRng, rngs::StdRng};

    fn keys(sk: &MultiKeyFmdSecret) -> Vec<ServerDetectionKey> {
        sk.detection_keys().iter()
            .map(|dk| {
                let bytes = dk.to_bytes();
                ServerDetectionKey::from_bytes(&bytes[..]).unwrap()
            })
            .collect()
    }

    #[test]
    fn independent_schoolbook_kat_and_directory_pin() {
        // Independently generated with TurboSHAKE256 and the schoolbook matrix
        // A[i,j] = (i+j < N ? 1 : -1) * a[(i+j) % N], without an NTT.
        let sk = MultiKeyFmdSecret::from_seed(&[7; 32], &SHIELDED_PAY_GAMMAS).unwrap();
        let pk = sk.public_key();
        let pin = pk.fmd_detect_tag();
        assert_eq!(
            pin.as_slice(),
            crate::hex("3c386a4511c6f375b48625e1d97ffd5dad53c8f0e5f96ddea604f1f2aa2d1d48")
        );
        let mut bytes = pk.to_bytes();
        assert_eq!(bytes.len(), 32813);
        let resolved = MultiKeyFmdPublicKey::from_bytes(&bytes, &pin).unwrap();
        assert_eq!(resolved.gammas(), SHIELDED_PAY_GAMMAS);
        for pos in [0, 8, 9, 13, 45, bytes.len() - 1] {
            bytes[pos] ^= 1;
            assert!(MultiKeyFmdPublicKey::from_bytes(&bytes, &pin).is_none());
            bytes[pos] ^= 1;
        }

        let tag = FmdTag::flag_with_seed(&resolved, &UNBOUND, &[9; 32]).to_bytes();
        assert_eq!(tag.len(), 8217);
        assert_eq!(
            hash(b"kat", &[&tag]).as_slice(),
            crate::hex("cc66ee3d658e6855da34e70435bd3b5c96acdb44729e705b3fbe8aa405b92e66")
        );
        assert!(!tag.windows(32).any(|w| w == pin || w == pk.rho));
        let decoded = FmdTag::from_bytes(&tag).unwrap();
        assert!(keys(&sk).iter().all(|dk| dk.test(&decoded)));
        assert_eq!(decoded.to_bytes(), tag);
    }

    #[test]
    fn zero_false_negatives_and_cross_server_key_isolation() {
        let mut rng = StdRng::from_seed([43; 32]);
        for gammas in [&[1, 8][..], &[1, 2, 3, 4, 5, 6, 7, 8], &SHIELDED_PAY_GAMMAS] {
            let sk = MultiKeyFmdSecret::from_rng(&mut rng, gammas).unwrap();
            let pk = sk.public_key();
            let mirrors = keys(&sk);
            assert!(sk.detection_key(mirrors.len()).is_none());
            for (m, dk) in mirrors.iter().enumerate() {
                let exported = dk.to_bytes();
                assert!(!exported.windows(32).any(|w| w == *sk.root));
                for other in &mirrors[..m] {
                    assert_ne!(*other.s, *dk.s);
                    assert_ne!(other.mask, dk.mask);
                    assert!(!exported.windows(32).any(|w| w == *other.seed));
                }
            }
            let mut cross_hits = 0;
            for _ in 0..256 {
                let tag = FmdTag::flag(&pk, &mut rng);
                for (m, dk) in mirrors.iter().enumerate() {
                    assert!(dk.test(&tag));
                    // Keep the correct public pad and slot. Only exchange the short secret.
                    let other = &mirrors[(m + 1) % mirrors.len()];
                    let x = tag.v[m]
                        .wrapping_sub(pad(&dk.mask, &tag.header, &UNBOUND))
                        .wrapping_sub(dot(&other.s, &tag.u));
                    cross_hits += usize::from(x >> (32 - dk.gamma) == 0);
                }
            }
            assert!(cross_hits > 0 && cross_hits < 256 * mirrors.len() / 2);
        }
    }

    #[test]
    fn empirical_foreign_rates_and_local_intersection() {
        const N_FLAGS: usize = 4096;
        const WALLETS: usize = 256;
        let mut rng = StdRng::from_seed([23; 32]);
        let sender = MultiKeyFmdSecret::from_rng(&mut rng, &SHIELDED_PAY_GAMMAS).unwrap();
        let pk = sender.public_key();
        let matching = keys(&sender);
        let flags: Vec<_> = (0..N_FLAGS).map(|_| FmdTag::flag(&pk, &mut rng)).collect();
        for tag in &flags {
            assert!(matching.iter().all(|dk| dk.test(tag)));
        }
        let mut totals = [0usize; 4];
        let mut combined = 0;
        for _ in 0..WALLETS {
            let wallet = MultiKeyFmdSecret::from_rng(&mut rng, &SHIELDED_PAY_GAMMAS).unwrap();
            let mut replies = [[0u64; N_FLAGS / 64]; 4];
            for (m, dk) in keys(&wallet).iter().enumerate() {
                for (i, tag) in flags.iter().enumerate() {
                    if dk.test(tag) {
                        replies[m][i / 64] |= 1 << (i % 64);
                        totals[m] += 1;
                    }
                }
            }
            combined += intersect_server_bitsets(&replies.each_ref().map(|r| r.as_slice())).len();
        }
        println!(
            "{} foreign trials, mirrors {totals:?}, intersection {combined}",
            WALLETS * N_FLAGS
        );
        // Expect 131072 at each server, 256 locally. Wide deterministic regression bounds.
        assert!(totals.iter().all(|&x| x.abs_diff(WALLETS * N_FLAGS / 8) <= 2400));
        assert!((176..=336).contains(&combined));
    }

    #[test]
    fn payment_binding_and_candidate_only_mlkem_opening() {
        let mut rng = StdRng::from_seed([33; 32]);
        let sk = MultiKeyFmdSecret::from_rng(&mut rng, &SHIELDED_PAY_GAMMAS).unwrap();
        let pk = sk.public_key();
        let foreign = MultiKeyFmdSecret::from_rng(&mut rng, &SHIELDED_PAY_GAMMAS)
            .unwrap()
            .public_key();
        let mirrors = keys(&sk);
        let note_key = mlkem1024::MlKem1024DecapsKey::from_rng(&mut rng);
        let (ct, ss) = mlkem1024::encapsulate_with_rng(note_key.encapsulation_key(), &mut rng).unwrap();
        let mut entries = Vec::new();
        let mut cts = Vec::new();
        for i in 0..130 {
            let mut frame = [0; mlkem1024::CT_BYTES];
            rng.fill_bytes(&mut frame);
            if i == 65 {
                frame = ct;
            }
            let payment = payment_digest(&[6; 32], 10, &frame);
            let tag = if i == 65 {
                // Here the test note carries the seed through the KEM shared secret.
                FmdTag::flag_with_seed(&pk, &payment, &hash(b"test-note-seed", &[&ss]))
            } else {
                FmdTag::flag_for(&foreign, &payment, &mut rng)
            };
            let wire = tag.to_bytes();
            let parsed = FmdTag::from_bytes(&wire).unwrap();
            if i == 65 {
                let other_epoch = payment_digest(&[6; 32], 11, &frame);
                assert!(!mirrors.iter().all(|dk| dk.test_for(&parsed, &other_epoch)));
            }
            entries.push((parsed, payment));
            cts.push(frame);
        }
        let snapshot = [51; 32];
        let mut replies: Vec<_> = mirrors
            .iter()
            .map(|dk| dk.scan_epoch(snapshot, entries.iter().map(|(t, d)| (t, d))).unwrap())
            .collect();
        replies.reverse();
        let hits = sk.intersect_epoch(&snapshot, cts.len(), &replies).unwrap();
        assert!(sk.intersect_epoch(&snapshot, 129, &replies).is_none());
        assert!(sk.intersect_epoch(&[1; 32], 130, &replies).is_none());
        assert!(sk.intersect_epoch(&snapshot, 130, &replies[..3]).is_none());
        replies[0].server = 1;
        assert!(sk.intersect_epoch(&snapshot, 130, &replies).is_none());
        replies[0].server = 3;
        replies[0].words[2] |= 4;
        assert!(sk.intersect_epoch(&snapshot, 130, &replies).is_none());
        replies[0].words.pop();
        assert!(sk.intersect_epoch(&snapshot, 130, &replies).is_none());
        assert!(hits.len() < 5);
        let opened: Vec<_> = hits
            .into_iter()
            .filter(|&i| {
                let recovered = note_key.decapsulate(&cts[i]).unwrap();
                recovered == ss && entries[i].0.verify_sender(&pk, &entries[i].1, &hash(b"test-note-seed", &[&recovered]))
            })
            .collect();
        assert_eq!(opened, [65]);
    }

    #[test]
    fn cbd2_worst_case_and_bucket_boundaries() {
        let sk = MultiKeyFmdSecret::from_seed(&[1; 32], &[1, MAX_GAMMA]).unwrap();
        let a = Matrix::new(&sk.rho());
        let pos = vec![2; N];
        let neg = vec![(-2i32) as u32; N];
        for mut dk in keys(&sk) {
            dk.s.copy_from_slice(&pos);
            let width = 1u32 << (32 - dk.gamma);
            for (e, f, d, want) in [(&pos, &neg, width - GUARD - 1, width - 1), (&neg, &pos, GUARD, 0)] {
                let u = a.apply(&pos, f);
                let t = a.apply(&dk.s, e);
                let header = header_hash(&u);
                let offset = dot(&pos, &t).wrapping_add(d);
                assert_eq!(offset.wrapping_sub(dot(&dk.s, &u)), want);
                let v = offset.wrapping_add(pad(&dk.mask, &header, &UNBOUND));
                let mut tag = FmdTag {
                    u,
                    header,
                    v: vec![v; 2],
                };
                assert!(dk.test(&tag));
                tag.v[dk.index as usize] = if want == 0 {
                    v.wrapping_sub(1)
                } else {
                    v.wrapping_add(1)
                };
                assert!(!dk.test(&tag));
            }
        }
    }

    #[test]
    fn schedule_separates_keys_and_recipient_recomputes_every_share() {
        let sk = MultiKeyFmdSecret::from_seed(&[5; 32], &[3, 4]).unwrap();
        let pk = sk.public_key();
        let seed = [8; 32];
        let payment = [9; 32];
        let tag = FmdTag::flag_with_seed(&pk, &payment, &seed);
        assert!(tag.verify_sender(&pk, &payment, &seed));
        assert!(!tag.verify_sender(&pk, &[0; 32], &seed));
        assert!(!tag.verify_sender(&pk, &payment, &[0; 32]));
        for rates in [&[3, 5][..], &[3, 4, 5]] {
            let other = MultiKeyFmdSecret::from_seed(&[5; 32], rates).unwrap();
            assert_ne!(sk.rho(), other.rho());
            for label in [&b"secret"[..], b"error"] {
                assert_ne!(*sk.subkey(label, 0), *other.subkey(label, 0));
            }
            assert!(!tag.verify_sender(&other.public_key(), &payment, &seed));
        }
        let bytes = tag.to_bytes();
        for i in [9, 9 + VECTOR_BYTES, bytes.len() - 1] {
            let mut changed = bytes.clone();
            changed[i] ^= 1;
            assert!(!FmdTag::from_bytes(&changed).unwrap().verify_sender(&pk, &payment, &seed));
        }
    }

    #[test]
    fn mirrors_accept_a_moved_or_reshared_flag_and_the_recipient_check_refuses_it() {
        let sk = MultiKeyFmdSecret::from_seed(&[11; 32], &SHIELDED_PAY_GAMMAS).unwrap();
        let pk = sk.public_key();
        let mirrors = keys(&sk);
        let note = [12u8; 96];
        let seed = note_flag_seed(&note);
        assert_ne!(*seed, *note_flag_seed(&[13u8; 96]));
        let paid = payment_digest(&[6; 32], 10, b"the frame of the payment");
        let tag = FmdTag::flag_with_seed(&pk, &paid, &seed);
        assert!(mirrors.iter().all(|dk| dk.test_for(&tag, &paid)));
        assert!(tag.verify_sender(&pk, &paid, &seed));

        // The public key is enough to move a flag to another frame: each share changes by the
        // difference of two public pads. Every mirror accepts the result at the new payment.
        let other = payment_digest(&[6; 32], 10, b"another frame");
        let moved = FmdTag {
            u: tag.u.clone(),
            header: tag.header,
            v: tag
                .v
                .iter()
                .enumerate()
                .map(|(m, v)| {
                    let key = mask_key(&pk, m as u8);
                    v.wrapping_sub(pad(&key, &tag.header, &paid))
                        .wrapping_add(pad(&key, &tag.header, &other))
                })
                .collect(),
        };
        assert!(mirrors.iter().all(|dk| dk.test_for(&moved, &other)));
        assert!(!moved.verify_sender(&pk, &other, &seed));
        assert!(!moved.verify_sender(&pk, &paid, &seed));

        // A mirror reads its own share only: another mirror's share can be anything.
        let mut reshared = FmdTag::from_bytes(&tag.to_bytes()).unwrap();
        reshared.v[1] = reshared.v[1].wrapping_add(1 << 31);
        assert!(mirrors[0].test_for(&reshared, &paid));
        assert!(!mirrors[1].test_for(&reshared, &paid));
        assert!(!reshared.verify_sender(&pk, &paid, &seed));
    }

    #[test]
    fn mixed_epoch_retains_malformed_positions_and_later_hits() {
        let sk = MultiKeyFmdSecret::from_seed(&[3; 32], &[3, 3]).unwrap();
        let dk = sk.detection_key(0).unwrap();
        let good = FmdTag::flag_with_seed(&sk.public_key(), &UNBOUND, &[1; 32]);
        let other = MultiKeyFmdSecret::from_seed(&[3; 32], &[3, 3, 3]).unwrap();
        let wrong = FmdTag::flag_with_seed(&other.public_key(), &UNBOUND, &[1; 32]);
        let entries = [&good, &wrong, &good].map(|t| (t, &UNBOUND));
        let reply = dk.scan_epoch([2; 32], entries).unwrap();
        assert_eq!((reply.records, reply.words), (3, vec![5]));
        let g = good.to_bytes();
        let w = wrong.to_bytes();
        let reply = dk.scan_epoch_bytes([2; 32], (0..66).map(|i| {
            let bytes = match i { 0 | 65 => &g[..], 63 => &w[..], _ => &g[1..] };
            (bytes, &UNBOUND)
        }));
        assert_eq!((reply.records, reply.words), (66, vec![1, 2]));
    }

    #[test]
    fn malformed_inputs_and_word_boundaries() {
        assert_eq!(
            intersect_server_bitsets(&[&[!0, 5, 7], &[1 << 63, 3, 6], &[!0, !0, 4]]),
            [63, 64, 130]
        );
        assert!(intersect_server_bitsets(&[]).is_empty());
        assert!(intersect_server_bitsets(&[&[1], &[]]).is_empty());
        for g in [&[][..], &[3], &[0, 3], &[3, 9], &[1; MAX_SERVERS + 1]] {
            assert!(MultiKeyFmdSecret::from_seed(&[1; 32], g).is_none());
        }
        let sk = MultiKeyFmdSecret::from_seed(&[7; 32], &SHIELDED_PAY_GAMMAS).unwrap();
        let dk = sk.detection_key(0).unwrap();
        let mut secret = dk.to_bytes();
        secret[9] = secret[8];
        assert!(ServerDetectionKey::from_bytes(&secret[..]).is_none());
        let pk = sk.public_key();
        let mut buf = FmdTag::flag_with_seed(&pk, &UNBOUND, &[99; 32]).to_bytes();
        assert!(FmdTag::from_bytes(&buf[..buf.len() - 1]).is_none());
        buf.push(0);
        assert!(FmdTag::from_bytes(&buf).is_none());
        buf.truncate(buf.len() - 5);
        buf[8] = 3;
        assert!(!dk.test(&FmdTag::from_bytes(&buf).unwrap()));
    }
}
