// SPDX-License-Identifier: AGPL-3.0-or-later
//! Envelopes of the entries that a vault's queue hides, and what its key holders do with them. Lean `SolanaSquaredBook/Mempool`; the entries on Solana
//! are `dsig_solana_wire::sealed`'s.
//!
//! **Keys.** A holder has one ML-KEM-768 key and one Ed25519 key, for as long as the vault names it. It never gives a key out. For an entry that has
//! its place on Solana it decapsulates its own part of that envelope and gives out the 32-byte *pad* that this hides its share under
//! ([`Holder::pad`]). A pad is hashed with who signs the entry, with its commitment and with the whole envelope's KEM part, so it opens nothing of
//! another envelope, one that copies parts of this one included. So an order that missed its place, because its transaction was dropped, stays shut; with keys
//! that a stretch of time shares it would be opened with the rest (Lean `unplaced_stays_sealed`).
//!
//! **The envelope.** All of it is made from the key `k` and the message: the shares of `k` (any `t` of `n` give it), the coins of each encapsulation, the
//! hash of each pad and the body. Who has `t` pads has `k`, makes the envelope again and compares ([`Holders::open`]). So whoever opens it reads the same, and one that
//! no key makes is opened by nobody (`opening_is_everyones`, `sender_has_no_choice`).
//!
//! This is the envelope that `pqtr`'s study of an encrypted mempool has as "a pad per ciphertext" (`ef-mempool-a/src/shares.rs`), bound to an entry of the queue.

use dsig_field::keccak::digest50_framed;
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::sealed::{Outcome, commitment, signers_digest};
use ed25519_dalek::{Signer as _, SigningKey};
use libcrux_ml_kem::mlkem768 as kem;
use zeroize::Zeroizing;

use super::evidence::Address;

pub const KEM: usize = 1_088;
pub const KEM_KEY: usize = 1_184;
/// A holder's part: the KEM's ciphertext, its share under its pad, the first 16 bytes of the pad's hash.
pub const PART: usize = KEM + 32 + 16;
/// The body's length is a multiple of this. So an entry shows how long its message is, to 32 bytes: that can tell a transfer from a call.
const BLOCK: usize = 32;

type Bytes32 = [u8; 32];
pub type Pad = Bytes32;

fn hash(label: &[u8], parts: &[&[u8]]) -> Bytes32 {
    digest50_framed(label, parts)[..32].try_into().expect("32 bytes")
}

// GF(2^8) of AES. Shares are of 32 bytes, each byte apart, at the points 1 to n.
fn mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0;
    for _ in 0..8 {
        p ^= a & (b & 1).wrapping_neg();
        a = a << 1 ^ (0x1B & (a >> 7).wrapping_neg());
        b >>= 1;
    }
    p
}

fn inverse(a: u8) -> u8 {
    // a^254.
    (0..6).fold(mul(a, a), |r, _| mul(mul(r, a), mul(r, a)))
}

fn share(k: &Bytes32, coefficients: &[Bytes32], x: u8) -> Zeroizing<Bytes32> {
    let mut s = Zeroizing::new([0; 32]);
    for c in coefficients.iter().rev().chain([k]) {
        s.iter_mut().zip(c).for_each(|(s, c)| *s = mul(*s, x) ^ c);
    }
    s
}

fn combine(points: &[(u8, Bytes32)]) -> Zeroizing<Bytes32> {
    let mut k = Zeroizing::new([0; 32]);
    for (i, (x, s)) in points.iter().enumerate() {
        let w = points.iter().enumerate().filter(|(j, _)| *j != i).fold(1, |w, (_, (y, _))| mul(w, mul(*y, inverse(x ^ y))));
        k.iter_mut().zip(s).for_each(|(k, s)| *k ^= mul(*s, w));
    }
    k
}

/// What an entry shows of its message on Solana.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Shown {
    pub vault: Bytes32,
    /// The digest of who signs it.
    pub signers: Bytes32,
    pub commitment: Bytes32,
    pub envelope: Vec<u8>,
}

/// The holders a vault names, as everybody has them.
#[derive(Clone)]
pub struct Holders {
    /// Their Ed25519 keys, whose root the vault has.
    pub signers: Vec<Address>,
    pub keys: Vec<Box<[u8; KEM_KEY]>>,
    /// How many of them open an envelope.
    pub threshold: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SealError {
    /// The number of holders or the threshold, a key, or a message too long.
    Shape,
    /// Fewer than `t` pads that are this envelope's: nobody can say what it is.
    Short,
}

/// What the pads give of an envelope: its key and message, or that there are none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Read {
    Message { key: Bytes32, message: Vec<u8> },
    None,
}

impl Read {
    pub fn outcome(&self) -> Outcome<'_> {
        match self {
            Read::Message { key, message } => Outcome::Opened { key, message },
            Read::None => Outcome::None,
        }
    }
}

impl Holders {
    fn sound(&self) -> bool {
        let (n, t) = (self.keys.len(), self.threshold);
        n == self.signers.len() && (1..=dsig_solana_wire::sealed::MAX_HOLDERS).contains(&n) && (1..=n).contains(&t)
    }

    /// What every hash of an envelope begins with: the holders, and what the entry shows beside the envelope.
    fn label(&self, vault: &Bytes32, signers: &Bytes32, commitment: &Bytes32) -> Bytes32 {
        let keys: Vec<u8> = self.keys.iter().flat_map(|k| hash(b"solana-squared.holder/v1", &[&k[..]])).collect();
        hash(b"solana-squared.envelope/v1", &[&keys, &[self.keys.len() as u8, self.threshold as u8], vault, signers, commitment])
    }

    /// Seal `message`, which `by` sign, for an entry of `vault`. `key` is fresh and secret.
    pub fn seal(&self, vault: &Bytes32, by: &[Address], key: &Bytes32, message: &[u8]) -> Result<Shown, SealError> {
        let signers = signers_digest(&H, by.as_flattened());
        let commitment = commitment(&H, vault, &signers, key, message);
        let envelope = self.envelope(&self.label(vault, &signers, &commitment), key, message)?;
        Ok(Shown { vault: *vault, signers, commitment, envelope })
    }

    /// The one envelope of the key and the message under a label.
    fn envelope(&self, label: &Bytes32, k: &Bytes32, message: &[u8]) -> Result<Vec<u8>, SealError> {
        if !self.sound() || message.len() > u16::MAX as usize {
            return Err(SealError::Shape);
        }
        let of = |what: &[u8], i: usize| Zeroizing::new(hash(b"solana-squared.envelope-key/v1", &[k, label, what, &(i as u64).to_le_bytes()]));
        let coefficients: Vec<Bytes32> = (1..self.threshold).map(|i| *of(b"share", i)).collect();
        let sent = self.keys.iter().enumerate().map(|(i, key)| {
            let key = kem::MlKem768PublicKey::from(**key);
            kem::validate_public_key(&key).then(|| kem::encapsulate(&key, *of(b"coins", i)))
        });
        let sent: Vec<_> = sent.collect::<Option<_>>().ok_or(SealError::Shape)?;
        let all = kems(sent.iter().map(|(c, _)| c.as_ref()));
        let mut out = Vec::with_capacity(PART * sent.len() + message.len() + 2 + BLOCK);
        for (i, (c, ss)) in sent.iter().enumerate() {
            let (pad, share) = (pad(ss, label, &all, i), share(k, &coefficients, i as u8 + 1));
            out.extend_from_slice(c.as_ref());
            out.extend(share.iter().zip(pad.iter()).map(|(s, p)| s ^ p));
            out.extend_from_slice(&pad_hash(&pad, label, i));
        }
        let mut body = [&(message.len() as u16).to_le_bytes()[..], message].concat();
        body.resize(body.len().next_multiple_of(BLOCK), 0);
        for (i, c) in body.chunks_mut(32).enumerate() {
            c.iter_mut().zip(of(b"body", i).iter()).for_each(|(c, s)| *c ^= s);
        }
        out.extend(body);
        Ok(out)
    }

    /// The parts of an envelope and its body.
    fn parts<'a>(&self, envelope: &'a [u8]) -> Option<(&'a [[u8; PART]], &'a [u8])> {
        let (parts, body) = envelope.split_at_checked(PART * self.keys.len())?;
        Some((parts.as_chunks().0, body))
    }

    /// Read an entry with the pads that holders gave out, each with the holder's place. A pad that is not the one the envelope names is passed over. Whoever has
    /// `t` that are reads the same.
    pub fn open(&self, e: &Shown, pads: &[(usize, Pad)]) -> Result<Read, SealError> {
        // Cut short, it is no envelope, whoever looks.
        let Some((parts, body)) = self.parts(&e.envelope) else { return Ok(Read::None) };
        let label = self.label(&e.vault, &e.signers, &e.commitment);
        let mut points: Vec<(u8, Bytes32)> = Vec::new();
        for (i, pad) in pads {
            let Some(p) = parts.get(*i) else { continue };
            let x = *i as u8 + 1;
            if pad_hash(pad, &label, *i) == p[KEM + 32..] && points.iter().all(|q| q.0 != x) {
                points.push((x, std::array::from_fn(|j| p[KEM + j] ^ pad[j])));
            }
        }
        points.truncate(self.threshold);
        if points.len() < self.threshold {
            return Err(SealError::Short);
        }
        let k = combine(&points);
        let mut plain = body.to_vec();
        for (i, c) in plain.chunks_mut(32).enumerate() {
            let s = hash(b"solana-squared.envelope-key/v1", &[&*k, &label, b"body", &(i as u64).to_le_bytes()]);
            c.iter_mut().zip(s).for_each(|(c, s)| *c ^= s);
        }
        let message = plain.split_first_chunk::<2>().and_then(|(n, m)| m.get(..u16::from_le_bytes(*n) as usize));
        Ok(match message {
            Some(m) if commitment(&H, &e.vault, &e.signers, &k, m) == e.commitment && self.envelope(&label, &k, m)? == e.envelope => {
                Read::Message { key: *k, message: m.to_vec() }
            }
            _ => Read::None,
        })
    }
}

/// The digest of the KEM's ciphertexts, all of them, in order.
fn kems<'a>(all: impl Iterator<Item = &'a [u8]>) -> Bytes32 {
    hash(b"solana-squared.envelope-kems/v1", &all.collect::<Vec<_>>())
}

fn pad(ss: &Bytes32, label: &Bytes32, all: &Bytes32, i: usize) -> Zeroizing<Pad> {
    Zeroizing::new(hash(b"solana-squared.pad/v1", &[ss, label, all, &(i as u64).to_le_bytes()]))
}

fn pad_hash(pad: &Pad, label: &Bytes32, i: usize) -> [u8; 16] {
    hash(b"solana-squared.pad-hash/v1", &[pad, label, &(i as u64).to_le_bytes()])[..16].try_into().expect("16 bytes")
}

/// A key holder.
pub struct Holder {
    pub place: usize,
    signer: SigningKey,
    keys: kem::MlKem768KeyPair,
}

impl Holder {
    /// The holder at `place`, all of whose keys come from one secret.
    pub fn new(place: usize, secret: &Bytes32) -> Self {
        let of = |what: &[u8]| Zeroizing::new(hash(b"solana-squared.holder-key/v1", &[secret, what]));
        let mut seed = Zeroizing::new([0; 64]);
        seed[..32].copy_from_slice(&*of(b"kem-d"));
        seed[32..].copy_from_slice(&*of(b"kem-z"));
        Holder { place, signer: SigningKey::from_bytes(&of(b"signer")), keys: kem::generate_key_pair(*seed) }
    }

    pub fn address(&self) -> Address {
        self.signer.verifying_key().to_bytes()
    }

    pub fn key(&self) -> Box<[u8; KEM_KEY]> {
        Box::new(*self.keys.pk())
    }

    /// The pad of an entry. **To be given out only once the entry's place on Solana is final**, and to no one before. `None` where the envelope has no part for this
    /// holder, or names another pad than the one its key gives: then no key makes the envelope, and this holder can say so.
    pub fn pad(&self, holders: &Holders, e: &Shown) -> Option<Pad> {
        let (parts, _) = holders.parts(&e.envelope)?;
        let label = holders.label(&e.vault, &e.signers, &e.commitment);
        let part = parts.get(self.place)?;
        let c = kem::MlKem768Ciphertext::try_from(&part[..KEM]).ok()?;
        let ss = Zeroizing::new(kem::decapsulate(self.keys.private_key(), &c));
        let pad = pad(&ss, &label, &kems(parts.iter().map(|p| &p[..KEM])), self.place);
        (pad_hash(&pad, &label, self.place) == part[KEM + 32..]).then_some(*pad)
    }

    /// Sign the holders' word ([`dsig_solana_wire::sealed::word`]). A holder signs only outcomes it made itself with [`Holders::open`].
    pub fn sign(&self, word: &[u8]) -> [u8; 64] {
        self.signer.sign(word).to_bytes()
    }
}

/// The holders as everybody has them, of their keys in order.
pub fn holders_of(all: &[Holder], threshold: usize) -> Holders {
    Holders { signers: all.iter().map(Holder::address).collect(), keys: all.iter().map(Holder::key).collect(), threshold }
}

#[cfg(test)]
mod tests {
    use super::*;

    const VAULT: Bytes32 = [9; 32];

    fn three() -> (Vec<Holder>, Holders) {
        let all: Vec<Holder> = (0..3).map(|i| Holder::new(i, &[i as u8 + 1; 32])).collect();
        let h = holders_of(&all, 2);
        (all, h)
    }

    fn pads(all: &[Holder], h: &Holders, e: &Shown) -> Vec<(usize, Pad)> {
        all.iter().filter_map(|x| Some((x.place, x.pad(h, e)?))).collect()
    }

    #[test]
    fn the_field() {
        assert!((1..=255).all(|a| mul(a, inverse(a)) == 1));
        assert_eq!(mul(0x57, 0x83), 0xC1);
    }

    #[test]
    fn any_two_of_three_read_it_and_one_does_not() {
        let (all, h) = three();
        let e = h.seal(&VAULT, &[[7; 32]], &[5; 32], b"pay bob").unwrap();
        assert_eq!(e.envelope.len(), 3 * PART + 32);
        let p = pads(&all, &h, &e);
        let read = Read::Message { key: [5; 32], message: b"pay bob".to_vec() };
        for some in [[p[0], p[1]], [p[2], p[0]], [p[1], p[2]]] {
            assert_eq!(h.open(&e, &some), Ok(read.clone()));
        }
        assert_eq!(h.open(&e, &p[..1]), Err(SealError::Short));
        // A false pad, or one twice, is no second one.
        assert_eq!(h.open(&e, &[p[0], (1, [0; 32]), p[0]]), Err(SealError::Short));
        assert_eq!(h.open(&e, &[(1, [0; 32]), p[0], p[2]]), Ok(read));
    }

    /// The parts of one envelope, in an entry of another sender or another vault, give pads that open nothing of the first; nor does another envelope to
    /// the same holders.
    #[test]
    fn a_pad_is_of_one_envelope() {
        let (all, h) = three();
        let e = h.seal(&VAULT, &[[7; 32]], &[5; 32], b"pay bob").unwrap();
        let thief = Shown { signers: signers_digest(&H, &[8; 32]), ..e.clone() };
        // The holders refuse it: the hashes of its pads are another entry's. What their keys give for it is not the first's either.
        assert!(pads(&all, &h, &thief).is_empty());
        let label = h.label(&thief.vault, &thief.signers, &thief.commitment);
        let (parts, _) = h.parts(&thief.envelope).unwrap();
        let given: Vec<_> = all.iter().map(|x| {
            let ss = kem::decapsulate(x.keys.private_key(), &kem::MlKem768Ciphertext::try_from(&parts[x.place][..KEM]).unwrap());
            (x.place, *pad(&ss, &label, &kems(parts.iter().map(|p| &p[..KEM])), x.place))
        }).collect();
        assert_eq!(h.open(&e, &given), Err(SealError::Short));
        let other = h.seal(&VAULT, &[[7; 32]], &[6; 32], b"pay bob").unwrap();
        assert_eq!(h.open(&e, &pads(&all, &h, &other)), Err(SealError::Short));
    }

    /// A sender that gives one holder a share off the polynomial, or commits to another message than it seals: everybody reads nothing, whichever pads
    /// they have.
    #[test]
    fn an_unsound_envelope_is_read_by_nobody() {
        let (all, h) = three();
        let e = h.seal(&VAULT, &[[7; 32]], &[5; 32], b"pay bob").unwrap();
        let mut bad = e.clone();
        bad.envelope[2 * PART + KEM] ^= 1;
        let p = pads(&all, &h, &bad);
        assert_eq!(p.len(), 3);
        for some in [[p[0], p[1]], [p[2], p[0]], [p[1], p[2]]] {
            assert_eq!(h.open(&bad, &some), Ok(Read::None));
        }
        let signers = e.signers;
        let shown = commitment(&H, &VAULT, &signers, &[5; 32], b"pay eve");
        let lie = Shown { commitment: shown, envelope: h.envelope(&h.label(&VAULT, &signers, &shown), &[5; 32], b"pay bob").unwrap(), ..e.clone() };
        assert_eq!(h.open(&lie, &pads(&all, &h, &lie)), Ok(Read::None));
        assert_eq!(h.open(&Shown { envelope: e.envelope[..100].to_vec(), ..e }, &[]), Ok(Read::None));
    }
}
