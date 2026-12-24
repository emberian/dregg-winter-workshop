// SPDX-License-Identifier: AGPL-3.0-or-later
//! A piece as its collection has it, and what its holder has of it. A wallet reads these with its keys, and needs neither the programs nor the proofs.

use dsig_field::keccak::shake256_parts;
use dsig_realcrypto::mlkem_diversified::{ADDRESS_BYTES, Address as Payee, CT_BYTES, Wallet, encapsulate};
use dreggference_wire::pool5::pool5_owner_root;

use crate::bushel_host::digest50;

/// The guests' own picture and hashes.
#[path = "../../../../../../rvlift/guests/src/art.rs"]
#[allow(dead_code)]
pub mod art;

use art::CANVAS_WORDS;

type Digest = [u8; 50];
type Hash = [u8; 32];
type Words4 = [u64; 4];

pub fn words4(b: &Hash) -> Words4 {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

pub fn bytes4(w: &Words4) -> Hash {
    std::array::from_fn(|i| w[i / 8].to_le_bytes()[i % 8])
}

pub fn digest(d: &art::Digest) -> Digest {
    std::array::from_fn(|i| d[i / 8].to_le_bytes()[i % 8])
}

/// The programs that draw pieces.
pub const KINDS: [art::Kind; 3] = [art::Kind::Agate, art::Kind::Bloom, art::Kind::Weave];

/// A piece, as its collection has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record {
    /// Which of the programs drew it: the place in [`KINDS`].
    pub kind: u8,
    /// Of the picture in the clear.
    pub art: Digest,
    pub traits: Digest,
    /// Of the encrypted picture.
    pub cipher: Digest,
    /// Of the key it is encrypted under.
    pub content: Digest,
    /// The picture was shown at the mint; otherwise its encryption was.
    pub shown: bool,
    pub holder: Digest,
    pub moves: u64,
}

/// Bytes of a [`Record`] and of an [`Envelope`].
pub const RECORD_BYTES: usize = 5 * 50 + 10;
pub const ENVELOPE_BYTES: usize = CT_BYTES + 72;

impl Record {
    pub fn from_bytes(b: &[u8; RECORD_BYTES]) -> Option<Self> {
        let d = |at: usize| -> Digest { b[at..at + 50].try_into().expect("50 bytes") };
        let moves = u64::from_le_bytes(b[251..259].try_into().expect("8 bytes"));
        (b[200] < 2 && usize::from(b[259]) < KINDS.len()).then(|| Record { kind: b[259], art: d(0), traits: d(50), cipher: d(100), content: d(150), shown: b[200] == 1, holder: d(201), moves })
    }

    pub fn write(&self, b: &mut Vec<u8>) {
        [&self.art, &self.traits, &self.cipher, &self.content].into_iter().for_each(|d| b.extend(d));
        b.push(self.shown as u8);
        b.extend(self.holder);
        b.extend(self.moves.to_le_bytes());
        b.push(self.kind);
    }

    pub fn leaf(&self) -> Digest {
        let tail = [&[self.kind, self.shown as u8][..], &self.holder, &self.moves.to_le_bytes()].concat();
        digest50(b"solana-squared.collection.piece/v1", &[&self.art, &self.traits, &self.cipher, &self.content, &tail])
    }
}

/// What a piece's holder is given: the encapsulation to their address, and under its key the content key, the trait word and
/// the traits' salt.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Envelope {
    pub kem: Box<[u8; CT_BYTES]>,
    pub body: [u8; 72],
}

/// An opened envelope: all that its holder needs to see the piece, to prove a trait of it and to move it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Held {
    pub content_key: Words4,
    pub trait_word: u64,
    pub trait_salt: Words4,
    pub guard: Hash,
    pub blind: Words4,
}

/// The blind and the pad of the body, from the encapsulated key.
fn envelope_keys(k: &Hash) -> (Words4, [u8; 72]) {
    let mut out = [0u8; 104];
    shake256_parts(&[b"solana-squared.collection.envelope/v1", k], &mut out);
    (words4(out[..32].try_into().expect("32 bytes")), out[32..].try_into().expect("72 bytes"))
}

impl Envelope {
    pub fn from_bytes(b: &[u8; ENVELOPE_BYTES]) -> Self {
        let (kem, body) = b.split_at(CT_BYTES);
        Envelope { kem: Box::new(kem.try_into().expect("a ciphertext")), body: body.try_into().expect("72 bytes") }
    }

    pub fn write(&self, b: &mut Vec<u8>) {
        b.extend(&self.kem[..]);
        b.extend(self.body);
    }

    /// For the address `to`, from the fresh randomness `m`: the envelope and the holder's tag.
    pub fn seal(to: &Payee, content_key: &Words4, trait_word: u64, trait_salt: &Words4, m: &Hash) -> Result<(Self, Digest), String> {
        let (k, kem) = encapsulate(to, m).map_err(|e| format!("an address: {e:?}"))?;
        let (blind, pad) = envelope_keys(&k);
        let mut body = [0u8; 72];
        body[..32].copy_from_slice(&bytes4(content_key));
        body[32..40].copy_from_slice(&trait_word.to_le_bytes());
        body[40..].copy_from_slice(&bytes4(trait_salt));
        body.iter_mut().zip(pad).for_each(|(b, p)| *b ^= p);
        Ok((Envelope { kem: Box::new(kem), body }, digest(&art::holder(&words4(&to.owner_root()), &blind))))
    }

    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.collection.envelope/v1", &[&self.kem[..], &self.body])
    }

    /// What `wallet`, made with `pk_prf`, was given with the piece `of`. `None` when the envelope is not to an address of the wallet, or
    /// holds anything but what the piece's program committed to.
    pub fn open(&self, wallet: &Wallet, pk_prf: &Hash, of: &Record) -> Option<Held> {
        let (d, k) = wallet.decapsulate(&self.kem)?;
        let (blind, pad) = envelope_keys(&k);
        let body: [u8; 72] = std::array::from_fn(|i| self.body[i] ^ pad[i]);
        let part = |at: usize| words4(body[at..at + 32].try_into().expect("32 bytes"));
        let guard = wallet.guardian_root(&d);
        let held = Held {
            content_key: part(0),
            trait_word: u64::from_le_bytes(body[32..40].try_into().expect("8 bytes")),
            trait_salt: part(40),
            guard,
            blind,
        };
        let owner = words4(&pool5_owner_root(pk_prf, &guard));
        let ok = digest(&art::key_commit(&held.content_key)) == of.content
            && digest(&art::trait_commit(held.trait_word, &held.trait_salt)) == of.traits
            && digest(&art::holder(&owner, &blind)) == of.holder;
        ok.then_some(held)
    }
}

/// The picture of the piece `of`, from its encrypted canvas and the key.
pub fn uncovered(cipher: &[u64; CANVAS_WORDS], key: &Words4, of: &Record) -> Option<Box<[u64; CANVAS_WORDS]>> {
    if digest(&art::cipher_commit(cipher)) != of.cipher {
        return None;
    }
    let mut canvas = Box::new(*cipher);
    art::cipher(key, &mut canvas);
    (digest(&art::art_commit(&canvas)) == of.art).then_some(canvas)
}

impl Held {
    /// The picture, from the encrypted canvas of the piece `of`.
    pub fn picture(&self, cipher: &[u64; CANVAS_WORDS], of: &Record) -> Option<Box<[u64; CANVAS_WORDS]>> {
        uncovered(cipher, &self.content_key, of)
    }
}

/// What a move of a piece is proved from. The holder's wallet makes it when its user has approved the move, and the prover on the same device takes it: it has
/// the spend key.
pub struct MoveJob {
    /// The collection's account, or what stands for it.
    pub account: Digest,
    pub number: u64,
    pub before: Record,
    pub held: Held,
    pub sk: Hash,
    pub to: Payee,
    /// Zero for proofs of 80 bits, one for 128.
    pub level: u8,
    /// Fresh randomness, for the envelope and the proof.
    pub m: Hash,
    pub seed: Hash,
}

/// How a [`MoveJob`] begins.
pub const MOVE_JOB: &[u8; 8] = b"DRGAJOB1";

impl MoveJob {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(4_096);
        b.extend(MOVE_JOB);
        b.extend(self.account);
        b.extend(self.number.to_le_bytes());
        self.before.write(&mut b);
        let h = &self.held;
        [bytes4(&h.content_key), bytes4(&h.trait_salt), h.guard, bytes4(&h.blind), self.sk, self.m, self.seed].iter().for_each(|x| b.extend(x));
        b.extend(h.trait_word.to_le_bytes());
        b.push(self.level);
        b.extend(self.to.0);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; 8 + 50 + 8 + RECORD_BYTES + 7 * 32 + 9 + ADDRESS_BYTES] = b.try_into().ok()?;
        let (account, rest) = b.strip_prefix(MOVE_JOB)?.split_first_chunk::<50>()?;
        let (number, rest) = rest.split_first_chunk::<8>()?;
        let (before, rest) = rest.split_first_chunk::<RECORD_BYTES>()?;
        let (secrets, rest) = rest.split_at(7 * 32);
        let (word, rest) = rest.split_first_chunk::<8>()?;
        let part = |k: usize| -> Hash { secrets[32 * k..32 * (k + 1)].try_into().expect("32 bytes") };
        let held = Held { content_key: words4(&part(0)), trait_word: u64::from_le_bytes(*word), trait_salt: words4(&part(1)), guard: part(2), blind: words4(&part(3)) };
        Some(MoveJob {
            account: *account,
            number: u64::from_le_bytes(*number),
            before: Record::from_bytes(before)?,
            held,
            sk: part(4),
            to: Payee(rest[1..].try_into().ok()?),
            level: rest[0],
            m: part(5),
            seed: part(6),
        })
    }
}

/// The whole picture of a canvas that program `kind` wrote: 128 rows of 128 pixels, `[red, green, blue, 255]` each.
pub fn pixels(kind: u8, canvas: &[u64; CANVAS_WORDS]) -> Vec<[u8; 4]> {
    let (kind, side) = (KINDS[usize::from(kind)], art::SIDE);
    let colour = |i: usize| ((canvas[i / 2] >> (32 * (i % 2))) as u32).to_le_bytes();
    let plane = |p: usize, y: usize| canvas[art::PALETTE_WORDS + 64 * p + y];
    let of = |at: usize| {
        let (x, y) = art::unfold(kind, at % side, at / side);
        colour((0..5).map(|p| ((plane(p, y) >> x) as usize & 1) << p).sum())
    };
    (0..side * side).map(of).collect()
}
