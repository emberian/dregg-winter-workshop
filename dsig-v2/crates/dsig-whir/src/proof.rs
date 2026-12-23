//! Commitments, proofs and their strict canonical encoding.
//!
//! Vectors are `u32` little-endian counts followed by their items, options a `0`/`1` flag,
//! base elements 8 bytes, extension elements 40 bytes, digests [`WhirHash::DIGEST_BYTES`] (50 in
//! the default mode), salts and nonces 32 bytes. Decoding rejects non-canonical field encodings, flags other than `0`/`1`, truncation
//! and trailing bytes; the verifier then checks every count against the parameters.

use crate::merkle::{TurboShake400, WhirHash};
use dsig_field::{Ext5, Fp};

pub const NONCE_BYTES: usize = 32;
pub const SALT_BYTES: usize = 32;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WhirError {
    /// Malformed bytes.
    Encoding,
    /// Claims empty, too many, or with points of the wrong length.
    Claims,
    /// A count in the proof or commitment disagrees with the parameters.
    Shape,
    /// A Merkle opening does not reproduce the root of `round`.
    Merkle { round: usize },
    /// A folded fiber of the last round disagrees with the final polynomial.
    FinalFold,
    /// The final sumcheck claim disagrees with the final polynomial and the weights.
    FinalClaim,
    /// The proof-of-work nonce of `round`'s query challenge does not produce `grind_bits` zero
    /// bits.
    ProofOfWork { round: usize },
    /// The row values of a lifted opening ([`crate::lift`]) do not combine to the claimed value.
    RowClaim,
}

/// The commitment: the root of the initial tree and, in zero-knowledge mode, its nonce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment<H: WhirHash = TurboShake400> {
    pub root: H::Digest,
    pub tree_nonce: Option<[u8; NONCE_BYTES]>,
}

/// One multi-opening: leaf contents for the sorted distinct queried fibers and the siblings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Opening<H: WhirHash = TurboShake400> {
    /// Initial round: `2^k` base values per leaf.
    pub base: Vec<Fp>,
    /// Initial round with zero knowledge: one mask value per leaf; later rounds: `2^k` values
    /// per leaf.
    pub ext: Vec<Ext5>,
    /// Initial round with zero knowledge: one salt per leaf.
    pub salts: Vec<[u8; SALT_BYTES]>,
    pub siblings: Vec<H::Digest>,
}

impl<H: WhirHash> Default for Opening<H> {
    fn default() -> Self {
        Self { base: Vec::new(), ext: Vec::new(), salts: Vec::new(), siblings: Vec::new() }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundProof<H: WhirHash = TurboShake400> {
    /// Every sumcheck polynomial `h(X) = c0 + c1 X + c2 X^2` as `(c0, c2)`; `c1` follows from
    /// the running claim `h(0) + h(1)`.
    pub sumcheck: Vec<[Ext5; 2]>,
    /// Initial round with zero knowledge: `mu = <R, W(r, .)>`.
    pub mask_claim: Option<Ext5>,
    /// Root of the next oracle (absent in the last round).
    pub next_root: Option<H::Digest>,
    pub next_ood: Vec<Ext5>,
    pub opening: Opening<H>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirProof<H: WhirHash = TurboShake400> {
    /// Out-of-domain answers of the committed oracle.
    pub ood: Vec<Ext5>,
    pub rounds: Vec<RoundProof<H>>,
    /// Coefficients of the final polynomial.
    pub final_poly: Vec<Ext5>,
    /// One proof-of-work nonce per round when the schedule grinds, else empty.
    pub pow_nonces: Vec<u64>,
}

/// The trailing proof-of-work section: nothing when `nonces` is empty, else a count and the
/// nonces (so a proof without grinding encodes exactly as before grinding existed).
pub(crate) fn write_nonces(w: &mut Writer, nonces: &[u64]) {
    if !nonces.is_empty() {
        w.len(nonces.len());
        nonces.iter().for_each(|n| w.0.extend_from_slice(&n.to_le_bytes()));
    }
}

/// Reads the section [`write_nonces`] writes, at the end of the input: a present section must
/// hold at least one nonce, so every nonce list has one encoding. It takes everything left, so it
/// is only called last in a `from_bytes` whose input is exactly one proof (a proof inside a larger
/// encoding is a length-prefixed blob, as in `dsig-piop` and `dsig-dark-coord`).
pub(crate) fn read_nonces(r: &mut Reader) -> Result<Vec<u64>, WhirError> {
    if r.0.is_empty() {
        return Ok(Vec::new());
    }
    let n = r.len(8)?;
    if n == 0 {
        return Err(WhirError::Encoding);
    }
    (0..n).map(|_| Ok(u64::from_le_bytes(r.array::<8>()?))).collect()
}

pub(crate) struct Writer(pub(crate) Vec<u8>);

impl Writer {
    pub(crate) fn len(&mut self, n: usize) {
        self.0.extend_from_slice(&u32::try_from(n).expect("length").to_le_bytes());
    }
    pub(crate) fn exts(&mut self, v: &[Ext5]) {
        self.len(v.len());
        v.iter().for_each(|x| self.0.extend_from_slice(&x.to_bytes()));
    }
    pub(crate) fn opt<T>(&mut self, v: &Option<T>, f: impl FnOnce(&mut Self, &T)) {
        self.0.push(v.is_some() as u8);
        if let Some(x) = v {
            f(self, x);
        }
    }
}

pub(crate) struct Reader<'a>(pub(crate) &'a [u8]);

impl<'a> Reader<'a> {
    pub(crate) fn take(&mut self, n: usize) -> Result<&'a [u8], WhirError> {
        if self.0.len() < n {
            return Err(WhirError::Encoding);
        }
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(head)
    }
    pub(crate) fn len(&mut self, item: usize) -> Result<usize, WhirError> {
        let n = u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        // A count can never exceed the remaining bytes.
        if n.checked_mul(item).is_none_or(|b| b > self.0.len()) {
            return Err(WhirError::Encoding);
        }
        Ok(n)
    }
    pub(crate) fn ext(&mut self) -> Result<Ext5, WhirError> {
        Ext5::from_bytes(self.take(40)?.try_into().unwrap()).ok_or(WhirError::Encoding)
    }
    pub(crate) fn exts(&mut self) -> Result<Vec<Ext5>, WhirError> {
        let n = self.len(40)?;
        (0..n).map(|_| self.ext()).collect()
    }
    pub(crate) fn array<const N: usize>(&mut self) -> Result<[u8; N], WhirError> {
        Ok(self.take(N)?.try_into().unwrap())
    }
    pub(crate) fn flag(&mut self) -> Result<bool, WhirError> {
        match self.take(1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(WhirError::Encoding),
        }
    }
    pub(crate) fn digest<H: WhirHash>(&mut self) -> Result<H::Digest, WhirError> {
        Ok(H::digest_from(self.take(H::DIGEST_BYTES)?))
    }
    pub(crate) fn finish(self) -> Result<(), WhirError> {
        if self.0.is_empty() { Ok(()) } else { Err(WhirError::Encoding) }
    }
}

impl<H: WhirHash> Commitment<H> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(self.root.as_ref().to_vec());
        w.opt(&self.tree_nonce, |w, n| w.0.extend_from_slice(n));
        w.0
    }

    /// [`Commitment::from_bytes`] in hash mode `H`.
    pub fn decode(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let root = r.digest::<H>()?;
        let tree_nonce = if r.flag()? { Some(r.array::<NONCE_BYTES>()?) } else { None };
        r.finish()?;
        Ok(Self { root, tree_nonce })
    }
}

impl<H: WhirHash> WhirProof<H> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(Vec::new());
        w.exts(&self.ood);
        w.len(self.rounds.len());
        for round in &self.rounds {
            write_round(&mut w, round);
        }
        w.exts(&self.final_poly);
        write_nonces(&mut w, &self.pow_nonces);
        w.0
    }

    /// [`WhirProof::from_bytes`] in hash mode `H`.
    pub fn decode(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let ood = r.exts()?;
        let rounds_len = r.len(1)?;
        let mut rounds = Vec::with_capacity(rounds_len);
        for _ in 0..rounds_len {
            rounds.push(read_round(&mut r)?);
        }
        let final_poly = r.exts()?;
        let pow_nonces = read_nonces(&mut r)?;
        r.finish()?;
        Ok(Self { ood, rounds, final_poly, pow_nonces })
    }
}

impl Commitment {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        Self::decode(bytes)
    }
}

impl WhirProof {
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        Self::decode(bytes)
    }
}

/// The sumcheck polynomials of a round: a count, then `(c0, c2)` per variable.
pub(crate) fn write_sumcheck(w: &mut Writer, msgs: &[[Ext5; 2]]) {
    w.len(msgs.len());
    for [a, b] in msgs {
        w.0.extend_from_slice(&a.to_bytes());
        w.0.extend_from_slice(&b.to_bytes());
    }
}

pub(crate) fn read_sumcheck(r: &mut Reader) -> Result<Vec<[Ext5; 2]>, WhirError> {
    let n = r.len(80)?;
    (0..n).map(|_| Ok([r.ext()?, r.ext()?])).collect()
}

pub(crate) fn write_opening<H: WhirHash>(w: &mut Writer, o: &Opening<H>) {
    w.len(o.base.len());
    o.base.iter().for_each(|x| w.0.extend_from_slice(&x.to_bytes()));
    w.exts(&o.ext);
    w.len(o.salts.len());
    o.salts.iter().for_each(|s| w.0.extend_from_slice(s));
    w.len(o.siblings.len());
    o.siblings.iter().for_each(|s| w.0.extend_from_slice(s.as_ref()));
}

pub(crate) fn read_opening<H: WhirHash>(r: &mut Reader) -> Result<Opening<H>, WhirError> {
    let n = r.len(8)?;
    let base = (0..n).map(|_| Fp::from_bytes(&r.array::<8>()?).ok_or(WhirError::Encoding)).collect::<Result<_, _>>()?;
    let ext = r.exts()?;
    let n = r.len(SALT_BYTES)?;
    let salts = (0..n).map(|_| r.array::<SALT_BYTES>()).collect::<Result<_, _>>()?;
    let n = r.len(H::DIGEST_BYTES)?;
    let siblings = (0..n).map(|_| r.digest::<H>()).collect::<Result<_, _>>()?;
    Ok(Opening { base, ext, salts, siblings })
}

pub(crate) fn write_round<H: WhirHash>(w: &mut Writer, round: &RoundProof<H>) {
    write_sumcheck(w, &round.sumcheck);
    w.opt(&round.mask_claim, |w, m| w.0.extend_from_slice(&m.to_bytes()));
    w.opt(&round.next_root, |w, d| w.0.extend_from_slice(d.as_ref()));
    w.exts(&round.next_ood);
    write_opening(w, &round.opening);
}

pub(crate) fn read_round<H: WhirHash>(r: &mut Reader) -> Result<RoundProof<H>, WhirError> {
    let sumcheck = read_sumcheck(r)?;
    let mask_claim = if r.flag()? { Some(r.ext()?) } else { None };
    let next_root = if r.flag()? { Some(r.digest::<H>()?) } else { None };
    let next_ood = r.exts()?;
    let opening = read_opening(r)?;
    Ok(RoundProof { sumcheck, mask_claim, next_root, next_ood, opening })
}
