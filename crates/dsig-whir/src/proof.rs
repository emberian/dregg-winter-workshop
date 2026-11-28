//! Commitments, proofs and their strict canonical encoding.
//!
//! Vectors are `u32` little-endian counts followed by their items, options a `0`/`1` flag,
//! base elements 8 bytes, extension elements 40 bytes, digests 50 bytes, salts and nonces 32
//! bytes. Decoding rejects non-canonical field encodings, flags other than `0`/`1`, truncation
//! and trailing bytes; the verifier then checks every count against the parameters.

use dsig_field::keccak::{DIGEST_BYTES, Digest};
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
}

/// The commitment: the root of the initial tree and, in zero-knowledge mode, its nonce.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment {
    pub root: Digest,
    pub tree_nonce: Option<[u8; NONCE_BYTES]>,
}

/// One multi-opening: leaf contents for the sorted distinct queried fibers and the siblings.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Opening {
    /// Initial round: `2^k` base values per leaf.
    pub base: Vec<Fp>,
    /// Initial round with zero knowledge: one mask value per leaf; later rounds: `2^k` values
    /// per leaf.
    pub ext: Vec<Ext5>,
    /// Initial round with zero knowledge: one salt per leaf.
    pub salts: Vec<[u8; SALT_BYTES]>,
    pub siblings: Vec<Digest>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RoundProof {
    /// Every sumcheck polynomial `h(X) = c0 + c1 X + c2 X^2` as `(c0, c2)`; `c1` follows from
    /// the running claim `h(0) + h(1)`.
    pub sumcheck: Vec<[Ext5; 2]>,
    /// Initial round with zero knowledge: `mu = <R, W(r, .)>`.
    pub mask_claim: Option<Ext5>,
    /// Root of the next oracle (absent in the last round).
    pub next_root: Option<Digest>,
    pub next_ood: Vec<Ext5>,
    pub opening: Opening,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirProof {
    /// Out-of-domain answers of the committed oracle.
    pub ood: Vec<Ext5>,
    pub rounds: Vec<RoundProof>,
    /// Coefficients of the final polynomial.
    pub final_poly: Vec<Ext5>,
}

struct Writer(Vec<u8>);

impl Writer {
    fn len(&mut self, n: usize) {
        self.0.extend_from_slice(&u32::try_from(n).expect("length").to_le_bytes());
    }
    fn exts(&mut self, v: &[Ext5]) {
        self.len(v.len());
        v.iter().for_each(|x| self.0.extend_from_slice(&x.to_bytes()));
    }
    fn opt<T>(&mut self, v: &Option<T>, f: impl FnOnce(&mut Self, &T)) {
        self.0.push(v.is_some() as u8);
        if let Some(x) = v {
            f(self, x);
        }
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], WhirError> {
        if self.0.len() < n {
            return Err(WhirError::Encoding);
        }
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        Ok(head)
    }
    fn len(&mut self, item: usize) -> Result<usize, WhirError> {
        let n = u32::from_le_bytes(self.take(4)?.try_into().unwrap()) as usize;
        // A count can never exceed the remaining bytes.
        if n.checked_mul(item).is_none_or(|b| b > self.0.len()) {
            return Err(WhirError::Encoding);
        }
        Ok(n)
    }
    fn ext(&mut self) -> Result<Ext5, WhirError> {
        Ext5::from_bytes(self.take(40)?.try_into().unwrap()).ok_or(WhirError::Encoding)
    }
    fn exts(&mut self) -> Result<Vec<Ext5>, WhirError> {
        let n = self.len(40)?;
        (0..n).map(|_| self.ext()).collect()
    }
    fn array<const N: usize>(&mut self) -> Result<[u8; N], WhirError> {
        Ok(self.take(N)?.try_into().unwrap())
    }
    fn flag(&mut self) -> Result<bool, WhirError> {
        match self.take(1)?[0] {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(WhirError::Encoding),
        }
    }
    fn finish(self) -> Result<(), WhirError> {
        if self.0.is_empty() { Ok(()) } else { Err(WhirError::Encoding) }
    }
}

impl Commitment {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(self.root.to_vec());
        w.opt(&self.tree_nonce, |w, n| w.0.extend_from_slice(n));
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let root = r.array::<DIGEST_BYTES>()?;
        let tree_nonce = if r.flag()? { Some(r.array::<NONCE_BYTES>()?) } else { None };
        r.finish()?;
        Ok(Self { root, tree_nonce })
    }
}

impl WhirProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(Vec::new());
        w.exts(&self.ood);
        w.len(self.rounds.len());
        for round in &self.rounds {
            w.len(round.sumcheck.len());
            for [a, b] in &round.sumcheck {
                w.0.extend_from_slice(&a.to_bytes());
                w.0.extend_from_slice(&b.to_bytes());
            }
            w.opt(&round.mask_claim, |w, m| w.0.extend_from_slice(&m.to_bytes()));
            w.opt(&round.next_root, |w, d| w.0.extend_from_slice(d));
            w.exts(&round.next_ood);
            let o = &round.opening;
            w.len(o.base.len());
            o.base.iter().for_each(|x| w.0.extend_from_slice(&x.to_bytes()));
            w.exts(&o.ext);
            w.len(o.salts.len());
            o.salts.iter().for_each(|s| w.0.extend_from_slice(s));
            w.len(o.siblings.len());
            o.siblings.iter().for_each(|s| w.0.extend_from_slice(s));
        }
        w.exts(&self.final_poly);
        w.0
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let ood = r.exts()?;
        let rounds_len = r.len(1)?;
        let mut rounds = Vec::with_capacity(rounds_len);
        for _ in 0..rounds_len {
            let n = r.len(80)?;
            let sumcheck = (0..n).map(|_| Ok([r.ext()?, r.ext()?])).collect::<Result<_, WhirError>>()?;
            let mask_claim = if r.flag()? { Some(r.ext()?) } else { None };
            let next_root = if r.flag()? { Some(r.array::<DIGEST_BYTES>()?) } else { None };
            let next_ood = r.exts()?;
            let n = r.len(8)?;
            let base = (0..n)
                .map(|_| Fp::from_bytes(&r.array::<8>()?).ok_or(WhirError::Encoding))
                .collect::<Result<_, _>>()?;
            let ext = r.exts()?;
            let n = r.len(SALT_BYTES)?;
            let salts = (0..n).map(|_| r.array::<SALT_BYTES>()).collect::<Result<_, _>>()?;
            let n = r.len(DIGEST_BYTES)?;
            let siblings = (0..n).map(|_| r.array::<DIGEST_BYTES>()).collect::<Result<_, _>>()?;
            rounds.push(RoundProof { sumcheck, mask_claim, next_root, next_ood, opening: Opening { base, ext, salts, siblings } });
        }
        let final_poly = r.exts()?;
        r.finish()?;
        Ok(Self { ood, rounds, final_poly })
    }
}
