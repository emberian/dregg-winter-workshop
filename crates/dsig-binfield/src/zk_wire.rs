//! Canonical little-endian encoding of binary-field hiding proofs. Each sequence starts
//! with a 64-bit element count. The decoder consumes the entire input and checks every
//! count against the minimum wire size of its elements before reading the sequence.

use crate::zk_bitpcs::ZkBitProof;
use crate::zk_pcs::{ZkInnerOpening, ZkPcsProof, ZkStage0Opening};
use crate::zk_sumcheck::ZkSumcheckProof;
use crate::{BIN_EXT_BYTES, BinExt};
use dsig_field::keccak::{DIGEST_BYTES, Digest};

trait Wire: Sized {
    const MIN: usize;
    fn write(&self, out: &mut Vec<u8>);
    fn read(input: &mut &[u8]) -> Option<Self>;
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, tail) = input.split_at_checked(n)?;
    *input = tail;
    Some(head)
}

impl Wire for BinExt {
    const MIN: usize = BIN_EXT_BYTES;
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        Some(Self::from_bytes(take(input, Self::MIN)?.try_into().ok()?))
    }
}

impl Wire for Digest {
    const MIN: usize = DIGEST_BYTES;
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self);
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        take(input, Self::MIN)?.try_into().ok()
    }
}

impl<const N: usize> Wire for [BinExt; N] {
    const MIN: usize = N * BIN_EXT_BYTES;
    fn write(&self, out: &mut Vec<u8>) {
        for x in self {
            x.write(out);
        }
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let mut xs = [BinExt::ZERO; N];
        for x in &mut xs {
            *x = BinExt::read(input)?;
        }
        Some(xs)
    }
}

impl<T: Wire> Wire for Vec<T> {
    const MIN: usize = 8;
    fn write(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.len() as u64).to_le_bytes());
        for x in self {
            x.write(out);
        }
    }
    fn read(input: &mut &[u8]) -> Option<Self> {
        let n = usize::try_from(u64::from_le_bytes(take(input, 8)?.try_into().ok()?)).ok()?;
        if n > input.len() / T::MIN {
            return None;
        }
        let mut xs = Vec::new();
        for _ in 0..n {
            xs.push(T::read(input)?);
        }
        Some(xs)
    }
}

macro_rules! fields {
    ($ty:ty, $($field:ident: $ft:ty),+) => {
        impl Wire for $ty {
            const MIN: usize = 0 $(+ <$ft as Wire>::MIN)+;
            fn write(&self, out: &mut Vec<u8>) { $(self.$field.write(out);)+ }
            fn read(input: &mut &[u8]) -> Option<Self> {
                Some(Self { $($field: <$ft as Wire>::read(input)?),+ })
            }
        }
    }
}

fields!(ZkInnerOpening, fibers: Vec<BinExt>, siblings: Vec<Digest>);
fields!(ZkStage0Opening, fibers1: Vec<BinExt>, fibers2: Vec<BinExt>, salts: Vec<BinExt>, siblings: Vec<Digest>);
fields!(ZkPcsProof, mask_claim: BinExt, fold_sumcheck: Vec<[BinExt;2]>, inner_roots: Vec<Digest>,
    final_coeffs: Vec<BinExt>, stage0: ZkStage0Opening, inner: Vec<ZkInnerOpening>);
fields!(ZkBitProof, lanes: [BinExt;64], pcs: ZkPcsProof);
fields!(ZkSumcheckProof, mask_sum: BinExt, rounds: Vec<Vec<BinExt>>, mask_evals: Vec<BinExt>);

macro_rules! proof_codec {
    ($ty:ty, $tag:literal) => {
        impl $ty {
            /// Serialize a proof with its type and format version.
            pub fn to_bytes(&self) -> Vec<u8> {
                let mut out = $tag.to_vec();
                self.write(&mut out);
                out
            }
            /// Decode one complete proof. Protocol verification checks its parameter-dependent shape.
            pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
                let mut input = bytes.strip_prefix($tag)?;
                let proof = Self::read(&mut input)?;
                input.is_empty().then_some(proof)
            }
        }
    };
}
proof_codec!(ZkPcsProof, b"ZKP1");
proof_codec!(ZkBitProof, b"ZKB1");
proof_codec!(ZkSumcheckProof, b"ZKS1");
