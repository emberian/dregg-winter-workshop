//! Canonical little-endian encoding of binary-field hiding proofs. Each sequence starts
//! with a 64-bit element count. The decoder consumes the entire input and checks every
//! count against the minimum wire size of its elements before reading the sequence.

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest};
use crate::zk_bitpcs::ZkBitProof;
use crate::zk_pcs::{ZkInnerOpening, ZkPcsProof, ZkStage0Opening};
use crate::zk_sumcheck::ZkSumcheckProof;
use crate::{BIN_EXT_BYTES, BinExt};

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

impl Wire for BinDigest {
    const MIN: usize = BIN_DIGEST_BYTES;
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

fields!(ZkInnerOpening, fibers: Vec<BinExt>, siblings: Vec<BinDigest>);
fields!(ZkStage0Opening, fibers1: Vec<BinExt>, fibers2: Vec<BinExt>, salts: Vec<BinExt>, siblings: Vec<BinDigest>);
fields!(ZkPcsProof, mask_claim: BinExt, fold_sumcheck: Vec<[BinExt;2]>, inner_roots: Vec<BinDigest>,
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf64::GF2_64;

    fn sample_ext(seed: u64) -> BinExt {
        BinExt(core::array::from_fn(|i| GF2_64(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(i as u64 + 1))))
    }

    fn sample_digest(seed: u8) -> BinDigest {
        core::array::from_fn(|i| seed.wrapping_add(i as u8))
    }

    fn sample_pcs() -> ZkPcsProof {
        ZkPcsProof {
            mask_claim: sample_ext(1),
            fold_sumcheck: vec![[sample_ext(2), sample_ext(3)], [sample_ext(4), sample_ext(5)]],
            inner_roots: vec![sample_digest(10)],
            final_coeffs: vec![sample_ext(6); 4],
            stage0: ZkStage0Opening {
                fibers1: vec![sample_ext(7); 4],
                fibers2: vec![sample_ext(8); 4],
                salts: vec![sample_ext(9); 2],
                siblings: vec![sample_digest(20); 3],
            },
            inner: vec![ZkInnerOpening {
                fibers: vec![sample_ext(11); 2],
                siblings: vec![sample_digest(30); 2],
            }],
        }
    }

    #[test]
    fn canonical_roundtrip_and_exact_byte_len() {
        let pcs = sample_pcs();
        let pcs_bytes = pcs.to_bytes();
        assert_eq!(pcs_bytes.len(), pcs.byte_len());
        assert_eq!(ZkPcsProof::from_bytes(&pcs_bytes), Some(pcs.clone()));
        assert!(ZkPcsProof::from_bytes(&pcs_bytes[..pcs_bytes.len() - 1]).is_none());
        let mut with_tail = pcs_bytes.clone();
        with_tail.push(0);
        assert!(ZkPcsProof::from_bytes(&with_tail).is_none());
        let mut bad_tag = pcs_bytes.clone();
        bad_tag[0] ^= 1;
        assert!(ZkPcsProof::from_bytes(&bad_tag).is_none());

        let bit = ZkBitProof { lanes: core::array::from_fn(|i| sample_ext(100 + i as u64)), pcs };
        let bit_bytes = bit.to_bytes();
        assert_eq!(bit_bytes.len(), bit.byte_len());
        assert_eq!(ZkBitProof::from_bytes(&bit_bytes), Some(bit));
        assert!(ZkBitProof::from_bytes(&bit_bytes[..bit_bytes.len() - 1]).is_none());

        let sc = ZkSumcheckProof {
            mask_sum: sample_ext(200),
            rounds: vec![vec![sample_ext(201), sample_ext(202)], vec![sample_ext(203), sample_ext(204), sample_ext(205)]],
            mask_evals: vec![sample_ext(206), sample_ext(207)],
        };
        let sc_bytes = sc.to_bytes();
        assert_eq!(sc_bytes.len(), sc.byte_len());
        assert_eq!(ZkSumcheckProof::from_bytes(&sc_bytes), Some(sc));
        assert!(ZkSumcheckProof::from_bytes(&sc_bytes[..sc_bytes.len() - 1]).is_none());
    }

    #[test]
    fn oom_length_headers_rejected_before_allocation() {
        for huge in [u64::MAX, 1u64 << 50, (usize::MAX as u64 / 40) + 1, 1_000_000] {
            // ZkPcsProof: tag (4B) + mask_claim (40B) + huge fold_sumcheck count (8B).
            let mut bad_pcs = b"ZKP1".to_vec();
            bad_pcs.extend_from_slice(&[0u8; BIN_EXT_BYTES]);
            bad_pcs.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkPcsProof::from_bytes(&bad_pcs), None);

            // ZkBitProof: tag (4B) + 64 lanes (2560B) + mask_claim (40B) + huge fold_sumcheck count (8B).
            let mut bad_bit = b"ZKB1".to_vec();
            bad_bit.extend_from_slice(&[0u8; 65 * BIN_EXT_BYTES]);
            bad_bit.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkBitProof::from_bytes(&bad_bit), None);

            // ZkSumcheckProof: tag (4B) + mask_sum (40B) + huge rounds count (8B).
            let mut bad_sc = b"ZKS1".to_vec();
            bad_sc.extend_from_slice(&[0u8; BIN_EXT_BYTES]);
            bad_sc.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkSumcheckProof::from_bytes(&bad_sc), None);

            // Nested inner vec OOM header inside ZkSumcheckProof: 1 round claiming `huge` evals.
            let mut bad_nested = b"ZKS1".to_vec();
            bad_nested.extend_from_slice(&[0u8; BIN_EXT_BYTES]);
            bad_nested.extend_from_slice(&1u64.to_le_bytes());
            bad_nested.extend_from_slice(&huge.to_le_bytes());
            assert_eq!(ZkSumcheckProof::from_bytes(&bad_nested), None);
        }
    }
}
