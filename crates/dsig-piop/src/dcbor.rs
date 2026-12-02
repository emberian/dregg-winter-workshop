//! Shared deterministic CBOR codec for descriptor and metadata parsing.
pub use dsig_field::dcbor::{decode, encode, Cbor};

#[cfg(test)]
mod tests {
    use super::*;
    fn enc(v: &Cbor) -> Vec<u8> {
        let mut o = Vec::new();
        encode(v, &mut o);
        o
    }
    #[test]
    fn canonical_vectors_and_rejected_encodings() {
        use Cbor::*;
        assert_eq!(enc(&Uint(1_000_000)), [0x1a, 0x00, 0x0f, 0x42, 0x40]);
        assert_eq!(enc(&Uint(u64::MAX)), [0x1b, 255, 255, 255, 255, 255, 255, 255, 255]);
        assert_eq!(enc(&Nint(999)), [0x39, 0x03, 0xe7]);
        let m = Map(vec![
            (Text(b"a".to_vec()), Uint(1)),
            (Text(b"b".to_vec()), Array(vec![Uint(2), Uint(3)])),
        ]);
        assert_eq!(enc(&m), [0xa2, 0x61, 0x61, 0x01, 0x61, 0x62, 0x82, 0x02, 0x03]);
        assert_eq!(decode(&enc(&m)), Some(m));
        for bad in [
            &[0x18, 0x17][..],
            &[0x19, 0, 0xff],
            &[0xa2, 0x61, 0x62, 1, 0x61, 0x61, 2],
            &[0xa2, 0x61, 0x61, 1, 0x61, 0x61, 2],
            &[0x9f, 1, 0xff],
            &[0xf6],
            &[1, 0],
            &[0x82, 1],
        ] {
            assert_eq!(decode(bad), None, "{bad:x?}");
        }
        for a in 0..=255u8 {
            for b in 0..=255u8 {
                for c in [0u8, 1, 0x17, 0x18, 0x61, 0x80, 0xa1, 0xff] {
                    for s in [&[a][..], &[a, b], &[a, b, c]] {
                        if let Some(v) = decode(s) {
                            assert_eq!(enc(&v), s);
                        }
                    }
                }
            }
        }
    }
}
