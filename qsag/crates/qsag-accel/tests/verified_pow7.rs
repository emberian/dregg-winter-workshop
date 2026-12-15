//! Sampled cross-check of the Poseidon2 portable S-box against both extraction and modular arithmetic.
use qsag_asm::portable::goldilocks_pow7_ct_portable;
use qsag_verified::goldilocks::{Goldilocks, goldilocks_pow7};

#[test]
fn portable_and_extracted_pow7_agree_on_canonical_inputs() {
    const P: u64 = 0xffff_ffff_0000_0001;
    let check = |x: u64| {
        let expected = (0..7).fold(1u128, |acc, _| acc * u128::from(x) % u128::from(P)) as u64;
        assert_eq!(
            goldilocks_pow7_ct_portable(x),
            expected,
            "portable x={x:#x}"
        );
        assert_eq!(
            goldilocks_pow7(Goldilocks(x)).0,
            expected,
            "extracted x={x:#x}"
        );
    };
    for x in [
        0,
        1,
        2,
        (1 << 32) - 1,
        1 << 32,
        (1 << 32) + 1,
        1 << 63,
        P - 2,
        P - 1,
    ] {
        check(x);
    }
    let mut x = 0x6135_7962_0cbe_5f31u64;
    for _ in 0..16384 {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        check(x % P);
    }
}
