// SPDX-License-Identifier: AGPL-3.0-or-later
//! The constants, wiring, message shapes and error count of this crate against the Lean model of
//! its verifier, `dsig-v2/lean/Dsig/Piop/KeccakGkrRound.lean` and `KeccakGkrSound.lean`.
//!
//! The Lean verifier evaluates the position weights and the round constant's share as functions
//! of the transpose of theta, rho and pi (`sideT`, `wnextK`, `srcs` in
//! `Dsig.Crypto.BinaryGkrDovetail`), where `wiring.rs` uses closed forms; the Lean soundness
//! bound counts one degree per coefficient of each message. These tests tie the two together:
//! the Lean definitions are transcribed here literally and compared with what the crate computes
//! and sends.
//! The transcription is by hand; `lean_verdicts.rs` compares whole verdicts with those of the Lean verifier itself.

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::keccak::{RC, RHO, keccak_f};
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_keccak_gkr::rmfe::{EMBED, PRODUCT_BITS, PROJECT};
use dsig_keccak_gkr::wiring::{iota_sides, linear_sides};
use dsig_keccak_gkr::{ROW_VARS, State, Variant, gkr_element_count, prove, verify};

/// `Dsig.Piop.KeccakRmfe.EMBED`.
const LEAN_EMBED: [u32; 16] = [
    0x40c50b, 0x7f79f2, 0x4b4e0a, 0x72740c, 0x5357da, 0x1d1c9e, 0x04be6e, 0x785246, 0x097cdc, 0x109e7e, 0x1f1454,
    0x213cfc, 0x4cfcc8, 0x775770, 0x187386, 0x818a16,
];

/// `Dsig.Piop.KeccakRmfe.PROJECT`.
const LEAN_PROJECT: [u64; 16] = [
    0x1,
    0x7fffffffffff,
    0x274e9d3a74e9,
    0x1d3a74e9d3a7,
    0x65cb972e5cb9,
    0x5cb972e5cb97,
    0x6690aec7cd21,
    0x5d8f9a42bb1f,
    0x73485763e690,
    0x3750967c6ea1,
    0x12cf8dd4259f,
    0x1ba84b3e3750,
    0x0ad0c9f715a1,
    0x064fb8ad0c9f,
    0x456864fb8ad0,
    0x400000000000,
];

/// `Dsig.Emit.MlDsa.keccakRC` (FIPS 202 order); the Lean GKR runs them reversed (`keccakRCgkr`).
const LEAN_KECCAK_RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B,
    0x0000000080000001, 0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088,
    0x0000000080008009, 0x000000008000000A, 0x000000008000808B, 0x800000000000008B, 0x8000000000008089,
    0x8000000000008003, 0x8000000000008002, 0x8000000000000080, 0x000000000000800A, 0x800000008000000A,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

/// `Dsig.Emit.MlDsa.keccakRho`.
const LEAN_KECCAK_RHO: [u64; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// `Dsig.Piop.KeccakGkrSound.keccakFZeroKat`, which the Lean kernel checks against `keccakF`.
const LEAN_ZERO_KAT: [u64; 25] = [
    0xF1258F7940E1DDE7, 0x84D5CCF933C0478A, 0xD598261EA65AA9EE, 0xBD1547306F80494D, 0x8B284E056253D057,
    0xFF97A42D7F8E6FD4, 0x90FEE5A0A44647C4, 0x8C5BDA0CD6192E76, 0xAD30A6F71B19059C, 0x30935AB7D08FFC64,
    0xEB5AA93F2317D635, 0xA9A6E6260D712103, 0x81A57C16DBCF555F, 0x43B831CD0347C826, 0x01F22F1A11A5569F,
    0x05E5635A21D9AE61, 0x64BEFEF28CC970F2, 0x613670957BC46611, 0xB87C5A554FD00ECB, 0x8C3EE88A1CCF32C8,
    0x940C7922AE3A2614, 0x1841F924A2C509E4, 0x16F53526E70465C2, 0x75F644E97F30A13B, 0xEAF1FF7B5CECA249,
];

// `Dsig.Emit.MlDsa.KeccakBits`: `kn`, `piSrc`, `rhoSrc`.
fn kn(l: usize, z: usize) -> usize {
    64 * l + z
}

fn pi_src(i: usize) -> usize {
    (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)
}

fn rho_src(l: usize, z: usize) -> usize {
    (z + 64 - LEAN_KECCAK_RHO[l] as usize % 64) % 64
}

/// `Dsig.Crypto.BinaryGkrDovetail.srcs`: the eleven input bits whose parity is bit `z` of lane
/// `i` after theta, rho and pi.
fn srcs(i: usize, z: usize) -> [usize; 11] {
    let s = pi_src(i);
    let t = rho_src(s, z);
    let prev = (s % 5 + 4) % 5;
    let next = (s % 5 + 1) % 5;
    let t1 = (t + 63) % 64;
    [
        kn(s, t),
        kn(prev, t),
        kn(prev + 5, t),
        kn(prev + 10, t),
        kn(prev + 15, t),
        kn(prev + 20, t),
        kn(next, t1),
        kn(next + 5, t1),
        kn(next + 10, t1),
        kn(next + 15, t1),
        kn(next + 20, t1),
    ]
}

/// `sideIdx k i`: the lane read by chi input `k` of destination lane `i`.
fn side_idx(k: usize, i: usize) -> usize {
    (i + k) % 5 + 5 * (i / 5)
}

/// `sideT k (eqTab rd)`: the transpose of side map `k` applied to `eq(rd, ·)` on the 1600 rows.
fn side_t(k: usize, eq_rd: &[BinExt]) -> Vec<BinExt> {
    let mut out = vec![BinExt::ZERO; 2048];
    for row in 0..1600 {
        for s in srcs(side_idx(k, row / 64), row % 64) {
            out[s] ^= eq_rd[row];
        }
    }
    out
}

fn random_point(rng: &mut XofRng) -> [BinExt; ROW_VARS] {
    std::array::from_fn(|_| BinExt(std::array::from_fn(|_| GF2_64(rng.next_u64()))))
}

#[test]
fn lean_rmfe_and_round_constants() {
    assert_eq!(EMBED, LEAN_EMBED);
    assert_eq!(PROJECT, LEAN_PROJECT);
    // `productOk` checks 47 coefficients: the product polynomial has degree 46.
    assert_eq!(PRODUCT_BITS, 47);
    assert_eq!(RC, LEAN_KECCAK_RC);
    assert_eq!(RHO.map(u64::from), LEAN_KECCAK_RHO);
    let mut zero: State = [0; 25];
    keccak_f(&mut zero);
    assert_eq!(zero, LEAN_ZERO_KAT);
}

/// `Row::Folded` (`linear_sides`, `iota_sides`) is the Lean verifier's `mle (wnextK ρ_x β)` and
/// `shiftOf 11 (wnextK ρ_x β) (rcTab rc)`, side by side.
#[test]
fn lean_wiring_transpose() {
    let mut rng = XofRng::from_seed([7; 32]);
    for _ in 0..3 {
        let j = random_point(&mut rng);
        let u = random_point(&mut rng);
        let eq_j = eq_table(&j);
        let eq_u = eq_table(&u);
        let lin = linear_sides(&j, &u);
        for (k, &lin_k) in lin.iter().enumerate() {
            let w = side_t(k, &eq_j);
            let dense = (0..2048).fold(BinExt::ZERO, |a, r| a ^ w[r] * eq_u[r]);
            assert_eq!(lin_k, dense, "linear side {k}");
        }
        for rc in RC {
            let bits: [BinExt; 64] = std::array::from_fn(|z| if rc >> z & 1 == 1 { BinExt::ONE } else { BinExt::ZERO });
            let iota = iota_sides(&j, &bits);
            for (k, &iota_k) in iota.iter().enumerate() {
                let w = side_t(k, &eq_j);
                // `rcTab rc row` is bit `row` of `rc` on lane 0 and zero elsewhere.
                let dense = (0..64).filter(|z| rc >> z & 1 == 1).fold(BinExt::ZERO, |a, z| a ^ w[z]);
                assert_eq!(iota_k, dense, "iota side {k}, rc {rc:#x}");
            }
        }
    }
}

/// `gkrErr p Y L = (11 + p + Y) + L (46 + 3 (Y + 11) + 2) + 2 (11 + p)` and
/// `keccakGkrError_eq`, read off the messages of real `Keccak24` proofs: one degree per
/// coefficient the verifier receives, `+1` per pack round for its `eq` factor (Gruen's form
/// drops it from the message), `2` for `β`, one per coordinate of the output point.
#[test]
fn lean_error_count_from_proof_shapes() {
    let lean_error = |b: usize| if b < 4 { 1977 + 3 * b } else { 1697 + 73 * b };
    let mut rng = SplitMix64::new(2026_12_22);
    for b in [0usize, 2, 4, 5] {
        let n = 1usize << b;
        let inputs: Vec<State> = (0..n).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let (_, proof) = prove(Variant::Keccak24, b"lean-conformance", &inputs, &mut BinTranscript::new(b"lc"));
        verify(Variant::Keccak24, n, b"lean-conformance", &proof, &mut BinTranscript::new(b"lc")).unwrap();
        let p = b.min(4);
        let y = b - p;
        assert_eq!(proof.layers().len(), 24);
        let mut degrees = ROW_VARS + b;
        for lp in proof.layers() {
            assert_eq!(lp.product.len(), PRODUCT_BITS);
            assert_eq!(lp.packs.len(), 2 * y);
            assert_eq!(lp.positions.len(), 3 * ROW_VARS);
            assert_eq!(lp.values.len(), 3);
            degrees += (lp.product.len() - 1) + 3 * (lp.packs.len() / 2) + lp.positions.len() + 2;
        }
        assert_eq!(proof.bottom().len(), 2 * (ROW_VARS + p));
        degrees += proof.bottom().len();
        assert_eq!(degrees, lean_error(b), "log instances {b}");
        assert_eq!(
            gkr_element_count(Variant::Keccak24, b),
            proof.top().len() + 24 * (PRODUCT_BITS + 2 * y + 3 * ROW_VARS + 3) + 2 * (ROW_VARS + p) + 1
        );
    }
}
