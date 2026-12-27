// SPDX-License-Identifier: AGPL-3.0-or-later
//! Diversified ML-KEM-1024 payment addresses: one Module-LWE secret `s`, any number of unlinkable
//! addresses (Lean `PanZk.Pool.LatticeDiversifiedKey`).
//!
//! The address of a 16-byte index `d` is `d || t_hat_d || rho_d` (1,584 bytes):
//!
//! * `rho_d` is the `DRGPOOL5` note owner root
//!   `TurboSHAKE256("DRGOWN/v1" || pk_prf || g_d)[0..32]` for the wallet's spend key and the guardian
//!   root `g_d` diversified by the index, so the matrix seed of the address and the owner root of the
//!   notes paid to it are one value, and the wallet holds the spend witness `(sk, g_d)` of each;
//! * `t_hat_d = A_hat(rho_d) ∘ s_hat + NTT(e_d)`, FIPS 203 Algorithm 13 at `rho_d` with an error `e_d`
//!   drawn from a key and the index ([`crate::mlkem::public_share`]).
//!
//! `t_hat_d || rho_d` is an ordinary ML-KEM-1024 encapsulation key. A payer runs K-PKE.Encrypt on
//! it with coins `G(m || H(address))` and appends `d` masked by `SHAKE256(label || m)`: 1,568 + 16 =
//! 1,584 bytes. The wallet decrypts with `s_hat` alone, whatever the address, unmasks the index,
//! rebuilds that candidate address and re-encrypts (Fujisaki–Okamoto), accepting only when both the
//! 64-bit index tag (`valid_index`) and the full-length constant-time ciphertext comparison hold
//! (without branching on `valid_index` before FO re-encryption, so public `d` in `Address` cannot
//! induce a chosen-ciphertext plaintext-checking timing oracle).
//!
//! Lean: `encaps`, `decaps`, `validIndex`, `address`; `decaps_sound` (an accepted ciphertext is
//! the honest encapsulation to the recovered address), `decaps_rejects_foreign`, `decaps_complete`,
//! `address_length`, `ciphertext_length`.

#![forbid(unsafe_code)]

use dsig_field::keccak::{sha3_256, sha3_512_parts, shake256_parts, turboshake256};
use subtle::{Choice, ConstantTimeEq};
use zeroize::Zeroize;

use crate::mlkem::{
    ct_eq_full, expand_matrix, kpke_decrypt, kpke_encrypt, kpke_encrypt_expanded, public_share, sample_cbd2_ntt, Poly,
    POLY_BYTES,
};

/// Module rank (ML-KEM-1024).
pub const K: usize = 4;
const DU: usize = 11;
const DV: usize = 5;
/// Bytes of an address index: an 8-byte nonce and its 8-byte tag.
pub const INDEX_BYTES: usize = 16;
/// Bytes of the encapsulation key `t_hat || rho`.
pub const EK_BYTES: usize = POLY_BYTES * K + 32;
/// Bytes of an address `d || t_hat || rho` (Lean `address_length`).
pub const ADDRESS_BYTES: usize = INDEX_BYTES + EK_BYTES;
/// Bytes of the K-PKE ciphertext.
pub const KPKE_CT_BYTES: usize = 32 * (DU * K + DV);
/// Bytes of a ciphertext `c || masked index` (Lean `ciphertext_length`).
pub const CT_BYTES: usize = KPKE_CT_BYTES + INDEX_BYTES;

const LABEL_INDEX: &[u8] = b"DRG-DKEM/v1/index";
const LABEL_GUARD: &[u8] = b"DRG-DKEM/v1/guard";
const LABEL_NOISE: &[u8] = b"DRG-DKEM/v1/noise";
const LABEL_MASK: &[u8] = b"DRG-DKEM/v1/mask";
const LABEL_SECRET: &[u8] = b"DRG-DKEM/v1/secret";
const OWNER_TAG: &[u8] = b"DRGOWN/v1";

/// `DRGPOOL5` owner root `TurboSHAKE256("DRGOWN/v1" || pk_prf || guardian_root, 0x1F)[0..32]`
/// (Lean `PanZk.Pool.Pool5Spend.ownerRoot5`; one 73-byte block).
pub fn pool5_owner_root(pk_prf: &[u8; 32], guardian_root: &[u8; 32]) -> [u8; 32] {
    let mut msg = [0u8; 9 + 64];
    msg[..9].copy_from_slice(OWNER_TAG);
    msg[9..41].copy_from_slice(pk_prf);
    msg[41..].copy_from_slice(guardian_root);
    let mut out = [0u8; 32];
    turboshake256(&msg, 0x1F, &mut out);
    out
}

fn mask_of(m: &[u8; 32]) -> [u8; INDEX_BYTES] {
    let mut out = [0u8; INDEX_BYTES];
    shake256_parts(&[LABEL_MASK, m], &mut out);
    out
}

/// A payment address `d || t_hat_d || rho_d`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Address(pub [u8; ADDRESS_BYTES]);

impl Address {
    pub fn index(&self) -> [u8; INDEX_BYTES] {
        self.0[..INDEX_BYTES].try_into().expect("16 bytes")
    }
    /// The ML-KEM-1024 encapsulation key `t_hat || rho`.
    pub fn ek(&self) -> &[u8] {
        &self.0[INDEX_BYTES..]
    }
    /// The `DRGPOOL5` owner root of the notes paid to this address (`rho_d`).
    pub fn owner_root(&self) -> [u8; 32] {
        self.0[ADDRESS_BYTES - 32..].try_into().expect("32 bytes")
    }
}

/// Lean `encaps`: `(K, c || d ^ mask(m))` with `(K, r) = G(m || H(address))`. Fails only on an
/// address whose `t_hat` is not canonical.
pub fn encapsulate(addr: &Address, m: &[u8; 32]) -> Result<([u8; 32], [u8; CT_BYTES]), crate::mlkem::MlKemError> {
    let h = sha3_256(&addr.0);
    let mut kr = sha3_512_parts(&[m, &h]);
    let mut ct = [0u8; CT_BYTES];
    kpke_encrypt::<K, DU, DV>(addr.ek(), m, &kr[32..], &mut ct[..KPKE_CT_BYTES])?;
    let mask = mask_of(m);
    for (o, (&d, &x)) in ct[KPKE_CT_BYTES..].iter_mut().zip(addr.0[..INDEX_BYTES].iter().zip(mask.iter())) {
        *o = d ^ x;
    }
    let mut key = [0u8; 32];
    key.copy_from_slice(&kr[..32]);
    kr.zeroize();
    Ok((key, ct))
}

/// A stateless wallet: the secret `s_hat` and the keys of the per-address errors, index tags and
/// guardian roots, all derived from one 32-byte seed; and the `DRGPOOL5` spend public key.
pub struct Wallet {
    s_hat: [Poly; K],
    noise_key: [u8; 32],
    tag_key: [u8; 32],
    guard_key: [u8; 32],
    pk_prf: [u8; 32],
}

impl Drop for Wallet {
    fn drop(&mut self) {
        for p in self.s_hat.iter_mut() {
            p.zeroize();
        }
        self.noise_key.zeroize();
        self.tag_key.zeroize();
        self.guard_key.zeroize();
    }
}

impl Wallet {
    /// The wallet of `seed`, paying notes to the owner roots of `pk_prf`.
    pub fn from_seed(seed: &[u8; 32], pk_prf: &[u8; 32]) -> Self {
        let mut keys = [0u8; 128];
        shake256_parts(&[LABEL_SECRET, seed], &mut keys);
        let sigma = &keys[..32];
        let s_hat: [Poly; K] = core::array::from_fn(|i| sample_cbd2_ntt(sigma, i as u8));
        let take = |o: usize| -> [u8; 32] { keys[o..o + 32].try_into().expect("32 bytes") };
        let w = Self { s_hat, noise_key: take(32), tag_key: take(64), guard_key: take(96), pk_prf: *pk_prf };
        keys.zeroize();
        w
    }

    fn tag_of(&self, nonce: &[u8]) -> [u8; 8] {
        let mut t = [0u8; 8];
        shake256_parts(&[LABEL_INDEX, &self.tag_key, nonce], &mut t);
        t
    }

    /// Lean `mkIndex`: the index of an 8-byte nonce.
    pub fn index(&self, nonce: &[u8; 8]) -> [u8; INDEX_BYTES] {
        let mut d = [0u8; INDEX_BYTES];
        d[..8].copy_from_slice(nonce);
        d[8..].copy_from_slice(&self.tag_of(nonce));
        d
    }

    fn valid_index_choice(&self, d: &[u8; INDEX_BYTES]) -> Choice {
        self.tag_of(&d[..8]).ct_eq(&d[8..])
    }

    /// Lean `validIndex`: the last eight bytes are the tag of the first eight.
    pub fn valid_index(&self, d: &[u8; INDEX_BYTES]) -> bool {
        bool::from(self.valid_index_choice(d))
    }

    /// Lean `guardOf`: the diversified guardian root `g_d`, the spend witness beside `sk`.
    pub fn guardian_root(&self, d: &[u8; INDEX_BYTES]) -> [u8; 32] {
        let mut g = [0u8; 32];
        shake256_parts(&[LABEL_GUARD, &self.guard_key, d], &mut g);
        g
    }

    /// Lean `address`.
    pub fn address(&self, d: &[u8; INDEX_BYTES]) -> Address {
        self.address_expanded(d).0
    }

    /// The address with its expanded `A_hat(rho_d)` and `t_hat_d`, for the re-encryption.
    fn address_expanded(&self, d: &[u8; INDEX_BYTES]) -> (Address, [[Poly; K]; K], [Poly; K]) {
        let rho = pool5_owner_root(&self.pk_prf, &self.guardian_root(d));
        let mut seed = [0u8; 32];
        shake256_parts(&[LABEL_NOISE, &self.noise_key, d], &mut seed);
        let mut out = [0u8; ADDRESS_BYTES];
        out[..INDEX_BYTES].copy_from_slice(d);
        let a = expand_matrix::<K>(&rho);
        let t = public_share::<K>(&a, &rho, &self.s_hat, |i| sample_cbd2_ntt(&seed, i as u8), &mut out[INDEX_BYTES..]);
        seed.zeroize();
        (Address(out), a, t)
    }

    /// Lean `decaps`: `Some((d, K))` for a payment to one of this wallet's addresses, `None`
    /// otherwise. Evaluates index-tag authentication and Fujisaki–Okamoto re-encryption
    /// conjunctively without an early return on `valid_index`, eliminating pre-FO timing side
    /// channels on public diversified indices.
    pub fn decapsulate(&self, ct: &[u8; CT_BYTES]) -> Option<([u8; INDEX_BYTES], [u8; 32])> {
        let mut m = [0u8; 32];
        kpke_decrypt::<K, DU, DV>(&self.s_hat, &ct[..KPKE_CT_BYTES], &mut m);
        let mask = mask_of(&m);
        let mut d = [0u8; INDEX_BYTES];
        for (o, (&t, &x)) in d.iter_mut().zip(ct[KPKE_CT_BYTES..].iter().zip(mask.iter())) {
            *o = t ^ x;
        }
        let tag_ok = self.valid_index_choice(&d);
        // Lean `encaps` at the rebuilt address, reusing its expanded matrix.
        let (addr, a, t) = self.address_expanded(&d);
        let h = sha3_256(&addr.0);
        let mut kr = sha3_512_parts(&[&m, &h]);
        let mut ct2 = [0u8; CT_BYTES];
        kpke_encrypt_expanded::<K, DU, DV>(&a, &t, &m, &kr[32..], &mut ct2[..KPKE_CT_BYTES]);
        for (o, (&di, &x)) in ct2[KPKE_CT_BYTES..].iter_mut().zip(d.iter().zip(mask.iter())) {
            *o = di ^ x;
        }
        m.zeroize();
        let ok = tag_ok & ct_eq_full(&ct2, ct);
        let mut key = [0u8; 32];
        key.copy_from_slice(&kr[..32]);
        kr.zeroize();
        if bool::from(ok) {
            Some((d, key))
        } else {
            d.zeroize();
            key.zeroize();
            None
        }
    }

    /// Trial-decapsulate a batch of records, returning the position, index and key of each payment
    /// to this wallet.
    #[cfg(feature = "alloc")]
    pub fn scan(&self, cts: &[[u8; CT_BYTES]]) -> alloc::vec::Vec<(usize, [u8; INDEX_BYTES], [u8; 32])> {
        cts.iter()
            .enumerate()
            .filter_map(|(i, ct)| self.decapsulate(ct).map(|(d, k)| (i, d, k)))
            .collect()
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;

    fn wallet(tag: u8) -> Wallet {
        Wallet::from_seed(&[tag; 32], &[tag ^ 0x5a; 32])
    }

    #[test]
    fn round_trip_at_many_addresses() {
        let w = wallet(1);
        for n in 0u64..16 {
            let d = w.index(&n.to_le_bytes());
            assert!(w.valid_index(&d));
            let addr = w.address(&d);
            assert_eq!(addr.0.len(), 1584);
            assert_eq!(addr.index(), d);
            let m = [n as u8 ^ 0xc3; 32];
            let (key, ct) = encapsulate(&addr, &m).unwrap();
            assert_eq!(ct.len(), 1584);
            assert_eq!(w.decapsulate(&ct), Some((d, key)));
        }
    }

    #[test]
    fn addresses_of_one_secret_are_ordinary_mlkem_keys() {
        // The encapsulation key of every address passes ML-KEM-1024's modulus check, and its last
        // 32 bytes (the matrix seed) are the owner root.
        let w = wallet(2);
        for n in 0u64..4 {
            let addr = w.address(&w.index(&n.to_le_bytes()));
            let ek: [u8; crate::mlkem1024::EK_BYTES] = addr.ek().try_into().unwrap();
            assert!(crate::mlkem1024::validate_ek(&ek).is_ok());
            assert_eq!(ek[EK_BYTES - 32..], addr.owner_root());
        }
    }

    #[test]
    fn foreign_and_tampered_ciphertexts_are_rejected() {
        let w = wallet(3);
        let other = wallet(4);
        let d = other.index(&1u64.to_le_bytes());
        let (_, ct) = encapsulate(&other.address(&d), &[9u8; 32]).unwrap();
        assert_eq!(w.decapsulate(&ct), None);
        assert!(other.decapsulate(&ct).is_some());

        let mine = w.index(&5u64.to_le_bytes());
        let (_, ct) = encapsulate(&w.address(&mine), &[1u8; 32]).unwrap();
        for pos in [0usize, 700, KPKE_CT_BYTES - 1, KPKE_CT_BYTES, CT_BYTES - 1] {
            let mut bad = ct;
            bad[pos] ^= 1;
            assert_eq!(w.decapsulate(&bad), None, "flip at {pos}");
        }
    }

    #[test]
    fn a_retagged_index_rebuilds_another_address_and_fails_the_reencryption() {
        // Replace the masked index by another valid index of the same wallet: the index passes its
        // tag, the rebuilt address differs, and the FO comparison rejects.
        let w = wallet(5);
        let d1 = w.index(&1u64.to_le_bytes());
        let d2 = w.index(&2u64.to_le_bytes());
        let m = [0x42u8; 32];
        let (_, mut ct) = encapsulate(&w.address(&d1), &m).unwrap();
        let mask = mask_of(&m);
        for i in 0..INDEX_BYTES {
            ct[KPKE_CT_BYTES + i] = d2[i] ^ mask[i];
        }
        assert_eq!(w.decapsulate(&ct), None);
    }

    #[test]
    fn invalid_index_and_cca_boundary_probes_execute_fo_and_reject() {
        let w = wallet(9);
        // 1. Even if an unauthenticated index `d_bad` is used to build a matching K-PKE
        //    encapsulation (so FO `ct_eq_full` matches!), `valid_index_choice` rejects it.
        let mut d_bad = w.index(&7u64.to_le_bytes());
        d_bad[INDEX_BYTES - 1] ^= 0x01;
        assert!(!w.valid_index(&d_bad));
        let addr_bad = w.address(&d_bad);
        let (_, ct_bad_tag) = encapsulate(&addr_bad, &[0x33u8; 32]).unwrap();
        assert_eq!(w.decapsulate(&ct_bad_tag), None);

        // 2. Targeted CCA probe binding a known public `d* = addr.index()` to a malformed K-PKE
        //    body (both matching-plaintext small perturbation and non-matching perturbation) runs
        //    the same conjunctive FO path and returns `None`.
        let d_good = w.index(&8u64.to_le_bytes());
        let addr_good = w.address(&d_good);
        let m_star = [0x5Cu8; 32];
        let (_, mut ct_probe) = encapsulate(&addr_good, &m_star).unwrap();
        ct_probe[0] ^= 0x01;
        assert_eq!(w.decapsulate(&ct_probe), None);
        let mut ct_wrong_m = ct_probe;
        for b in &mut ct_wrong_m[KPKE_CT_BYTES - 64..KPKE_CT_BYTES] {
            *b ^= 0xFF;
        }
        let mask_star = mask_of(&m_star);
        for i in 0..INDEX_BYTES {
            ct_wrong_m[KPKE_CT_BYTES + i] = d_good[i] ^ mask_star[i];
        }
        assert_eq!(w.decapsulate(&ct_wrong_m), None);
    }

    #[test]
    fn owner_root_is_the_matrix_seed_and_unlinkable_across_indices() {
        let w = wallet(6);
        let d1 = w.index(&1u64.to_le_bytes());
        let d2 = w.index(&2u64.to_le_bytes());
        let (a1, a2) = (w.address(&d1), w.address(&d2));
        assert_eq!(a1.owner_root(), pool5_owner_root(&[6 ^ 0x5a; 32], &w.guardian_root(&d1)));
        assert_ne!(a1.owner_root(), a2.owner_root());
        assert_ne!(a1.ek()[..32], a2.ek()[..32]);
    }

    #[test]
    fn owner_root_is_the_pool5_one_block_turboshake() {
        // `dreggference_wire::pool5::pool5_owner_root`: one 73-byte block absorbed by hand into a
        // Keccak-p[1600,12] state with the 0x1F pad, the first 32 bytes squeezed.
        use dsig_field::keccak::{keccak_p12, State};
        let (pk, g) = ([0x11u8; 32], [0x22u8; 32]);
        let mut blk = [0u8; 200];
        blk[..9].copy_from_slice(b"DRGOWN/v1");
        blk[9..41].copy_from_slice(&pk);
        blk[41..73].copy_from_slice(&g);
        blk[73] ^= 0x1F;
        blk[135] ^= 0x80;
        let mut st: State = [0u64; 25];
        for (limb, chunk) in st.iter_mut().zip(blk.chunks_exact(8)) {
            *limb = u64::from_le_bytes(chunk.try_into().unwrap());
        }
        keccak_p12(&mut st);
        let mut want = [0u8; 32];
        for i in 0..4 {
            want[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
        }
        assert_eq!(pool5_owner_root(&pk, &g), want);
    }

    #[test]
    fn scan_finds_exactly_the_wallets_payments() {
        let w = wallet(7);
        let other = wallet(8);
        let mut cts = Vec::new();
        let mut want = Vec::new();
        for i in 0..40u64 {
            let (owner, mine) = if i % 5 == 0 { (&w, true) } else { (&other, false) };
            let d = owner.index(&i.to_le_bytes());
            let (key, ct) = encapsulate(&owner.address(&d), &[i as u8; 32]).unwrap();
            if mine {
                want.push((cts.len(), d, key));
            }
            cts.push(ct);
        }
        assert_eq!(w.scan(&cts), want);
    }

    /// Latency: `cargo test --profile measure -p dsig-realcrypto --lib mlkem_diversified::tests::latency
    /// -- --ignored --nocapture`, on a quiet core.
    #[test]
    #[ignore]
    fn latency() {
        use std::time::Instant;
        fn median(mut v: Vec<f64>) -> f64 {
            v.sort_by(|a, b| a.partial_cmp(b).unwrap());
            v[v.len() / 2]
        }
        fn time<T>(reps: usize, mut f: impl FnMut() -> T) -> f64 {
            let mut v = Vec::with_capacity(reps);
            for _ in 0..reps {
                let t = Instant::now();
                std::hint::black_box(f());
                v.push(t.elapsed().as_secs_f64() * 1e6);
            }
            median(v)
        }
        let w = wallet(11);
        let other = wallet(12);
        let d = w.index(&3u64.to_le_bytes());
        let addr = w.address(&d);
        let (_, mine) = encapsulate(&addr, &[5u8; 32]).unwrap();
        let (_, foreign) = encapsulate(&other.address(&other.index(&3u64.to_le_bytes())), &[5u8; 32]).unwrap();
        let t_addr = time(400, || w.address(&d));
        let t_enc = time(400, || encapsulate(&addr, &[5u8; 32]).unwrap());
        let t_own = time(400, || w.decapsulate(&mine));
        let t_foreign = time(2000, || w.decapsulate(&foreign));
        // a batch of 4,096 records, one in 64 the wallet's own
        let batch: Vec<[u8; CT_BYTES]> = (0..4096u64)
            .map(|i| {
                let o = if i % 64 == 0 { &w } else { &other };
                encapsulate(&o.address(&o.index(&i.to_le_bytes())), &[i as u8; 32]).unwrap().1
            })
            .collect();
        let t0 = Instant::now();
        let found = w.scan(&batch);
        let t_scan = t0.elapsed().as_secs_f64() * 1e6;
        assert_eq!(found.len(), 64);
        eprintln!(
            "diversified ML-KEM-1024 ({} B addresses and ciphertexts): address {:.1} us, encapsulate {:.1} us, \
             own record {:.1} us, foreign record {:.1} us; scan of 4096 records (64 own) {:.0} us = {:.2} us/record",
            ADDRESS_BYTES, t_addr, t_enc, t_own, t_foreign, t_scan, t_scan / 4096.0
        );
    }
}
