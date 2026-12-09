//! FIPS 203 ML-KEM-768 and ML-KEM-1024 against the NIST ACVP vectors (`kat/mlkem.kat.txt`), plus
//! round trips, decapsulation-key encoding, and the full-length FO comparison: one flipped bit in
//! *every* ciphertext byte position (all of `u` and all of `v`) must yield the implicit-rejection
//! key `J(z || c')` (ePrint 2026/1682 breaks implementations that compare only part of `c`).

use dsig_field::keccak::{sha3_256, shake256_parts};
use dsig_realcrypto::hex;

const KAT: &str = include_str!("kat/mlkem.kat.txt");

fn lines(kind: &str, set: &str) -> Vec<Vec<&'static str>> {
    let v: Vec<Vec<&str>> = KAT
        .lines()
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .filter(|f| f[0] == kind && f[1] == set)
        .collect();
    assert!(!v.is_empty(), "no {kind} vectors for ML-KEM-{set}");
    v
}

fn arr<const N: usize>(s: &str) -> [u8; N] {
    hex(s).try_into().unwrap_or_else(|v: Vec<u8>| panic!("expected {N} bytes, got {}", v.len()))
}

fn implicit_rejection(z: &[u8], ct: &[u8]) -> [u8; 32] {
    let mut j = [0u8; 32];
    shake256_parts(&[z, ct], &mut j);
    j
}

macro_rules! mlkem_suite {
    ($suite:ident, $m:ident, $Key:ident, $Err:ident, $set:literal, ek: $ek:literal, dk: $dk:literal, ct: $ct:literal) => {
        mod $suite {
            use super::*;
            use dsig_realcrypto::$m::{self, $Key};

            #[test]
            fn fips203_sizes() {
                assert_eq!(($m::EK_BYTES, $m::DK_BYTES, $m::CT_BYTES, $m::SHARED_SECRET_BYTES), ($ek, $dk, $ct, 32));
                assert_eq!($m::CT_U_BYTES + 32 * $m::DV, $m::CT_BYTES);
            }

            #[test]
            fn acvp_keygen_from_seed() {
                for f in lines("keygen", $set) {
                    let (d, z) = (arr::<32>(f[3]), arr::<32>(f[4]));
                    let dk = $Key::keygen_from_seed(&d, &z);
                    assert_eq!(sha3_256(dk.encapsulation_key()), arr::<32>(f[5]), "ek, tcId {}", f[2]);
                    let enc = dk.to_bytes();
                    assert_eq!(sha3_256(&enc[..]), arr::<32>(f[6]), "dk, tcId {}", f[2]);
                    assert_eq!(&enc[enc.len() - 32..], &z[..], "z is the last 32 bytes of dk");
                    let back = $Key::from_bytes(&enc).expect("own dk passes the hash check");
                    assert_eq!(back.encapsulation_key(), dk.encapsulation_key());
                    assert_eq!(&back.to_bytes()[..], &enc[..]);
                }
            }

            #[test]
            fn acvp_encapsulation() {
                for f in lines("encap", $set) {
                    let ek = arr::<{ $m::EK_BYTES }>(f[3]);
                    let (ct, k) = $m::encapsulate_deterministic(&ek, &arr::<32>(f[4])).unwrap();
                    assert_eq!(sha3_256(&ct), arr::<32>(f[5]), "c, tcId {}", f[2]);
                    assert_eq!(k, arr::<32>(f[6]), "k, tcId {}", f[2]);
                }
            }

            #[test]
            fn acvp_decapsulation_including_implicit_rejection() {
                let (mut valid, mut rejected) = (0, 0);
                for f in lines("decap", $set) {
                    let dk_bytes = arr::<{ $m::DK_BYTES }>(f[4]);
                    let ct = arr::<{ $m::CT_BYTES }>(f[5]);
                    let k = arr::<32>(f[6]);
                    let dk = $Key::from_bytes(&dk_bytes).expect("ACVP dk is well formed");
                    assert_eq!(dk.decapsulate(&ct).unwrap(), k, "tcId {}", f[2]);
                    if f[3] == "0" {
                        assert_eq!(k, implicit_rejection(&dk_bytes[$m::DK_BYTES - 32..], &ct), "tcId {}", f[2]);
                        rejected += 1;
                    } else {
                        valid += 1;
                    }
                }
                assert!(valid > 0 && rejected > 0);
            }

            #[test]
            fn acvp_key_checks() {
                for f in lines("dkcheck", $set) {
                    let ok = $Key::from_bytes(&arr::<{ $m::DK_BYTES }>(f[4])).is_ok();
                    assert_eq!(ok, f[3] == "1", "dk check, tcId {}", f[2]);
                }
                for f in lines("ekcheck", $set) {
                    let ek = arr::<{ $m::EK_BYTES }>(f[4]);
                    assert_eq!($m::validate_ek(&ek).is_ok(), f[3] == "1", "ek check, tcId {}", f[2]);
                    if f[3] == "0" {
                        assert_eq!($m::encapsulate_deterministic(&ek, &[7; 32]).unwrap_err(), $m::$Err::InvalidKey);
                    }
                }
            }

            #[test]
            fn round_trips_over_seeds_and_rng() {
                for i in 0..16u8 {
                    let dk = $Key::keygen_from_seed(&[i; 32], &[i ^ 0xa5; 32]);
                    let (ct, ss) = $m::encapsulate_deterministic(dk.encapsulation_key(), &[i.wrapping_mul(29); 32]).unwrap();
                    assert_eq!(dk.decapsulate(&ct).unwrap(), ss);
                }
                let dk = $Key::generate();
                let (ct, ss) = $m::encapsulate(dk.encapsulation_key()).unwrap();
                assert_eq!(dk.decapsulate(&ct).unwrap(), ss);
            }

            #[test]
            fn a_modified_decapsulation_key_hash_is_refused() {
                let dk = $Key::keygen_from_seed(&[1; 32], &[2; 32]);
                let mut enc = *dk.to_bytes();
                enc[$m::DK_BYTES - 64] ^= 1; // first byte of the embedded H(ek)
                assert_eq!($Key::from_bytes(&enc).err(), Some($m::$Err::InvalidDecapsKey));
            }

            #[test]
            fn one_flipped_bit_in_every_ciphertext_byte_yields_implicit_rejection() {
                let z = [0x5a; 32];
                let dk = $Key::keygen_from_seed(&[0x3c; 32], &z);
                let (ct, ss) = $m::encapsulate_deterministic(dk.encapsulation_key(), &[0x77; 32]).unwrap();
                assert_eq!(dk.decapsulate(&ct).unwrap(), ss);
                for pos in 0..$m::CT_BYTES {
                    let mut bad = ct;
                    bad[pos] ^= 1 << (pos % 8);
                    let got = dk.decapsulate(&bad).unwrap();
                    let part = if pos < $m::CT_U_BYTES { "u" } else { "v" };
                    assert_ne!(got, ss, "flip in {part} byte {pos} still decapsulated to the real key");
                    assert_eq!(got, implicit_rejection(&z, &bad), "flip in {part} byte {pos}: not J(z || c')");
                }
            }
        }
    };
}

mlkem_suite!(mlkem768_suite, mlkem768, MlKem768DecapsKey, MlKem768Error, "768", ek: 1184, dk: 2400, ct: 1088);
mlkem_suite!(mlkem1024_suite, mlkem1024, MlKem1024DecapsKey, MlKem1024Error, "1024", ek: 1568, dk: 3168, ct: 1568);
