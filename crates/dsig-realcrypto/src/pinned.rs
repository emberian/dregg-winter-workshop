//! The Lean-emitted descriptors this crate proves against, each loaded only under its pin.
//! Regenerate with `lake exe dsig-emit` (`Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors`,
//! `Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors`,
//! `Dsig.Emit.Aes128Gcm.aes128GcmPtEmittedDescriptors`, `Dsig.Emit.P256.p256EmittedDescriptors`,
//! `Dsig.Emit.MlDsa.mlDsaEmittedDescriptors`, `Dsig.Emit.P256.Link.linkEmittedDescriptors`).

use dsig_piop::PiopDescriptor;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pinned {
    /// `compileSha256CompressDescriptor 7`.
    Sha256Compress,
    /// `aes128GcmDescriptor 2`.
    Aes128GcmM2,
    /// `aes128GcmDescriptor 4`.
    Aes128GcmM4,
    /// `aes128GcmDescriptor 7`.
    Aes128GcmM7,
    /// `aes128GcmPtDescriptor 2 1`.
    Aes128GcmPtM2N1,
    /// `aes128GcmPtDescriptor 4 1`.
    Aes128GcmPtM4N1,
    /// `aes128GcmPtDescriptor 7 4`.
    Aes128GcmPtM7N4,
    /// `p256ModmulDescriptor`.
    P256Modmul,
    /// `p256EcdsaDescriptor`.
    P256Ecdsa,
    /// `p256EcdsaDescriptorA`: byte limbs, range pulls, Solinas fold.
    P256EcdsaA,
    /// `p256EcdsaDescriptorAShared`: `P256EcdsaA` with one shared range pull.
    P256EcdsaAShared,
    /// `p256EcdsaDescriptorALinked`: `P256EcdsaAShared` with committed `(qx, qy, e)` composed
    /// with the 3-repetition `GF(2^128)` MAC link in one hiding WHIR commitment.
    P256EcdsaALinked,
    /// `mlDsa65DescriptorK` (Keccak-f inside, `Dsig.Emit.MlDsa.KeccakF`).
    MlDsa65Verify,
    /// `mlDsa65ResidueDescriptor` (`w'_approx` by one eval check instead of the row machine).
    MlDsa65Residue,
    /// `Dsig.Emit.P256.Link.linkDescriptor 1`: the passkey's MAC link, one repetition.
    P256Link1,
    /// `Dsig.Emit.P256.Link.linkDescriptor 3`: the passkey's MAC link, three repetitions.
    P256Link3,
}

impl Pinned {
    pub const ALL: [Pinned; 16] = [
        Pinned::Sha256Compress,
        Pinned::Aes128GcmM2,
        Pinned::Aes128GcmM4,
        Pinned::Aes128GcmM7,
        Pinned::Aes128GcmPtM2N1,
        Pinned::Aes128GcmPtM4N1,
        Pinned::Aes128GcmPtM7N4,
        Pinned::P256Modmul,
        Pinned::P256Ecdsa,
        Pinned::P256EcdsaA,
        Pinned::P256EcdsaAShared,
        Pinned::P256EcdsaALinked,
        Pinned::MlDsa65Verify,
        Pinned::MlDsa65Residue,
        Pinned::P256Link1,
        Pinned::P256Link3,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Pinned::Sha256Compress => "sha256_compress",
            Pinned::Aes128GcmM2 => "aes128_gcm_m2",
            Pinned::Aes128GcmM4 => "aes128_gcm_m4",
            Pinned::Aes128GcmM7 => "aes128_gcm_m7",
            Pinned::Aes128GcmPtM2N1 => "aes128_gcm_pt_m2_n1",
            Pinned::Aes128GcmPtM4N1 => "aes128_gcm_pt_m4_n1",
            Pinned::Aes128GcmPtM7N4 => "aes128_gcm_pt_m7_n4",
            Pinned::P256Modmul => "p256_modmul",
            Pinned::P256Ecdsa => "p256_ecdsa",
            Pinned::P256EcdsaA => "p256_ecdsa_a",
            Pinned::P256EcdsaAShared => "p256_ecdsa_a_shared",
            Pinned::P256EcdsaALinked => "p256_ecdsa_a_linked",
            Pinned::MlDsa65Verify => "mldsa65_verify",
            Pinned::MlDsa65Residue => "mldsa65_residue",
            Pinned::P256Link1 => "p256_link_r1",
            Pinned::P256Link3 => "p256_link_r3",
        }
    }

    /// `(dCBOR bytes, pin)`.
    pub fn artifact(self) -> (&'static [u8], &'static str) {
        match self {
            Pinned::Sha256Compress => (
                include_bytes!("../descriptors/sha256_compress.dsig.cbor"),
                "36d0ff34a68055f76870400f5df88a7ebc0e57f73d9878cb8c4bd1c0e3f29565",
            ),
            Pinned::Aes128GcmM2 => (
                include_bytes!("../descriptors/aes128_gcm_m2.dsig.cbor"),
                "b36a2954ab60c425453ccdcec9c096efc788a751ddbd49e98530820f5ce7dcb4",
            ),
            Pinned::Aes128GcmM4 => (
                include_bytes!("../descriptors/aes128_gcm_m4.dsig.cbor"),
                "004f75f39243a15a5ab326c9659c5bef95a54285cd29c488d49fd316abafc2e8",
            ),
            Pinned::Aes128GcmM7 => (
                include_bytes!("../descriptors/aes128_gcm_m7.dsig.cbor"),
                "aa540684a12192444a5d176775aa9c24c11b6e5e0f1328aead94d3f97ba1276f",
            ),
            Pinned::Aes128GcmPtM2N1 => (
                include_bytes!("../descriptors/aes128_gcm_pt_m2_n1.dsig.cbor"),
                "93825333615ce9c74ee812815de0d127b4e97e2ba960e3376877697c84d792c1",
            ),
            Pinned::Aes128GcmPtM4N1 => (
                include_bytes!("../descriptors/aes128_gcm_pt_m4_n1.dsig.cbor"),
                "d378677da83373ecb9554b8f1a59f93303db2bb5d3623beddb91354ac891e271",
            ),
            Pinned::Aes128GcmPtM7N4 => (
                include_bytes!("../descriptors/aes128_gcm_pt_m7_n4.dsig.cbor"),
                "eec9dea7b87544df6efd9a3738520e631e7df4e941fc0263999397861f939095",
            ),
            Pinned::P256Modmul => (
                include_bytes!("../descriptors/p256_modmul.dsig.cbor"),
                "8705f59affdd6fdfb73aaf9b7bd5cbb87af14d31e1ff4fb0d1d3fafbc5a96dfb",
            ),
            Pinned::P256Ecdsa => (
                include_bytes!("../descriptors/p256_ecdsa.dsig.cbor"),
                "d65eabbd6eb6feb12c5964e1c88b37cf29f210344d8c84fe758537d4592ea247",
            ),
            Pinned::P256EcdsaA => (
                include_bytes!("../descriptors/p256_ecdsa_a.dsig.cbor"),
                "927719aa7af728686c4e8eb7b48f64097a875a1c23d2467ac895ecd83705f11b",
            ),
            Pinned::P256EcdsaAShared => (
                include_bytes!("../descriptors/p256_ecdsa_a_shared.dsig.cbor"),
                "e2fac2914e48a619e2228366aeb4249e1bb997d89bc93dc9e99f9254ee1b52b0",
            ),
            Pinned::P256EcdsaALinked => (
                include_bytes!("../descriptors/p256_ecdsa_a_linked.dsig.cbor"),
                "91bc87e8b1a536ed7539f1501791c0136db2eb30355ef821b916a6f0684a37a8",
            ),
            Pinned::MlDsa65Verify => (
                include_bytes!("../descriptors/mldsa65_verify.dsig.cbor"),
                "115ade03a2396916e6b151a71e2f010affa32b1fbf7d6beb46526adc0875091a",
            ),
            Pinned::MlDsa65Residue => (
                include_bytes!("../descriptors/mldsa65_residue.dsig.cbor"),
                "246957bf75b3e9ac32d47435e45fc9d1a784c756be853fc83fa0562914a3bb22",
            ),
            Pinned::P256Link1 => (
                include_bytes!("../descriptors/p256_link_r1.dsig.cbor"),
                "c553ac787d6651e565f64038fbbf0082aa8cf4b26b4f97f4439661e764df3bd3",
            ),
            Pinned::P256Link3 => (
                include_bytes!("../descriptors/p256_link_r3.dsig.cbor"),
                "d423362566fdf276e705712211e04e99960ee173da533b47e07ee847b15b1a63",
            ),
        }
    }

    pub fn load(self) -> PiopDescriptor {
        let (bytes, pin_hex) = self.artifact();
        let dcbor_pin = pin(pin_hex);
        let (image, cache_pin_hex): (&[u8], &str) = match self {
            Pinned::P256EcdsaALinked => (
                include_bytes!("../descriptors/p256_ecdsa_a_linked.ir"),
                "f5c8cec843d7041ecc73b78143eff6730d94f32565caa3512876878af45b0c70",
            ),
            Pinned::P256EcdsaAShared => (
                include_bytes!("../descriptors/p256_ecdsa_a_shared.ir"),
                "421ff21df7d56ddcc251b4d4d00d11972f1cc8b21e8b99e761875301eeb1f3a1",
            ),
            _ => return PiopDescriptor::from_canonical_dcbor(bytes, &dcbor_pin).expect("pinned descriptor"),
        };
        PiopDescriptor::from_pinned_cache(image, bytes, &dcbor_pin, &pin(cache_pin_hex))
            .expect("pinned compiled descriptor")
    }
}

fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn compiled_circuit_caches_match_validated_descriptors() {
        for id in [Pinned::P256EcdsaALinked, Pinned::P256EcdsaAShared] {
            let (bytes, hash) = id.artifact();
            let canonical = PiopDescriptor::from_canonical_dcbor(bytes, &pin(hash)).unwrap();
            assert_eq!(canonical.cache_bytes(), id.load().cache_bytes());
        }
    }

    #[test]
    fn rejects_corrupted_circuit_cache_file() {
        use dsig_piop::DescriptorError;
        let id = Pinned::P256EcdsaALinked;
        let mut image = id.load().cache_bytes();
        let expected = pin(id.artifact().1);
        let expected_cache = pin("f5c8cec843d7041ecc73b78143eff6730d94f32565caa3512876878af45b0c70");
        assert_eq!(
            PiopDescriptor::from_pinned_cache(
                &image,
                id.artifact().0,
                &pin(Pinned::P256EcdsaAShared.artifact().1),
                &expected_cache,
            )
            .unwrap_err(),
            DescriptorError::PinMismatch
        );
        // Reusing the 0x21 dCBOR pin as the 0x25 cache pin must fail.
        assert_eq!(
            PiopDescriptor::from_pinned_cache(&image, id.artifact().0, &expected, &expected).unwrap_err(),
            DescriptorError::PinMismatch
        );
        let midpoint = image.len() / 2;
        image[midpoint] ^= 1;
        let mut fname = String::from("p256-cache-");
        fname.push_str(&std::process::id().to_string());
        fname.push_str(".ir");
        let path = std::env::temp_dir().join(fname);
        let mut file = std::fs::File::create_new(&path).unwrap();
        std::io::Write::write_all(&mut file, &image).unwrap();
        drop(file);
        let bytes = std::fs::read(&path).unwrap();
        std::fs::remove_file(path).unwrap();
        assert_eq!(
            PiopDescriptor::from_pinned_cache(&bytes, id.artifact().0, &expected, &expected_cache).unwrap_err(),
            DescriptorError::PinMismatch
        );
        assert_eq!(
            PiopDescriptor::from_pinned_cache(&bytes[..midpoint], id.artifact().0, &expected, &expected_cache).unwrap_err(),
            DescriptorError::PinMismatch
        );
    }
}
