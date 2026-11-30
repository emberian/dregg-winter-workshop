//! The Lean-emitted descriptors this crate proves against, each loaded only under its pin.
//! Regenerate with `lake exe dsig-emit` (`Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors`,
//! `Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors`,
//! `Dsig.Emit.Aes128Gcm.aes128GcmPtEmittedDescriptors`, `Dsig.Emit.P256.p256EmittedDescriptors`,
//! `Dsig.Emit.MlDsa.mlDsaEmittedDescriptors`).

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
    /// `mlDsa65DescriptorK` (Keccak-f inside, `Dsig.Emit.MlDsa.KeccakF`).
    MlDsa65Verify,
}

impl Pinned {
    pub const ALL: [Pinned; 10] = [
        Pinned::Sha256Compress,
        Pinned::Aes128GcmM2,
        Pinned::Aes128GcmM4,
        Pinned::Aes128GcmM7,
        Pinned::Aes128GcmPtM2N1,
        Pinned::Aes128GcmPtM4N1,
        Pinned::Aes128GcmPtM7N4,
        Pinned::P256Modmul,
        Pinned::P256Ecdsa,
        Pinned::MlDsa65Verify,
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
            Pinned::MlDsa65Verify => "mldsa65_verify",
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
                "978015e5cb5140e977f09cb1abb2233846734e95220c349ed635921f23cd24a5",
            ),
            Pinned::Aes128GcmPtM4N1 => (
                include_bytes!("../descriptors/aes128_gcm_pt_m4_n1.dsig.cbor"),
                "2b0f7ae171a96f62b4c4d1a38c0092c29ae43a1f4e5f2bdd96388eb13fbb46c1",
            ),
            Pinned::Aes128GcmPtM7N4 => (
                include_bytes!("../descriptors/aes128_gcm_pt_m7_n4.dsig.cbor"),
                "beb29ae6e8d79289816c88c353a34833e7245331410e5c06d6c0c3f61f3e3b91",
            ),
            Pinned::P256Modmul => (
                include_bytes!("../descriptors/p256_modmul.dsig.cbor"),
                "8705f59affdd6fdfb73aaf9b7bd5cbb87af14d31e1ff4fb0d1d3fafbc5a96dfb",
            ),
            Pinned::P256Ecdsa => (
                include_bytes!("../descriptors/p256_ecdsa.dsig.cbor"),
                "d65eabbd6eb6feb12c5964e1c88b37cf29f210344d8c84fe758537d4592ea247",
            ),
            Pinned::MlDsa65Verify => (
                include_bytes!("../descriptors/mldsa65_verify.dsig.cbor"),
                "bcf66c3337b36d0a86454abbee9980c7daf850d9d745b47f06700911e4f7ad2e",
            ),
        }
    }

    pub fn load(self) -> PiopDescriptor {
        let (bytes, pin_hex) = self.artifact();
        PiopDescriptor::from_canonical_dcbor(bytes, &pin(pin_hex)).expect("pinned descriptor")
    }
}

fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}
