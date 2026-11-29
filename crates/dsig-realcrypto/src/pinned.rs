//! The Lean-emitted descriptors this crate proves against, each loaded only under its pin.
//! Regenerate with `lake exe dsig-emit` (`Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors`,
//! `Dsig.Emit.Aes128Gcm.aes128GcmEmittedDescriptors`).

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
}

impl Pinned {
    pub const ALL: [Pinned; 4] = [
        Pinned::Sha256Compress,
        Pinned::Aes128GcmM2,
        Pinned::Aes128GcmM4,
        Pinned::Aes128GcmM7,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Pinned::Sha256Compress => "sha256_compress",
            Pinned::Aes128GcmM2 => "aes128_gcm_m2",
            Pinned::Aes128GcmM4 => "aes128_gcm_m4",
            Pinned::Aes128GcmM7 => "aes128_gcm_m7",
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
