//! The Lean-emitted descriptors this crate proves against, each loaded only under its pin.
//! Regenerate with `lake exe dsig-emit` (`Dsig.Emit.RealCrypto.realCryptoEmittedDescriptors`).

use dsig_piop::PiopDescriptor;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pinned {
    /// `compileSha256CompressDescriptor 7`.
    Sha256Compress,
}

impl Pinned {
    pub const ALL: [Pinned; 1] = [Pinned::Sha256Compress];

    pub fn name(self) -> &'static str {
        match self {
            Pinned::Sha256Compress => "sha256_compress",
        }
    }

    /// `(dCBOR bytes, pin)`.
    pub fn artifact(self) -> (&'static [u8], &'static str) {
        match self {
            Pinned::Sha256Compress => (
                include_bytes!("../descriptors/sha256_compress.dsig.cbor"),
                "561c1f5ce68898897d70b9dee59d1439dd3ca7493b040c5258d85ad2c9e5de98",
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
