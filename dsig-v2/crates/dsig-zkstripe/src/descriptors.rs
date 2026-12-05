//! The three Lean-emitted descriptors (`Dsig.ZkStripe.CallTree`, written by `lake exe dsig-emit`)
//! and the pins a verifier trusts them by. Nothing here interprets a descriptor: the bytes are
//! handed to [`PiopDescriptor::from_canonical_dcbor`], which checks the pin before parsing.

use dsig_piop::{DescriptorError, PiopDescriptor};

/// Hop 1: byte-class JSON `DetVpa` with `bclass` and in-circuit `Poseidon2` segment binding.
pub const JSON_CBOR: &[u8] = include_bytes!("../descriptors/zkstripe_json.dsig.cbor");
pub const JSON_PIN: &str = "5c5f9b937a183e608252c2db5067f15932d07fb3a9856feb613bf87a5e46d6df";

/// Hop 2: policy manifest `CborTreeAut` (`compileCborTreeAutDescriptor zkPolicyAut 5 5`).
pub const POLICY_CBOR: &[u8] = include_bytes!("../descriptors/zkstripe_policy.dsig.cbor");
pub const POLICY_PIN: &str = "737e5dd79a987d474cd202104e6c3a72b9df599136a4b2aa63c29464af970bd1";

/// Hop 3: `□ ¬ exfiltrate` window cover with in-circuit `Poseidon2` segment binding.
pub const EXFIL_CBOR: &[u8] = include_bytes!("../descriptors/zkstripe_exfil.dsig.cbor");
pub const EXFIL_PIN: &str = "c63cb659a761f743f866332d537d07023179ff352f08f9262b780fdb83f9a345";

/// Parse a 64-character lowercase hex pin.
pub fn pin_from_hex(hex: &str) -> Option<[u8; 32]> {
    if hex.len() != 64 || !hex.bytes().all(|c| c.is_ascii_hexdigit()) {
        return None;
    }
    let mut out = [0u8; 32];
    for (i, o) in out.iter_mut().enumerate() {
        *o = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).ok()?;
    }
    Some(out)
}

/// The descriptor pins and the policy manifest digest a verifier accepts. A receipt never
/// supplies these (Law `L0`): the caller does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TrustedPins {
    pub json: [u8; 32],
    pub policy: [u8; 32],
    pub exfil: [u8; 32],
    /// [`crate::policy::manifest_digest`] of the organisation's policy manifest.
    pub policy_manifest: [u8; 32],
}

impl TrustedPins {
    /// The pins of the descriptors checked into this crate, with the given manifest digest.
    pub fn lean_emitted(policy_manifest: [u8; 32]) -> Self {
        Self {
            json: pin_from_hex(JSON_PIN).expect("pin literal"),
            policy: pin_from_hex(POLICY_PIN).expect("pin literal"),
            exfil: pin_from_hex(EXFIL_PIN).expect("pin literal"),
            policy_manifest,
        }
    }
}

/// The three loaded descriptors.
#[derive(Debug)]
pub struct CallTreeDescriptors {
    pub json: PiopDescriptor,
    pub policy: PiopDescriptor,
    pub exfil: PiopDescriptor,
}

impl CallTreeDescriptors {
    /// Load the embedded bytes against the caller's pins.
    pub fn load(pins: &TrustedPins) -> Result<Self, DescriptorError> {
        Self::load_bytes(JSON_CBOR, POLICY_CBOR, EXFIL_CBOR, pins)
    }

    /// Load arbitrary descriptor bytes against the caller's pins (a mutated file is refused here).
    pub fn load_bytes(json: &[u8], policy: &[u8], exfil: &[u8], pins: &TrustedPins) -> Result<Self, DescriptorError> {
        Ok(Self {
            json: PiopDescriptor::from_canonical_dcbor(json, &pins.json)?,
            policy: PiopDescriptor::from_canonical_dcbor(policy, &pins.policy)?,
            exfil: PiopDescriptor::from_canonical_dcbor(exfil, &pins.exfil)?,
        })
    }
}
