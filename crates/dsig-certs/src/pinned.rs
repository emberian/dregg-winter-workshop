//! The Lean-emitted descriptors this crate proves against, each loaded only under its pin.
//! Regenerate with `lake exe dsig-emit` (`Dsig.Emit.Certs.certEmittedDescriptors`).

use dsig_piop::PiopDescriptor;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pinned {
    /// `compileNfaAbsenceDescriptor (kthFromEndNfa 20) 6`.
    NfaAbsenceKth20,
    /// `compileNfaAbsenceDescriptor akiaNfa 7`.
    NfaAbsenceAkia,
}

impl Pinned {
    pub const ALL: [Pinned; 2] = [Pinned::NfaAbsenceKth20, Pinned::NfaAbsenceAkia];

    pub fn name(self) -> &'static str {
        match self {
            Pinned::NfaAbsenceKth20 => "nfa_absence_kth20",
            Pinned::NfaAbsenceAkia => "nfa_absence_akia",
        }
    }

    /// `(dCBOR bytes, pin)`.
    pub fn artifact(self) -> (&'static [u8], &'static str) {
        match self {
            Pinned::NfaAbsenceKth20 => (
                include_bytes!("../descriptors/nfa_absence_kth20.dsig.cbor"),
                "9193f6b1efa83f6c3a34b442ada3cb0b21193e04889c9b6d7cb1af7760dda0e3",
            ),
            Pinned::NfaAbsenceAkia => (
                include_bytes!("../descriptors/nfa_absence_akia.dsig.cbor"),
                "5589a77da1c95ef080dcd7a5b768501c99da38d47d2015fed0afc85854ad0330",
            ),
        }
    }

    pub fn load(self) -> PiopDescriptor {
        let (bytes, pin_hex) = self.artifact();
        PiopDescriptor::from_canonical_dcbor(bytes, &pin(pin_hex)).expect("pinned descriptor")
    }
}

/// A descriptor whose pin the caller supplies (Law `L0`), e.g. one printed by `dsig-emit nfa`.
pub fn load_user(bytes: &[u8], pin: &[u8; 32]) -> Result<PiopDescriptor, dsig_piop::DescriptorError> {
    PiopDescriptor::from_canonical_dcbor(bytes, pin)
}

fn pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}
