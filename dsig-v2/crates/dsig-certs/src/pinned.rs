//! The Lean-emitted descriptors this crate proves against, each loaded only under its pin.
//! Regenerate with `lake exe dsig-emit` (`Dsig.Emit.Certs.certEmittedDescriptors`,
//! `Dsig.Emit.Certs.lpEmittedDescriptors`, `Dsig.Emit.Datalog.datalogFixtures`).

use dsig_piop::PiopDescriptor;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pinned {
    /// `compileNfaAbsenceDescriptor (kthFromEndNfa 20) 6`.
    NfaAbsenceKth20,
    /// `compileNfaAbsenceDescriptor akiaNfa 7`.
    NfaAbsenceAkia,
    /// `compileBuchiProgressDescriptor 4 5 6`.
    BuchiProgress,
    /// `compileTropicalDualDescriptor 4 3 10` (`Dsig.Emit.Certs.lpEmittedDescriptors`).
    TropicalDualE16V8,
    /// `compileFarkasDescriptor 3 3 10` (`Dsig.Emit.Certs.lpEmittedDescriptors`).
    FarkasR8V3,
    /// `compileLpBoundDescriptor 4 3 10` (`Dsig.Emit.Certs.lpEmittedDescriptors`).
    LpBoundR16V3,
    /// `compileDatalogDescriptor` of `datalog_path.dl` (`Dsig.Emit.Datalog.datalogFixtures`).
    DatalogPath,
    /// `compileDatalogDescriptor` of `datalog_rbac.dl` (`Dsig.Emit.Datalog.datalogFixtures`).
    DatalogRbac,
    /// `compileStratDescriptor` of `strat_guard.dl` (`Dsig.Emit.Strat.stratFixtures`).
    StratGuard,
    /// The agent tool-call policy `policy_tool.policy` (`Dsig.Policy.Agent.policyFixtures`).
    PolicyTool,
}

impl Pinned {
    pub const ALL: [Pinned; 10] = [
        Pinned::NfaAbsenceKth20,
        Pinned::NfaAbsenceAkia,
        Pinned::BuchiProgress,
        Pinned::TropicalDualE16V8,
        Pinned::FarkasR8V3,
        Pinned::LpBoundR16V3,
        Pinned::DatalogPath,
        Pinned::DatalogRbac,
        Pinned::StratGuard,
        Pinned::PolicyTool,
    ];

    pub fn name(self) -> &'static str {
        match self {
            Pinned::NfaAbsenceKth20 => "nfa_absence_kth20",
            Pinned::NfaAbsenceAkia => "nfa_absence_akia",
            Pinned::BuchiProgress => "buchi_progress",
            Pinned::TropicalDualE16V8 => "tropical_dual_e16_v8",
            Pinned::FarkasR8V3 => "farkas_r8_v3",
            Pinned::LpBoundR16V3 => "lp_bound_r16_v3",
            Pinned::DatalogPath => "datalog_path",
            Pinned::DatalogRbac => "datalog_rbac",
            Pinned::StratGuard => "strat_guard",
            Pinned::PolicyTool => "policy_tool",
        }
    }

    /// `(dCBOR bytes, pin)`.
    pub fn artifact(self) -> (&'static [u8], &'static str) {
        match self {
            Pinned::NfaAbsenceKth20 => (
                include_bytes!("../descriptors/nfa_absence_kth20.dsig.cbor"),
                "f8e45a3c4ebdf50bb98e9cc5dcad1b3fc40e303fc75d5556de65f09da9784d45",
            ),
            Pinned::NfaAbsenceAkia => (
                include_bytes!("../descriptors/nfa_absence_akia.dsig.cbor"),
                "4c96e225acbe0b416d53b2f46426a7731a638a13f300c50ad213febe99441c89",
            ),
            Pinned::BuchiProgress => (
                include_bytes!("../descriptors/buchi_progress.dsig.cbor"),
                "d66a3810ca1a1d6aba7538dbe721b4c4e975c7543a1ca0d5929fb7363eff2d8b",
            ),
            Pinned::TropicalDualE16V8 => (
                include_bytes!("../descriptors/tropical_dual_e16_v8.dsig.cbor"),
                "7f7ae6ead2f79a146c8703052c1237b681ff53c5124966acfa3ade2d54675cc2",
            ),
            Pinned::FarkasR8V3 => (
                include_bytes!("../descriptors/farkas_r8_v3.dsig.cbor"),
                "3b7f2047d30c14d5a9d6586ab4304e44a978e69f31d3076bf06ff43e26106a58",
            ),
            Pinned::LpBoundR16V3 => (
                include_bytes!("../descriptors/lp_bound_r16_v3.dsig.cbor"),
                "8fff148d35d5c77efd3f960a4e05c2aa5352a79943c3940e79f244e7c68c1ed5",
            ),
            Pinned::DatalogPath => (
                include_bytes!("../descriptors/datalog_path.dsig.cbor"),
                "7758a8a4ade19ab832c323e7d5800a2efdd6d359ff6453300d1503c574cc99db",
            ),
            Pinned::DatalogRbac => (
                include_bytes!("../descriptors/datalog_rbac.dsig.cbor"),
                "40fb78ac86eecea7589b16b166179b7489fd4f1e06c1e205444fb800ac1d4910",
            ),
            Pinned::StratGuard => (
                include_bytes!("../descriptors/strat_guard.dsig.cbor"),
                "a27ddec4de36ae6fed8a4d7a4ff89de6b883c8719e9d9f8f3676d852bc6d3799",
            ),
            Pinned::PolicyTool => (
                include_bytes!("../descriptors/policy_tool.dsig.cbor"),
                "4ca64503436aedddd5cab67e02e52a5d0733aedd8923bd9a91138f9944591972",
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
