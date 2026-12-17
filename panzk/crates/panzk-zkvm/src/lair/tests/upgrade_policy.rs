//! Receiver-local rules for one escrow optimization. The class floor stays the pinned
//! Lean interface. Each Lair chooses its extra obligations independently.

use crate::bushel_host::{Digest50, FloorChecker, table_digest};
use crate::floor_checker::{
    MethodShape, ZkHolFloor, ZkHolFloorChecker, ZkLeanFloor, ZkLeanFloorChecker, table_naming,
    zklean_floor_digest,
};
use crate::zolean::{UpgradeAct, UpgradeCode};
use dsig_field::keccak::digest50_framed as digest50;

// UpgradeFloor.Op in constructor order: spend, expire, spendN. Table digests also
// commit to order and both flags, which the underlying floor theorems don't specify.
pub(super) const METHODS: &[MethodShape] = &[(0, false, false), (1, true, false), (2, false, true)];
pub(super) const MIN_DROP: u64 = 8;
pub(super) const MAX_NEW_MEASURE: u64 = 1;
const METER_BUDGET: u64 = 13;
const METER_K: u64 = 8;

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Requirement {
    Lean,
    Both,
    // Local interpretation and batch induction for precisely the pinned table.
    HolWithBatch,
    Refuse,
}

/// One signed cert field. Length-prefix the Lean certificate (empty for the local bridge). The optional
/// HOL certificate occupies the entire remainder.
pub(super) fn bundle(lean: &[u8], hol: Option<&[u8]>) -> Vec<u8> {
    let n = u32::try_from(lean.len()).unwrap().to_le_bytes();
    [&n[..], lean, hol.unwrap_or_default()].concat()
}

#[derive(Clone, Copy)]
struct Program {
    vk: Digest50,
    code: UpgradeCode,
    statement: Digest50,
}

impl Program {
    fn pinned(floor: &ZkLeanFloor, code: UpgradeCode) -> Self {
        let s = floor
            .statements()
            .iter()
            .find(|s| s.code.to_upgrade_code() == Some(code))
            .unwrap();
        let table = table_naming(floor.circuit_for(&s.commitment), METHODS);
        Self {
            vk: table_digest(&table),
            code,
            statement: zklean_floor_digest(&floor.env.env_root, &s.goal_hash),
        }
    }

    /// UpgradeBridge.bind_step identifies the four spend/expire observations
    /// with GateStep::New. The receiver pins the remaining batch opcode too.
    /// HOL alone neither identifies the code nor proves the batch case.
    fn supporting_floor(self) -> Option<ZkHolFloor> {
        match self.code {
            UpgradeCode {
                on_settle: UpgradeAct::Settle,
                on_close: UpgradeAct::Close,
                on_spend: UpgradeAct::SpendBatch,
                on_expired: UpgradeAct::Refuse,
            } => Some(ZkHolFloor::upgrade_gate().unwrap()),
            _ => None,
        }
    }

    /// UpgradeFloor.evalStep on the admitted pair, with a count of constructed Tabs.
    /// The reflection encoding names Lean's spendOne "Settle" and spendN "Spend".
    /// The separate zolean tab helper has different close and overdraft semantics.
    fn eval(
        self,
        expired: bool,
        budget: u64,
        selector: u64,
        k: u64,
    ) -> Option<((bool, u64), u128)> {
        let live_act = match selector {
            0 => self.code.on_settle,
            1 => self.code.on_close,
            2 => self.code.on_spend,
            _ => return None,
        };
        let mut count = 0u128; // even 1 + u64::MAX fits
        let mut tab = |phase, balance| {
            count += 1;
            (phase, balance)
        };
        let act = if expired {
            self.code.on_expired
        } else {
            live_act
        };
        let result = match act {
            UpgradeAct::Refuse => tab(expired, budget),
            UpgradeAct::Close => tab(true, budget),
            UpgradeAct::Settle => tab(false, budget.saturating_sub(1)),
            UpgradeAct::SpendBatch => tab(false, budget.saturating_sub(k)),
            UpgradeAct::SpendIter => {
                let mut state = tab(false, budget);
                for _ in 0..k {
                    state = tab(false, state.1.saturating_sub(1));
                }
                state
            }
        };
        Some((result, count))
    }
}

pub(super) struct UpgradePolicy {
    requirement: Requirement,
    iter: Program,
    batch: Program,
    approved_floor: Digest50,
    lean: ZkLeanFloorChecker,
    hol: ZkHolFloorChecker,
    hol_floor: Digest50,
    hol_vk: Digest50,
}

impl Clone for UpgradePolicy {
    fn clone(&self) -> Self {
        Self::new(self.requirement)
    }
}

impl UpgradePolicy {
    pub(super) fn new(requirement: Requirement) -> Self {
        let floor = ZkLeanFloor::upgrade_gate().unwrap();
        let iter = Program::pinned(&floor, UpgradeCode::FLOOR_CODE);
        let batch = Program::pinned(&floor, UpgradeCode::NEW_CODE);
        let mut lean = ZkLeanFloorChecker::new();
        let approved_floor = lean.add(floor);

        // HOL names its own circuit over the same ordered selectors and flags.
        let support = batch.supporting_floor().unwrap();
        let hol_vk = table_digest(&table_naming(support.circuit_name(), METHODS));
        let mut hol = ZkHolFloorChecker::new();
        let hol_floor = hol.add(support);
        Self {
            requirement,
            iter,
            batch,
            approved_floor,
            lean,
            hol,
            hol_floor,
            hol_vk,
        }
    }

    /// Recompute from local configuration when reopening a checkpoint. The v1
    /// interpretation includes the reflection and HOL bridge rules above, the
    /// ordered preservation theorem and the live spendN constructor meter.
    /// The checkpoint must still authenticate the actual class and payment terms.
    pub(super) fn commitment(&self) -> Digest50 {
        let requirement = match self.requirement {
            Requirement::Lean => 1,
            Requirement::Both => 2,
            Requirement::HolWithBatch => 3,
            Requirement::Refuse => 4,
        };
        // Lean statement and HOL floor digests include the verifier book,
        // environment or theory root and goal. The Lean interface omits these.
        digest50(
            b"lair.funded-upgrade.policy.v1",
            &[
                &[requirement],
                &[self.lean.profile().id(), self.hol.profile().id()],
                b"padded-uniform-qrom128",
                &self.approved_floor,
                &self.iter.statement,
                &self.iter.code.pack_cmd(false).to_le_bytes(),
                &self.iter.vk,
                &self.batch.statement,
                &self.batch.code.pack_cmd(false).to_le_bytes(),
                &self.batch.vk,
                &self.hol_floor,
                &self.hol_vk,
                &METER_BUDGET.to_le_bytes(),
                &METER_K.to_le_bytes(),
                &MIN_DROP.to_le_bytes(),
                &MAX_NEW_MEASURE.to_le_bytes(),
            ],
        )
    }

    fn program(&self, vk: &Digest50) -> Option<Program> {
        [self.iter, self.batch].into_iter().find(|p| &p.vk == vk)
    }

    /// Resolve the exact executable table from local approved definitions.
    pub(super) fn batch_table(&self) -> Vec<crate::bushel_host::MethodEntry> {
        let floor = self.lean.floor(&self.approved_floor).unwrap();
        let stmt = floor
            .statements()
            .iter()
            .find(|s| s.code.to_upgrade_code() == Some(self.batch.code))
            .unwrap();
        table_naming(floor.circuit_for(&stmt.commitment), METHODS)
    }

    /// Dispatch by the installed table. Returns (expired, remaining budget).
    pub(super) fn run(
        &self,
        vk: &Digest50,
        expired: bool,
        budget: u64,
        selector: u64,
        k: u64,
    ) -> Option<(bool, u64)> {
        Some(self.program(vk)?.eval(expired, budget, selector, k)?.0)
    }
}

impl FloorChecker for UpgradePolicy {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        let Some((len, rest)) = cert.split_at_checked(4) else {
            return false;
        };
        let n = u32::from_le_bytes(len.try_into().unwrap()) as usize;
        let Some((proof, support)) = rest.split_at_checked(n) else {
            return false;
        };
        if *floor != self.approved_floor {
            return false;
        }
        if self.requirement == Requirement::HolWithBatch && vk == &self.batch.vk {
            // UpgradeBridge.same_iff and installed_history supply the local
            // interpretation and induction. Require a padded proof of the
            // pinned HOL judgment. Reject surplus material on this route.
            return proof.is_empty() && self.hol.check(&self.hol_vk, &self.hol_floor, support);
        }
        if self.program(vk).is_none() || !self.lean.check(vk, floor, proof) {
            return false;
        }
        if vk == &self.iter.vk {
            return support.is_empty();
        }
        match self.requirement {
            Requirement::Refuse | Requirement::HolWithBatch => false,
            Requirement::Lean if support.is_empty() => true,
            Requirement::Lean | Requirement::Both => {
                self.hol.check(&self.hol_vk, &self.hol_floor, support)
            }
        }
    }

    fn measure_of(&self, vk: &Digest50) -> u64 {
        // ProofBody.Escrow.meter_exact: live spendN 8, any budget. This
        // measures source Tab results, excluding Nat work and proof costs.
        let Some(p) = self.program(vk) else {
            return u64::MAX;
        };
        u64::try_from(p.eval(false, METER_BUDGET, 2, METER_K).unwrap().1).unwrap()
    }

    fn check_preserves(&self, old: &Digest50, new: &Digest50, _cert: &[u8]) -> bool {
        // meta_step checks the floor evidence separately. The receiver trusts
        // ProofBody.Escrow.batch_same for precisely this ordered pair, including
        // saturating subtraction on all budgets and batch sizes. Neither floor
        // certificate by itself establishes this stronger equality.
        old == &self.iter.vk && new == &self.batch.vk
    }
}

#[test]
fn checkpoint_pins_receiver_policy() {
    let mut commitments = std::collections::BTreeSet::new();
    for requirement in [
        Requirement::Lean,
        Requirement::Both,
        Requirement::HolWithBatch,
        Requirement::Refuse,
    ] {
        let policy = UpgradePolicy::new(requirement);
        let expected = policy.commitment();
        assert_eq!(policy.clone().commitment(), expected);
        assert!(commitments.insert(expected));
    }
}

#[test]
fn pinned_pair_preserves_escrow_and_counts_tabs() {
    let policy = UpgradePolicy::new(Requirement::Refuse);
    let (old, new) = (policy.iter.vk, policy.batch.vk);
    assert!(policy.iter.supporting_floor().is_none());
    assert_eq!((policy.measure_of(&old), policy.measure_of(&new)), (9, 1));
    assert!(policy.check_preserves(&old, &new, &[]));
    assert!(!policy.check_preserves(&new, &old, &[]));
    for vk in [&old, &new] {
        assert_eq!(policy.run(vk, false, 0, 0, 0), Some((false, 0)));
        assert_eq!(policy.run(vk, false, 13, 0, 0), Some((false, 12)));
        assert_eq!(policy.run(vk, false, 13, 1, 0), Some((true, 13)));
        assert_eq!(policy.run(vk, false, 3, 2, 8), Some((false, 0)));
        assert_eq!(policy.run(vk, false, 13, 2, 0), Some((false, 13)));
        assert_eq!(policy.run(vk, false, 13, 2, 8), Some((false, 5)));
        for selector in 0..=2 {
            assert_eq!(policy.run(vk, true, 13, selector, 8), Some((true, 13)));
        }
        assert_eq!(policy.run(vk, true, 13, 3, 8), None);
    }
    let unknown = table_digest(&[]);
    assert_eq!(policy.measure_of(&unknown), u64::MAX);
    assert_eq!(policy.run(&unknown, false, 13, 2, 8), None);
    assert!(!policy.check_preserves(&old, &unknown, &[]));
}
