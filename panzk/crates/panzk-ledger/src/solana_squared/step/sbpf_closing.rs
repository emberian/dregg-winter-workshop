// SPDX-License-Identifier: AGPL-3.0-or-later
//! A verified stretch starts at the accumulated digest of the original claims,
//! including any left for another closing. Its outputs count transactions and name the root that the batch begins with.
//! A descriptor here must prove the *joined* statement. A standalone execution
//! trace, even one of the right ELF, is not a proof of any ledger claim.

pub mod mixed;

use super::{
    Root, StepError, ZERO,
    claims::Claim,
    fold::{Child, Keys, ROOMS},
    h,
    last_wire::LastWireProof,
    sbpf_evidence_book::{ABI, outs},
};
use crate::{sem_vm::SemOutcome, verifier_machine::Descriptor};

pub const MAX_TRANSACTIONS: usize = 64;
pub(super) const REGION: u64 = 20;
pub(super) const FIRST: usize = super::fold::FIRST_ROOM + ROOMS.len();
const _: () = assert!(FIRST == 6);

/// Descriptor slots after the two batch rooms. The fold rejects both slots
/// as span children. Only the execution region can use them.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Engine {
    Sparse,
    Batched,
}

impl Engine {
    fn index(self) -> usize {
        FIRST + usize::from(self == Self::Batched)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Stretch {
    pub instance: Root,
    pub before: Root,
    pub after: Root,
    pub count: usize,
}

impl Stretch {
    pub fn for_claims(instance: Root, before: Root, claims: &[Claim]) -> Result<Self, StepError> {
        let count = claims.len();
        if !(1..=MAX_TRANSACTIONS).contains(&count) {
            return Err(StepError::Shape("execution stretch outside 1..64"));
        }
        let mut after = before;
        for c in claims {
            if !(matches!(c, Claim::Evidence { .. })
                || count == 1 && matches!(c, Claim::Stuck { kind: dsig_solana_wire::ledger_run::CALL, .. }))
            {
                return Err(StepError::Shape("non-execution in an execution stretch"));
            }
            after = h(after, c.digest(&instance).ok_or(StepError::Shape("invalid evidence"))?);
        }
        Ok(Self {
            instance,
            before,
            after,
            count,
        })
    }

    fn follows(&self, instance: &Root, claims: &[Root], start: usize) -> bool {
        let Some((seen, rest)) = claims.split_at_checked(start) else {
            return false;
        };
        let Some(stretch) = rest.get(..self.count) else { return false };
        self.instance == *instance
            && (1..=MAX_TRANSACTIONS).contains(&self.count)
            && seen.iter().copied().fold(ZERO, h) == self.before
            && stretch.iter().copied().fold(self.before, h) == self.after
    }
}

#[derive(Debug, Clone)]
pub struct Executed {
    engine: Engine,
    stretch: Stretch,
    /// The root of the ledger that the child looked for deployed programs in: the first of the batch that takes it.
    first: Root,
    proof: LastWireProof,
}

impl Executed {
    /// Match the statement to the typed claims before preparing verifier
    /// advice. The child proof itself is verified by the closing program.
    pub fn new(engine: Engine, instance: Root, before: Root, claims: &[Claim], proof: LastWireProof) -> Result<Self, StepError> {
        if engine != Engine::Sparse && matches!(claims, [Claim::Stuck { .. }]) {
            return Err(StepError::Shape("only a joined sparse execution can discharge a failed call"));
        }
        let stretch = Stretch::for_claims(instance, before, claims)?;
        let s = &proof.statement;
        let first = s.outs.get(1..5).and_then(<[u64]>::first_chunk::<4>).copied();
        if proof.program.state_abi() != Some(ABI)
            || s.outcome != SemOutcome::Ok
            || s.args != instance
            || s.pre_root != before
            || s.settled_root != stretch.after
            || first.is_none_or(|r| s.outs != outs(stretch.count as u64, &r))
        {
            return Err(StepError::Shape("different execution statement"));
        }
        Ok(Self { engine, stretch, first: first.expect("checked above"), proof })
    }

    pub fn count(&self) -> usize {
        self.stretch.count
    }

    pub(super) fn append(&self, keys: &Keys, batch: &Child, start: usize, heap: &mut Vec<u64>, names: [u64; 2]) -> Result<Root, StepError> {
        let inst = batch
            .statement()
            .args
            .first_chunk::<4>()
            .ok_or(StepError::Shape("missing batch instance"))?;
        if !self.stretch.follows(inst, &batch.claims, start) {
            return Err(StepError::Shape("executions do not follow the preceding claims"));
        }
        if batch.statement().pre_root != self.first {
            return Err(StepError::Shape("executions of another state than the batch begins with"));
        }
        self.append_unchecked(keys, heap, names)
    }

    pub(super) fn append_unchecked(&self, keys: &Keys, heap: &mut Vec<u64>, names: [u64; 2]) -> Result<Root, StepError> {
        let index = self.engine.index();
        let descriptor = keys.get(index).ok_or(StepError::Shape("missing execution descriptor"))?;
        let base = descriptor.append_main_block(heap, &self.proof.streams()?)?;
        Ok([base, index as u64, names[0], names[1]])
    }
}

/// Slot six is sufficient. A second *joined* descriptor may be added
/// independently, which gives the tree a different digest.
pub fn with_execution(keys: Keys, sparse: Descriptor, batched: Option<Descriptor>) -> Result<Keys, StepError> {
    keys.with_execution_descriptors(sparse, batched)
}

pub fn supports(keys: &Keys, engine: Engine) -> bool {
    keys.get(engine.index()).is_some()
}

/// The directories of the optional joined children: the sparse one, and the batched one that needs it.
pub(super) const JOINED: [&str; 2] = ["sbpf-evidence", "trjitt-evidence"];

/// The registry is deployment data. Loading the optional joined children
/// changes Keys::digest, which both the node and the emitted book must pin.
pub(super) fn read_execution(dir: &std::path::Path, keys: Keys) -> Result<Keys, String> {
    let read = |name: &str| -> Result<Option<Descriptor>, String> {
        let path = dir.join(name).join("verifier.desc");
        if !path.try_exists().map_err(|e| format!("{}: {e}", path.display()))? {
            return Ok(None);
        }
        super::closing::descriptor(dir, name).map(Some)
    };
    match (read(JOINED[0])?, read(JOINED[1])?) {
        (None, None) => Ok(keys),
        (None, Some(_)) => Err("a batched execution key needs the sparse fallback".into()),
        (Some(sparse), optional) => with_execution(keys, sparse, optional).map_err(|e| format!("{e:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn claim(tag: u64) -> Claim {
        Claim::Evidence {
            tx: [tag; 4],
            slot: 7,
            fee: 5_000,
            items: vec![],
        }
    }

    #[test]
    fn binds_the_exact_prefix_order_count_and_instance() {
        let inst = [9; 4];
        let pair = [claim(7), claim(3)];
        let before = h(ZERO, [1; 4]);
        let stretch = Stretch::for_claims(inst, before, &pair).unwrap();
        let mut all = [[1; 4], pair[0].digest(&inst).unwrap(), pair[1].digest(&inst).unwrap(), [0; 4]];
        assert!(stretch.follows(&inst, &all, 1));
        assert!(!stretch.follows(&inst, &all, 0));
        assert!(!stretch.follows(&inst, &all[..2], 1));
        assert!(!stretch.follows(&ZERO, &all, 1));
        all.swap(1, 2);
        assert!(!stretch.follows(&inst, &all, 1));
        all.swap(1, 2);
        all[0][0] ^= 1;
        assert!(!stretch.follows(&inst, &all, 1));
    }

    #[test]
    fn one_to_sixty_four_evidence_claims_or_one_failed_call() {
        let evidence = vec![claim(1); MAX_TRANSACTIONS + 1];
        for n in [0, 1, MAX_TRANSACTIONS, MAX_TRANSACTIONS + 1] {
            assert_eq!(Stretch::for_claims(ZERO, ZERO, &evidence[..n]).is_ok(), (1..=64).contains(&n));
        }
        let stuck = Claim::Stuck { root: ZERO, to: ZERO, what: ZERO, lamports: 7, kind: dsig_solana_wire::ledger_run::CALL };
        assert!(Stretch::for_claims(ZERO, ZERO, std::slice::from_ref(&stuck)).is_ok());
        assert!(Stretch::for_claims(ZERO, ZERO, &[claim(1), stuck]).is_err());
        let account = Claim::Stuck { root: ZERO, to: ZERO, what: ZERO, lamports: 7, kind: dsig_solana_wire::ledger_run::ACCOUNT };
        assert!(Stretch::for_claims(ZERO, ZERO, &[account]).is_err());
        let floor = Claim::Floor { floor: ZERO, vk: ZERO };
        assert!(Stretch::for_claims(ZERO, ZERO, &[claim(1), floor]).is_err());
    }
}

#[test]
fn recursive_room_carries_ordered_program_writes() {
    use super::{Batch, Ledger, Transaction, fold};
    use crate::sem_vm::SemTileCounts;
    use crate::solana_squared::Account;
    let payer = [15, 0, 0, 0];
    let mut b = Batch::new([9; 4], &Ledger::default());
    let tx = Transaction {
        salt: [1, 2, 3, 4],
        writes: vec![(
            payer,
            Account::Svm {
                lamports: 1,
                token: None,
                data: [0; 50],
            },
        )],
        ..Default::default()
    };
    b.call(payer, 1, payer, &tx).unwrap();
    let counts = SemTileCounts::of(&b.run().unwrap());
    assert!(counts.fits(&fold::room("open").unwrap().counts().unwrap()));
}
