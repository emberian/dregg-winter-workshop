//! Application projection for a registered book that settles H(before || after).
//! The caller owns the invocation and the meaning of its endpoints. In particular,
//! SemVM's public revert fallback alone says nothing about the starting heap.
use super::*;
use crate::word_ivc::sem::{EndpointIvc, Frontier, Invocation};
use DagPcdError::StatementMismatch;

pub use dsig_sheetpan::transition::join::prefix::FoldProfile;
#[path = "fp_payment_cycle.rs"]
mod payment_cycle;
pub use payment_cycle::{payment_program, Balances, Ops, PaymentRequest, PAYMENT_FRAME_BYTES};

type Root = [u64; 4];

/// Receiver-selected operation. Never take these fields from a prover's
/// description of what the application supposedly requested.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EndpointCall {
    pub entry_region: u64,
    pub arg0: u64,
    pub arg1: u64,
    pub fuel_limit: u64,
    pub ret0: u64,
    pub fuel_out: u64,
}

impl EndpointCall {
    pub fn statement(self, program: &SemVmProgram, before: Root, after: Root) -> SemVmStatement {
        let [a, b, c, d] = before;
        let [e, f, g, h] = after;
        SemVmStatement {
            entry_region: self.entry_region,
            arg0: self.arg0,
            arg1: self.arg1,
            fuel_limit: self.fuel_limit,
            pre_root: before,
            ret0: self.ret0,
            fuel_out: self.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: program.hash_kind().hash64([a, b, c, d, e, f, g, h]),
            args: Vec::new(),
            outs: Vec::new(),
        }
    }
}

/// The only data supplied by the prover are the proposed next state and proof.
/// The operation comes from local policy.
pub struct EndpointStep<'a> {
    pub call: EndpointCall,
    pub after: Root,
    pub proof: &'a SemVmZkProof,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Position {
    state: Root,
    head: Option<StatementHead>,
}

impl Position {
    fn encode(self) -> [u8; 68] {
        let mut bytes = [0; 68];
        if let Some(h) = self.head {
            bytes[..36].copy_from_slice(&h.to_bytes());
        }
        for (word, x) in bytes[36..].chunks_exact_mut(8).zip(self.state) {
            word.copy_from_slice(&x.to_le_bytes());
        }
        bytes
    }
}

fn digest(data: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    turboshake256(data, DOMAIN_SEM_STATEMENT, &mut out);
    out
}

/// Per-execution native admission or a budget covering a recursive cone.
/// They have distinct registrations even when the leaf profiles coincide.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum JournalPolicy {
    Native(BinZkProfile),
    /// Native admission with the same parameters as the hiding control.
    /// Recursive evidence requires an inductive or segmented registration.
    BudgetedLeaf(DagPcdSecurityBudget),
}

impl Default for JournalPolicy {
    fn default() -> Self {
        Self::Native(BinZkProfile::Everyday80)
    }
}

impl JournalPolicy {
    pub fn profile(self) -> Result<BinZkProfile, DagPcdError> {
        match self {
            Self::Native(profile) => Ok(profile),
            Self::BudgetedLeaf(budget) => budget.node_zk_profile(),
        }
    }

    fn check_count(self, count: u32) -> Result<(), DagPcdError> {
        if let Self::BudgetedLeaf(budget) = self {
            check_steps(count.into(), budget)?;
        }
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum SegmentProof {
    Folded(FoldProfile),
    Projected,
}

#[derive(Clone, Copy)]
enum Admission<'a> {
    Leaf(JournalPolicy),
    Inductive(&'a EndpointIvc<'a>, Root, Option<SegmentProof>),
    Payments(&'a EndpointIvc<'a>, payment_cycle::Origin),
}

/// Receiver-owned registration and current state. One registration per
/// application domain, genesis state, effective program and proof budget.
/// A domain should identify the authority, instance and interpretation.
pub struct EndpointJournal<'a> {
    program: &'a SemVmProgram,
    admission: Admission<'a>,
    registration: [u8; 32],
    position: Position,
}

/// A verified nonempty suffix, detached from the receiver so expensive
/// proof checks may run before taking an exclusive commit lock.
#[derive(Debug)]
pub struct CheckedSuffix {
    from: [u8; 32],
    to: Position,
    pin: [u8; 32],
}

impl CheckedSuffix {
    pub fn previous_pin(&self) -> [u8; 32] {
        self.from
    }
    pub fn next_pin(&self) -> [u8; 32] {
        self.pin
    }
    pub fn head(&self) -> StatementHead {
        self.to.head.expect("nonempty suffix")
    }
    pub fn state(&self) -> Root {
        self.to.state
    }
}

impl<'a> EndpointJournal<'a> {
    pub fn new(
        program: &'a SemVmProgram,
        policy: JournalPolicy,
        domain: [u8; 32],
        genesis: Root,
    ) -> Result<Self, DagPcdError> {
        policy.check_count(1)?;
        Self::register(program, Admission::Leaf(policy), domain, genesis)
    }

    /// Opt into transparent recursive verification for the registered
    /// program. Only a full recursive receipt can advance this journal.
    pub fn inductive(
        key: &'a EndpointIvc<'a>,
        domain: [u8; 32],
        genesis: Root,
    ) -> Result<Self, DagPcdError> {
        Self::register(
            key.program(),
            Admission::Inductive(key, genesis, None),
            domain,
            genesis,
        )
    }

    /// Enroll a transparent journal that accepts both full histories
    /// and two-segment SFR2 suffixes under this exact profile. Its
    /// genesis history, checkpoint pins and Lair kernel are distinct.
    pub fn segmented(
        key: &'a EndpointIvc<'a>,
        domain: [u8; 32],
        genesis: Root,
        profile: FoldProfile,
    ) -> Result<Self, DagPcdError> {
        Self::register(
            key.program(),
            Admission::Inductive(key, genesis, Some(SegmentProof::Folded(profile))),
            domain,
            genesis,
        )
    }

    /// Full histories or SFQ1 suffixes only. The receiver chooses the
    /// projected matrix query at enrollment. There is no packet fallback.
    pub fn projected(
        key: &'a EndpointIvc<'a>,
        domain: [u8; 32],
        genesis: Root,
    ) -> Result<Self, DagPcdError> {
        Self::register(
            key.program(),
            Admission::Inductive(key, genesis, Some(SegmentProof::Projected)),
            domain,
            genesis,
        )
    }

    fn register(
        program: &'a SemVmProgram,
        admission: Admission<'a>,
        domain: [u8; 32],
        genesis: Root,
    ) -> Result<Self, DagPcdError> {
        let position = Position {
            state: genesis,
            head: None,
        };
        let mut key = b"PanZK/endpoint/registration/v1".to_vec();
        key.extend(domain);
        key.extend(position.encode());
        match admission {
            Admission::Payments(_, origin) => origin.bind(&mut key),
            Admission::Inductive(relation, _, profile) => {
                if let Some(SegmentProof::Folded(profile)) = profile {
                    key.push(3);
                    key.extend(b"SFR2");
                    key.push(match profile {
                        FoldProfile::Standard => 0,
                        FoldProfile::Compact => 1,
                        FoldProfile::ThreeStage => 2,
                    });
                } else if let Some(SegmentProof::Projected) = profile {
                    key.push(4);
                    key.extend(b"SFQ1");
                } else {
                    key.push(2);
                }
                key.extend(relation.relation().key_digest());
            }
            Admission::Leaf(JournalPolicy::Native(profile)) => {
                key.push(0);
                key.push(profile.id());
            }
            Admission::Leaf(JournalPolicy::BudgetedLeaf(budget)) => {
                key.push(1);
                key.extend(encode_budget_word(budget)?.0.to_le_bytes());
            }
        }
        key.extend(program.book_digest());
        key.push(program.hash_kind().domain_byte());
        key.extend((program.hash_kind().rounds() as u64).to_le_bytes());
        program.write_channel_words(&mut key);
        Ok(Self {
            program,
            admission,
            registration: digest(&key),
            position,
        })
    }

    pub fn registration(&self) -> [u8; 32] {
        self.registration
    }
    pub fn state(&self) -> Root {
        self.position.state
    }
    pub fn head(&self) -> Option<StatementHead> {
        self.position.head
    }
    pub fn checkpoint(&self) -> [u8; 68] {
        self.position.encode()
    }
    pub fn pin(&self) -> [u8; 32] {
        self.pin_at(self.position)
    }

    fn pin_at(&self, position: Position) -> [u8; 32] {
        let mut bytes = b"PanZK/endpoint/checkpoint/v1".to_vec();
        bytes.extend(self.registration);
        bytes.extend(position.encode());
        digest(&bytes)
    }

    /// Resume a fresh registration against a separately retained current pin.
    /// The pin is the trust input. Do not load it from the same untrusted file.
    pub fn resume(mut self, image: &[u8], current: [u8; 32]) -> Result<Self, DagPcdError> {
        if self.head().is_some() || image.len() != 68 {
            return Err(StatementMismatch(
                "expected a fresh registration and 68-byte checkpoint",
            ));
        }
        if image[..36] != [0; 36] {
            let h = StatementHead::from_bytes(&image[..36])
                .ok_or(StatementMismatch("invalid journal head"))?;
            match self.admission {
                Admission::Payments(_, origin) => origin.check_count(h.count())?,
                Admission::Leaf(policy) => policy.check_count(h.count())?,
                Admission::Inductive(key, _, _) => {
                    if h.count() as usize % key.relation().ports().lanes != 0 {
                        return Err(StatementMismatch("checkpoint splits an inductive block"));
                    }
                }
            }
            let state = core::array::from_fn(|i| {
                u64::from_le_bytes(image[36 + i * 8..44 + i * 8].try_into().unwrap())
            });
            self.position = Position {
                state,
                head: Some(h),
            };
        }
        if self.checkpoint().as_slice() != image || self.pin() != current {
            return Err(StatementMismatch(
                "journal checkpoint differs from trusted pin",
            ));
        }
        Ok(self)
    }

    /// Verify every new leaf against the reconstructed statement, with no
    /// read of previous leaves. This path is unavailable for inductive
    /// journals, which require verify_extension on the final frame.
    pub fn verify_suffix(&self, steps: &[EndpointStep<'_>]) -> Result<CheckedSuffix, DagPcdError> {
        if steps.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let len = u32::try_from(steps.len()).map_err(|_| StatementMismatch("suffix too long"))?;
        let end = self
            .head()
            .map_or(0, StatementHead::count)
            .checked_add(len)
            .ok_or(StatementMismatch("journal count exhausted"))?;
        let Admission::Leaf(policy) = self.admission else {
            return Err(StatementMismatch("recursive proof required"));
        };
        policy.check_count(end)?;
        let profile = policy.profile()?;
        let mut to = self.position;
        for step in steps {
            let stmt = step.call.statement(self.program, to.state, step.after);
            let head =
                StatementHead::extend(to.head, self.program, &stmt, &step.proof.trace_shape)?;
            self.program.verify(&stmt, step.proof, &SemHidingPolicy::new(profile))?;
            to = Position {
                state: step.after,
                head: Some(head),
            };
        }
        Ok(CheckedSuffix {
            from: self.pin(),
            to,
            pin: self.pin_at(to),
        })
    }

    /// Genesis history binds the domain, program, registration and starting
    /// root. A resumed prover needs only this cursor and the current frame.
    pub fn frontiers(&self) -> Result<(Frontier, Frontier), DagPcdError> {
        let Admission::Inductive(_, root, _) = self.admission else {
            return Err(StatementMismatch("expected inductive journal"));
        };
        let history = core::array::from_fn(|i| {
            u64::from_le_bytes(self.registration[8 * i..8 * i + 8].try_into().unwrap())
        });
        let genesis = Frontier { root, history };
        let current = Frontier {
            root: self.state(),
            history: self.head().map_or(history, StatementHead::digest),
        };
        Ok((genesis, current))
    }

    /// The only cryptographic decision is on the latest recursive proof.
    /// Fold just the new calls and proposed roots into the trusted old
    /// frontier. The key also enforces the exact number of applications.
    pub fn verify_extension(
        &self,
        steps: &[(Invocation, Root)],
        proof: &[u8],
    ) -> Result<CheckedSuffix, DagPcdError> {
        let Admission::Inductive(key, _, _) = self.admission else {
            return Err(StatementMismatch("expected inductive journal"));
        };
        if steps.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let n = u32::try_from(steps.len()).map_err(|_| StatementMismatch("suffix too long"))?;
        let count = self
            .head()
            .map_or(0, StatementHead::count)
            .checked_add(n)
            .ok_or(StatementMismatch("journal count exhausted"))?;
        let (genesis, current) = self.frontiers()?;
        let end = key
            .extend(current, steps)
            .map_err(|_| StatementMismatch("invalid operation"))?;
        key.verify(genesis, count.into(), end, proof)
            .map_err(|_| StatementMismatch("invalid recursive extension"))?;
        Ok(self.checked_extension(end, count))
    }

    /// Verify a locally selected pair of consecutive segments rooted at
    /// the current pin. Caller policy fixes the split, requests and proof
    /// profile. No old receipt, native child verdict or prover metadata
    /// is part of admission. This evidence advances only this journal.
    pub fn verify_folded_extension(
        &self,
        steps: &[(Invocation, Root)],
        split: usize,
        receipt: &[u8],
    ) -> Result<CheckedSuffix, DagPcdError> {
        let Admission::Inductive(key, _, Some(profile)) = self.admission else {
            return Err(StatementMismatch("expected segmented journal"));
        };
        let n = u32::try_from(steps.len()).map_err(|_| StatementMismatch("suffix too long"))?;
        if split == 0 || split >= steps.len() {
            return Err(StatementMismatch("invalid segment split"));
        }
        let count = self
            .head()
            .map_or(0, StatementHead::count)
            .checked_add(n)
            .ok_or(StatementMismatch("journal count exhausted"))?;
        let (_, current) = self.frontiers()?;
        let (a, b) = steps.split_at(split);
        let source_profile = match profile {
            SegmentProof::Folded(p) => p,
            SegmentProof::Projected => FoldProfile::ThreeStage,
        };
        let graph = key
            .segment_join(current, [a.len() as u64, b.len() as u64], source_profile)
            .map_err(|_| StatementMismatch("invalid journal segments"))?;
        let mid = key
            .extend(current, a)
            .map_err(|_| StatementMismatch("invalid first segment"))?;
        let end = key
            .extend(mid, b)
            .map_err(|_| StatementMismatch("invalid second segment"))?;
        let outputs = [mid.commitment(), end.commitment()];
        match profile {
            SegmentProof::Folded(_) => graph
                .register_folded()
                .and_then(|k| k.verify_outputs(&outputs, receipt)),
            SegmentProof::Projected => graph
                .register_projected()
                .and_then(|k| k.verify_outputs(&outputs, receipt)),
        }
        .map_err(|_| StatementMismatch("invalid folded extension"))?;
        Ok(self.checked_extension(end, count))
    }

    fn checked_extension(&self, end: Frontier, count: u32) -> CheckedSuffix {
        let to = Position {
            state: end.root,
            head: Some(StatementHead {
                count,
                digest: end.history,
            }),
        };
        CheckedSuffix {
            from: self.pin(),
            to,
            pin: self.pin_at(to),
        }
    }

    /// Advance a verifier with no external effects.
    pub fn advance(&mut self, suffix: &CheckedSuffix) -> Result<(), DagPcdError> {
        self.commit_with(suffix, || Ok(()))
    }

    /// Commit only after the external effect succeeds. The exclusive borrow
    /// covers the final comparison and effect. No fallible work follows it.
    pub(crate) fn commit_with<T, E: From<DagPcdError>>(
        &mut self,
        suffix: &CheckedSuffix,
        effect: impl FnOnce() -> Result<T, E>,
    ) -> Result<T, E> {
        if self.pin() != suffix.from {
            return Err(StatementMismatch("stale journal predecessor").into());
        }
        let result = effect()?;
        self.position = suffix.to;
        Ok(result)
    }

    #[cfg(all(test, feature = "full"))]
    pub(crate) fn compare_parent(
        &self,
        suffix: &CheckedSuffix,
        bytes: &[u8],
    ) -> Result<(), DagPcdError> {
        if self.pin() != suffix.from
            || fixed_point_semvm_verifier_program()?.name() != "fixed_point_statement_journal"
        {
            return Err(StatementMismatch(
                "wrong predecessor or journal registration",
            ));
        }
        let Admission::Leaf(JournalPolicy::BudgetedLeaf(budget)) = self.admission else {
            return Err(StatementMismatch("native journal"));
        };
        let h = suffix.head();
        FixedPointVerifier::new(self.program)?.verify_chain_receipt(
            bytes,
            budget,
            h.count().into(),
            [0; 4],
            h.digest(),
        )?;
        Ok(())
    }
}
