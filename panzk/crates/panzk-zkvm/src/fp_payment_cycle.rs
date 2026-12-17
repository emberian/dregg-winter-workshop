//! A separate Lair journal for a fixed payment checkpoint and its continuation
//! by the general recursive cycle running the Lean-emitted payment program.
//! The receiver prepares the request as blocks arrive. Deciding its tip
//! requires one proof and no previous calls, child receipts or execution trace.
use super::*;
use crate::sem_vm::HashSpongeKind;
use crate::word_ivc::cycle::PAYMENT_WPRG;
use dsig_sheetpan::transition::join::prefix::{Program, Start};

/// `[payer, recipient, accumulated unit fees]`.
pub type Balances = [u64; 3];
/// Four `[first, second]` pairs. A zero second amount is a single transfer.
pub type Ops = [u64; 8];

const BLOCK: u32 = 4;
const HASH: HashSpongeKind = HashSpongeKind::TurboShake12;
/// Two seals, 87 draws and a fixed [6,3,3] opening schedule. The receipt
/// carries all three anchor outputs, the tip included.
pub const PAYMENT_FRAME_BYTES: usize = 334_696;
const TAG: &[u8; 8] = b"SCYC\0\0\0\0";

/// The registered payment program. Its rows are the emitted bytes of
/// `PanZk.Zkvm.CyclePayment.paymentStep`.
pub fn payment_program() -> Program {
    Program::from_lean_wprg(PAYMENT_WPRG).expect("the pinned payment program loads")
}

fn root([payer, paid, fees]: Balances) -> Root {
    HASH.hash64([0x4452475041590001, payer, paid, fees, 17, 19, 23, 29])
}

#[derive(Clone, Copy)]
pub(super) struct Origin {
    from: Frontier,
    middle: Root,
    end: Frontier,
    balances: Balances,
    base_calls: u32,
}

impl Origin {
    pub(super) fn bind(self, out: &mut Vec<u8>) {
        out.push(5);
        out.extend(TAG);
        out.extend(self.base_calls.to_le_bytes());
        for words in [self.from.commitment(), self.middle, self.end.commitment()] {
            out.extend(words.into_iter().flat_map(u64::to_le_bytes));
        }
    }

    pub(super) fn check_count(self, calls: u32) -> Result<(), DagPcdError> {
        if calls < self.base_calls || (calls - self.base_calls) % BLOCK != 0 {
            return Err(StatementMismatch("misaligned payment checkpoint"));
        }
        Ok(())
    }
}

/// Receiver-selected operations and expected result, accumulated in order.
/// This is a request, never authority to advance a journal on its own.
#[derive(Clone)]
pub struct PaymentRequest {
    from: [u8; 32],
    blocks: u32,
    balances: Balances,
    history: Root,
}

impl PaymentRequest {
    /// Supply a proposed block result. Only the proof establishes legality,
    /// fees, conservation and continuity across all intermediate results.
    pub fn append(&mut self, ops: Ops, after: Balances) -> Result<(), DagPcdError> {
        let n = self
            .blocks
            .checked_add(1)
            .ok_or(StatementMismatch("payment count exhausted"))?;
        self.history = payment_program()
            .digest(self.history, &ops, &after)
            .map_err(|_| StatementMismatch("payment digest shape"))?;
        self.blocks = n;
        self.balances = after;
        Ok(())
    }

    pub fn to_bytes(&self) -> [u8; 92] {
        let mut bytes = [0; 92];
        bytes[..32].copy_from_slice(&self.from);
        bytes[32..36].copy_from_slice(&self.blocks.to_le_bytes());
        for (dst, word) in bytes[36..]
            .chunks_exact_mut(8)
            .zip(self.balances.into_iter().chain(self.history))
        {
            dst.copy_from_slice(&word.to_le_bytes());
        }
        bytes
    }

    pub fn pin(&self) -> [u8; 32] {
        let mut input = b"PanZK/cycle/payment-order/v1".to_vec();
        input.extend(self.to_bytes());
        digest(&input)
    }

    /// The expected pin must come from the receiver's order policy.
    pub fn restore(bytes: &[u8], expected: [u8; 32]) -> Result<Self, DagPcdError> {
        let b: &[u8; 92] = bytes
            .try_into()
            .map_err(|_| StatementMismatch("bad payment order size"))?;
        let word = |i: usize| u64::from_le_bytes(b[36 + 8 * i..44 + 8 * i].try_into().unwrap());
        let order = Self {
            from: b[..32].try_into().unwrap(),
            blocks: u32::from_le_bytes(b[32..36].try_into().unwrap()),
            balances: core::array::from_fn(word),
            history: core::array::from_fn(|i| word(i + 3)),
        };
        if order.pin() != expected {
            return Err(StatementMismatch("payment order pin mismatch"));
        }
        Ok(order)
    }
}

impl<'a> EndpointJournal<'a> {
    /// Enroll a distinct payment policy from a trusted projected cursor.
    /// The first cycle receipt must cover the next two SemVM blocks as well
    /// as the entire continuation. Ordinary SFQ1 admission stays separate.
    pub fn payment_cycle(
        &self,
        steps: &[(Invocation, Root); 8],
        balances: Balances,
    ) -> Result<Self, DagPcdError> {
        let Admission::Inductive(key, _, Some(SegmentProof::Projected)) = self.admission else {
            return Err(StatementMismatch("expected projected payment origin"));
        };
        let program = SemVmProgram::from_lean_book_bytes(include_bytes!(
            "../tests/sem_payment/payment.sembook"
        ))
        .map_err(|_| StatementMismatch("payment book"))?
        .with_hash_kind(HASH);
        if self.program.book_digest() != program.book_digest()
            || self.program.hash_kind() != HASH
            || key.relation().ports().lanes != BLOCK as usize
        {
            return Err(StatementMismatch("expected four-lane payment book"));
        }
        let (_, from) = self.frontiers()?;
        let mid = key
            .extend(from, &steps[..4])
            .map_err(|_| StatementMismatch("first payment seal"))?;
        let end = key
            .extend(mid, &steps[4..])
            .map_err(|_| StatementMismatch("second payment seal"))?;
        if end.root != root(balances) {
            return Err(StatementMismatch("payment balance root mismatch"));
        }
        let base_calls = self
            .head()
            .map_or(0, StatementHead::count)
            .checked_add(8)
            .ok_or(StatementMismatch("payment journal exhausted"))?;
        let origin = Origin {
            from,
            middle: mid.commitment(),
            end,
            balances,
            base_calls,
        };
        Self::register(
            self.program,
            Admission::Payments(key, origin),
            self.pin(),
            from.root,
        )
    }

    /// On continuation, supply the current balances by preimage of the
    /// trusted checkpoint root. This needs no prior operations or proofs.
    pub fn payment_request(&self, current: Balances) -> Result<PaymentRequest, DagPcdError> {
        let Admission::Payments(_, origin) = self.admission else {
            return Err(StatementMismatch("payment registration required"));
        };
        let (blocks, history) = if let Some(h) = self.head() {
            origin.check_count(h.count())?;
            if self.state() != root(current) {
                return Err(StatementMismatch("wrong starting balances"));
            }
            ((h.count() - origin.base_calls) / BLOCK, h.digest())
        } else {
            if current != origin.balances {
                return Err(StatementMismatch("wrong payment origin"));
            }
            (0, [0; 4])
        };
        Ok(PaymentRequest {
            from: self.pin(),
            blocks,
            history,
            balances: current,
        })
    }

    /// The proof contains both verified seals, every payment block and its
    /// predecessor verification. The Base key fixes the first state to the
    /// origin balances. Enrollment checked natively that the anchored tip
    /// commits to those balances, so no hash of them is proved again.
    pub fn verify_payment_frame(
        &self,
        request: &PaymentRequest,
        frame: &[u8],
    ) -> Result<CheckedSuffix, DagPcdError> {
        let Admission::Payments(key, origin) = self.admission else {
            return Err(StatementMismatch("payment registration required"));
        };
        let calls = request
            .blocks
            .checked_mul(BLOCK)
            .and_then(|n| origin.base_calls.checked_add(n))
            .ok_or(StatementMismatch("payment journal exhausted"))?;
        if request.from != self.pin() || self.head().is_some_and(|h| calls <= h.count()) {
            return Err(StatementMismatch("stale or empty payment suffix"));
        }
        let proof = Self::unframe_payment(frame)?;
        let graph = key
            .segment_join(origin.from, [4, 4], FoldProfile::ThreeStage)
            .map_err(|_| StatementMismatch("payment segments"))?;
        let tip = origin.end.commitment();
        let accepted = graph
            .register_cycle(payment_program(), Start::Constant(origin.balances.to_vec()))
            .and_then(|cycle| cycle.verify([request.blocks.into(), 0, 0, 0, 0], proof))
            .map_err(|_| StatementMismatch("invalid recursive payment receipt"))?;
        if accepted.outputs != [origin.middle, tip]
            || accepted.state != request.balances
            || accepted.digest != request.history
        {
            return Err(StatementMismatch("payment request mismatch"));
        }
        Ok(self.checked_extension(
            Frontier {
                root: root(request.balances),
                history: request.history,
            },
            calls,
        ))
    }

    pub fn frame_payment(proof: &[u8]) -> Result<Vec<u8>, DagPcdError> {
        if !(16..=PAYMENT_FRAME_BYTES - 8).contains(&proof.len()) || !proof.starts_with(TAG) {
            return Err(StatementMismatch("unexpected payment receipt"));
        }
        let mut frame = vec![0; PAYMENT_FRAME_BYTES];
        frame[..8].copy_from_slice(&(proof.len() as u64).to_le_bytes());
        frame[8..8 + proof.len()].copy_from_slice(proof);
        Ok(frame)
    }

    pub fn unframe_payment(frame: &[u8]) -> Result<&[u8], DagPcdError> {
        let bad = || StatementMismatch("invalid payment frame");
        if frame.len() != PAYMENT_FRAME_BYTES {
            return Err(bad());
        }
        let n = usize::try_from(u64::from_le_bytes(frame[..8].try_into().unwrap()))
            .map_err(|_| bad())?;
        if !(16..=PAYMENT_FRAME_BYTES - 8).contains(&n)
            || frame[8 + n..].iter().any(|&v| v != 0)
            || !frame[8..].starts_with(TAG)
        {
            return Err(bad());
        }
        Ok(&frame[8..8 + n])
    }
}
