//! Keep an authenticated PayWord receipt in the private D12 ledger.
//!
//! The caller still authenticates the award, payment and signer, verifies the
//! PayWord proof and calls settle_payword. The payout and cash-out APIs
//! check effects and durable checkpoint capacity. Circulation also verifies
//! its D12 spend proof here. A ticket buys space for one cash-out or the
//! equivalent leaves and markers for a private spend. It confers no authority
//! to spend a note and reserves neither funds, inclusion nor refund capacity.
use super::super::ChainDomain;
use super::{ChainShieldedPool, LocalMarket, Pin};
use dreggference_wire::{
    mldsa44::mldsa44_verify,
    pool5::{pool5_spend_binding, pool5_spend_d12_vk, Pool5SpendPublic},
    pool5_discovery::{v3_envelope, TREE_POOL5_L1},
    pool5_joinsplit::pool5_joinsplit_memo_hash,
    receipt::sha256,
};
use dsig_solana_wire::{
    pcs::SolanaSecurityTier,
    prover::{verify_solana_slab_host_min_tier, ProvedSlab},
};

const ZERO: Pin = [0; 32];
pub const RETAIN_CONTEXT: &[u8] = b"market/retain-intent/v1";
pub const RESERVED_EXIT_CONTEXT: &[u8] = b"market/reserved-exit/v1";
pub const CIRCULATION_CONTEXT: &[u8] = b"market/circulation/v1";

/// Private terms reconstructed independently by host and operator.
/// The host obtains ticks and due from its authenticated grant and voucher.
/// The operator must open the exact proceeds before signing. Neither the
/// checkpoint nor an opaque commitment reveals the earned amount.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RetainTerms {
    pub base: Pin,
    /// Funded channel note commitment at index, not a ledger pin.
    pub funding: Pin,
    pub index: u32,
    pub reservation: Pin,
    pub channel: Pin,
    pub asset: Pin,
    pub reserved: u64,
    pub due: u64,
    pub ticks: u32,
}

/// Wallet and host agree on ordered outputs and authenticated delivery
/// bytes. The predecessor pin fixes the starting memo position, which may
/// differ from the first new leaf position.
pub fn retain_effect(
    t: RetainTerms,
    scope: Pin,
    first: u32,
    root: Pin,
    outputs: &[Pin],
    frames: &[Vec<u8>],
) -> Result<Pin, String> {
    let n = 1 + usize::from(t.due < t.reserved);
    if t.due == 0
        || t.due > t.reserved
        || t.ticks == 0
        || t.channel == ZERO
        || t.index >= first
        || t.funding == ZERO
        || outputs.len() != n
        || frames.len() != n
        || outputs.contains(&ZERO)
    {
        return Err("invalid retained payment terms or outputs".into());
    }
    if n == 2
        && (v3_envelope(&frames[0], TREE_POOL5_L1, 0).is_none()
            || v3_envelope(&frames[1], TREE_POOL5_L1, 1).is_none())
    {
        return Err("invalid retained pair framing".into());
    }
    if n == 1
        && (frames[0].len() != super::super::NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES
            || super::super::NoteDiscoveryEnvelope::decode(&frames[0]).is_err())
    {
        return Err("invalid retained single framing".into());
    }
    let memo = pool5_joinsplit_memo_hash(&frames.iter().map(Vec::as_slice).collect::<Vec<_>>());
    Ok(sha256(&[
        b"DREGGFI/RETAIN-EFFECT/v1",
        &scope,
        &t.base,
        &t.funding,
        &t.index.to_le_bytes(),
        &t.reservation,
        &t.channel,
        &t.asset,
        &t.ticks.to_le_bytes(),
        &t.reserved.to_le_bytes(),
        &t.due.to_le_bytes(),
        &first.to_le_bytes(),
        &[n as u8],
        &outputs[0],
        outputs.get(1).unwrap_or(&ZERO),
        &root,
        &memo,
    ]))
}

fn ticket(effect: Pin, pk: &[u8]) -> Pin {
    sha256(&[b"DREGGFI/EXIT-TICKET/v1", &effect, pk])
}

/// Only the approving operator may release its capacity, and only together
/// with this exact independently verified spend on the selected head.
pub fn reserved_exit_digest(base: Pin, channel: Pin, effect: Pin, stmt: &Pool5SpendPublic) -> Pin {
    sha256(&[
        b"DREGGFI/RESERVED-EXIT/v1",
        &base,
        &channel,
        &effect,
        &stmt.statements_root(),
    ])
}

/// Two ordered, encrypted output deliveries and no public recipient.
/// The third output is padding under the wallet's signed policy.
pub fn circulation_binding(chain: ChainDomain, frames: &[Vec<u8>]) -> Result<Pin, String> {
    let ChainDomain::Solana {
        program_id,
        pool_id,
        ..
    } = chain
    else {
        return Err("circulation requires a Solana pool".into());
    };
    let [payment, change] = frames else {
        return Err("expected payment and change deliveries".into());
    };
    if v3_envelope(payment, TREE_POOL5_L1, 0).is_none()
        || v3_envelope(change, TREE_POOL5_L1, 1).is_none()
    {
        return Err("invalid circulation delivery order or framing".into());
    }
    let memo = pool5_joinsplit_memo_hash(&[payment, change]);
    Ok(pool5_spend_binding(
        &program_id,
        &pool_id,
        &ZERO,
        &ZERO,
        0,
        &memo,
    ))
}

/// Keep ordinary payments distinct in the proof itself. Stripping a retained
/// payment's signed ticket release must not make it an ordinary payment.
pub fn private_payment_binding(chain: ChainDomain, frames: &[Vec<u8>]) -> Result<Pin, String> {
    Ok(sha256(&[
        b"DREGGFI/PRIVATE-PAYMENT/v1",
        &circulation_binding(chain, frames)?,
    ]))
}

/// Sign only after matching nf0 to the opened retained note, checking the
/// destination, amount and change, and computing the binding over both frames.
pub fn circulation_digest(base: Pin, channel: Pin, effect: Pin, stmt: &Pool5SpendPublic) -> Pin {
    sha256(&[
        b"DREGGFI/CIRCULATION/v1",
        &base,
        &channel,
        &effect,
        &stmt.statements_root(),
    ])
}

/// This authorization releases capacity. Both paths require a spend proof.
#[derive(Clone, Copy)]
struct TicketRelease<'a> {
    channel: Pin,
    effect: Pin,
    pk: &'a [u8],
    sig: &'a [u8],
}

impl ChainShieldedPool {
    /// Construct a candidate only. The host must verify its spend proof before
    /// committing, or match the entire candidate to an already accepted pin.
    fn circulation_candidate(
        &self,
        base: Pin,
        stmt: &Pool5SpendPublic,
        frames: &[Vec<u8>],
        release: Option<TicketRelease<'_>>,
    ) -> Result<Self, String> {
        if stmt.pub_out != 0
            || stmt.pub_asset != ZERO
            || stmt.pool_root != self.current_root()
            || stmt.pool_scope != self.pool_scope()
        {
            return Err("circulation terms refused".into());
        }
        let mut next = self.clone();
        if let Some(TicketRelease {
            channel,
            effect,
            pk,
            sig,
        }) = release
        {
            if stmt.binding != circulation_binding(self.chain(), frames)?
                || self.retained_exits.get(&channel) != Some(&ticket(effect, pk))
                || !mldsa44_verify(
                    pk,
                    &circulation_digest(base, channel, effect, stmt),
                    CIRCULATION_CONTEXT,
                    sig,
                )
            {
                return Err("circulation ticket approval refused".into());
            }
            next.retained_exits.remove(&channel);
        } else if stmt.binding != private_payment_binding(self.chain(), frames)? {
            return Err("ordinary payment binding refused".into());
        }
        next.apply_spend_transition(stmt)
            .map_err(|_| "circulation spend refused")?;
        next.published_memos.extend_from_slice(frames);
        Ok(next)
    }

    /// Check the exact transition against the accepted predecessor. Reapply
    /// the deterministic append to check untouched balances, markers, memo
    /// placement, refund lookup, root rings and every existing reservation.
    /// No private note openings are required for this comparison.
    fn retained_delta(
        &self,
        prior: &Self,
        channel: Pin,
        refund: bool,
        require_ticket: bool,
    ) -> Result<(u32, usize), String> {
        let first = prior.tree.len();
        let start = prior.published_memos.len();
        let n = 1 + usize::from(refund);
        if self.tree.len() != first + n as u32
            || self.published_memos.len() != start + n
            || prior.has_retained(channel)
            || prior.payword_refunds.contains_key(&channel)
        {
            return Err("not an isolated PayWord collection".into());
        }
        let mut expected = prior.clone();
        let cms = &self.leaf_commitments[first as usize..];
        let scope = prior.pool_scope();
        let root = prior.current_root();
        if refund {
            expected
                .apply_verified_outputs(scope, root, [channel], ZERO, 0, [cms[0], cms[1]])
                .map_err(|_| "invalid retained receipt and refund")?;
        } else {
            expected
                .apply_verified_outputs(scope, root, [channel], ZERO, 0, [cms[0]])
                .map_err(|_| "invalid retained receipt")?;
        }
        expected
            .payword_refunds
            .insert(channel, refund.then_some((first + 1, start + 1)));
        expected
            .published_memos
            .extend_from_slice(&self.published_memos[start..]);
        if let Some(&tag) = self.retained_exits.get(&channel) {
            expected.retained_exits.insert(channel, tag);
        } else if require_ticket {
            return Err("missing reserved exit".into());
        }
        if expected.export_ledger()? != self.export_ledger()? {
            return Err("unexpected retained effects".into());
        }
        Ok((first, start))
    }

    /// Compare an accepted retained claim to its predecessor. Returns the
    /// first receipt leaf and first envelope position, including when there
    /// is no refund. The buyer still authenticates its own refund opening.
    pub fn retained_claim_since(
        &self,
        prior: &Self,
        channel: Pin,
        refund: bool,
    ) -> Result<(u32, usize), String> {
        self.retained_delta(prior, channel, refund, true)
    }

    /// Works before publication as well as on a reopened terminal. Compare
    /// the result with the independently retained signed intent.
    pub fn retained_effect_since(&self, prior: &Self, t: RetainTerms) -> Result<Pin, String> {
        if prior.export_ledger()?.1 != t.base
            || prior.leaf_commitment(t.index.into()) != Some(t.funding)
            || prior.vault_balance(&t.asset) < t.reserved
        {
            return Err("wrong retained predecessor or funding".into());
        }
        let (first, start) = self.retained_delta(prior, t.channel, t.due < t.reserved, false)?;
        retain_effect(
            t,
            prior.pool_scope(),
            first,
            self.current_root(),
            &self.leaf_commitments[first as usize..],
            &self.published_memos[start..],
        )
    }
}

impl LocalMarket {
    /// Spend an ordinary private note against the current head. The proof
    /// authorizes the payment. No retained capacity can be used or released.
    pub fn commit_private_payment(
        &mut self,
        base: Pin,
        stmt: &Pool5SpendPublic,
        proof: &[u8],
        tier: SolanaSecurityTier,
        frames: &[Vec<u8>],
    ) -> Result<Pin, String> {
        self.commit_payment(base, stmt, proof, tier, frames, None)
    }

    /// Verify a private spend and atomically consume the operator's ticket.
    /// Supply the host's configured tier. The proof establishes spend authority
    /// and conservation. Only the signing wallet can link nf0 to this channel
    /// and check the private output policy. Both discovery slots are
    /// reserved by the retained ticket.
    #[allow(clippy::too_many_arguments)]
    pub fn commit_circulation(
        &mut self,
        base: Pin,
        channel: Pin,
        effect: Pin,
        stmt: &Pool5SpendPublic,
        proof: &[u8],
        tier: SolanaSecurityTier,
        frames: &[Vec<u8>],
        pk: &[u8],
        sig: &[u8],
    ) -> Result<Pin, String> {
        let release = TicketRelease {
            channel,
            effect,
            pk,
            sig,
        };
        self.commit_payment(base, stmt, proof, tier, frames, Some(release))
    }

    fn commit_payment(
        &mut self,
        base: Pin,
        stmt: &Pool5SpendPublic,
        proof: &[u8],
        tier: SolanaSecurityTier,
        frames: &[Vec<u8>],
        release: Option<TicketRelease<'_>>,
    ) -> Result<Pin, String> {
        if self.pin() != Some(base)
            || proof.is_empty()
            || proof.len() > 16 << 20
            || !matches!(
                tier,
                SolanaSecurityTier::Everyday80 | SolanaSecurityTier::Standard128
            )
        {
            return Err("wrong circulation head, proof size or tier".into());
        }
        let prior = self.pool().ok_or("missing funded pool")?;
        let next = prior.circulation_candidate(base, stmt, frames, release)?;
        let (vk, digest) = pool5_spend_d12_vk();
        let slab = ProvedSlab {
            proof_bytes: proof.to_vec(),
            vk_digest: *digest,
            statements_root: stmt.statements_root(),
            batch_count: 1,
            security_tier: tier.tag(),
        };
        verify_solana_slab_host_min_tier(vk, &slab, tier)
            .map_err(|_| "D12 circulation proof refused")?;
        if release.is_some() {
            self.commit_ordered(next)
        } else {
            self.commit(next)
        }
    }

    /// Identify the exact accepted payment, including both deliveries and
    /// preservation of all tickets. Does not submit another spend.
    pub fn recover_private_payment(
        &self,
        base: Pin,
        stmt: &Pool5SpendPublic,
        frames: &[Vec<u8>],
    ) -> Result<Pin, String> {
        self.recover_payment(base, stmt, frames, None)
    }

    /// Resolve a lost reply against the accepted history, even after later
    /// appends. A matching marker alone does not establish this payment.
    #[allow(clippy::too_many_arguments)]
    pub fn recover_circulation(
        &self,
        base: Pin,
        channel: Pin,
        effect: Pin,
        stmt: &Pool5SpendPublic,
        frames: &[Vec<u8>],
        pk: &[u8],
        sig: &[u8],
    ) -> Result<Pin, String> {
        let release = TicketRelease {
            channel,
            effect,
            pk,
            sig,
        };
        self.recover_payment(base, stmt, frames, Some(release))
    }

    fn recover_payment(
        &self,
        base: Pin,
        stmt: &Pool5SpendPublic,
        frames: &[Vec<u8>],
        release: Option<TicketRelease<'_>>,
    ) -> Result<Pin, String> {
        let pin = self
            .first_spend(stmt.nf0)?
            .ok_or("unspent circulation input")?;
        if self.predecessor(pin)? != Some(base) {
            return Err("circulation predecessor differs".into());
        }
        let next = self
            .snapshot(base)?
            .circulation_candidate(base, stmt, frames, release)?;
        if next.export_ledger()?.1 != pin {
            return Err("accepted spend differs from requested payment".into());
        }
        Ok(pin)
    }

    /// Publish an already proof-verified candidate under the operator key
    /// independently authenticated by the caller. Adds the capacity ticket
    /// to the same atomic checkpoint. Return the *final* pin to the wallet.
    pub fn commit_retained(
        &mut self,
        mut candidate: ChainShieldedPool,
        t: RetainTerms,
        pk: &[u8],
        sig: &[u8],
    ) -> Result<Pin, String> {
        if self.pin() != Some(t.base) || candidate.has_retained(t.channel) {
            return Err("retained candidate requires a fresh head".into());
        }
        let prior = self.pool().ok_or("missing funded pool")?;
        prior.check_retain_room(t.due < t.reserved)?;
        let effect = candidate.retained_effect_since(prior, t)?;
        if !mldsa44_verify(pk, &effect, RETAIN_CONTEXT, sig) {
            return Err("retained claim signature refused".into());
        }
        candidate
            .retained_exits
            .insert(t.channel, ticket(effect, pk));
        self.commit_ordered(candidate)
    }

    /// Locate the original terminal after reply loss, including when a
    /// later spend has already redeemed the reserved capacity.
    pub fn recover_retained(&self, t: RetainTerms, pk: &[u8], sig: &[u8]) -> Result<Pin, String> {
        let pin = self
            .first_spend(t.channel)?
            .ok_or("no accepted channel decision")?;
        if self.predecessor(pin)? != Some(t.base) {
            return Err("retained predecessor differs".into());
        }
        let settled = self.snapshot(pin)?;
        let effect = settled.retained_effect_since(&self.snapshot(t.base)?, t)?;
        if settled.retained_exits.get(&t.channel) != Some(&ticket(effect, pk))
            || !mldsa44_verify(pk, &effect, RETAIN_CONTEXT, sig)
        {
            return Err("accepted claim differs from retained authorization".into());
        }
        Ok(pin)
    }

    /// Consume one capacity ticket with an already verified withdrawal.
    /// As with apply_spend_transition, the caller MUST verify the spend
    /// proof and intended public destination first. The fresh signature
    /// authorizes the use of reserved space, not the transfer of value.
    pub fn commit_verified_reserved_exit(
        &mut self,
        base: Pin,
        channel: Pin,
        effect: Pin,
        stmt: &Pool5SpendPublic,
        pk: &[u8],
        sig: &[u8],
    ) -> Result<Pin, String> {
        let prior = self.pool().ok_or("missing funded pool")?;
        if self.pin() != Some(base)
            || stmt.pub_out == 0
            || prior.retained_exits.get(&channel) != Some(&ticket(effect, pk))
            || !mldsa44_verify(
                pk,
                &reserved_exit_digest(base, channel, effect, stmt),
                RESERVED_EXIT_CONTEXT,
                sig,
            )
        {
            return Err("reserved exit authorization refused".into());
        }
        let mut next = prior.clone();
        next.apply_spend_transition(stmt)
            .map_err(|_| "reserved exit spend refused")?;
        next.retained_exits.remove(&channel);
        self.commit_ordered(next)
    }
}
