//! Direct invitation and private hold request. Fields are public to
//! recipients. Use private transport. No prompt, nonce, competing signature,
//! channel opening, controller secret, or wallet authority belongs here.
use super::*;

const TENDER: &[u8; 8] = b"DRGTND01";
const HOLD: &[u8; 8] = b"DRGHLD01";
const LEASE: usize = 2 * 32 + 4 + 2 * 8; // key, payee, ticks, price and finish
/// The hold's fields before its leases, with the longest bid.
const FIXED: usize = 8 + 1 + 1 + 1 + 3 * 32 + 8 + 2 + SignedServiceOffer::MAX_LEN;

/// A solicitation has bounded local verification and routing work. Reject
/// an oversized batch as a whole, before examining signatures or burning IDs.
pub const MAX_BIDDERS: usize = 256;
pub const MAX_BIDS: usize = 2 * MAX_BIDDERS;

fn take<const N: usize>(input: &mut &[u8]) -> Result<[u8; N], MarketError> {
    let (head, rest) = input.split_at_checked(N).ok_or(MarketError::InvalidWire)?;
    *input = rest;
    head.try_into().map_err(|_| MarketError::InvalidWire)
}

impl Request {
    pub const LEN: usize = 8 + 6 * 32 + 8;

    /// Keep this one-use nonce private with the buyer's generation record.
    pub fn job_id(prompt_digest: Digest, fresh_nonce: Digest) -> Digest {
        sha256(&[b"job/v1", &prompt_digest, &fresh_nonce])
    }

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut out = [0; Self::LEN];
        out[..8].copy_from_slice(TENDER);
        for (dst, word) in out[8..200].chunks_exact_mut(32).zip([
            &self.id,
            &self.model_plan,
            &self.policy,
            &self.scope,
            &self.asset,
            &self.buyer,
        ]) {
            dst.copy_from_slice(word);
        }
        out[200..].copy_from_slice(&self.deadline.to_le_bytes());
        out
    }

    /// Decode before comparing the invitation to local model, scope,
    /// disclosure and payout policies. This is not proof of funding.
    pub fn from_bytes(mut bytes: &[u8]) -> Result<Self, MarketError> {
        if bytes.len() != Self::LEN || &take::<8>(&mut bytes)? != TENDER {
            return Err(MarketError::InvalidWire);
        }
        let req = Self {
            id: take(&mut bytes)?,
            model_plan: take(&mut bytes)?,
            policy: take(&mut bytes)?,
            scope: take(&mut bytes)?,
            asset: take(&mut bytes)?,
            buyer: take(&mut bytes)?,
            deadline: u64::from_le_bytes(take(&mut bytes)?),
        };
        if !req.valid() {
            return Err(MarketError::BadRequest);
        }
        Ok(req)
    }
}

/// A verified selection for one synchronous admission decision. The exclusive
/// borrow prevents another award on this market between preview and commit.
/// Drop to decline. Re-prepare after waiting for a fresh slot or roster.
/// Funding still requires fresh operator acceptances against actual leaves.
#[must_use = "dropping the preview leaves the request unawarded"]
pub struct PreparedAward<'a> {
    market: &'a mut Market,
    plan: Plan,
    policy: BuyerPolicy,
    bid_bytes: usize,
    bidder_count: usize,
}
impl PreparedAward<'_> {
    pub fn plan(&self) -> &Plan {
        &self.plan
    }
    pub fn policy(&self) -> &BuyerPolicy {
        &self.policy
    }
    pub fn bid_bytes(&self) -> usize {
        self.bid_bytes
    }
    pub fn bidder_count(&self) -> usize {
        self.bidder_count
    }
    pub fn commit(self) -> Plan {
        self.market.awarded.insert(self.plan.request.id);
        self.plan
    }
}

impl Market {
    /// The pin order comes from the buyer's independently authenticated
    /// roster. A malformed response counts against the batch limit but
    /// cannot suppress a valid competitor. Verified equivocation excludes
    /// that operator, just as for locally held offers.
    pub fn award_wire(
        &mut self,
        request: &Request,
        policy: &BuyerPolicy,
        pins: &[WorkerPin],
        frames: &[&[u8]],
        now: u64,
    ) -> Result<Plan, MarketError> {
        self.prepare_wire(request, policy, pins, frames, now)
            .map(PreparedAward::commit)
            .map_err(MarketError::for_award)
    }

    /// Verify bids once, leaving the request available if a budget review
    /// declines the proposed schedule. No caller-built Plan can be committed.
    pub fn prepare_wire(
        &mut self,
        request: &Request,
        policy: &BuyerPolicy,
        pins: &[WorkerPin],
        frames: &[&[u8]],
        now: u64,
    ) -> Result<PreparedAward<'_>, MarketError> {
        if pins.len() > MAX_BIDDERS || frames.len() > MAX_BIDS {
            return Err(MarketError::BatchLimit);
        }
        let offers = frames
            .iter()
            .filter_map(|b| SignedOffer::from_bytes(b).ok());
        let plan = self.select(request, policy, pins, offers, now)?;
        let bid_bytes = frames
            .iter()
            .try_fold(0usize, |n, f| n.checked_add(f.len()))
            .ok_or(MarketError::BatchLimit)?;
        Ok(PreparedAward {
            market: self,
            plan,
            policy: *policy,
            bid_bytes,
            bidder_count: pins.len(),
        })
    }
}

/// One proposal for one winning worker. The selected offer carries the
/// complete tender. The schedule discloses both winning allocations to
/// the recipient. No losing bids or sibling channel preimages are needed.
/// The independent directory and operator clock stay outside this frame.
#[derive(Debug, Clone)]
pub struct ReservationRequest {
    pub plan: Plan,
    pub index: usize,
    pub operator: Digest,
    pub offer: SignedOffer,
    pub terms: Pool5PayWordChannelTerms,
    pub leaf: Digest,
    pub activate_before: u64,
}

impl ReservationRequest {
    pub const MAX_LEN: usize = FIXED + 2 * LEASE;

    pub fn new(plan: &Plan, index: usize, r: Reservation<'_>) -> Result<Self, MarketError> {
        if !(1..=2).contains(&plan.leases.len()) {
            return Err(MarketError::InvalidReservation);
        }
        let msg = Self {
            plan: plan.clone(),
            index,
            operator: r.operator,
            offer: r.offer.clone(),
            terms: r.terms,
            leaf: r.leaf,
            activate_before: r.activate_before,
        };
        msg.validate()?;
        Ok(msg)
    }

    pub fn reservation(&self) -> Reservation<'_> {
        Reservation {
            operator: self.operator,
            offer: &self.offer,
            terms: self.terms,
            leaf: self.leaf,
            activate_before: self.activate_before,
        }
    }

    fn validate(&self) -> Result<(), MarketError> {
        if Offer::of(&self.offer.signed.offer)? != self.offer.offer {
            return Err(MarketError::InvalidReservation);
        }
        self.plan.check_schedule()?;
        let l = self
            .plan
            .leases
            .get(self.index)
            .ok_or(MarketError::InvalidReservation)?;
        let ask = self.offer.offer;
        if self.plan.request != ask.request
            || !self.plan.matches_terms(l, &self.terms)
            || self.operator == [0; 32]
            || self.leaf == [0; 32]
            || self.activate_before == 0
            || self.activate_before > l.finish_by
            || l.payee != ask.payee
            || l.unit_price != ask.unit_price
            || l.ticks > ask.capacity
            || l.key_hash != self.offer.pk_hash()
        {
            return Err(MarketError::InvalidReservation);
        }
        Ok(())
    }

    /// Omit derived values. Funding amounts and channel terms are
    /// reconstructed from the selected lease, tender and single pay root.
    pub fn to_bytes(&self) -> Result<Vec<u8>, MarketError> {
        self.validate()?;
        let mut out = Vec::with_capacity(FIXED + self.plan.leases.len() * LEASE);
        out.extend_from_slice(HOLD);
        out.extend([
            self.plan.leases.len() as u8,
            self.index as u8,
            self.plan.switches as u8,
        ]);
        out.extend(self.operator);
        out.extend(self.leaf);
        out.extend(self.terms.pay_root);
        out.extend(self.activate_before.to_le_bytes());
        let offer = self.offer.to_bytes();
        out.extend((offer.len() as u16).to_le_bytes());
        out.extend_from_slice(&offer);
        for l in &self.plan.leases {
            out.extend(l.key_hash);
            out.extend(l.payee);
            out.extend(l.ticks.to_le_bytes());
            out.extend(l.unit_price.to_le_bytes());
            out.extend(l.finish_by.to_le_bytes());
        }
        Ok(out)
    }

    /// Strict framing and internal consistency only. The operator must
    /// revalidate the selected route and run reservation_digest against
    /// the current slot before accepting. Never use these bytes as a
    /// trusted buyer-side plan or as authorization to spend.
    pub fn from_bytes(mut b: &[u8]) -> Result<Self, MarketError> {
        if b.len() > Self::MAX_LEN || &take::<8>(&mut b)? != HOLD {
            return Err(MarketError::InvalidWire);
        }
        let [count, index, switches] = take::<3>(&mut b)?;
        if !(1..=2).contains(&count) || index >= count {
            return Err(MarketError::InvalidWire);
        }
        let operator = take(&mut b)?;
        let leaf = take(&mut b)?;
        let pay_root = take(&mut b)?;
        let activate_before = u64::from_le_bytes(take(&mut b)?);
        let n = usize::from(u16::from_le_bytes(take(&mut b)?));
        if n > SignedServiceOffer::MAX_LEN || b.len() != n + usize::from(count) * LEASE {
            return Err(MarketError::InvalidWire);
        }
        let (signed, mut b) = b.split_at(n);
        let offer = SignedOffer::from_bytes(signed)?;
        let request = offer.offer.request;
        let mut reserved = 0u64;
        let mut leases = Vec::with_capacity(usize::from(count));
        for _ in 0..count {
            let key_hash = take(&mut b)?;
            let payee = take(&mut b)?;
            let ticks = u32::from_le_bytes(take(&mut b)?);
            let unit_price = u64::from_le_bytes(take(&mut b)?);
            let finish_by = u64::from_le_bytes(take(&mut b)?);
            let amount = unit_price
                .checked_mul(u64::from(ticks))
                .ok_or(MarketError::InvalidWire)?;
            reserved = reserved
                .checked_add(amount)
                .ok_or(MarketError::InvalidWire)?;
            leases.push(Lease {
                key_hash,
                payee,
                ticks,
                unit_price,
                finish_by,
                reserved: amount,
            });
        }
        let index = usize::from(index);
        let l = leases[index];
        let terms = Pool5PayWordChannelTerms {
            pay_root,
            max_ticks: l.ticks.into(),
            unit_price: l.unit_price,
            expiry_slot: request.deadline,
            payee_owner_root: l.payee,
            payer_refund_owner_root: request.buyer,
        };
        let msg = Self {
            plan: Plan {
                request,
                leases,
                reserved,
                switches: switches.into(),
            },
            index,
            operator,
            offer,
            terms,
            leaf,
            activate_before,
        };
        msg.validate()?;
        Ok(msg)
    }
}
