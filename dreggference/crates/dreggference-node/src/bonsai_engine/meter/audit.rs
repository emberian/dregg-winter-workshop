//! Post-departure audit for an **authorized** reader. Each archive entry
//! exposes the 32-byte challenge, 32-byte worker commitment, four-byte
//! length and entire response (including activations, sampled token and
//! worker nonce). Protect this data and the prompt in transit and at rest.
//!
//! Keep the ordered controller pins separate. Their provenance, completeness
//! and finality are supplied by the auditor. They reveal payee and payer
//! owner roots, price, quota, pool, timing and handoff links. The archive
//! carries no spend key, payment word or channel opening. A pin identifies
//! the intended payee; it does not identify the machine that ran the model.

use super::super::{
    stapled_prompt_digest_for_tokens, BonsaiRunConfig, StapledReplayModel, StapledReplayVerifier,
    STAPLED_REPLAY_MAGIC,
};
use super::{
    handoff::{GenerationHandoff, MAX_GENERATION_STEPS},
    handoff_predecessor,
    policy::step_request,
    replay, sha256, HandoffWinner, InferenceCall, InferencePolicy, PortalHandoff,
    VrfServerCommitment,
};
use dreggference_wire::pool5_payword::{
    Pool5PayWordChannelTerms as Terms, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
};
use panzk_zkvm::{
    anchor_powercall::AnchorPortalHost,
    bushel_host::{CallAuthenticator, FloorChecker},
    soonvar::SoonState,
};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{Read, Write};

mod proof_file;
pub use proof_file::ProofFile;

const RECORD_HEADER: usize = 68;
const PROOFS: &[u8; 8] = b"DRGAUD01";
const PINS: &[u8; 8] = b"DRGPIN01";
const MAX_PIN_BYTES: usize = PINS.len() + 285 * MAX_GENERATION_STEPS;
type Digest = [u8; 32];

fn take<const N: usize>(src: &mut &[u8]) -> Result<[u8; N], String> {
    let (head, rest) = src
        .split_first_chunk::<N>()
        .ok_or("truncated audit record")?;
    *src = rest;
    Ok(*head)
}

/// A resolved Powercall. Supply terms observed at funding, not terms
/// proposed by a worker at audit time. This is evidence of a callback,
/// not proof that the worker submitted a voucher or received money.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExpectedCall {
    scope: Digest,
    terms: Terms,
    id: u64,
    tick: u32,
    request: [u8; 48],
    response: Digest,
    handoff: Option<Digest>,
    slot: u64,
}

impl ExpectedCall {
    pub fn confirmed<A: CallAuthenticator, F: FloorChecker>(
        policy: &InferencePolicy<A, F>,
        call: &InferenceCall,
        terms: Terms,
        scope: Digest,
    ) -> Result<Self, String> {
        let (tick, response) = policy.checkpoint(call).map_err(|e| e.to_string())?;
        let record = policy
            .portal
            .async_powercall(call.id())
            .ok_or("missing Powercall")?;
        let soon = policy.lair.soons.get(call.id()).ok_or("missing Soonvar")?;
        let SoonState::Resolved(value) = &soon.state else {
            return Err("unresolved Soonvar".into());
        };
        if record.request.target_cell_or_class != terms.payee_owner_root
            || record.request.caller != terms.payer_refund_owner_root
            || record.request.expiry_era != terms.expiry_slot
            || record.request.request_port_commit48(call.id()) != record.request_port_commit48
            || value.resolved_at_era < soon.header.open_era
            || value.resolved_at_era >= terms.expiry_slot
        {
            return Err("Powercall disagrees with the funded lease".into());
        }
        Ok(Self {
            scope,
            terms,
            id: call.id(),
            tick,
            request: record.request_port_commit48,
            response,
            handoff: call.handoff_digest(),
            slot: value.resolved_at_era,
        })
    }

    fn put_terms(out: &mut Vec<u8>, t: &Terms) {
        out.extend(t.pay_root);
        out.extend(t.max_ticks.to_le_bytes());
        out.extend(t.unit_price.to_le_bytes());
        out.extend(t.expiry_slot.to_le_bytes());
        out.extend(t.payee_owner_root);
        out.extend(t.payer_refund_owner_root);
    }

    fn read_terms(src: &mut &[u8]) -> Result<Terms, String> {
        Ok(Terms {
            pay_root: take(src)?,
            max_ticks: u64::from_le_bytes(take(src)?),
            unit_price: u64::from_le_bytes(take(src)?),
            expiry_slot: u64::from_le_bytes(take(src)?),
            payee_owner_root: take(src)?,
            payer_refund_owner_root: take(src)?,
        })
    }

    /// Read the winning grants from the trusted portal and check each
    /// response against the published continuation at its lease-local tick.
    /// Pass the returned grants to [Archive::verify_funded] for proof replay.
    pub fn check_publications(
        pins: &[Self],
        portal: &AnchorPortalHost,
        directory: &std::path::Path,
        funded: &[Terms],
    ) -> Result<Vec<Digest>, String> {
        let scope = pins.first().ok_or("missing published work")?.scope;
        if pins.len() > MAX_GENERATION_STEPS || funded.is_empty() || funded.len() > pins.len() + 1 {
            return Err("invalid publication count".into());
        }
        let mut winners = Vec::with_capacity(funded.len() - 1);
        let authority = PortalHandoff::new(portal, directory);
        let mut rest = pins;
        for (i, lease) in funded.iter().enumerate() {
            let key = handoff_predecessor(scope, lease);
            let mut paid = 0;
            let mut response = [0; 32];
            while let Some((pin, tail)) = rest.split_first() {
                if pin.terms != *lease {
                    break;
                }
                if pin.scope != scope
                    || pin.tick != paid + 1
                    || u64::from(pin.tick) > lease.max_ticks
                    || pin.handoff != winners.last().copied()
                {
                    return Err(format!("unexpected published callback on lease {i}"));
                }
                authority
                    .confirm_step(key, paid, response, pin.response)
                    .map_err(|e| format!("lease {i} tick {}: {e}", pin.tick))?;
                paid = pin.tick;
                response = pin.response;
                rest = tail;
            }
            if i + 1 == funded.len() {
                // In particular, an omitted first successor response must
                // never masquerade as a zero-paid, idle terminal transfer.
                authority
                    .confirm_tip(key, paid)
                    .map_err(|e| format!("lease {i} terminal boundary: {e}"))?;
                break;
            }
            if paid == 0 {
                return Err(format!("missing published donor work on lease {i}"));
            }
            let boundary =
                PortalHandoff::at_boundary(portal, directory, scope, lease, paid, response)
                    .map_err(|e| format!("lease {i} boundary: {e}"))?;
            let winner = boundary
                .lookup(key)
                .map_err(|e| format!("lease {i} publication: {e}"))?
                .ok_or("missing published transfer")?;
            winners.push(winner);
        }
        if !rest.is_empty() {
            return Err("unmatched published callbacks".into());
        }
        Ok(winners)
    }

    /// Check the independently retained funding order and settlement before
    /// reading any proofs. Every intermediate lease must have a paid callback
    /// to hand off. Only the terminal lease may have zero callbacks.
    fn admit_funding(
        pins: &[Self],
        scope: Digest,
        funded: &[Terms],
        winners: &[Digest],
        payouts: &BTreeMap<Digest, u64>,
        cap: u64,
    ) -> Result<Option<(Terms, Digest)>, String> {
        let last = pins.last().ok_or("missing funded work")?;
        if pins.len() > MAX_GENERATION_STEPS
            || funded.is_empty()
            || funded.len() > pins.len() + 1
            || winners.len() != funded.len() - 1
            || payouts.len() != funded.len()
        {
            return Err("incomplete or excessive funded run".into());
        }
        let mut roots = BTreeSet::new();
        let mut remaining = cap;
        let mut offset = 0;
        for (i, lease) in funded.iter().enumerate() {
            if lease.unit_price == 0
                || lease.max_ticks == 0
                || lease.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
                || lease.payer_refund_owner_root != funded[0].payer_refund_owner_root
                || !roots.insert(lease.pay_root)
                || (i > 0 && funded[i - 1].payee_owner_root == lease.payee_owner_root)
            {
                return Err(format!("invalid or repeated funded lease {i}"));
            }
            remaining = remaining
                .checked_sub(lease_limit(lease)?)
                .ok_or("funded leases exceed cap")?;
            let winner = i.checked_sub(1).map(|j| winners[j]);
            let count = pins[offset..]
                .iter()
                .take_while(|p| p.terms == *lease)
                .count();
            let due = lease
                .unit_price
                .checked_mul(count as u64)
                .ok_or("fee overflow")?;
            if count as u64 > lease.max_ticks
                || payouts.get(&lease.app_tag()) != Some(&due)
                || pins[offset..offset + count]
                    .iter()
                    .enumerate()
                    .any(|(j, p)| {
                        p.scope != scope || p.handoff != winner || p.tick as usize != j + 1
                    })
            {
                return Err(format!(
                    "callbacks or payouts disagree with funded lease {i}"
                ));
            }
            if count == 0 {
                if i + 1 != funded.len()
                    || offset != pins.len()
                    || pins.len() >= MAX_GENERATION_STEPS
                    || last.slot >= lease.expiry_slot
                {
                    return Err("invalid idle lease".into());
                }
                return Ok(Some((*lease, winner.ok_or("missing terminal grant")?)));
            }
            offset += count;
        }
        if offset != pins.len() {
            return Err("callbacks outside funded run".into());
        }
        Ok(None)
    }

    /// Two authenticated funding records, donor first, 120 bytes each.
    pub fn encode_terms(funded: &[Terms; 2]) -> Vec<u8> {
        let mut out = Vec::with_capacity(240);
        for t in funded {
            Self::put_terms(&mut out, t);
        }
        out
    }

    pub fn decode_terms(mut src: &[u8]) -> Result<[Terms; 2], String> {
        let pair = [Self::read_terms(&mut src)?, Self::read_terms(&mut src)?];
        if !src.is_empty() {
            return Err("trailing funding terms".into());
        }
        Ok(pair)
    }

    fn transfer_digest(
        &self,
        to: &Terms,
        plan: Digest,
        prompt: Digest,
        chain: Digest,
        temperature_q16: u32,
        tokens: &[u32],
    ) -> Result<Digest, String> {
        GenerationHandoff::from_verified_prefix(
            self.scope,
            &self.terms,
            self.tick,
            self.response,
            &self.request,
            self.handoff,
            to,
            plan,
            prompt,
            chain,
            temperature_q16,
            tokens.to_vec(),
        )
        .map(|h| h.digest())
        .map_err(|e| e.to_string())
    }

    /// Fixed 285 bytes per pin plus eight for the whole file. Authenticate
    /// these bytes independently of the party supplying the proof archive.
    pub fn encode_all(pins: &[Self]) -> Vec<u8> {
        let mut out = PINS.to_vec();
        for p in pins {
            out.extend(p.scope);
            Self::put_terms(&mut out, &p.terms);
            out.extend(p.id.to_le_bytes());
            out.extend(p.tick.to_le_bytes());
            out.extend(p.request);
            out.extend(p.response);
            out.push(u8::from(p.handoff.is_some()));
            out.extend(p.handoff.unwrap_or_default());
            out.extend(p.slot.to_le_bytes());
        }
        out
    }

    /// Read one complete pin stream. Probe beyond the maximum record count
    /// to distinguish EOF from an attacker-supplied suffix.
    pub fn read_all(reader: impl Read) -> Result<Vec<Self>, String> {
        let mut bytes = Vec::new();
        reader
            .take(MAX_PIN_BYTES as u64 + 1)
            .read_to_end(&mut bytes)
            .map_err(|e| e.to_string())?;
        Self::decode_all(&bytes)
    }

    pub fn decode_all(bytes: &[u8]) -> Result<Vec<Self>, String> {
        if bytes.len() > MAX_PIN_BYTES {
            return Err("too many audit pins".into());
        }
        let mut src = bytes.strip_prefix(PINS).ok_or("invalid audit pins")?;
        let mut pins = Vec::new();
        while !src.is_empty() {
            pins.push(Self {
                scope: take(&mut src)?,
                terms: Self::read_terms(&mut src)?,
                id: u64::from_le_bytes(take(&mut src)?),
                tick: u32::from_le_bytes(take(&mut src)?),
                request: take(&mut src)?,
                response: take(&mut src)?,
                handoff: match (take::<1>(&mut src)?, take(&mut src)?) {
                    ([0], zero) if zero == [0; 32] => None,
                    ([1], digest) => Some(digest),
                    _ => return Err("invalid handoff selector".into()),
                },
                slot: u64::from_le_bytes(take(&mut src)?),
            });
        }
        Ok(pins)
    }
}

fn lease_limit(lease: &Terms) -> Result<u64, String> {
    lease
        .max_ticks
        .checked_mul(lease.unit_price)
        .ok_or_else(|| "lease limit overflow".into())
}

fn record_header(nonce: Digest, offer: VrfServerCommitment, len: usize) -> [u8; RECORD_HEADER] {
    let mut header = [0; RECORD_HEADER];
    header[..32].copy_from_slice(&nonce);
    header[32..64].copy_from_slice(&offer.0);
    header[64..].copy_from_slice(&(len as u32).to_le_bytes());
    header
}

fn response_len(header: &[u8; RECORD_HEADER], limit: usize) -> Result<usize, String> {
    let len = u32::from_le_bytes(header[64..].try_into().unwrap()) as usize;
    if len > limit || len < STAPLED_REPLAY_MAGIC.len() {
        return Err("response length outside audit limit".into());
    }
    Ok(len)
}

struct Entry {
    nonce: Digest,
    offer: VrfServerCommitment,
    response: Vec<u8>,
}

/// An untrusted sequence of proof bytes. Append once per accepted step,
/// never for a retransmission. Keep no authority to issue or collect ticks.
#[derive(Default)]
pub struct Archive(Vec<Entry>);

impl Archive {
    pub fn push(
        &mut self,
        nonce: Digest,
        offer: VrfServerCommitment,
        response: Vec<u8>,
    ) -> Result<(), String> {
        if self.0.len() >= MAX_GENERATION_STEPS
            || !response.starts_with(STAPLED_REPLAY_MAGIC)
            || response.len() > u32::MAX as usize
        {
            return Err("invalid replay record".into());
        }
        self.0.push(Entry {
            nonce,
            offer,
            response,
        });
        Ok(())
    }

    /// Write to a private destination without allocating another copy of
    /// the archive. Callers determine when the file is durably committed.
    pub fn write_to(&self, mut out: impl Write) -> std::io::Result<()> {
        out.write_all(PROOFS)?;
        for e in &self.0 {
            out.write_all(&record_header(e.nonce, e.offer, e.response.len()))?;
            out.write_all(&e.response)?;
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            PROOFS.len()
                + self
                    .0
                    .iter()
                    .map(|e| RECORD_HEADER + e.response.len())
                    .sum::<usize>(),
        );
        self.write_to(&mut out).expect("writing to memory");
        out
    }

    fn read_entry(reader: &mut impl Read, limit: usize) -> Result<Entry, String> {
        let mut header = [0; RECORD_HEADER];
        reader
            .read_exact(&mut header)
            .map_err(|_| "truncated audit header")?;
        let len = response_len(&header, limit)?;
        Self::read_body(reader, header, len)
    }

    fn read_body(
        reader: &mut impl Read,
        header: [u8; RECORD_HEADER],
        len: usize,
    ) -> Result<Entry, String> {
        let mut response = Vec::new();
        reader
            .take(len as u64)
            .read_to_end(&mut response)
            .map_err(|e| e.to_string())?;
        if response.len() != len || !response.starts_with(STAPLED_REPLAY_MAGIC) {
            return Err("invalid or truncated replay record".into());
        }
        Ok(Entry {
            nonce: header[..32].try_into().unwrap(),
            offer: VrfServerCommitment(header[32..64].try_into().unwrap()),
            response,
        })
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut src = bytes.strip_prefix(PROOFS).ok_or("invalid audit archive")?;
        let mut archive = Self::default();
        while !src.is_empty() {
            if archive.0.len() == MAX_GENERATION_STEPS {
                return Err("too many response records".into());
            }
            let remaining = src.len();
            archive.0.push(Self::read_entry(&mut src, remaining)?);
        }
        Ok(archive)
    }

    /// Work only. Use [Self::verify_funded] to verify a funded run.
    /// Stream an archive from an untrusted file with one proof resident at
    /// a time. Cap the wire length before allocating, demand EOF after the
    /// last independently pinned step, and withhold all output on failure.
    pub fn verify_reader(
        reader: impl Read,
        max_response_bytes: usize,
        model: &StapledReplayModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        pins: &[ExpectedCall],
    ) -> Result<AuditReport, String> {
        Self::verify_stream(
            reader,
            max_response_bytes,
            model,
            config,
            prompt,
            temperature_q16,
            pins,
            None,
        )
    }

    /// Verify a complete funded generation against independently retained
    /// evidence. Supply leases in transfer order, one winning grant per edge,
    /// and exact gross payouts (including an idle final lease at zero).
    /// The caller authenticates these inputs and the expected chain tip.
    /// Each pinned step permits one proof of at most max_response_bytes.
    /// Reject missing proofs, extra bytes, or a reservation above cap.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_funded(
        reader: impl Read,
        max_response_bytes: usize,
        model: &StapledReplayModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        pins: &[ExpectedCall],
        scope: Digest,
        funded: &[Terms],
        winners: &[Digest],
        payouts: &BTreeMap<Digest, u64>,
        cap: u64,
        expected_chain: Digest,
    ) -> Result<AuditReport, String> {
        let idle = ExpectedCall::admit_funding(pins, scope, funded, winners, payouts, cap)?;
        let report = Self::verify_stream(
            reader,
            max_response_bytes,
            model,
            config,
            prompt,
            temperature_q16,
            pins,
            idle,
        )?;
        report.check_effects(payouts, cap)?;
        if report.final_chain != expected_chain {
            return Err("verified chain differs from the retained tip".into());
        }
        Ok(report)
    }

    #[allow(clippy::too_many_arguments)]
    fn verify_stream(
        mut reader: impl Read,
        max_response_bytes: usize,
        model: &StapledReplayModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        pins: &[ExpectedCall],
        idle: Option<(Terms, Digest)>,
    ) -> Result<AuditReport, String> {
        let mut magic = [0; 8];
        reader
            .read_exact(&mut magic)
            .map_err(|_| "missing audit header")?;
        if magic != *PROOFS {
            return Err("invalid audit archive".into());
        }
        let report = Self::replay(
            || Self::read_entry(&mut reader, max_response_bytes),
            model,
            config,
            prompt,
            temperature_q16,
            pins,
            idle,
        )?;
        if reader.read(&mut [0; 1]).map_err(|e| e.to_string())? != 0 {
            return Err("trailing audit data".into());
        }
        Ok(report)
    }

    /// Start from the auditor's model and prompt, never from a serialized
    /// hidden state or provider-supplied output token. A handoff starts a
    /// new local bill; it does not reset the global generation chain.
    pub fn verify(
        self,
        model: &StapledReplayModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        pins: &[ExpectedCall],
    ) -> Result<AuditReport, String> {
        if self.0.len() != pins.len() {
            return Err("incomplete or extra audit steps".into());
        }
        let mut entries = self.0.into_iter();
        Self::replay(
            || entries.next().ok_or_else(|| "missing response".into()),
            model,
            config,
            prompt,
            temperature_q16,
            pins,
            None,
        )
    }

    fn replay(
        mut next: impl FnMut() -> Result<Entry, String>,
        model: &StapledReplayModel,
        config: &BonsaiRunConfig,
        prompt: &[u32],
        temperature_q16: u32,
        pins: &[ExpectedCall],
        idle: Option<(Terms, Digest)>,
    ) -> Result<AuditReport, String> {
        let first = pins.first().ok_or("expected a nonempty job")?;
        if pins.len() > MAX_GENERATION_STEPS {
            return Err("job exceeds the generation limit".into());
        }
        let mut verifier = StapledReplayVerifier::new(
            model,
            config,
            prompt,
            stapled_prompt_digest_for_tokens(prompt),
        )
        .map_err(|e| e.to_string())?;
        let plan = replay::model_plan(model, config);
        let mut report = AuditReport::default();
        let mut seen = BTreeSet::new();
        let mut previous: Option<&ExpectedCall> = None;
        for (step, pin) in pins.iter().enumerate() {
            let tag = pin.terms.app_tag();
            let local = report.channel_ticks.entry(tag).or_default();
            if pin.scope != first.scope
                || pin.terms.payer_refund_owner_root != first.terms.payer_refund_owner_root
                || pin.terms.unit_price == 0
                || pin.terms.max_ticks > POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64
                || pin.tick != *local + 1
                || u64::from(pin.tick) > pin.terms.max_ticks
                || pin.slot >= pin.terms.expiry_slot
                || !seen.insert(pin.request)
            {
                return Err(format!("invalid lease, order or callback at step {step}"));
            }
            let handoff = match previous {
                None => None,
                Some(last) if last.terms.app_tag() == tag => last.handoff,
                Some(last) if *local == 0 => {
                    // Reconstruct the transfer from *verified* prior tokens.
                    // No prefix supplied by the incoming worker is trusted.
                    Some(
                        last.transfer_digest(
                            &pin.terms,
                            plan,
                            verifier.chain().prompt_digest(),
                            verifier.chain().digest(),
                            temperature_q16,
                            &report.tokens,
                        )
                        .map_err(|e| format!("step {step}: {e}"))?,
                    )
                }
                Some(_) => return Err(format!("returned to a closed lease at step {step}")),
            };
            if pin.handoff != handoff || previous.is_some_and(|p| p.slot > pin.slot) {
                return Err(format!("unbound handoff or time regression at step {step}"));
            }
            previous = Some(pin);
            if *local == 0 {
                let limit = lease_limit(&pin.terms)?;
                report.reserved = report
                    .reserved
                    .checked_add(limit)
                    .ok_or("job limit overflow")?;
            }
            let e = next()?;
            let req = step_request(
                pin.scope,
                &pin.terms,
                plan,
                verifier.chain().digest(),
                *local,
                temperature_q16,
                e.offer,
                e.nonce,
                pin.handoff,
            );
            if req.request_port_commit48(pin.id) != pin.request
                || sha256(&[&e.response]) != pin.response
            {
                return Err(format!("request or response mismatch at step {step}"));
            }
            report.response_bytes = report
                .response_bytes
                .checked_add(e.response.len())
                .ok_or("byte overflow")?;
            let verdict = verifier
                .verify_next_replay_bytes(
                    e.response,
                    e.nonce,
                    e.offer,
                    step as u64,
                    temperature_q16,
                )
                .map_err(|e| format!("step {step}: {e}"))?;
            report.tokens.push(verdict.selected_token());
            *local = pin.tick;
            report.channel_fees.insert(
                tag,
                pin.terms
                    .unit_price
                    .checked_mul(u64::from(pin.tick))
                    .ok_or("fee overflow")?,
            );
            report.paid = report
                .paid
                .checked_add(pin.terms.unit_price)
                .ok_or("fee overflow")?;
        }
        report.final_chain = verifier.chain().digest();
        if let Some((successor, grant)) = idle {
            let last = previous.ok_or("missing donor work")?;
            if last.transfer_digest(
                &successor,
                plan,
                verifier.chain().prompt_digest(),
                report.final_chain,
                temperature_q16,
                &report.tokens,
            )? != grant
            {
                return Err("terminal handoff differs from the pinned grant".into());
            }
            let tag = successor.app_tag();
            report.channel_ticks.insert(tag, 0);
            report.channel_fees.insert(tag, 0);
            report.reserved = report
                .reserved
                .checked_add(lease_limit(&successor)?)
                .ok_or("job limit overflow")?;
        }
        Ok(report)
    }
}

/// Gross verified work. Compare with authenticated settlement events before
/// reporting money moved. Never add cumulative voucher amounts together.
#[derive(Debug, Default)]
pub struct AuditReport {
    pub tokens: Vec<u32>,
    pub channel_ticks: BTreeMap<Digest, u32>,
    pub channel_fees: BTreeMap<Digest, u64>,
    pub paid: u64,
    /// Sum of verified lease caps, including a pinned idle successor.
    /// Unrelated standby reservations require separate funding evidence.
    pub reserved: u64,
    pub final_chain: Digest,
    pub response_bytes: usize,
}

impl AuditReport {
    /// The caller authenticates the payout map and asset conversion separately.
    /// Zero-payment standby channels are permitted.
    pub fn check_effects(&self, payouts: &BTreeMap<Digest, u64>, cap: u64) -> Result<(), String> {
        if self.paid > self.reserved
            || self.reserved > cap
            || self
                .channel_fees
                .iter()
                .any(|(tag, due)| payouts.get(tag) != Some(due))
            || payouts
                .iter()
                .any(|(tag, paid)| *paid != 0 && !self.channel_fees.contains_key(tag))
        {
            return Err("actual channel payouts differ from verified work or exceed cap".into());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_engine::{
        fixtures::synth_bonsai_model, run_stapled_bonsai_pass, BonsaiModelState, ClearFp32Backend,
        StapledBonsaiBackend, StapledStepChain,
    };

    #[test]
    fn publication_audit_checks_paid_boundaries_and_continuations() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path();
        let host = || AnchorPortalHost::new([7; 32], 400, 6, false).unwrap();
        let publisher = host();
        let auditor = host();
        let scope = [22; 32];
        let leases = [1u8, 2]
            .map(|n| Terms::open_from_seed(&[n; 32], 4, 2, 500, [n; 32], [42; 32]).unwrap());
        let [a, b] = leases;
        let first = ExpectedCall {
            scope,
            terms: a,
            id: 1,
            tick: 1,
            slot: 400,
            handoff: None,
            request: [4; 48],
            response: [5; 32],
        };
        let second = ExpectedCall {
            id: 2,
            tick: 2,
            response: [6; 32],
            ..first
        };
        let grant = [9; 32];
        let third = ExpectedCall {
            id: 3,
            terms: b,
            handoff: Some(grant),
            response: [7; 32],
            ..first
        };
        let check =
            |pins: &[ExpectedCall]| ExpectedCall::check_publications(pins, &auditor, path, &leases);
        let authority = PortalHandoff::new(&publisher, path);
        assert!(check(&[first]).is_err());
        authority
            .continue_step(scope, &a, 0, [0; 32], first.response)
            .unwrap();
        authority
            .continue_step(scope, &a, 1, first.response, second.response)
            .unwrap();
        assert!(check(&[first, second]).is_err());
        PortalHandoff::at_boundary(&publisher, path, scope, &a, 2, second.response)
            .unwrap()
            .choose(handoff_predecessor(scope, &a), grant)
            .unwrap();
        assert!(check(&[first]).is_err());
        assert_eq!(check(&[first, second]).unwrap(), [grant]);
        assert!(check(&[first, second, third]).is_err());
        authority
            .continue_step(scope, &b, 0, [0; 32], third.response)
            .unwrap();
        assert!(check(&[first, second]).is_err());
        assert_eq!(check(&[first, second, third]).unwrap(), [grant]);
        // A and B both have published work. Inserting an idle lease
        // between them cannot create a second valid transfer.
        let idle = Terms::open_from_seed(&[3; 32], 4, 2, 500, [3; 32], [42; 32]).unwrap();
        let skipped = ExpectedCall::check_publications(
            &[first, second, third],
            &auditor,
            path,
            &[a, idle, b],
        )
        .unwrap_err();
        assert!(skipped.contains("missing published donor work on lease 1"));
        assert!(check(&[
            first,
            second,
            ExpectedCall {
                response: [8; 32],
                ..third
            }
        ])
        .is_err());
        assert!(check(&[
            first,
            second,
            ExpectedCall {
                handoff: Some([8; 32]),
                ..third
            }
        ])
        .is_err());
    }

    #[test]
    fn funded_run_tracks_paid_then_idle_transfers() {
        let cfg = BonsaiRunConfig::default();
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let verifier = StapledReplayModel::commit(&model).unwrap();
        let plan = replay::model_plan(&verifier, &cfg);
        let prompt = [3, 4];
        let mut input = prompt.to_vec();
        let temp = 65_536;
        let scope = [55; 32];
        let mut chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&prompt));
        let mut state = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
        let mut backend =
            StapledBonsaiBackend::new(ClearFp32Backend::default(), "Bonsai", cfg.act_bits, None);
        let leases = [2u8, 3, 4].map(|price| Terms {
            pay_root: [price; 32],
            max_ticks: 2,
            unit_price: u64::from(price),
            expiry_slot: 500,
            payee_owner_root: [price + 10; 32],
            payer_refund_owner_root: [1; 32],
        });
        let mut archive = Archive::default();
        let mut pins = Vec::new();
        let mut winners = Vec::new();
        let mut tokens = Vec::new();
        let mut max_bytes = 0;
        for step in 0..2 {
            let terms = leases[step];
            let nonce = [51 + step as u8; 32];
            let secret = [83 + step as u8; 32];
            let offer = VrfServerCommitment::commit(&secret);
            let bundle = run_stapled_bonsai_pass(
                &model,
                &mut backend,
                &mut state,
                &input,
                &chain,
                temp,
                nonce,
                offer,
                secret,
                step as u64,
                None,
            )
            .unwrap()
            .bundle;
            let token = bundle.selected_token;
            let response = bundle.into_replay_bytes();
            max_bytes = max_bytes.max(response.len());
            let id = 7 + step as u64;
            let handoff = winners.last().copied();
            let pin = ExpectedCall {
                scope,
                terms,
                id,
                tick: 1,
                slot: 400 + step as u64,
                handoff,
                request: step_request(
                    scope,
                    &terms,
                    plan,
                    chain.digest(),
                    0,
                    temp,
                    offer,
                    nonce,
                    handoff,
                )
                .request_port_commit48(id),
                response: sha256(&[&response]),
            };
            archive.push(nonce, offer, response).unwrap();
            chain.advance(step as u64, token);
            input = vec![token];
            tokens.push(token);
            winners.push(
                pin.transfer_digest(
                    &leases[step + 1],
                    plan,
                    chain.prompt_digest(),
                    chain.digest(),
                    temp,
                    &tokens,
                )
                .unwrap(),
            );
            pins.push(pin);
        }
        let wire = archive.to_bytes();
        let [a, b, c] = leases.map(|l| l.app_tag());
        let paid = BTreeMap::from([(a, 2), (b, 3)]);
        let idle = BTreeMap::from([(a, 2), (b, 3), (c, 0)]);
        let verify = |records: &[ExpectedCall],
                      funded: &[Terms],
                      grants: &[Digest],
                      effects: &BTreeMap<Digest, u64>,
                      cap,
                      tip| {
            Archive::verify_funded(
                wire.as_slice(),
                max_bytes,
                &verifier,
                &cfg,
                &prompt,
                temp,
                records,
                scope,
                funded,
                grants,
                effects,
                cap,
                tip,
            )
        };
        let tip = chain.digest();
        let report = verify(&pins, &leases[..2], &winners[..1], &paid, 10, tip).unwrap();
        assert_eq!(report.tokens, tokens);
        assert_eq!((report.paid, report.reserved), (5, 10));
        let moved = verify(&pins, &leases, &winners, &idle, 18, tip).unwrap();
        assert_eq!(moved.tokens, tokens);
        assert_eq!((moved.paid, moved.reserved), (5, 18));
        assert_eq!(
            moved.channel_ticks,
            BTreeMap::from([(a, 1), (b, 1), (c, 0)])
        );
        assert!(verify(&pins, &leases, &winners, &idle, 17, tip).is_err());
        assert!(verify(&pins, &leases, &winners, &idle, 18, [0; 32]).is_err());
        assert!(verify(&pins, &leases, &winners[..1], &idle, 18, tip).is_err());
        assert!(verify(&pins, &leases, &winners, &paid, 18, tip).is_err());
        assert!(verify(&pins, &leases[..2], &winners[..1], &idle, 18, tip).is_err());
        let shifted = BTreeMap::from([(a, 3), (b, 2), (c, 0)]);
        assert!(verify(&pins, &leases, &winners, &shifted, 18, tip).is_err());
        let mut bad = winners.clone();
        bad[0][0] ^= 1;
        assert!(verify(&pins, &leases, &bad, &idle, 18, tip).is_err());
        // A forged winner agreeing with the callback still fails prefix replay.
        pins[1].handoff = Some(bad[0]);
        assert!(verify(&pins, &leases, &bad, &idle, 18, tip)
            .unwrap_err()
            .contains("unbound handoff"));
    }

    #[test]
    fn archive_verifies_work_and_rejects_substitution() {
        let cfg = BonsaiRunConfig::default();
        let model = synth_bonsai_model(false, &mut 0x57A9_1ED1);
        let expected = StapledReplayModel::commit(&model).unwrap();
        let prompt = [3, 4];
        let temp = 65_536;
        let nonce = [51; 32];
        let secret = [83; 32];
        let offer = VrfServerCommitment::commit(&secret);
        let chain = StapledStepChain::new(stapled_prompt_digest_for_tokens(&prompt));
        let mut state = BonsaiModelState::new_for_model(&model, cfg.chunk_buf_config());
        let mut backend =
            StapledBonsaiBackend::new(ClearFp32Backend::default(), "Bonsai", cfg.act_bits, None);
        let mut bundle = run_stapled_bonsai_pass(
            &model,
            &mut backend,
            &mut state,
            &prompt,
            &chain,
            temp,
            nonce,
            offer,
            secret,
            0,
            None,
        )
        .unwrap()
        .bundle;
        let token = bundle.selected_token;
        let bytes = bundle.clone().into_replay_bytes();
        let size = bytes.len();
        let scope = [55; 32];
        let terms = Terms {
            pay_root: [1; 32],
            max_ticks: 5,
            unit_price: 2,
            expiry_slot: 500,
            payee_owner_root: [2; 32],
            payer_refund_owner_root: [3; 32],
        };
        let pin = ExpectedCall {
            scope,
            terms,
            id: 7,
            tick: 1,
            slot: 400,
            handoff: None,
            request: step_request(
                scope,
                &terms,
                replay::model_plan(&expected, &cfg),
                chain.digest(),
                0,
                temp,
                offer,
                nonce,
                None,
            )
            .request_port_commit48(7),
            response: sha256(&[&bytes]),
        };
        let mut archive = Archive::default();
        archive.push(nonce, offer, bytes).unwrap();
        let wire = archive.to_bytes();
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("responses");
        let mut durable = ProofFile::create(&path, size).unwrap();
        durable
            .append(0, nonce, offer, &archive.0[0].response)
            .unwrap();
        drop(durable);
        let reopened = ProofFile::resume(&path, size, &[pin]).unwrap();
        let from_file = Archive::verify_reader(
            std::fs::File::open(reopened.path()).unwrap(),
            size,
            &expected,
            &cfg,
            &prompt,
            temp,
            &[pin],
        )
        .unwrap();
        assert_eq!(from_file.tokens, [token]);
        let pins = ExpectedCall::encode_all(&[pin]);
        assert_eq!(wire.len(), 8 + 68 + size);
        assert_eq!(pins.len(), 8 + 285);
        assert_eq!(ExpectedCall::read_all(pins.as_slice()).unwrap(), [pin]);
        let mut maximum = ExpectedCall::encode_all(&[pin; MAX_GENERATION_STEPS]);
        assert_eq!(
            ExpectedCall::read_all(maximum.as_slice()).unwrap().len(),
            MAX_GENERATION_STEPS
        );
        maximum.push(0);
        assert!(ExpectedCall::read_all(maximum.as_slice()).is_err());
        assert!(ExpectedCall::decode_all(&pins[..pins.len() - 1]).is_err());
        assert!(Archive::from_bytes(&wire[..wire.len() - 1]).is_err());
        assert!(Archive::from_bytes(&[&wire[..], &[0]].concat()).is_err());
        let run = |records: &[ExpectedCall], data: &[u8]| {
            Archive::from_bytes(data)?.verify(&expected, &cfg, &prompt, temp, records)
        };
        let verify_stream = |src: &[u8], limit| {
            Archive::verify_reader(src, limit, &expected, &cfg, &prompt, temp, &[pin])
        };
        assert!(verify_stream(&wire, size - 1).is_err());
        assert!(verify_stream(&[&wire[..], &[0]].concat(), size).is_err());
        let report = verify_stream(&wire, size).unwrap();
        assert_eq!(report.final_chain, run(&[pin], &wire).unwrap().final_chain);
        assert_eq!(report.tokens, [token]);
        assert_eq!((report.paid, report.reserved), (2, 10));
        let payouts = BTreeMap::from([(terms.app_tag(), 2)]);
        report.check_effects(&payouts, 10).unwrap();
        assert!(report.check_effects(&payouts, 9).is_err());
        assert!(report
            .check_effects(&BTreeMap::from([(terms.app_tag(), 4)]), 10)
            .is_err());

        // A terminal grant binds the verified prefix even if the successor
        // disconnects before making a single call. No extra proof is due.
        let successor = Terms {
            pay_root: [4; 32],
            payee_owner_root: [5; 32],
            ..terms
        };
        let funded = [terms, successor];
        let raw = ExpectedCall::encode_terms(&funded);
        assert_eq!(raw.len(), 240);
        assert_eq!(ExpectedCall::decode_terms(&raw).unwrap(), funded);
        assert!(ExpectedCall::decode_terms(&raw[..239]).is_err());
        assert!(ExpectedCall::decode_terms(&[&raw[..], &[0]].concat()).is_err());
        let grant = GenerationHandoff::from_verified_prefix(
            scope,
            &terms,
            pin.tick,
            pin.response,
            &pin.request,
            None,
            &successor,
            replay::model_plan(&expected, &cfg),
            chain.prompt_digest(),
            report.final_chain,
            temp,
            vec![token],
        )
        .unwrap()
        .digest();
        let (a, b) = (terms.app_tag(), successor.app_tag());
        let settled = BTreeMap::from([(a, 2), (b, 0)]);
        let idle = |src: &[u8], pool, leases: [Terms; 2], digest| {
            Archive::verify_funded(
                src,
                size,
                &expected,
                &cfg,
                &prompt,
                temp,
                &[pin],
                pool,
                &leases,
                &[digest],
                &settled,
                20,
                report.final_chain,
            )
        };
        let transferred = idle(&wire, scope, funded, grant).unwrap();
        assert_eq!(transferred.tokens, [token]);
        assert_eq!(transferred.final_chain, report.final_chain);
        assert_eq!((transferred.paid, transferred.reserved), (2, 20));
        assert_eq!(transferred.channel_ticks, BTreeMap::from([(a, 1), (b, 0)]));
        transferred.check_effects(&settled, 20).unwrap();
        assert!(transferred.check_effects(&settled, 19).is_err());
        assert!(transferred.check_effects(&payouts, 20).is_err());
        assert!(transferred
            .check_effects(&BTreeMap::from([(a, 1), (b, 1)]), 20)
            .is_err());
        let mut altered_grant = grant;
        altered_grant[0] ^= 1;
        assert!(idle(&wire, scope, funded, altered_grant).is_err());
        assert!(idle(&wire, [0; 32], funded, grant).is_err());
        assert!(idle(&wire, scope, [successor, terms], grant).is_err());
        assert!(idle(
            &wire,
            scope,
            [
                terms,
                Terms {
                    unit_price: 3,
                    ..successor
                }
            ],
            grant
        )
        .is_err());
        assert!(idle(&[&wire[..], &wire[8..]].concat(), scope, funded, grant).is_err());

        assert!(run(&[pin, pin], &wire).is_err());
        assert!(run(&[ExpectedCall { slot: 500, ..pin }], &wire).is_err());
        assert!(run(&[ExpectedCall { tick: 2, ..pin }], &wire).is_err());
        assert!(run(
            &[ExpectedCall {
                terms: Terms {
                    unit_price: 3,
                    ..terms
                },
                ..pin
            }],
            &wire
        )
        .is_err());
        assert!(run(
            &[ExpectedCall {
                handoff: Some([5; 32]),
                ..pin
            }],
            &wire
        )
        .is_err());
        // The response itself is valid. Model replay cannot detect a
        // different controller pin without the separate wire digest check.
        let mut mismatched = pin;
        mismatched.response[0] ^= 1;
        assert!(run(&[mismatched], &wire)
            .unwrap_err()
            .contains("request or response mismatch"));
        let mut altered = wire.clone();
        altered[8] ^= 1;
        assert!(run(&[pin], &altered).is_err());
        // Even a controller that pinned an invalid response cannot replace
        // the proof check. Preserve the digest agreement with that forgery.
        bundle.selected_token ^= 1;
        let forged = bundle.into_replay_bytes();
        let mut bad = Archive::default();
        let forged_pin = ExpectedCall {
            response: sha256(&[&forged]),
            ..pin
        };
        bad.push(nonce, offer, forged).unwrap();
        assert!(run(&[forged_pin], &bad.to_bytes()).is_err());
    }
}
