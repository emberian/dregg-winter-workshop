//! A write-ahead record for the buyer's two lease journals.
//!
//! The transfer packet discloses the prompt's accepted token prefix. Keep
//! the record in private local storage. It contains no usable payment word.
//! The journal authentication key is derived from both custody keys, so a
//! public packet, even one with a matching digest, cannot authorize a write.
use super::super::policy::{confirm_winner, handoff_predecessor, HandoffWinner};
use super::{
    engine_err, sha256, stapled_prompt_digest_for_tokens, Checkpoint, Digest, GenerationHandoff,
    InferenceError, InferenceMeter, Journal, Pending, Pool5PayWordChannelTerms, Zeroizing,
};
use std::path::Path;

pub(super) struct LockedSnapshot {
    pub(super) journal: Journal,
    pub(super) tip: Checkpoint,
    pub(super) pending: Pending,
    pub(super) key: Zeroizing<Digest>,
}

fn record(
    path: &Path,
    scope: Digest,
    donor_key: &Digest,
    target_key: &Digest,
) -> Result<Journal, InferenceError> {
    let binding = Zeroizing::new(sha256(&[b"DRGHNDO1/private-record", donor_key, target_key]));
    Journal::lock(path, b"handoff-v1", &scope, &binding)
}

fn read_packet(journal: &Journal) -> Result<GenerationHandoff, InferenceError> {
    let data = journal.read()?;
    let (pin, wire) = data
        .split_first_chunk::<32>()
        .ok_or_else(|| engine_err("short handoff record"))?;
    GenerationHandoff::from_bytes(wire, *pin)
}

impl InferenceMeter<'_> {
    pub(in super::super) fn prepare_transfer(
        &self,
        target: &InferenceMeter<'_>,
        paid: (u32, Digest),
        inherited: Option<Digest>,
        request: &[u8; 48],
        path: &Path,
    ) -> Result<GenerationHandoff, InferenceError> {
        if self.failed
            || self.pending.is_some()
            || self.released() == 0
            || paid != (self.released(), self.last_response_digest())
            || inherited != self.handoff_digest()
            || target.failed
            || target.pending.is_some()
            || target.released() != 0
            || target.handoff_digest().is_some()
        {
            return Err(engine_err(
                "handoff requires a paid boundary and unused successor",
            ));
        }
        let prefix = [self.inherited_tokens(), self.tokens()].concat();
        let packet = GenerationHandoff::issue(self, target, request, prefix)?;
        let scope = self.channel.current_voucher().allowance_id;
        let journal = record(path, scope, &self.mac_key, &target.mac_key)?;
        let pin = packet.digest();
        if path.try_exists().map_err(|e| engine_err(e.to_string()))? {
            if read_packet(&journal)?.digest() != pin {
                return Err(engine_err(
                    "handoff record already binds a different transfer",
                ));
            }
        } else {
            journal.save(&[&pin, &packet.to_bytes()], true)?;
        }
        Ok(packet)
    }

    #[allow(clippy::too_many_arguments)]
    pub(in super::super) fn recover_transfer(
        scope: Digest,
        terms: [Pool5PayWordChannelTerms; 2],
        paths: [&Path; 2],
        custody: [&Digest; 2],
        plan: Digest,
        prompt: &[u32],
        temperature_q16: u32,
        record_path: &Path,
        paid: (u32, Digest),
        inherited: Option<Digest>,
        request: &[u8; 48],
        winner: &mut (impl HandoffWinner + ?Sized),
    ) -> Result<GenerationHandoff, InferenceError> {
        // Lock all three records before inspecting effects. The journal
        // locks are nonblocking, including when paths alias one another.
        let open = |i: usize| {
            Self::locked_snapshot(
                paths[i],
                scope,
                terms[i],
                plan,
                prompt,
                temperature_q16,
                custody[i],
            )
        };
        let mut donor = open(0)?;
        let mut target = open(1)?;
        let journal = record(record_path, scope, &donor.key, &target.key)?;
        let packet = read_packet(&journal)?;
        let pin = Some(packet.digest());

        // Match the *current* authoritative source receipt and original
        // target. A correctly signed older packet cannot supersede a later
        // donor tick, another transfer, or a successor that already started.
        if donor.pending.is_some()
            || paid != (donor.tip.tokens.len() as u32, donor.tip.digest)
            || paid.0 == 0
            || !packet.tokens().ends_with(&donor.tip.tokens)
            || packet.tokens().len() > donor.tip.tokens.len() && inherited.is_none()
            || !packet.matches_source(scope, &terms[0], paid.0, paid.1, request, inherited)
            || !packet.targets(&terms[1], scope)
            || !packet.matches_job(
                plan,
                stapled_prompt_digest_for_tokens(prompt),
                temperature_q16,
            )
        {
            return Err(engine_err("handoff record and controller frontier differ"));
        }

        let retired = donor.tip.continuation == pin;
        if !retired && donor.tip.continuation != inherited {
            return Err(engine_err("another handoff consumed the donor"));
        }
        let linked = target.tip.continuation == pin;
        if linked {
            if !retired {
                return Err(engine_err("linked successor with unretired donor"));
            }
        } else if target.pending.is_some()
            || target.tip.continuation.is_some()
            || !target.tip.tokens.is_empty()
        {
            return Err(engine_err("handoff successor is no longer unused"));
        }

        // Only valid, locked participants may compete. Two independently
        // restored donor copies can both be valid here. The authority must
        // agree on one destination even when neither copy shows retirement.
        confirm_winner(
            winner,
            handoff_predecessor(scope, &terms[0]),
            packet.digest(),
            retired,
        )?;
        if linked {
            // A retry can arrive after additional payments. Never replace
            // a linked successor's tokens, challenge or payment cursor.
            return Ok(packet);
        }

        // Only the missing suffix is applied. The same digest is a donor
        // tombstone and a successor link. There is no second payment.
        if !retired {
            donor.tip.continuation = pin;
            donor.tip.save(&donor.journal, &donor.key, None, false)?;
        }
        target.tip.continuation = pin;
        target.tip.save(&target.journal, &target.key, None, false)?;
        Ok(packet)
    }
}

impl InferenceMeter<'_> {
    /// Inspect a retired donor without reviving an expired grant. The caller
    /// pins the kernel, directory and winner. No old call handle is needed.
    /// None means not yet linked, Some(0) means linked without payment.
    /// This returns no token history or grant and never writes a decision.
    #[allow(clippy::too_many_arguments)]
    pub fn inspect_published_handoff(
        portal: &panzk_zkvm::anchor_powercall::AnchorPortalHost,
        directory: &Path,
        scope: Digest,
        terms: [Pool5PayWordChannelTerms; 2],
        paths: [&Path; 2],
        custody: [&Digest; 2],
        plan: Digest,
        prompt: &[u32],
        temperature_q16: u32,
        record_path: &Path,
        pin: Digest,
    ) -> Result<Option<u32>, InferenceError> {
        use super::super::PortalHandoff;
        let open = |i: usize| {
            Self::locked_snapshot(
                paths[i],
                scope,
                terms[i],
                plan,
                prompt,
                temperature_q16,
                custody[i],
            )
        };
        let donor = open(0)?;
        let target = open(1)?;
        let journal = record(record_path, scope, &donor.key, &target.key)?;
        let packet = read_packet(&journal)?;
        let decision = PortalHandoff::at_boundary(
            portal,
            directory,
            scope,
            &terms[0],
            donor.tip.tokens.len() as u32,
            donor.tip.digest,
        )?;
        if donor.pending.is_some()
            || donor.tip.continuation != Some(pin)
            || packet.digest() != pin
            || !packet.tokens().ends_with(&donor.tip.tokens)
            || !packet.targets(&terms[1], scope)
            || !packet.matches_job(
                plan,
                stapled_prompt_digest_for_tokens(prompt),
                temperature_q16,
            )
            || decision.lookup(handoff_predecessor(scope, &terms[0]))? != Some(pin)
        {
            return Err(engine_err(
                "retired donor differs from the published handoff",
            ));
        }
        let paid = target.tip.tokens.len() as u32;
        if paid > 0 {
            PortalHandoff::at_boundary(
                portal,
                directory,
                scope,
                &terms[1],
                paid,
                target.tip.digest,
            )?;
        }
        PortalHandoff::new(portal, directory)
            .confirm_tip(handoff_predecessor(scope, &terms[1]), paid)?;
        match target.tip.continuation {
            Some(link) if link == pin => Ok(Some(paid)),
            None if paid == 0 && target.pending.is_none() => Ok(None),
            _ => Err(engine_err(
                "successor journal differs from the published handoff",
            )),
        }
    }
}
