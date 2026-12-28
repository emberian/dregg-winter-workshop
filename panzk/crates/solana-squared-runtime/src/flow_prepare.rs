// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stage a new standalone producer deal without changing the installed network.
//! A FLOWPUB1 pin authenticates the old seat keys, but does not reveal their
//! owners. Operators must agree the corresponding ordered stake table as well.
use super::*;
use crate::terms::Shares;

#[derive(Debug, clap::Args)]
pub struct Prepare {
    /// Local, pinned network.toml including the original Flow key and checks.
    #[arg(long)]
    pub(super) network: PathBuf,
    #[arg(long)]
    pub(super) relay: SocketAddr,
    /// Fresh name agreed for this attempt, including on retries.
    #[arg(long)]
    pub(super) attempt: String,
    /// Previous flow.public and its independently agreed hex digest.
    #[arg(long)]
    pub(super) previous: PathBuf,
    #[arg(long)]
    pub(super) pin: String,
    /// Exactly the old threshold of virtual seats, comma separated in increasing order.
    #[arg(long, value_delimiter = ',', required = true)]
    pub(super) quorum: Vec<u16>,
    /// Committee Ed25519 signing key. Use once even when both dealing and receiving.
    #[arg(long)]
    pub(super) identity: PathBuf,
    /// This identity's complete private bundle, required for selected dealers only.
    #[arg(long)]
    pub(super) old_share: Option<PathBuf>,
    /// New directory, required for every receiver and omitted for departing dealers.
    #[arg(long)]
    pub(super) out_dir: Option<PathBuf>,
    /// Agreed previous flow.roster.json. Required after genesis.
    #[arg(long)]
    pub(super) current_roster: Option<PathBuf>,
    /// Ordered JSON array of {identity: Ed25519 hex, stake: exact u64 in ledger units}.
    /// Omit to retain the current table.
    #[arg(long)]
    pub(super) next_roster: Option<PathBuf>,
}

#[derive(serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
struct Row {
    identity: String,
    stake: u64,
}

#[derive(Clone, PartialEq, Eq)]
struct Roster {
    ids: Vec<Hash>,
    stakes: Vec<u64>,
}

impl Roster {
    fn read(path: &Path) -> Result<Self, String> {
        let mut raw = Vec::new();
        fs::File::open(path).map_err(io)?.take(8193).read_to_end(&mut raw).map_err(io)?;
        if raw.len() > 8192 {
            return Err("oversize producer roster".into());
        }
        let rows: Vec<Row> = serde_json::from_slice(&raw).map_err(|e| format!("Flow roster: {e}"))?;
        let ids = rows
            .iter()
            .map(|r| decode_hex_exact("identity", &r.identity))
            .collect::<Result<Vec<Hash>, _>>()?;
        if !(1..=7).contains(&ids.len())
            || ids.iter().collect::<std::collections::BTreeSet<_>>().len() != ids.len()
            || ids.iter().any(|k| ed25519_dalek::VerifyingKey::from_bytes(k).is_err())
        {
            return Err("expected 1 to 7 distinct producer identities".into());
        }
        let stakes = rows.into_iter().map(|r| r.stake).collect();
        Ok(Self { ids, stakes })
    }

    fn root(&self) -> Hash {
        roster_root(&self.ids, &self.stakes)
    }

    fn rows(&self) -> Vec<Row> {
        self.ids
            .iter()
            .zip(&self.stakes)
            .map(|(id, &stake)| Row {
                identity: hex::encode(id),
                stake,
            })
            .collect()
    }

    fn check(&self, schedule: Shares, public: &Public) -> Result<flow_member::CheckedDeal, String> {
        flow_member::checked_deal(
            schedule,
            public.epoch(),
            self.ids.len(),
            &self.stakes,
            0,
            public.key(),
            public.checks(),
        )
    }
}

// Only logical header numbers appear here. No L1 settlement count, custody
// signing epoch or inbox position is inferred from the proof interval.
pub(super) fn successor(epoch: u64, first: u64, width: u64) -> Result<(u64, u64, u64), String> {
    let epoch = epoch.checked_add(1).ok_or("Flow epoch overflow")?;
    let first = first.checked_add(width).ok_or("Flow successor start overflow")?;
    let end = first.checked_add(width).ok_or("Flow successor end overflow")?;
    Ok((epoch, first, end))
}

/// An operator's in-memory observation of a completed exact reshare.
/// Only run_checked can produce one. A restart must supply it independently
/// of the staged files. Grant and finalized installation are separate.
#[cfg_attr(not(test), allow(dead_code, reason = "The standalone CLI drops the checked reshare"))]
pub(crate) struct CheckedReshare {
    step: Hash,
    from: Hash,
    to: Hash,
    parent: Hash,
    next: Hash,
    attempt: Hash,
    quorum: Vec<u16>,
    evidence: Evidence,
}

impl CheckedReshare {
    /// Reconnect the verified event to the consumer's own ledger and public
    /// records. The consumer separately authenticates the installed parent,
    /// execution history, grant and finalized inclusion.
    #[cfg_attr(not(test), allow(dead_code, reason = "Only the grant fixture checks the reshare"))]
    pub(crate) fn check(&self, m: &NetworkManifest, parent: &Public, successor: &Public) -> Result<Hash, String> {
        crate::config::profile_named(&m.profile)?;
        let (ids, stakes) = checked_roster(m)?;
        let roster = Roster { ids, stakes };
        let root = roster.root();
        let pool = m.genesis_pool.as_ref().ok_or("missing pool")?;
        if m.producers.is_none() || m.custody.is_some() || m.forced_windows.is_some()
            || m.execution.custody_room() || pool.zero_leak_clearing || m.handoff()?.epoch != 0
            || roster.stakes.contains(&0) || self.from != root || self.to != root
            || self.step != decode_hex_exact::<32>("step instance", &m.step_instance_hex)?
        {
            return Err("expected unchanged independent Flow owners, stakes and step".into());
        }
        panzk_zkvm::solana_squared::blind_seq::Committee::staked(
            m.handoff()?, &roster.ids, &roster.stakes, m.ticket_bits, &m.member_registrations()?,
        ).map_err(crate::book::why)?;
        let instance = m.vault_address()?;
        check_quorum(instance, parent, &self.quorum)?;
        let genesis = m.genesis_flow(pool)?.ok_or("missing genesis Flow key")?;
        let checks = genesis.checks.ok_or("missing genesis Flow checks")?;
        let width = m.vault_shares().first;
        let schedule = Shares { first: width, each: width };
        let old = roster.check(schedule, parent)?;
        let new = roster.check(schedule, successor)?;
        if old.seating.seats.iter().all(|&n| n == 1) || new.seating != old.seating
            || self.evidence.registrations.len() != roster.ids.len()
            || self.evidence.receipts.len() != successor.key().num_seats()
            || parent.key().matrix_seed != genesis.key.matrix_seed || parent.key().b_agg != genesis.key.b_agg
            || (parent.epoch() == 0 && (parent.key() != &genesis.key || parent.checks() != &checks))
            || successor.instance() != instance || parent.epoch().checked_add(1) != Some(successor.epoch())
            || parent.checks().first.checked_add(width) != Some(successor.checks().first)
            || self.parent != parent.digest() || self.next != successor.digest()
        {
            return Err("different weighted Flow reshare or interval".into());
        }
        // The native plan binds the expanded registrations and the ordered
        // old quorum. The successor digest covers the exact FLOWPUB1 bytes,
        // including collect's commitment to the admitted old seat packets.
        // Include the signed FLOWREG1 and FLOWOK01 commitments in their
        // respective physical and virtual orders. No transport key survives.
        let mut h = blake3::Hasher::new_derive_key("solana-squared/flow-checked-reshare/v1");
        for field in [instance, self.step, root, self.parent, self.next, self.attempt, self.evidence.plan] {
            h.update(&field);
        }
        h.update(&(self.quorum.len() as u64).to_le_bytes());
        for seat in &self.quorum {
            h.update(&seat.to_le_bytes());
        }
        for rows in [&self.evidence.registrations, &self.evidence.receipts] {
            h.update(&(rows.len() as u64).to_le_bytes());
            h.update(rows.as_flattened());
        }
        Ok(*h.finalize().as_bytes())
    }
}

impl Prepare {
    pub(super) fn run(self) -> Result<(), String> {
        self.run_checked().map(drop)
    }

    pub(super) fn run_checked(self) -> Result<Option<CheckedReshare>, String> {
        if self.attempt.trim().is_empty() || !self.network.is_file() {
            return Err("provide a fresh attempt name and a pinned local network.toml".into());
        }
        let mut manifest = NetworkManifest::load(&self.network)?;
        let (ids, stakes) = checked_roster(&manifest)?;
        let pool = manifest.genesis_pool.as_ref().ok_or("missing pool")?;
        if manifest.producers.is_none() || manifest.execution.custody_room() || pool.zero_leak_clearing {
            return Err("prepare requires standalone producer sum clearing".into());
        }
        let genesis = manifest.genesis_flow(pool)?.ok_or("missing genesis Flow key")?;
        let checks = genesis.checks.ok_or("missing genesis Flow checks")?;
        let instance = manifest.vault_address()?;
        let step = decode_hex_exact::<32>("step instance", &manifest.step_instance_hex)?;
        let pin = decode_hex_exact("pin", &self.pin)?;
        let old = Public::from_bytes(pin, &read_bounded(&self.previous)?).map_err(fault)?;
        check_quorum(instance, &old, &self.quorum)?;
        let initial = Roster { ids, stakes };
        let current = match &self.current_roster {
            Some(path) => Roster::read(path)?,
            None if old.epoch() == 0 => initial.clone(),
            None => return Err("supply the agreed --current-roster for the previous deal".into()),
        };
        if old.key().matrix_seed != genesis.key.matrix_seed
            || old.key().b_agg != genesis.key.b_agg
            || (old.epoch() == 0 && (current != initial || old.key() != &genesis.key || old.checks().to_bytes() != checks.to_bytes()))
        {
            return Err("parent differs from the pinned genesis roster or Flow key".into());
        }
        let next = self
            .next_roster
            .as_deref()
            .map(Roster::read)
            .transpose()?
            .unwrap_or_else(|| current.clone());
        let width = manifest.vault_shares().first;
        let schedule = Shares { first: width, each: width };
        let parent = current.check(schedule, &old)?;
        let (epoch, first, end) = successor(old.epoch(), old.checks().first, width)?;
        let seating = allocation(next.ids.len(), &next.stakes, true)?;
        let slots = deal_window(&seating, width, true)?;

        let identity = load_ed25519_signing_key(&self.identity)?;
        let id = identity.verifying_key().to_bytes();
        let owner = next.ids.iter().position(|&k| k == id);
        let selected = current
            .ids
            .iter()
            .position(|&k| k == id)
            .map(|i| parent.seating.of(i as u32))
            .filter(|r| r.clone().any(|s| self.quorum.binary_search(&(s as u16)).is_ok()));
        if owner.is_none() && selected.is_none() {
            return Err("identity neither selected to deal nor receiving".into());
        }
        if owner.is_some() != self.out_dir.is_some() || self.out_dir.as_ref().is_some_and(|dir| dir.exists()) {
            return Err("supply a new --out-dir exactly when receiving".into());
        }
        let dealer = match (&self.old_share, selected) {
            (Some(path), Some(range)) => Some(Role::Old(selected_deals(path, &old, &self.quorum, Some(range))?)),
            (None, None) => None,
            _ => return Err("supply --old-share exactly when selected to deal".into()),
        };
        let receiver = owner
            .map(|i| -> Result<_, String> { Ok(Role::New(i, Operator::new(identity, super::super::fresh_secret()?))) })
            .transpose()?;

        // Plan::new_seated already binds the parent digest, vault, interval,
        // selected old seats and expanded new registrations. Include both
        // exact physical tables even when rounding gives identical seat counts.
        let mut context = b"SSQ-FLOW-PREPARE-1".to_vec();
        context.extend(step);
        context.extend(current.root());
        context.extend(next.root());
        context.extend(self.attempt.as_bytes());
        let session = Session {
            instance,
            ids: next.ids.clone(),
            attempt: *blake3::hash(&context).as_bytes(),
            first,
            slots,
            seating,
            previous: Some((&old, self.quorum.clone())),
        };
        // Both sockets must register before the relay distributes the roster.
        // Join both before publishing any private material.
        let received = std::thread::scope(|scope| {
            let sender = dealer
                .map(|role| {
                    std::thread::Builder::new()
                        .stack_size(16 << 20)
                        .spawn_scoped(scope, || session.join(self.relay, role))
                        .map_err(io)
                })
                .transpose()?;
            let result = match receiver {
                Some(role) => session.join(self.relay, role),
                None => Ok(None),
            };
            if let Some(sender) = sender {
                sender.join().map_err(|_| "old Flow dealer stopped")??;
            }
            result
        })?;
        let Some(Received { public, owner, shares, evidence }) = received else { return Ok(None) };
        let candidate = next.check(schedule, &public)?;
        if public.epoch() != epoch
            || public.instance() != instance
            || public.key().matrix_seed != old.key().matrix_seed
            || public.key().b_agg != old.key().b_agg
            || candidate.seating != session.seating
        {
            return Err("wrong successor for this Flow deal".into());
        }

        let digest = public.digest();
        // This is an operator comparison aid, never an installation record.
        let description = serde_json::json!({
            "vault": hex::encode(instance), "stepInstance": hex::encode(step),
            "parent": {
                "epoch": old.epoch().to_string(), "digest": hex::encode(pin),
                "epochRef": hex::encode(parent.epoch_ref), "first": old.checks().first.to_string(),
                "endExclusive": first.to_string(), "rosterRoot": hex::encode(current.root()),
                "owners": current.rows(), "quorum": self.quorum,
            },
            "successor": {
                "epoch": epoch.to_string(), "digest": hex::encode(digest),
                "epochRef": hex::encode(candidate.epoch_ref), "first": first.to_string(),
                "endExclusive": end.to_string(), "rosterRoot": hex::encode(next.root()),
                "owners": next.rows(), "seating": session.seating,
            },
        });
        publish(self.out_dir.as_deref().ok_or("missing output directory")?, |dir| {
            store(&dir.join("keys"), owner, &session.seating, &shares)?;
            write_result(dir, &public, &mut manifest)?;
            fs::write(
                dir.join("flow.roster.json"),
                serde_json::to_vec(&next.rows()).map_err(|e| e.to_string())?,
            )
            .map_err(io)?;
            fs::write(dir.join("flow.next.json"), description.to_string()).map_err(io)
        })?;
        report_seats(&session.seating);
        println!(
            "Staged only. Flow epoch {epoch}, logical headers {first}..{end} (end exclusive), member {owner}. Compare and pin digest {} and roster {}. Activation requires separate ledger authorization.",
            hex::encode(digest),
            hex::encode(next.root())
        );
        Ok(Some(CheckedReshare {
            step,
            from: current.root(),
            to: next.root(),
            parent: old.digest(),
            next: digest,
            attempt: session.attempt,
            quorum: self.quorum,
            evidence,
        }))
    }
}
