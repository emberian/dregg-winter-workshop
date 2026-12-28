// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sequencer's local input to the owner proof producer. Only the public
//! proofs, member indices and binding digests go to disk. The signed opening
//! rows come from the existing proposal or the same members answering its
//! lock again. Neither a disk record nor an input seal authorizes payment.

use super::*;
use crate::anchor::Sealers;
use crate::book::Env;
use crate::core::flow::Deal;
use crate::durable::{MAX_PAYLOAD, Records};
use crate::slots::Seating;
use panzk_zkvm::solana_squared::flow_curve::FlowBatchAggregate;
use panzk_zkvm::solana_squared::flow_handover::ceremony::MAX_SEATS;
use panzk_zkvm::solana_squared::flow_share_proof::FlowShareProof;
use std::path::Path;

type Hash = [u8; 32];
const INVALID: &str = "inconsistent Flow opening evidence";

#[derive(Clone, Copy, PartialEq, Eq)]
struct Installed {
    epoch: u64,
    committee: Hash,
    reference: Hash,
}

impl Installed {
    fn of(env: &Env) -> Option<Self> {
        let pool = env.pool.as_ref()?;
        let (epoch, committee) = match env.custody_epoch() {
            Some(e) => (e.number(), e.keys().committee.root()),
            None => (env.roster.epoch, env.roster.members_root),
        };
        let reference = pool.flow_checks.as_ref()?.epoch_ref(epoch, pool.flow_key.as_ref()?);
        Some(Self { epoch, committee, reference })
    }
}

// Kept as a single entry at Deal::verify, including every seat after threshold.
pub(super) struct Contribution {
    pub(super) rows: Vec<FlowBatchShare>,
    proof: Option<Vec<u8>>,
    installed: Option<Installed>,
}

impl Contribution {
    pub(super) fn new(env: &Env, rows: Vec<FlowBatchShare>, proof: Option<Vec<u8>>) -> Self {
        Self { rows, proof, installed: Installed::of(env) }
    }
}

/// Material supplied by the checked flight, never decoded from a receipt.
struct Opening<'a> {
    installed: Installed,
    seq: u64,
    batch: Digest,
    seal: &'a AnchorSeal,
    sum: &'a FlowBatchAggregate,
    public: &'a [wire::HexBytes],
    deal: Deal<'a>,
    seating: &'a Seating,
    by: &'a Sealers,
}

impl Opening<'_> {
    fn binding(&self) -> Result<Hash, String> {
        let checks = self.deal.proofs(self.seq)?.ok_or(INVALID)?;
        if self.seal.log_seq != self.seq
            || checks.epoch_ref(self.installed.epoch, self.deal.key) != self.installed.reference
            || self.public.len() <= self.deal.key.sharing_degree()
            || self.public.len() > self.deal.key.num_seats()
        {
            return Err(INVALID.into());
        }
        let mut h = blake3::Hasher::new_derive_key("solana-squared.owner-flow-evidence/v1");
        // The header's epoch can cover several custody windows. Bind both.
        h.update(&self.batch).update(&self.seal.to_bytes());
        h.update(&self.installed.epoch.to_le_bytes()).update(&self.installed.committee)
            .update(&self.installed.reference);
        // A share proof alone does not identify W, the order count or the
        // ordered admission list. The seal binds the exact locked input bytes.
        h.update(&self.sum.to_bytes());
        for row in self.public {
            if !row.canonical() || row.len() != FlowBatchShare::WIRE_BYTES {
                return Err(INVALID.into());
            }
            h.update(row);
        }
        Ok(h.finalize().into())
    }

    fn encode(&self, accepted: &BTreeMap<u32, Contribution>) -> Result<Vec<u8>, String> {
        let mut w = BinWriter::new();
        w.fixed(&self.binding()?);
        let mut rows = self.public.iter();
        for (&member, x) in accepted {
            if x.installed != Some(self.installed) || x.rows.is_empty()
                || !x.rows.iter().all(|r| rows.next().is_some_and(|b| &**b == r.to_bytes().as_slice()))
            {
                return Err(INVALID.into());
            }
            w.u32(member);
            w.bytes(x.proof.as_deref().ok_or(INVALID)?);
        }
        if rows.next().is_some() || w.0.len() > MAX_PAYLOAD {
            return Err(INVALID.into());
        }
        Ok(w.finish())
    }

    // Check every seat again, in place. Never reorder by a field of the
    // receipt, trust an old verification result, or search a subset.
    fn verified(&self, record: &[u8]) -> Result<Vec<FlowShareProof>, String> {
        let (binding, groups) = parse(record).ok_or(INVALID)?;
        if self.binding()? != binding || !self.by.reached(groups.iter().map(|g| g.0)) {
            return Err(INVALID.into());
        }
        let mut shares = Vec::new();
        let mut proofs = Vec::new();
        for (member, proof) in groups {
            let n = self.seating.of(member).len();
            let rows = self.public.get(shares.len()..shares.len() + n).ok_or(INVALID)?;
            let mut raw = Vec::with_capacity(n * FlowBatchShare::WIRE_BYTES);
            for row in rows {
                raw.extend_from_slice(row);
            }
            // Deal checks nonempty range, exact lengths, signatures, seat
            // order, sequence, venue, proof window and each proof on this sum.
            let checked = self.deal.verify(member, self.seq, self.sum, &raw, Some(proof))?;
            for p in proof.chunks_exact(proof.len() / checked.len()) {
                proofs.push(FlowShareProof::from_bytes(p).map_err(|_| INVALID)?);
            }
            shares.extend(checked);
        }
        if shares.len() != self.public.len() || proofs.len() != shares.len() {
            return Err(INVALID.into());
        }
        reconstruct_excess_demand(self.deal.key, self.sum, self.seq, &shares).map_err(|_| INVALID)?;
        Ok(proofs)
    }
}

fn parse(bytes: &[u8]) -> Option<(Hash, Vec<(u32, &[u8])>)> {
    if bytes.len() > MAX_PAYLOAD {
        return None;
    }
    let mut r = BinReader::new(bytes);
    let binding = r.fixed()?;
    let mut groups = Vec::new();
    while !r.is_empty() {
        let member = r.u32()?;
        let proof = r.slice(MAX_PAYLOAD)?;
        if member as usize >= MAX_SEATS || proof.is_empty()
            || groups.last().is_some_and(|&(prev, _)| prev >= member)
        {
            return None;
        }
        groups.push((member, proof));
    }
    (!groups.is_empty()).then_some((binding, groups))
}

pub(super) struct Journal {
    records: Records,
    pending: BTreeMap<u64, Vec<u32>>,
    unsure: bool,
}

impl Journal {
    pub(super) fn owner(env: &Env) -> bool {
        env.proved && env.claimless && env.custody_room && !env.keeps_caps()
            && env.pool.as_ref().is_some_and(|p| !p.zero_leak_clearing)
    }

    pub(super) fn for_owner(env: &Env, wal: &Path, from: u64) -> Result<Option<Self>, String> {
        if env.seated.is_none() || !Self::owner(env) {
            return Ok(None);
        }
        Self::open(wal, from).map(Some)
    }

    fn open(wal: &Path, from: u64) -> Result<Self, String> {
        use std::os::unix::fs::{DirBuilderExt as _, PermissionsExt as _};
        let dir = wal.join("owner-flow");
        match std::fs::DirBuilder::new().mode(0o700).create(&dir) {
            Err(e) if e.kind() != std::io::ErrorKind::AlreadyExists => return Err(why(e)),
            _ => {}
        }
        let meta = dir.symlink_metadata().map_err(why)?;
        if !meta.is_dir() || meta.permissions().mode() & 0o077 != 0 {
            return Err("owner Flow evidence requires a private directory".into());
        }
        let records = Records::open(&dir).map_err(why)?;
        let mut pending = BTreeMap::new();
        for name in records.names().map_err(why)? {
            let seq = name.parse::<u64>().map_err(|_| INVALID)?;
            if name != seq.to_string() {
                return Err(INVALID.into());
            }
            if seq < from {
                records.remove(&name).map_err(why)?;
                continue;
            }
            // Only a hint for which checked replies to wait for. No proof
            // leaves here until verified against the original locked batch.
            let bytes = records.get(&name).map_err(why)?.ok_or(INVALID)?;
            let (_, groups) = parse(&bytes).ok_or(INVALID)?;
            pending.insert(seq, groups.iter().map(|g| g.0).collect());
        }
        Ok(Self { records, pending, unsure: false })
    }

    pub(super) fn members(&self, seq: u64) -> Option<&[u32]> {
        self.pending.get(&seq).map(Vec::as_slice)
    }

    // The sequencer has durably advanced its ledger past these batches.
    pub(super) fn forget_before(&mut self, from: u64) -> Result<(), String> {
        while let Some((&seq, _)) = self.pending.first_key_value().filter(|x| *x.0 < from) {
            self.records.remove(&seq.to_string()).map_err(why)?;
            self.pending.remove(&seq);
        }
        Ok(())
    }

    fn proofs(&mut self, opening: &Opening<'_>, accepted: Option<&BTreeMap<u32, Contribution>>) -> Result<Vec<FlowShareProof>, String> {
        if self.unsure {
            return Err("reopen Flow evidence after an interrupted write".into());
        }
        let name = opening.seq.to_string();
        if self.pending.contains_key(&opening.seq) {
            let bytes = self.records.get(&name).map_err(why)?.ok_or(INVALID)?;
            return opening.verified(&bytes);
        }
        // An already opened proposal with no receipt is not evidence.
        let accepted = accepted.ok_or("missing Flow share proofs")?;
        let bytes = opening.encode(accepted)?;
        let proofs = opening.verified(&bytes)?;
        self.unsure = true;
        self.records.put(&name, &bytes).map_err(why)?;
        self.unsure = false;
        self.pending.insert(opening.seq, accepted.keys().copied().collect());
        Ok(proofs)
    }

    pub(super) fn check_opening(&mut self, c: &Common, f: &Flight, seq: u64) -> Result<Vec<FlowShareProof>, String> {
        let p = &f.public;
        let b = &f.p.blind;
        let inputs = p.inputs();
        let digest = PublicPart::digest(&inputs);
        let named = match &c.chain {
            Some(k) => k.block(seq).is_some_and(|block| block.public == digest && block.names(b)),
            None => digest == b.public,
        };
        if !named || b.lane.seq != seq || f.root != b.root() || p.flow_clearing_hex.is_some() {
            return Err(INVALID.into());
        }
        let com = c.committee_of(b.lane.epoch).ok_or(INVALID)?;
        match &c.chain {
            Some(k) => {
                let (lock, above) = k.lock_of(seq).ok_or(INVALID)?;
                com.locks(&lock, b, &above).map_err(why)?;
            }
            None => com.locks(f.p.lock.as_ref().ok_or(INVALID)?, b, &[]).map_err(why)?,
        }
        c.env.check_custody_inputs(seq, p)?;
        c.env.custody_flow_at(seq)?;
        let deal = c.flow_at(seq, true)?;
        let installed = Installed::of(&c.env).ok_or(INVALID)?;
        let seating = c.env.pool.as_ref().and_then(|p| p.flow_seating.as_ref()).ok_or(INVALID)?;
        let by = c.sealers(c.header_before(seq))?;
        let seal = batch_seal(&c.env.instance, seq, &inputs)?;
        let restored;
        let (sum, cert, accepted) = match &f.sealed {
            Some(s) if s.signed == seal => (s.of.sum.as_deref(), s.seal.as_ref().map(|x| &x.0), Some(&s.shares)),
            Some(_) => return Err(INVALID.into()),
            None => {
                // A compacted proposal already contains the signed rows.
                restored = Inputs::read(&c.env, c.tickets.as_deref(), seq, &inputs)?;
                (restored.sum.as_deref(), f.p.shows.seal.as_ref(), None)
            }
        };
        by.check(cert.ok_or(INVALID)?, &seal)?;
        let opening = Opening {
            installed, seq, batch: f.root, seal: &seal, sum: sum.ok_or(INVALID)?,
            public: &p.flow_shares_hex, deal, seating, by: &by,
        };
        self.proofs(&opening, accepted)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cli::{KeygenOptions, generate_cluster_configs};
    use crate::core::{NodeCore, NodeIn, flow, wish};
    use crate::durable::Step;
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowOrderSpec, FlowSide, encrypt_flow_limit_order, flow_escrow_app_tag, sum_flow_batch},
        flow_keeper::{FlowPayee, flow_terms},
        flow_share_proof::verify_flow_share,
    };
    use std::os::unix::fs::PermissionsExt as _;

    // Exercise the member and sequencer on a real encrypted aggregate.
    // This fixture tests share admission only, not a spend or settlement.
    #[test]
    fn weighted_rows_survive_interrupted_production_in_exact_order() {
        // Several intact aggregates and three ciphertexts also have to
        // fit when the wider sequencer gate uses the default test stack.
        std::thread::Builder::new().stack_size(64 << 20).spawn(weighted).unwrap().join().unwrap();
    }

    fn weighted() {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            producers: vec![30, 25, 20, 15, 10], seats: 20, tickets: 256,
            max_seqs: 2, first_epoch: Some(2), max_rounds: 1, ticket_bits: 1,
            ..KeygenOptions::new(dir.path().join("network"))
        }).unwrap();
        let cfg = RoleConfig::load(&made.producers[0]).unwrap();
        let mut node = NodeCore::open(&cfg, &made.manifest).unwrap();
        node.handle(NodeIn::L1Observed(wish::synth_l1(&node.common, 10, 15))).unwrap();
        node.common.weigh().unwrap();
        let c = &node.common;
        let seq = 0;
        let deal = c.flow_at(seq, true).unwrap();
        let pool = c.env.pool.as_ref().unwrap();
        let seating = pool.flow_seating.as_ref().unwrap();
        assert!(seating.of(0).len() > 1);
        let venue = panzk_zkvm::solana_squared::shielded_amm::flow_venue(&pool.shielded);
        let orders = [1u8, 2, 3].map(|i| {
            let spec = FlowOrderSpec { side: FlowSide::Buy, lot_qty: 55, limit_tick: 60 };
            let payee = FlowPayee { money_owner: [1; 32], goods_owner: [2; 32], salt: [i; 24] };
            let note = DrgPool5Note {
                amount: 55, owner_root: [4; 32], asset_id: [5; 32], salt: [i; 24],
                app_tag: flow_escrow_app_tag(&venue, &flow_terms(&spec, &payee), 1),
            };
            encrypt_flow_limit_order(deal.key, venue, spec, 1, note, payee, &[i; 32]).unwrap().0
        });
        let sum = sum_flow_batch(&orders);
        let notes: Vec<_> = orders.iter().map(|o| o.escrow_note_cm).collect();
        let inputs = orders.iter().flat_map(|o| o.to_bytes()).collect::<Vec<_>>();
        let signed = batch_seal(&c.env.instance, seq, &inputs).unwrap();
        let (b, _) = BlindBatch::new(c.com.lane(seq, 0), [0; 50], 0, vec![], vec![], PublicPart::digest(&inputs)).unwrap();
        let mut s = Sealed {
            of: Inputs { sum: Some(Box::new(sum.clone())), orders: notes.clone(), notes: vec![], envelopes: vec![] },
            signed, votes: SealVotes::default(), seal: None, told: BTreeSet::new(), shares: BTreeMap::new(),
            given: BTreeMap::new(), opening: TicketOpenings::default(), zero_leak_mode: false,
            sealed_voters: BTreeSet::new(), zero_leak: None, zero_leak_last_msg: None, zero_leak_cert: None,
            zero_leak_faulted: BTreeSet::new(), zero_leak_retries: 0,
        };
        let mut expected = BTreeMap::new();
        // Arrival order differs from physical member and seat order.
        for member in [3u32, 1, 2, 0] {
            let path = made.keys_dir.join(format!("committee-{member}.flow.key"));
            let holder = flow::read_flow(&path, member, &deal).unwrap();
            let (mut wal, _) = Wal::open(&dir.path().join(format!("member-{member}"))).unwrap();
            let (raw, proof) = holder.give_share(&deal, &mut wal, &mut ReplayState::default(),
                seq, signed.inputs_root, &sum, &notes).unwrap();
            let proof = proof.unwrap();
            let cfg = RoleConfig::load(&made.committee[member as usize]).unwrap();
            let key = load_ed25519_signing_key(cfg.secret_key_file.unwrap()).unwrap();
            let vote = AnchorVote::Ed25519 {
                seat: member as u16, voter_pk: key.verifying_key().to_bytes(),
                sig: key.sign(&signed.to_bytes()).to_bytes(),
            };
            let response = |proof| Gave { seal: Some(vote.to_bytes()), share: Some(raw.clone()), proof, tickets: None };
            if member == 0 {
                let mut bad = proof.clone();
                *bad.last_mut().unwrap() ^= 1;
                assert!(Sequencer::counts(c, &mut s, seq, member, response(Some(bad))).is_err());
                assert!(Sequencer::counts(c, &mut s, seq, member, response(None)).is_err());
                assert!(!s.shares.contains_key(&member));
                assert!(Sequencer::opens_sum(c, &s, seq, None).unwrap().is_none());
            }
            Sequencer::counts(c, &mut s, seq, member, response(Some(proof.clone()))).unwrap();
            expected.insert(member, proof);
        }
        let public = Sequencer::opens_sum(c, &s, seq, None).unwrap().unwrap();
        assert!(public.len() > deal.key.sharing_degree() + 1);
        let by = c.sealers(c.header_before(seq)).unwrap();
        by.check(&s.seal.as_ref().unwrap().0, &signed).unwrap();
        let installed = Installed::of(&c.env).unwrap();
        let mut opening = Opening {
            installed, seq, batch: b.root(), seal: &signed, sum: &sum,
            public: &public, deal, seating, by: &by,
        };
        let mut j = Journal::open(dir.path(), seq).unwrap();
        assert!(j.proofs(&opening, None).is_err());
        j.records.stop_after(Step::Written);
        assert!(j.proofs(&opening, Some(&s.shares)).is_err());
        drop(j);
        let mut j = Journal::open(dir.path(), seq).unwrap();
        assert!(j.members(seq).is_none() && j.proofs(&opening, None).is_err());
        j.records.stop_after(Step::Renamed);
        assert!(j.proofs(&opening, Some(&s.shares)).is_err());
        assert!(j.proofs(&opening, Some(&s.shares)).is_err());
        drop(j);
        let mut j = Journal::open(dir.path(), seq).unwrap();
        let ids = j.members(seq).unwrap().to_vec();
        assert_eq!(ids, [0, 1, 2, 3]);
        // A different quorum cannot silently replace the last accepted row.
        let last = s.shares.remove(&3).unwrap();
        assert!(Sequencer::opens_sum(c, &s, seq, None).unwrap().is_some());
        assert!(Sequencer::opens_sum(c, &s, seq, Some(&ids)).unwrap().is_none());
        s.shares.insert(3, last);
        assert_eq!(Sequencer::opens_sum(c, &s, seq, Some(&ids)).unwrap().unwrap(), public);
        let proofs = j.proofs(&opening, None).unwrap();
        assert_eq!(proofs.len(), public.len());
        assert!(proofs.iter().flat_map(FlowShareProof::to_bytes).eq(expected.into_values().flatten()));
        for (p, row) in proofs.iter().zip(&public) {
            assert!(verify_flow_share(opening.deal.proofs(seq).unwrap().unwrap(), &sum,
                &FlowBatchShare::from_bytes(row).unwrap(), p));
        }
        let path = dir.path().join("owner-flow/0");
        assert_eq!(path.metadata().unwrap().permissions().mode() & 0o777, 0o600);
        let bytes = j.records.get("0").unwrap().unwrap();
        assert_eq!(bytes.len(), 32 + 8 * ids.len() + proofs.iter().map(|p| p.to_bytes().len()).sum::<usize>());
        assert!(!bytes.windows(8).any(|s| s == b"FLOWSHR1" || s == b"FLOWAGG1"));

        let mut swapped = public.clone();
        swapped.swap(0, 1);
        opening.public = &swapped;
        assert!(j.proofs(&opening, None).is_err());
        opening.public = &public;
        opening.installed.committee[0] ^= 1;
        assert!(j.proofs(&opening, None).is_err());
        opening.installed = installed;
        opening.installed.epoch += 1;
        assert!(j.proofs(&opening, None).is_err());
        opening.installed = installed;
        opening.installed.reference[0] ^= 1;
        assert!(j.proofs(&opening, None).is_err());
        opening.installed = installed;
        opening.batch[0] ^= 1;
        assert!(j.proofs(&opening, None).is_err());
        opening.batch = b.root();
        let changed = AnchorSeal { inputs_root: [1; 32], ..signed };
        opening.seal = &changed;
        assert!(j.proofs(&opening, None).is_err());
        opening.seal = &signed;
        let mut other = sum.clone();
        other.w_sum[0][0] ^= 1;
        opening.sum = &other;
        assert!(j.proofs(&opening, None).is_err());
        opening.sum = &sum;
        opening.seq += 1;
        assert!(opening.verified(&bytes).is_err());
        opening.seq = seq;

        // Valid disk framing, two complete proofs swapped within one
        // member. Rechecking the actual proofs must reject this record.
        let mut bad = bytes.clone();
        let width = proofs[0].to_bytes().len();
        bad[40..40 + 2 * width].rotate_left(width);
        j.records.put("0", &bad).unwrap();
        assert!(j.proofs(&opening, None).unwrap_err().contains("invalid Flow share proof"));
        j.records.put("0", &bytes[..bytes.len() - 1]).unwrap();
        assert!(j.proofs(&opening, None).is_err());
        j.records.remove("0").unwrap();
        assert!(j.proofs(&opening, Some(&s.shares)).is_err());
        drop(j);
        let mut j = Journal::open(dir.path(), seq).unwrap();
        assert!(j.proofs(&opening, Some(&s.shares)).unwrap() == proofs);
        j.forget_before(seq + 1).unwrap();
        assert!(!path.exists() && j.proofs(&opening, None).is_err());
    }
}

// Drive the owner producer's recursive-order fixture through a real input
// lock and restart. The recursive path supplies its own aggregate and
// verifies the individual orders and transaction in owner_flow::witness.
// Ordinary input admission must still refuse these spends.
#[cfg(all(test, feature = "litesvm-backend"))]
impl crate::core::NodeCore {
    pub(crate) fn reopen_owner(
        made: &crate::cli::GeneratedCluster, state: &DeskState, public: &PublicPart,
        sum: &FlowBatchAggregate, proofs: &[FlowShareProof],
    ) -> Result<(Env, Vec<FlowShareProof>), String> {
        use crate::core::Role;
        use ed25519_dalek::Signer as _;

        let (manifest, install) = made.owner_genesis();
        let cfg = RoleConfig::load(&made.sequencer)?;
        let open = || -> Result<Self, String> {
            let mut node = Self::open(&cfg, &manifest)?;
            install(&mut node.common.env)?;
            Ok(node)
        };
        let mut node = open()?;
        let c = &node.common;
        let seq = state.seq;
        let inputs = public.inputs();
        c.env.check_custody_inputs(seq, public)?;
        assert!(Inputs::read(&c.env, c.tickets.as_deref(), seq, &inputs).is_err());
        let signed = batch_seal(&c.env.instance, seq, &inputs)?;
        let lane = c.com.lane(seq, 0);
        let (blind, availability) = BlindBatch::new(lane, [0; 50], 0, vec![], vec![], PublicPart::digest(&inputs)).map_err(why)?;
        let ballot = Ballot { lane: lane.into(), phase: Phase::Precommit, batch: blind.root() };
        let mut votes = vec![];
        let mut replies = vec![];
        let seating = c.env.pool.as_ref().and_then(|p| p.flow_seating.as_ref()).ok_or(INVALID)?;
        assert_eq!(seating.seats, vec![1; made.committee.len()]);
        assert_eq!(proofs.len(), public.flow_shares_hex.len());
        for (row, proof) in public.flow_shares_hex.iter().zip(proofs).rev() {
            let seat = FlowBatchShare::from_bytes(row).map_err(why)?.seat;
            let config = RoleConfig::load(&made.committee[seat as usize])?;
            let member = Self::open(&config, &manifest)?;
            let Role::Committee(s) = &member.of else { return Err(INVALID.into()) };
            votes.extend(s.sign_ballot(lane.epoch, ballot));
            let key = load_ed25519_signing_key(config.secret_key_file.ok_or(INVALID)?)?;
            let vote = AnchorVote::Ed25519 {
                seat, voter_pk: key.verifying_key().to_bytes(), sig: key.sign(&signed.to_bytes()).to_bytes(),
            };
            replies.push((u32::from(seat), vote.to_bytes(), row.to_vec(), proof.to_bytes()));
        }
        let lock = BlindCert::gather(&c.com, ballot, &votes).map_err(why)?;
        c.com.locks(&lock, &blind, &[]).map_err(why)?;
        let logged = Proposal {
            round: 0, blind, availability, public: inputs.into(), shows: Shows::default(), polka: None, lock: Some(lock),
        }.to_bytes()?;
        let flight = |c: &Common, prior: Option<&[u32]>| -> Result<Flight, String> {
            let p = Proposal::from_bytes(&logged).ok_or(INVALID)?;
            let mut f = Sequencer::flight(c, p, public.clone(), None, vec![])?;
            let mut s = Sealed {
                of: Inputs { sum: Some(Box::new(sum.clone())), orders: public.summed(), notes: vec![], envelopes: vec![] },
                signed, votes: SealVotes::default(), seal: None, told: BTreeSet::new(), shares: BTreeMap::new(),
                given: BTreeMap::new(), opening: TicketOpenings::default(), zero_leak_mode: false,
                sealed_voters: BTreeSet::new(), zero_leak: None, zero_leak_last_msg: None, zero_leak_cert: None,
                zero_leak_faulted: BTreeSet::new(), zero_leak_retries: 0,
            };
            for (member, seal, share, proof) in &replies {
                Sequencer::counts(c, &mut s, seq, *member, Gave {
                    share: Some(share.clone()), proof: Some(proof.clone()), seal: Some(seal.clone()), tickets: None,
                })?;
            }
            let rows = Sequencer::opens_sum(c, &s, seq, prior)?.ok_or(INVALID)?;
            assert_eq!(rows, public.flow_shares_hex);
            f.public.flow_shares_hex = rows;
            f.sealed = Some(s);
            Ok(f)
        };
        let Role::Sequencer(s) = &mut node.of else { return Err(INVALID.into()) };
        let j = s.flow_evidence.as_mut().ok_or(INVALID)?;
        let mut f = flight(c, None)?;
        let lock = f.p.lock.take();
        assert!(j.check_opening(c, &f, seq).is_err());
        f.p.lock = lock;
        assert_eq!(j.check_opening(c, &f, seq)?, proofs);
        drop(node);

        let mut node = open()?;
        let c = &node.common;
        let Role::Sequencer(s) = &mut node.of else { return Err(INVALID.into()) };
        let j = s.flow_evidence.as_mut().ok_or(INVALID)?;
        let mut f = flight(c, Some(j.members(seq).ok_or(INVALID)?))?;
        f.public.flow_items.swap(0, 1);
        assert!(j.check_opening(c, &f, seq).is_err());
        f.public.flow_items.swap(0, 1);
        f.public.flow_shares_hex.swap(0, 1);
        assert!(j.check_opening(c, &f, seq).is_err());
        f.public.flow_shares_hex.swap(0, 1);
        let restored = j.check_opening(c, &f, seq)?;
        assert_eq!(restored, proofs);
        Ok((node.common.env, restored))
    }
}
