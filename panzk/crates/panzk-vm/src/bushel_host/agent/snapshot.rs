//! Owner-local agent section of the agent snapshot (`AGENT_MAGIC`). The caller must authenticate the
//! checkpoint. Rechecking parked evidence cannot authenticate a pending
//! reservation, its grant, or a mailbox against the journal. Maps have a
//! canonical order and expiry buckets are derived on restore.

use super::super::snapshot::{count, get_blob, get_count, put_blob};
use super::{
    AgentPendingForm, AgentSlot, AgentTable, BTreeMap, BTreeSet, BushelHost, CallAuthenticator,
    Digest50, FloorChecker, ToolCallSpec, ToolKernels, UmemBoundary, cell_target, target_cell,
};
use crate::agent_continuation::{ParkedAnswer, ToolEvidence};
use crate::spined::{Dec, SpinedError, get_table, put_table, put_u64};

impl AgentTable {
    fn valid_for<A: CallAuthenticator, F: FloorChecker>(&self, host: &BushelHost<A, F>) -> bool {
        self.slots.iter().all(|(&target, slot)| {
            let Some(cell) = target_cell(target) else { return false };
            host.classes.contains_key(&target.bushel)
                && host.anchors.contains_key(&cell)
                && !host.tabs.contains_key(&cell)
                && !host.class_instances.contains_key(&cell)
                && !host.peer_cohorts.contains_key(&cell)
                && slot
                    .handlers
                    .keys()
                    .chain(slot.parked.keys())
                    .all(|id| slot.pending_holes.contains_key(id))
                && slot.grants.keys().all(|id| {
                    slot.pending_holes
                        .get(id)
                        .is_some_and(|f| f.bounds.is_some())
                })
                && slot.pending_holes.iter().all(|(id, form)| {
                    // The captured boundary and expiry describe the original
                    // suspension. Siblings and time may have advanced since.
                    let registered = match &form.spec {
                        ToolCallSpec::Kernel { kernel, .. } => {
                            self.kernels.region(kernel).is_some()
                        }
                        ToolCallSpec::ChainedLearning { kernel, .. } => {
                            self.kernels.chain(kernel).is_some()
                        }
                        _ => true,
                    };
                    form.target() == target
                        && form.owner == slot.owner
                        && form.digest() == *id
                        && !slot.resumed.contains(id)
                        && form.parent.is_none_or(|p| slot.resumed.contains(&p))
                        && form.bounds.is_some() == form.membrane_vk.is_some()
                        && (form.bounds.is_none()
                            || form.profile == host.zk_profile)
                        && registered
                })
        })
    }

    pub(in crate::bushel_host) fn put_snapshot<A: CallAuthenticator, F: FloorChecker>(
        &self,
        host: &BushelHost<A, F>,
        out: &mut Vec<u8>,
    ) -> Result<(), SpinedError> {
        if !self.valid_for(host) {
            return Err(SpinedError::Unencodable("inconsistent agent state"));
        }
        let registry = self
            .kernels
            .registry_bytes(&self.twist_vks)
            .map_err(|_| SpinedError::Unencodable("agent verifier registry"))?;
        put_blob(out, &registry);
        count(out, self.slots.len());
        for (&target, slot) in &self.slots {
            let (class, instance) = target_cell(target).ok_or(SpinedError::Unencodable("agent slot off the host"))?;
            for word in [class, instance, slot.owner, slot.mailbox_bits] {
                put_u64(out, word);
            }
            let boundary = slot
                .boundary
                .to_wire_bytes()
                .map_err(|_| SpinedError::Unencodable("agent boundary"))?;
            put_blob(out, &boundary);
            count(out, slot.resumed.len());
            for id in &slot.resumed {
                out.extend_from_slice(id);
            }
            count(out, slot.pending_holes.len());
            for (id, form) in &slot.pending_holes {
                out.extend_from_slice(id);
                let bytes = form
                    .to_wire_bytes()
                    .map_err(|_| SpinedError::Unencodable("pending form"))?;
                put_blob(out, &bytes);
                // A parked reply may await a handler in the next version.
                put_table(out, slot.handlers.get(id).copied().as_slice());
                // A missing grant stays missing. A historical digest may
                // differ from today's revoked or replaced capability.
                let grant = slot.grants.get(id);
                out.push(u8::from(grant.is_some()));
                if let Some(pin) = grant {
                    out.extend_from_slice(pin);
                }
                let parked = slot.parked.get(id);
                out.push(u8::from(parked.is_some()));
                if let Some(evidence) = parked {
                    let bytes = evidence.evidence()
                        .to_wire_bytes()
                        .map_err(|_| SpinedError::Unencodable("parked evidence"))?;
                    put_blob(out, &bytes);
                }
            }
        }
        Ok(())
    }

    pub(in crate::bushel_host) fn read_snapshot<A: CallAuthenticator, F: FloorChecker>(
        host: &BushelHost<A, F>,
        d: &mut Dec<'_>,
    ) -> Result<Self, SpinedError> {
        let (kernels, twist_vks) = ToolKernels::from_registry_bytes(get_blob(d)?)
            .map_err(|_| SpinedError::Malformed("agent verifier registry"))?;
        let mut agents = Self {
            kernels,
            twist_vks,
            slots: BTreeMap::new(),
        };
        let n = get_count(d, 56)?;
        for _ in 0..n {
            let target = cell_target(d.u64()?, d.u64()?);
            if agents
                .slots
                .last_key_value()
                .is_some_and(|(prev, _)| *prev >= target)
            {
                return Err(SpinedError::Malformed("agent target order"));
            }
            let owner = d.u64()?;
            let mailbox_bits = d.u64()?;
            let boundary = UmemBoundary::from_wire_bytes(get_blob(d)?)
                .map_err(|_| SpinedError::Malformed("agent boundary"))?;
            let mut resumed = BTreeSet::new();
            let resumed_count = get_count(d, 50)?;
            for _ in 0..resumed_count {
                let id: Digest50 = d.arr()?;
                if resumed.last().is_some_and(|prev| *prev >= id) {
                    return Err(SpinedError::Malformed("resumed agent call order"));
                }
                resumed.insert(id);
            }
            let mut slot = AgentSlot {
                owner,
                mailbox_bits,
                boundary,
                resumed,
                pending_holes: BTreeMap::new(),
                expiry_buckets: BTreeMap::new(),
                handlers: BTreeMap::new(),
                grants: BTreeMap::new(),
                parked: BTreeMap::new(),
            };
            let pending_count = get_count(d, 50 + 8 + 4 + 2)?;
            for _ in 0..pending_count {
                let id: Digest50 = d.arr()?;
                if slot
                    .pending_holes
                    .last_key_value()
                    .is_some_and(|(prev, _)| *prev >= id)
                {
                    return Err(SpinedError::Malformed("pending agent call order"));
                }
                let form = AgentPendingForm::from_wire_bytes(get_blob(d)?)
                    .map_err(|_| SpinedError::Malformed("pending form"))?;
                if id != form.digest() || slot.resumed.contains(&id) {
                    return Err(SpinedError::Malformed(
                        "pending agent call commitment or status",
                    ));
                }
                match get_table(d)?.as_slice() {
                    [] => (),
                    [handler] => {
                        slot.handlers.insert(id, *handler);
                    }
                    _ => return Err(SpinedError::Malformed("multiple handlers for pending call")),
                }
                if d.flag()? {
                    slot.grants.insert(id, d.arr()?);
                }
                if d.flag()? {
                    let evidence = ToolEvidence::from_wire_bytes(get_blob(d)?)
                        .map_err(|_| SpinedError::Malformed("parked evidence"))?;
                    let checked = ParkedAnswer::verify(&form, evidence, &agents.kernels).map_err(
                        |_| SpinedError::Malformed("parked evidence disagrees with pending call"),
                    )?;
                    slot.parked.insert(id, checked);
                }
                slot.restore_hole(id, form);
            }
            agents.slots.insert(target, slot);
        }
        if agents.snapshot_is_empty() || !agents.valid_for(host) {
            return Err(SpinedError::Malformed("inconsistent agent snapshot"));
        }
        Ok(agents)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bushel_host::{AnchorSlot, AnchorView, META_BUSHEL_ID, MethodEntry};
    use crate::co_receipt::HolePredicate;
    use crate::prefix_umem::BitPrefix;
    use crate::spined::SpinedGenesis;

    #[test]
    fn agent_snapshot_reopens_pending_siblings_and_rebuilds_expiry() {
        let mut genesis = SpinedGenesis::new([19; 32], 7);
        genesis.nft_depth = 6;
        genesis.tct_log2_capacity = 8;
        let fresh = genesis.build_host().unwrap();
        let base = fresh.bushel_host();
        let legacy = base.snapshot_bytes().unwrap();
        assert_eq!(&legacy[..8], crate::bushel_host::snapshot::MAGIC);
        let mut host = base.clone();
        let target = (META_BUSHEL_ID, 87);
        let parent = [0x83u8; 50];
        let handler = MethodEntry {
            selector: 47,
            circuit: [0x29; 50],
            confluent: false,
            reads_era: true,
        };
        let captured = UmemBoundary::genesis([0x72; 50]);
        let make = |i: u8, expiry| AgentPendingForm {
            owner: 7,
            bushel_id: target.0,
            instance_id: target.1,
            pre_boundary: captured.clone(),
            tool_use_id: vec![i],
            spec: ToolCallSpec::ModelReceipt {
                channel: [1; 32],
                model_id: 2,
                seq: i as u64,
                query_root: [3; 32],
                mldsa44_pk_hash: [4; 32],
            },
            result_cell: BitPrefix::from_bits([true, i == 1]),
            membrane_vk: None,
            hole_predicate: HolePredicate::default(),
            bounds: None,
            expiry_era: Some(expiry),
            parent: Some(parent),
            profile: host.zk_profile,
        };
        let first = make(1, 20);
        let second = make(2, 130);
        let (h1, h2) = (first.digest(), second.digest());
        let mut slot = AgentSlot {
            owner: 7,
            boundary: captured.debited(1).unwrap(),
            mailbox_bits: 5,
            resumed: BTreeSet::from([parent]),
            expiry_buckets: BTreeMap::new(),
            pending_holes: BTreeMap::new(),
            parked: BTreeMap::new(),
            handlers: BTreeMap::from([(h2, handler)]),
            grants: BTreeMap::new(),
        };
        slot.restore_hole(h1, first);
        slot.restore_hole(h2, second.clone());
        host.anchors.insert(target, AnchorSlot::default());
        host.agents.slots.insert(cell_target(target.0, target.1), slot);

        let bytes = host.snapshot_bytes().unwrap();
        assert_eq!(&bytes[..8], crate::bushel_host::snapshot::AGENT_MAGIC);
        let mut restored = BushelHost::from_snapshot_bytes(base, &bytes).unwrap();
        assert_eq!(restored.snapshot_bytes().unwrap(), bytes);
        let saved = &restored.agents.slots[&cell_target(target.0, target.1)];
        assert!(saved.resumed.contains(&parent));
        assert_eq!(saved.mailbox_bits, 5);
        assert_eq!(saved.boundary, captured.debited(1).unwrap());
        assert_eq!(saved.handlers[&h2], handler);
        assert_eq!(saved.pending_holes[&h2], second);
        assert_eq!(saved.expiry_buckets.len(), 2);
        restored.set_anchor(AnchorView {
            root_era: 64,
            now_era: 64,
        });
        assert_eq!(
            restored.evict_expired_agent_holes(target.0, target.1, 0),
            vec![h1]
        );
        assert_eq!(
            restored.agent_pending_hole(target.0, target.1, &h2),
            Some(&second)
        );
        let reread =
            BushelHost::from_snapshot_bytes(base, &restored.snapshot_bytes().unwrap()).unwrap();
        assert_eq!(
            reread
                .agent_pending_holes(target.0, target.1)
                .unwrap()
                .len(),
            1
        );
        // Reading an earlier snapshot must not inherit slots from a supplied base.
        let empty = BushelHost::from_snapshot_bytes(&host, &legacy).unwrap();
        assert!(empty.agents.snapshot_is_empty());

        // A changed digest, a repeated pending id and a spent/pending collision.
        let locate = |digest: &Digest50| bytes.windows(50).position(|w| w == digest).unwrap();
        let a = locate(&h1);
        let b = locate(&h2);
        let mut bad = bytes.clone();
        bad[a] ^= 1;
        assert!(BushelHost::from_snapshot_bytes(base, &bad).is_err());
        bad.copy_from_slice(&bytes);
        bad[b..b + 50].copy_from_slice(&h1);
        assert!(BushelHost::from_snapshot_bytes(base, &bad).is_err());
        bad.copy_from_slice(&bytes);
        let at = locate(&parent);
        bad[at..at + 50].copy_from_slice(&h1);
        assert!(BushelHost::from_snapshot_bytes(base, &bad).is_err());
        // Capturing a grant without a corresponding bounded action is invalid.
        host.agents
            .slots
            .get_mut(&cell_target(target.0, target.1))
            .unwrap()
            .grants
            .insert(h2, [7; 50]);
        assert!(host.snapshot_bytes().is_err());
    }
}
