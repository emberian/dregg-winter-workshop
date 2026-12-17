//! One buyer-local Bushel per funded group. Every dispatch suspends one
//! request. Its owner resumes only on the matching sketch-verified payment
//! token. These are result writes with no local debit: D12 owns settlement.
//! The controller independently checks the funded leaf, expiry and grant.
use crate::{verified_receipt::VerifiedPayment, worker_ed448::WorkerStreamReceipt};
use dreggference_wire::receipt::sha256;
use dsig_binfield::BinZkProfile;
use panzk_zkvm::{
    agent_continuation::{
        resume_message, AgentPendingForm, ToolCallSpec, ToolEvidence, ToolFill, UmemBoundary,
    },
    bushel_host::{
        agent_open_message, table_digest, AnchorView, BushelHost, CallAuthority, CallEvidence,
        CertGrade, Digest50, FloorChecker, HostOp, LogEntry, MetaState, OrderingDomain, SignedCall,
        META_BUSHEL_ID,
    },
    captp_vat::{MlDsa44VatSigner, WormholeSigner},
    co_receipt::HolePredicate,
    prefix_umem::{BitPrefix, PrefixRadixUmem, UmemRegionSlot},
    spined::{Mldsa44Keyring, MLDSA44_AUTH_CONTEXT},
};

const OWNER: u64 = 1;
const CLASS: u64 = 9;
const INSTANCE: u64 = 1;
const COUNT: usize = 24;
type Word = [u8; 32];

// This class admits exactly the empty method table. It has no upgrade,
// program certificate, action capability or arbitrary method to execute.
#[derive(Clone)]
struct ObservationOnly;

impl FloorChecker for ObservationOnly {
    fn check(&self, vk: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
        *vk == table_digest(&[]) && floor == vk && cert.is_empty()
    }
}

type Host = BushelHost<Mldsa44Keyring, ObservationOnly>;

pub(super) struct GroupHost {
    host: Host,
    owner: MlDsa44VatSigner,
    first: u64,
    done: usize,
    pending: Option<Digest50>,
    parent: Option<Digest50>,
}

fn cell(index: usize) -> BitPrefix {
    BitPrefix::from_bits(
        (0..5)
            .rev()
            .map(|bit| index >> bit & 1 == 1)
            .collect::<Vec<_>>(),
    )
}

fn initial() -> UmemBoundary {
    // One independently addressed result per call. A default genesis
    // tree has only eight leaves.
    let mut store = PrefixRadixUmem::Empty;
    for _ in 0..5 {
        store = PrefixRadixUmem::branch(store.clone(), store);
    }
    UmemBoundary::new(table_digest(&[]), store)
}

fn sign(owner: &MlDsa44VatSigner, host: &Host, message: &Digest50) -> Result<Vec<u8>, String> {
    owner
        .sign(&host.signing_message(message), MLDSA44_AUTH_CONTEXT)
        .map(|sig| sig.to_vec())
        .map_err(|e| format!("R1 owner: {e:?}"))
}

fn setup(
    secret: Word,
    scope: Word,
    first: u64,
) -> Result<(Host, MlDsa44VatSigner, MetaState), String> {
    if !matches!(first, 1 | 25 | 49 | 73) || scope == [0; 32] || secret == [0; 32] {
        return Err("invalid R1 group deployment".into());
    }
    let owner = MlDsa44VatSigner::from_seed(sha256(&[b"R1/group/owner/v1", &secret, &scope]));
    let id = sha256(&[
        b"R1/group/host/v1",
        &scope,
        &first.to_le_bytes(),
        &owner.pk_hash(),
    ]);
    let mut keys = Mldsa44Keyring::new();
    keys.enroll(OWNER, owner.public_key());
    let empty = table_digest(&[]);
    let meta = MetaState {
        vk: empty,
        floor_spec: empty,
        controller: OWNER,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: empty,
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    let mut host = Host::new(
        keys,
        ObservationOnly,
        meta.clone(),
        AnchorView {
            root_era: 1,
            now_era: 1,
        },
    )
    .with_host_id(id)
    .with_zk_profile(BinZkProfile::Everyday80);
    if !host.bind_pay_vaults(id) {
        return Err("R1 host domain mismatch".into());
    }
    Ok((host, owner, meta))
}

impl GroupHost {
    pub(super) fn new(secret: Word, scope: Word, first: u64) -> Result<Self, String> {
        let (mut host, owner, meta) = setup(secret, scope, first)?;
        let mut call = SignedCall {
            caller: OWNER,
            root: OWNER,
            authority: CallAuthority::Chain(Vec::new()),
            evidence: CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: CLASS,
            seq: 0,
            op: HostOp::Register {
                genesis: meta,
                cert: vec![],
            },
            tag: vec![],
        };
        call.tag = sign(&owner, &host, &call.message())?;
        let submitted = host
            .register_bushel(&call)
            .map_err(|e| format!("R1 register: {e:?}"))?;
        if submitted.accepted().is_none() {
            return Err("R1 registration refused".into());
        }
        let genesis = initial();
        let tag = sign(
            &owner,
            &host,
            &agent_open_message(OWNER, CLASS, INSTANCE, &genesis),
        )?;
        host.open_agent_instance(OWNER, CLASS, INSTANCE, genesis, &tag)
            .map_err(|e| format!("R1 open: {e:?}"))?;
        Ok(Self {
            host,
            owner,
            first,
            done: 0,
            pending: None,
            parent: None,
        })
    }

    pub(super) fn suspend(
        &mut self,
        channel: Word,
        model_id: u64,
        seq: u64,
        query_root: Word,
        worker_pq: Word,
    ) -> Result<(), String> {
        if self.pending.is_some()
            || self.done >= COUNT
            || seq != self.first + self.done as u64
            || channel == [0; 32]
            || model_id != 1
            || worker_pq == [0; 32]
            || query_root == [0; 32]
        {
            return Err("unexpected R1 dispatch".into());
        }
        let pre_boundary = self
            .host
            .agent_boundary(CLASS, INSTANCE)
            .ok_or("R1 missing agent")?
            .clone();
        let form = AgentPendingForm {
            owner: OWNER,
            bushel_id: CLASS,
            instance_id: INSTANCE,
            pre_boundary,
            tool_use_id: sha256(&[
                b"R1/group/query/v1",
                self.host.host_id(),
                &seq.to_le_bytes(),
            ])
            .to_vec(),
            spec: ToolCallSpec::ModelReceipt {
                channel,
                model_id,
                seq,
                query_root,
                mldsa44_pk_hash: worker_pq,
            },
            result_cell: cell(self.done),
            membrane_vk: None,
            hole_predicate: HolePredicate::default(),
            bounds: None,
            expiry_era: None,
            parent: self.parent,
            profile: self.host.zk_profile(),
            mode: self.host.zk_pcs_mode(),
        };
        let tag = sign(&self.owner, &self.host, &form.digest())?;
        self.pending = Some(
            self.host
                .suspend_agent_turn(&form, &tag)
                .map_err(|e| format!("R1 suspend: {e:?}"))?,
        );
        Ok(())
    }

    pub(super) fn accept(
        &mut self,
        receipt: &WorkerStreamReceipt,
        payment: &VerifiedPayment,
    ) -> Result<(), String> {
        let id = self.pending.ok_or("R1 unsolicited receipt")?;
        if receipt.digest() != payment.receipt_digest()
            || receipt.fee != 0
            || receipt.m_rows != 1
            || u64::from(receipt.matrix_idx) + 1 != receipt.seq
        {
            return Err("R1 receipt differs from verified projection".into());
        }
        let form = self
            .host
            .agent_pending_hole(CLASS, INSTANCE, &id)
            .ok_or("R1 lost pending form")?;
        let evidence = ToolEvidence::ModelReceipt {
            body: Box::new(receipt.court_body()),
            attestation: Box::new(receipt.pq),
        };
        let resume_tag = sign(
            &self.owner,
            &self.host,
            &resume_message(form, &evidence, None),
        )?;
        let fill = ToolFill {
            evidence,
            resume_tag,
            action: None,
        };
        let submitted = self
            .host
            .resume_agent_hole(CLASS, INSTANCE, &id, &fill)
            .map_err(|e| format!("R1 resume: {e:?}"))?;
        if !submitted.accepted().is_some_and(|r| r.deltas.is_empty()) {
            return Err("R1 observation refused or moved value".into());
        }
        self.parent = self.pending.take();
        self.done += 1;
        Ok(())
    }

    pub(super) fn seal(self) -> Result<(Vec<u8>, Digest50, Digest50), String> {
        if self.done != COUNT || self.pending.is_some() {
            return Err("R1 unfinished group".into());
        }
        let root = completed(&self.host)?;
        let (image, pin) = self
            .host
            .export_checkpoint()
            .map_err(|e| format!("R1 save: {e:?}"))?;
        Ok((image, pin, root))
    }

    pub(super) fn recover(
        secret: Word,
        scope: Word,
        first: u64,
        image: &[u8],
        pin: &Digest50,
    ) -> Result<Digest50, String> {
        let (base, _, _) = setup(secret, scope, first)?;
        let host = Host::restore_checkpoint(&base, image, pin)
            .map_err(|e| format!("R1 restore: {e:?}"))?;
        completed(&host)
    }
}

fn completed(host: &Host) -> Result<Digest50, String> {
    let final_state = host
        .agent_boundary(CLASS, INSTANCE)
        .ok_or("R1 missing result store")?;
    if host.log().len() != COUNT + 1
        || !host.verify_log()
        || final_state.spent != 0
        || host.agent_pending(CLASS, INSTANCE).is_some()
    {
        return Err("R1 incomplete resume history".into());
    }
    let mut root = initial().root();
    for (i, entry) in host.log()[1..].iter().enumerate() {
        let LogEntry::Accepted(r) = entry else {
            return Err("R1 refused turn".into());
        };
        if (r.bushel_id, r.instance_id) != (CLASS, INSTANCE)
            || !r.deltas.is_empty()
            || r.nullifier != root
            || !matches!(
                final_state.store.get_at(&cell(i)),
                Some(PrefixRadixUmem::Leaf(UmemRegionSlot::SealedRegion(_)))
            )
        {
            return Err("R1 broken result chain".into());
        }
        root = r.next_commit;
    }
    if root != final_state.root() {
        return Err("R1 wrong final boundary".into());
    }
    Ok(root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn suffix_needs_the_next_absolute_request_and_all_resumes() {
        let secret = [1; 32];
        let scope = [2; 32];
        assert!(GroupHost::new(secret, scope, 24).is_err());
        let mut group = GroupHost::new(secret, scope, 25).unwrap();
        let leaf = [3; 32];
        let query = [4; 32];
        let worker = [5; 32];
        for bad in [1, 24, 26] {
            assert!(group.suspend(leaf, 1, bad, query, worker).is_err());
        }
        group.suspend(leaf, 1, 25, query, worker).unwrap();
        assert!(group.suspend(leaf, 1, 25, query, worker).is_err());
        assert!(group.suspend(leaf, 1, 26, query, worker).is_err());
        let (image, pin) = group.host.export_checkpoint().unwrap();
        assert!(GroupHost::recover(secret, scope, 25, &image, &pin).is_err());
        assert!(group.seal().is_err());
    }

    #[test]
    fn observation_checkpoint_cannot_move_to_another_owner_or_group() {
        let group = GroupHost::new([1; 32], [2; 32], 1).unwrap();
        let (image, pin) = group.host.export_checkpoint().unwrap();
        Host::restore_checkpoint(&group.host, &image, &pin).unwrap();
        for (key, scope, first) in [(3, 2, 1), (1, 3, 1), (1, 2, 25)] {
            let (base, _, _) = setup([key; 32], [scope; 32], first).unwrap();
            assert!(Host::restore_checkpoint(&base, &image, &pin).is_err());
        }
    }
}
