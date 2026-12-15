//! Two calls need different versions of the same selector. The second answer
//! arrives while the first reservation still prevents the class ratchet.

use crate::agent_continuation::{
    AgentPendingForm, ToolCallSpec, ToolEvidence, UmemBoundary, resume_message,
};
use crate::bushel_host::{
    AnchorView, BushelHost, BushelId, Digest50, FloorChecker, HostError, InstanceId, MacKeyring,
    MetaState, MethodEntry, PrincipalId, agent_handler_message, agent_open_message,
    host_bound_message,
};
use crate::co_receipt::HolePredicate;
use crate::prefix_umem::BitPrefix;
use dsig_field::rng::XofRng;
use dsig_hypergraph::kernel_receipt::{pinned, prove_compute};
use dsig_hypergraph::pancake_catena_weld::Val;
use std::time::Instant;

const CLASS: BushelId = 5;
const INSTANCE: InstanceId = 2;
const OWNER: PrincipalId = 1;
// The third descriptor names spendN. Delivery checks availability of this
// descriptor and performs the captured write. It does not execute spendN.
const SPEND_N: usize = 2;

pub(super) struct Parked {
    blocker: Digest50,
    future: AgentPendingForm,
    evidence: ToolEvidence,
    resume_tag: Vec<u8>,
    proposed: Vec<MethodEntry>,
}

pub(super) fn park<F: FloorChecker>(
    host: &mut BushelHost<MacKeyring, F>,
    keys: &MacKeyring,
    class: &MetaState,
    new_table: &[MethodEntry],
) -> Parked {
    let domain = *host.host_id();
    let sign = |who, digest: Digest50| {
        keys.tag(who, &host_bound_message(&domain, &digest))
            .unwrap()
    };
    let boundary = UmemBoundary::genesis([0x39; 50]);
    let open = sign(OWNER, agent_open_message(OWNER, CLASS, INSTANCE, &boundary));
    host.open_agent_instance(OWNER, CLASS, INSTANCE, boundary.clone(), &open)
        .unwrap();

    let kernel = pinned::catena_group_delta().unwrap();
    let digest = host.register_region_kernel(kernel.clone());
    let args = [
        7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64,
    ];
    let form = |id, expiry| AgentPendingForm {
        owner: OWNER,
        bushel_id: CLASS,
        instance_id: INSTANCE,
        pre_boundary: boundary.clone(),
        tool_use_id: vec![id],
        spec: ToolCallSpec::Kernel {
            kernel: digest,
            args: args.to_vec(),
        },
        result_cell: BitPrefix::from_bits([true, false, id == 2]),
        membrane_vk: None,
        hole_predicate: HolePredicate::default(),
        bounds: None,
        expiry_era: Some(expiry),
        parent: None,
        profile: host.zk_profile(),
        mode: host.zk_pcs_mode(),
    };
    let old = form(1, 1);
    let future = form(2, 100);
    let current = class.method_table[SPEND_N];
    let replacement = new_table[SPEND_N];
    assert_eq!((current.selector, replacement.selector), (2, 2));
    assert_ne!(current.circuit, replacement.circuit);
    for (call, method) in [(&old, current), (&future, replacement)] {
        let message = agent_handler_message(call, &method);
        let owner = sign(OWNER, message);
        let controller = sign(class.controller, message);
        let id = host
            .suspend_agent_for_method(call, &method, &owner, &controller)
            .unwrap();
        assert_eq!(id, call.digest());
    }
    let blocker = old.digest();
    assert_eq!(
        host.missing_agent_handler(CLASS, new_table),
        Some((INSTANCE, blocker, current))
    );

    let id = future.digest();
    let start = Instant::now();
    let proof = prove_compute(
        &kernel,
        &args.map(Val::W),
        &id,
        &mut XofRng::from_seed([42; 32]),
    )
    .unwrap();
    let proving = start.elapsed();
    assert_eq!(proof.outputs, [1, 1, 0, 15].map(Val::W));
    let evidence = ToolEvidence::Kernel(Box::new(proof));
    // Identical kernel and inputs, but the transcript belongs to the future call.
    assert_eq!(
        host.park_agent_reply(CLASS, INSTANCE, &blocker, &evidence),
        Err(HostError::PeerDisagrees { what: "tool proof" })
    );
    assert!(host.agent_parked_reply(CLASS, INSTANCE, &blocker).is_none());
    let start = Instant::now();
    let output = host
        .park_agent_reply(CLASS, INSTANCE, &id, &evidence)
        .unwrap();
    let parking = start.elapsed();
    assert_eq!(output, evidence.output_digest());
    let resume_tag = sign(OWNER, resume_message(&future, &evidence, None));
    let head = host.log_head();
    assert_eq!(
        host.resume_parked_agent(CLASS, INSTANCE, &id, None, &resume_tag),
        Err(HostError::PeerDisagrees {
            what: "pending handler unavailable"
        }),
    );
    assert_eq!(host.log_head(), head);
    assert_eq!(host.agent_boundary(CLASS, INSTANCE), Some(&boundary));
    eprintln!(
        "Catena evidence {} bytes, prove {proving:?}, verify and park {parking:?}",
        evidence.to_wire_bytes().unwrap().len()
    );
    Parked {
        blocker,
        future,
        evidence,
        resume_tag,
        proposed: new_table.to_vec(),
    }
}

impl Parked {
    /// The rejected ratchet left both reservations intact. Expiry releases
    /// the obligation even before the clock wheel reclaims the old entry.
    pub(super) fn expire_blocker<F: FloorChecker>(&self, host: &mut BushelHost<MacKeyring, F>) {
        let id = self.future.digest();
        let status = host.agent_call_status(CLASS, INSTANCE, &id).unwrap();
        assert_eq!(status.handler, Some(self.proposed[SPEND_N]));
        assert!(!status.handler_available);
        assert_eq!(status.parked_output, Some(self.evidence.output_digest()));
        host.set_anchor(AnchorView {
            root_era: 1,
            now_era: 1,
        });
        assert!(
            host.evict_expired_agent_holes(CLASS, INSTANCE, 0)
                .is_empty()
        );
        assert_eq!(
            host.missing_agent_handler(CLASS, &self.proposed).unwrap().1,
            self.blocker
        );
        host.set_anchor(AnchorView {
            root_era: 2,
            now_era: 2,
        });
        assert_eq!(host.missing_agent_handler(CLASS, &self.proposed), None);
        assert_eq!(
            host.evict_expired_agent_holes(CLASS, INSTANCE, 0),
            vec![self.blocker]
        );
        assert_eq!(host.agent_pending(CLASS, INSTANCE), Some(&self.future));
        assert_eq!(
            host.agent_boundary(CLASS, INSTANCE),
            Some(&self.future.pre_boundary)
        );
    }

    pub(super) fn deliver<F: FloorChecker>(self, host: &mut BushelHost<MacKeyring, F>) {
        let id = self.future.digest();
        let status = host.agent_call_status(CLASS, INSTANCE, &id).unwrap();
        assert_eq!(status.handler, Some(self.proposed[SPEND_N]));
        assert!(status.handler_available && !status.expired);
        assert_eq!(
            host.agent_parked_reply(CLASS, INSTANCE, &id),
            Some(&self.evidence)
        );
        let pre = &self.future.pre_boundary;
        let post = pre
            .write(
                &self.future.result_cell,
                &self.future.spec,
                &self.evidence.output_digest(),
            )
            .unwrap();
        let before = host.log().len();
        let start = Instant::now();
        let delivery = host
            .resume_parked_agent(CLASS, INSTANCE, &id, None, &self.resume_tag)
            .unwrap();
        let elapsed = start.elapsed();
        let receipt = delivery.accepted().unwrap();
        assert_eq!((receipt.bushel_id, receipt.instance_id), (CLASS, INSTANCE));
        assert_eq!(
            (receipt.nullifier, receipt.next_commit),
            (pre.root(), post.root())
        );
        assert!(receipt.deltas.is_empty());
        assert_eq!(host.agent_boundary(CLASS, INSTANCE), Some(&post));
        assert!(host.agent_pending(CLASS, INSTANCE).is_none());
        assert!(host.agent_parked_reply(CLASS, INSTANCE, &id).is_none());

        let head = host.log_head();
        assert!(
            host.resume_parked_agent(CLASS, INSTANCE, &id, None, &self.resume_tag)
                .is_err()
        );
        assert!(
            host.park_agent_reply(CLASS, INSTANCE, &id, &self.evidence)
                .is_err()
        );
        assert_eq!(host.agent_boundary(CLASS, INSTANCE), Some(&post));
        assert_eq!(host.log_head(), head);
        assert_eq!(host.log().len(), before + 1);
        eprintln!(
            "Catena delivery at journal index {} in {elapsed:?}, replay refused",
            delivery.index
        );
    }
}
