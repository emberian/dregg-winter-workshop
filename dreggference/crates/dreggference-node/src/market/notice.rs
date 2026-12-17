//! Export a buyer-attested, observation-only record from a checked market
//! close. No HTTP request is transmitted. No callback or asset grant leaves
//! this process. Distribute the fingerprint over an independent channel.
use super::{access, recovery, sha256, Result};
use dreggference_sdk::{
    calltree_delivery::issuer::{
        self, notice, policy, ActionKind, PublicAction, TranscriptSigner, TrustedPins,
    },
    dreggfi_router::draw_os_bytes,
};
use dsig_binfield::BinZkProfile;
use dsig_slab::zk::ZkPcsMode;
use panzk_zkvm::{
    agent_continuation::{
        resume_message, AgentPendingForm, CallTreeSpec, ToolCallSpec, ToolEvidence, UmemBoundary,
    },
    bushel_host::{agent_open_message, host_bound_message, Digest50, META_BUSHEL_ID},
    co_receipt::HolePredicate,
    prefix_umem::BitPrefix,
    spined::MLDSA44_AUTH_CONTEXT,
};
use std::{fs::File, io::Write, path::Path};

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|v| format!("{v:02x}")).collect()
}

pub(super) fn export(
    dir: &Path,
    path: &Path,
    charge: String,
    paid: u64,
    leaf: [u8; 32],
    ticks: u32,
) -> Result<()> {
    if !super::signed_replay() || !(1..1 << 24).contains(&paid) {
        return Err("expected a paid signed-replay order and a positive 24-bit amount".into());
    }
    if path.try_exists()? {
        return Err("choose a new receipt file".into());
    }
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut file = tempfile::NamedTempFile::new_in(parent)?;
    let order = recovery::reopen(dir, true)?;
    if order.reservation.leaf != leaf || ticks > order.request.steps {
        return Err("settlement does not match the buyer order".into());
    }
    let (agent, _) = access::signer(dir, order.reservation.plan.request.id)?;
    let mut home = order.admission.home;
    let host = &mut home.bushel;
    let owner = home.vat.principal;
    if *agent.pk() != home.vat.mldsa44_pk {
        return Err("wrong buyer executor".into());
    }
    let domain = *host.host_id();
    let sign = |message: &Digest50| {
        agent
            .sign_message(&host_bound_message(&domain, message), MLDSA44_AUTH_CONTEXT)
            .ok_or("buyer signing failed")
    };
    // A one-shot issuer avoids persisting or rewinding XMSS leaf counters.
    // The separate file pin authenticates this issuer to the reader.
    let mut signer = TranscriptSigner::new(draw_os_bytes().map_err(|_| "missing issuer entropy")?);
    let manifest = policy::encode_manifest(paid, &[ActionKind::Webhook]);
    let pins = TrustedPins::lean_emitted(policy::manifest_digest(&manifest));
    let action = PublicAction {
        kind: ActionKind::Webhook,
        amount: paid,
        charge: charge.into_bytes(),
        recipient: hex(&agent.pk_hash()).into_bytes(),
    };
    let spec = CallTreeSpec::new(pins, signer.public_key(), action.clone())
        .map_err(|e| format!("{e:?}"))?;
    let pre = UmemBoundary::genesis(order.admission.constraint);
    let id = 1;
    let class = META_BUSHEL_ID;
    let opening = agent_open_message(owner, class, id, &pre);
    host.open_agent_instance(owner, class, id, pre.clone(), &sign(&opening)?)
        .map_err(|e| format!("open buyer observation: {e:?}"))?;
    let form = AgentPendingForm {
        owner,
        bushel_id: class,
        instance_id: id,
        pre_boundary: pre.clone(),
        tool_use_id: b"settled-market-charge".to_vec(),
        spec: ToolCallSpec::CallTree(Box::new(spec)),
        result_cell: BitPrefix::from_bits([true, false, true]),
        membrane_vk: None,
        bounds: None,
        hole_predicate: HolePredicate::default(),
        expiry_era: None,
        parent: None,
        profile: BinZkProfile::Everyday80,
        mode: ZkPcsMode::Uniform,
    };
    let hole = host
        .suspend_agent_turn(&form, &sign(&form.digest())?)
        .map_err(|e| format!("suspend buyer observation: {e:?}"))?;
    let receipt =
        issuer::issue_with_note(&mut signer, &hole, &action, &manifest, &order.admission.pin)?;
    drop(signer);
    let evidence = ToolEvidence::CallTree(receipt);
    let output = host
        .park_agent_reply(class, id, &hole, &evidence)
        .map_err(|e| format!("verify buyer notice: {e:?}"))?;
    let tag = sign(&resume_message(&form, &evidence, None))?;
    let turn = host
        .resume_parked_agent(class, id, &hole, None, &tag)
        .map_err(|e| format!("resume buyer observation: {e:?}"))?;
    let accepted = turn.accepted().ok_or("receipt was not accepted")?;
    let expected = pre
        .write(&form.result_cell, &form.spec, &output)
        .map_err(|e| format!("{e:?}"))?;
    if !accepted.deltas.is_empty()
        || accepted.next_commit != expected.root()
        || host.agent_boundary(class, id) != Some(&expected)
    {
        return Err("unexpected receipt effect".into());
    }
    let ToolEvidence::CallTree(receipt) = evidence else {
        unreachable!()
    };
    let bytes = notice::encode(&hole, &action, &receipt).map_err(|e| format!("{e:?}"))?;
    file.write_all(&bytes)?;
    file.as_file().sync_all()?;
    file.persist_noclobber(path)?;
    File::open(parent)?.sync_all()?;
    println!(
        "{}",
        serde_json::json!({"sha256":hex(&sha256(&[&bytes])),"bytes":bytes.len(),"paid":paid,"charge":String::from_utf8(action.charge)?,"view":"#activity/receipts"})
    );
    Ok(())
}
