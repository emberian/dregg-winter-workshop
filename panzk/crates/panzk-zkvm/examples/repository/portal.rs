//! Local integration. The verifier callback is a host admission decision
//! after a full independent audit, not a succinct proof of that audit.
use super::*;
use dsig_field::keccak::turboshake256;
use panzk_zkvm::anchor_powercall::{
    AnchorPortalHost, AnchorPowercallError, AnchorcallEmitCommits, AnchorcallFrame,
    PowercallPortKind,
};
use std::collections::BTreeMap;

pub(super) fn consume(approved: &Verified) -> Res<()> {
    let policy = approved.policy;
    let id = approved.release;
    let vk = sha256(&[b"PanZK/local-repo-policy/v1".as_slice(), &policy].concat());
    let mut host = AnchorPortalHost::new(vk, 1, 6, false).map_err(|e| format!("{e:?}"))?;
    let mut commitment = [0; 50];
    turboshake256(
        &[b"PanZK/release/v1".as_slice(), &id].concat(),
        0x1f,
        &mut commitment,
    );
    let frame = AnchorcallFrame {
        vk_kernel: vk,
        read_roots: host.current_read_roots(),
        burn_nullifiers: vec![],
        emit_commits: AnchorcallEmitCommits {
            commitments: vec![commitment],
            da_payload_root: id,
        },
        host_io: Default::default(),
    };
    let expected = frame.statement_digest();
    let validate = |k: &Key, m: &Key| *k == vk && *m == expected;
    let mut changed = frame.clone();
    changed.emit_commits.da_payload_root[0] ^= 1;
    let old = host.current_state_root();
    if !matches!(
        host.execute_anchorcall(&changed, None, &BTreeMap::new(), validate),
        Err(AnchorPowercallError::ProofRejected(_))
    ) || host.current_state_root() != old
    {
        return Err("wrong checkpoint accepted".into());
    }
    let receipt = host
        .execute_anchorcall(&frame, None, &BTreeMap::new(), validate)
        .map_err(|e| format!("{e:?}"))?;
    if receipt.commits_emitted != 1 || host.current_state_root() == old {
        return Err("missing release commitment".into());
    }
    // Issue one single-use result per theorem, even if multiple independent
    // receipts for that theorem made it into the same release.
    for (claim, goal) in &approved.goals {
        let ctx = sha256(&[b"PanZK/result/v1".as_slice(), &id, claim].concat());
        host.register_certified_port(PowercallPortKind::Zolean, policy, ctx, *goal)
            .map_err(|e| format!("{e:?}"))?;
        let result = host
            .powercall_consume_port(policy, ctx)
            .map_err(|e| format!("{e:?}"))?;
        if result != *goal
            || !matches!(
                host.powercall_consume_port(policy, ctx),
                Err(AnchorPowercallError::PortAlreadyConsumed)
            )
        {
            return Err("port mismatch or replay".into());
        }
    }
    println!(
        "local Anchorcall {} accepted, {} one-shot Powercalls",
        hex(&expected),
        approved.goals.len()
    );
    Ok(())
}
