// SPDX-License-Identifier: Apache-2.0 OR MIT
use super::*;
use dreggference_sdk::pool_tab::{compact::CompactPlan, ix_zk_close_stage, zk_stage_can_finish};
use dsig_solana_wire::wire::*;

#[allow(clippy::too_many_arguments)]
pub(super) fn compare(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    vk: &Address,
    salt: &[u8; 32],
    root: &[u8; 32],
    proof: &[u8],
    tail: usize,
    budget: Cranks,
    controls: bool,
) -> (Address, Cost) {
    let mut measured = Cost::default();
    let start = svm.clone();
    let both = [COMPACT_SHARED_ROOMY, COMPACT_SHARED];
    let layouts = if !controls { &both[..1] } else { &both[..] };
    for &layout in layouts {
        *svm = start.clone();
        let make = || {
            CompactPlan::new(
                *verifier,
                writer.pubkey(),
                *vk,
                *salt,
                *root,
                proof,
                tail,
                layout,
            )
            .unwrap()
        };
        let plan = make();
        let key = plan.stage();
        let mut cost = Cost::default();
        let packets = plan.prelude().unwrap();
        cost.send(svm, writer, &packets[0]);
        let a = svm.get_account(&key).unwrap();
        let rest = make().resume_prelude(&key, &a.owner, &a.data).unwrap();
        assert_eq!(rest, packets[1..]);
        for p in rest {
            cost.send(svm, writer, &p);
        }
        let a = svm.get_account(&key).unwrap();
        assert_eq!(a.data.len(), plan.account_bytes());
        assert!(plan.matches_upload(&key, &a.owner, &a.data));
        assert!(plan.next(&key, vk, &a.data).is_none());
        assert!(plan.next(vk, verifier, &a.data).is_none());
        assert!(plan.next(&key, verifier, &a.data[..167]).is_none());
        let mut abandoned = svm.clone();
        let before = abandoned.get_balance(&writer.pubkey()).unwrap();
        let close = ix_zk_close_stage(verifier, &writer.pubkey(), &key);
        let mut cancel = Cost::default();
        cancel.send(&mut abandoned, writer, &[close]);
        assert_eq!(
            abandoned.get_balance(&writer.pubkey()).unwrap(),
            before + a.lamports - 5000
        );
        // The tight stage has no free space after its prefix. A byte
        // at exactly the next offset would overwrite a live equality.
        if layout == COMPACT_SHARED {
            let mut ix = packets[0]
                .iter()
                .find(|i| i.data[0] == OP_WRITE_STAGE)
                .unwrap()
                .clone();
            ix.data.truncate(1);
            ix.data
                .extend_from_slice(&(STAGE_COMPACT_HEAD as u32).to_le_bytes());
            ix.data.push(42);
            let mut early = svm.clone();
            send_err(&mut early, &[ix], writer, &[writer]);
            assert_eq!(early.get_account(&key).unwrap().data, a.data);
        }
        let mut cranks = 0;
        let mut paired = 0;
        let mut before_final = None;
        let mut refused = false;
        let mut incomplete = false;
        loop {
            let a = svm.get_account(&key).unwrap();
            let h = &a.data[..STAGE_STATE_OFF];
            let next = make().next(&key, &a.owner, h).unwrap();
            if next.is_empty() {
                assert!(zk_stage_verified(h));
                break;
            }
            if zk_stage_can_finish(&a.data) {
                before_final = Some((svm.clone(), cost));
            }
            if next[0].data[0] == OP_WRITE_STAGE && !refused {
                let mut fork = svm.clone();
                let mut bad = next[0].clone();
                bad.data[1] ^= 1;
                send_err(&mut fork, &[bad], writer, &[writer]);
                let wrong = Keypair::new();
                let mut bad = next[0].clone();
                bad.accounts[0].pubkey = wrong.pubkey();
                fork.airdrop(&wrong.pubkey(), SOL).unwrap();
                send_err(&mut fork, &[bad], &wrong, &[&wrong]);
                assert_eq!(a.data, fork.get_account(&key).unwrap().data);
                refused = true;
            }
            if h[STAGE_CRANK_STEP] == dsig_solana_wire::slab::STEP_TREE0_LEAVES
                && next[0].data[0] == OP_WRITE_STAGE
                && !incomplete
            {
                let mut fork = svm.clone();
                let ix = ix_zk_verify_crank_auto(verifier, vk, &key, h);
                send_err(&mut fork, &[ix], writer, &[writer]);
                assert_eq!(a.data, fork.get_account(&key).unwrap().data);
                incomplete = true;
            }
            cranks += usize::from(next.last().unwrap().data[0] == OP_VERIFY_CRANK);
            paired += usize::from(next.len() == 2);
            cost.send(svm, writer, &next);
            assert!(cranks <= budget.limit() && cost.packets < 170);
        }
        let a = svm.get_account(&key).unwrap();
        assert!(refused && paired > 0 && plan.matches_upload(&key, verifier, &a.data));
        assert!(a.data.len() < STAGE_PAYLOAD_OFF + proof.len() + tail);
        eprintln!("compact layout={layout} stage={} rent={} prefix={} cranks={cranks} paired={paired} missing_tail_control={incomplete} cancel={cancel:?} {cost:?}",a.data.len(),a.lamports,packets.len());
        if matches!(budget, Cranks::Fuse(_)) {
            let (snap, before) = before_final.unwrap();
            let (n, cu) = (before.packets, before.cu);
            assert_eq!(cost.packets, n + 1);
            eprintln!("compact before fused terminal packets={n} cu={cu}");
            *svm = snap;
            cost = before;
        }
        measured = cost;
    }
    (zk_stage_pda(verifier, &writer.pubkey(), salt), measured)
}
