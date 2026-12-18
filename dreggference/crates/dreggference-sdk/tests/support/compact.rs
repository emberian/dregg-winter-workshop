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
        let mut streamed = 0;
        let mut reference = None;
        let p = dsig_solana_wire::pcs::BaseFoldParams::everyday80(
            proof[6] as usize + proof[8] as usize,
        )
        .unwrap();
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
            if (dsig_solana_wire::slab::STEP_TREE0_LEAVES
                ..=dsig_solana_wire::slab::STEP_INNER_TREES)
                .contains(&h[STAGE_CRANK_STEP])
                && next.len() == 2
            {
                streamed += 1;
                if reference.is_none() {
                    // The old scheduler waited for the entire proof at the
                    // first tree. Replay the identical bytes from this fork.
                    let mut baseline = svm.clone();
                    let mut old = cost;
                    loop {
                        let acc = baseline.get_account(&key).unwrap();
                        let mut packet = plan.next(&key, &acc.owner, &acc.data).unwrap();
                        if packet.is_empty() {
                            assert!(zk_stage_verified(&acc.data));
                            reference = Some((acc.data, old));
                            break;
                        }
                        if packet.len() == 2
                            && plan.cursor(&key, &acc.owner, &acc.data).unwrap()
                                + packet[0].data.len()
                                - 5
                                < proof.len()
                        {
                            packet.pop();
                        }
                        old.send(&mut baseline, writer, &packet);
                        assert!(old.packets < 200);
                    }
                }
            }
            if h[STAGE_CRANK_STEP] == dsig_solana_wire::slab::STEP_INNER_TREES
                && h[STAGE_TREE_CURSOR] as usize + 2 == p.num_trees
                && next[0].data[0] == OP_WRITE_STAGE
                && !incomplete
            {
                let mut fork = svm.clone();
                let ix = ix_zk_verify_crank_auto(verifier, vk, &key);
                expect_custom(
                    &send_err(&mut fork, &[ix], writer, &[writer]),
                    ERR_INCOMPLETE_UPLOAD,
                    "missing tail before terminal trees",
                );
                assert_eq!(a.data, fork.get_account(&key).unwrap().data);
                incomplete = true;
            }
            cranks += usize::from(next.last().unwrap().data[0] == OP_VERIFY_CRANK);
            paired += usize::from(next.len() == 2);
            let cu = cost.send(svm, writer, &next);
            if next.last().unwrap().data[0] == OP_VERIFY_CRANK {
                eprintln!("compact crank step={} cu={cu}", h[STAGE_CRANK_STEP]);
            }
            assert!(cranks <= budget.limit() && cost.packets < 170);
        }
        let a = svm.get_account(&key).unwrap();
        assert!(refused && paired > 0 && plan.matches_upload(&key, verifier, &a.data));
        if let Some((bytes, old)) = reference {
            assert!(a.data == bytes, "streamed verification changed the stage");
            // Counted cranks pack each schedule by its own work, so streaming the tail
            // takes at most as many packets as waiting for it.
            assert!(cost.packets <= old.packets, "streamed {cost:?} against {old:?}");
            eprintln!("same-proof complete-before-trees {old:?}");
        }
        assert!(a.data.len() < STAGE_PAYLOAD_OFF + proof.len() + tail);
        eprintln!("compact layout={layout} stage={} rent={} prefix={} cranks={cranks} paired={paired} streamed={streamed} missing_tail_control={incomplete} cancel={cancel:?} {cost:?}",a.data.len(),a.lamports,packets.len());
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
