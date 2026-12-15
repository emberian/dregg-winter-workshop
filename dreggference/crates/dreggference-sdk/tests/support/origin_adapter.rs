//! The checkpoint alone is modeled. Creation, verification, the origin
//! response and closing the temporary result all share one signed packet.
use super::*;
use adapter::{Relay, RESULT_BYTES};
use recovery::{Next, OriginWatch};
use std::path::PathBuf;
fn send_packet(vm: &mut LiteSVM, ixs: &[Instruction], signers: &[&Keypair], success: bool) {
    let payer = signers[0].pubkey();
    vm.expire_blockhash();
    let before = vm.get_balance(&payer).unwrap();
    let tx = build_zk_tx_v1(ixs, &payer, signers, vm.latest_blockhash(), Some(1_400_000)).unwrap();
    let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(bytes <= 4096, "{bytes} signed bytes");
    let sent = vm.send_transaction(tx);
    let meta = if success {
        sent.unwrap_or_else(|e| panic!("signed bytes={bytes} {e:?}"))
    } else {
        sent.expect_err("unexpected acceptance").meta
    };
    eprintln!(
        "adapter_op={} ok={success} bytes={bytes} cu={} fee={}",
        ixs[2].data[0], meta.compute_units_consumed, meta.fee
    );
    assert_eq!(vm.get_balance(&payer), Some(before - meta.fee));
    assert_eq!(vm.get_balance(&signers[1].pubkey()).unwrap_or(0), 0);
}

#[test]
#[ignore = "needs both origin and checkpoint adapter SBF binaries"]
fn signed_checkpoint_settlement() {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let so = std::env::var_os("DREGG_FILL_ADAPTER_SO")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            base.join("../dreggference-fill-adapter/target/deploy/dreggference_fill_adapter.so")
        });
    let fixtures = std::env::var_os("SOLANA_EVIDENCE_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| base.join("../dreggference-wire/tests/fixtures/solana-fill-evidence"));
    let (lane, order, terms, fill) = fixture(ORDER_LOG);
    let program = Address::from(lane.program);
    let adapter = Address::new_unique();
    let maker = Keypair::new();
    let relayer = Keypair::new();
    let solver = Address::from(fill.payout_account);
    let amount = u64::try_from(terms.sell_amount).unwrap();
    let watch = OriginWatch {
        genesis: lane.genesis,
        program,
        intent: terms.intent_id(),
        maker: maker.pubkey(),
        policy: OriginPolicy {
            adapter,
            spine: lane.spine_scope,
            grace: 10,
        },
    };
    let escrow = reservation(program, watch.intent);
    let mut funded = LiteSVM::new();
    funded
        .add_program_from_file(program, program_path())
        .unwrap();
    funded.add_program_from_file(adapter, so).unwrap();
    funded
        .airdrop(&maker.pubkey(), amount + 100_000_000)
        .unwrap();
    funded.airdrop(&relayer.pubkey(), 100_000_000).unwrap();
    time(&mut funded, fill.claim.fill_timestamp - 1);
    send(
        &mut funded,
        &maker,
        reserve(&lane, order, &terms, watch.maker, adapter, 10),
        true,
    );
    let open = funded.get_account(&escrow).unwrap();
    let payer = relayer.pubkey();
    let rent = funded.minimum_balance_for_rent_exemption(RESULT_BYTES);
    eprintln!(
        "adapter transient_rent={rent} remaining_escrow={}",
        open.lamports - amount
    );
    let before = funded.get_balance(&watch.maker).unwrap();
    for (claimed, pin_file, witness) in [
        (true, "pin.bin", "fill.bin"),
        (false, "empty-pin.bin", "empty.bin"),
    ] {
        let mut vm = funded.clone();
        let raw = std::fs::read(fixtures.join(pin_file)).unwrap();
        let pin = Checkpoint::decode(&raw).unwrap();
        let proof = std::fs::read(fixtures.join(witness)).unwrap();
        let checkpoint = Address::new_unique();
        let cp = Account {
            data: [&b"DRGXCP01"[..], &lane.spine_scope, &raw].concat(),
            owner: Address::from([0xce; 32]),
            lamports: vm.minimum_balance_for_rent_exemption(132),
            executable: false,
            rent_epoch: 0,
        };
        vm.set_account(checkpoint, cp.clone()).unwrap();
        let mut prior = open.clone();
        let times = if claimed {
            vec![fill.claim.fill_timestamp]
        } else {
            vec![terms.expiry_timestamp + 11, terms.expiry_timestamp + 22]
        };
        for now in times {
            time(&mut vm, now);
            let current = vm.get_account(&escrow).unwrap();
            let state = watch
                .resume(
                    lane.genesis,
                    escrow,
                    current.owner,
                    &current.data,
                    Some(&prior.data),
                )
                .unwrap();
            let scratch = Keypair::new();
            let signers = [&relayer, &scratch];
            let relay = Relay {
                payer,
                checkpoint,
                result: scratch.pubkey(),
                rent,
            };
            let ixs = if claimed {
                relay.claim(&state, &lane, &order, &pin, &proof).unwrap()
            } else {
                relay
                    .timer(&state, now, &lane, &order, &pin, &proof)
                    .unwrap()
            };
            // Reject an altered inline proof and conflicting pinned Spine.
            // A failed transaction may charge fees but must undo creation.
            let mut bad = ixs.clone();
            *bad[1].data.last_mut().unwrap() ^= 1;
            send_packet(&mut vm, &bad, &signers, false);
            let mut alternate = cp.clone();
            alternate.data[8] ^= 1;
            vm.set_account(checkpoint, alternate).unwrap();
            send_packet(&mut vm, &ixs, &signers, false);
            vm.set_account(checkpoint, cp.clone()).unwrap();
            assert_eq!(vm.get_account(&escrow).unwrap(), current);
            assert_eq!(vm.get_balance(&solver).unwrap_or(0), 0);
            assert_eq!(vm.get_balance(&watch.maker), Some(before));
            send_packet(&mut vm, &ixs, &signers, true);
            assert_eq!(vm.get_account(&checkpoint).unwrap(), cp);
            prior = current;
        }
        let final_account = vm.get_account(&escrow).unwrap();
        assert_eq!(final_account.lamports + amount, open.lamports);
        assert_eq!(
            vm.get_balance(&solver).unwrap_or(0),
            if claimed { amount } else { 0 }
        );
        assert_eq!(
            vm.get_balance(&watch.maker),
            Some(before + if claimed { 0 } else { amount })
        );
        let final_state = watch
            .resume(
                lane.genesis,
                escrow,
                final_account.owner,
                &final_account.data,
                Some(&prior.data),
            )
            .unwrap();
        let outcome = if claimed {
            EscrowLifecycle::SettledOpenSolana {
                payout_account: solver.to_bytes(),
            }
        } else {
            EscrowLifecycle::RefundedToMaker
        };
        assert_eq!(final_state.plan(0, None), Some(Next::Terminal(outcome)));
    }
}
