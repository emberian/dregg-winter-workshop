//! Only the checkpoint is injected. On a staged fill, the final packet
//! verifies the uploaded witness, pays the solver and closes the scratch
//! account atomically. A fresh process recovers the buyer's opening.
use super::*;
use adapter::{Relay, RESULT_BYTES};
use recovery::{Next, OriginWatch};
use std::path::PathBuf;

/// Moving rent to scratch and back is free. A successful strict payout
/// can also fund new, permanent PDA bytes from the relayer's balance.
fn send_packet(
    vm: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair; 2],
    success: bool,
    top_up: u64,
) -> Price {
    let payer = signers[0].pubkey();
    let scratch = signers[1].pubkey();
    let total =
        |vm: &LiteSVM| vm.get_balance(&payer).unwrap() + vm.get_balance(&scratch).unwrap_or(0);
    let before = total(vm);
    let prior = vm.get_account(&scratch);
    let price = packet(vm, ixs, signers, success);
    assert_eq!(total(vm) + price.fee + top_up, before);
    if !success {
        assert_eq!(vm.get_account(&scratch), prior);
    }
    price
}

/// Even a signed upload has no authority to move funds. Check a corrupted
/// prefix in a separate fork, then abandon it and reclaim all staged rent.
fn abandon_bad_upload(
    vm: &LiteSVM,
    packets: &[Vec<Instruction>],
    signers: &[&Keypair; 2],
    escrow: Address,
) {
    let mut fork = vm.clone();
    let mut broken = packets.to_vec();
    let upload = broken[0].last_mut().unwrap();
    assert_eq!(upload.data[0], 4);
    *upload.data.last_mut().unwrap() ^= 1;
    let (finish, uploads) = broken.split_last().unwrap();
    for ixs in uploads {
        send_packet(&mut fork, ixs, signers, true, 0);
    }
    send_packet(&mut fork, finish, signers, false, 0);
    let close = finish.last().unwrap();
    assert_eq!(close.data, [3]);
    send_packet(&mut fork, std::slice::from_ref(close), signers, true, 0);
    assert_eq!(fork.get_balance(&signers[1].pubkey()).unwrap_or(0), 0);
    assert_eq!(fork.get_account(&escrow), vm.get_account(&escrow));
}

#[test]
#[ignore = "needs both origin and checkpoint adapter SBF binaries"]
fn signed_checkpoint_settlement() {
    assert!(exercise_rule(RefundRule::decode(10)).is_none());
    let opening = exercise_rule(RefundRule::ProvenEmpty).unwrap();
    if let Some(out) = std::env::var_os("SOLANA_OPENING_BIN").map(PathBuf::from) {
        let tmp = out.with_extension(format!("{}.tmp", std::process::id()));
        std::fs::write(&tmp, opening).unwrap();
        std::fs::rename(tmp, out).unwrap();
    }
}

fn exercise_rule(rule: RefundRule) -> Option<Vec<u8>> {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let so = std::env::var_os("DREGG_FILL_ADAPTER_SO")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            base.join("../dreggference-fill-adapter/target/deploy/dreggference_fill_adapter.so")
        });
    let directory = std::env::var_os("SOLANA_EVIDENCE_DIR");
    let builtin = directory.is_none();
    let fixtures = directory
        .map(PathBuf::from)
        .unwrap_or_else(|| base.join("../dreggference-wire/tests/fixtures/solana-fill-evidence"));
    // Pin the funded order independently of the supplied evidence.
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
            rule,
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
    let initial = funded.get_balance(&watch.maker).unwrap();
    let funding = send(
        &mut funded,
        &maker,
        reserve(&lane, order, &terms, watch.maker, adapter, rule),
        true,
    );
    let open = funded.get_account(&escrow).unwrap();
    let reserved_rent = funded.minimum_balance_for_rent_exemption(open.data.len());
    assert_eq!(open.lamports, amount + reserved_rent);
    assert_eq!(
        initial,
        funded.get_balance(&watch.maker).unwrap() + open.lamports + funding.fee
    );
    let mut mismatch = watch.policy;
    mismatch.rule = if rule == RefundRule::ProvenEmpty {
        RefundRule::decode(10)
    } else {
        RefundRule::ProvenEmpty
    };
    assert!(mismatch
        .read(program, watch.intent, escrow, open.owner, &open.data)
        .is_none());
    let payer = relayer.pubkey();
    let rent = funded.minimum_balance_for_rent_exemption(RESULT_BYTES);
    eprintln!(
        "adapter transient_rent={rent} remaining_escrow={}",
        open.lamports - amount
    );
    let before = funded.get_balance(&watch.maker).unwrap();
    let mut opening = None;
    let mut cases = vec![
        (true, "pin.bin", "fill.bin"),
        (false, "empty-pin.bin", "empty.bin"),
    ];
    if builtin {
        cases.push((true, "five-pin.bin", "five-fill.bin"));
    }
    for (claimed, pin_file, witness) in cases {
        let mut price = funding;
        let mut vm = funded.clone();
        let raw = std::fs::read(fixtures.join(pin_file)).unwrap();
        let pin = Checkpoint::decode(&raw).unwrap();
        let proof = std::fs::read(fixtures.join(witness)).unwrap();
        let reference = claimed
            .then(|| dreggference_wire::solana_fill::evidence::verify(&pin, &proof).unwrap());
        let index = reference.as_ref().map_or(0, |v| v.index);
        if builtin && claimed {
            assert_eq!(index, if witness == "five-fill.bin" { 5 } else { 0 });
        }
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
        let times = if rule == RefundRule::ProvenEmpty {
            // Disappear until long after either challenge timer would have
            // opened. Even a different relayer cannot collect on time alone.
            let late = terms.expiry_timestamp + 86400;
            time(&mut vm, late);
            send(&mut vm, &relayer, request(program, watch.intent), false);
            send(
                &mut vm,
                &relayer,
                refund(program, watch.intent, watch.maker),
                false,
            );
            assert_eq!(vm.get_account(&escrow).unwrap(), open);
            vec![late]
        } else if claimed {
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
            let mut packets = if claimed {
                relay
                    .claim_packets(&state, &lane, &order, &pin, &proof, |n| {
                        vm.minimum_balance_for_rent_exemption(n)
                    })
                    .unwrap()
            } else {
                vec![relay
                    .recover(&state, now, &lane, &order, &pin, &proof)
                    .unwrap()
                    .to_vec()]
            };
            let staged = packets.len() > 1;
            if staged {
                assert!(claimed);
                assert!(relay.claim(&state, &lane, &order, &pin, &proof).is_err());
                abandon_bad_upload(&vm, &packets, &signers, escrow);
            } else if claimed {
                assert_eq!(index, 0);
                assert_eq!(
                    packets[0],
                    relay.claim(&state, &lane, &order, &pin, &proof).unwrap()
                );
            }
            let ixs = packets.pop().unwrap();
            for upload in packets {
                price += send_packet(&mut vm, &upload, &signers, true, 0);
                assert_eq!(vm.get_account(&escrow).unwrap(), current);
                let a = vm.get_account(&relay.result).unwrap();
                assert_eq!(a.owner, adapter);
                assert_eq!(
                    &a.data[..8],
                    dreggference_wire::solana_fill::origin::STAGING_TAG
                );
                let cursor = u32::from_le_bytes(a.data[8..12].try_into().unwrap()) as usize;
                assert!(cursor > 0 && cursor < proof.len());
                assert_eq!(a.data[12..12 + cursor], proof[..cursor]);
                assert_eq!(
                    a.lamports,
                    vm.minimum_balance_for_rent_exemption(a.data.len())
                );
                eprintln!(
                    "staged_bytes={} transient_rent={}",
                    a.data.len(),
                    a.lamports
                );
            }
            let response = ixs.len() - 2;
            let verify = if staged { 0 } else { 1 };
            let strict = rule == RefundRule::ProvenEmpty;
            if strict {
                assert_eq!(
                    state.plan(terms.expiry_timestamp, None),
                    Some(Next::WaitUntil(terms.expiry_timestamp + 1))
                );
                assert_eq!(state.plan(now, None), Some(Next::RequireAbsence));
                let mut swapped = ixs.clone();
                if claimed {
                    let mut naked = refund(program, watch.intent, watch.maker);
                    naked.accounts.push(ixs[response].accounts[2].clone());
                    swapped[response] = naked;
                } else {
                    swapped[response].accounts[1].pubkey = solver;
                }
                send_packet(&mut vm, &swapped, &signers, false, 0);
            }
            if staged {
                // An unfinished adapter-owned account cannot serve as a claim record.
                send(&mut vm, &relayer, ixs[response].clone(), false);
                let mut wrong_offset = ixs.clone();
                wrong_offset[verify].data[1] ^= 1;
                send_packet(&mut vm, &wrong_offset, &signers, false, 0);
                if strict && index != 0 {
                    let mut unpaid = ixs.clone();
                    unpaid.remove(response - 1);
                    send_packet(&mut vm, &unpaid, &signers, false, 0);
                }
            }
            // In a staged fill the last byte belongs to the compressed
            // path. Retrying with a corrected suffix reuses the same prefix.
            let mut bad = ixs.clone();
            *bad[verify].data.last_mut().unwrap() ^= 1;
            send_packet(&mut vm, &bad, &signers, false, 0);
            let mut alternate = cp.clone();
            alternate.data[8] ^= 1;
            vm.set_account(checkpoint, alternate).unwrap();
            send_packet(&mut vm, &ixs, &signers, false, 0);
            vm.set_account(checkpoint, cp.clone()).unwrap();
            assert_eq!(vm.get_account(&escrow).unwrap(), current);
            assert_eq!(vm.get_balance(&solver).unwrap_or(0), 0);
            assert_eq!(vm.get_balance(&watch.maker), Some(before));
            let extra = if strict && index != 0 {
                let siblings = (0..16)
                    .map(|level| ((index >> (2 * level)) & 3) as usize)
                    .sum::<usize>();
                4 + 32 * siblings
            } else {
                0
            };
            let expected = current.data.len() + extra;
            let top_up = vm.minimum_balance_for_rent_exemption(expected) - reserved_rent;
            price += send_packet(&mut vm, &ixs, &signers, true, top_up);
            assert_eq!(vm.get_balance(&relay.result).unwrap_or(0), 0);
            assert_eq!(vm.get_account(&escrow).unwrap().data.len(), expected);
            assert_eq!(vm.get_account(&checkpoint).unwrap(), cp);
            prior = current;
        }
        let final_account = vm.get_account(&escrow).unwrap();
        let retained_rent = vm.minimum_balance_for_rent_exemption(final_account.data.len());
        assert_eq!(final_account.lamports, retained_rent);
        eprintln!("rule={rule:?} claimed={claimed} funded={amount} PDA={} rent={retained_rent} top_up={} {price:?}",
            final_account.data.len(), retained_rent - reserved_rent);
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
        // Reopen from a fresh bank read with no prior snapshot, receipt,
        // event stream or remembered amount. Use the proof only as oracle.
        let cold = watch
            .resume(
                lane.genesis,
                escrow,
                final_account.owner,
                &final_account.data,
                None,
            )
            .unwrap();
        let recovered = cold.destination_opening();
        if claimed && rule == RefundRule::ProvenEmpty {
            let recovered = recovered.unwrap();
            let reference = reference.unwrap();
            assert_eq!(reference.legacy, *ORDER_LOG);
            assert_eq!(recovered.index, reference.index);
            assert_eq!(recovered.note, reference.note);
            assert_eq!(recovered.root, reference.committed_root);
            assert_eq!(recovered.path.len(), 16);
            assert_eq!(
                dreggference_wire::pool5_joinsplit_evm::evm_path_root(
                    &recovered.note.commitment(),
                    &recovered.path
                ),
                recovered.root
            );
            let mut corrupt = final_account.data.clone();
            corrupt.pop();
            let resume = |b: &[u8], prior: Option<&[u8]>| {
                watch.resume(lane.genesis, escrow, final_account.owner, b, prior)
            };
            assert!(resume(&corrupt, None).is_none());
            if recovered.index > 0 {
                let mut corrupt = final_account.data.clone();
                corrupt[open.data.len()..open.data.len() + 4].fill(0);
                assert!(resume(&corrupt, None).is_none());
                let mut corrupt = final_account.data.clone();
                *corrupt.last_mut().unwrap() ^= 1;
                assert!(resume(&corrupt, Some(&final_account.data)).is_none());
            }
            let bytes = restart::opening(&watch, escrow, &final_account);
            assert_eq!(bytes[..32], reference.committed_root);
            assert_eq!(bytes[32..48], reference.note.amount.to_be_bytes());
            assert_eq!(bytes[48..52], reference.index.to_be_bytes());
            assert!(bytes[52..].iter().copied().eq(recovered
                .path
                .iter()
                .flat_map(|s| s.siblings.into_iter().flatten())));
            eprintln!(
                "cold opening index={} amount={} siblings={}",
                recovered.index,
                recovered.note.amount,
                recovered.path.len() * 3
            );
            opening = Some(bytes);
        } else {
            assert!(recovered.is_none());
        }
        let outcome = if claimed {
            EscrowLifecycle::SettledOpenSolana {
                payout_account: solver.to_bytes(),
            }
        } else {
            EscrowLifecycle::RefundedToMaker
        };
        assert_eq!(final_state.plan(0, None), Some(Next::Terminal(outcome)));
    }
    opening
}
