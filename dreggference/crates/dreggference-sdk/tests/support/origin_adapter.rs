//! The local test committee signs the captured execution hash. On a staged fill, the final packet
//! verifies the uploaded witness, pays the solver and closes the scratch
//! account atomically. A fresh process recovers the buyer's opening.
use super::*;
#[path = "origin_history.rs"]
mod history;
use adapter::{Relay, RESULT_BYTES};
pub(super) use history::Archive;
use recovery::{Next, OriginWatch};
use std::path::PathBuf;

/// Moving rent to scratch and back is free. A successful strict payout
/// can also fund new, permanent PDA bytes from the relayer's balance.
fn send_packet(
    vm: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    success: bool,
    top_up: u64,
) -> Price {
    let total = |vm: &LiteSVM| {
        signers
            .iter()
            .map(|k| vm.get_balance(&k.pubkey()).unwrap_or(0))
            .sum::<u64>()
    };
    let before = total(vm);
    let prior: Vec<_> = signers[1..]
        .iter()
        .map(|k| vm.get_account(&k.pubkey()))
        .collect();
    let price = packet(vm, ixs, signers, success);
    assert_eq!(total(vm) + price.fee + top_up, before);
    if !success {
        for (k, old) in signers[1..].iter().zip(prior) {
            assert_eq!(vm.get_account(&k.pubkey()), old);
        }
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
    let directory = std::env::var_os("SOLANA_EVIDENCE_DIR");
    let builtin = directory.is_none();
    let fixtures = directory
        .map(PathBuf::from)
        .unwrap_or_else(|| base.join("../dreggference-wire/tests/fixtures/solana-fill-evidence"));
    // Pin the funded order independently of the supplied evidence.
    let (lane, order, terms, fill) = fixture(ORDER_LOG);
    exercise(
        (lane, order, terms),
        Keypair::new(),
        Address::from(fill.payout_account),
        Address::new_unique(),
        rule,
        fill.claim.fill_timestamp - 1,
        None,
        if builtin {
            finality::recorded_vault()
        } else {
            finality::emitted_vault()
        },
        |_| {
            let read = |file: &str| std::fs::read(fixtures.join(file)).unwrap();
            let fill = |prefix: &str, index| {
                (
                    Expected::Fixture(index),
                    read(&format!("{prefix}pin.bin")),
                    read(&format!("{prefix}fill.bin")),
                )
            };
            let mut cases = vec![
                fill("", builtin.then_some(0)),
                (Expected::Empty, read("empty-pin.bin"), read("empty.bin")),
            ];
            if builtin {
                let gap = read("large-empty.bin");
                assert!(gap.len() > 3500);
                cases.push((Expected::Empty, read("large-empty-pin.bin"), gap));
                // Leave the last exported opening at the original position 5.
                for (prefix, index) in [
                    ("five-", 5),
                    ("v3-", 0),
                    ("high-", 5),
                    ("large-", 255),
                    ("v5-", 5),
                    ("v4-", 5),
                ] {
                    cases.push(fill(prefix, Some(index)));
                }
            }
            cases
        },
    )
}

pub(super) enum Expected {
    Fill,
    History(bool, Archive),
    Empty,
    // The offline fixture additionally fixes the entire original event.
    Fixture(Option<u32>),
}

/// The destination learns the signed order only after a successful reserve
/// and a matching, fully funded PDA read. Each returned case (outcome,
/// checkpoint, evidence) runs on a separate fork of that same bank.
pub(super) fn exercise(
    (lane, order, terms): (SolanaFillLane, SolanaOpenOrder, CrossChainCoReceiptTerms),
    maker: Keypair,
    solver: Address,
    adapter: Address,
    rule: RefundRule,
    now: u64,
    call: Option<&origin_lair::Request>,
    vault_code: [u8; 32],
    after_funding: impl FnOnce(&[u8]) -> Vec<(Expected, Vec<u8>, Vec<u8>)>,
) -> Option<Vec<u8>> {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let so = std::env::var_os("DREGG_FILL_ADAPTER_SO")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            base.join("../dreggference-fill-adapter/target/deploy/dreggference_fill_adapter.so")
        });
    let program = Address::from(lane.program);
    let relayer = Keypair::new();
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
    let mut funded = finality::vm();
    funded
        .add_program_from_file(program, program_path())
        .unwrap();
    funded.add_program_from_file(adapter, so).unwrap();
    finality::enroll(&mut funded, adapter, &lane, vault_code);
    funded
        .airdrop(&maker.pubkey(), amount + 100_000_000)
        .unwrap();
    funded.airdrop(&relayer.pubkey(), 100_000_000).unwrap();
    time(&mut funded, now);
    let initial = funded.get_balance(&watch.maker).unwrap();
    let (funding, signed) = signed_packet(
        &mut funded,
        &[reserve(&lane, order, &terms, watch.maker, adapter, rule)],
        &[&maker],
        true,
    );
    drop(maker);
    let open = funded.get_account(&escrow).unwrap();
    let reserved_rent = funded.minimum_balance_for_rent_exemption(open.data.len());
    assert_eq!(open.lamports, amount + reserved_rent);
    assert_eq!(
        initial,
        funded.get_balance(&watch.maker).unwrap() + open.lamports + funding.fee
    );
    let live = watch
        .policy
        .read(program, watch.intent, escrow, open.owner, &open.data)
        .unwrap();
    assert_eq!(live.maker, watch.maker.to_bytes());
    assert_eq!(live.terms, terms);
    if let Some(call) = call {
        call.check_open(&open.data);
    }
    funded_call(&live, &lane, &order, now, terms.min_buy_amount, solver).unwrap();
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
    for (expected, raw, proof) in after_funding(&signed) {
        let claimed = !matches!(expected, Expected::Empty | Expected::History(false, _));
        let decision = call.map(|call| {
            call.plan(
                !claimed,
                &raw,
                &proof,
                match &expected {
                    Expected::History(_, a) => &a.headers,
                    _ => &[],
                },
            )
        });
        let mut price = funding;
        let mut vm = funded.clone();
        let trace_paid = rule == RefundRule::ProvenEmpty
            && raw.as_slice()
                == include_bytes!(
                    "../../../dreggference-wire/tests/fixtures/solana-fill-evidence/pin.bin"
                );
        let checkpoint = finality::write_capture(&mut vm, adapter, &raw, trace_paid);
        let source = checkpoint;
        let retained = vm.get_account(&source).unwrap();
        let solver_before = vm.get_balance(&solver).unwrap_or(0);
        let tip = Checkpoint::decode(&raw).unwrap();
        let cursor = Keypair::new();
        let walk_relay = Relay {
            payer,
            checkpoint: source,
            result: cursor.pubkey(),
            rent,
        };
        let walk = if let Expected::History(_, archive) = &expected {
            assert_eq!(rule, RefundRule::ProvenEmpty);
            assert!(dreggference_wire::solana_fill::evidence::verify(&tip, &proof).is_err());
            assert!(dreggference_wire::solana_fill::evidence::verify_empty(&tip, &proof).is_err());
            let plan = |mode| {
                archive.plan(
                    &vm,
                    &walk_relay,
                    adapter,
                    lane.spine_scope,
                    tip,
                    &proof,
                    mode,
                )
            };
            Some((
                plan(adapter::history::Transport::Raw),
                plan(adapter::history::Transport::Delta),
            ))
        } else {
            None
        };
        let pin = walk.as_ref().map_or(tip, |(_, plan)| plan.pin());
        let checkpoint = if walk.is_some() {
            cursor.pubkey()
        } else {
            source
        };
        let reference = claimed
            .then(|| dreggference_wire::solana_fill::evidence::verify(&pin, &proof).unwrap());
        let index = reference.as_ref().map_or(0, |v| v.index);
        if let Some(v) = &reference {
            assert_eq!(v.fill.payout_account, solver.to_bytes());
            assert!(v.fill.claim.fill_timestamp >= now);
            if let Expected::Fixture(position) = expected {
                assert_eq!(v.legacy, *ORDER_LOG);
                if let Some(position) = position {
                    assert_eq!(index, position);
                }
            }
        }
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
            vec![reference.as_ref().unwrap().fill.claim.fill_timestamp]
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
            let (pin, relay) = if let Some((_, walk)) = &walk {
                assert!(walk.settlement(payer, cursor.pubkey(), rent).is_err());
                walk.settlement(payer, scratch.pubkey(), rent).unwrap()
            } else {
                (
                    pin,
                    Relay {
                        payer,
                        checkpoint,
                        result: scratch.pubkey(),
                        rent,
                    },
                )
            };
            let packets = if claimed {
                relay
                    .claim_packets(&state, &lane, &order, &pin, &proof, |n| {
                        vm.minimum_balance_for_rent_exemption(n)
                    })
                    .unwrap()
            } else {
                relay
                    .recover_packets(&state, now, &lane, &order, &pin, &proof, |n| {
                        vm.minimum_balance_for_rent_exemption(n)
                    })
                    .unwrap()
            };
            if claimed && walk.is_none() && trace_paid {
                use solana_program_runtime::__private::InstructionError;
                use solana_transaction_error::TransactionError;
                // Same owner and exact bytes at any other address are insufficient.
                let mut copied = vm.clone();
                let alias = Address::new_unique();
                copied.set_account(alias, retained.clone()).unwrap();
                let mut aliased = packets.clone();
                let last = aliased.last_mut().unwrap();
                let at = last.iter().position(|ix| ix.program_id == adapter).unwrap();
                assert_eq!(last[at].accounts[0].pubkey, source);
                last[at].accounts[0].pubkey = alias;
                for upload in &aliased[..aliased.len() - 1] {
                    send_packet(&mut copied, upload, &signers, true, 0);
                }
                assert_eq!(
                    finality::tx(&mut copied, aliased.last().unwrap(), &signers),
                    Err(TransactionError::InstructionError(
                        at as u8,
                        InstructionError::InvalidAccountData
                    ))
                );
                assert_eq!(copied.get_account(&escrow).unwrap(), open);
                // Reuse the exact funded account and actual witness on both forks.
                for optimistic in [false, true] {
                    let mut fork = funded.clone();
                    time(&mut fork, now);
                    if optimistic {
                        finality::optimistic(&mut fork, adapter, &raw);
                    }
                    for upload in &packets[..packets.len() - 1] {
                        send_packet(&mut fork, upload, &signers, true, 0);
                    }
                    let last = packets.last().unwrap();
                    let at = last.iter().position(|ix| ix.program_id == adapter).unwrap();
                    let reason = if optimistic {
                        InstructionError::InvalidInstructionData
                    } else {
                        InstructionError::InvalidAccountData
                    };
                    assert_eq!(
                        finality::tx(&mut fork, last, &signers),
                        Err(TransactionError::InstructionError(at as u8, reason))
                    );
                    assert_eq!(fork.get_account(&escrow).unwrap(), open);
                    assert_eq!(fork.get_balance(&solver).unwrap_or(0), 0);
                    eprintln!(
                        "funded fill refused with {} head",
                        if optimistic {
                            "attested-only target under sibling"
                        } else {
                            "uninitialized"
                        }
                    );
                }
            }
            if let (Some((raw, w)), Expected::History(_, archive)) = (&walk, &expected) {
                assert_eq!(raw.pin(), w.pin());
                eprintln!("raw control");
                history::descend(
                    &mut vm.clone(),
                    &walk_relay,
                    adapter,
                    [&relayer, &cursor],
                    raw,
                    escrow,
                    archive,
                    &proof,
                    adapter::history::Transport::Raw,
                );
                eprintln!("delta settlement");
                price += history::descend(
                    &mut vm,
                    &walk_relay,
                    adapter,
                    [&relayer, &cursor],
                    w,
                    escrow,
                    archive,
                    &proof,
                    adapter::history::Transport::Delta,
                );
            }
            let cp = vm.get_account(&checkpoint).unwrap();
            let staged = packets.len() > 1;
            let inline = if claimed {
                relay.claim(&state, &lane, &order, &pin, &proof)
            } else {
                relay.recover(&state, now, &lane, &order, &pin, &proof)
            };
            if staged {
                assert!(inline.is_err());
                abandon_bad_upload(&vm, &packets, &signers, escrow);
            } else if let Ok(inline) = inline {
                assert_eq!(index, 0);
                assert_eq!(packets[0], inline);
            } else {
                // The whole staged witness fits beside account creation.
                let complete = &packets[0][1];
                assert_eq!(complete.data[0], if claimed { 5 } else { 6 });
                assert_eq!(&complete.data[1..5], &[0; 4]);
                assert_eq!(&complete.data[5..], proof);
            }
            let mut remaining = packets.clone();
            while remaining.len() > 1 {
                // Lose the upload acknowledgement. Only the authenticated
                // scratch read identifies the next packet, even on retry.
                price += send_packet(&mut vm, &remaining[0], &signers, true, 0);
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
                let resume = |owner, data: &[u8]| {
                    relay.resume_packets(adapter, relay.result, owner, data, &proof, &packets)
                };
                assert!(resume(program, &a.data).is_err());
                let mut damaged = a.data.clone();
                damaged[12] ^= 1;
                assert!(resume(a.owner, &damaged).is_err());
                let next = resume(a.owner, &a.data).unwrap();
                assert_eq!(next, remaining[1..]);
                remaining = next;
                eprintln!(
                    "staged_bytes={} transient_rent={}",
                    a.data.len(),
                    a.lamports
                );
            }
            let ixs = remaining.pop().unwrap();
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
                // Fail only after verification and movement of the principal.
                // Even the response must roll back if scratch close fails.
                let mut broken_close = ixs.clone();
                broken_close.last_mut().unwrap().data[0] = 0xff;
                send_packet(&mut vm, &broken_close, &signers, false, 0);
            }
            if staged {
                // A challenge timer can authorize recovery on its own.
                // Every evidence-dependent response must reject staging.
                if strict || claimed {
                    send(&mut vm, &relayer, ixs[response].clone(), false);
                }
                let mut wrong_offset = ixs.clone();
                wrong_offset[verify].data[1] ^= 1;
                send_packet(&mut vm, &wrong_offset, &signers, false, 0);
                if strict && claimed && index != 0 {
                    let mut unpaid = ixs.clone();
                    unpaid.remove(response - 1);
                    send_packet(&mut vm, &unpaid, &signers, false, 0);
                }
            }
            // Retrying with a corrected suffix reuses the same prefix.
            let mut bad = ixs.clone();
            *bad[verify].data.last_mut().unwrap() ^= 1;
            send_packet(&mut vm, &bad, &signers, false, 0);
            // Keep administrative mutations on discarded forks. The paying
            // bank never installs a historical hash or cursor by hand.
            let reject = |candidate| {
                let mut fork = vm.clone();
                fork.set_account(checkpoint, candidate).unwrap();
                send_packet(&mut fork, &ixs, &signers, false, 0);
                assert_eq!(fork.get_account(&escrow).unwrap(), current);
            };
            let mut wrong_owner = cp.clone();
            wrong_owner.owner = Address::new_unique();
            reject(wrong_owner);
            for offset in [8, 40] {
                let mut alternate = cp.clone();
                alternate.data[offset] ^= 1;
                reject(alternate);
            }
            if walk.is_some() {
                // Even an adapter-owned cursor with the right block hash
                // must enforce the last height and timestamp constraints.
                let mut height = cp.clone();
                height.data[139] ^= 1;
                reject(height);
                let mut date = cp.clone();
                date.data[140..148].fill(0);
                reject(date);
            }
            assert_eq!(vm.get_account(&escrow).unwrap(), current);
            assert_eq!(vm.get_balance(&solver).unwrap_or(0), 0);
            assert_eq!(vm.get_balance(&watch.maker), Some(before));
            let extra = if strict && claimed && index != 0 {
                let siblings = (0..16)
                    .map(|level| ((index >> (2 * level)) & 3) as usize)
                    .sum::<usize>();
                4 + 32 * siblings
            } else {
                0
            };
            let expected = current.data.len() + extra;
            let top_up = vm.minimum_balance_for_rent_exemption(expected) - reserved_rent;
            let (terminal, final_signers) = if let Some((_, walk)) = &walk {
                use adapter::history::Reclaim;
                use dreggference_sdk::pool_tab::SOLANA_V1_TX_MAX_BYTES as LIMIT;
                let Reclaim::Combined {
                    packet: terminal,
                    signers: required,
                } = walk.reclaim(&relay, &ixs).unwrap()
                else {
                    panic!("expected combined close")
                };
                let keys = vec![&relayer, &scratch, &cursor];
                assert_eq!(required, [payer, scratch.pubkey(), cursor.pubkey()]);
                // Serialize the real signed v1 shape at the boundary. Padding
                // tests the planner only. Submit the genuine evidence below.
                let size = |packet: &[Instruction]| {
                    let tx = build_zk_tx_v1(
                        packet,
                        &payer,
                        &keys,
                        vm.latest_blockhash(),
                        Some(1_400_000),
                    )
                    .unwrap();
                    tx.message.serialize().len() + 64 * tx.signatures.len()
                };
                let mut boundary = ixs.clone();
                let n = boundary[verify].data.len() + LIMIT - size(&terminal);
                boundary[verify].data.resize(n, 0);
                let Reclaim::Combined { packet, .. } = walk.reclaim(&relay, &boundary).unwrap()
                else {
                    panic!("exact fit")
                };
                assert_eq!(size(&packet), LIMIT);
                boundary[verify].data.push(0);
                assert_eq!(
                    walk.reclaim(&relay, &boundary).unwrap(),
                    Reclaim::Separate {
                        close: walk_relay.close(adapter),
                        signers: [payer, cursor.pubkey()]
                    }
                );
                boundary[verify].data.resize(LIMIT, 0);
                assert!(walk.reclaim(&relay, &boundary).is_err());
                // Exercise an independent settlement followed by cleanup too.
                let mut separate = vm.clone();
                send_packet(&mut separate, &ixs, &signers, true, top_up);
                assert_eq!(separate.get_account(&checkpoint).unwrap(), cp);
                send_packet(
                    &mut separate,
                    &[walk_relay.close(adapter)],
                    &[&relayer, &cursor],
                    true,
                    0,
                );
                assert_eq!(separate.get_balance(&checkpoint).unwrap_or(0), 0);
                // Fail the second close after consuming the reservation
                // and closing the evidence. Both balances must roll back.
                let mut broken = terminal.clone();
                broken.last_mut().unwrap().data[0] = 0xff;
                send_packet(&mut vm, &broken, &keys, false, 0);
                assert_eq!(vm.get_account(&escrow).unwrap(), current);
                (terminal, keys)
            } else {
                (ixs.clone(), signers.to_vec())
            };
            price += send_packet(&mut vm, &terminal, &final_signers, true, top_up);
            assert_eq!(vm.get_balance(&relay.result).unwrap_or(0), 0);
            let decided = vm.get_account(&escrow).unwrap();
            assert_eq!(decided.data.len(), expected);
            if strict {
                // A lost reply cannot pay twice or leak transient rent.
                send_packet(&mut vm, &terminal, &final_signers, false, 0);
                assert_eq!(vm.get_account(&escrow).unwrap(), decided);
            }
            if let Some((_, walk)) = &walk {
                assert_eq!(vm.get_balance(&checkpoint).unwrap_or(0), 0);
                // Recreate even the cursor, using fresh signed transactions.
                // Verification succeeds again. The reservation remains spent.
                let mut duplicate = vm.clone();
                for (page, _) in walk.remaining(checkpoint, None).unwrap() {
                    send_packet(&mut duplicate, page, &[&relayer, &cursor], true, 0);
                }
                assert_eq!(duplicate.get_account(&checkpoint).unwrap(), cp);
                for upload in &packets[..packets.len() - 1] {
                    send_packet(&mut duplicate, upload, &signers, true, 0);
                }
                send_packet(&mut duplicate, &terminal, &final_signers, false, 0);
                assert_eq!(duplicate.get_account(&escrow).unwrap(), decided);
            }
            assert_eq!(vm.get_account(&source).unwrap(), retained);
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
        if let (Some(call), Some(decision)) = (call, decision) {
            assert_eq!(final_account.owner, program);
            let id = call.confirm(
                decision,
                &final_account.data,
                if claimed { solver } else { watch.maker },
                amount,
                watch.intent,
            );
            // Aggregate public counters only. Never export controller archives.
            println!(
                "\nconfirmed {} {} {} {} {} {} {} {} {} {} {}",
                if claimed { "paid" } else { "refunded" },
                origin_ipc::hex(&watch.intent),
                origin_ipc::hex(&id),
                amount,
                price.packets,
                price.bytes,
                price.cu,
                price.peak_bytes,
                price.peak_cu,
                price.fee,
                retained_rent
            );
        }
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
            if let Some(dir) = std::env::var_os("DWW_FINALITY_TRACE") {
                if trace_paid {
                    use std::io::Write;
                    let mut file =
                        std::fs::File::create_new(PathBuf::from(dir).join("paid.bin")).unwrap();
                    let verified = reference.as_ref().unwrap();
                    file.write_all(&retained.data).unwrap();
                    file.write_all(&verified.legacy).unwrap();
                    file.write_all(&watch.intent).unwrap();
                    for n in [
                        amount,
                        open.lamports,
                        final_account.lamports,
                        solver_before,
                        vm.get_balance(&solver).unwrap(),
                    ] {
                        file.write_all(&n.to_be_bytes()).unwrap();
                    }
                    let record = verified.record().unwrap();
                    for data in [&open.data, &final_account.data, &record] {
                        file.write_all(&u32::try_from(data.len()).unwrap().to_be_bytes())
                            .unwrap();
                        file.write_all(data).unwrap();
                    }
                    file.sync_all().unwrap();
                }
            }
            let recovered = recovered.unwrap();
            let reference = reference.unwrap();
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
