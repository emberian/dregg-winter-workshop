//! Local Chrome → Osaka Anvil event. The signed checkpoint test uses
//! a private Fulu committee over real execution hashes. Mainnet tests
//! exercise the same writer separately, without a workshop payout.
//! SOLANA_FILL_BIN replaces the log-only test fixture. SOLANA_FILL_PIN
//! and SOLANA_FILL_EVIDENCE replace the positive pin and witness together
//! for the same independently selected order in the deadline race.
//! The signed adapter test runs all built-in cases or one fresh
//! SOLANA_EVIDENCE_DIR. SOLANA_OPENING_BIN receives the last strict
//! opening, exported by a child that sees only the terminal bank read.
//! origin_ipc::signed_named_forward instead funds an approved fresh order
//! over stdin/stdout before the local destination submits a fill.
use dreggference_sdk::{pool_tab::build_zk_tx_v1, spine_vault::origin::*};
use dreggference_wire::{
    interchain::*,
    solana_fill::{evidence::Checkpoint, origin::ROOT_TAG, SolanaFillLane},
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "support/named_forward.rs"]
mod named_forward;
#[path = "../support/observer.rs"]
mod observer;
#[path = "support/origin_ipc.rs"]
mod origin_ipc;
#[path = "support/origin_lair.rs"]
mod origin_lair;
#[path = "support/origin_restart.rs"]
mod restart;
use panzk_zkvm::{
    captp_vat::MembraneRegistry,
    lair::interchain::{SCHEMA_ESCROW_OUTCOME_V1, SCHEMA_OPEN_SOLANA_PAYOUT_V1},
};

#[derive(Clone, Copy, Debug)]
struct Price {
    packets: usize,
    bytes: usize,
    cu: u64,
    fee: u64,
    peak_cu: u64,
    peak_bytes: usize,
}

impl std::ops::AddAssign for Price {
    fn add_assign(&mut self, rhs: Self) {
        self.packets += rhs.packets;
        self.bytes += rhs.bytes;
        self.cu += rhs.cu;
        self.fee += rhs.fee;
        self.peak_cu = self.peak_cu.max(rhs.peak_cu);
        self.peak_bytes = self.peak_bytes.max(rhs.peak_bytes);
    }
}

fn send(vm: &mut LiteSVM, payer: &Keypair, ix: Instruction, ok: bool) -> Price {
    packet(vm, &[ix], &[payer], ok)
}

fn packet(vm: &mut LiteSVM, ixs: &[Instruction], signers: &[&Keypair], ok: bool) -> Price {
    signed_packet(vm, ixs, signers, ok).0
}

/// Keep the actual fee payer signature and its preimage for the solver.
fn signed_packet(
    vm: &mut LiteSVM,
    ixs: &[Instruction],
    signers: &[&Keypair],
    ok: bool,
) -> (Price, Vec<u8>) {
    vm.expire_blockhash();
    let ops = ixs.iter().map(|ix| ix.data[0]).collect::<Vec<_>>();
    let tx = build_zk_tx_v1(
        ixs,
        &signers[0].pubkey(),
        signers,
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let message = tx.message.serialize();
    let bytes = message.len() + 64 * tx.signatures.len();
    let signed = [
        signers[0].pubkey().as_ref(),
        tx.signatures[0].as_ref(),
        &message,
    ]
    .concat();
    assert!(bytes <= 4096, "{bytes} signed bytes");
    let sent = vm.send_transaction(tx);
    let meta = if ok {
        sent.unwrap_or_else(|e| panic!("ops={ops:?} signed bytes={bytes} {e:?}"))
    } else {
        sent.expect_err("unexpected acceptance").meta
    };
    let price = Price {
        packets: 1,
        bytes,
        cu: meta.compute_units_consumed,
        fee: meta.fee,
        peak_cu: meta.compute_units_consumed,
        peak_bytes: bytes,
    };
    eprintln!("ops={ops:?} ok={ok} {price:?}");
    (price, signed)
}
fn time(vm: &mut LiteSVM, t: u64) {
    let mut c = vm.get_sysvar::<Clock>();
    c.unix_timestamp = t.try_into().unwrap();
    vm.set_sysvar(&c);
}

const ORDER_LOG: &[u8; 852] = include_bytes!("fixtures/solana-fill.bin");

fn evidence_bytes() -> Vec<u8> {
    std::env::var_os("SOLANA_FILL_BIN")
        .map(|p| std::fs::read(p).unwrap())
        .unwrap_or_else(|| ORDER_LOG.to_vec())
}

fn program_path() -> std::path::PathBuf {
    std::env::var_os("DREGG_PROGRAM_SO")
        .map(Into::into)
        .unwrap_or_else(|| {
            std::path::PathBuf::from(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../dreggference-program/target/deploy/dreggference_program.so"
            ))
        })
}

fn fixture(
    b: &[u8],
) -> (
    SolanaFillLane,
    SolanaOpenOrder,
    CrossChainCoReceiptTerms,
    SolanaOpenFill,
) {
    assert_eq!(b.len(), 852);
    let word = |i: usize| -> [u8; 32] { b[i..i + 32].try_into().unwrap() };
    let lane = SolanaFillLane {
        program: word(0),
        genesis: word(32),
        origin_pool: word(64),
        chain_id: u64::from_be_bytes(b[96..104].try_into().unwrap()),
        vault: b[104..124].try_into().unwrap(),
        target_pool: word(124),
        spine_scope: word(156),
    };
    let order = SolanaOpenOrder { salt: word(188) };
    let terms = CrossChainCoReceiptTerms::decode(&b[220..596]).unwrap();
    let topics = [word(596), word(628), word(660), word(692)];
    let (fill, _) = lane
        .candidate(&order, &terms, lane.vault, &topics, &b[724..])
        .unwrap();
    let mut altered = b[724..].to_vec();
    altered[64] ^= 1;
    assert!(lane
        .candidate(&order, &terms, lane.vault, &topics, &altered)
        .is_err());
    (lane, order, terms, fill)
}

#[test]
fn open_solver_or_timeout() {
    let b = evidence_bytes();
    let (lane, order, terms, fill) = fixture(&b);
    let ts = fill.claim.fill_timestamp;
    let expiry = terms.expiry_timestamp;
    let id = terms.intent_id();
    let amount = terms.sell_amount as u64;
    let program = Address::new_from_array(lane.program);
    let winner = Address::new_from_array(fill.payout_account);
    let mut high = fill.payout_account;
    high[0] ^= 1;
    let wrong = Address::new_from_array(high);
    let maker = Keypair::new();
    let relayer = Keypair::new();
    let adapter = Address::new_unique();
    let obs = Address::new_unique();
    let policy = OriginPolicy {
        adapter,
        spine: lane.spine_scope,
        rule: RefundRule::decode(10),
    };
    let escrow = reservation(program, id);
    let sibling = [73; 32];
    let root = evm_merkle_node_hash(&sibling, &fill.leaf_hash());
    let data = [
        ROOT_TAG,
        &lane.spine_scope,
        &terms.target_chain_scope,
        &root,
    ]
    .concat();
    let record = Account {
        lamports: 10_000_000,
        data,
        owner: adapter,
        executable: false,
        rent_epoch: 0,
    };
    let pay = |to, index| claim(program, id, to, obs, ts, index, &[sibling]);
    for mode in 0..3 {
        let mut vm = LiteSVM::new();
        vm.add_program_from_file(program, program_path()).unwrap();
        for key in [winner, wrong, maker.pubkey(), relayer.pubkey()] {
            vm.airdrop(&key, amount + 100_000_000).unwrap();
        }
        time(&mut vm, ts - 1);
        let fund = reserve(&lane, order, &terms, maker.pubkey(), adapter, policy.rule);
        send(&mut vm, &maker, fund.clone(), true);
        let account = vm.get_account(&escrow).unwrap();
        let read =
            |policy: &OriginPolicy| policy.read(program, id, escrow, account.owner, &account.data);
        assert!(read(&OriginPolicy {
            rule: RefundRule::decode(1),
            ..policy
        })
        .is_none());
        assert!(read(&OriginPolicy {
            adapter: wrong,
            ..policy
        })
        .is_none());
        let delivered = b[772..788].try_into().map(u128::from_be_bytes).unwrap();
        let (call, note) = funded_call(
            &read(&policy).unwrap(),
            &lane,
            &order,
            ts - 1,
            delivered,
            winner,
        )
        .unwrap();
        assert_eq!(&call[484..], &fill.payout_account);
        assert_eq!(note.commitment(), b[788..820]);
        let locked = vm.get_balance(&escrow).unwrap();
        let before = vm.get_balance(&maker.pubkey()).unwrap();
        let w = vm.get_balance(&winner).unwrap();
        let view = |vm: &LiteSVM| {
            let a = vm.get_account(&escrow).unwrap();
            policy
                .observe(program, id, escrow, a.owner, &a.data)
                .unwrap()
        };
        let status = |vm: &LiteSVM| view(vm).escrows[&id].1;
        let mut lair = observer::observer(10);
        let registry = MembraneRegistry::new();
        let watch = lair
            .watch_escrow(&view(&vm), id, &registry, [9; 50], vec![], 10, 50, [1; 4])
            .unwrap();
        assert_eq!(status(&vm), EscrowLifecycle::Open);
        assert!(lair
            .poll_escrow(watch, &view(&vm), &registry, 11, [4; 4])
            .unwrap()
            .is_none());
        time(&mut vm, ts);
        if mode != 0 {
            time(&mut vm, expiry + 10);
            send(&mut vm, &relayer, request(program, id), false);
            time(&mut vm, expiry + 11);
            send(&mut vm, &relayer, request(program, id), true);
            assert_eq!(
                status(&vm),
                EscrowLifecycle::RefundRequested {
                    requested_at: expiry + 11,
                    challenge_deadline: expiry + 21
                }
            );
            time(&mut vm, expiry + 21);
            send(&mut vm, &relayer, request(program, id), false);
            send(
                &mut vm,
                &relayer,
                refund(program, id, maker.pubkey()),
                false,
            );
        }
        if mode == 2 {
            time(&mut vm, expiry + 22);
            send(&mut vm, &relayer, refund(program, id, wrong), false);
            send(&mut vm, &relayer, refund(program, id, maker.pubkey()), true);
            assert_eq!(status(&vm), EscrowLifecycle::RefundedToMaker);
            assert_eq!(vm.get_balance(&maker.pubkey()), Some(before + amount));
            vm.set_account(obs, record.clone()).unwrap();
        } else {
            vm.set_account(
                obs,
                Account {
                    owner: Address::new_unique(),
                    ..record.clone()
                },
            )
            .unwrap();
            send(&mut vm, &relayer, pay(winner, 1), false);
            for offset in [8, 40, 72] {
                let mut bad = record.clone();
                bad.data[offset] ^= 1;
                vm.set_account(obs, bad).unwrap();
                send(&mut vm, &relayer, pay(winner, 1), false);
            }
            vm.set_account(obs, record.clone()).unwrap();
            send(&mut vm, &relayer, pay(wrong, 1), false);
            send(&mut vm, &relayer, pay(winner, 0), false);
            send(&mut vm, &relayer, pay(winner, 3), false);
            send(&mut vm, &relayer, pay(winner, 1), true);
            assert_eq!(
                status(&vm),
                EscrowLifecycle::SettledOpenSolana {
                    payout_account: fill.payout_account
                }
            );
            assert_eq!(vm.get_balance(&winner), Some(w + amount));
            assert_eq!(vm.get_balance(&maker.pubkey()), Some(before));
        }
        let outcome = lair
            .poll_escrow(watch, &view(&vm), &registry, 15, [4; 4])
            .unwrap()
            .unwrap();
        assert_eq!(
            outcome.resolved_port.schema,
            if mode == 2 {
                SCHEMA_ESCROW_OUTCOME_V1
            } else {
                SCHEMA_OPEN_SOLANA_PAYOUT_V1
            }
        );
        send(&mut vm, &relayer, pay(winner, 1), false);
        time(&mut vm, expiry + 22);
        send(
            &mut vm,
            &relayer,
            refund(program, id, maker.pubkey()),
            false,
        );
        if mode == 0 {
            time(&mut vm, ts);
        }
        send(&mut vm, &maker, fund, false);
        assert_eq!(vm.get_balance(&escrow), Some(locked - amount));
    }
}

/// Competing transactions are both prepared before either sees a result.
/// The origin can distinguish an applied credit from a refund, but it has
/// no oracle for a valid private claim which the relay has withheld.
#[test]
fn competing_at_deadline() {
    use recovery::{Next, Observation, OriginWatch};
    if std::env::var_os("SOLANA_ORIGIN_RESTART").is_some() {
        return restart::child();
    }
    let (lane, order, terms, original) = fixture(ORDER_LOG);
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../dreggference-wire/tests/fixtures/solana-fill-evidence");
    let path = |name| std::fs::read(fixtures.join(name)).unwrap();
    let (positive, witness) = match (
        std::env::var_os("SOLANA_FILL_PIN"),
        std::env::var_os("SOLANA_FILL_EVIDENCE"),
    ) {
        (Some(pin), Some(data)) => (std::fs::read(pin).unwrap(), std::fs::read(data).unwrap()),
        (None, None) => (path("pin.bin"), path("fill.bin")),
        _ => panic!("supply both SOLANA_FILL_PIN and SOLANA_FILL_EVIDENCE"),
    };
    let pin = Checkpoint::decode(&positive).unwrap();
    let program = Address::new_from_array(lane.program);
    let intent = terms.intent_id();
    let maker = Keypair::new();
    let claimant = Keypair::new();
    let canceller = Keypair::new();
    let tracker = OriginWatch {
        genesis: lane.genesis,
        program,
        intent,
        maker: maker.pubkey(),
        policy: OriginPolicy {
            adapter: Address::new_unique(),
            spine: lane.spine_scope,
            rule: RefundRule::decode(10),
        },
    };
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(program, program_path()).unwrap();
    let amount = u64::try_from(terms.sell_amount).unwrap();
    for key in [maker.pubkey(), claimant.pubkey(), canceller.pubkey()] {
        vm.airdrop(&key, amount + 100_000_000).unwrap();
    }
    let escrow = reservation(program, intent);
    let expiry = terms.expiry_timestamp;
    time(&mut vm, original.claim.fill_timestamp - 1);
    send(
        &mut vm,
        &maker,
        reserve(
            &lane,
            order,
            &terms,
            maker.pubkey(),
            tracker.policy.adapter,
            tracker.policy.rule,
        ),
        true,
    );
    let open = vm.get_account(&escrow).unwrap();
    let read = |a: &Account, old: Option<&[u8]>| {
        tracker.resume(lane.genesis, escrow, a.owner, &a.data, old)
    };
    let next = read(&open, None).unwrap();
    let checked = next.checked_fill(&lane, &order, &pin, &witness).unwrap();
    assert_eq!(&checked.legacy[..596], &ORDER_LOG[..596]);
    let mut wrong_order = order;
    wrong_order.salt[0] ^= 1;
    assert!(next
        .checked_fill(&lane, &wrong_order, &pin, &witness)
        .is_err());
    // The destination receipt does not authenticate our Spine. Even
    // valid target data cannot override this locally pinned scope.
    let mut wrong_lane = lane;
    wrong_lane.spine_scope[0] ^= 1;
    assert!(next
        .checked_fill(&wrong_lane, &order, &pin, &witness)
        .is_err());
    let fill = checked.fill;
    let solver = Address::new_from_array(fill.payout_account);
    vm.airdrop(&solver, amount + 100_000_000).unwrap();
    assert_eq!(
        next.plan(expiry + 10, None),
        Some(Next::WaitUntil(expiry + 11))
    );
    let Some(Next::Submit(req)) = next.plan(expiry + 11, None) else {
        panic!("missing request")
    };
    time(&mut vm, expiry + 11);
    send(&mut vm, &canceller, req, true);
    let pending = vm.get_account(&escrow).unwrap();
    assert!(read(&open, Some(&pending.data)).is_none());
    let mut changed = pending.clone();
    *changed.data.last_mut().unwrap() ^= 1;
    assert!(read(&changed, None).is_none());
    let mut rescheduled = pending.clone();
    rescheduled.data[489..497].copy_from_slice(&(expiry + 12).to_be_bytes());
    assert!(read(&rescheduled, Some(&pending.data)).is_none());
    let reloaded = read(&pending, Some(&open.data)).unwrap();
    assert_eq!(
        reloaded.plan(expiry + 21, None),
        Some(Next::WaitUntil(expiry + 22))
    );
    // A different local target fork has no fill at a block past expiry.
    // This relay requires evidence before submitting either timer action.
    let empty_pin = Checkpoint::decode(&path("empty-pin.bin")).unwrap();
    let empty = path("empty.bin");
    assert_ne!(pin.block_hash, empty_pin.block_hash);
    for (checkpoint, proof) in [
        ("already-filled-pin.bin", "already-filled.bin"),
        ("at-expiry-pin.bin", "at-expiry.bin"),
    ] {
        let bad_pin = Checkpoint::decode(&path(checkpoint)).unwrap();
        assert!(reloaded
            .plan_if_empty(expiry + 22, &lane, &order, &bad_pin, &path(proof))
            .is_err());
    }
    assert!(reloaded
        .plan_if_empty(expiry + 22, &lane, &order, &pin, &empty)
        .is_err());
    assert!(reloaded
        .plan_if_empty(expiry + 22, &lane, &wrong_order, &empty_pin, &empty)
        .is_err());
    assert!(reloaded
        .plan_if_empty(expiry + 22, &lane, &order, &empty_pin, &[])
        .is_err());
    assert_eq!(
        next.plan_if_empty(expiry + 11, &lane, &order, &empty_pin, &empty)
            .unwrap(),
        next.plan(expiry + 11, None).unwrap()
    );
    assert_eq!(
        reloaded
            .plan_if_empty(expiry + 21, &lane, &order, &empty_pin, &empty)
            .unwrap(),
        Next::WaitUntil(expiry + 22)
    );
    let Next::Submit(ix) = reloaded
        .plan_if_empty(expiry + 22, &lane, &order, &empty_pin, &empty)
        .unwrap()
    else {
        panic!("missing strict refund")
    };
    let mut absent = vm.clone();
    time(&mut absent, expiry + 22);
    send(&mut absent, &canceller, ix, true);
    assert_eq!(
        absent.get_balance(&maker.pubkey()),
        Some(vm.get_balance(&maker.pubkey()).unwrap() + amount)
    );
    assert_eq!(absent.get_balance(&solver), vm.get_balance(&solver));

    // Model the adapter separately from the target evidence check.
    // The adapter publishes precisely this one leaf in both forks.
    let obs = Address::new_unique();
    let record = Account {
        lamports: 10_000_000,
        owner: tracker.policy.adapter,
        data: [
            ROOT_TAG,
            &lane.spine_scope,
            &terms.target_chain_scope,
            &fill.leaf_hash(),
        ]
        .concat(),
        executable: false,
        rent_epoch: 0,
    };
    vm.set_account(obs, record.clone()).unwrap();
    let valid = || Observation {
        address: obs,
        owner: record.owner,
        data: &record.data,
        winner: solver,
        timestamp: fill.claim.fill_timestamp,
        index: 0,
        siblings: &[],
    };
    let now = expiry + 22;
    time(&mut vm, now);
    let Some(Next::Submit(pay)) = reloaded.plan(now, Some(valid())) else {
        panic!("missing claim")
    };
    let Some(Next::Submit(return_funds)) = reloaded.plan(now, None) else {
        panic!("missing refund")
    };
    assert!(reloaded
        .plan(
            now,
            Some(Observation {
                owner: Address::new_unique(),
                ..valid()
            })
        )
        .is_none());
    assert!(reloaded
        .plan(
            now,
            Some(Observation {
                index: 1,
                ..valid()
            })
        )
        .is_none());
    let mut altered = solver.to_bytes();
    altered[0] ^= 1;
    assert!(reloaded
        .plan(
            now,
            Some(Observation {
                winner: Address::from(altered),
                ..valid()
            })
        )
        .is_none());
    let mut other_genesis = lane.genesis;
    other_genesis[0] ^= 1;
    assert!(tracker
        .resume(other_genesis, escrow, program, &pending.data, None)
        .is_none());

    vm.expire_blockhash();
    let sign = |ix: Instruction, who: &Keypair| {
        build_zk_tx_v1(
            &[ix],
            &who.pubkey(),
            &[who],
            vm.latest_blockhash(),
            Some(1_400_000),
        )
        .unwrap()
    };
    let claim_tx = sign(pay, &claimant);
    let refund_tx = sign(return_funds, &canceller);
    let mut first_terminal = None;
    for claimed in [true, false] {
        let mut bank = vm.clone();
        let (first, last, credited, untouched, loser) = if claimed {
            (
                &claim_tx,
                &refund_tx,
                solver,
                maker.pubkey(),
                canceller.pubkey(),
            )
        } else {
            (
                &refund_tx,
                &claim_tx,
                maker.pubkey(),
                solver,
                claimant.pubkey(),
            )
        };
        let signed = first.message.serialize().len() + 64;
        assert!(signed <= 4096);
        let ok = bank.send_transaction(first.clone()).unwrap();
        let decided = bank.get_account(&escrow).unwrap();
        let failed = bank.send_transaction(last.clone()).unwrap_err().meta;
        assert!(failed.compute_units_consumed < 1_400_000);
        eprintln!(
            "claim_first={claimed} signed={signed} cu={} lost_cu={} lost_fee={}",
            ok.compute_units_consumed, failed.compute_units_consumed, failed.fee
        );
        assert_eq!(
            bank.get_balance(&loser),
            Some(vm.get_balance(&loser).unwrap() - failed.fee)
        );
        assert_eq!(bank.get_account(&escrow).unwrap(), decided);
        assert_eq!(decided.lamports + amount, pending.lamports);
        assert_eq!(
            bank.get_balance(&credited),
            Some(vm.get_balance(&credited).unwrap() + amount)
        );
        assert_eq!(bank.get_balance(&untouched), vm.get_balance(&untouched));
        let expected = if claimed {
            EscrowLifecycle::SettledOpenSolana {
                payout_account: solver.to_bytes(),
            }
        } else {
            EscrowLifecycle::RefundedToMaker
        };
        let fresh = read(&decided, Some(&pending.data)).unwrap();
        assert_eq!(
            fresh.plan(now, Some(valid())),
            Some(Next::Terminal(expected))
        );
        assert_eq!(fresh.plan(now, None), Some(Next::Terminal(expected)));
        assert!(read(&pending, Some(&decided.data)).is_none());
        if let Some(prior) = first_terminal.as_deref() {
            assert!(read(&decided, Some(prior)).is_none());
        }
        first_terminal = Some(decided.data.clone());
        restart::retry(&tracker, escrow, &pending, &decided, claimed);
    }
}

#[path = "support/origin_adapter.rs"]
mod origin_adapter;

#[path = "support/finality.rs"]
mod finality;
