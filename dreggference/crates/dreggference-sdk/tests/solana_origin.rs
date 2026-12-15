//! Public local Chrome → Osaka Anvil event. No consensus attestation.
//! Set SOLANA_FILL_BIN to replay a fresh browser export.
use dreggference_sdk::{pool_tab::build_zk_tx_v1, spine_vault::origin::*};
use dreggference_wire::{
    interchain::*,
    solana_fill::{origin::ROOT_TAG, SolanaFillLane},
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

use panzk_zkvm::{
    bushel_host::{
        table_digest, AnchorView, BushelHost, CertGrade, Digest50, FloorChecker, MacKeyring,
        MetaState, OrderingDomain,
    },
    captp_vat::{MembraneRegistry, MlDsa44VatSigner, WormholeSigner},
    lair::{
        interchain::{SCHEMA_ESCROW_OUTCOME_V1, SCHEMA_OPEN_SOLANA_PAYOUT_V1},
        Lair,
    },
};

// No floor changes or remote authority on the local observer.
struct Fixed;
impl FloorChecker for Fixed {
    fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
        false
    }
}
fn observer() -> Lair<MacKeyring, Fixed> {
    let signer = MlDsa44VatSigner::from_seed([55; 32]);
    let meta = MetaState {
        vk: table_digest(&[]),
        floor_spec: [0; 50],
        controller: 1,
        default_domain: Some(OrderingDomain::LocalPeer),
        min_conservation_grade: CertGrade::ImmediateZk,
        transfer_hook: None,
        method_table: vec![],
        layout: [1; 50],
        layout_epoch: 0,
        ratchet_min_drop: None,
        current_measure: 0,
    };
    Lair::new(
        42,
        1,
        signer.public_key(),
        BushelHost::new(
            MacKeyring::new(),
            Fixed,
            meta,
            AnchorView {
                root_era: 10,
                now_era: 10,
            },
        ),
    )
}

fn send(vm: &mut LiteSVM, payer: &Keypair, ix: Instruction, ok: bool) {
    vm.expire_blockhash();
    let op = ix.data[0];
    let tx = build_zk_tx_v1(
        &[ix],
        &payer.pubkey(),
        &[payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(bytes <= 4096);
    let result = vm.send_transaction(tx);
    if ok {
        let meta = result.unwrap_or_else(|e| panic!("op={op} {e:?}"));
        eprintln!("op={op} bytes={bytes} cu={}", meta.compute_units_consumed);
    } else {
        result.expect_err("unexpected success");
    }
}
fn time(vm: &mut LiteSVM, t: u64) {
    let mut c = vm.get_sysvar::<Clock>();
    c.unix_timestamp = t.try_into().unwrap();
    vm.set_sysvar(&c);
}

#[test]
fn open_solver_or_timeout() {
    let b = std::env::var_os("SOLANA_FILL_BIN")
        .map(|p| std::fs::read(p).unwrap())
        .unwrap_or_else(|| include_bytes!("fixtures/solana-fill.bin").to_vec());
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
        grace: 10,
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
        vm.add_program_from_file(
            program,
            concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../dreggference-program/target/deploy/dreggference_program.so"
            ),
        )
        .unwrap();
        for key in [winner, wrong, maker.pubkey(), relayer.pubkey()] {
            vm.airdrop(&key, amount + 100_000_000).unwrap();
        }
        time(&mut vm, ts - 1);
        let fund = reserve(&lane, order, &terms, maker.pubkey(), adapter, 10);
        send(&mut vm, &maker, fund.clone(), true);
        let account = vm.get_account(&escrow).unwrap();
        let read =
            |policy: &OriginPolicy| policy.read(program, id, escrow, account.owner, &account.data);
        assert!(read(&OriginPolicy { grace: 1, ..policy }).is_none());
        assert!(read(&OriginPolicy {
            adapter: wrong,
            ..policy
        })
        .is_none());
        let delivered = u128::from_be_bytes(b[772..788].try_into().unwrap());
        let (call, note) = funded_call(
            &read(&policy).unwrap(),
            &lane,
            &order,
            ts - 1,
            delivered,
            winner,
        )
        .unwrap();
        assert_eq!(&call[484..], &b[724..756]);
        assert_eq!(note.commitment(), word(788));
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
        let mut lair = observer();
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
