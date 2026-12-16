//! Private workshop driver. Every invocation is a different process.
//! Deterministic test signers, no network client or real wallet.
use dreggference_sdk::spine_vault::origin::{
    self, recovery::OriginWatch, OriginPolicy, RefundRule,
};
use dreggference_wire::{
    interchain::{CrossChainCoReceiptTerms as Terms, SolanaOpenOrder},
    pool5::{pool5_nullifier, pool5_owner_root, pool5_pk_prf},
    solana_fill::{
        evidence::{self, Checkpoint},
        origin::Reservation,
        SolanaFillLane,
    },
};
use dsig_field::keccak::keccak256;
use panzk_zkvm::{
    bushel_host::{
        table_digest, AnchorView, BushelHost, CertGrade, FloorChecker, MacKeyring, MetaState,
        OrderingDomain,
    },
    captp_vat::{CapTpError, MlDsa44VatSigner as Key, WormholeSigner},
    lair::{
        continuation::{Fill, Policy},
        Lair, BELT_LATCH_MLDSA_CTX,
    },
};
use solana_address::Address;
use std::{fs, io::Write, path::Path};

#[derive(Clone)]
struct Closed;
impl FloorChecker for Closed {
    fn check(&self, _: &[u8; 50], _: &[u8; 50], _: &[u8]) -> bool {
        false
    }
}
fn home(p: &Policy) -> Lair<MacKeyring, Closed> {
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
    let b = BushelHost::new(
        MacKeyring::new(),
        Closed,
        meta,
        AnchorView {
            root_era: p.start,
            now_era: p.start,
        },
    );
    Lair::new(p.lair_id, 1, p.executor, b)
}

struct Interrupt(Key);
impl WormholeSigner for Interrupt {
    fn public_key(&self) -> [u8; 1312] {
        self.0.public_key()
    }
    fn sign(&self, msg: &[u8], ctx: &[u8]) -> Result<[u8; 2420], CapTpError> {
        if ctx == BELT_LATCH_MLDSA_CTX {
            Err(CapTpError::SigningFailed)
        } else {
            self.0.sign(msg, ctx)
        }
    }
}

fn key(n: u8) -> Key {
    Key::from_seed([n; 32])
}
fn save(path: &Path, b: &[u8]) {
    let mut file = fs::File::create_new(path).unwrap();
    file.write_all(b).unwrap();
    file.sync_all().unwrap();
    fs::File::open(path.parent().unwrap())
        .unwrap()
        .sync_all()
        .unwrap();
}
fn hex(b: &[u8]) -> String {
    b.iter().map(|v| format!("{v:02x}")).collect()
}
fn owner(sk: u8) -> [u8; 32] {
    pool5_owner_root(&pool5_pk_prf(&[sk; 32]), &[0; 32])
}

fn role(root: &Path, phase: &str) {
    let get = |name: &str| fs::read(root.join(name)).unwrap();
    let store = root.join("authority");
    if phase == "enroll" {
        fs::create_dir(&store).unwrap();
        for i in 1..=4 {
            save(&root.join(format!("key{i}")), &key(i).public_key());
        }
        return;
    }
    let p = policy(root);
    let lane = p.lane;
    let order = p.order;
    let fresh = || home(&p);
    if phase == "prepare" {
        let expiry = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs()
            + 3600;
        for (name, amount) in [("actual", 500), ("other", 501)] {
            let terms = Terms {
                origin_chain_scope: dreggference_wire::interchain::solana_pool_scope(
                    &lane.program,
                    &lane.genesis,
                    &lane.origin_pool,
                ),
                target_chain_scope: dreggference_wire::interchain::evm_pool_scope(
                    lane.chain_id,
                    &lane.vault,
                    &lane.target_pool,
                ),
                origin_nullifier: [12; 32],
                sell_asset: [0; 32],
                sell_amount: amount,
                buy_asset: [0; 32],
                min_buy_amount: 99,
                receive_precommit: owner(77),
                owner_root: p.maker,
                target_proceeds_cm: [0; 32],
                expiry_timestamp: expiry,
                drglink_bus_commit48: [0; 48],
                nonce: order.intent_nonce(lane.scope()).unwrap(),
            };
            let (approved, t) = p.prepare(fresh(), terms, expiry - 3600, &key(1)).unwrap();
            save(&root.join(format!("{name}.approved")), &approved);
            save(
                &root.join(format!("{name}.order")),
                &origin::order_bytes(&lane, &order, &t),
            );
            println!(
                "{name}: {} B approved pending, intent {}",
                approved.len(),
                hex(&t.intent_id())
            );
        }
        return;
    }

    let approved = get("actual.approved");
    let (t, expected) = p.opening(fresh(), &approved).unwrap();
    let program = Address::new_from_array(lane.program);
    let watch = OriginWatch {
        genesis: lane.genesis,
        program,
        intent: t.intent_id(),
        maker: Address::new_from_array(t.owner_root),
        policy: OriginPolicy {
            adapter: Address::new_from_array(keccak256(&p.finalizer)),
            spine: lane.spine_scope,
            rule: RefundRule::ProvenEmpty,
        },
    };
    let address = origin::reservation(program, watch.intent);
    if phase == "fund" {
        let bytes = get("prior");
        assert_eq!(bytes, expected);
        assert!(p
            .fund(&store, fresh(), &approved, &bytes[1..], &key(2))
            .is_err());
        let mut corrupt = approved.clone();
        corrupt[343] ^= 1;
        assert!(p.fund(&store, fresh(), &corrupt, &bytes, &key(2)).is_err());
        assert!(p.fund(&store, fresh(), &approved, &bytes, &key(1)).is_err());
        p.fund(&store, fresh(), &approved, &bytes, &key(2)).unwrap();
        // Simulate a lost reply. No returned pin reaches the next process.
        return;
    }

    let pin = p.find(&store, fresh(), &approved).unwrap();
    let prior = get("prior");
    let open = watch
        .resume(lane.genesis, address, program, &prior, None)
        .unwrap();
    if phase == "pending" {
        assert!(p.find(&store, fresh(), &get("other.approved")).is_err());
        assert!(p.recover(&store, pin, fresh()).is_err());
        assert!(watch
            .resume([0; 32], address, program, &prior, None)
            .is_none());
        println!(
            "Recovered funding {} at {} before any fill",
            hex(&pin.admission),
            address
        );
        return;
    }
    if phase == "certify" {
        for name in ["actual", "other"] {
            let checkpoint: [u8; 92] = get(&format!("{name}/pin.bin")).try_into().unwrap();
            let witness = get(&format!("{name}/fill.bin"));
            let cp = Checkpoint::decode(&checkpoint).unwrap();
            let checked = evidence::verify(&cp, &witness).unwrap();
            assert_eq!(&checked.legacy[..596], get(&format!("{name}.order")));
            let cert = p.certify_tip(&checkpoint, &key(3)).unwrap();
            let fill = Fill {
                checkpoint,
                witness,
                certificate: cert,
                bank_receipt: get("bank-receipt").try_into().unwrap(),
            };
            save(
                &root.join(format!("{name}.receipt")),
                &fill.encode().unwrap(),
            );
        }
        return;
    }
    if phase == "controls" || phase.starts_with("settle") {
        let fill = Fill::decode(&get("actual.receipt")).unwrap();
        let check = |f: &Fill| {
            open.checked_fill(
                &lane,
                &order,
                &Checkpoint::decode(&f.checkpoint).unwrap(),
                &f.witness,
            )
        };
        if phase == "controls" {
            let other = Fill::decode(&get("other.receipt")).unwrap();
            assert!(check(&other).is_err());
            let err = p
                .settle(&store, pin, fresh(), 15, &other, &key(4))
                .unwrap_err();
            assert!(err.to_string().contains("another order"), "{err:?}");
            let mut bad = Fill::decode(&get("actual.receipt")).unwrap();
            bad.certificate[0] ^= 1;
            assert!(p.settle(&store, pin, fresh(), 15, &bad, &key(4)).is_err());
            let mut unauthorized = Fill::decode(&get("actual.receipt")).unwrap();
            unauthorized.bank_receipt[0] ^= 1;
            assert!(p
                .settle(&store, pin, fresh(), 15, &unauthorized, &key(4))
                .unwrap_err()
                .to_string()
                .contains("unconfirmed origin credit"));
            let err = p
                .settle(&store, pin, fresh(), 15, &fill, &Interrupt(key(4)))
                .unwrap_err();
            assert!(err.to_string().contains("LatchSigningFailed"), "{err:?}");
            assert!(p.recover(&store, pin, fresh()).is_err());
            println!("Other valid fill, bad certificate and interrupted latch refused");
        } else {
            let good = check(&fill).unwrap();
            let record = good.record().unwrap();
            let mut r = Reservation::unpack(&prior).unwrap();
            let proof = [
                good.fill.claim.fill_timestamp.to_be_bytes(),
                0u64.to_be_bytes(),
            ]
            .concat();
            r.claim(good.fill.payout_account, &proof, &record).unwrap();
            let mut terminal = vec![0; r.space()];
            r.pack_with_frontier(&mut terminal, &good.frontier).unwrap();
            let winner = p.settle(&store, pin, fresh(), 15, &fill, &key(4)).unwrap();
            println!("decision {}", hex(&winner));
            save(&root.join(phase), &winner);
            assert_eq!(p.recover(&store, pin, fresh()).unwrap().terminal, terminal);
        }
        return;
    }
    let out = p.recover(&store, pin, fresh()).unwrap();
    assert_eq!((out.original.soon_id, out.callback.soon_id), (1, 2));
    assert_eq!(out.original.request_port_commit48, t.drglink_bus_commit48);
    assert_eq!((out.paid, out.receipt.eternal_burned), (500, 1));
    assert_eq!(out.payout.as_slice(), get("payout"));
    let terminal = watch
        .resume(lane.genesis, address, program, &out.terminal, Some(&prior))
        .unwrap();
    assert!(watch
        .resume(lane.genesis, address, program, &prior, Some(&out.terminal))
        .is_none());
    let note = terminal.destination_opening().unwrap();
    assert_eq!(note.root, out.destination_root);
    assert_eq!((note.note.amount, note.index), (100, 5));
    assert_eq!(phase, "recover");
    assert_ne!(note.note.owner_root, owner(78));
    assert_eq!(note.note.owner_root, owner(77));
    let nf = pool5_nullifier(
        &[77; 32],
        &note.note.commitment(),
        u64::from(note.index),
        &t.target_chain_scope,
    );
    assert_ne!(nf, [0; 32]);
    save(&root.join("recovered"), &out.terminal);
    println!(
        "Cold receipt, {} B terminal, {} wei at {}, {} lamports paid",
        out.terminal.len(),
        note.note.amount,
        note.index,
        out.paid
    );
}
fn policy(root: &Path) -> Policy {
    let get = |name: &str| fs::read(root.join(name)).unwrap();
    let public = |i: u8| get(&format!("key{i}")).try_into().unwrap();
    let lane = SolanaFillLane {
        program: [3; 32],
        genesis: [4; 32],
        origin_pool: [5; 32],
        chain_id: 31337,
        vault: [
            0x5f, 0xbd, 0xb2, 0x31, 0x56, 0x78, 0xaf, 0xec, 0xb3, 0x67, 0xf0, 0x32, 0xd9, 0x3f,
            0x64, 0x2f, 0x64, 0x18, 0x0a, 0xa3,
        ],
        target_pool: [7; 32],
        spine_scope: [8; 32],
    };
    let order = SolanaOpenOrder { salt: [11; 32] };
    let p = Policy {
        kernel: [13; 32],
        lair_id: 42,
        lane,
        order,
        code_hash: keccak256(&fs::read("dreggference/evm/artifacts/DreggFiVault.bin").unwrap()),
        maker: get("maker").try_into().unwrap(),
        owner: public(1),
        bank: public(2),
        finalizer: public(3),
        executor: public(4),
        start: 10,
        expiry: 13,
        salt: [15; 4],
    };
    p
}

use dreggference_sdk::{
    pool_tab::build_zk_tx_v1,
    spine_vault::origin::adapter::{Relay, RESULT_BYTES},
};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_system_interface::instruction::transfer;
use std::process::Command;

fn send(vm: &mut LiteSVM, ix: &[Instruction], signers: &[&Keypair], ok: bool) -> u64 {
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        ix,
        &signers[0].pubkey(),
        signers,
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    assert!(tx.message.serialize().len() + 64 * tx.signatures.len() <= 4096);
    let sent = vm.send_transaction(tx);
    if ok {
        sent.unwrap().fee
    } else {
        sent.unwrap_err().meta.fee
    }
}
fn child(root: &Path, phase: &str) -> std::process::Child {
    Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "cold_continuation",
            "--ignored",
            "--nocapture",
            "--test-threads=1",
        ])
        .env("DWW_HOME_PHASE", phase)
        .env("DWW_HOME_ROOT", root)
        .spawn()
        .unwrap()
}

#[test]
#[ignore = "scripts/check-personal-continuation, isolated loopback and local SBF"]
fn cold_continuation() {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .unwrap();
    std::env::set_current_dir(&workspace).unwrap();
    if let Ok(phase) = std::env::var("DWW_HOME_PHASE") {
        role(
            Path::new(&std::env::var_os("DWW_HOME_ROOT").unwrap()),
            &phase,
        );
        std::process::exit(42)
    }
    let root = Path::new(&std::env::var_os("DWW_PERSONAL_RUN").unwrap()).to_owned();
    let root = root.as_path();
    let run = |phase: &str| {
        assert_eq!(
            child(root, phase).wait().unwrap().code(),
            Some(42),
            "{phase}"
        )
    };
    let get = |name: &str| fs::read(root.join(name)).unwrap();
    let maker = Keypair::new();
    let solver = Keypair::new();
    let payer = Keypair::new();
    save(&root.join("maker"), maker.pubkey().as_ref());
    save(&root.join("payout"), solver.pubkey().as_ref());
    run("enroll");
    run("prepare");
    let p = policy(root);
    let approved = get("actual.approved");
    let (t, expected) = p.opening(home(&p), &approved).unwrap();
    assert_eq!(
        origin::order_bytes(&p.lane, &p.order, &t).as_slice(),
        get("actual.order")
    );
    let program = Address::from(p.lane.program);
    let adapter = Address::from(keccak256(&p.finalizer));
    let watch = OriginWatch {
        program,
        genesis: p.lane.genesis,
        maker: maker.pubkey(),
        intent: t.intent_id(),
        policy: OriginPolicy {
            spine: p.lane.spine_scope,
            adapter,
            rule: RefundRule::ProvenEmpty,
        },
    };
    let address = origin::reservation(program, watch.intent);
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(program, std::env::var_os("DREGG_PROGRAM_SO").unwrap())
        .unwrap();
    vm.add_program_from_file(adapter, std::env::var_os("DREGG_FILL_ADAPTER_SO").unwrap())
        .unwrap();
    for who in [&maker, &payer, &solver] {
        vm.airdrop(&who.pubkey(), 100_000_000).unwrap();
    }
    let clock = |vm: &mut LiteSVM, t: u64| {
        let mut c = vm.get_sysvar::<solana_clock::Clock>();
        c.unix_timestamp = t.try_into().unwrap();
        vm.set_sysvar(&c);
    };
    clock(&mut vm, t.expiry_timestamp - 3600);
    let reserve = origin::reserve(
        &p.lane,
        p.order,
        &t,
        maker.pubkey(),
        adapter,
        RefundRule::ProvenEmpty,
    );
    let cost = send(&mut vm, std::slice::from_ref(&reserve), &[&maker], true);
    let open = vm.get_account(&address).unwrap();
    assert_eq!(open.data, expected);
    assert_eq!(open.owner, program);
    assert_eq!(
        open.lamports,
        vm.minimum_balance_for_rent_exemption(open.data.len()) + 500
    );
    assert_eq!(
        vm.get_balance(&maker.pubkey()).unwrap() + cost + open.lamports,
        100_000_000
    );
    let retry = send(&mut vm, &[reserve], &[&maker], false);
    assert_eq!(
        vm.get_balance(&maker.pubkey()).unwrap() + cost + retry + open.lamports,
        100_000_000
    );
    assert_eq!(vm.get_account(&address).unwrap(), open);
    drop(maker);
    save(&root.join("prior"), &open.data);
    run("fund");
    run("pending");
    let store = root.join("authority");
    let pin = p.find(&store, home(&p), &approved).unwrap();
    for name in ["actual", "other"] {
        assert!(Command::new("python3")
            .arg("dreggference/scripts/solana_fill_evidence.py")
            .arg(root.join(name))
            .arg("--order")
            .arg(root.join(format!("{name}.order")))
            .arg("--payout")
            .arg(hex(solver.pubkey().as_ref()))
            .args(["--position", "5", "--delayed"])
            .status()
            .unwrap()
            .success());
    }
    clock(&mut vm, t.expiry_timestamp + 86400);
    let raw = get("actual/pin.bin");
    let cp = Checkpoint::decode(&raw).unwrap();
    let checkpoint = Address::new_unique();
    vm.set_account(
        checkpoint,
        Account {
            data: [b"DRGXCP01".as_slice(), &p.lane.spine_scope, &raw].concat(),
            owner: Address::from([0xce; 32]),
            lamports: vm.minimum_balance_for_rent_exemption(132),
            executable: false,
            rent_epoch: 0,
        },
    )
    .unwrap();
    let state = watch
        .resume(
            watch.genesis,
            address,
            open.owner,
            &open.data,
            Some(&get("prior")),
        )
        .unwrap();
    let scratch = Keypair::new();
    let relay = Relay {
        payer: payer.pubkey(),
        checkpoint,
        result: scratch.pubkey(),
        rent: vm.minimum_balance_for_rent_exemption(RESULT_BYTES),
    };
    let packets = relay
        .claim_packets(
            &state,
            &p.lane,
            &p.order,
            &cp,
            &get("actual/fill.bin"),
            |n| vm.minimum_balance_for_rent_exemption(n),
        )
        .unwrap();
    let (finish, uploads) = packets.split_last().unwrap();
    for ix in uploads {
        send(&mut vm, ix, &[&payer, &scratch], true);
    }
    let before = vm.get_account(&scratch.pubkey());
    let mut failed = finish.clone();
    failed.push(transfer(&payer.pubkey(), &solver.pubkey(), u64::MAX));
    send(&mut vm, &failed, &[&payer, &scratch], false);
    assert_eq!(vm.get_account(&scratch.pubkey()), before);
    assert_eq!(vm.get_account(&address).unwrap(), open);
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(100_000_000));
    send(&mut vm, finish, &[&payer, &scratch], true);
    let terminal = vm.get_account(&address).unwrap();
    let live = watch
        .resume(
            watch.genesis,
            address,
            terminal.owner,
            &terminal.data,
            Some(&open.data),
        )
        .unwrap();
    assert_eq!(live.destination_opening().unwrap().index, 5);
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(100_000_500));
    send(&mut vm, finish, &[&payer, &scratch], false);
    assert_eq!(vm.get_account(&address).unwrap(), terminal);
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(100_000_500));
    save(
        &root.join("bank-receipt"),
        &p.acknowledge(pin, &terminal.data, &key(2)).unwrap(),
    );
    run("certify");
    run("controls");
    let mut first = child(root, "settle-a");
    run("settle-b");
    assert_eq!(first.wait().unwrap().code(), Some(42));
    assert_eq!(get("settle-a"), get("settle-b"));
    let offline = root.join("offline");
    fs::create_dir(&offline).unwrap();
    for name in [
        "actual",
        "other",
        "actual.receipt",
        "other.receipt",
        "bank-receipt",
    ] {
        fs::rename(root.join(name), offline.join(name)).unwrap();
    }
    run("recover");
    assert_eq!(get("recovered"), terminal.data);
    let recipient = Keypair::new().pubkey();
    vm.airdrop(&recipient, 10_000_000).unwrap();
    let onward = transfer(&solver.pubkey(), &recipient, 500);
    let mut tx = build_zk_tx_v1(
        &[onward],
        &payer.pubkey(),
        &[&payer, &solver],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let signed = tx.clone();
    tx.signatures[1] = Default::default();
    assert!(vm.send_transaction(tx).is_err());
    assert_eq!(vm.get_balance(&recipient), Some(10_000_000));
    vm.send_transaction(signed.clone()).unwrap();
    assert!(vm.send_transaction(signed).is_err());
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(100_000_000));
    assert_eq!(vm.get_balance(&recipient), Some(10_000_500));
    let bytes: u64 = fs::read_dir(&store)
        .unwrap()
        .map(|f| f.unwrap().metadata().unwrap().len())
        .sum();
    println!(
        "{} claim packets, {} B durable archive, 500 paid once and transferred onward",
        packets.len(),
        bytes
    );
}
