//! Private workshop driver. Every invocation is a different process.
//! Deterministic test signers, no network client or real wallet.
#[path = "support/personal_departure.rs"]
mod departure;
#[path = "support/personal_finish.rs"]
mod personal_finish;
#[path = "support/personal_view.rs"]
mod personal_view;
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
        continuation::{Confirmed, Evidence, Pin, Policy},
        Lair, BELT_LATCH_MLDSA_CTX,
    },
};
use solana_address::Address;
use std::{fs, io::Write, path::Path};

const PRINCIPAL: u64 = 5_000_000;
#[derive(Clone)]
struct Closed;
impl FloorChecker for Closed {
    fn check(&self, _: &[u8; 50], _: &[u8; 50], _: &[u8]) -> bool {
        false
    }
}
fn meta() -> MetaState {
    MetaState {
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
    }
}
fn home(p: &Policy) -> Lair<MacKeyring, Closed> {
    let b = BushelHost::new(
        MacKeyring::new(),
        Closed,
        meta(),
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
            let _lost = self.0.sign(msg, ctx)?;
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
        personal_finish::enroll(root);
        for i in 1..=4 {
            save(&root.join(format!("key{i}")), &key(i).public_key());
        }
        return;
    }
    let p = policy(root);
    if let Some(name) = phase.strip_prefix("restore-") {
        return departure::restore_cold(root, &p, name);
    }
    match phase {
        "collect" => return personal_view::collect(root),
        "record-service" => return departure::close_service(root, &p),
        "read-closed" => return departure::read_closed(root, &p),
        _ => {}
    }
    let lane = p.lane;
    let order = p.order;
    let fresh = || home(&p);
    if phase.starts_with("settle") || phase == "recover" {
        let raw = get("guard");
        let pin = Pin {
            funding: raw[..32].try_into().unwrap(),
            admission: raw[32..].try_into().unwrap(),
        };
        if phase.starts_with("settle") {
            let winner = personal_finish::resume(root, &p, pin, 16);
            let outcome = p.recover_at(&store, pin, fresh(), Some(winner)).unwrap();
            save(
                &root.join(format!("{phase}.compare")),
                format!("{outcome:?}").as_bytes(),
            );
            save(&root.join(phase), &winner);
            return;
        }
        let id = get("settle-a").try_into().unwrap();
        assert!(p.recover_at(&store, pin, fresh(), Some([0; 32])).is_err());
        let out = p.recover_at(&store, pin, fresh(), Some(id)).unwrap();
        departure::verify(root, &p, pin, id, &out);
        personal_view::show(root, &p, pin, id, &out);
        // Same binary and format. Debug here is a test comparator only.
        assert_eq!(format!("{out:?}").as_bytes(), get("settle-a.compare"));
        let t = Reservation::unpack(&out.confirmed.terminal).unwrap().terms;
        let program = Address::from(lane.program);
        let watch = OriginWatch {
            genesis: lane.genesis,
            program,
            intent: out.intent,
            maker: Address::from(p.maker),
            policy: OriginPolicy {
                adapter: Address::from(keccak256(&p.finalizer)),
                spine: lane.spine_scope,
                rule: RefundRule::ProvenEmpty,
            },
        };
        let address = origin::reservation(program, out.intent);
        assert_eq!(
            (out.original.soon_id, out.confirmed.callback.soon_id),
            (1, 2)
        );
        assert_eq!(out.original.request_port_commit48, t.drglink_bus_commit48);
        assert_eq!(
            (out.confirmed.amount, out.receipt.eternal_burned),
            (PRINCIPAL, 1)
        );
        let terminal = watch
            .resume(
                lane.genesis,
                address,
                program,
                &out.confirmed.terminal,
                None,
            )
            .unwrap();
        save(&root.join("recovered"), &out.confirmed.terminal);
        if out.confirmed.destination_root.is_none() {
            assert_eq!(out.confirmed.account, p.maker);
            assert!(terminal.destination_opening().is_none());
            println!("Cold strict refund verified, maker received {PRINCIPAL}, no solver opening");
            return;
        }
        let note = terminal.destination_opening().unwrap();
        assert_eq!(Some(note.root), out.confirmed.destination_root);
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
        use dreggference_wire::pool5_joinsplit_evm::{
            EvmNote, Pool5JoinSplitEvmInput as Input, Pool5JoinSplitEvmWitness as Witness,
        };
        let input = Input {
            is_dummy: false,
            sk_spend: [77; 32],
            guardian_policy_root: [0; 32],
            note: note.note,
            leaf_idx: u64::from(note.index),
            path: note.path,
        };
        let mut dummy = input.clone();
        dummy.is_dummy = true;
        dummy.note.amount = 0;
        let mut spend = Witness {
            pool_scope: t.target_chain_scope,
            pool_root: note.root,
            tx_asset: note.note.asset,
            depth: input.path.len(),
            inputs: [input, dummy],
            outputs: std::array::from_fn(|i| {
                EvmNote::standard(t.buy_asset, 0, owner(81), [i as u8 + 1; 24])
            }),
            pub_out: note.note.amount,
            recipient: [21; 20],
            memo_hash: [0; 32],
        };
        let (statement, _, _) = spend.build_quarter_trace().unwrap();
        assert_eq!((statement.nf0, statement.pub_out), (nf, 100));
        spend.inputs[0].sk_spend = [78; 32];
        assert!(spend.build_quarter_trace().is_err());
        spend.inputs[0].sk_spend = [77; 32];
        spend.inputs[0].path[0].siblings[0][0] ^= 1;
        assert!(spend.build_quarter_trace().is_err());

        println!(
            "Cold receipt, {} B terminal, {} wei at {}, {} lamports paid",
            out.confirmed.terminal.len(),
            note.note.amount,
            note.index,
            out.confirmed.amount
        );
        return;
    }

    if phase == "prepare" {
        personal_view::prepare(root);
        let expiry = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_secs()
            + 3600;
        for (name, amount) in [
            ("actual", u128::from(PRINCIPAL)),
            ("other", u128::from(PRINCIPAL + 1)),
        ] {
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
                origin_nullifier: keccak256(&p.maker),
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
            if name == "actual" {
                personal_finish::issue(root, &p, &approved);
                departure::admit(root, &p, &approved);
            }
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
    if phase == "plan" {
        for (name, absence) in [
            ("actual", false),
            ("other", false),
            ("empty", true),
            ("at-expiry", true),
            ("already-filled", true),
        ] {
            let (cp, bytes) = if absence {
                (
                    format!("actual/{name}-pin.bin"),
                    format!("actual/{name}.bin"),
                )
            } else {
                (format!("{name}/pin.bin"), format!("{name}/fill.bin"))
            };
            let checkpoint: [u8; 92] = get(&cp).try_into().unwrap();
            let cert = p.certify_tip(&checkpoint, &key(3)).unwrap();
            let proof = Evidence {
                absence,
                checkpoint,
                witness: get(&bytes),
                certificate: cert,
            };
            if !absence {
                let checked =
                    evidence::verify(&Checkpoint::decode(&checkpoint).unwrap(), &proof.witness)
                        .unwrap();
                assert_eq!(&checked.legacy[..596], get(&format!("{name}.order")));
            }
            if name == "other" || name == "at-expiry" || name == "already-filled" {
                assert!(p.plan(&store, pin, fresh(), 15, &proof).is_err());
            } else {
                let live = p.plan(&store, pin, fresh(), 12, &proof).unwrap();
                let boundary = p.plan(&store, pin, fresh(), 13, &proof).unwrap();
                let expired = p.plan(&store, pin, fresh(), 15, &proof).unwrap();
                assert_eq!(
                    (
                        live.callback.soon_id,
                        boundary.callback.soon_id,
                        expired.callback.soon_id
                    ),
                    (1, 2, 2)
                );
                assert_eq!(live.terminal, boundary.terminal);
                assert_eq!(boundary.terminal, expired.terminal);
                save(&root.join(format!("{name}.plan")), &live.terminal);
            }
            save(&root.join(format!("{name}.certificate")), &cert);
        }
        return;
    }
    if phase == "certify" || phase == "refund" {
        for name in if phase == "refund" {
            vec!["empty"]
        } else {
            vec!["actual", "other"]
        } {
            let absence = name == "empty";
            let (cp, bytes, bank) = if absence {
                (
                    "actual/empty-pin.bin".to_owned(),
                    "actual/empty.bin".to_owned(),
                    "refund-receipt",
                )
            } else {
                (
                    format!("{name}/pin.bin"),
                    format!("{name}/fill.bin"),
                    if name == "other" {
                        "other-receipt"
                    } else {
                        "bank-receipt"
                    },
                )
            };
            let proof = Evidence {
                absence,
                checkpoint: get(&cp).try_into().unwrap(),
                witness: get(&bytes),
                certificate: get(&format!("{name}.certificate")).try_into().unwrap(),
            };
            let fill = Confirmed {
                proof,
                bank_receipt: get(bank).try_into().unwrap(),
            };
            if absence {
                let err = p
                    .settle(&store, pin, fresh(), 15, &fill, &Interrupt(key(4)))
                    .unwrap_err();
                assert!(err.to_string().contains("LatchSigningFailed"));
                assert!(p.recover(&store, pin, fresh()).is_err());
            }
            save(
                &root.join(format!("{name}.receipt")),
                &fill.encode().unwrap(),
            );
        }
        return;
    }
    if phase == "controls" {
        let fill = Confirmed::decode(&get("actual.receipt")).unwrap();
        let check = |f: &Confirmed| {
            open.checked_fill(
                &lane,
                &order,
                &Checkpoint::decode(&f.proof.checkpoint).unwrap(),
                &f.proof.witness,
            )
        };
        let other = Confirmed::decode(&get("other.receipt")).unwrap();
        assert!(check(&other).is_err());
        let err = p
            .settle(&store, pin, fresh(), 15, &other, &key(4))
            .unwrap_err();
        assert!(err.to_string().contains("another order"), "{err:?}");
        let mut bad = Confirmed::decode(&get("actual.receipt")).unwrap();
        bad.proof.certificate[0] ^= 1;
        assert!(p.settle(&store, pin, fresh(), 15, &bad, &key(4)).is_err());
        let mut unauthorized = Confirmed::decode(&get("actual.receipt")).unwrap();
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
        return;
    }
    panic!("unknown phase {phase}")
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
        lair_id: u64::from_le_bytes(keccak256(&get("maker"))[..8].try_into().unwrap()),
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
#[path = "support/fill_evidence.rs"]
mod fill_evidence;
#[path = "support/finality.rs"]
mod finality;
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
    exercise(&root, false);
    let refund = root.join("refund");
    fs::create_dir(&refund).unwrap();
    exercise(&refund, true);
}

/// The recorded browser order with a future expiry: the generator's own
/// output must pass `evidence::verify` and both refusals of `verify_empty`.
#[test]
#[ignore = "local Anvil only"]
fn fill_evidence_on_local_osaka() {
    let recorded = include_bytes!("fixtures/solana-fill.bin");
    let mut order = recorded[..596].to_vec();
    let now = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs();
    order[508..516].copy_from_slice(&(now + 3600).to_be_bytes());
    let out = std::env::temp_dir().join(format!("dww-fill-out-{}", std::process::id()));
    fill_evidence::generate(&out, &order, [7; 32], 5);
    let pin = Checkpoint::decode(&fs::read(out.join("pin.bin")).unwrap()).unwrap();
    let fill = evidence::verify(&pin, &fs::read(out.join("fill.bin")).unwrap()).unwrap();
    assert_eq!((fill.index, fill.count, fill.note.amount), (5, 6, 91));
    fs::remove_dir_all(out).unwrap();
}

fn exercise(root: &Path, refund_only: bool) {
    let run = |phase: &str| {
        assert_eq!(
            child(root, phase).wait().unwrap().code(),
            Some(42),
            "{phase}"
        )
    };
    let get = |name: &str| fs::read(root.join(name)).unwrap();
    let maker = Keypair::new();
    let payer = Keypair::new();
    save(&root.join("maker"), maker.pubkey().as_ref());
    run("enroll");
    run("prepare");
    let p = policy(root);
    let approved = get("actual.approved");
    let store = root.join("authority");
    let (t, expected) = p.reserve_callback(&store, home(&p), &approved).unwrap();
    assert_eq!(
        p.reserve_callback(&store, home(&p), &approved).unwrap().1,
        expected
    );
    let alternate = get("other.approved");
    assert!(p.opening(home(&p), &alternate).is_ok());
    assert!(p.reserve_callback(&store, home(&p), &alternate).is_err());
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
    let mut vm = finality::vm();
    vm.add_program_from_file(program, std::env::var_os("DREGG_PROGRAM_SO").unwrap())
        .unwrap();
    vm.add_program_from_file(adapter, std::env::var_os("DREGG_FILL_ADAPTER_SO").unwrap())
        .unwrap();
    finality::enroll(&mut vm, adapter, &p.lane, p.code_hash);
    for who in [&maker, &payer] {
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
        vm.minimum_balance_for_rent_exemption(open.data.len()) + PRINCIPAL
    );
    assert_eq!(
        vm.get_balance(&maker.pubkey()).unwrap() + cost + open.lamports,
        100_000_000
    );
    let retry = send(&mut vm, &[reserve], &[&maker], false);
    println!(
        "Reserve fee {cost}, refused retry fee {retry}, opening rent {}",
        open.lamports - PRINCIPAL
    );
    assert_eq!(
        vm.get_balance(&maker.pubkey()).unwrap() + cost + retry + open.lamports,
        100_000_000
    );
    assert_eq!(vm.get_account(&address).unwrap(), open);
    // Independent bank branch for a genuine second payment. It has the
    // same original PDA too. Only this branch signs a second reserve.
    let mut other_vm = vm.clone();
    let (other, expected_other) = p.opening(home(&p), &alternate).unwrap();
    let other_address = origin::reservation(program, other.intent_id());
    send(
        &mut other_vm,
        &[origin::reserve(
            &p.lane,
            p.order,
            &other,
            maker.pubkey(),
            adapter,
            RefundRule::ProvenEmpty,
        )],
        &[&maker],
        true,
    );
    let other_open = other_vm.get_account(&other_address).unwrap();
    assert_eq!(other_open.data, expected_other);
    assert_eq!(other_open.lamports, open.lamports + 1);
    drop(maker);
    save(&root.join("prior"), &open.data);
    run("fund");
    run("pending");
    // A previously unknown replacement solver starts with zero lamports.
    let solver = Keypair::new();
    assert!(vm.get_account(&solver.pubkey()).is_none());
    let pin = p.find(&store, home(&p), &approved).unwrap();
    personal_finish::provision(root, &p, pin);
    save(&root.join("guard"), &[pin.funding, pin.admission].concat());
    for name in ["actual", "other"] {
        let order = get(&format!("{name}.order"));
        fill_evidence::generate(&root.join(name), &order, solver.pubkey().to_bytes(), 5);
    }
    run("plan");
    assert!(p.recover(&store, pin, home(&p)).is_err());
    clock(&mut vm, t.expiry_timestamp + 86400);
    let raw = get("actual/pin.bin");
    let cp = Checkpoint::decode(&raw).unwrap();
    let checkpoint = finality::write(&mut vm, adapter, &raw);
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
    // Use a distinct signed strict proof on a fully funded twin order.
    let other_raw = get("other/pin.bin");
    finality::write(&mut other_vm, adapter, &other_raw);
    let other_watch = OriginWatch {
        intent: other.intent_id(),
        ..watch
    };
    let other_state = other_watch
        .resume(
            watch.genesis,
            other_address,
            other_open.owner,
            &other_open.data,
            None,
        )
        .unwrap();
    let twin = relay
        .claim_packets(
            &other_state,
            &p.lane,
            &p.order,
            &Checkpoint::decode(&other_raw).unwrap(),
            &get("other/fill.bin"),
            |n| other_vm.minimum_balance_for_rent_exemption(n),
        )
        .unwrap();
    let (last, prefix) = twin.split_last().unwrap();
    for upload in prefix {
        send(&mut other_vm, upload, &[&payer, &scratch], true);
    }
    let mut wrong = last.clone();
    let index = wrong
        .iter()
        .position(|ix| ix.program_id == program)
        .unwrap();
    assert_eq!(wrong[index].accounts[0].pubkey, other_address);
    wrong[index].accounts[0].pubkey = address;
    let scratch_before = other_vm.get_account(&scratch.pubkey());
    let tx = build_zk_tx_v1(
        &wrong,
        &payer.pubkey(),
        &[&payer, &scratch],
        other_vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let failure = other_vm.send_transaction(tx).unwrap_err().err;
    assert_eq!(
        format!("{failure:?}"),
        format!("InstructionError({index}, InvalidInstructionData)")
    );
    assert_eq!(other_vm.get_account(&scratch.pubkey()), scratch_before);
    assert_eq!(other_vm.get_account(&address).unwrap(), open);
    assert_eq!(other_vm.get_account(&other_address).unwrap(), other_open);
    assert_eq!(other_vm.get_balance(&solver.pubkey()), None);
    send(&mut other_vm, last, &[&payer, &scratch], true);
    assert_eq!(other_vm.get_balance(&solver.pubkey()), Some(PRINCIPAL + 1));
    let isolated = root.join("control");
    fs::create_dir(&isolated).unwrap();
    p.reserve_callback(&isolated, home(&p), &alternate).unwrap();
    let other_pin = p
        .fund(&isolated, home(&p), &alternate, &other_open.data, &key(2))
        .unwrap();
    let other_paid = other_vm.get_account(&other_address).unwrap();
    save(
        &root.join("other-receipt"),
        &p.acknowledge(other_pin, &other_paid.data, &key(2)).unwrap(),
    );
    println!(
        "Valid twin settled {} on its own PDA, original PDA refused at instruction {index}",
        PRINCIPAL + 1
    );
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
    // One fork has an independently verified empty target after expiry.
    // No keys of the departed maker or controller are used for the refund.
    if refund_only {
        let mut alternate = vm;
        let empty_pin = get("actual/empty-pin.bin");
        finality::write(&mut alternate, adapter, &empty_pin);
        let refund = relay
            .recover_packets(
                &state,
                t.expiry_timestamp + 86400,
                &p.lane,
                &p.order,
                &Checkpoint::decode(&empty_pin).unwrap(),
                &get("actual/empty.bin"),
                |n| alternate.minimum_balance_for_rent_exemption(n),
            )
            .unwrap();
        let before_maker = alternate.get_balance(&watch.maker).unwrap();
        let fees: u64 = refund
            .iter()
            .map(|tx| send(&mut alternate, tx, &[&payer, &scratch], true))
            .sum();
        println!("{} refund packets, {fees} lamports in fees", refund.len());
        assert_eq!(
            alternate.get_balance(&watch.maker),
            Some(before_maker + PRINCIPAL)
        );
        assert_eq!(alternate.get_balance(&solver.pubkey()), None);
        let refunded = alternate.get_account(&address).unwrap();
        assert_eq!(refunded.data, get("empty.plan"));
        save(
            &root.join("refund-receipt"),
            &p.acknowledge(pin, &refunded.data, &key(2)).unwrap(),
        );
        run("refund");
        cold_check(root, &p, pin, &refunded.data);
        // A subsequently offered valid fill cannot supersede the refund.
        finality::write(&mut alternate, adapter, &raw);
        for tx in &packets[..packets.len() - 1] {
            send(&mut alternate, tx, &[&payer, &scratch], true);
        }
        send(
            &mut alternate,
            packets.last().unwrap(),
            &[&payer, &scratch],
            false,
        );
        assert_eq!(alternate.get_account(&address).unwrap(), refunded);
        assert_eq!(alternate.get_balance(&solver.pubkey()), None);
        return;
    }
    let (finish, uploads) = packets.split_last().unwrap();
    let mut claim_fee = 0;
    for ix in uploads {
        claim_fee += send(&mut vm, ix, &[&payer, &scratch], true);
    }
    let before = vm.get_account(&scratch.pubkey());
    let mut substituted = finish.clone();
    let claim = substituted
        .iter_mut()
        .find(|ix| ix.program_id == program)
        .unwrap();
    assert_eq!(claim.accounts[1].pubkey, solver.pubkey());
    let mut other = solver.pubkey().to_bytes();
    other[0] ^= 1;
    claim.accounts[1].pubkey = Address::from(other);
    send(&mut vm, &substituted, &[&payer, &scratch], false);
    assert_eq!(vm.get_account(&scratch.pubkey()), before);
    assert_eq!(vm.get_account(&address).unwrap(), open);
    assert!(vm.get_account(&Address::from(other)).is_none());
    let mut failed = finish.clone();
    failed.push(transfer(&payer.pubkey(), &solver.pubkey(), u64::MAX));
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        &failed,
        &payer.pubkey(),
        &[&payer, &scratch],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let error = vm.send_transaction(tx).unwrap_err().err;
    assert!(
        format!("{error:?}").starts_with(&format!("InstructionError({},", failed.len() - 1)),
        "{error:?}"
    );
    assert_eq!(vm.get_account(&scratch.pubkey()), before);
    assert_eq!(vm.get_account(&address).unwrap(), open);
    assert_eq!(vm.get_balance(&solver.pubkey()), None);
    claim_fee += send(&mut vm, finish, &[&payer, &scratch], true);
    let terminal = vm.get_account(&address).unwrap();
    assert_eq!(terminal.data, get("actual.plan"));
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
    assert!(watch
        .resume(
            watch.genesis,
            address,
            program,
            &open.data,
            Some(&terminal.data)
        )
        .is_none());
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(PRINCIPAL));
    // Recreate even the successfully closed scratch and resubmit the whole proof.
    for upload in uploads {
        send(&mut vm, upload, &[&payer, &scratch], true);
    }
    send(&mut vm, finish, &[&payer, &scratch], false);
    assert_eq!(vm.get_account(&address).unwrap(), terminal);
    assert_eq!(vm.get_balance(&solver.pubkey()), Some(PRINCIPAL));
    save(
        &root.join("bank-receipt"),
        &p.acknowledge(pin, &terminal.data, &key(2)).unwrap(),
    );
    run("certify");
    run("controls");
    cold_check(root, &p, pin, &terminal.data);
    run("collect");
    departure::lose_and_restore(root, &p, pin, "paid", None);
    run("record-service");
    run("read-closed");
    let receipt = p.recover(&store, pin, home(&p)).unwrap();
    assert_eq!(receipt.confirmed.account, solver.pubkey().to_bytes());
    assert_eq!(receipt.intent, t.intent_id());
    let restored = Reservation::unpack(&receipt.confirmed.terminal).unwrap();
    assert_eq!(
        origin::order_bytes(&p.lane, &p.order, &restored.terms),
        origin::order_bytes(&p.lane, &p.order, &t)
    );
    let recipient = Keypair::new().pubkey();
    assert!(vm.get_account(&recipient).is_none());
    let onward = transfer(&solver.pubkey(), &recipient, receipt.confirmed.amount);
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
    assert_eq!(vm.get_balance(&recipient), None);
    let onward_fee = vm.send_transaction(signed.clone()).unwrap().fee;
    println!(
        "Successful claim fees {claim_fee}, extra rent {}, onward fee {onward_fee}",
        terminal.lamports + PRINCIPAL - open.lamports
    );
    assert!(vm.send_transaction(signed).is_err());
    assert_eq!(vm.get_balance(&solver.pubkey()), None);
    assert_eq!(vm.get_balance(&recipient), Some(PRINCIPAL));
    let bytes: u64 = fs::read_dir(&store)
        .unwrap()
        .map(|f| f.unwrap().metadata().unwrap().len())
        .sum();
    println!(
        "{} claim packets, {} B durable archive, {PRINCIPAL} paid once and transferred onward",
        packets.len(),
        bytes
    );
}

fn cold_check(root: &Path, p: &Policy, pin: Pin, terminal: &[u8]) {
    let store = root.join("authority");
    let get = |name: &str| fs::read(root.join(name)).unwrap();
    // Both contenders have lost every request, proof and bank response.
    let offline = root.join("offline");
    fs::create_dir(&offline).unwrap();
    for entry in fs::read_dir(root).unwrap() {
        let f = entry.unwrap();
        let n = f.file_name();
        if !matches!(
            n.to_str().unwrap(),
            "service"
                | "service-head"
                | "finish"
                | "holder"
                | "finish-holder"
                | "finish-head"
                | "finish-head-revoked"
                | "parent"
                | "authority"
                | "maker"
                | "key1"
                | "key2"
                | "key3"
                | "key4"
                | "guard"
                | "offline"
        ) {
            fs::rename(f.path(), offline.join(n)).unwrap();
        }
    }
    let draft = departure::lose_and_restore(root, p, pin, "draft", None);
    departure::pending_current(root,p);
    let mut first = child(root, "settle-a");
    assert_eq!(child(root, "settle-b").wait().unwrap().code(), Some(42));
    assert_eq!(first.wait().unwrap().code(), Some(42));
    assert_eq!(get("settle-a"), get("settle-b"));
    assert_eq!(get("settle-a.compare"), get("settle-b.compare"));
    let receipt_id = get("settle-a").try_into().unwrap();
    departure::lose_and_restore(root, p, pin, "terminal", Some(draft));
    departure::record(root, p, pin, receipt_id);
    let winner = store.join(hex(&get("settle-a")));
    let backup = offline.join("winner");
    fs::rename(&winner, &backup).unwrap();
    assert!(p.recover(&store, pin, home(p)).is_err());
    assert!(p.resume(&store, pin, home(p), &key(4)).is_err());
    fs::rename(backup, &winner).unwrap();
    let snapshot = || {
        let mut files: Vec<_> = fs::read_dir(&store)
            .unwrap()
            .map(|e| {
                let e = e.unwrap();
                (e.file_name(), fs::read(e.path()).unwrap())
            })
            .collect();
        files.sort();
        files
    };
    let sealed = snapshot();
    assert_eq!(child(root, "recover").wait().unwrap().code(), Some(42));
    assert_eq!(get("recovered"), terminal);
    assert_eq!(sealed, snapshot());
}

/// Re-open an existing test machine. This entry never creates new
/// transactions or grants, and never invokes a live signer.
#[test]
#[ignore = "scripts/return-personal RUN"]
fn inspect_personal_machine() {
    let workspace = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .unwrap();
    std::env::set_current_dir(workspace).unwrap();
    let root = std::path::PathBuf::from(std::env::var_os("DWW_PERSONAL_READ").unwrap());
    departure::inspect(&root, &policy(&root));
}
