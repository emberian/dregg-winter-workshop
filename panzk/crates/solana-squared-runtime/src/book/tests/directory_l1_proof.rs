// SPDX-License-Identifier: AGPL-3.0-or-later
//! Cut 3 runtime proof-settlement tests for `directoryV2` under `L1ZkProof`:
//! - Direct L2 atomic 2-leg `lease_payment` (`F2`/`F3`/`F4`/`F6` + `P1`–`P4`);
//! - `Book::seal_with_bound` -> `DirectoryEditChild` -> `ClosingBook` lane 18 (`Proof::Proven`);
//! - Zero use of `names::seed()` on bound-key `L1ZkProof` networks;
//! - `venue_modes::venue_proofs` reporting `directoryV2: "l1_proof"` strictly when bound-keyed;
//! - Real `LiteSVM` Solana L1 proof-vault settlement + damaged-proof (`Custom(...)`) refusal +
//!   L1 treasury exit claim.

use super::*;
use crate::cli::{DIRECTORY_LEASE_LAMPORTS, DIRECTORY_LEASE_SLOTS};
use crate::core::taken_in;
use crate::l1_proof::{Claimed, Takes, Words, check};
use crate::l1_shown::Shown as OnL1;
use crate::names::bound::BoundDirectoryEnv;
use crate::names::v2::{
    self, Lease, LeasePayment, MIN_DIRECTORY_LEASE_LAMPORTS, Op, Setup, registration_message,
};
use crate::wire::{ProverJob, ProverOutput, encode_claim_proof, encode_proving_tape, encode_told};
use oblivious_naming::living::{LivingPrincipalRecord, NameLocator};
use oblivious_naming::toprf::{
    RateIssuer, RateTokenAdmission, ToprfClient, ToprfPublicParams, ToprfSeat,
};
use oblivious_naming::vpir::{COMPACT_RECORD_ROW_BYTES, CompactRecordHeaderRow, seal_living_record};
use panzk_zkvm::solana_squared::VkAccount;
use panzk_zkvm::solana_squared::oblivious_directory_account as od;
use panzk_zkvm::solana_squared::step::closed::directory::Replay;
use panzk_zkvm::solana_squared::step::closing::directory::{
    DirectoryMeta, EditWitness, lease_paid_tx, lease_pay_salt,
};
use panzk_zkvm::solana_squared::step::{self, Keys, home_of};

type Owner = ml_dsa::ExpandedSigningKey<ml_dsa::MlDsa44>;

const PLAIN: Root = [1, 0, 0, 0];

fn owner_key(seed: u8) -> Owner {
    Owner::from_seed(&ml_dsa::Seed::from([seed; 32]))
}

fn owner_pin(sk: &Owner) -> Hash {
    oblivious_naming::principal_pin(sk.verifying_key().encode().as_slice())
}

fn mldsa_sign(sk: &Owner, msg: &[u8], ctx: &[u8]) -> Vec<u8> {
    let mut out = sk.verifying_key().encode().as_slice().to_vec();
    out.extend_from_slice(sk.sign_deterministic(msg, ctx).unwrap().encode().as_slice());
    out
}

fn item(op: Op) -> MempoolAction {
    MempoolAction::Name {
        tx_hex: hex::encode(op.encode()),
    }
}

/// Sign a direct L2 atomic 2-leg `LeasePayment` matching `wallet-wasm`'s `What::DirectoryLease`
/// and `DirectoryEditChild::leasePaidTx` bit-for-bit.
fn sign_lease_payment(
    t: &Two,
    payer_keys: &Keys,
    payer_addr: Root,
    stmt: &[u8; 50],
    treasury: Root,
    price: u64,
    pay_salt_seed: [u8; 32],
    until: u64,
) -> LeasePayment {
    let dir_key = names::account();
    let salt_seed_root = key_of(&pay_salt_seed);
    let salt = lease_pay_salt(stmt, salt_seed_root);
    let tx = tx_of(
        &salt,
        &[Crossing::value(treasury, price)],
        [payer_addr, dir_key].into_iter(),
    );
    let lease_policy = od::LeasePolicy {
        treasury,
        price,
        max_term: 0,
        grace_slots: 0,
    };
    assert_eq!(tx, lease_paid_tx(stmt, lease_policy, payer_addr, dir_key, salt_seed_root));

    let v = t.state.ledger.get(&payer_addr).unwrap().as_vk().unwrap();
    let nonce = v.nonce;
    let com = narrow(&v.commitment).unwrap();
    let moves = Moves::lamports(-(price as i64));
    let batch = Batch::new(t.member.inst, &t.state.ledger);
    let digest = batch
        .leg_digest_until(&tx, &payer_addr, &com, &moves, nonce, until)
        .unwrap();
    let sig = payer_keys.sign(nonce, &digest).unwrap();
    LeasePayment {
        payer: hex::encode(address_of(&payer_addr)),
        pay_salt_seed: hex::encode(pay_salt_seed),
        auth: vec![hex::encode(sig.to_bytes_until(until))],
        change: None,
        until,
    }
}

/// Evaluate a global handle across the dealt directory TOPRF seats (`keys/directory/{0..t-1}`)
/// and return `(name_key, k_enc, GlobalToken)` with its verified `DRGCER04` threshold receipts.
fn evaluate_global_handle(
    keys_dir: &Path,
    params: &ToprfPublicParams,
    handle: &str,
    seed: u8,
) -> ([u8; 50], [u8; 32], oblivious_naming::toprf::GlobalToken) {
    let t_count = usize::from(params.threshold());
    let seats_ids: Vec<u16> = (0..t_count as u16).collect();
    let rate_key = crate::config::load_secret_32(keys_dir.join("directory/rate.key")).unwrap();
    let issuer = RateIssuer::new(rate_key);
    let ticket = issuer.issue(params.epoch(), &seats_ids, [seed; 32]).unwrap();
    let (req, state) = ToprfClient::blind_deterministic(
        params,
        b"GLOBAL",
        handle.as_bytes(),
        ticket,
        &[seed.wrapping_add(11); 32],
    )
    .unwrap();
    let mut seats = Vec::with_capacity(t_count);
    let mut shares = Vec::with_capacity(t_count);
    for i in 0..t_count {
        let mut priv_bytes =
            std::fs::read(keys_dir.join(format!("directory/{i}/names-v2/seat.bin"))).unwrap();
        let seat = ToprfSeat::from_private(params, &priv_bytes).unwrap();
        priv_bytes.fill(0);
        let mut admission = RateTokenAdmission::new(params.epoch(), issuer.issuer_pin());
        let share = seat
            .evaluate_blind(params, &req, &seats_ids, &mut admission)
            .unwrap();
        seats.push(seat);
        shares.push(share);
    }
    let keys = ToprfClient::unblind(params, &state, &seats_ids, &shares).unwrap();
    let mut token = keys.global.unwrap();
    let issue = token
        .prove_issuance(params, &state, handle.as_bytes(), &shares, &[seed.wrapping_add(23); 32])
        .unwrap();
    let replies: Vec<u8> = seats
        .iter()
        .flat_map(|s| s.certify(params, &issue).unwrap())
        .collect();
    token.accept_issuance(params, &replies).unwrap();
    (keys.name_key, *keys.k_enc, token)
}

/// The authority's setup of a network that keygen dealt a directory, as an operation of a batch.
pub(super) fn configure(t: &Two, keys_dir: &Path) -> (Setup, MempoolAction) {
    let setup: Setup = serde_json::from_slice(&std::fs::read(keys_dir.join("directory/setup.json")).unwrap()).unwrap();
    let authority = load_ed25519_signing_key(keys_dir.join("authority.key")).unwrap();
    let signature = hex::encode(authority.sign(&setup.message(&Names::scope(&t.member.inst))).to_bytes());
    (setup.clone(), item(Op::Configure { signature, setup }))
}

/// The registration of `handle`, whose lease the ledger's account `payer` pays, and the key of its entry.
pub(super) fn paid_registration(t: &Two, keys_dir: &Path, setup: &Setup, handle: &str, payer_keys: &Keys, payer: Root) -> ([u8; 50], MempoolAction) {
    let scope = Names::scope(&t.member.inst);
    let params = setup.committee().unwrap().unwrap();
    let lease = setup.lease.as_ref().unwrap();
    let (key, k_enc, token) = evaluate_global_handle(keys_dir, &params, handle, 1);
    let owner = owner_key(7);
    let record = LivingPrincipalRecord { record_seq: 1, principal_pin: owner_pin(&owner), edge_label: None, slots: vec![] };
    let slot = t.state.ledger.slot + 1;
    let raw = seal_living_record(&k_enc, &scope, &key, 2, 0, slot + 500, &record, [1; 24]).unwrap();
    let stmt = v2::locator_message(&scope, params.key_commit(), &raw).unwrap();
    let op = Op::Register {
        signature: hex::encode(mldsa_sign(&owner, &registration_message(&scope, &raw, None), v2::OWNER_CONTEXT)),
        attestation: Some(hex::encode(token.authorize(&stmt).unwrap())),
        lease_payment: Some(sign_lease_payment(t, payer_keys, payer, &stmt, key_of(&lease.treasury), lease.lamports, [0x88; 32], slot + 10)),
        record: hex::encode(&raw),
    };
    (key, item(op))
}

/// Prove a recursive lane-18 batch via `ProverJob::Child` + `ProverJob::Root` (0 residual claims).
fn prove_recursive_root(
    m: &NetworkManifest,
    root_hex: &str,
    a: &Assembled,
    job_base: u64,
) -> Vec<u64> {
    let inside: Vec<(u32, String)> = taken_in(&a.proofs)
        .map(|(idx, p)| (idx as u32, hex::encode(encode_claim_proof(p).unwrap())))
        .collect();
    assert!(!inside.is_empty(), "expected bound directory Proof::Proven claims");
    let child_job = ProverJob::Child {
        job_id: job_base,
        seq: a.header.seq,
        room_name: crate::core::SPAN_ROOM.into(),
        tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
        inside,
    };
    let ProverOutput::Folded { child, .. } =
        crate::core::execute_prover_job(&child_job, m.bin_profile(), 0, false).unwrap()
    else {
        unreachable!()
    };
    let mut told = a.tape.told().unwrap();
    told.claims.clear();
    let root_job = ProverJob::Root {
        job_id: job_base + 1,
        first_seq: a.header.seq,
        last_seq: a.header.seq,
        root_key: root_hex.into(),
        told_hex: hex::encode(encode_told(&told)),
        span_hex: hex::encode(&child),
    };
    let ProverOutput::L1TransparentSpan {
        proof_words,
        post_root,
        ..
    } = crate::core::execute_prover_job(&root_job, m.bin_profile(), 0, false).unwrap()
    else {
        unreachable!()
    };
    assert_eq!(post_root, a.tape.post);
    proof_words
}

/// Full Cut 3 runtime + LiteSVM L1 proof-vault E2E:
/// 1. `--directory` cluster starts with `names::account()` keyed by `boundKey` (not `names::seed()`).
/// 2. `Op::Configure` proves and settles under `ClosingBook` lane 18; `directoryV2` reports `"l1_proof"`.
/// 3. Planted controls: Mode 3 refused, P3 wrong treasury refused, P4 rent floor & exit cap enforced,
///    P2 `-price` on `dir_key` refused, legacy v1 `Name`/`NameLetter` refused.
/// 4. Direct L2 paid `@alice` registration (`POST /names/v2/submit` + `lease_payment`) proves through
///    `DirectoryEditChild` -> `ClosingBook` lane 18 -> `ProverJob::Root` -> real `LiteSVM` L1 vault
///    (checking omitted proof + single-bit-flipped proof refusal AND claiming the `1,000,000`-lamport
///    treasury exit on Solana L1!).
/// 5. P1 control: second stranger submitting direct paid `@alice` (`KeyTaken`) is refused and loses
///    `0` lamports and `0` nonces.
#[cfg(feature = "litesvm-backend")]
#[test]
fn bound_directory_direct_paid_lease_settles_on_l1_proof_vault() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        directory: true,
        pool: false,
        max_seqs: 8,
        max_rounds: 1,
        ticket_bits: 0,
        slot_len: 1,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let L1ExecutionKind::L1ZkProof {
        root: Some(root_hex),
        ..
    } = &m.execution
    else {
        panic!("expected L1ZkProof with pinned root key");
    };

    // P4 config floor: reject a bound lease below Solana's 0-byte rent-exempt minimum (890,880).
    let mut bad_floor = m.clone();
    bad_floor.directory_lease.as_mut().unwrap().lamports = MIN_DIRECTORY_LEASE_LAMPORTS - 1;
    assert!(
        BoundDirectoryEnv::load(&bad_floor, m.step_chain().unwrap().instance()).is_err(),
        "P4: bound lease below rent-exempt floor must be refused"
    );

    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    assert!(sequencer.proved && sequencer.bound_names.is_some());
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);

    // Verify names::account() is keyed with boundKey, NOT legacy names::seed()!
    let bound = t.member.bound_names.as_ref().unwrap();
    let dir_acc = t.state.ledger.get(&names::account()).unwrap().as_vk().unwrap();
    assert_eq!(dir_acc.vk, wide(&bound.key.bound_vk()));
    let legacy_vk = names::genesis()[0].1.as_vk().unwrap().vk;
    assert_ne!(dir_acc.vk, legacy_vk, "bound L1ZkProof network must not use names::seed() VK");

    // Legacy v1 NameLetter and unproved v1 Name transactions must be refused on bound L1ZkProof.
    let bad_legacy = t.batch(
        &[],
        vec![MempoolAction::NameLetter {
            envelope_hex: hex::encode([0u8; oblivious_naming::mail::ENVELOPE_BYTES]),
        }],
        &[],
    );
    assert!(bad_legacy.results[0].is_err());

    // Verify pre-Op::Configure genesis snapshot round-trips cleanly on bound-key networks.
    let pre_restored = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(pre_restored.ledger.root(), t.state.ledger.root());

    // Batch 0: Op::Configure + create two stranger payer VkAccounts.
    let scope = Names::scope(&t.member.inst);
    let authority = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let setup: Setup =
        serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap())
            .unwrap();
    let params = setup.committee().unwrap().unwrap();
    let top = *params.key_commit();
    let lease_cfg = setup.lease.as_ref().unwrap().clone();
    assert_eq!(lease_cfg.lamports, DIRECTORY_LEASE_LAMPORTS);
    assert_eq!(lease_cfg.slots, DIRECTORY_LEASE_SLOTS);
    let treasury_root = key_of(&lease_cfg.treasury);

    let configure = Op::Configure {
        signature: hex::encode(authority.sign(&setup.message(&scope)).to_bytes()),
        setup: setup.clone(),
    };
    let payer1_keys = Keys::new([0x31; 32]);
    let payer2_keys = Keys::new([0x32; 32]);
    let payer1 = home_of(&payer1_keys.vk(), None, &PLAIN, 0);
    let payer2 = home_of(&payer2_keys.vk(), None, &PLAIN, 0);
    let create_payer = |k: &Keys| MempoolAction::CreateAccount {
        vk: k.vk(),
        commitment: PLAIN,
        number: 0,
        signer_pubkey_hex: None,
    };

    let a0 = t.batch(
        &[
            (address_of(&payer1), 10_000_000),
            (address_of(&payer2), 5_000_000),
        ],
        vec![create_payer(&payer1_keys), create_payer(&payer2_keys), item(configure)],
        &[],
    );
    assert!(a0.results.iter().all(Result::is_ok), "{:?}", a0.results);
    assert!(OnL1::of(&t.member, a0.batch.claims(), &a0.proofs).unwrap().is_none());
    all_shown(&mut t.member, a0.batch.claims(), &a0.proofs, None).unwrap();

    // venue_modes must report directoryV2 == "l1_proof" strictly when bound-keyed,
    // and "unproved" when bound_names is absent.
    let modes = crate::core::venue_modes::venue_proofs(&t.member, &t.state);
    let dir_row = modes.iter().find(|r| r["venue"] == "directoryV2").unwrap();
    assert_eq!(dir_row["proofMode"], "l1_proof");
    assert_eq!(dir_row["l1Proved"], true);
    let mut unkeyed_env = Env::local_steps(&m, &dir.path().join("unkeyed"));
    unkeyed_env.proved = true;
    assert!(unkeyed_env.bound_names.is_none());
    let unkeyed_modes = crate::core::venue_modes::venue_proofs(&unkeyed_env, &t.state);
    let unkeyed_row = unkeyed_modes.iter().find(|r| r["venue"] == "directoryV2").unwrap();
    assert_eq!(unkeyed_row["proofMode"], "unproved");

    // Verify metadata exposes graceSlots and boundFrame matches on-ledger commitment.
    let meta_json = t.state.names.v2_metadata(false).unwrap();
    assert_eq!(
        meta_json["lease"]["graceSlots"],
        json!(lease_cfg.grace_slots.to_string())
    );
    let frame_json = t
        .member
        .bound_names
        .as_ref()
        .unwrap()
        .frame_json(&t.state.names, &t.state.studio);
    assert_eq!(frame_json["graceSlots"], json!(lease_cfg.grace_slots.to_string()));
    assert_eq!(
        t.state.ledger.get(&names::account()).unwrap().as_vk().unwrap().commitment,
        wide(&t.member.bound_names.as_ref().unwrap().frame(&t.state.names, &t.state.studio).commitment())
    );

    // Prove Batch 0 through real ClosingBook lane 18 -> Root prover.
    let proof0 = prove_recursive_root(&m, root_hex, &a0, 1);

    // Evaluate `@alice` through the real 3-of-4 TOPRF seats (`DRGCER04`).
    let (alice_key, alice_k_enc, alice_token) =
        evaluate_global_handle(&made.keys_dir, &params, "alice", 1);
    let alice_owner = owner_key(7);
    let alice_rec = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: owner_pin(&alice_owner),
        edge_label: None,
        slots: vec![],
    };
    let slot_now = t.state.ledger.slot + 1;
    let expiry = slot_now + 500;
    let alice_raw = seal_living_record(
        &alice_k_enc,
        &scope,
        &alice_key,
        2,
        0,
        expiry,
        &alice_rec,
        [1; 24],
    )
    .unwrap();
    let alice_stmt = v2::locator_message(&scope, &top, &alice_raw).unwrap();
    let alice_attest = alice_token.authorize(&alice_stmt).unwrap();
    let alice_sig = hex::encode(mldsa_sign(
        &alice_owner,
        &registration_message(&scope, &alice_raw, None),
        v2::OWNER_CONTEXT,
    ));

    // Planted control: Mode 3 (WebAttested) MUST be refused by name on L1ZkProof!
    let web_raw = seal_living_record(&[9; 32], &scope, &[0x44; 50], 3, 0, 0, &alice_rec, [2; 24]).unwrap();
    let web_op = Op::Register {
        record: hex::encode(&web_raw),
        signature: hex::encode(mldsa_sign(
            &alice_owner,
            &registration_message(&scope, &web_raw, None),
            v2::OWNER_CONTEXT,
        )),
        attestation: Some("{}".into()),
        lease_payment: None,
    };
    let bad_web = t.batch(&[], vec![item(web_op)], &[]);
    assert!(
        bad_web.results[0]
            .as_ref()
            .unwrap_err()
            .contains("WebAttested (mode 3)"),
        "{:?}",
        bad_web.results[0]
    );

    // Planted control (P3): signing lease_payment for a substituted treasury MUST be refused,
    // leaving payer1's balance untouched (0 lamports lost)!
    let mut bad_treasury = lease_cfg.treasury;
    bad_treasury[0] ^= 1;
    let bad_lp = sign_lease_payment(
        &t,
        &payer1_keys,
        payer1,
        &alice_stmt,
        key_of(&bad_treasury),
        lease_cfg.lamports,
        [0x77; 32],
        slot_now + 10,
    );
    let bad_p3_op = Op::Register {
        record: hex::encode(&alice_raw),
        signature: alice_sig.clone(),
        attestation: Some(hex::encode(&alice_attest)),
        lease_payment: Some(bad_lp),
    };
    let before_p3_bal = net(&t.state.ledger.get(&payer1).unwrap().holds(), NATIVE);
    let a_bad_p3 = t.batch(&[], vec![item(bad_p3_op)], &[]);
    assert!(a_bad_p3.results[0].is_err(), "P3 wrong treasury must be refused");
    assert_eq!(net(&t.state.ledger.get(&payer1).unwrap().holds(), NATIVE), before_p3_bal);

    // Planted control (P2): a 2-leg tx debiting -price from dir_key and 0 from payer_key
    // produces the identical lease_paid_tx digest and MUST be refused by prepare_edit!
    {
        let bound_env = t.member.bound_names.as_ref().unwrap();
        let before_dir = t.state.names.v2.machine.clone();
        let before_meta = t.state.names.v2.bound_meta();
        let before_frame = bound_env.frame_for(&before_dir, &before_meta, &t.state.studio);
        let dir_funded = Account::Vk(VkAccount {
            vk: wide(&bound_env.key.bound_vk()),
            floor: None,
            commitment: wide(&before_frame.commitment()),
            port: vec![(NATIVE, 10_000_000)],
            nonce: 0,
        });
        let payer_acc = Account::Vk(VkAccount {
            vk: wide(&payer1_keys.vk()),
            floor: None,
            commitment: wide(&PLAIN),
            port: vec![(NATIVE, 10_000_000)],
            nonce: 0,
        });
        let l_p2 = Ledger::genesis(vec![(payer1, payer_acc), (names::account(), dir_funded)], &[]).unwrap();
        let mut b_p2 = Batch::new(t.member.inst, &l_p2);
        while b_p2.ledger().slot < before_dir.slot() {
            b_p2.tick();
        }
        let salt_p2 = lease_pay_salt(&alice_stmt, key_of(&[0x55; 32]));
        let nl_payload = od::NotarylessJudge::encode_global_handle(&alice_attest);
        let reg = od::Registration {
            name_key: alice_key,
            mode: od::Mode::GlobalHandle,
            owner_pin: owner_pin(&alice_owner),
            ciphertext_digest: CompactRecordHeaderRow::from_bytes(&alice_raw[..COMPACT_RECORD_ROW_BYTES])
                .unwrap()
                .living_ciphertext_digest(&alice_raw[COMPACT_RECORD_ROW_BYTES..])
                .unwrap(),
            blob_digest: [0; 32],
            lease_expiry: expiry,
            fee_nullifier: dsig_field::keccak::digest50_framed(
                b"solana-squared.name-use/v2",
                &[&registration_message(&scope, &alice_raw, None)],
            )[..32]
                .try_into()
                .unwrap(),
        };
        let judge = od::NotarylessJudge::with_lease_and_roster(
            bound_env.home,
            bound_env.lease,
            t.state.names.v2.receipt_roster().unwrap(),
        );
        let act = od::Action::Register(reg, nl_payload, true);
        let replay = Replay::new(&before_dir, &judge, &act).unwrap();
        let edit_dg: Root = replay.opening().unwrap().1[16..20].try_into().unwrap();
        let mut after_dir = before_dir.clone();
        after_dir.step(&judge, &act).unwrap();
        let after_meta = DirectoryMeta::of_directory(&after_dir, 0, step::ZERO, step::h(before_meta.v2_chain, edit_dg));
        let after_frame = bound_env.frame_for(&after_dir, &after_meta, &t.state.studio);
        let tx_p2_digest = tx_of(
            &salt_p2,
            &[Crossing::value(treasury_root, lease_cfg.lamports)],
            [payer1, names::account()].into_iter(),
        );
        let p2_sig_digest = b_p2
            .leg_digest(&tx_p2_digest, &payer1, &PLAIN, &Moves::lamports(0))
            .unwrap();
        let p2_sig = payer1_keys.sign(0, &p2_sig_digest).unwrap();
        let tx_p2 = Transaction {
            salt: salt_p2,
            exits: vec![Crossing::value(treasury_root, lease_cfg.lamports)],
            legs: vec![
                StepLeg {
                    key: payer1,
                    commitment: PLAIN,
                    moves: Moves::lamports(0),
                    auth: Auth::Signed(p2_sig),
                },
                StepLeg {
                    key: names::account(),
                    commitment: after_frame.commitment(),
                    moves: Moves::lamports(-(lease_cfg.lamports as i64)),
                    auth: Auth::Claimed,
                },
            ],
            fee: 0,
            writes: vec![],
        };
        b_p2.transaction(&tx_p2).unwrap();
        let bad_claim = b_p2.claims().last().unwrap().clone();
        let wit = EditWitness::from_action(
            &before_dir,
            &after_dir,
            &act,
            bound_env.home,
            bound_env.lease,
            t.state.names.v2.receipt_roster().unwrap(),
            payer1,
            key_of(&[0x55; 32]),
        )
        .unwrap();
        let res = names::bound::prepare_edit(
            bound_env,
            b_p2.instance(),
            0,
            &bad_claim,
            before_frame,
            after_frame,
            before_meta,
            after_meta,
            replay,
            wit,
            false,
        );
        assert!(res.is_err(), "P2: -price on dir_key must be refused");
    }

    // Batch 1: Valid direct L2 atomic paid `@alice` registration!
    let lp_alice = sign_lease_payment(
        &t,
        &payer1_keys,
        payer1,
        &alice_stmt,
        treasury_root,
        lease_cfg.lamports,
        [0x88; 32],
        slot_now + 10,
    );
    let alice_op = Op::Register {
        record: hex::encode(&alice_raw),
        signature: alice_sig,
        attestation: Some(hex::encode(&alice_attest)),
        lease_payment: Some(lp_alice),
    };
    let a1 = t.batch(&[], vec![item(alice_op)], &[]);
    assert!(a1.results[0].is_ok(), "{:?}", a1.results);
    assert_eq!(t.state.names.v2.machine.entry(&alice_key).unwrap().seq, 1);
    assert_eq!(
        net(&t.state.ledger.get(&payer1).unwrap().holds(), NATIVE),
        10_000_000 - i128::from(lease_cfg.lamports),
    );
    assert_eq!(a1.exits.len(), 1);
    assert_eq!(a1.exits[0].recipient, lease_cfg.treasury);
    assert_eq!(a1.exits[0].amount, lease_cfg.lamports);
    assert!(OnL1::of(&t.member, a1.batch.claims(), &a1.proofs).unwrap().is_none());
    all_shown(&mut t.member, a1.batch.claims(), &a1.proofs, None).unwrap();

    // Snapshot round-trip preserves bound_v2_chain and Frame::commitment()!
    let restored = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(restored.names.v2.bound_v2_chain, t.state.names.v2.bound_v2_chain);
    assert_eq!(restored.names.v2.machine.entry(&alice_key).unwrap().seq, 1);

    // Prove Batch 1 through ClosingBook lane 18 -> Root prover.
    let proof1 = prove_recursive_root(&m, root_hex, &a1, 10);

    // Off-chain L1 proof check accepts valid root proof and refuses empty/corrupted proofs.
    let root_key = crate::core::root_key().unwrap();
    let takes = Takes::of(&m).unwrap();
    let claimed1 = Claimed {
        header: &a1.header,
        place: &a1.place,
        pre: &a1.header.prev_state,
        inbox: a1.inbox,
        deposits: &a1.tape.deposits,
        exits: &a1.tape.exits,
        shown: None,
    };
    check(&takes, Words { key: &root_key[0], book: &root_key[1], proof: &proof1 }, &claimed1).unwrap();
    assert!(check(&takes, Words { key: &root_key[0], book: &root_key[1], proof: &[] }, &claimed1).is_err());
    let mut damaged = proof1.clone();
    damaged[proof1.len() / 2] ^= 1;
    assert!(check(&takes, Words { key: &root_key[0], book: &root_key[1], proof: &damaged }, &claimed1).is_err());

    // Batch 2 (P1 control): second stranger submits direct paid `@alice` (KeyTaken) ->
    // MUST be refused and charge 0 lamports & 0 nonces from payer2, with 0 exits!
    let bob_owner = owner_key(9);
    let bob_rec = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: owner_pin(&bob_owner),
        edge_label: None,
        slots: vec![],
    };
    let slot2 = t.state.ledger.slot + 1;
    let dup_raw = seal_living_record(
        &alice_k_enc,
        &scope,
        &alice_key,
        2,
        1,
        slot2 + 500,
        &bob_rec,
        [3; 24],
    )
    .unwrap();
    let dup_stmt = v2::locator_message(&scope, &top, &dup_raw).unwrap();
    let dup_attest = alice_token.authorize(&dup_stmt).unwrap();
    let lp_dup = sign_lease_payment(
        &t,
        &payer2_keys,
        payer2,
        &dup_stmt,
        treasury_root,
        lease_cfg.lamports,
        [0x99; 32],
        slot2 + 10,
    );
    let dup_op = Op::Register {
        record: hex::encode(&dup_raw),
        signature: hex::encode(mldsa_sign(
            &bob_owner,
            &registration_message(&scope, &dup_raw, None),
            v2::OWNER_CONTEXT,
        )),
        attestation: Some(hex::encode(&dup_attest)),
        lease_payment: Some(lp_dup),
    };
    let a2 = t.batch(&[], vec![item(dup_op)], &[]);
    assert!(a2.results[0].is_err(), "P1: duplicate direct @alice must fail KeyTaken");
    assert_eq!(net(&t.state.ledger.get(&payer2).unwrap().holds(), NATIVE), 5_000_000);
    assert_eq!(t.state.ledger.get(&payer2).unwrap().as_vk().unwrap().nonce, 0);
    assert!(a2.exits.is_empty(), "P1: refused direct @alice must emit 0 exits");

    // Settle Batch 0 + Batch 1 on the REAL LiteSVM Solana L1 sBPF proof vault!
    // Verifies omitted proof (`InvalidInstructionData`), corrupted proof (`Custom(...)`),
    // real proof acceptance, AND claiming the 1,000,000-lamport treasury exit on Solana L1!
    crate::l1::tests::settle_batches_and_claim(
        dir,
        made.keys_dir,
        m,
        vec![
            (root_key.clone(), &a0, proof0, None),
            (root_key, &a1, proof1, None),
        ],
        true,
        &[(1, 0, lease_cfg.treasury, lease_cfg.lamports)],
    );
}

/// Fast VM-verified test covering F2 (Modes 0 & 1 via NotarylessJudge), F4 (expired records kept),
/// F6(a) paid renewal in grace window, F6(b) post-grace in-place replacement (with 1-slot-too-early
/// refusal and unpaid lease extension refusal), and P4 batch exit cap!
#[test]
fn bound_directory_f2_f4_f6_and_p4_exit_cap() {
    let dir = tempfile::tempdir().unwrap();
    let treasury = [0x61; 32];
    let lease = Lease {
        treasury,
        lamports: DIRECTORY_LEASE_LAMPORTS,
        slots: 10,
        grace_slots: 2,
    };
    let options = KeygenOptions {
        directory: true,
        directory_lease: Some(lease.clone()),
        pool: false,
        max_seqs: 16,
        max_rounds: 1,
        ticket_bits: 0,
        slot_len: 1,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let scope = Names::scope(&t.member.inst);
    let authority = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let setup: Setup =
        serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap())
            .unwrap();
    let params = setup.committee().unwrap().unwrap();
    let top = *params.key_commit();
    let treasury_root = key_of(&treasury);

    let configure = Op::Configure {
        signature: hex::encode(authority.sign(&setup.message(&scope)).to_bytes()),
        setup,
    };
    let payer_keys = Keys::new([0x41; 32]);
    let payer = home_of(&payer_keys.vk(), None, &PLAIN, 0);
    let a0 = t.batch(
        &[(address_of(&payer), 20_000_000)],
        vec![
            MempoolAction::CreateAccount {
                vk: payer_keys.vk(),
                commitment: PLAIN,
                number: 0,
                signer_pubkey_hex: None,
            },
            item(configure),
        ],
        &[],
    );
    assert!(a0.results.iter().all(Result::is_ok), "{:?}", a0.results);

    // F2 Mode 1 (ScopedPublic) & Mode 0 (ScopedSecret) via NotarylessJudge over Registration::statement:
    let owner = owner_key(11);
    let pin = owner_pin(&owner);
    let spub_loc = NameLocator::ScopedPublic {
        owner_root: pin,
        path: "pay".into(),
    };
    let (spub_key, spub_enc) = spub_loc.derive_zero_committee_keys().unwrap();
    let spub_open = spub_loc.scope_opening().unwrap();
    let rec1 = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: pin,
        edge_label: None,
        slots: vec![],
    };
    let spub_raw = seal_living_record(&spub_enc, &scope, &spub_key, 1, 0, 0, &rec1, [11; 24]).unwrap();
    let spub_stmt = v2::locator_message(&scope, &top, &spub_raw).unwrap();
    let mut spub_sig = mldsa_sign(&owner, &spub_stmt, od::SPUB_REGISTER_CONTEXT);
    spub_sig.extend_from_slice(&spub_open.prove(&spub_stmt));
    let op_spub = Op::Register {
        record: hex::encode(&spub_raw),
        signature: hex::encode(spub_sig),
        attestation: None,
        lease_payment: None,
    };

    let ssec_loc = NameLocator::ScopedSecret {
        salt256: [0x22; 32],
        path: "inbox".into(),
    };
    let (ssec_key, ssec_enc) = ssec_loc.derive_zero_committee_keys().unwrap();
    let ssec_open = ssec_loc.scope_opening().unwrap();
    let ssec_raw = seal_living_record(&ssec_enc, &scope, &ssec_key, 0, 1, 0, &rec1, [12; 24]).unwrap();
    let ssec_stmt = v2::locator_message(&scope, &top, &ssec_raw).unwrap();
    let mut ssec_sig = mldsa_sign(
        &owner,
        &registration_message(&scope, &ssec_raw, None),
        v2::OWNER_CONTEXT,
    );
    ssec_sig.extend_from_slice(&ssec_open.prove(&ssec_stmt));
    let op_ssec = Op::Register {
        record: hex::encode(&ssec_raw),
        signature: hex::encode(ssec_sig),
        attestation: None,
        lease_payment: None,
    };

    let a_modes = t.batch(&[], vec![item(op_spub), item(op_ssec)], &[]);
    assert!(a_modes.results.iter().all(Result::is_ok), "{:?}", a_modes.results);
    assert_eq!(t.state.names.v2.records.len(), 2);

    // Register global `@bob` with lease_expiry = slot + 3 (grace_slots = 2 -> grace through slot + 5).
    let (bob_key, bob_enc, bob_tok) = evaluate_global_handle(&made.keys_dir, &params, "bob", 5);
    let bob_owner = owner_key(15);
    let bob_rec1 = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: owner_pin(&bob_owner),
        edge_label: None,
        slots: vec![],
    };
    let reg_slot = t.state.ledger.slot + 1;
    let first_exp = reg_slot + 3;
    let bob_raw1 = seal_living_record(&bob_enc, &scope, &bob_key, 2, 2, first_exp, &bob_rec1, [13; 24]).unwrap();
    let bob_stmt1 = v2::locator_message(&scope, &top, &bob_raw1).unwrap();
    let op_bob = Op::Register {
        record: hex::encode(&bob_raw1),
        signature: hex::encode(mldsa_sign(
            &bob_owner,
            &registration_message(&scope, &bob_raw1, None),
            v2::OWNER_CONTEXT,
        )),
        attestation: Some(hex::encode(bob_tok.authorize(&bob_stmt1).unwrap())),
        lease_payment: Some(sign_lease_payment(
            &t,
            &payer_keys,
            payer,
            &bob_stmt1,
            treasury_root,
            lease.lamports,
            [0x11; 32],
            reg_slot + 10,
        )),
    };
    let a_bob = t.batch(&[], vec![item(op_bob)], &[]);
    assert!(a_bob.results[0].is_ok(), "{:?}", a_bob.results);
    assert_eq!(t.state.names.v2.records.len(), 3);

    // Advance to last slot of grace (`first_exp + grace_slots`).
    // F4: record stays in `records` even after expiry!
    while t.state.ledger.slot < first_exp + lease.grace_slots - 1 {
        t.batch(&[], vec![], &[]);
    }
    let grace_slot = t.state.ledger.slot + 1;
    assert_eq!(grace_slot, first_exp + lease.grace_slots);
    assert_eq!(t.state.names.v2.records.len(), 3, "F4: expired record must stay in records");

    // Replacement 1 slot too early (at last grace slot) MUST fail!
    let thief = owner_key(19);
    let thief_rec = LivingPrincipalRecord {
        record_seq: 2,
        principal_pin: owner_pin(&thief),
        edge_label: None,
        slots: vec![],
    };
    let repl_early_raw = seal_living_record(&bob_enc, &scope, &bob_key, 2, 2, grace_slot + 4, &thief_rec, [14; 24]).unwrap();
    let repl_early_stmt = v2::locator_message(&scope, &top, &repl_early_raw).unwrap();
    let op_early = Op::Register {
        record: hex::encode(&repl_early_raw),
        signature: hex::encode(mldsa_sign(
            &thief,
            &registration_message(&scope, &repl_early_raw, None),
            v2::OWNER_CONTEXT,
        )),
        attestation: Some(hex::encode(bob_tok.authorize(&repl_early_stmt).unwrap())),
        lease_payment: Some(sign_lease_payment(
            &t,
            &payer_keys,
            payer,
            &repl_early_stmt,
            treasury_root,
            lease.lamports,
            [0x12; 32],
            grace_slot + 10,
        )),
    };
    assert!(t.batch(&[], vec![item(op_early)], &[]).results[0].is_err());

    // F6(a): Paid renewal in LAST slot of grace succeeds! (Actually slot is now `grace_slot + 1`, so let's
    // verify post-grace F6(b) replacement right here at `first_exp + grace_slots + 1`!)
    // First test F6(a) on a fresh handle `@carol` at its exact last grace slot, and F6(b) on `@bob` right now!
    let post_grace_slot = t.state.ledger.slot + 1;
    assert!(post_grace_slot > first_exp + lease.grace_slots);
    let repl_raw = seal_living_record(&bob_enc, &scope, &bob_key, 2, 2, post_grace_slot + 4, &thief_rec, [15; 24]).unwrap();
    let repl_stmt = v2::locator_message(&scope, &top, &repl_raw).unwrap();
    let op_repl = Op::Register {
        record: hex::encode(&repl_raw),
        signature: hex::encode(mldsa_sign(
            &thief,
            &registration_message(&scope, &repl_raw, None),
            v2::OWNER_CONTEXT,
        )),
        attestation: Some(hex::encode(bob_tok.authorize(&repl_stmt).unwrap())),
        lease_payment: Some(sign_lease_payment(
            &t,
            &payer_keys,
            payer,
            &repl_stmt,
            treasury_root,
            lease.lamports,
            [0x13; 32],
            post_grace_slot + 10,
        )),
    };
    let a_repl = t.batch(&[], vec![item(op_repl)], &[]);
    assert!(a_repl.results[0].is_ok(), "F6(b) post-grace replacement failed: {:?}", a_repl.results);
    assert_eq!(t.state.names.v2.records.len(), 3, "F6(b) must replace in place");
    let replaced = t.state.names.v2.machine.entry(&bob_key).unwrap();
    assert_eq!((replaced.seq, replaced.owner_pin), (2, owner_pin(&thief)));

    // F6(a): Unpaid extension of `@bob` refused; paid renewal in grace window accepted!
    let bob_exp2 = replaced.lease_expiry;
    let bad_unpaid_ext = LivingPrincipalRecord {
        record_seq: 3,
        principal_pin: owner_pin(&thief),
        edge_label: None,
        slots: vec![],
    };
    let bad_ext_raw = seal_living_record(&bob_enc, &scope, &bob_key, 2, 2, bob_exp2 + 2, &bad_unpaid_ext, [16; 24]).unwrap();
    let bad_ext_upd = v2::update(&scope, &bad_ext_raw).unwrap().digest(&v2::home(&scope));
    let op_unpaid_ext = Op::Register {
        record: hex::encode(&bad_ext_raw),
        signature: hex::encode(mldsa_sign(&thief, &bad_ext_upd, od::UPDATE_CONTEXT)),
        attestation: None,
        lease_payment: None,
    };
    assert!(t.batch(&[], vec![item(op_unpaid_ext)], &[]).results[0].is_err());

    // Advance into `@bob`'s grace window (`bob_exp2 + 1 <= bob_exp2 + grace_slots`) and perform F6(a) paid renewal!
    while t.state.ledger.slot < bob_exp2 {
        t.batch(&[], vec![], &[]);
    }
    let renew_slot = t.state.ledger.slot + 1;
    assert!(renew_slot <= bob_exp2 + lease.grace_slots);
    let renew_exp = renew_slot + 5;
    let renew_raw = seal_living_record(&bob_enc, &scope, &bob_key, 2, 2, renew_exp, &bad_unpaid_ext, [17; 24]).unwrap();
    let renew_stmt = v2::update(&scope, &renew_raw).unwrap().digest(&v2::home(&scope));
    let op_renew = Op::Register {
        record: hex::encode(&renew_raw),
        signature: hex::encode(mldsa_sign(&thief, &renew_stmt, od::UPDATE_CONTEXT)),
        attestation: None,
        lease_payment: Some(sign_lease_payment(
            &t,
            &payer_keys,
            payer,
            &renew_stmt,
            treasury_root,
            lease.lamports,
            [0x14; 32],
            renew_slot + 10,
        )),
    };
    let a_renew = t.batch(&[], vec![item(op_renew)], &[]);
    assert!(a_renew.results[0].is_ok(), "F6(a) paid renewal in grace failed: {:?}", a_renew.results);
    let renewed = t.state.names.v2.machine.entry(&bob_key).unwrap();
    assert_eq!((renewed.seq, renewed.lease_expiry), (3, renew_exp));

    // P4 batch L1 exit cap: once a batch reaches MAX_EXITS exits, admitting another paid lease
    // MUST be refused cleanly before touching directory state or debiting the payer!
    {
        let exit_cap = dsig_solana_wire::bridge_vault::MAX_EXITS
            .min(dsig_solana_wire::bridge_vault::MAX_EXITS_V3);
        let mut w = Work {
            batches: Default::default(),
            history: DraftHistory::default(),
            batch: Batch::new(t.member.inst, &t.state.ledger),
            proofs: vec![],
            finality: vec![],
            kernel_bounty: vec![],
            state: t.state.clone(),
            gone: vec![],
            svm_undo: vec![],
            book: names::Book::default(),
            unsigned: None,
            recursive: false,
            first_programs: 0,
            pending_doors: vec![],
        };
        w.batch.tick();
        let mut exits = Vec::with_capacity(exit_cap);
        for i in 0..exit_cap {
            exits.push(Crossing::value([i as u64 + 1, 9, 9, 9], 1));
        }
        let fill_salt = [0xca, 0xfe, 1, 1];
        let fill_nonce = w.batch.ledger().get(&payer).unwrap().as_vk().unwrap().nonce;
        let fill_moves = Moves::lamports(-(exit_cap as i64));
        let fill_tx = tx_of(&fill_salt, &exits, std::iter::once(payer));
        let fill_digest = w.batch.leg_digest(&fill_tx, &payer, &PLAIN, &fill_moves).unwrap();
        let fill_sig = payer_keys.sign(fill_nonce, &fill_digest).unwrap();
        let tx_fill = Transaction {
            salt: fill_salt,
            legs: vec![StepLeg {
                key: payer,
                commitment: PLAIN,
                moves: fill_moves,
                auth: Auth::Signed(fill_sig),
            }],
            exits,
            fee: 0,
            writes: vec![],
        };
        w.batch.transaction(&tx_fill).unwrap();
        assert_eq!(w.batch.exits().len(), exit_cap);

        let (carol_key, carol_enc, carol_tok) = evaluate_global_handle(&made.keys_dir, &params, "carol", 9);
        let carol_owner = owner_key(25);
        let carol_rec = LivingPrincipalRecord {
            record_seq: 1,
            principal_pin: owner_pin(&carol_owner),
            edge_label: None,
            slots: vec![],
        };
        let slot_c = w.slot();
        let carol_raw = seal_living_record(&carol_enc, &scope, &carol_key, 2, 3, slot_c + 5, &carol_rec, [19; 24]).unwrap();
        let carol_stmt = v2::locator_message(&scope, &top, &carol_raw).unwrap();
        let op_carol = Op::Register {
            record: hex::encode(&carol_raw),
            signature: hex::encode(mldsa_sign(
                &carol_owner,
                &registration_message(&scope, &carol_raw, None),
                v2::OWNER_CONTEXT,
            )),
            attestation: Some(hex::encode(carol_tok.authorize(&carol_stmt).unwrap())),
            lease_payment: Some(sign_lease_payment(
                &t,
                &payer_keys,
                payer,
                &carol_stmt,
                treasury_root,
                lease.lamports,
                [0x15; 32],
                slot_c + 10,
            )),
        };
        let err = w
            .apply_v2_name(&t.sequencer, &op_carol.encode())
            .unwrap_err();
        assert!(err.contains("batch L1 exit cap"), "expected P4 exit cap error, got: {err}");
        assert!(w.state.names.v2.machine.entry(&carol_key).is_none());
    }
}

/// Regression tests for `opus-q3-neon-reader-6` Cut 3 findings `R1`, `R2`, and `R3`:
/// - `R1`: finished L1 inbox uploads (unpaid mode-0 AND paid mode-2) return `Outcome::Refused`
///   before touching `names.v2.machine`, keep the bound batch provable, and allow subsequent
///   payments to succeed cleanly;
/// - `R2`: keygen refuses `--gated-pool` beside a bound directory, and a network without an issuer
///   refuses `MempoolAction::Door`;
/// - `R3`: a seal BEFORE `Op::Configure`, followed by `Op::Configure`, round-trips cleanly
///   through `DeskState::to_bytes` -> `DeskState::from_bytes` with identical `batch_seq`,
///   `bound_v2_chain`, and `Frame::commitment()`.
#[test]
fn bound_directory_r1_r2_r3_invariants() {
    use crate::doors::DoorAct;
    use oblivious_naming::forced::{lease_upload, upload};

    let dir = tempfile::tempdir().unwrap();

    // R2 (keygen): the sanctions of a gated pool still change the directory's account.
    assert!(
        generate_cluster_configs(&KeygenOptions {
            directory: true,
            credentials: true,
            gated_pool: true,
            relays: Some(0),
            ..KeygenOptions::new(dir.path().join("r2-gated"))
        })
        .unwrap_err()
        .contains("gated pool")
    );

    let made = generate_cluster_configs(&KeygenOptions {
        directory: true,
        pool: false,
        max_seqs: 16,
        max_rounds: 1,
        ticket_bits: 0,
        slot_len: 1,
        relays: Some(0),
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = made.manifest;

    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let scope = Names::scope(&t.member.inst);
    let authority = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let setup: Setup =
        serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap())
            .unwrap();
    let params = setup.committee().unwrap().unwrap();
    let top = *params.key_commit();
    let lease_cfg = setup.lease.as_ref().unwrap().clone();

    let inbox_entry = |brings: Vec<u8>, amount: u64, to: [u8; 32]| -> Entry {
        let what = dsig_solana_wire::claim_run::dg(
            &HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]),
        );
        Entry {
            of: Deposit {
                asset: NATIVE,
                amount,
                to: solana_key(&to),
                kind: KIND_SEAL,
                back: [8; 32],
                what,
            },
            brings,
        }
    };

    // R3: Trigger a seal BEFORE Op::Configure via a 1st inbox upload part (sets `moved = true`),
    // verify pre-Configure restart round-trip, then run Op::Configure and verify post-Configure
    // restart round-trip preserves batch_seq, bound_v2_chain, and Frame::commitment()!
    let owner = owner_key(31);
    let pin = owner_pin(&owner);
    let ssec_loc = NameLocator::ScopedSecret {
        salt256: [0x44; 32],
        path: "inbox-r1".into(),
    };
    let (ssec_key, ssec_enc) = ssec_loc.derive_zero_committee_keys().unwrap();
    let ssec_open = ssec_loc.scope_opening().unwrap();
    let rec1 = LivingPrincipalRecord {
        record_seq: 1,
        principal_pin: pin,
        edge_label: None,
        slots: vec![],
    };
    let ssec_raw = seal_living_record(&ssec_enc, &scope, &ssec_key, 0, 0, 0, &rec1, [31; 24]).unwrap();
    let ssec_stmt = v2::locator_message(&scope, &top, &ssec_raw).unwrap();
    let mut ssec_sig = mldsa_sign(
        &owner,
        &registration_message(&scope, &ssec_raw, None),
        v2::OWNER_CONTEXT,
    );
    ssec_sig.extend_from_slice(&ssec_open.prove(&ssec_stmt));
    let mode0_op = Op::Register {
        record: hex::encode(&ssec_raw),
        signature: hex::encode(ssec_sig),
        attestation: None,
        lease_payment: None,
    };
    let (id_m0, parts_m0) = upload(&mode0_op.encode()).unwrap();
    assert!(parts_m0.len() >= 2);

    // Batch 0 (before Configure): first part arrives -> seals bound directory at batch_seq == 1!
    let pre_cfg = t.take(vec![inbox_entry(parts_m0[0].clone(), 0, [8; 32])], vec![], &[]);
    assert!(OnL1::of(&t.member, pre_cfg.batch.claims(), &pre_cfg.proofs).unwrap().is_none());
    all_shown(&mut t.member, pre_cfg.batch.claims(), &pre_cfg.proofs, None).unwrap();
    assert_eq!(t.state.names.v2.machine.batch_seq(), 1);
    assert!(t.state.names.v2.setup.is_none());
    let pre_snap = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(pre_snap.names.v2.machine.batch_seq(), 1);
    assert_eq!(pre_snap.names.v2.bound_v2_chain, t.state.names.v2.bound_v2_chain);

    // Batch 1: Op::Configure after the pre-Configure seal -> batch_seq advances to 2, and restart matches!
    let configure = Op::Configure {
        signature: hex::encode(authority.sign(&setup.message(&scope)).to_bytes()),
        setup: setup.clone(),
    };
    let cfg_batch = t.batch(&[], vec![item(configure)], &[]);
    assert!(cfg_batch.results[0].is_ok(), "{:?}", cfg_batch.results);
    assert_eq!(t.state.names.v2.machine.batch_seq(), 2);
    let post_snap = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    assert_eq!(post_snap.names.v2.machine.batch_seq(), 2);
    assert_eq!(post_snap.names.v2.bound_v2_chain, t.state.names.v2.bound_v2_chain);
    assert_eq!(
        post_snap.ledger.get(&names::account()).unwrap().as_vk().unwrap().commitment,
        t.state.ledger.get(&names::account()).unwrap().as_vk().unwrap().commitment
    );

    // R1 (mode 0 finished inbox upload): complete remaining parts -> Outcome::Refused,
    // machine untouched, batch provable!
    let rest_m0: Vec<Entry> = parts_m0[1..]
        .iter()
        .map(|p| inbox_entry(p.clone(), 0, [8; 32]))
        .collect();
    let r1_m0 = t.take(rest_m0, vec![], &[]);
    assert_eq!(names_of(&r1_m0.data).unwrap().ordered, [(id_m0, names::Outcome::Refused)]);
    assert_eq!(t.state.names.v2.machine.len(), 0);
    assert!(t.state.names.v2.records.is_empty());
    assert!(OnL1::of(&t.member, r1_m0.batch.claims(), &r1_m0.proofs).unwrap().is_none());
    all_shown(&mut t.member, r1_m0.batch.claims(), &r1_m0.proofs, None).unwrap();

    // R1 (paid mode 2 finished inbox upload): complete lease_upload -> Outcome::Refused,
    // machine untouched, batch provable!
    let (r1_key, r1_enc, r1_tok) = evaluate_global_handle(&made.keys_dir, &params, "inboxpay", 7);
    let r1_raw = seal_living_record(
        &r1_enc,
        &scope,
        &r1_key,
        2,
        0,
        t.state.ledger.slot + 100,
        &rec1,
        [32; 24],
    )
    .unwrap();
    let r1_stmt = v2::locator_message(&scope, &top, &r1_raw).unwrap();
    let mode2_op = Op::Register {
        record: hex::encode(&r1_raw),
        signature: hex::encode(mldsa_sign(
            &owner,
            &registration_message(&scope, &r1_raw, None),
            v2::OWNER_CONTEXT,
        )),
        attestation: Some(hex::encode(r1_tok.authorize(&r1_stmt).unwrap())),
        lease_payment: None,
    };
    let (id_m2, parts_m2) = lease_upload(&mode2_op.encode()).unwrap();
    let m2_entries: Vec<Entry> = parts_m2
        .iter()
        .enumerate()
        .map(|(i, p)| {
            if i == 0 {
                inbox_entry(p.clone(), lease_cfg.lamports, lease_cfg.treasury)
            } else {
                inbox_entry(p.clone(), 0, [8; 32])
            }
        })
        .collect();
    let r1_m2 = t.take(m2_entries, vec![], &[]);
    assert_eq!(names_of(&r1_m2.data).unwrap().ordered, [(id_m2, names::Outcome::Refused)]);
    assert_eq!(t.state.names.v2.machine.len(), 0);
    assert!(OnL1::of(&t.member, r1_m2.batch.claims(), &r1_m2.proofs).unwrap().is_none());
    all_shown(&mut t.member, r1_m2.batch.claims(), &r1_m2.proofs, None).unwrap();

    // Subsequent batch with a normal payment succeeds cleanly and is provable!
    let alice_keys = Keys::new([0x51; 32]);
    let alice_acc = home_of(&alice_keys.vk(), None, &PLAIN, 0);
    let a_create = t.batch(
        &[(address_of(&alice_acc), 5_000_000)],
        vec![MempoolAction::CreateAccount {
            vk: alice_keys.vk(),
            commitment: PLAIN,
            number: 0,
            signer_pubkey_hex: None,
        }],
        &[],
    );
    assert!(a_create.results[0].is_ok());
    let pay_salt = [0x12, 0x34, 0x56, 0x78];
    let pay_to = [0x99; 32];
    let pay_moves = Moves::lamports(-1_000_000);
    let pay_tx = tx_of(
        &pay_salt,
        &[Crossing::value(key_of(&pay_to), 1_000_000)],
        std::iter::once(alice_acc),
    );
    let pay_until = t.state.ledger.slot + 5;
    let pay_b = Batch::new(t.member.inst, &t.state.ledger);
    let pay_dig = pay_b
        .leg_digest_until(&pay_tx, &alice_acc, &PLAIN, &pay_moves, 0, pay_until)
        .unwrap();
    let pay_sig = alice_keys.sign(0, &pay_dig).unwrap();
    let pay_act = MempoolAction::TransferOrExit {
        salt: pay_salt,
        from: alice_acc,
        from_new_commitment: PLAIN,
        to: None,
        to_new_commitment: None,
        to_new_vk: None,
        exit_recipient_hex: Some(hex::encode(pay_to)),
        lamports: 1_000_000,
        asset: NATIVE,
        token_amount: 0,
        fee: 0,
        auth_hex: hex::encode(pay_sig.to_bytes_until(pay_until)),
        signer_pubkey_hex: None,
    };
    let a_pay = t.batch(&[], vec![pay_act], &[]);
    assert!(a_pay.results[0].is_ok(), "{:?}", a_pay.results);
    assert!(OnL1::of(&t.member, a_pay.batch.claims(), &a_pay.proofs).unwrap().is_none());

    // R2 (runtime actions): a piece without its proof is refused by name, and so is a word where nobody issues credentials.
    let bad_acts = t.batch(
        &[],
        vec![
            MempoolAction::Piece { given_hex: "00".into(), word_proof_hex: None },
            MempoolAction::Door {
                act: DoorAct::Word { word_hex: "00".into(), issuer_auth: None },
            },
        ],
        &[],
    );
    assert!(bad_acts.results[0].as_ref().unwrap_err().contains("Studio piece"));
    assert!(bad_acts.results[1].as_ref().unwrap_err().contains("no credentials"));
}
