// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit the shape inputs for the shared account and its pinned child receivers.
//!
//! Three stages:
//! - `--name ARTIFACTS`, `--name-wide ARTIFACTS`: record `directory_name` and `directory_name_wide`, an edit as one proof, in
//!   its rooms for an owner and three seats, or seven.
//! - `--children ARTIFACTS`: records `credential_gate_child` and `directory_edit_child`
//!   (requires only `verifier/credential/verifier.desc`). Uses a worst-case `t = N = 10`
//!   `DRGCER04` paid `GlobalHandle` registration (`1 + 10` ML-DSA-44 verifications) under
//!   `NotarylessJudge` so the recorded `directory_edit_child` room covers every mode, opcode,
//!   and threshold quorum `2 <= t <= N <= 10`.
//! - `ARTIFACTS`: records all 6 outer bound-key shapes (`directory_seal`, `directory_edit`,
//!   `credential_scoped`, `credential_trade`, `studio_move_bound`, `studio_mint_bound`)
//!   (requires the child descriptors plus the Move hiding descriptor).

use std::path::Path;
use dreggference_wire::pool5::pool5_pk_prf;
use dsig_binfield::BinZkProfile;
use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};
use dsig_realcrypto::mlkem_diversified::Wallet;
use panzk_zkvm::solana_squared::{
    collection::{Book, CollectionKey, CollectionMove, STUDIO, Secret, piece_program, word_guest::WordGuest},
    credentials::{CredentialPolicy, Issuer, door, no_grants, scope_id},
    oblivious_directory_account::{
        Action, Directory, GLOBAL_REGISTER_CONTEXT, Judge, LeasePolicy, Mode, NotarylessJudge,
        RECEIPT_CERT_MAGIC, RECEIPT_SIGN_CONTEXT, ReceiptRoster, Registration,
    },
    step::{
        ZERO, wide,
        closed::directory::Replay,
        closing::{
            descriptor,
            directory::{
                Binding, Candidate, DirectoryMeta, Doors, EditWitness, Frame, GateStanding, Pins,
                StudioKeys, TagSet, authority_root, dir_authority, edit_child_room,
                build_edit_child_arena, clock, execute_edit_child, handover_streams, mint_streams, lease_paid_tx, prove_edit_child,
            },
        },
        last_wire::LastWireProof,
    },
};
use panzk_zkvm::uniform_blind_vc::vc_hold;

struct Clock;
impl Judge for Clock {
    fn home(&self) -> [u8; 50] { [0; 50] }
    fn certified_key(&self, _: &[u8; 50], _: &[u8; 50], _: &[u8]) -> Option<(Mode, [u8; 50])> { None }
}

fn words32(b: &[u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap()))
}

fn write(dir: &Path, proof: LastWireProof) {
    proof.verify().unwrap();
    std::fs::create_dir_all(dir).unwrap();
    for (file, data) in proof.files().unwrap() {
        std::fs::write(dir.join(file), data).unwrap();
    }
    println!("{}: {} proof bytes", dir.display(), proof.proof.to_bytes().len());
}

fn make_global_register(home: &[u8; 50], toprf: &[u8; 50], slot: u64, n: u8) -> (ReceiptRoster, Action, [u8; 50]) {
    let seats: Vec<(Vec<u8>, _)> = (0u8..n)
        .map(|i| ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[100 + i; 32]))
        .collect();
    let roster = ReceiptRoster::new(n.into(), seats.iter().map(|(pk, _)| pk.clone()).collect()).unwrap();
    let (pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[41u8; 32]);
    let name_key = NotarylessJudge::global_handle_key_v2(toprf, &[0x55; 32]);
    let owner_pin = oblivious_naming::principal_pin(&pk);
    let reg = Registration {
        name_key,
        mode: Mode::GlobalHandle,
        owner_pin,
        ciphertext_digest: [12; 32],
        blob_digest: [13; 32],
        lease_expiry: slot + 100,
        fee_nullifier: [14; 32],
    };
    let stmt = reg.statement(home, toprf);
    let sig = ml_dsa_sign_deterministic(&sk, &stmt, GLOBAL_REGISTER_CONTEXT).unwrap();
    let q: u16 = (1 << n) - 1; // all of them
    let digest = [0x99u8; 32];
    let rcpt_msg = ReceiptRoster::receipt_message(toprf, q, &name_key, &pk, &digest);
    let mut cert = RECEIPT_CERT_MAGIC.to_vec();
    cert.extend_from_slice(&q.to_le_bytes());
    cert.extend_from_slice(&digest);
    for (_, seat_sk) in &seats {
        cert.extend_from_slice(&ml_dsa_sign_deterministic(seat_sk, &rcpt_msg, RECEIPT_SIGN_CONTEXT).unwrap());
    }
    let payload = NotarylessJudge::encode_global_handle_parts(&pk, &sig, &cert);
    (roster, Action::Register(reg, payload, true), stmt)
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let (children_only, name_of, base) = match args.as_slice() {
        [flag, dir] if flag == "--children" => (true, None, dir.as_str()),
        [flag, dir] if flag == "--name" => (false, Some(clock::Profile::Direct), dir.as_str()),
        [flag, dir] if flag == "--name-wide" => (false, Some(clock::Profile::DirectWide), dir.as_str()),
        [dir] => (false, None, dir.as_str()),
        _ => panic!("usage: record_directory [--children|--name|--name-wide] ARTIFACTS"),
    };
    let at = Path::new(base);
    let verifier = at.join("sem_vm/verifier");
    let cred_desc = descriptor(&verifier, "credential").unwrap();
    let cred_shape = cred_desc.digest();
    let toprf = [42u8; 50];
    let home = [7u8; 50];
    let lease = LeasePolicy { treasury: [55; 4], price: 1_000, max_term: 500, grace_slots: 10 };
    let here = Binding { instance: [1, 2, 3, 4], tx: [5, 6, 7, 8], nonce: 8, slot: 17, account: [9, 10, 11, 12] };
    let (roster, reg_action, reg_stmt) = make_global_register(&home, &toprf, here.slot, name_of.map_or(10, |p| p.signatures() as u8 - 1));
    let dir_auth = dir_authority(&toprf, &home, lease, &roster);
    let authority = authority_root(dir_auth, cred_shape);

    let payer_key = [13, 14, 15, 16];
    let pay_salt_seed = [17, 18, 19, 20];

    // Shared issuer & gate standing setup
    let mut issuer = Issuer::new([3; 32], 7, 40).unwrap();
    let policy = CredentialPolicy {
        venue: [90; 32],
        issuer: issuer.key(),
        schema_id: 7,
        must_show: 6,
        shown: [0, 756, 1, 0, 0, 0],
        range: (18, 150),
        association: None,
        profile: BinZkProfile::Everyday80,
    };
    let blind = [130, 31, 123];
    let idx = issuer.enroll([34, 756, 1, 0, 999, 1024], vc_hold(&blind)).unwrap();
    let cred = issuer.credential(idx, blind).unwrap().unwrap();
    let door_ctx = door(&policy.venue);
    let revoked = TagSet::default();
    let standing = GateStanding::from_policy(
        &policy,
        door_ctx.cap.cap_id(),
        cred.attestation.cred_root,
        no_grants(),
        revoked.root(),
        cred.attestation.issuer_epoch,
    );
    let doors_tags = TagSet::default();
    let doors = Doors { standing: standing.commitment(), history: ZERO, tags: doors_tags.root() };

    // Shared directory setup
    let mut dir = Directory::genesis(toprf, 16);
    dir.step(&Clock, &Action::AdvanceClock(here.slot)).unwrap();
    let meta0 = DirectoryMeta::of_directory(&dir, 0, ZERO, ZERO);
    let judge = NotarylessJudge::with_lease_and_roster(home, lease, roster.clone());
    let here_paid = Binding {
        tx: lease_paid_tx(&reg_stmt, lease, payer_key, here.account, pay_salt_seed),
        ..here
    };

    if let Some(profile) = name_of {
        let edit_desc = descriptor(&verifier, "directory_edit_child").unwrap();
        let pins = Pins { authority, edit: edit_desc.digest(), gate: [5; 4], studio: [6; 4] };
        let frame = Frame {
            directory: Frame::directory_leaf(&dir, meta0.commitment()),
            studio: [8; 4],
            doors: doors.commitment(),
            config: pins.config(),
        };
        let replay = Replay::new(&dir, &judge, &reg_action).unwrap();
        let mut dir1 = dir.clone();
        dir1.step(&judge, &reg_action).unwrap();
        let wit = EditWitness::from_action(&dir, &dir1, &reg_action, home, lease, roster, payer_key, pay_salt_seed).unwrap();
        let edit_digest: [u64; 4] = replay.opening().unwrap().1[16..20].try_into().unwrap();
        let meta1 = DirectoryMeta::of_directory(&dir1, 0, ZERO, panzk_zkvm::solana_squared::step::h(ZERO, edit_digest));
        let cand = Candidate::directory(pins, here_paid, frame, [meta0.commitment(), meta1.commitment()], &replay).unwrap();
        let (pre, post, arena) = build_edit_child_arena(
            pins, dir_auth, cred_shape, here_paid, frame, cand.after(), &meta0, &meta1, &replay, &wit,
        )
        .unwrap();
        let work = cand.edit_work([[1; 4]; 6], &edit_desc, pre, post, arena).unwrap().direct().unwrap();
        let shape = profile.shape_names()[1];
        println!("{shape}: {:?} of {:?}", work.counts(profile).unwrap(), clock::name_room(profile.signatures()));
        write(&verifier.join(shape), work.record(profile, [51; 32]).unwrap());
        return;
    }

    if children_only {
        let pins = Pins { authority, edit: [4; 4], gate: [5; 4], studio: [6; 4] };
        let frame = Frame {
            directory: Frame::directory_leaf(&dir, meta0.commitment()),
            studio: [8; 4],
            doors: doors.commitment(),
            config: pins.config(),
        };

        // 1. Record `credential_gate_child`
        let scope = scope_id(&policy.venue, b"poll", 1);
        let subject = [33u8; 32];
        let (st, hiding_streams) = standing.prove_hiding(&policy, &cred, &scope, &subject, None, [23; 32]).unwrap();
        let (_, tag_path) = doors_tags.insert(words32(&st.scope), words32(&st.scope_tag)).unwrap();
        let (cand_door, _) = Candidate::door(pins, here, frame, doors, &st, words32(&subject), Some(&tag_path)).unwrap();
        let (_, rev_path) = revoked.path_of(words32(&st.scope_tag));
        let gate_child = standing
            .prove_child(pins, dir_auth, &cred_desc, here, frame, cand_door.after(), doors, true, &st, words32(&subject), &rev_path, &hiding_streams, [29; 32])
            .unwrap();
        write(&verifier.join("credential_gate_child"), gate_child);

        // 2. Record `directory_edit_child` (worst-case t = N = 10 DRGCER04 paid GlobalHandle register)
        let replay = Replay::new(&dir, &judge, &reg_action).unwrap();
        let mut dir1 = dir.clone();
        dir1.step(&judge, &reg_action).unwrap();
        let edit_wit = EditWitness::from_action(&dir, &dir1, &reg_action, home, lease, roster, payer_key, pay_salt_seed).unwrap();
        let edit_digest: [u64; 4] = replay.opening().unwrap().1[16..20].try_into().unwrap();
        let meta1 = DirectoryMeta::of_directory(&dir1, 0, ZERO, panzk_zkvm::solana_squared::step::h(ZERO, edit_digest));
        let cand_edit = Candidate::directory(pins, here_paid, frame, [meta0.commitment(), meta1.commitment()], &replay).unwrap();
        let exec = execute_edit_child(
            pins, dir_auth, cred_shape, here_paid, frame, cand_edit.after(), &meta0, &meta1, &replay, &edit_wit,
        )
        .unwrap();
        let counts = panzk_zkvm::sem_vm::SemTileCounts::of(&exec);
        let room = edit_child_room();
        if !counts.fits(&room) {
            panic!("directory_edit_child t=N=10 counts={counts:?} exceed room={room:?}");
        }
        let edit_child = prove_edit_child(
            pins, dir_auth, cred_shape, here_paid, frame, cand_edit.after(), &meta0, &meta1, &replay, &edit_wit, [31; 32],
        )
        .unwrap();
        write(&verifier.join("directory_edit_child"), edit_child);
        return;
    }

    // All 6 outer bound-key verifier shapes
    let edit_desc = descriptor(&verifier, "directory_edit_child").unwrap();
    let gate_desc = descriptor(&verifier, "credential_gate_child").unwrap();
    let move_desc = descriptor(&verifier, "move").unwrap();
    let drawings = ["agate", "bloom", "weave"].map(|name| descriptor(&verifier, name).unwrap());
    let keys = StudioKeys([drawings[0].digest(), drawings[1].digest(), drawings[2].digest(), move_desc.digest()]);
    let pins = Pins { authority, edit: edit_desc.digest(), gate: gate_desc.digest(), studio: keys.pin() };

    // Studio state & mint/move witnesses
    let account = oblivious_naming::kept::studio(&wide(&here.instance)[..32].try_into().unwrap());
    let profile = BinZkProfile::Everyday80;
    let sk = [29; 32];
    let pk = pool5_pk_prf(&sk);
    let wallet = Wallet::from_seed(&[42; 32], &pk);
    let to = wallet.address(&wallet.index(&[43; 8]));
    let mut studio = Book::new(CollectionKey::new(STUDIO));
    let secret = Secret { seed: [3, 4, 5, 6], settings: 91 };
    let mint = studio.mint(&account, 0, &secret, false, &to, profile, &[7; 32], [8; 32]).unwrap();
    let studio_before_words = dsig_field::keccak::digest50_to_words(&studio.state().commitment());
    let frame = Frame {
        directory: Frame::directory_leaf(&dir, meta0.commitment()),
        studio: studio_before_words[..4].try_into().unwrap(),
        doors: doors.commitment(),
        config: pins.config(),
    };

    // 1. `directory_seal`
    let r_seal = Replay::new(&dir, &Clock, &Action::SealBatch(here.slot)).unwrap();
    let seal = Candidate::directory(pins, here, frame, [meta0.commitment(); 2], &r_seal).unwrap();
    write(&verifier.join("directory_seal"), seal.prove(None, [7; 32]).unwrap());

    // 2. `directory_edit`
    let replay = Replay::new(&dir, &judge, &reg_action).unwrap();
    let mut dir1 = dir.clone();
    dir1.step(&judge, &reg_action).unwrap();
    let edit_wit = EditWitness::from_action(&dir, &dir1, &reg_action, home, lease, roster, payer_key, pay_salt_seed).unwrap();
    let edit_digest: [u64; 4] = replay.opening().unwrap().1[16..20].try_into().unwrap();
    let meta1 = DirectoryMeta::of_directory(&dir1, 0, ZERO, panzk_zkvm::solana_squared::step::h(ZERO, edit_digest));
    let mut cand_edit = Candidate::directory(pins, here_paid, frame, [meta0.commitment(), meta1.commitment()], &replay).unwrap();
    let edit_child = prove_edit_child(
        pins, dir_auth, cred_shape, here_paid, frame, cand_edit.after(), &meta0, &meta1, &replay, &edit_wit, [31; 32],
    )
    .unwrap();
    cand_edit.check_edit_child(&edit_desc, &edit_child).unwrap();
    write(&verifier.join("directory_edit"), cand_edit.prove(Some((&edit_desc, &edit_child)), [32; 32]).unwrap());

    // 3. `credential_scoped`
    let scope = scope_id(&policy.venue, b"poll", 1);
    let subject = [33u8; 32];
    let (st_scoped, hiding_scoped) = standing.prove_hiding(&policy, &cred, &scope, &subject, None, [23; 32]).unwrap();
    let (_, tag_path) = doors_tags.insert(words32(&st_scoped.scope), words32(&st_scoped.scope_tag)).unwrap();
    let (cand_scoped, _) = Candidate::door(pins, here, frame, doors, &st_scoped, words32(&subject), Some(&tag_path)).unwrap();
    let (_, rev_path_s) = revoked.path_of(words32(&st_scoped.scope_tag));
    let gate_child_s = standing
        .prove_child(pins, dir_auth, &cred_desc, here, frame, cand_scoped.after(), doors, true, &st_scoped, words32(&subject), &rev_path_s, &hiding_scoped, [33; 32])
        .unwrap();
    write(&verifier.join("credential_scoped"), cand_scoped.prove(Some((&gate_desc, &gate_child_s)), [34; 32]).unwrap());

    // 4. `credential_trade`
    let (st_trade, hiding_trade) = standing.prove_hiding(&policy, &cred, &[0; 32], &subject, Some([9; 32]), [24; 32]).unwrap();
    let (cand_trade, _) = Candidate::door(pins, here, frame, doors, &st_trade, words32(&subject), None).unwrap();
    let (_, rev_path_t) = revoked.path_of(words32(&st_trade.scope_tag));
    let gate_child_t = standing
        .prove_child(pins, dir_auth, &cred_desc, here, frame, cand_trade.after(), doors, false, &st_trade, words32(&subject), &rev_path_t, &hiding_trade, [35; 32])
        .unwrap();
    write(&verifier.join("credential_trade"), cand_trade.prove(Some((&gate_desc, &gate_child_t)), [36; 32]).unwrap());

    // Register one padded parent for the three private Studio drawings.
    let CollectionMove::Mint(m) = &mint.action else { unreachable!() };
    let path = at.join("rvlift_art/gen_art_agate");
    let key = std::fs::read(path.join("guest.words.slbc")).unwrap();
    let order = std::fs::read(path.join("guest.words.slrn")).unwrap();
    let source = piece_program(m.piece.kind).unwrap();
    let pin = WordGuest::registration(source, &key, &order);
    let guest = WordGuest::load(source, &key, &order, &pin).unwrap();
    let word = guest.mint(&mint.key, &account, &m.piece, &secret, [29;32]).unwrap();
    let streams = mint_streams(&guest, &mint.key, &account, &m.piece, &word).unwrap();
    let candidate = Candidate::studio(pins, keys, here, frame, &mint, profile).unwrap();
    write(&verifier.join("studio_mint_bound"), candidate.prove_studio(&drawings[0], &streams, [41;32]).unwrap());

    // 5. `studio_move_bound`
    studio.take(&account, &[0; 50], &mint, profile).unwrap();
    let studio_after_words = dsig_field::keccak::digest50_to_words(&studio.state().commitment());
    let frame_after_mint = Frame { studio: studio_after_words[..4].try_into().unwrap(), ..frame };
    let held = studio.envelopes[0].open(&wallet, &pk, &studio.records[0]).unwrap();
    let moved = studio.transfer(&account, &[0; 50], 0, &held, &sk, &to, profile, &[9; 32], [10; 32]).unwrap();
    let move_guest = WordGuest::delivery().unwrap();
    let CollectionMove::Transfer(t) = &moved.action else { unreachable!() };
    let move_streams = handover_streams(
        &move_guest,
        &move_guest.handover(&moved.key, &account, &t.piece, &held, &sk, &to, &[9; 32], [37; 32]).unwrap(),
    )
    .unwrap();
    let handover = Candidate::studio(pins, keys, here, frame_after_mint, &moved, profile).unwrap();
    write(&verifier.join("studio_move_bound"), handover.prove_studio(&move_desc, &move_streams, [42; 32]).unwrap());
}
