//! A channel key delegated by one passkey tap, through the real broker: pinned credential and
//! ceilings, channel-scoped direct assertions AND zero-knowledge `panzk-passkey` `DRGDEL02`
//! bundles binding `(channel_id, deposit_cap, expiry_epoch)`, unlinkable per-channel
//! `key_commitment`s, epochs that only move forward, durable restart, and the Unix socket.

use keygate_broker::client::Client;
use keygate_broker::solana_policy::passkey::testing::SoftPasskey;
use keygate_broker::solana_policy::{
    ChannelDelegationScope, ChannelError, ChannelPolicy, ChannelStateUpdate, PasskeyCeilings,
    PasskeyError, PasskeyProof, SignedChannelPolicy,
};
use keygate_broker::{Broker, BrokerOptions, Caller, ChannelVaultError, Listeners, PasskeyEnrollment};
use keygate_core::config::Config;
use keygate_core::proto::{Code, Request, Response};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use tempfile::TempDir;

const AGENT: u32 = 4242;
const CHANNEL: [u8; 32] = [0xC4; 32];
const CHANNEL_2: [u8; 32] = [0xD5; 32];
const KEY_ID: [u8; 32] = [0x1D; 32];
const KEY_ID_2: [u8; 32] = [0x2E; 32];
const EXPIRY_EPOCH: u64 = 10;
const CEIL: PasskeyCeilings = PasskeyCeilings {
    deposit_cap: 1_000_000,
    max_fee_per_prompt: 100,
    max_window_secs: 3_600,
    window_fee_cap: 500,
};

fn config() -> Config {
    Config::parse(
        r#"
[broker]
deployment = "development"

[services.solana-rpc]
origin = "http://127.0.0.1:8899"
methods = ["POST"]
buffered_paths = ["/"]
"#,
    )
    .unwrap()
}

fn init() -> (TempDir, PathBuf) {
    let dir = TempDir::new().unwrap();
    std::fs::set_permissions(dir.path(), std::fs::Permissions::from_mode(0o700)).unwrap();
    let state = dir.path().join("state");
    Broker::init_state(&state).unwrap();
    (dir, state)
}

fn open(state: &Path) -> Broker {
    Broker::open(state, config(), BrokerOptions::default()).unwrap()
}

fn operator() -> Caller {
    Caller { uid: Some(0) }
}

fn enrollment_scoped(
    broker: &Broker,
    pk: &SoftPasskey,
    channel_id: [u8; 32],
    key_id: [u8; 32],
    epoch: u64,
    expiry_epoch: u64,
    deposit_cap: u64,
    agent_uid: u32,
) -> PasskeyEnrollment {
    let pin = pk.pin(CEIL);
    let pk_chan = broker.channel_public_key(&key_id).unwrap();
    let scope = ChannelDelegationScope {
        channel_id,
        spend_cap: deposit_cap,
        expiry_epoch,
    };
    PasskeyEnrollment {
        passkey_id: pin.id(),
        channel_id,
        key_id,
        agent_uid,
        epoch,
        expiry_epoch,
        deposit_cap,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        proof: PasskeyProof::DirectAssertion(pk.delegate(&pk_chan, epoch, &scope)),
    }
}

fn enrollment(broker: &Broker, pk: &SoftPasskey, epoch: u64, agent_uid: u32) -> PasskeyEnrollment {
    enrollment_scoped(broker, pk, CHANNEL, KEY_ID, epoch, EXPIRY_EPOCH, 800_000, agent_uid)
}

fn enrollment_zk(
    broker: &Broker,
    pk: &SoftPasskey,
    channel_id: [u8; 32],
    key_id: [u8; 32],
    epoch: u64,
    expiry_epoch: u64,
    deposit_cap: u64,
    agent_uid: u32,
    salt: [u8; 32],
) -> (PasskeyEnrollment, [u8; 32]) {
    let pin = pk.pin(CEIL);
    let pk_chan = broker.channel_public_key(&key_id).unwrap();
    let scope = ChannelDelegationScope {
        channel_id,
        spend_cap: deposit_cap,
        expiry_epoch,
    };
    let (bundle, commitment_blind) = pk.delegate_zk(&pk_chan, epoch, &scope, &salt);
    let key_commitment = bundle.key_commitment;
    let enrollment = PasskeyEnrollment {
        passkey_id: pin.id(),
        channel_id,
        key_id,
        agent_uid,
        epoch,
        expiry_epoch,
        deposit_cap,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        proof: PasskeyProof::ZkBundle {
            bundle_bytes: bundle.to_bytes(),
            commitment_blind,
        },
    };
    (enrollment, key_commitment)
}

fn update_for(channel_id: [u8; 32], seq: u64, cum_fee: u64, delta_fee: u64) -> ChannelStateUpdate {
    ChannelStateUpdate {
        channel_id,
        seq,
        cum_fee,
        delta_fee,
        settled_mmr_root: [seq as u8; 32],
        receipt_leaf: [0xEE; 32],
        settled_freivalds_ok: true,
    }
}

fn update(seq: u64, cum_fee: u64, delta_fee: u64) -> ChannelStateUpdate {
    update_for(CHANNEL, seq, cum_fee, delta_fee)
}

#[test]
fn one_tap_enrolls_a_durable_channel_key_that_signs_within_the_pinned_limits() {
    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    let id = broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    assert_eq!(id, pk.pin(CEIL).id());
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    let looser = PasskeyCeilings { deposit_cap: CEIL.deposit_cap + 1, ..CEIL };
    assert!(matches!(
        broker.pin_channel_passkey(pk.pin(looser), operator()),
        Err(ChannelVaultError::PasskeyAlreadyPinned)
    ));

    let pk_chan = broker.channel_public_key(&KEY_ID).unwrap();
    broker.enroll_passkey_channel(enrollment(&broker, &pk, 1, AGENT), operator()).unwrap();
    let status = broker.channel_status(&CHANNEL).unwrap();
    assert_eq!(status.policy.broker_pubkey, pk_chan);
    assert_eq!(status.policy.policy_version, 1);
    assert_eq!(status.policy.deposit_cap, 800_000);

    let agent = Caller { uid: Some(AGENT) };
    let signed = broker.sign_channel_state(agent, &update(1, 40, 40).to_dcbor_bytes()).unwrap();
    assert_eq!(signed.signer_pubkey, pk_chan);
    assert!(signed.verify());
    signature::UnparsedPublicKey::new(&signature::ED25519, &pk_chan)
        .verify(&signed.message, &signed.signature)
        .unwrap();
    assert!(matches!(
        broker.sign_channel_state(agent, &update(2, 40 + 101, 101).to_dcbor_bytes()),
        Err(ChannelVaultError::Channel(ChannelError::PerPromptFeeExceeded { .. }))
    ));

    // Restart preserves the pin, channel, and ledger; a later epoch with its own bound deposit_cap moves the policy.
    drop(broker);
    let broker = open(&state);
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_cum_fee, 40);
    let e2 = enrollment_scoped(&broker, &pk, CHANNEL, KEY_ID, 2, EXPIRY_EPOCH, 900_000, AGENT);
    broker.enroll_passkey_channel(e2, operator()).unwrap();
    let status = broker.channel_status(&CHANNEL).unwrap();
    assert_eq!(
        (status.policy.policy_version, status.policy.deposit_cap, status.last_cum_fee),
        (2, 900_000, 40)
    );
    broker.sign_channel_state(agent, &update(2, 80, 40).to_dcbor_bytes()).unwrap();
}

#[test]
fn enrollment_binds_channel_cap_and_expiry_preventing_unlimited_channel_minting() {
    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    assert!(matches!(
        broker.enroll_passkey_channel(enrollment(&broker, &pk, 1, AGENT), operator()),
        Err(ChannelVaultError::UnknownPasskey)
    ));
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();

    // 1. Replaying an assertion for CHANNEL to mint CHANNEL_2 (same key_id, same epoch) MUST FAIL!
    let mut replay_other_channel = enrollment(&broker, &pk, 1, AGENT);
    replay_other_channel.channel_id = CHANNEL_2;
    assert!(matches!(
        broker.enroll_passkey_channel(replay_other_channel, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));

    // 2. Inflating deposit_cap or changing expiry_epoch on an existing assertion MUST FAIL!
    let mut inflated_cap = enrollment(&broker, &pk, 1, AGENT);
    inflated_cap.deposit_cap = 900_000;
    assert!(matches!(
        broker.enroll_passkey_channel(inflated_cap, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));
    let mut extended_expiry = enrollment(&broker, &pk, 1, AGENT);
    extended_expiry.expiry_epoch = EXPIRY_EPOCH + 1;
    assert!(matches!(
        broker.enroll_passkey_channel(extended_expiry, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));

    // 3. Expired assertion (`epoch > expiry_epoch`) MUST FAIL!
    let expired = enrollment_scoped(&broker, &pk, CHANNEL, KEY_ID, 11, 10, 800_000, AGENT);
    assert!(matches!(
        broker.enroll_passkey_channel(expired, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::DelegationExpired {
            epoch: 11,
            expiry_epoch: 10,
        }))
    ));

    // 4. Assertion for another epoch or another channel key.
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    e.epoch = 2;
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    let scope = e.scope();
    e.proof = PasskeyProof::DirectAssertion(pk.delegate(&[0x99; 32], 1, &scope));
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    e.key_id = KEY_ID_2;
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));

    // 5. Different credential's tap.
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    let scope = e.scope();
    e.proof = PasskeyProof::DirectAssertion(
        SoftPasskey::generate().delegate(&broker.channel_public_key(&KEY_ID).unwrap(), 1, &scope),
    );
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::BadSignature))
    ));

    // 6. Limits above the pinned ceilings (even when signed into the assertion!).
    let over_deposit = enrollment_scoped(
        &broker,
        &pk,
        CHANNEL,
        KEY_ID,
        1,
        EXPIRY_EPOCH,
        CEIL.deposit_cap + 1,
        AGENT,
    );
    assert!(matches!(
        broker.enroll_passkey_channel(over_deposit, operator()),
        Err(ChannelVaultError::AboveCeiling("deposit_cap"))
    ));
    for field in ["max_fee_per_prompt", "window_secs", "window_fee_cap"] {
        let mut e = enrollment(&broker, &pk, 1, AGENT);
        match field {
            "max_fee_per_prompt" => e.max_fee_per_prompt += 1,
            "window_secs" => e.window_secs += 1,
            _ => e.window_fee_cap += 1,
        }
        assert!(matches!(
            broker.enroll_passkey_channel(e, operator()),
            Err(ChannelVaultError::AboveCeiling(f)) if f == field
        ));
    }
    assert!(matches!(broker.channel_status(&CHANNEL), Err(ChannelVaultError::UnknownChannel(_))));

    // 7. An accepted epoch cannot be replayed or lowered.
    broker.enroll_passkey_channel(enrollment(&broker, &pk, 5, AGENT), operator()).unwrap();
    for epoch in [5, 4] {
        assert!(matches!(
            broker.enroll_passkey_channel(enrollment(&broker, &pk, epoch, AGENT), operator()),
            Err(ChannelVaultError::Channel(ChannelError::StalePolicyVersion { .. }))
        ));
    }
}

#[test]
fn zk_panzk_passkey_drgdel02_enrolls_unlinkable_channels_and_rejects_replay() {
    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();

    let root_salt = [0x5Au8; 32];
    let (e1, commit_1) = enrollment_zk(
        &broker,
        &pk,
        CHANNEL,
        KEY_ID,
        1,
        EXPIRY_EPOCH,
        750_000,
        AGENT,
        root_salt,
    );
    let (e2, commit_2) = enrollment_zk(
        &broker,
        &pk,
        CHANNEL_2,
        KEY_ID_2,
        1,
        EXPIRY_EPOCH,
        500_000,
        AGENT,
        root_salt,
    );

    // Two channels delegated from the SAME hardware passkey share ZERO commitment bytes!
    assert_ne!(commit_1, commit_2);

    // Replay of CHANNEL's ZK bundle for CHANNEL_2 or inflated deposit_cap is refused!
    let mut cross_channel = e1.clone();
    cross_channel.channel_id = CHANNEL_2;
    assert!(matches!(
        broker.enroll_passkey_channel(cross_channel, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ScopeMismatch("channel_id")))
    ));
    let mut inflated = e1.clone();
    inflated.deposit_cap = 750_001;
    assert!(matches!(
        broker.enroll_passkey_channel(inflated, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ScopeMismatch("spend_cap")))
    ));

    // Wrong commitment_blind fails closed before accepting!
    let mut bad_blind = e1.clone();
    if let PasskeyProof::ZkBundle { ref mut commitment_blind, .. } = bad_blind.proof {
        commitment_blind[0] ^= 1;
    }
    assert!(matches!(
        broker.enroll_passkey_channel(bad_blind, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::KeyCommitmentMismatch))
    ));

    // Enroll BOTH channels cleanly via real ZK DRGDEL02 verification!
    broker.enroll_passkey_channel(e1.clone(), operator()).unwrap();
    broker.enroll_passkey_channel(e2, operator()).unwrap();

    let agent = Caller { uid: Some(AGENT) };
    let s1 = broker.sign_channel_state(agent, &update_for(CHANNEL, 1, 50, 50).to_dcbor_bytes()).unwrap();
    let s2 = broker.sign_channel_state(agent, &update_for(CHANNEL_2, 1, 60, 60).to_dcbor_bytes()).unwrap();
    assert!(s1.verify());
    assert!(s2.verify());
    assert_ne!(s1.signer_pubkey, s2.signer_pubkey);

    // Restart broker: consumed `key_commitment` set persists durably!
    drop(broker);
    let broker = open(&state);
    // Replaying `e1` fails on ReusedKeyCommitment (cannot reuse a consumed key_commitment!).
    assert!(matches!(
        broker.enroll_passkey_channel(e1, operator()),
        Err(ChannelVaultError::ReusedKeyCommitment)
    ));
}

#[test]
fn a_passkey_cannot_take_over_a_channel_another_owner_installed() {
    let (_dir, state) = init();
    let broker = open(&state);
    let owner = Ed25519KeyPair::from_seed_unchecked(&[0x31; 32]).unwrap();
    let policy = ChannelPolicy {
        channel_id: CHANNEL,
        key_id: KEY_ID,
        owner_pubkey: owner.public_key().as_ref().try_into().unwrap(),
        broker_pubkey: broker.channel_public_key(&KEY_ID).unwrap(),
        policy_version: 1,
        deposit_cap: 1_000,
        max_fee_per_prompt: 10,
        window_secs: 60,
        window_fee_cap: 100,
        agent_uid: AGENT,
    };
    broker
        .set_channel_policy(SignedChannelPolicy::sign(policy, &owner).unwrap(), operator())
        .unwrap();
    let pk = SoftPasskey::generate();
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    assert!(matches!(
        broker.enroll_passkey_channel(enrollment(&broker, &pk, 2, AGENT), operator()),
        Err(ChannelVaultError::Channel(ChannelError::PolicyIdentityMismatch))
    ));
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().policy.deposit_cap, 1_000);
}

#[tokio::test]
async fn pin_and_enroll_zk_drgdel02_over_the_socket_then_the_agent_signs() {
    let (_dir, state) = init();
    let me = std::fs::metadata(&state).unwrap().uid();
    let broker = open(&state);
    let listeners = Listeners::bind(&broker).await.unwrap();
    let socket = listeners.socket_path.clone();
    let _server = tokio::spawn(listeners.run(broker.clone()));
    let mut client = Client::connect(&socket).await.unwrap();

    let pk = SoftPasskey::generate();
    let pin = pk.pin(CEIL);
    let Response::ChannelPasskey { passkey_id } = client
        .call(&Request::ChannelPasskeyPin {
            credential_pubkey: pin.credential_pubkey.to_vec(),
            rp_id_hash: pin.rp_id_hash,
            origin: pin.origin.clone(),
            deposit_cap: CEIL.deposit_cap,
            max_fee_per_prompt: CEIL.max_fee_per_prompt,
            max_window_secs: CEIL.max_window_secs,
            window_fee_cap: CEIL.window_fee_cap,
        })
        .await
        .unwrap()
    else {
        panic!("pin")
    };
    assert_eq!(passkey_id, pin.id());

    let Response::ChannelKey { pubkey } = client
        .call(&Request::ChannelKey { key_id: KEY_ID })
        .await
        .unwrap()
    else {
        panic!("key")
    };

    // Enroll over the Unix socket with a REAL ~200 KB zero-knowledge DRGDEL02 bundle
    // (Client automatically issues `PresentOperator` to raise the frame limit!).
    let (e_zk, _) = enrollment_zk(&broker, &pk, CHANNEL, KEY_ID, 1, EXPIRY_EPOCH, 800_000, me, [0x44; 32]);
    let PasskeyProof::ZkBundle { bundle_bytes, commitment_blind } = e_zk.proof.clone() else {
        panic!("expected ZkBundle")
    };
    let make_req = |bytes: Vec<u8>, blind: [u8; 32]| Request::ChannelPasskeyEnroll {
        passkey_id: e_zk.passkey_id,
        channel_id: e_zk.channel_id,
        key_id: e_zk.key_id,
        agent_uid: e_zk.agent_uid,
        epoch: e_zk.epoch,
        expiry_epoch: e_zk.expiry_epoch,
        deposit_cap: e_zk.deposit_cap,
        max_fee_per_prompt: e_zk.max_fee_per_prompt,
        window_secs: e_zk.window_secs,
        window_fee_cap: e_zk.window_fee_cap,
        authenticator_data: Vec::new(),
        client_data_json: Vec::new(),
        signature: Vec::new(),
        zk_bundle: Some(bytes),
        commitment_blind: Some(blind),
    };

    // A tampered ZK bundle is a refusal, not a transport error.
    let mut forged_bytes = bundle_bytes.clone();
    let mid = forged_bytes.len() / 2;
    forged_bytes[mid] ^= 1;
    let Response::Error(refusal) = client
        .call(&make_req(forged_bytes, commitment_blind))
        .await
        .unwrap()
    else {
        panic!("expected refusal")
    };
    assert_eq!(refusal.code, Code::Denied);

    // Genuine ZK bundle enrolls cleanly over the Unix socket!
    assert!(matches!(
        client.call(&make_req(bundle_bytes, commitment_blind)).await.unwrap(),
        Response::Ok
    ));

    let next = update(1, 25, 25);
    let Response::ChannelSigned { signer_pubkey, message, signature: sig } =
        client.call(&Request::ChannelSign { action: next.to_dcbor_bytes() }).await.unwrap()
    else {
        panic!("signed")
    };
    assert_eq!(signer_pubkey, pubkey);
    signature::UnparsedPublicKey::new(&signature::ED25519, &pubkey)
        .verify(&message, &sig)
        .unwrap();
}

#[test]
fn anon_pool_enrollment_and_fs_belt_wal_crash_safe_retry_and_anti_rollback() {
    use keygate_broker::solana_policy::{
        derive_nullifier_key, pool_chan_nym, pool_id_leaf, pool_merkle_root, pool_nullifier,
        AnonPoolPolicy, PoolWitness, FAST_POOL_DEPTH, SINGLE_CHANNEL_POOL_TICKET_NONCE,
    };
    use keygate_broker::{AnonPoolEnrollment, BELT_LATCH_IDLE_BYTES, BELT_LATCH_LATCHED_BYTES};
    use ring::digest;
    use std::collections::BTreeMap;

    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    let (qx, qy) = pk.pubkey_xy();
    let nk = derive_nullifier_key(&[0x55; 32]);
    let id_leaf = pool_id_leaf(&qx, &qy, &nk);

    let depth = FAST_POOL_DEPTH;
    let sibs: Vec<[u8; 32]> = (0..depth)
        .map(|lvl| *blake3::hash(&[0x91, lvl as u8]).as_bytes())
        .collect();
    let dirs: Vec<bool> = (0..depth).map(|lvl| (lvl % 2) == 1).collect();
    let pool_root = pool_merkle_root(&id_leaf, &sibs, &dirs);
    let pw = PoolWitness {
        nk,
        merkle_sibs: sibs,
        merkle_dirs: dirs,
    };

    let policy = AnonPoolPolicy {
        pool_id: [0xA1; 32],
        valid_pool_roots: vec![pool_root],
        expected_depth: depth,
        rp_id_hash: digest::digest(
            &digest::SHA256,
            keygate_broker::solana_policy::passkey::testing::RP_ID.as_bytes(),
        )
        .as_ref()
        .try_into()
        .unwrap(),
        origin: keygate_broker::solana_policy::passkey::testing::ORIGIN.into(),
        ceilings: CEIL,
    };

    let pk_chan = broker.channel_public_key(&KEY_ID).unwrap();
    let scope = ChannelDelegationScope {
        channel_id: CHANNEL,
        spend_cap: 800_000,
        expiry_epoch: EXPIRY_EPOCH,
    };
    let ticket_nonce = SINGLE_CHANNEL_POOL_TICKET_NONCE;
    let bundle = pk.delegate_anon_pool_zk(
        &pk_chan,
        1,
        &scope,
        pool_root,
        ticket_nonce,
        &pw,
        [0x12; 32],
    );

    let enroll_req = AnonPoolEnrollment {
        policy: policy.clone(),
        channel_id: CHANNEL,
        key_id: KEY_ID,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        expected_ticket_nonce: ticket_nonce,
        bundle_bytes: bundle.to_bytes(),
    };
    let verified = broker
        .enroll_anon_pool_channel(enroll_req.clone(), operator())
        .expect("anonymous pool enrollment");
    assert_eq!(verified.chan_nym, pool_chan_nym(&nk, &CHANNEL));
    assert_eq!(verified.nullifier, pool_nullifier(&nk, &ticket_nonce));

    // Double-spending the exact same nullifier is rejected immediately!
    assert!(matches!(
        broker.enroll_anon_pool_channel(enroll_req.clone(), operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));

    // Negative test: attempting a SECOND enrollment from the SAME deposited leaf by altering
    // `ticket_nonce` to mint a fresh `(chan_nym, nullifier)` against the broker's pinned
    // `SINGLE_CHANNEL_POOL_TICKET_NONCE` MUST BE REJECTED!
    let pk_chan_2 = broker.channel_public_key(&KEY_ID_2).unwrap();
    let scope_2 = ChannelDelegationScope {
        channel_id: CHANNEL_2,
        spend_cap: 800_000,
        expiry_epoch: EXPIRY_EPOCH,
    };
    let altered_ticket = [0x99; 32];
    let second_bundle = pk.delegate_anon_pool_zk(
        &pk_chan_2,
        1,
        &scope_2,
        pool_root,
        altered_ticket,
        &pw,
        [0x13; 32],
    );
    let second_enroll = AnonPoolEnrollment {
        policy: policy.clone(),
        channel_id: CHANNEL_2,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        expected_ticket_nonce: ticket_nonce, // broker pins mandatory expected_ticket_nonce!
        bundle_bytes: second_bundle.to_bytes(),
    };
    assert!(matches!(
        broker.enroll_anon_pool_channel(second_enroll, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::TicketNonceMismatch))
    ));
    // And trying CHANNEL_2 with the pinned `ticket_nonce` produces the already-spent nullifier!
    let same_nonce_ch2 = pk.delegate_anon_pool_zk(
        &pk_chan_2,
        1,
        &scope_2,
        pool_root,
        ticket_nonce,
        &pw,
        [0x14; 32],
    );
    let same_nonce_enroll = AnonPoolEnrollment {
        policy: policy.clone(),
        channel_id: CHANNEL_2,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        expected_ticket_nonce: ticket_nonce,
        bundle_bytes: same_nonce_ch2.to_bytes(),
    };
    assert!(matches!(
        broker.enroll_anon_pool_channel(same_nonce_enroll, operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));

    // Verify initial FsBeltWal QSAGBLT1 state is exact 49 B idle!
    let (belt0, raw0) = broker.channel_belt_state(&CHANNEL).unwrap();
    assert!(!belt0.has_in_flight);
    assert_eq!(raw0.len(), BELT_LATCH_IDLE_BYTES);
    assert_eq!(&raw0[..8], b"QSAGBLT1");

    // Arm Phase 1 (`begin_channel_sign_latched`): produces exact 125 B latched QSAGBLT1 record!
    let agent = Caller { uid: Some(AGENT) };
    let u1 = update(1, 50, 50);
    // External monotone floor above seq=1 is rejected!
    assert!(matches!(
        broker.begin_channel_sign_latched(agent, &u1.to_dcbor_bytes(), Some(2)),
        Err(ChannelVaultError::MonotoneFloorViolation { got: 1, floor: 2 })
    ));

    let attempt1 = broker
        .begin_channel_sign_latched(agent, &u1.to_dcbor_bytes(), Some(1))
        .expect("arm QSAGBLT1 latch");
    assert!(!attempt1.was_idempotent_retry);
    assert_eq!(attempt1.qsagblt1_latched.len(), BELT_LATCH_LATCHED_BYTES);
    assert_eq!(&attempt1.qsagblt1_latched[..8], b"QSAGBLT1");
    assert!(attempt1.signed.verify());
    let ckpt_latched = attempt1.wal_checkpoint;

    // Simulate mid-crash restart BEFORE Phase 2 commit!
    drop(broker);
    let mut floors = BTreeMap::new();
    floors.insert(CHANNEL, ckpt_latched);
    let broker = Broker::open(
        &state,
        config(),
        BrokerOptions {
            channel_belt_floors: floors.clone(),
            ..BrokerOptions::default()
        },
    )
    .expect("reopen at latched checkpoint");

    // Spent nullifier persists across restart!
    assert!(matches!(
        broker.enroll_anon_pool_channel(enroll_req, operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));

    // Conflicting equivocating retry at seq=1 with different mmr_root MUST FAIL!
    let mut equiv = u1;
    equiv.settled_mmr_root[0] ^= 0xFF;
    assert!(matches!(
        broker.begin_channel_sign_latched(agent, &equiv.to_dcbor_bytes(), Some(1)),
        Err(ChannelVaultError::BeltLatchConflict { seq: 1 })
    ));

    // Idempotent retry of the EXACT same seq=1 update returns IDENTICAL retry_salt, aead_nonce, and signature!
    let retry1 = broker
        .begin_channel_sign_latched(agent, &u1.to_dcbor_bytes(), Some(1))
        .expect("idempotent retry after crash");
    assert!(retry1.was_idempotent_retry);
    assert_eq!(retry1.retry_salt, attempt1.retry_salt);
    assert_eq!(retry1.aead_nonce, attempt1.aead_nonce);
    assert_eq!(retry1.signed.signature, attempt1.signed.signature);
    assert_eq!(retry1.qsagblt1_latched, attempt1.qsagblt1_latched);

    // Phase 2 commit transitions QSAGBLT1 back to 49 B idle and advances checkpoint!
    let (idle_bytes, ckpt_committed) = broker
        .commit_channel_sign_latched(&CHANNEL, 1, &retry1.msg_digest)
        .expect("commit latch to idle");
    assert_eq!(idle_bytes.len(), BELT_LATCH_IDLE_BYTES);
    assert_eq!(&idle_bytes[..8], b"QSAGBLT1");
    assert!(ckpt_committed.generation > ckpt_latched.generation);

    // Snapshot-rollback test: save the current WAL + JSON, advance to seq=2, then restore the old
    // WAL bytes while keeping the higher external `LedgerCheckpoint` floor -> Broker::open MUST FAIL!
    let wal_path = state.join("channels").join(format!("{}.belt.wal", hex::encode(CHANNEL)));
    let json_path = state.join("channels").join(format!("{}.json", hex::encode(CHANNEL)));
    let old_wal = std::fs::read(&wal_path).unwrap();
    let old_json = std::fs::read(&json_path).unwrap();

    broker
        .sign_channel_state(agent, &update(2, 100, 50).to_dcbor_bytes())
        .expect("advance to seq 2");
    let ckpt_seq2 = broker.channel_belt_checkpoint(&CHANNEL).unwrap();
    assert!(ckpt_seq2.generation > ckpt_committed.generation);
    drop(broker);

    // Roll back disk files to seq 1 while external monotone anchor holds seq 2's checkpoint!
    std::fs::write(&wal_path, &old_wal).unwrap();
    std::fs::write(&json_path, &old_json).unwrap();
    let mut seq2_floors = BTreeMap::new();
    seq2_floors.insert(CHANNEL, ckpt_seq2);
    assert!(
        Broker::open(
            &state,
            config(),
            BrokerOptions {
                channel_belt_floors: seq2_floors,
                ..BrokerOptions::default()
            },
        )
        .is_err(),
        "disk rollback below FsBeltWal external LedgerCheckpoint floor MUST be rejected!"
    );

    // Crash-replay order test: if persisting the channel policy/WAL fails AFTER the nullifier
    // append (simulated by making `channels/` read-only), the nullifier is ALREADY durably written
    // first so restarting and replaying the bundle fails with `SpentNullifier` (zero replay window).
    let (_dir2, state2) = init();
    let broker2 = open(&state2);
    let pk_chan_c = broker2.channel_public_key(&KEY_ID).unwrap();
    let crash_ticket = [0xAA; 32];
    let crash_bundle = pk.delegate_anon_pool_zk(
        &pk_chan_c,
        1,
        &scope,
        pool_root,
        crash_ticket,
        &pw,
        [0x15; 32],
    );
    let crash_enroll = AnonPoolEnrollment {
        policy,
        channel_id: CHANNEL,
        key_id: KEY_ID,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        expected_ticket_nonce: crash_ticket,
        bundle_bytes: crash_bundle.to_bytes(),
    };
    let channels_dir = state2.join("channels");
    std::fs::set_permissions(&channels_dir, std::fs::Permissions::from_mode(0o500)).unwrap();
    let persist_err = broker2.enroll_anon_pool_channel(crash_enroll.clone(), operator());
    std::fs::set_permissions(&channels_dir, std::fs::Permissions::from_mode(0o700)).unwrap();
    assert!(
        matches!(persist_err, Err(ChannelVaultError::PersistFailed(_))),
        "expected PersistFailed when channels dir is read-only, got {persist_err:?}"
    );
    drop(broker2);
    let broker2 = open(&state2);
    assert!(matches!(
        broker2.enroll_anon_pool_channel(crash_enroll, operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));
}
