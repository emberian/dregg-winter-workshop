//! A channel key delegated by one passkey tap, through the real broker: pinned credential and
//! ceilings, the assertion over `(channel key, epoch)`, epochs that only move forward, a durable
//! restart, and the Unix socket.

use keygate_broker::client::Client;
use keygate_broker::solana_policy::passkey::testing::SoftPasskey;
use keygate_broker::solana_policy::{
    ChannelError, ChannelPolicy, ChannelStateUpdate, PasskeyCeilings, PasskeyError,
    SignedChannelPolicy,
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
const KEY_ID: [u8; 32] = [0x1D; 32];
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

fn enrollment(broker: &Broker, pk: &SoftPasskey, epoch: u64, agent_uid: u32) -> PasskeyEnrollment {
    let pin = pk.pin(CEIL);
    let pk_chan = broker.channel_public_key(&KEY_ID).unwrap();
    PasskeyEnrollment {
        passkey_id: pin.id(),
        channel_id: CHANNEL,
        key_id: KEY_ID,
        agent_uid,
        epoch,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        assertion: pk.delegate(&pk_chan, epoch),
    }
}

fn update(seq: u64, cum_fee: u64, delta_fee: u64) -> ChannelStateUpdate {
    ChannelStateUpdate {
        channel_id: CHANNEL,
        seq,
        cum_fee,
        delta_fee,
        settled_mmr_root: [seq as u8; 32],
        receipt_leaf: [0xEE; 32],
        settled_freivalds_ok: true,
    }
}

#[test]
fn one_tap_enrolls_a_durable_channel_key_that_signs_within_the_pinned_limits() {
    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    let id = broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    assert_eq!(id, pk.pin(CEIL).id());
    // Pinning the same terms again is idempotent; different terms under the same credential are not.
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

    // The agent gets Ed25519 signatures under pk_chan, the key the passkey delegated.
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

    // A restart keeps the pin, the channel and its ledger; a later epoch moves the policy only.
    drop(broker);
    let broker = open(&state);
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_cum_fee, 40);
    let mut e2 = enrollment(&broker, &pk, 2, AGENT);
    e2.deposit_cap = 900_000;
    broker.enroll_passkey_channel(e2, operator()).unwrap();
    let status = broker.channel_status(&CHANNEL).unwrap();
    assert_eq!((status.policy.policy_version, status.policy.deposit_cap, status.last_cum_fee), (2, 900_000, 40));
    broker.sign_channel_state(agent, &update(2, 80, 40).to_dcbor_bytes()).unwrap();
}

#[test]
fn enrollment_is_refused_unless_the_pinned_owner_delegated_this_key_at_this_epoch() {
    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    // Nothing pinned yet.
    assert!(matches!(
        broker.enroll_passkey_channel(enrollment(&broker, &pk, 1, AGENT), operator()),
        Err(ChannelVaultError::UnknownPasskey)
    ));
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();

    // Assertion for another epoch or another channel key.
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    e.epoch = 2;
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    e.assertion = pk.delegate(&[0x99; 32], 1);
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    e.key_id = [0x2E; 32];
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::ChallengeMismatch))
    ));

    // A different credential's tap.
    let mut e = enrollment(&broker, &pk, 1, AGENT);
    e.assertion = SoftPasskey::generate().delegate(&broker.channel_public_key(&KEY_ID).unwrap(), 1);
    assert!(matches!(
        broker.enroll_passkey_channel(e, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::BadSignature))
    ));

    // Limits above the pinned ceilings.
    for field in ["deposit_cap", "max_fee_per_prompt", "window_secs", "window_fee_cap"] {
        let mut e = enrollment(&broker, &pk, 1, AGENT);
        match field {
            "deposit_cap" => e.deposit_cap += CEIL.deposit_cap,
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

    // An accepted epoch cannot be replayed or lowered.
    broker.enroll_passkey_channel(enrollment(&broker, &pk, 5, AGENT), operator()).unwrap();
    for epoch in [5, 4] {
        assert!(matches!(
            broker.enroll_passkey_channel(enrollment(&broker, &pk, epoch, AGENT), operator()),
            Err(ChannelVaultError::Channel(ChannelError::StalePolicyVersion { .. }))
        ));
    }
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
    broker.set_channel_policy(SignedChannelPolicy::sign(policy, &owner).unwrap(), operator()).unwrap();
    let pk = SoftPasskey::generate();
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    assert!(matches!(
        broker.enroll_passkey_channel(enrollment(&broker, &pk, 2, AGENT), operator()),
        Err(ChannelVaultError::Channel(ChannelError::PolicyIdentityMismatch))
    ));
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().policy.deposit_cap, 1_000);
}

#[tokio::test]
async fn pin_and_enroll_over_the_socket_then_the_agent_signs() {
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

    let Response::ChannelKey { pubkey } = client.call(&Request::ChannelKey { key_id: KEY_ID }).await.unwrap() else {
        panic!("key")
    };
    let e = enrollment(&broker, &pk, 1, me);
    let enroll = |e: &PasskeyEnrollment| Request::ChannelPasskeyEnroll {
        passkey_id: e.passkey_id,
        channel_id: e.channel_id,
        key_id: e.key_id,
        agent_uid: e.agent_uid,
        epoch: e.epoch,
        deposit_cap: e.deposit_cap,
        max_fee_per_prompt: e.max_fee_per_prompt,
        window_secs: e.window_secs,
        window_fee_cap: e.window_fee_cap,
        authenticator_data: e.assertion.authenticator_data.clone(),
        client_data_json: e.assertion.client_data_json.clone(),
        signature: e.assertion.signature.clone(),
    };
    // A forged assertion is a refusal, not a transport error.
    let mut forged = e.clone();
    *forged.assertion.signature.last_mut().unwrap() ^= 1;
    let Response::Error(refusal) = client.call(&enroll(&forged)).await.unwrap() else { panic!("expected refusal") };
    assert_eq!(refusal.code, Code::Denied);
    assert!(matches!(client.call(&enroll(&e)).await.unwrap(), Response::Ok));

    let next = update(1, 25, 25);
    let Response::ChannelSigned { signer_pubkey, message, signature: sig } =
        client.call(&Request::ChannelSign { action: next.to_dcbor_bytes() }).await.unwrap()
    else {
        panic!("signed")
    };
    assert_eq!(signer_pubkey, pubkey);
    signature::UnparsedPublicKey::new(&signature::ED25519, &pubkey).verify(&message, &sig).unwrap();
}
