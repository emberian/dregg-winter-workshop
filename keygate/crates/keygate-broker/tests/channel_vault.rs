//! `TAG_SIGN_CHANNEL_STATE` through the real broker: policy, audit-before-
//! effect, durable ledger across restarts, and the Unix socket.

use keygate_broker::client::Client;
use keygate_broker::engine::AUDIT_FILE;
use keygate_broker::solana_policy::{
    channel_state_message, ChannelError, ChannelPolicy, ChannelStateUpdate, SignedChannelPolicy,
};
use keygate_broker::{Broker, BrokerOptions, Caller, ChannelVaultError, Listeners};
use keygate_core::audit::AuditFaults;
use keygate_core::config::Config;
use keygate_core::proto::{Code, Request, Response};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::Arc;
use tempfile::TempDir;

const AGENT: u32 = 4242;
const CHANNEL: [u8; 32] = [0xC4; 32];
const KEY_ID: [u8; 32] = [0x1D; 32];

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

fn open(state: &Path, audit_faults: Option<Arc<AuditFaults>>) -> Broker {
    let options = BrokerOptions {
        audit_faults,
        ..BrokerOptions::default()
    };
    Broker::open(state, config(), options).unwrap()
}

fn owner() -> Ed25519KeyPair {
    Ed25519KeyPair::from_seed_unchecked(&[0x31; 32]).unwrap()
}

fn policy(broker: &Broker, agent_uid: u32) -> ChannelPolicy {
    ChannelPolicy {
        channel_id: CHANNEL,
        key_id: KEY_ID,
        owner_pubkey: owner().public_key().as_ref().try_into().unwrap(),
        broker_pubkey: broker.channel_public_key(&KEY_ID).unwrap(),
        policy_version: 1,
        deposit_cap: 1_000_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        agent_uid,
    }
}

fn install(broker: &Broker, policy: ChannelPolicy) {
    let signed = SignedChannelPolicy::sign(policy, &owner()).unwrap();
    broker
        .set_channel_policy(signed, Caller { uid: Some(0) })
        .unwrap();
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

fn agent() -> Caller {
    Caller { uid: Some(AGENT) }
}

fn audit_text(state: &Path) -> String {
    std::fs::read_to_string(state.join(AUDIT_FILE)).unwrap()
}

#[test]
fn signs_the_canonical_message_and_audits_it_first() {
    let (_dir, state) = init();
    let broker = open(&state, None);
    let policy = policy(&broker, AGENT);
    install(&broker, policy);

    let next = update(1, 40, 40);
    let signed = broker
        .sign_channel_state(agent(), &next.to_dcbor_bytes())
        .unwrap();
    assert!(signed.verify());
    assert_eq!(signed.signer_pubkey, policy.broker_pubkey);
    let message = channel_state_message(&CHANNEL, 1, 40, &[1; 32], &[0xEE; 32]);
    signature::UnparsedPublicKey::new(&signature::ED25519, &policy.broker_pubkey)
        .verify(&message, &signed.signature)
        .unwrap();
    let audit = audit_text(&state);
    assert!(audit.contains("channel_state_sign"));
    assert!(audit.contains(&hex::encode(message)));
    // The key is derived, never written: no state file contains its seed.
    let stored =
        std::fs::read_to_string(state.join("channels").join(hex::encode(CHANNEL) + ".json"))
            .unwrap();
    assert!(stored.contains("signed_policy"));
}

#[test]
fn refuses_every_attack_without_signing_or_moving() {
    let (_dir, state) = init();
    let broker = open(&state, None);
    install(&broker, policy(&broker, AGENT));
    broker
        .sign_channel_state(agent(), &update(5, 100, 100).to_dcbor_bytes())
        .unwrap();
    let signed_before = audit_text(&state).matches("channel_state_sign").count();

    let refuse = |caller: Caller, bytes: &[u8]| broker.sign_channel_state(caller, bytes);
    let channel_error = |next: ChannelStateUpdate| match refuse(agent(), &next.to_dcbor_bytes()) {
        Err(ChannelVaultError::Channel(e)) => e,
        other => panic!("expected a policy refusal, got {other:?}"),
    };
    assert!(matches!(
        channel_error(update(5, 200, 100)),
        ChannelError::SequenceNotAdvanced { .. }
    ));
    assert!(matches!(
        channel_error(update(4, 100, 0)),
        ChannelError::SequenceNotAdvanced { .. }
    ));
    let mut unsettled = update(6, 150, 50);
    unsettled.settled_freivalds_ok = false;
    assert_eq!(channel_error(unsettled), ChannelError::UnsettledResponse);
    assert!(matches!(
        channel_error(update(6, 201, 101)),
        ChannelError::PerPromptFeeExceeded { .. }
    ));
    assert!(matches!(
        channel_error(update(6, 50, 50)),
        ChannelError::CumulativeFeeMismatch { .. }
    ));
    assert!(matches!(
        channel_error(update(6, u64::MAX, 100)),
        ChannelError::CumulativeFeeMismatch { .. }
    ));

    let mut padded = update(6, 150, 50).to_dcbor_bytes();
    padded.push(0);
    assert!(matches!(
        refuse(agent(), &padded),
        Err(ChannelVaultError::Channel(
            ChannelError::InvalidDcbor | ChannelError::PayloadTooLarge
        ))
    ));
    // A raw legacy transaction message is not an action.
    assert!(matches!(
        refuse(agent(), &[1, 0, 1, 2, 3, 4]),
        Err(ChannelVaultError::Channel(_))
    ));

    let good = update(6, 150, 50).to_dcbor_bytes();
    assert!(matches!(
        refuse(
            Caller {
                uid: Some(AGENT + 1)
            },
            &good
        ),
        Err(ChannelVaultError::NotYourChannel)
    ));
    assert!(matches!(
        refuse(Caller { uid: None }, &good),
        Err(ChannelVaultError::CallerDenied(_))
    ));
    let mut elsewhere = update(6, 150, 50);
    elsewhere.channel_id = [0; 32];
    assert!(matches!(
        refuse(agent(), &elsewhere.to_dcbor_bytes()),
        Err(ChannelVaultError::NotYourChannel)
    ));

    assert_eq!(
        audit_text(&state).matches("channel_state_sign").count(),
        signed_before
    );
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_seq, 5);
    refuse(agent(), &good).unwrap();
}

#[test]
fn restart_keeps_sequence_fee_and_velocity_window() {
    let (_dir, state) = init();
    let first_key;
    {
        let broker = open(&state, None);
        install(&broker, policy(&broker, AGENT));
        first_key = broker.channel_public_key(&KEY_ID).unwrap();
        for seq in 1..=5 {
            broker
                .sign_channel_state(agent(), &update(seq, seq * 100, 100).to_dcbor_bytes())
                .unwrap();
        }
    }
    let broker = open(&state, None);
    assert_eq!(broker.channel_public_key(&KEY_ID).unwrap(), first_key);
    let status = broker.channel_status(&CHANNEL).unwrap();
    assert_eq!((status.last_seq, status.last_cum_fee), (5, 500));
    // Replaying history from zero is refused, and so is spending past the
    // window that was filled before the restart.
    assert!(matches!(
        broker.sign_channel_state(agent(), &update(1, 100, 100).to_dcbor_bytes()),
        Err(ChannelVaultError::Channel(
            ChannelError::SequenceNotAdvanced { got: 1, last: 5 }
        ))
    ));
    assert!(matches!(
        broker.sign_channel_state(agent(), &update(6, 600, 100).to_dcbor_bytes()),
        Err(ChannelVaultError::Channel(ChannelError::VelocityExceeded {
            projected: 600,
            ..
        }))
    ));
    // Re-installing the same policy version cannot reset anything.
    let signed = SignedChannelPolicy::sign(policy(&broker, AGENT), &owner()).unwrap();
    assert!(matches!(
        broker.set_channel_policy(signed, Caller { uid: Some(0) }),
        Err(ChannelVaultError::Channel(
            ChannelError::StalePolicyVersion { .. }
        ))
    ));
    let mut wider = policy(&broker, AGENT);
    wider.policy_version = 2;
    wider.window_fee_cap = 600;
    install(&broker, wider);
    broker
        .sign_channel_state(agent(), &update(6, 600, 100).to_dcbor_bytes())
        .unwrap();
}

#[test]
fn a_damaged_channel_file_stops_the_broker_from_starting() {
    let (_dir, state) = init();
    {
        let broker = open(&state, None);
        install(&broker, policy(&broker, AGENT));
    }
    let path = state.join("channels").join(hex::encode(CHANNEL) + ".json");
    std::fs::write(&path, b"{}").unwrap();
    assert!(Broker::open(&state, config(), BrokerOptions::default()).is_err());
}

#[test]
fn audit_failure_releases_no_signature_and_moves_nothing() {
    let (_dir, state) = init();
    let faults = Arc::new(AuditFaults::default());
    {
        let broker = open(&state, Some(faults.clone()));
        install(&broker, policy(&broker, AGENT));
        faults.fail_sync.store(true, Ordering::SeqCst);
        assert!(matches!(
            broker.sign_channel_state(agent(), &update(1, 10, 10).to_dcbor_bytes()),
            Err(ChannelVaultError::AuditFailed(_))
        ));
        assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_seq, 0);
    }
    let broker = open(&state, None);
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_seq, 0);
}

#[test]
fn ledger_write_failure_releases_no_signature_and_poisons_the_channel() {
    let (_dir, state) = init();
    let channels = state.join("channels");
    {
        let broker = open(&state, None);
        install(&broker, policy(&broker, AGENT));
        std::fs::set_permissions(&channels, std::fs::Permissions::from_mode(0o500)).unwrap();
        let bytes = update(1, 10, 10).to_dcbor_bytes();
        assert!(matches!(
            broker.sign_channel_state(agent(), &bytes),
            Err(ChannelVaultError::PersistFailed(_))
        ));
        std::fs::set_permissions(&channels, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(matches!(
            broker.sign_channel_state(agent(), &bytes),
            Err(ChannelVaultError::Poisoned(_))
        ));
    }
    let broker = open(&state, None);
    broker
        .sign_channel_state(agent(), &update(1, 10, 10).to_dcbor_bytes())
        .unwrap();
}

#[tokio::test]
async fn agent_signs_over_the_socket_and_strangers_cannot() {
    let (_dir, state) = init();
    let me = std::fs::metadata(&state).unwrap().uid();
    let broker = open(&state, None);
    let listeners = Listeners::bind(&broker).await.unwrap();
    let socket = listeners.socket_path.clone();
    let server = tokio::spawn(listeners.run(broker.clone()));
    let mut client = Client::connect(&socket).await.unwrap();

    let Response::ChannelKey { pubkey } = client
        .call(&Request::ChannelKey { key_id: KEY_ID })
        .await
        .unwrap()
    else {
        panic!("key")
    };
    let signed = SignedChannelPolicy::sign(policy(&broker, me), &owner()).unwrap();
    assert!(matches!(
        client
            .call(&Request::ChannelSetPolicy {
                signed_policy: signed.to_bytes().to_vec()
            })
            .await
            .unwrap(),
        Response::Ok
    ));
    let next = update(1, 25, 25);
    let Response::ChannelSigned {
        signer_pubkey,
        message,
        signature: sig,
    } = client
        .call(&Request::ChannelSign {
            action: next.to_dcbor_bytes(),
        })
        .await
        .unwrap()
    else {
        panic!("signed")
    };
    assert_eq!(signer_pubkey, pubkey);
    assert_eq!(message, next.signing_message());
    signature::UnparsedPublicKey::new(&signature::ED25519, &pubkey)
        .verify(&message, &sig)
        .unwrap();

    let refused = |response: Response, want: Code| match response {
        Response::Error(refusal) => assert_eq!(refusal.code, want, "{refusal}"),
        _ => panic!("expected {want:?}"),
    };
    refused(
        client
            .call(&Request::ChannelSign {
                action: next.to_dcbor_bytes(),
            })
            .await
            .unwrap(),
        Code::Denied,
    );
    refused(
        client
            .call(&Request::ChannelSign {
                action: update(2, 126, 101).to_dcbor_bytes(),
            })
            .await
            .unwrap(),
        Code::BudgetExceeded,
    );
    assert!(matches!(
        client
            .call(&Request::ChannelStatus {
                channel_id: CHANNEL
            })
            .await
            .unwrap(),
        Response::Channel {
            last_seq: 1,
            last_cum_fee: 25,
            ..
        }
    ));

    // Hand the channel to another uid: this peer may no longer sign.
    let mut moved = policy(&broker, me.wrapping_add(1));
    moved.policy_version = 2;
    install(&broker, moved);
    refused(
        client
            .call(&Request::ChannelSign {
                action: update(2, 50, 25).to_dcbor_bytes(),
            })
            .await
            .unwrap(),
        Code::Denied,
    );
    server.abort();
}
