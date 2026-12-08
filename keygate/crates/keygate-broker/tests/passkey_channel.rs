//! A channel key delegated by one passkey tap, through the real broker: pinned credential and
//! ceilings, channel-scoped direct assertions AND zero-knowledge `panzk-passkey` `DRGDEL02`
//! bundles binding `(channel_id, deposit_cap, expiry_epoch)`, unlinkable per-channel
//! `key_commitment`s, epochs that only move forward, durable restart, and the Unix socket.
//! Every enrollment is a root custody action and carries the root's post-quantum leg.

use dregg_tab::TabTickVerifier;
use keygate_broker::client::Client;
use keygate_broker::solana_policy::passkey::testing::{SoftPasskey, SoftPqKey};
use keygate_broker::solana_policy::{
    ChannelDelegationScope, ChannelError, ChannelPolicy, PasskeyCeilings, PasskeyError,
    PasskeyProof, SignedChannelPolicy, TabTickRelease, NO_EXPIRY_EPOCH,
};
use keygate_broker::{Broker, BrokerOptions, Caller, ChannelVaultError, Listeners, PasskeyEnrollment};
use keygate_core::config::Config;
use keygate_core::proto::{Code, Request, Response};
use ring::signature::{Ed25519KeyPair, KeyPair};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use tempfile::TempDir;

const AGENT: u32 = 4242;
const CHANNEL: [u8; 32] = [0xC4; 32];
const CHANNEL_2: [u8; 32] = [0xD5; 32];
const ALLOWANCE: [u8; 32] = [0xA4; 32];
const CHAIN_ID: [u8; 32] = [0xB4; 32];
const KEY_ID: [u8; 32] = [0x1D; 32];
const KEY_ID_2: [u8; 32] = [0x2E; 32];
const MAX_TICKS: u32 = 2_000;
const UNIT_PRICE: u64 = 1;
/// A custody epoch far past the broker's clock.
const EXPIRY_EPOCH: u64 = 1 << 40;
const SETTLE: [u8; 32] = [0x5D; 32];
/// Seeds of the Ed25519 owners this broker's configuration lets install tab policies.
const OWNER_SEEDS: [[u8; 32]; 2] = [[0x31; 32], [0x88; 32]];
const CEIL: PasskeyCeilings = PasskeyCeilings {
    deposit_cap: 1_000_000,
    max_fee_per_prompt: 100,
    max_window_secs: 3_600,
    window_fee_cap: 500,
};

fn config() -> Config {
    config_with_roots(&[])
}

/// A configuration whose `channel_passkey_roots` lists the custody roots of `roots`.
fn config_with_roots(roots: &[&SoftPasskey]) -> Config {
    let roots: Vec<String> = roots
        .iter()
        .map(|pk| format!("\"{}\"", hex::encode(pk.pin(CEIL).id())))
        .collect();
    let owners: Vec<String> = OWNER_SEEDS
        .iter()
        .map(|seed| {
            let key = Ed25519KeyPair::from_seed_unchecked(seed).unwrap();
            format!("\"{}\"", hex::encode(key.public_key().as_ref()))
        })
        .collect();
    Config::parse(&format!(
        r#"
[broker]
deployment = "development"
channel_owner_pubkeys = [{}]
channel_passkey_roots = [{}]

[services.solana-rpc]
origin = "http://127.0.0.1:8899"
methods = ["POST"]
buffered_paths = ["/"]
"#,
        owners.join(", "),
        roots.join(", ")
    ))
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

/// A broker whose configuration names `pk`'s custody root.
fn open_for(state: &Path, pk: &SoftPasskey) -> Broker {
    Broker::open(state, config_with_roots(&[pk]), BrokerOptions::default()).unwrap()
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
        allowance_id: ALLOWANCE,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id,
        agent_uid,
        epoch,
        expiry_epoch,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        proof: PasskeyProof::DirectAssertion(pk.delegate(&pk_chan, epoch, &scope)),
        pq_signature: Some(pk.pq_authorize(&pk_chan, epoch, &scope)),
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
        allowance_id: ALLOWANCE,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id,
        agent_uid,
        epoch,
        expiry_epoch,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        proof: PasskeyProof::ZkBundle {
            bundle_bytes: bundle.to_bytes(),
            commitment_blind,
        },
        pq_signature: Some(pk.pq_authorize(&pk_chan, epoch, &scope)),
    };
    (enrollment, key_commitment)
}

fn update_for(tab_id: [u8; 32], tick: u32, delta_ticks: u32, cum_fee: u64, delta_fee: u64) -> TabTickRelease {
    TabTickRelease {
        tab_id,
        tick,
        delta_ticks,
        cum_fee,
        delta_fee,
        settled_freivalds_ok: true,
    }
}

fn update(tick: u32, delta_ticks: u32, cum_fee: u64, delta_fee: u64) -> TabTickRelease {
    update_for(CHANNEL, tick, delta_ticks, cum_fee, delta_fee)
}

#[test]
fn one_tap_enrolls_a_durable_channel_key_that_signs_within_the_pinned_limits() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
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
    let released = broker
        .release_tab_tick(agent, &update(40, 40, 40, 40).to_dcbor_bytes())
        .unwrap();
    assert!(released.verify());
    let mut verifier = TabTickVerifier::new(
        CHANNEL,
        ALLOWANCE,
        CHAIN_ID,
        status.policy.pay_root,
        MAX_TICKS,
        UNIT_PRICE,
        4_096,
    )
    .unwrap();
    assert_eq!(verifier.verify_wire_tick(&released.frame_wire).unwrap(), 40);
    assert!(matches!(
        broker.release_tab_tick(agent, &update(141, 101, 40 + 101, 101).to_dcbor_bytes()),
        Err(ChannelVaultError::Channel(ChannelError::PerPromptFeeExceeded { .. }))
    ));

    // Restart preserves the pin, tab, and ledger; a later epoch with its own bound deposit_cap moves the policy.
    drop(broker);
    let broker = open_for(&state, &pk);
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_cum_fee, 40);
    let e2 = enrollment_scoped(&broker, &pk, CHANNEL, KEY_ID, 2, EXPIRY_EPOCH, 900_000, AGENT);
    broker.enroll_passkey_channel(e2, operator()).unwrap();
    let status = broker.channel_status(&CHANNEL).unwrap();
    assert_eq!(
        (status.policy.policy_version, status.policy.deposit_cap, status.last_cum_fee),
        (2, 900_000, 40)
    );
    let r2 = broker
        .release_tab_tick(agent, &update(80, 40, 80, 40).to_dcbor_bytes())
        .unwrap();
    assert_eq!(verifier.verify_wire_tick(&r2.frame_wire).unwrap(), 40);
}

#[test]
fn root_enrollment_needs_the_enrolled_pq_leg_over_the_same_challenge() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate_with_pq(SoftPqKey::from_seed([0x61; 32]));
    let broker = open_for(&state, &pk);
    let id = broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();

    // Passkey only: refused with a typed error, and nothing is enrolled.
    let mut passkey_only = enrollment(&broker, &pk, 1, AGENT);
    passkey_only.pq_signature = None;
    assert!(matches!(
        broker.enroll_passkey_channel(passkey_only, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::PqLegMissing))
    ));
    assert!(broker.channel_status(&CHANNEL).is_err());

    // A PQ signature for another action (a different deposit_cap) does not pair with this tap.
    let pk_chan = broker.channel_public_key(&KEY_ID).unwrap();
    let mut mixed = enrollment(&broker, &pk, 1, AGENT);
    let other = ChannelDelegationScope { channel_id: CHANNEL, spend_cap: 900_000, expiry_epoch: EXPIRY_EPOCH };
    mixed.pq_signature = Some(pk.pq_authorize(&pk_chan, 1, &other));
    assert!(matches!(
        broker.enroll_passkey_channel(mixed, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::PqLegBadSignature))
    ));

    // A PQ key that was not enrolled with the root is refused.
    let stranger = SoftPqKey::from_seed([0x62; 32]);
    let mut wrong_key = enrollment(&broker, &pk, 1, AGENT);
    let challenge = keygate_broker::solana_policy::delegation_challenge(
        &pk_chan,
        1,
        &wrong_key.scope(),
    );
    wrong_key.pq_signature = Some(stranger.sign(&id, &challenge));
    assert!(matches!(
        broker.enroll_passkey_channel(wrong_key, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::PqLegBadSignature))
    ));
    assert!(broker.channel_status(&CHANNEL).is_err());

    // Both legs over the same challenge enroll, and the PQ key survives restart with the pin.
    drop(broker);
    let broker = open_for(&state, &pk);
    broker.enroll_passkey_channel(enrollment(&broker, &pk, 1, AGENT), operator()).unwrap();
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().policy.policy_version, 1);
}

#[test]
fn enrollment_binds_channel_cap_and_expiry_preventing_unlimited_channel_minting() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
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
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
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
    let r1 = broker
        .release_tab_tick(agent, &update_for(CHANNEL, 50, 50, 50, 50).to_dcbor_bytes())
        .unwrap();
    let r2 = broker
        .release_tab_tick(agent, &update_for(CHANNEL_2, 60, 60, 60, 60).to_dcbor_bytes())
        .unwrap();
    assert!(r1.verify());
    assert!(r2.verify());
    assert_ne!(r1.pay_root, r2.pay_root);

    // Restart broker: consumed `key_commitment` set persists durably!
    drop(broker);
    let broker = open_for(&state, &pk);
    // Replaying `e1` fails on ReusedKeyCommitment (cannot reuse a consumed key_commitment!).
    assert!(matches!(
        broker.enroll_passkey_channel(e1, operator()),
        Err(ChannelVaultError::ReusedKeyCommitment)
    ));
}

/// The delegation's `expiry_epoch` is a custody epoch on the broker's clock: one that has
/// already passed enrolls nothing, although both custody legs sign it.
#[test]
fn a_delegation_whose_expiry_epoch_has_passed_enrolls_nothing() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    let lapsed = enrollment_scoped(&broker, &pk, CHANNEL, KEY_ID, 1, 12, 800_000, AGENT);
    assert!(matches!(
        broker.enroll_passkey_channel(lapsed, operator()),
        Err(ChannelVaultError::Channel(ChannelError::PolicyExpired {
            expiry_epoch: 12,
            ..
        }))
    ));
    assert!(matches!(
        broker.channel_status(&CHANNEL),
        Err(ChannelVaultError::UnknownChannel(_))
    ));
    broker.enroll_passkey_channel(enrollment(&broker, &pk, 1, AGENT), operator()).unwrap();
    let installed = broker.channel_status(&CHANNEL).unwrap().policy;
    assert_eq!(installed.expiry_epoch, EXPIRY_EPOCH);
    assert_eq!(installed.settle_dom, SETTLE);
}

/// A tab enrolled under a custody root is replaced only through enrollment. The operator's
/// `set-policy` refuses its broker-derived owner key before it looks at the signature, so a
/// forged Ed25519 signature under that published key would change nothing.
#[test]
fn the_operator_surface_cannot_replace_a_custody_root_tab() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
    broker.pin_channel_passkey(pk.pin(CEIL), operator()).unwrap();
    broker.enroll_passkey_channel(enrollment(&broker, &pk, 1, AGENT), operator()).unwrap();
    let mut raised = broker.channel_status(&CHANNEL).unwrap().policy;
    raised.policy_version = 2;
    raised.agent_uid = AGENT + 1;
    let forged = SignedChannelPolicy {
        policy: raised,
        owner_signature: [0x5A; 64],
    };
    assert!(matches!(
        broker.set_channel_policy(forged, operator()),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    let after = broker.channel_status(&CHANNEL).unwrap().policy;
    assert_eq!((after.policy_version, after.agent_uid), (1, AGENT));
}

/// A custody root is configuration, like an Ed25519 owner. An operator who generates its own
/// P-256 and post-quantum keys holds both legs of that root, so nothing but the list stands
/// between the operator uid and owner authority: the pin is refused, and so is an enrollment
/// under a root a state directory carries but the configuration no longer names.
#[test]
fn an_operator_cannot_pin_a_custody_root_the_configuration_does_not_name() {
    let (_dir, state) = init();
    let owner = SoftPasskey::generate();
    let attacker = SoftPasskey::generate();

    let broker = open(&state);
    assert!(matches!(
        broker.pin_channel_passkey(attacker.pin(CEIL), operator()),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    drop(broker);

    let broker = open_for(&state, &owner);
    assert!(matches!(
        broker.pin_channel_passkey(attacker.pin(CEIL), operator()),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    assert!(matches!(
        broker.enroll_passkey_channel(enrollment(&broker, &attacker, 1, AGENT), operator()),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    assert!(broker.channel_status(&CHANNEL).is_err());
    let id = broker.pin_channel_passkey(owner.pin(CEIL), operator()).unwrap();
    assert_eq!(id, owner.pin(CEIL).id());
    drop(broker);

    // The configured root is pinned on disk; a configuration that drops it enrolls nothing.
    let broker = open(&state);
    assert!(matches!(
        broker.enroll_passkey_channel(enrollment(&broker, &owner, 1, AGENT), operator()),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    drop(broker);
    let broker = open_for(&state, &owner);
    broker.enroll_passkey_channel(enrollment(&broker, &owner, 1, AGENT), operator()).unwrap();
}

/// A pin whose credential key is not a point on P-256 is refused.
#[test]
fn a_pin_whose_credential_key_is_off_the_curve_is_refused() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate();
    let mut pin = pk.pin(CEIL);
    pin.credential_pubkey[64] ^= 1;
    let broker = Broker::open(
        &state,
        Config::parse(&format!(
            "[broker]\ndeployment = \"development\"\nchannel_passkey_roots = [\"{}\"]\n\n\
             [services.solana-rpc]\norigin = \"http://127.0.0.1:8899\"\nmethods = [\"POST\"]\n\
             buffered_paths = [\"/\"]\n",
            hex::encode(pin.id())
        ))
        .unwrap(),
        BrokerOptions::default(),
    )
    .unwrap();
    assert!(matches!(
        broker.pin_channel_passkey(pin, operator()),
        Err(ChannelVaultError::InvalidPasskeyPin(_))
    ));
}

#[test]
fn a_passkey_cannot_take_over_a_channel_another_owner_installed() {
    let (_dir, state) = init();
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
    let owner = Ed25519KeyPair::from_seed_unchecked(&[0x31; 32]).unwrap();
    let policy = ChannelPolicy {
        channel_id: CHANNEL,
        allowance_id: ALLOWANCE,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        pay_root: broker
            .tab_pay_root(&KEY_ID, &CHANNEL, &CHAIN_ID, &SETTLE, MAX_TICKS)
            .unwrap(),
        key_id: KEY_ID,
        owner_pubkey: owner.public_key().as_ref().try_into().unwrap(),
        broker_pubkey: broker.channel_public_key(&KEY_ID).unwrap(),
        policy_version: 1,
        expiry_epoch: NO_EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 1_000,
        max_fee_per_prompt: 10,
        window_secs: 60,
        window_fee_cap: 100,
        agent_uid: AGENT,
    };
    broker
        .set_channel_policy(SignedChannelPolicy::sign(policy, &owner).unwrap(), operator())
        .unwrap();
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
    let pk = SoftPasskey::generate();
    let broker = open_for(&state, &pk);
    let listeners = Listeners::bind(&broker).await.unwrap();
    let socket = listeners.socket_path.clone();
    let _server = tokio::spawn(listeners.run(broker.clone()));
    let mut client = Client::connect(&socket).await.unwrap();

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
            pq_pk_seed: pin.root_custody.pq_key.pk_seed,
            pq_pk_root: pin.root_custody.pq_key.pk_root,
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
        allowance_id: e_zk.allowance_id,
        chain_id: e_zk.chain_id,
        settle_dom: e_zk.settle_dom,
        key_id: e_zk.key_id,
        agent_uid: e_zk.agent_uid,
        epoch: e_zk.epoch,
        expiry_epoch: e_zk.expiry_epoch,
        max_ticks: e_zk.max_ticks,
        unit_price: e_zk.unit_price,
        deposit_cap: e_zk.deposit_cap,
        max_fee_per_prompt: e_zk.max_fee_per_prompt,
        window_secs: e_zk.window_secs,
        window_fee_cap: e_zk.window_fee_cap,
        authenticator_data: Vec::new(),
        client_data_json: Vec::new(),
        signature: Vec::new(),
        zk_bundle: Some(bytes),
        commitment_blind: Some(blind),
        pq_signature: e_zk.pq_signature.clone(),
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
    let _ = pubkey;

    let next = update(25, 25, 25, 25);
    let Response::TabTickReleased {
        tab_id,
        allowance_id,
        chain_id,
        pay_root,
        tick,
        max_ticks,
        unit_price,
        frame_wire,
    } = client
        .call(&Request::TabTickRelease {
            action: next.to_dcbor_bytes(),
        })
        .await
        .unwrap()
    else {
        panic!("released")
    };
    assert_eq!((tab_id, allowance_id, chain_id, tick, max_ticks, unit_price), (CHANNEL, ALLOWANCE, CHAIN_ID, 25, MAX_TICKS, UNIT_PRICE));
    let mut verifier =
        TabTickVerifier::new(CHANNEL, ALLOWANCE, CHAIN_ID, pay_root, MAX_TICKS, UNIT_PRICE, 4_096)
            .unwrap();
    assert_eq!(verifier.verify_wire_tick(&frame_wire).unwrap(), 25);
}

#[test]
fn anon_pool_enrollment_and_fs_belt_wal_crash_safe_retry_and_anti_rollback() {
    use keygate_broker::solana_policy::{
        derive_pool_nullifier_key, pool_chan_nym, pool_id_leaf, pool_merkle_root, pool_nullifier,
        redelegation_ticket_nonce, spend_ticket_nonce, AnonPoolPolicy, PoolWitness,
        FAST_POOL_DEPTH,
    };
    use keygate_broker::{AnonPoolEnrollment, BELT_LATCH_IDLE_BYTES, BELT_LATCH_LATCHED_BYTES};
    use ring::digest;
    use std::collections::BTreeMap;

    let (_dir, state) = init();
    let broker = open(&state);
    let pk = SoftPasskey::generate();
    let dep_pq_a = SoftPqKey::from_seed([0xA1; 32]);
    let dep_pq_b = SoftPqKey::from_seed([0xB2; 32]);
    let (qx, qy) = pk.pubkey_xy();
    let prf = [0x55; 32];
    let pool_id_a = [0xA1; 32];
    let pool_id_b = [0xB2; 32];
    let nk_a = derive_pool_nullifier_key(&prf, &pool_id_a);
    let nk_b = derive_pool_nullifier_key(&prf, &pool_id_b);
    let id_leaf_a = pool_id_leaf(&qx, &qy, &dep_pq_a.key_id(), &nk_a);
    let id_leaf_b = pool_id_leaf(&qx, &qy, &dep_pq_b.key_id(), &nk_b);
    assert_ne!(id_leaf_a, id_leaf_b);

    let depth = FAST_POOL_DEPTH;
    let sibs: Vec<[u8; 32]> = (0..depth)
        .map(|lvl| *blake3::hash(&[0x91, lvl as u8]).as_bytes())
        .collect();
    let dirs: Vec<bool> = (0..depth).map(|lvl| (lvl % 2) == 1).collect();
    let pool_root_a = pool_merkle_root(&id_leaf_a, &sibs, &dirs);
    let pool_root_b = pool_merkle_root(&id_leaf_b, &sibs, &dirs);
    let pw_a = PoolWitness {
        nk: nk_a,
        merkle_sibs: sibs.clone(),
        merkle_dirs: dirs.clone(),
    };
    let pw_b = PoolWitness {
        nk: nk_b,
        merkle_sibs: sibs,
        merkle_dirs: dirs,
    };

    let rp_hash: [u8; 32] = digest::digest(
        &digest::SHA256,
        keygate_broker::solana_policy::passkey::testing::RP_ID.as_bytes(),
    )
    .as_ref()
    .try_into()
    .unwrap();
    let policy_a = AnonPoolPolicy {
        pool_id: pool_id_a,
        valid_pool_roots: vec![pool_root_a],
        expected_depth: depth,
        rp_id_hash: rp_hash,
        origin: keygate_broker::solana_policy::passkey::testing::ORIGIN.into(),
        ceilings: CEIL,
    };
    let policy_b = AnonPoolPolicy {
        pool_id: pool_id_b,
        valid_pool_roots: vec![pool_root_b],
        expected_depth: depth,
        rp_id_hash: rp_hash,
        origin: keygate_broker::solana_policy::passkey::testing::ORIGIN.into(),
        ceilings: CEIL,
    };

    let pk_chan = broker.channel_public_key(&KEY_ID).unwrap();
    let scope = ChannelDelegationScope {
        channel_id: CHANNEL,
        spend_cap: 800_000,
        expiry_epoch: EXPIRY_EPOCH,
    };
    let spend_nonce_a = spend_ticket_nonce(&pool_id_a);
    let (bundle, pq_sig_a) = pk.delegate_anon_pool_zk(
        &pk_chan,
        1,
        &scope,
        pool_id_a,
        pool_root_a,
        spend_nonce_a,
        &dep_pq_a,
        &pw_a,
        [0x12; 32],
    );

    let enroll_req = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: CHANNEL,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: bundle.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(pq_sig_a),
    };
    // Enrolling against an unpinned pool MUST fail closed!
    assert!(matches!(
        broker.enroll_anon_pool_channel(enroll_req.clone(), operator()),
        Err(ChannelVaultError::UnknownAnonPool)
    ));

    // Pin Pool A and Pool B durably on the broker!
    assert_eq!(broker.pin_anon_pool(policy_a.clone(), operator()).unwrap(), pool_id_a);
    assert_eq!(broker.pin_anon_pool(policy_b.clone(), operator()).unwrap(), pool_id_b);

    // P-256-only anonymous-pool enrollment (missing PQ leg or mismatched PQ key) MUST fail closed
    // WITHOUT burning any nullifier!
    assert!(matches!(
        broker.enroll_anon_pool_channel(
            AnonPoolEnrollment {
                pq_signature: None,
                ..enroll_req.clone()
            },
            operator(),
        ),
        Err(ChannelVaultError::Passkey(PasskeyError::PqLegMissing))
    ));
    assert!(matches!(
        broker.enroll_anon_pool_channel(
            AnonPoolEnrollment {
                pq_key: Some(dep_pq_b.pk),
                ..enroll_req.clone()
            },
            operator(),
        ),
        Err(ChannelVaultError::Passkey(PasskeyError::PqLegBadSignature))
    ));
    assert_eq!(broker.nullifier_log_floor().count, 0);

    let verified = broker
        .enroll_anon_pool_channel(enroll_req.clone(), operator())
        .expect("anonymous pool enrollment");
    assert_eq!(verified.pool_id, pool_id_a);
    assert_eq!(verified.pq_key_id, dep_pq_a.key_id());
    assert_eq!(verified.chan_nym, pool_chan_nym(&nk_a, &CHANNEL));
    assert_eq!(verified.nullifier, pool_nullifier(&nk_a, &spend_nonce_a));
    let floor_after_1 = broker.nullifier_log_floor();
    assert_eq!(floor_after_1.count, 1);

    // Replaying the spend bundle against an existing channel is rejected immediately because
    // existing channels require a pool+channel+epoch redelegation nonce!
    assert!(matches!(
        broker.enroll_anon_pool_channel(enroll_req.clone(), operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::TicketNonceMismatch))
    ));

    // Negative test (B-P0-1): attempting a SECOND new channel from the SAME deposited leaf in Pool A
    // using a redelegation/altered ticket_nonce MUST BE REJECTED because the broker itself pins
    // `spend_ticket_nonce(&pool_id_a)` for new channels!
    let pk_chan_2 = broker.channel_public_key(&KEY_ID_2).unwrap();
    let scope_2 = ChannelDelegationScope {
        channel_id: CHANNEL_2,
        spend_cap: 800_000,
        expiry_epoch: EXPIRY_EPOCH,
    };
    let redel_nonce = redelegation_ticket_nonce(&pool_id_a, &CHANNEL_2, 1);
    let (second_bundle, second_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan_2,
        1,
        &scope_2,
        pool_id_a,
        pool_root_a,
        redel_nonce,
        &dep_pq_a,
        &pw_a,
        [0x13; 32],
    );
    let second_enroll = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: CHANNEL_2,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: second_bundle.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(second_pq_sig),
    };
    assert!(matches!(
        broker.enroll_anon_pool_channel(second_enroll, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::TicketNonceMismatch))
    ));
    let (same_nonce_ch2, same_nonce_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan_2,
        1,
        &scope_2,
        pool_id_a,
        pool_root_a,
        spend_nonce_a,
        &dep_pq_a,
        &pw_a,
        [0x14; 32],
    );
    let same_nonce_enroll = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: CHANNEL_2,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: same_nonce_ch2.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(same_nonce_pq_sig),
    };
    assert!(matches!(
        broker.enroll_anon_pool_channel(same_nonce_enroll, operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));

    let spend_nonce_b = spend_ticket_nonce(&pool_id_b);
    let (pool_b_bundle, pool_b_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan_2,
        1,
        &scope_2,
        pool_id_b,
        pool_root_b,
        spend_nonce_b,
        &dep_pq_b,
        &pw_b,
        [0x19; 32],
    );
    let pool_b_enroll = AnonPoolEnrollment {
        pool_id: pool_id_b,
        channel_id: CHANNEL_2,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: pool_b_bundle.to_bytes(),
        pq_key: Some(dep_pq_b.pk),
        pq_signature: Some(pool_b_pq_sig),
    };
    let verified_b = broker
        .enroll_anon_pool_channel(pool_b_enroll, operator())
        .expect("second pool deposit from same passkey must succeed without lockout");
    assert_ne!(verified_b.nullifier, verified.nullifier);
    assert_ne!(verified_b.chan_nym, verified.chan_nym);
    assert_ne!(verified_b.pq_key_id, verified.pq_key_id);

    let redel_ep2_nonce = redelegation_ticket_nonce(&pool_id_a, &CHANNEL, 2);
    let (redel_ep2_bundle, redel_ep2_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan,
        2,
        &scope,
        pool_id_a,
        pool_root_a,
        redel_ep2_nonce,
        &dep_pq_a,
        &pw_a,
        [0x1A; 32],
    );
    let redel_ep2_enroll = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: CHANNEL,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID,
        agent_uid: AGENT,
        epoch: 2,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: redel_ep2_bundle.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(redel_ep2_pq_sig),
    };
    let verified_ep2 = broker
        .enroll_anon_pool_channel(redel_ep2_enroll, operator())
        .expect("re-delegating existing channel to epoch 2 succeeds");
    assert_eq!(verified_ep2.chan_nym, verified.chan_nym);
    assert_ne!(verified_ep2.nullifier, verified.nullifier);

    // Verify initial FsBeltWal QSAGBLT1 state is exact 49 B idle!
    let (belt0, raw0) = broker.channel_belt_state(&CHANNEL).unwrap();
    assert!(!belt0.has_in_flight);
    assert_eq!(raw0.len(), BELT_LATCH_IDLE_BYTES);
    assert_eq!(&raw0[..8], b"QSAGBLT1");

    // Arm Phase 1 (`begin_tab_release_latched`): produces exact 125 B latched QSAGBLT1 record!
    let agent = Caller { uid: Some(AGENT) };
    let stranger = Caller { uid: Some(AGENT + 1) };
    let no_cred = Caller { uid: None };
    let u1 = update(50, 50, 50, 50);
    // External monotone floor above tick=50 is rejected!
    assert!(matches!(
        broker.begin_tab_release_latched(agent, &u1.to_dcbor_bytes(), Some(51)),
        Err(ChannelVaultError::MonotoneFloorViolation { got: 50, floor: 51 })
    ));

    let attempt1 = broker
        .begin_tab_release_latched(agent, &u1.to_dcbor_bytes(), Some(50))
        .expect("arm QSAGBLT1 latch");
    assert!(!attempt1.was_idempotent_retry);
    assert_eq!(attempt1.qsagblt1_latched.len(), BELT_LATCH_LATCHED_BYTES);
    assert_eq!(&attempt1.qsagblt1_latched[..8], b"QSAGBLT1");
    assert!(attempt1.released.verify());
    assert_eq!(attempt1.released.allowance_id, verified.chan_nym);
    let ckpt_latched = attempt1.wal_checkpoint;
    let nf_floor_before_restart = broker.nullifier_log_floor();
    assert_eq!(nf_floor_before_restart.count, 3);

    // A-P1-3 authentication check on `commit_tab_release_latched`:
    // missing peer creds and wrong agent uid MUST BE REJECTED!
    assert!(matches!(
        broker.commit_tab_release_latched(no_cred, &CHANNEL, 50, &attempt1.msg_digest),
        Err(ChannelVaultError::CallerDenied(_))
    ));
    assert!(matches!(
        broker.commit_tab_release_latched(stranger, &CHANNEL, 50, &attempt1.msg_digest),
        Err(ChannelVaultError::NotYourChannel)
    ));

    // Simulate mid-crash restart BEFORE Phase 2 commit, AND simulate crash between WAL persist
    // and JSON persist (`json` still at `last_tick = 0`, `.belt.wal` armed at `tick = 50`) (A-P1-3)!
    let json_path = state.join("channels").join(format!("{}.json", hex::encode(CHANNEL)));
    let json_at_tick50 = std::fs::read(&json_path).unwrap();
    let mut json_val: serde_json::Value = serde_json::from_slice(&json_at_tick50).unwrap();
    json_val["last_tick"] = serde_json::json!(0);
    json_val["last_cum_fee"] = serde_json::json!(0);
    json_val["last_unix_s"] = serde_json::json!(0);
    json_val["window"] = serde_json::json!([]);
    drop(broker);
    std::fs::write(&json_path, serde_json::to_vec(&json_val).unwrap()).unwrap();

    let mut floors = BTreeMap::new();
    floors.insert(CHANNEL, ckpt_latched);
    let broker = Broker::open(
        &state,
        config(),
        BrokerOptions {
            channel_belt_floors: floors.clone(),
            nullifier_log_floor: Some(nf_floor_before_restart),
            ..BrokerOptions::default()
        },
    )
    .expect("reopen at latched checkpoint with lagging JSON");

    // A-P1-3 guard: calling `commit_tab_release_latched` or `abandon_channel_belt_latch` while
    // JSON `last_tick (0) < tick (50)` MUST BE REFUSED so `.belt.wal` can NEVER advance ahead of `.json`!
    assert!(matches!(
        broker.commit_tab_release_latched(agent, &CHANNEL, 50, &attempt1.msg_digest),
        Err(ChannelVaultError::BeltLatchConflict { seq: 50 })
    ));
    assert!(matches!(
        broker.abandon_channel_belt_latch(agent, &CHANNEL, 50),
        Err(ChannelVaultError::BeltLatchConflict { seq: 50 })
    ));

    // Spent nullifier persists across restart: a fresh new tab `CHANNEL_3` attempting to
    // spend the same Pool A deposit hits `SpentNullifier`, and replaying `enroll_req` against
    // existing `CHANNEL` hits `TicketNonceMismatch`!
    assert!(matches!(
        broker.enroll_anon_pool_channel(enroll_req, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::TicketNonceMismatch))
    ));
    let channel_3 = [0xE6u8; 32];
    let scope_3 = ChannelDelegationScope {
        channel_id: channel_3,
        spend_cap: 800_000,
        expiry_epoch: EXPIRY_EPOCH,
    };
    let (replay_ch3_bundle, replay_ch3_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan_2,
        1,
        &scope_3,
        pool_id_a,
        pool_root_a,
        spend_nonce_a,
        &dep_pq_a,
        &pw_a,
        [0x17; 32],
    );
    let replay_ch3_enroll = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: channel_3,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: replay_ch3_bundle.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(replay_ch3_pq_sig),
    };
    assert!(matches!(
        broker.enroll_anon_pool_channel(replay_ch3_enroll, operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));

    // Conflicting equivocating retry at tick=50 with altered cum_fee MUST FAIL!
    let mut equiv = u1;
    equiv.cum_fee += 1;
    assert!(matches!(
        broker.begin_tab_release_latched(agent, &equiv.to_dcbor_bytes(), Some(50)),
        Err(ChannelVaultError::BeltLatchConflict { seq: 50 })
    ));

    // Idempotent retry of the EXACT same tick=50 release brings `.json` to `last_tick = 50` and returns
    // IDENTICAL retry_salt, aead_nonce, and DTIK0001 PayWord frame!
    let retry1 = broker
        .begin_tab_release_latched(agent, &u1.to_dcbor_bytes(), Some(50))
        .expect("idempotent retry after crash");
    assert!(retry1.was_idempotent_retry);
    assert_eq!(retry1.retry_salt, attempt1.retry_salt);
    assert_eq!(retry1.aead_nonce, attempt1.aead_nonce);
    assert_eq!(retry1.released.frame_wire, attempt1.released.frame_wire);
    assert_eq!(retry1.qsagblt1_latched, attempt1.qsagblt1_latched);

    // Phase 2 commit now succeeds cleanly (because `.json` reached `last_tick == 50`)!
    let (idle_bytes, ckpt_committed) = broker
        .commit_tab_release_latched(agent, &CHANNEL, 50, &retry1.msg_digest)
        .expect("commit latch to idle");
    assert_eq!(idle_bytes.len(), BELT_LATCH_IDLE_BYTES);
    assert_eq!(&idle_bytes[..8], b"QSAGBLT1");
    assert!(ckpt_committed.generation > ckpt_latched.generation);

    // B-P2-4 safe abandon path: arm tick=100, reject unauthorized abandon, abandon as agent ->
    // tick=100 stays permanently burned while tick=150 proceeds cleanly!
    let u2 = update(100, 50, 100, 50);
    let _attempt2 = broker
        .begin_tab_release_latched(agent, &u2.to_dcbor_bytes(), Some(100))
        .expect("arm tick=100");
    assert!(matches!(
        broker.abandon_channel_belt_latch(stranger, &CHANNEL, 100),
        Err(ChannelVaultError::NotYourChannel)
    ));
    let (idle_abandoned, ckpt_abandoned) = broker
        .abandon_channel_belt_latch(agent, &CHANNEL, 100)
        .expect("agent abandons stuck tick=100 latch safely");
    assert_eq!(idle_abandoned.len(), BELT_LATCH_IDLE_BYTES);
    assert!(ckpt_abandoned.generation > ckpt_committed.generation);
    assert!(broker
        .begin_tab_release_latched(agent, &u2.to_dcbor_bytes(), Some(100))
        .is_err());

    // Snapshot-rollback test: save the current WAL + JSON, advance to tick=150, then restore the old
    // WAL bytes while keeping the higher external `LedgerCheckpoint` floor -> Broker::open MUST FAIL!
    let wal_path = state.join("channels").join(format!("{}.belt.wal", hex::encode(CHANNEL)));
    let old_wal = std::fs::read(&wal_path).unwrap();
    let old_json = std::fs::read(&json_path).unwrap();

    broker
        .release_tab_tick(agent, &update(150, 50, 150, 50).to_dcbor_bytes())
        .expect("advance to tick 150");
    let ckpt_tick150 = broker.channel_belt_checkpoint(&CHANNEL).unwrap();
    assert!(ckpt_tick150.generation > ckpt_abandoned.generation);
    drop(broker);

    // Roll back disk files to tick 100 while external monotone anchor holds tick 150's checkpoint!
    std::fs::write(&wal_path, &old_wal).unwrap();
    std::fs::write(&json_path, &old_json).unwrap();
    let mut seq2_floors = BTreeMap::new();
    seq2_floors.insert(CHANNEL, ckpt_tick150);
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

    // Crash-recovery & idempotent-retry test (B-P1-4 + A-P1-4):
    let (_dir2, state2) = init();
    let broker2 = open(&state2);
    broker2.pin_anon_pool(policy_a.clone(), operator()).unwrap();
    let pk_chan_c = broker2.channel_public_key(&KEY_ID).unwrap();
    let (crash_bundle, crash_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan_c,
        1,
        &scope,
        pool_id_a,
        pool_root_a,
        spend_nonce_a,
        &dep_pq_a,
        &pw_a,
        [0x15; 32],
    );
    let crash_enroll = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: CHANNEL,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: crash_bundle.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(crash_pq_sig),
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
    let pk_chan_c2 = broker2.channel_public_key(&KEY_ID_2).unwrap();
    let (hijack_bundle, hijack_pq_sig) = pk.delegate_anon_pool_zk(
        &pk_chan_c2,
        1,
        &scope_2,
        pool_id_a,
        pool_root_a,
        spend_nonce_a,
        &dep_pq_a,
        &pw_a,
        [0x16; 32],
    );
    let hijack_enroll = AnonPoolEnrollment {
        pool_id: pool_id_a,
        channel_id: CHANNEL_2,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        key_id: KEY_ID_2,
        agent_uid: AGENT,
        epoch: 1,
        expiry_epoch: EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        bundle_bytes: hijack_bundle.to_bytes(),
        pq_key: Some(dep_pq_a.pk),
        pq_signature: Some(hijack_pq_sig),
    };
    assert!(matches!(
        broker2.enroll_anon_pool_channel(hijack_enroll.clone(), operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));
    // Exact same `(pool_id, nullifier, CHANNEL)` retries idempotently and succeeds!
    broker2
        .enroll_anon_pool_channel(crash_enroll.clone(), operator())
        .expect("idempotent retry of exact same (pool_id, nullifier, channel_id) must recover deposit");
    // Replaying `crash_enroll` AFTER channel exists fails (`TicketNonceMismatch`), and
    // attempting `hijack_enroll` for `CHANNEL_2` STILL fails with `SpentNullifier`!
    assert!(matches!(
        broker2.enroll_anon_pool_channel(crash_enroll, operator()),
        Err(ChannelVaultError::Passkey(PasskeyError::TicketNonceMismatch))
    ));
    assert!(matches!(
        broker2.enroll_anon_pool_channel(hijack_enroll, operator()),
        Err(ChannelVaultError::SpentNullifier)
    ));
    // Verify orphan genesis `.belt.wal` adoption (A-P1-4): delete `CHANNEL`'s `.json` while its
    // `.belt.wal` is still pure genesis (`generation == 1`), reopen broker, and re-enroll via
    // `set_channel_policy` — must adopt pure genesis WAL without O_EXCL wedge!
    let ch_json = state2.join("channels").join(format!("{}.json", hex::encode(CHANNEL)));
    let ch_wal = state2.join("channels").join(format!("{}.belt.wal", hex::encode(CHANNEL)));
    assert!(ch_wal.exists());
    drop(broker2);
    std::fs::remove_file(&ch_json).unwrap();
    let broker3 = open(&state2);
    // Re-enrolling `CHANNEL` with a fresh policy succeeds cleanly by adopting the pure-genesis `.belt.wal`!
    let owner_kp = Ed25519KeyPair::from_seed_unchecked(&[0x88; 32]).unwrap();
    let pol_orphan = ChannelPolicy {
        channel_id: CHANNEL,
        allowance_id: ALLOWANCE,
        chain_id: CHAIN_ID,
        settle_dom: SETTLE,
        pay_root: broker3
            .tab_pay_root(&KEY_ID, &CHANNEL, &CHAIN_ID, &SETTLE, MAX_TICKS)
            .unwrap(),
        key_id: KEY_ID,
        owner_pubkey: owner_kp.public_key().as_ref().try_into().unwrap(),
        broker_pubkey: broker3.channel_public_key(&KEY_ID).unwrap(),
        policy_version: 1,
        expiry_epoch: NO_EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        deposit_cap: 800_000,
        max_fee_per_prompt: 100,
        window_secs: 3_600,
        window_fee_cap: 500,
        agent_uid: AGENT,
    };
    broker3
        .set_channel_policy(SignedChannelPolicy::sign(pol_orphan, &owner_kp).unwrap(), operator())
        .expect("pure-genesis orphaned .belt.wal must be adopted instead of wedging set_policy");
}
