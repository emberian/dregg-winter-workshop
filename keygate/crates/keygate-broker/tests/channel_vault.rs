//! `TAG_RELEASE_TAB_TICK` (`4`) through the real broker: `DRGTAB01` policy,
//! audit-before-effect, durable ledger across restarts, `dregg-tab` verification
//! + `TabEscrow::claim` settlement, and the Unix socket.

use dregg_tab::{keccak256_single_block, TabTickFrame, TabTickVerifier, TAB_TICK_WIRE_BYTES};
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{
    tab_chain_id, ClaimPqTabArgs, OpenPqTabArgs, TabEscrow, MIN_CLAIM_GRACE_SLOTS,
};
use keygate_broker::client::Client;
use keygate_broker::engine::AUDIT_FILE;
use keygate_broker::solana_policy::{
    custody_epoch, settle_dom, ChannelError, ChannelPolicy, SignedChannelPolicy, TabTickRelease,
    CUSTODY_EPOCH_SECS, NO_EXPIRY_EPOCH,
};
use keygate_broker::{Broker, BrokerOptions, Caller, ChannelVaultError, Listeners};
use keygate_core::audit::AuditFaults;
use keygate_core::config::Config;
use keygate_core::proto::{Code, Request, Response};
use ring::signature::{Ed25519KeyPair, KeyPair};
use std::os::unix::fs::{MetadataExt, PermissionsExt};
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::Arc;
use tempfile::TempDir;

const AGENT: u32 = 4242;
const CHANNEL: [u8; 32] = [0xC4; 32];
const ALLOWANCE: [u8; 32] = [0xA4; 32];
const KEY_ID: [u8; 32] = [0x1D; 32];
const WORKER: [u8; 32] = [0x71; 32];
const WORKER_ED448: [u8; 32] = [0x72; 32];
const PAYER_PQ_ROOT: [u8; 32] = [0x73; 32];
const MAX_TICKS: u32 = 2_000;
const PROGRAM_ID: [u8; 32] = [0x70; 32];
const TEST_CLUSTER: [u8; 32] = [0x9E; 32];
const MAINNET: [u8; 32] = [0x9F; 32];

fn settle() -> [u8; 32] {
    settle_dom(&PROGRAM_ID, &TEST_CLUSTER)
}
const UNIT_PRICE: u64 = 1;

fn chain_id() -> [u8; 32] {
    tab_chain_id(
        sha256,
        &CHANNEL,
        &ALLOWANCE,
        &PAYER_PQ_ROOT,
        &WORKER,
        &WORKER_ED448,
    )
}

/// A development broker whose configuration names `owners` as the tab-policy owners.
fn config_with_owners(owners: &[&Ed25519KeyPair]) -> Config {
    let owners: Vec<String> = owners
        .iter()
        .map(|key| format!("\"{}\"", hex::encode(key.public_key().as_ref())))
        .collect();
    Config::parse(&format!(
        r#"
[broker]
deployment = "development"
channel_owner_pubkeys = [{}]

[services.solana-rpc]
origin = "http://127.0.0.1:8899"
methods = ["POST"]
buffered_paths = ["/"]
"#,
        owners.join(", ")
    ))
    .unwrap()
}

fn config() -> Config {
    config_with_owners(&[&owner()])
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
    let cid = chain_id();
    ChannelPolicy {
        channel_id: CHANNEL,
        allowance_id: ALLOWANCE,
        chain_id: cid,
        settle_dom: settle(),
        pay_root: broker
            .tab_pay_root(&KEY_ID, &CHANNEL, &cid, &settle(), MAX_TICKS)
            .unwrap(),
        key_id: KEY_ID,
        owner_pubkey: owner().public_key().as_ref().try_into().unwrap(),
        broker_pubkey: broker.channel_public_key(&KEY_ID).unwrap(),
        policy_version: 1,
        expiry_epoch: NO_EXPIRY_EPOCH,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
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

fn update(tick: u32, delta_ticks: u32, cum_fee: u64, delta_fee: u64) -> TabTickRelease {
    TabTickRelease {
        tab_id: CHANNEL,
        tick,
        delta_ticks,
        cum_fee,
        delta_fee,
        settled_freivalds_ok: true,
    }
}

fn agent() -> Caller {
    Caller { uid: Some(AGENT) }
}

fn operator() -> Caller {
    Caller { uid: Some(0) }
}

fn now_unix_s() -> u64 {
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_secs()
}

/// A self-named policy is installed only for a configured owner: a caller of the operator
/// surface who signs with a key of their own gets nothing, on a fresh tab or an existing one.
#[test]
fn a_policy_signed_by_an_unpinned_key_is_never_installed() {
    let (_dir, state) = init();
    let broker = open(&state, None);
    let intruder = Ed25519KeyPair::from_seed_unchecked(&[0x66; 32]).unwrap();
    let mut theirs = policy(&broker, AGENT + 1);
    theirs.owner_pubkey = intruder.public_key().as_ref().try_into().unwrap();
    let self_signed = SignedChannelPolicy::sign(theirs, &intruder).unwrap();
    assert_eq!(self_signed.verify(), Ok(()));
    assert!(matches!(
        broker.set_channel_policy(self_signed, operator()),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    assert!(matches!(
        broker.channel_status(&CHANNEL),
        Err(ChannelVaultError::UnknownChannel(_))
    ));
    assert!(!audit_text(&state).contains("channel_policy_set"));

    // The pinned owner installs; the intruder cannot replace it with a higher version either.
    install(&broker, policy(&broker, AGENT));
    let mut takeover = theirs;
    takeover.policy_version = 2;
    assert!(matches!(
        broker.set_channel_policy(
            SignedChannelPolicy::sign(takeover, &intruder).unwrap(),
            operator()
        ),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().policy.agent_uid, AGENT);
    drop(broker);

    // A broker configured with no owners installs no operator policy at all.
    let (_dir, state) = init();
    let unconfigured =
        Broker::open(&state, config_with_owners(&[]), BrokerOptions::default()).unwrap();
    assert!(matches!(
        unconfigured.set_channel_policy(
            SignedChannelPolicy::sign(policy(&unconfigured, AGENT), &owner()).unwrap(),
            operator()
        ),
        Err(ChannelVaultError::OwnerNotPinned)
    ));
}

/// `expiry_epoch` is enforced on the broker's clock at install and at every release. The
/// broker's clock is the later of the system time and the latest time the tab's ledger has
/// recorded, so the test moves the ledger ahead of the expiry to stand for elapsed time.
#[test]
fn an_expired_policy_is_not_installed_and_releases_no_tick() {
    let (_dir, state) = init();
    let today = custody_epoch(now_unix_s());
    {
        let broker = open(&state, None);
        let mut stale = policy(&broker, AGENT);
        stale.expiry_epoch = today - 2;
        assert!(matches!(
            broker.set_channel_policy(
                SignedChannelPolicy::sign(stale, &owner()).unwrap(),
                operator()
            ),
            Err(ChannelVaultError::Channel(ChannelError::PolicyExpired { .. }))
        ));
        assert!(matches!(
            broker.channel_status(&CHANNEL),
            Err(ChannelVaultError::UnknownChannel(_))
        ));

        let mut short = policy(&broker, AGENT);
        short.expiry_epoch = today + 1;
        install(&broker, short);
        broker
            .release_tab_tick(agent(), &update(10, 10, 10, 10).to_dcbor_bytes())
            .unwrap();
    }

    let path = state.join("channels").join(hex::encode(CHANNEL) + ".json");
    let mut file: serde_json::Value =
        serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    file["last_unix_s"] = ((today + 3) * CUSTODY_EPOCH_SECS).into();
    std::fs::write(&path, serde_json::to_vec(&file).unwrap()).unwrap();

    let broker = open(&state, None);
    let audit_before = audit_text(&state);
    let refused = broker.release_tab_tick(agent(), &update(20, 10, 20, 10).to_dcbor_bytes());
    assert!(
        matches!(
            refused,
            Err(ChannelVaultError::Channel(ChannelError::PolicyExpired {
                current_epoch,
                expiry_epoch,
            })) if current_epoch == today + 3 && expiry_epoch == today + 1
        ),
        "{refused:?}"
    );
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_tick, 10);
    assert_eq!(audit_text(&state), audit_before);

    // Only a later policy from the owner restores release.
    let mut renewed = policy(&broker, AGENT);
    renewed.policy_version = 2;
    renewed.expiry_epoch = today + 3;
    install(&broker, renewed);
    broker
        .release_tab_tick(agent(), &update(20, 10, 20, 10).to_dcbor_bytes())
        .unwrap();
}

/// The PayWord chain and the policy belong to one deployment: the same tab terms on a twin
/// deployment get another chain, and a policy cannot be pointed at it.
#[test]
fn a_tab_is_bound_to_one_settlement_domain() {
    let (_dir, state) = init();
    let broker = open(&state, None);
    let mainnet = settle_dom(&PROGRAM_ID, &MAINNET);
    let test_root = broker
        .tab_pay_root(&KEY_ID, &CHANNEL, &chain_id(), &settle(), MAX_TICKS)
        .unwrap();
    let main_root = broker
        .tab_pay_root(&KEY_ID, &CHANNEL, &chain_id(), &mainnet, MAX_TICKS)
        .unwrap();
    assert_ne!(test_root, main_root);
    assert!(broker
        .tab_pay_root(&KEY_ID, &CHANNEL, &chain_id(), &[0; 32], MAX_TICKS)
        .is_err());

    // A policy that names mainnet but carries the test cluster's root is refused.
    let mut crossed = policy(&broker, AGENT);
    crossed.settle_dom = mainnet;
    assert!(matches!(
        broker.set_channel_policy(
            SignedChannelPolicy::sign(crossed, &owner()).unwrap(),
            operator()
        ),
        Err(ChannelVaultError::PayRootMismatch)
    ));

    let installed = policy(&broker, AGENT);
    install(&broker, installed);
    let released = broker
        .release_tab_tick(agent(), &update(40, 40, 40, 40).to_dcbor_bytes())
        .unwrap();

    // The tick released for the test cluster is not a preimage of the mainnet twin's chain.
    let mut twin = TabTickVerifier::new(
        CHANNEL,
        ALLOWANCE,
        installed.chain_id,
        main_root,
        MAX_TICKS,
        UNIT_PRICE,
        4_096,
    )
    .unwrap();
    assert!(twin.verify_wire_tick(&released.frame_wire).is_err());

    // The installed tab cannot be moved to mainnet, and its policy opens no mainnet escrow.
    let mut moved = installed;
    moved.policy_version = 2;
    moved.settle_dom = mainnet;
    moved.pay_root = main_root;
    assert!(matches!(
        broker.set_channel_policy(
            SignedChannelPolicy::sign(moved, &owner()).unwrap(),
            operator()
        ),
        Err(ChannelVaultError::Channel(ChannelError::PolicyIdentityMismatch))
    ));
    let open_args = OpenPqTabArgs {
        nonce: [1; 32],
        allowance_id: ALLOWANCE,
        pay_root: installed.pay_root,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        expiry_slot: 5_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: PAYER_PQ_ROOT,
        worker_ed448_id: WORKER_ED448,
        model_id: 1,
        payment_decimals: 9,
    };
    assert_eq!(
        installed.authorize_open_pq_tab(
            &WORKER,
            &open_args,
            10,
            &NATIVE_SOL_MINT,
            &mainnet,
            custody_epoch(now_unix_s()),
        ),
        Err(ChannelError::SettlementDomainMismatch)
    );
}

fn audit_text(state: &Path) -> String {
    std::fs::read_to_string(state.join(AUDIT_FILE)).unwrap()
}

#[test]
fn releases_canonical_drgtab01_tick_audits_first_and_settles_on_escrow() {
    let (_dir, state) = init();
    let broker = open(&state, None);
    let policy = policy(&broker, AGENT);
    install(&broker, policy);

    let next = update(40, 40, 40, 40);
    let released = broker
        .release_tab_tick(agent(), &next.to_dcbor_bytes())
        .unwrap();
    assert!(released.verify());
    assert_eq!(released.pay_root, policy.pay_root);
    assert_eq!(released.frame_wire.len(), TAB_TICK_WIRE_BYTES);

    // Worker verifies the released DTIK0001 wire frame directly in `dregg-tab`!
    let mut verifier = TabTickVerifier::new(
        CHANNEL,
        ALLOWANCE,
        policy.chain_id,
        policy.pay_root,
        MAX_TICKS,
        UNIT_PRICE,
        4_096,
    )
    .unwrap();
    assert_eq!(verifier.verify_wire_tick(&released.frame_wire).unwrap(), 40);
    assert_eq!(verifier.accrued_payout().unwrap(), 40);

    // And the exact same frame settles directly on `dreggference-wire` `TabEscrow::claim`!
    let open_args = OpenPqTabArgs {
        nonce: [1; 32],
        allowance_id: ALLOWANCE,
        pay_root: policy.pay_root,
        max_ticks: MAX_TICKS,
        unit_price: UNIT_PRICE,
        expiry_slot: 5_000,
        claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
        payer_pq_root: PAYER_PQ_ROOT,
        worker_ed448_id: WORKER_ED448,
        model_id: 1,
        payment_decimals: 9,
    };
    assert_eq!(
        policy.authorize_open_pq_tab(
            &WORKER,
            &open_args,
            10,
            &NATIVE_SOL_MINT,
            &settle(),
            custody_epoch(now_unix_s()),
        ),
        Ok(u64::from(MAX_TICKS) * UNIT_PRICE)
    );
    let mut escrow = TabEscrow::opened(
        sha256,
        &CHANNEL,
        [0x22; 32],
        WORKER,
        &open_args,
        NATIVE_SOL_MINT,
        254,
        0,
    );
    let host_keccak = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
    assert_eq!(
        escrow.claim(
            &ClaimPqTabArgs {
                tick: released.frame.tick,
                preimage: released.frame.preimage,
            },
            host_keccak,
        ),
        Ok(40)
    );

    let audit = audit_text(&state);
    assert!(audit.contains("tab_tick_release"));
    assert!(audit.contains("frame_digest="));
    // Neither pay_seed nor raw preimage is written into the channel JSON state file.
    let stored =
        std::fs::read_to_string(state.join("channels").join(hex::encode(CHANNEL) + ".json"))
            .unwrap();
    assert!(stored.contains("signed_policy"));
    assert!(!stored.contains(&hex::encode(released.frame.preimage)));
}

#[test]
fn refuses_every_attack_without_releasing_or_moving() {
    let (_dir, state) = init();
    let broker = open(&state, None);
    install(&broker, policy(&broker, AGENT));
    broker
        .release_tab_tick(agent(), &update(100, 100, 100, 100).to_dcbor_bytes())
        .unwrap();
    let released_before = audit_text(&state).matches("tab_tick_release").count();

    let refuse = |caller: Caller, bytes: &[u8]| broker.release_tab_tick(caller, bytes);
    let channel_error = |next: TabTickRelease| match refuse(agent(), &next.to_dcbor_bytes()) {
        Err(ChannelVaultError::Channel(e)) => e,
        other => panic!("expected a policy refusal, got {other:?}"),
    };
    assert!(matches!(
        channel_error(update(100, 100, 200, 100)),
        ChannelError::TickNotAdvanced { .. }
    ));
    assert!(matches!(
        channel_error(update(50, 0, 100, 0)),
        ChannelError::TickNotAdvanced { .. }
    ));
    let mut unsettled = update(150, 50, 150, 50);
    unsettled.settled_freivalds_ok = false;
    assert_eq!(channel_error(unsettled), ChannelError::UnsettledResponse);
    assert!(matches!(
        channel_error(update(201, 101, 201, 101)),
        ChannelError::PerPromptFeeExceeded { .. }
    ));
    assert!(matches!(
        channel_error(update(150, 50, 50, 50)),
        ChannelError::CumulativeFeeMismatch { .. }
    ));
    assert!(matches!(
        channel_error(update(150, 50, u64::MAX, 50)),
        ChannelError::CumulativeFeeMismatch { .. }
    ));

    let mut padded = update(150, 50, 150, 50).to_dcbor_bytes();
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

    let good = update(150, 50, 150, 50).to_dcbor_bytes();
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
    let mut elsewhere = update(150, 50, 150, 50);
    elsewhere.tab_id = [0; 32];
    assert!(matches!(
        refuse(agent(), &elsewhere.to_dcbor_bytes()),
        Err(ChannelVaultError::NotYourChannel)
    ));

    assert_eq!(
        audit_text(&state).matches("tab_tick_release").count(),
        released_before
    );
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_tick, 100);
    refuse(agent(), &good).unwrap();
}

#[test]
fn restart_keeps_tick_fee_and_velocity_window() {
    let (_dir, state) = init();
    let first_key;
    let first_root;
    {
        let broker = open(&state, None);
        let pol = policy(&broker, AGENT);
        first_root = pol.pay_root;
        install(&broker, pol);
        first_key = broker.channel_public_key(&KEY_ID).unwrap();
        for step in 1..=5u32 {
            broker
                .release_tab_tick(
                    agent(),
                    &update(step * 100, 100, u64::from(step) * 100, 100).to_dcbor_bytes(),
                )
                .unwrap();
        }
    }
    let broker = open(&state, None);
    assert_eq!(broker.channel_public_key(&KEY_ID).unwrap(), first_key);
    assert_eq!(
        broker
            .tab_pay_root(&KEY_ID, &CHANNEL, &chain_id(), &settle(), MAX_TICKS)
            .unwrap(),
        first_root
    );
    let status = broker.channel_status(&CHANNEL).unwrap();
    assert_eq!((status.last_tick, status.last_cum_fee), (500, 500));
    // Replaying history from zero is refused, and so is spending past the
    // window that was filled before the restart.
    assert!(matches!(
        broker.release_tab_tick(agent(), &update(100, 100, 100, 100).to_dcbor_bytes()),
        Err(ChannelVaultError::Channel(
            ChannelError::TickNotAdvanced { got: 100, last: 500 }
        ))
    ));
    assert!(matches!(
        broker.release_tab_tick(agent(), &update(600, 100, 600, 100).to_dcbor_bytes()),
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
        .release_tab_tick(agent(), &update(600, 100, 600, 100).to_dcbor_bytes())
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
fn audit_failure_releases_no_tick_and_moves_nothing() {
    let (_dir, state) = init();
    let faults = Arc::new(AuditFaults::default());
    {
        let broker = open(&state, Some(faults.clone()));
        install(&broker, policy(&broker, AGENT));
        faults.fail_sync.store(true, Ordering::SeqCst);
        assert!(matches!(
            broker.release_tab_tick(agent(), &update(10, 10, 10, 10).to_dcbor_bytes()),
            Err(ChannelVaultError::AuditFailed(_))
        ));
        assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_tick, 0);
    }
    let broker = open(&state, None);
    assert_eq!(broker.channel_status(&CHANNEL).unwrap().last_tick, 0);
}

#[test]
fn ledger_write_failure_releases_no_tick_and_poisons_the_tab() {
    let (_dir, state) = init();
    let channels = state.join("channels");
    {
        let broker = open(&state, None);
        install(&broker, policy(&broker, AGENT));
        std::fs::set_permissions(&channels, std::fs::Permissions::from_mode(0o500)).unwrap();
        let bytes = update(10, 10, 10, 10).to_dcbor_bytes();
        assert!(matches!(
            broker.release_tab_tick(agent(), &bytes),
            Err(ChannelVaultError::PersistFailed(_))
        ));
        std::fs::set_permissions(&channels, std::fs::Permissions::from_mode(0o700)).unwrap();
        assert!(matches!(
            broker.release_tab_tick(agent(), &bytes),
            Err(ChannelVaultError::Poisoned(_))
        ));
    }
    let broker = open(&state, None);
    broker
        .release_tab_tick(agent(), &update(10, 10, 10, 10).to_dcbor_bytes())
        .unwrap();
}

#[tokio::test]
async fn agent_releases_ticks_over_the_socket_and_strangers_cannot() {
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
    let cid = chain_id();
    let Response::TabPayRoot { pay_root } = client
        .call(&Request::TabPayRoot {
            key_id: KEY_ID,
            tab_id: CHANNEL,
            chain_id: cid,
            settle_dom: settle(),
            max_ticks: MAX_TICKS,
        })
        .await
        .unwrap()
    else {
        panic!("pay_root")
    };
    let pol = policy(&broker, me);
    assert_eq!(pol.broker_pubkey, pubkey);
    assert_eq!(pol.pay_root, pay_root);

    let signed = SignedChannelPolicy::sign(pol, &owner()).unwrap();
    assert!(matches!(
        client
            .call(&Request::ChannelSetPolicy {
                signed_policy: signed.to_bytes().to_vec()
            })
            .await
            .unwrap(),
        Response::Ok
    ));
    let next = update(25, 25, 25, 25);
    let Response::TabTickReleased {
        tab_id,
        allowance_id,
        chain_id: got_chain,
        pay_root: got_root,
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
    assert_eq!((tab_id, allowance_id, got_chain, got_root, tick, max_ticks, unit_price), (CHANNEL, ALLOWANCE, cid, pay_root, 25, MAX_TICKS, UNIT_PRICE));
    let frame = TabTickFrame::from_wire_bytes(&frame_wire).unwrap();
    assert_eq!(frame.tick, 25);
    let mut verifier =
        TabTickVerifier::new(CHANNEL, ALLOWANCE, cid, pay_root, MAX_TICKS, UNIT_PRICE, 4_096)
            .unwrap();
    assert_eq!(verifier.verify_wire_tick(&frame_wire).unwrap(), 25);

    let refused = |response: Response, want: Code| match response {
        Response::Error(refusal) => assert_eq!(refusal.code, want, "{refusal}"),
        _ => panic!("expected {want:?}"),
    };
    refused(
        client
            .call(&Request::TabTickRelease {
                action: next.to_dcbor_bytes(),
            })
            .await
            .unwrap(),
        Code::Denied,
    );
    refused(
        client
            .call(&Request::TabTickRelease {
                action: update(126, 101, 126, 101).to_dcbor_bytes(),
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
            last_tick: 25,
            last_cum_fee: 25,
            ..
        }
    ));

    // Hand the tab to another uid: this peer may no longer release ticks.
    let mut moved = policy(&broker, me.wrapping_add(1));
    moved.policy_version = 2;
    install(&broker, moved);
    refused(
        client
            .call(&Request::TabTickRelease {
                action: update(50, 25, 50, 25).to_dcbor_bytes(),
            })
            .await
            .unwrap(),
        Code::Denied,
    );
    server.abort();
}
