//! Exercise AgentContinuation.resume_no_action_moves_nothing through the
//! ordinary Spined RPC. A valid refund proposal can fill an observation
//! hole. The resumed owner has not requested a debit or sent a refund.
use super::{calltree_spec, key, producer, roles::Roles, ERA, PROFILE};
use dreggference_sdk::dreggfi_router::draw_os_bytes;
use dreggference_wire::receipt::sha256;
use dsig_calltree::TranscriptSigner;
use panzk_zkvm::{
    agent_continuation::{resume_message, AgentPendingForm, ToolEvidence, UmemBoundary},
    bushel_host::{agent_open_message, host_bound_message, Digest50, META_BUSHEL_ID},
    co_receipt::HolePredicate,
    prefix_umem::BitPrefix,
    spined::{SpineRpcClient, Spined, SpinedGenesis, TurnVerdict, MLDSA44_AUTH_CONTEXT},
};
use dsig_mldsa::ml_dsa_sign_deterministic;
use std::{
    env, fs,
    net::TcpListener,
    path::{Path, PathBuf},
    process::{Child, Command},
    thread,
    time::{Duration, Instant},
};

const INSTANCE: u64 = 87;
const CHILD: &str = "DREGG_TEST_CALLTREE_SPINED";

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

struct Server(Child);
impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

// Run each daemon in a separate process. Each cut kills the process after
// the client receives its reply. There is no graceful flush on shutdown.
fn connect(dir: &Path) -> (Server, SpineRpcClient) {
    let mut server = Server(
        Command::new(env::current_exe().unwrap())
            .args([
                "--exact",
                "daemon::parked_calltree_survives_process_loss",
                "--nocapture",
            ])
            .env(CHILD, dir)
            .spawn()
            .unwrap(),
    );
    let deadline = Instant::now() + Duration::from_secs(60);
    let ready = dir.join("ready");
    loop {
        assert!(
            server.0.try_wait().unwrap().is_none(),
            "Spined exited before readiness"
        );
        if let Ok(addr) = fs::read_to_string(&ready) {
            fs::remove_file(&ready).unwrap();
            return (server, SpineRpcClient::connect(addr.as_str()).unwrap());
        }
        assert!(Instant::now() < deadline, "Spined startup timed out");
        thread::sleep(Duration::from_millis(10));
    }
}

#[test]
fn parked_calltree_survives_process_loss() {
    if let Some(dir) = env::var_os(CHILD) {
        let dir = PathBuf::from(dir);
        let daemon = Spined::open(&dir.join("journal")).unwrap();
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        fs::write(
            dir.join("staging"),
            listener.local_addr().unwrap().to_string(),
        )
        .unwrap();
        fs::rename(dir.join("staging"), dir.join("ready")).unwrap();
        daemon.serve(&listener).unwrap();
        return;
    }

    complete_notice(None);
}

/// Use a completed local compact withdrawal. Match both the retained
/// operator terminal and the buyer's independent first-spend lookup.
/// Do not treat an exported JSON bill as authority.
#[test]
#[ignore = "requires MARKET_NODE, DREGG_NETWORK_RUN, DREGG_FUNDED_PIN and DREGG_CONFIRMED_TICKS"]
fn checked_purchase_reaches_the_observer() {
    let run = PathBuf::from(env::var_os("DREGG_NETWORK_RUN").unwrap());
    let order = run.join("host/order");
    let node = env::var_os("MARKET_NODE").unwrap();
    let command = |verb: &str| {
        let mut cmd = Command::new(&node);
        cmd.env("DREGG_MARKET_ROOT", run.join("host/ledger"))
            .env("DREGG_BUYER_HEAD", run.join("keys/head"))
            .arg(verb)
            .arg(&order);
        cmd
    };
    let reserve = command("check-reserve").output().unwrap();
    assert!(
        reserve.status.success(),
        "failed to restore the authorized reservation"
    );
    let parsed: serde_json::Value = serde_json::from_slice(&reserve.stdout).unwrap();
    let ticks = env::var("DREGG_CONFIRMED_TICKS")
        .unwrap()
        .parse::<u64>()
        .unwrap();
    let funded = env::var("DREGG_FUNDED_PIN").unwrap();
    let args = [
        parsed["capacity"].to_string(),
        parsed["price"].to_string(),
        ticks.to_string(),
        funded,
    ];
    let inspect = || {
        let mut terminal = command("balance");
        terminal
            .args(&args)
            .stdin(std::fs::File::open(run.join("operator/terminal")).unwrap());
        let expected = terminal.output().unwrap();
        let ordered = command("recover-balance").args(&args).output().unwrap();
        assert!(expected.status.success() && ordered.status.success());
        assert!(
            ordered.stdout == expected.stdout,
            "wallet and operator disagree"
        );
        let bill: serde_json::Value = serde_json::from_slice(&ordered.stdout).unwrap();
        assert_eq!(bill["settlement"], "local_worker_withdrawn");
        assert_eq!(bill["accounting"]["verified_steps"], ticks);
        let amount = bill["accounting"]["buyer"]["paid"].as_u64().unwrap();
        assert_eq!(amount, ticks * parsed["price"].as_u64().unwrap());
        (bill["charge"].as_str().unwrap().to_owned(), amount)
    };
    let original = inspect();
    if env::var("DREGG_INFERENCE_PROFILE").as_deref() == Ok("signed-replay") {
        let directory = Scratch(env::temp_dir().join(format!(
            "dregg-notice-{:032x}",
            u128::from_le_bytes(draw_os_bytes().unwrap())
        )));
        fs::create_dir(&directory.0).unwrap();
        let path = directory.0.join("charge.notice");
        let issued = command("export-notice")
            .args(&args)
            .arg(&path)
            .output()
            .unwrap();
        assert!(issued.status.success(), "could not export a settled charge");
        let record: serde_json::Value = serde_json::from_slice(&issued.stdout).unwrap();
        let bytes = fs::read(path).unwrap();
        let digest = dsig_calltree::calltree::hex(&sha256(&[&bytes]));
        assert_eq!(digest, record["sha256"].as_str().unwrap().as_bytes());
        let checked = dsig_calltree::notice::verify(&bytes).unwrap();
        assert_eq!(checked.action.kind, dsig_calltree::ActionKind::Webhook);
        assert_eq!(checked.action.amount, original.1);
        assert_eq!(checked.action.charge, original.0.as_bytes());
        eprintln!(
            "Verified the native buyer export ({} B) against the original withdrawal",
            bytes.len()
        );
    }
    eprintln!(
        "D12 confirmed {ticks} ticks, {} paid; opening an observation only",
        original.1
    );
    complete_notice(Some(original.clone()));
    assert!(
        inspect() == original,
        "observation changed the checked bill"
    );
}

fn complete_notice(settled: Option<(String, u64)>) {
    let scratch = env::temp_dir().join(format!(
        "dregg-calltree-{:032x}",
        u128::from_le_bytes(draw_os_bytes().unwrap())
    ));
    let mut builder = fs::DirBuilder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::DirBuilderExt;
        builder.mode(0o700);
    }
    builder.create(&scratch).unwrap();
    let dir = Scratch(scratch);
    let journal = dir.0.join("journal");
    let domain = draw_os_bytes().unwrap();
    let mut genesis = SpinedGenesis::new(domain, 0);
    genesis.nft_depth = 6;
    genesis.tct_log2_capacity = 8;
    let (pk, sk) = key();
    let roles = Roles::new(sha256(&[&pk]));
    // The agent is the principal its key names, and controls the meta class.
    let agent = genesis.enroll(pk);
    genesis.controller = agent;
    Spined::create(&journal, &genesis).unwrap();
    let sign = |msg: &Digest50| {
        ml_dsa_sign_deterministic(&sk, &host_bound_message(&domain, msg), MLDSA44_AUTH_CONTEXT)
            .unwrap()
    };

    let mut signer = TranscriptSigner::new(draw_os_bytes().unwrap());
    let (spec, action, manifest) = if let Some((charge, paid)) = settled {
        use dsig_calltree::{policy, ActionKind};
        use panzk_zkvm::agent_continuation::ToolCallSpec;
        let manifest = policy::encode_manifest(paid, &[ActionKind::Webhook]);
        let spec = roles
            .policy()
            .settlement_notice(
                signer.public_key(),
                policy::manifest_digest(&manifest),
                &charge,
                paid,
            )
            .unwrap();
        let action = spec.action().clone();
        (ToolCallSpec::CallTree(Box::new(spec)), action, manifest)
    } else {
        calltree_spec(&signer, roles.role())
    };
    let pre = UmemBoundary::genesis(draw_os_bytes().unwrap());
    let form = AgentPendingForm {
        owner: agent,
        bushel_id: META_BUSHEL_ID,
        instance_id: INSTANCE,
        pre_boundary: pre.clone(),
        tool_use_id: b"charge-observation".to_vec(),
        spec,
        result_cell: BitPrefix::from_bits([true, false, true]),
        membrane_vk: None,
        hole_predicate: HolePredicate::default(),
        bounds: None,
        expiry_era: Some(ERA),
        parent: None,
        profile: PROFILE,
    };
    let hole = form.digest();
    let bushel = form.bushel_id;
    let (server, mut client) = connect(&dir.0);
    let opening = agent_open_message(agent, bushel, INSTANCE, &pre);
    client
        .open_agent_instance(agent, bushel, INSTANCE, &pre, &sign(&opening))
        .unwrap();
    assert_eq!(
        client.suspend_agent_turn(&form, &sign(&hole)).unwrap(),
        hole
    );
    drop(client);
    drop(server);

    let bytes = producer::issue(&mut signer, &hole, &action, &manifest);
    let evidence = ToolEvidence::CallTree(roles.deliver(&form, &bytes));
    let output = evidence.output_digest();
    let expected = pre.write(&form.result_cell, &form.spec, &output).unwrap();
    let resume_tag = sign(&resume_message(&form, &evidence, None));
    drop(signer);
    drop(sk);
    drop(roles);
    drop(bytes);

    // The first daemon exited after suspension. Only the journal survives.
    let (server, mut client) = connect(&dir.0);
    assert_eq!(
        client
            .park_agent_reply(bushel, INSTANCE, &hole, &evidence)
            .unwrap(),
        output
    );
    drop(evidence);
    let parked = client
        .query_agent(bushel, INSTANCE, &hole)
        .unwrap()
        .unwrap();
    assert!(parked.pending);
    assert_eq!(parked.parked_output, Some(output));
    assert_eq!(parked.boundary, pre.root());
    let before = client.query_state().unwrap();
    drop(server);

    // The successor receives only a resume tag. It replays the parked proof from disk.
    let (server, mut client) = connect(&dir.0);
    let restored = client
        .query_agent(bushel, INSTANCE, &hole)
        .unwrap()
        .unwrap();
    assert_eq!(restored.parked_output, Some(output));
    assert_eq!(restored.boundary, pre.root());
    assert_eq!(client.query_state().unwrap(), before);
    let turn = client
        .resume_parked_agent(bushel, INSTANCE, &hole, &resume_tag)
        .unwrap();
    let TurnVerdict::Accepted {
        nullifier,
        next_commit,
        deltas,
    } = turn.verdict
    else {
        panic!("signed resume was not accepted");
    };
    assert_eq!(nullifier, pre.root());
    assert_eq!(next_commit, expected.root());
    assert!(deltas.is_empty());
    let after = client.query_state().unwrap();
    assert_eq!(after.bushel_log_head, turn.log_head);
    assert_eq!(after.bushel_log_len, before.bushel_log_len + 1);
    drop(server);

    let cold = Spined::open(&journal).unwrap();
    let head = cold.journal_head();
    cold.checkpoint().unwrap();
    drop(cold);
    let (server, mut client) = connect(&dir.0);
    let done = client
        .query_agent(bushel, INSTANCE, &hole)
        .unwrap()
        .unwrap();
    assert_eq!(done.boundary, expected.root());
    assert_eq!(done.spent, 0);
    assert!(!done.pending);
    assert_eq!(done.parked_output, None);
    assert_eq!(client.query_state().unwrap(), after);
    drop(server);
    assert_eq!(Spined::open(&journal).unwrap().journal_head(), head);
}
