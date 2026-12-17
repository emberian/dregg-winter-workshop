//! Whole episodes on the engine's four-layer synthetic model, and one on
//! the registered Bonsai weights for a host that has them.
use super::*;
use crate::bonsai_engine::synth_bonsai_model;
use dreggference_wire::tab_voucher::{
    merkle::{keccak256_block104 as keccak, MerklePaywordVerifier, MerkleSegment},
    vault::{channel_payer, channel_seg_id, ledger_vault_id, release_commitment},
};
use panzk_zkvm::{
    commons_mind::{
        constitution_digest, sealed_inbox_root, CognitionSubstrate, ConstitutionMode,
        KeylessVaultTreasury, NotaryAccessStructure, VerifiedBeacon, COMMONS_SPEND_BIT,
    },
    prefix_umem::BitPrefix,
};
use panzk_zktls::threshold_notary::NotaryCommittee;

const SETTLE: [u8; 32] = [0xA1; 32];
const OWNER: [u8; 32] = [0xB2; 32];
const NONCE: [u8; 32] = [0xC3; 32];
const BOND: [u8; 32] = [0x99; 32];
const KEEPER: PrincipalId = 777;

/// An agent with 1000 in its vault, 990 of it floor, and 9 to spend per
/// epoch, whose constitution and genesis cortex are the given tokens.
fn genesis(weights: &OpenModel, constitution: &[u32], cortex: &[u32]) -> OpenAgent {
    let treasury = KeylessVaultTreasury {
        settle_dom: SETTLE,
        vault_owner_pda: OWNER,
        vault_nonce: NONCE,
        asset_mint: [0; 32],
        asset_decimals: 9,
    };
    let spec = CommonsMindSpec {
        bushel_id: 9,
        instance_id: 1,
        constitution_digest: constitution_digest(constitution),
        constitution_mode: ConstitutionMode::Immutable,
        initial_substrate: CognitionSubstrate::OpenWeights,
        floor_prefix: BitPrefix::from_bits([false]),
        extension_prefix: BitPrefix::from_bits([true]),
        max_epoch_spend: 9,
        floor_reserve: 990,
        min_mail_gas: 1,
        dormancy_eras: 8,
        min_lease_bond: 10,
        notary_committee: NotaryCommittee::new(2, vec![[1; 50], [2; 50], [3; 50]]).unwrap(),
        frontier_access: NotaryAccessStructure::TeeAndCommittee {
            min_tees_of_m: (2, 3),
            committee_t_of_n: (2, 3),
        },
        successor_reaffirmations_k: 3,
        deprecation_window_eras: 2,
        min_worker_bond: 100,
        treasury,
        open_weights: weights.pin(65_536, 3, 6),
        tool_plan: None,
    };
    spec.validate().unwrap();
    let vault = UserVault::opened(OWNER, NONCE, [0; 32], 9, SETTLE, 1000, [0, 0]).unwrap();
    let tree = PrefixRadixUmem::branch(
        floor_page(cortex, 10),
        PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
            carrier_digest: [0x22; 50],
        }),
    );
    OpenAgent {
        state: CommonsMindState::new(&spec, tree.root(), 0, vault.free_balance, 0),
        spec,
        vault,
        tree,
        constitution: constitution.to_vec(),
        cortex: cortex.to_vec(),
        floor_log_words: 10,
    }
}

fn anchor(mail: &[Vec<u32>], seal_slot: u64, beacon: u8) -> HostInboxAnchor {
    HostInboxAnchor {
        sealed_inbox_root: sealed_inbox_root(mail),
        seal_slot,
        beacon: Some(VerifiedBeacon {
            slot: seal_slot + 1,
            value: [beacon; 32],
        }),
    }
}

fn evidence(step: &mut KeeperStepBundle) -> (&mut Vec<u32>, &mut Vec<Vec<u8>>) {
    match &mut step.cognition {
        CognitionEvidence::DreggWorkerScanSlash {
            thought, receipts, ..
        } => (thought, receipts),
        _ => unreachable!(),
    }
}

fn refusal(result: Result<Accepted, CommonsMindError>) -> String {
    match result {
        Ok(_) => panic!("step was accepted"),
        Err(e) => e.to_string(),
    }
}

#[test]
fn mail_is_sealed_thought_about_paid_for_and_kept() {
    let weights = OpenModel::new(synth_bonsai_model(false, &mut 0x57A9_1ED1)).unwrap();
    let key = ReceiptPqKey::from_xi(&[8; 32]);
    let workers = BTreeMap::from([(BOND, (*key.pk(), 100))]);
    let worker = OpenWorker {
        weights: &weights,
        key: &key,
    };
    let recomputing = OpenHost {
        workers: &workers,
        weights: Some(&weights),
    };
    let reading = OpenHost {
        workers: &workers,
        weights: None,
    };
    let constitution = [7u32, 8, 21];
    let mut agent = genesis(&weights, &constitution, &[1, 2]);
    let spec = agent.spec.clone();

    // Mail arrives with its own gas. The host seals it, then reads a beacon.
    agent.state.fund_mail_gas(3).unwrap();
    let mail = vec![vec![9u32, 10, 11], vec![40]];
    let inbox = anchor(&mail, 10, 0x88);
    let gas = WakeupKind::ExternalMail { mail_gas_escrow: 3 };
    let before = (agent.vault, agent.state.anchor(inbox));
    let mut step = agent
        .keeper_step(&worker, BOND, KEEPER, &inbox, &mail, gas, 0, 2, None)
        .unwrap();
    let (thought, receipts) = {
        let (t, r) = evidence(&mut step);
        (t.clone(), r.clone())
    };
    assert_eq!((thought.len(), receipts.len()), (2, 2));
    assert!(receipts.iter().all(|r| r.len() == 2732));

    // Another beacon is another seed: the same worker signs other receipts,
    // and those are not evidence for the beacon the host read.
    let other = anchor(&mail, 10, 0x89);
    let mut rerolled = agent
        .keeper_step(&worker, BOND, KEEPER, &other, &mail, gas, 0, 2, None)
        .unwrap();
    assert_ne!(evidence(&mut rerolled).1, &receipts);
    assert!(refusal(agent.apply(&recomputing, inbox, &rerolled)).contains("beacon"));
    let mut transplanted = step.clone();
    *evidence(&mut transplanted).1 = evidence(&mut rerolled).1.clone();
    let lease = refusal(agent.apply(&reading, inbox, &transplanted));
    assert!(lease.contains("wrong lease") || lease.contains("wrong token"), "{lease}");

    // A worker that signs a token the weights do not give. A host that only
    // reads accepts its signature; one that holds the weights names the
    // receipt. Either way the signed receipt stays as evidence.
    let wrong = (thought[1] + 1) % weights.vocab() as u32;
    let mut misreported = step.clone();
    {
        let (t, r) = evidence(&mut misreported);
        t[1] = wrong;
        r[1] = open::resigned_with_token(&r[1], &key, wrong);
    }
    let cortex_wrong = next_cortex(&agent.cortex, &[thought[0], wrong], 6);
    let post = agent
        .tree
        .set_at(&spec.floor_prefix, floor_page(&cortex_wrong, 10))
        .unwrap();
    misreported.post_tree_root = post.root();
    misreported.blind_frame =
        BlindFrameSpine::of_step(spec.target(), &spec.floor_prefix, &agent.tree, &post, None)
            .unwrap();
    let named = refusal(agent.apply(&recomputing, inbox, &misreported));
    assert!(named.contains("replay receipt 1 is not what the weights give"), "{named}");
    misreported
        .validate_envelope(&spec, &before.0, &before.1, &reading)
        .unwrap();

    // A thought whose token was changed after signing, a receipt under
    // another key, and a worker below the bond are refused by any host.
    let mut edited = misreported.clone();
    evidence(&mut edited).1[1] = receipts[1].clone();
    assert!(refusal(agent.apply(&reading, inbox, &edited)).contains("receipt 1: wrong token"));
    let stranger = ReceiptPqKey::from_xi(&[9; 32]);
    let strangers = BTreeMap::from([(BOND, (*stranger.pk(), 100))]);
    let unknown_key = OpenHost {
        workers: &strangers,
        weights: None,
    };
    assert!(refusal(agent.apply(&unknown_key, inbox, &step)).contains("receipt 0: wrong signature"));
    let poor = BTreeMap::from([(BOND, (*key.pk(), 99))]);
    let underbonded = OpenHost {
        workers: &poor,
        weights: None,
    };
    assert!(refusal(agent.apply(&underbonded, inbox, &step)).contains("bond is below"));
    assert_eq!(agent.state.episode_seq(), 0);

    // The step itself. A mail turn spends one unit of escrowed gas and
    // nothing of the vault, and the thought is now the end of the cortex.
    let accepted = agent.apply(&recomputing, inbox, &step).unwrap();
    assert!(accepted.channel.is_none());
    assert_eq!((accepted.keeper_fee, agent.vault.free_balance), (0, 1000));
    assert_eq!((agent.state.mail_gas_escrow, agent.state.epoch_spent()), (2, 0));
    assert_eq!(agent.cortex, [&[1, 2][..], &thought[..]].concat());
    assert_eq!(agent.state.current_tree_root(), &step.post_tree_root);
    assert_eq!(agent.tree.root(), step.post_tree_root);
    assert!(refusal(agent.apply(&recomputing, inbox, &step)).contains("episode sequence"));

    // The kept step is the receipt of the episode: a reader with the state
    // and vault as they were verifies it again, with or without weights.
    for host in [&reading, &recomputing] {
        step.validate_envelope(&spec, &before.0, &before.1, host)
            .unwrap();
    }

    // The agent thinks again on its own account. The keeper prepares a
    // channel from the vault to the worker for at most three tokens at two
    // each, asks for two, recomputes them, and releases two ticks.
    agent.state.schedule_self_wakeup().unwrap();
    let quiet = anchor(&[], 12, 0x90);
    let vault_id = ledger_vault_id(&SETTLE, &OWNER, &NONCE, keccak);
    let channel_id = agent.vault.next_channel_id(&[7; 24]).unwrap();
    let (mut payer, seg_root) =
        channel_payer(&SETTLE, &vault_id, &channel_id, 4, 1, 3, [0x77; 32]).unwrap();
    let release = [0x5A; 32];
    let terms = ChannelTerms {
        channel_id,
        payee: [0xE7; 32],
        seg_root,
        release_commit: release_commitment(&vault_id, &channel_id, &release, keccak),
        split_recipient: [0; 32],
        unit_price: 2,
        cap_ticks: 3,
        split_bps: 0,
        log2_len: 4,
        log2_chains: 1,
    };
    let wake = WakeupKind::SelfScheduledWakeup;
    let paid = agent
        .keeper_step(&worker, BOND, KEEPER, &quiet, &[], wake, 7, 2, Some(terms))
        .unwrap();
    let before = (agent.vault, agent.state.anchor(quiet));
    paid.validate_envelope(&spec, &before.0, &before.1, &recomputing)
        .unwrap();
    let segment = MerkleSegment {
        tab_id: vault_id,
        seg_id: channel_seg_id(&SETTLE, &vault_id, &channel_id, keccak),
        seg_root,
        log2_len: 4,
        log2_chains: 1,
        cap_ticks: 3,
    };
    let mut payee = MerklePaywordVerifier::new(segment, channel_id, 2).unwrap();
    let ticks = payer.advance_by(2).unwrap();
    payee
        .verify_tick_with_path(&ticks.frame, ticks.path())
        .unwrap();

    // The host accepts: six are reserved for the worker, one leaves for the
    // keeper, and the keeper holds units [0, 7) of the epoch's grant.
    let accepted = agent.apply(&recomputing, quiet, &paid).unwrap();
    assert_eq!(accepted.keeper_fee, 1);
    assert_eq!(
        (agent.vault.free_balance, agent.vault.reserved_balance),
        (993, 6)
    );
    assert_eq!((agent.state.epoch_spent(), agent.state.agent_treasury), (7, 993));
    let grant = accepted.check.spend_grant(&spec, &paid).unwrap();
    assert_eq!((grant.holder, grant.offset, grant.cap), (KEEPER, 0, 7));
    assert!(grant.attenuates(&spec.epoch_grant(0)) && grant.permits(COMMONS_SPEND_BIT));

    // The worker settles its two ticks with its release secret. It is paid
    // four and the unused third token's two return to the vault.
    let mut channel = accepted.channel.unwrap();
    let voucher = payee.cold_voucher().unwrap();
    let settled = agent
        .vault
        .settle(
            &vault_id,
            &mut channel,
            voucher.tick,
            &voucher.preimage,
            voucher.path(),
            Some(&release),
            0,
            keccak,
        )
        .unwrap();
    assert_eq!((settled.ticks, settled.paid, settled.released), (2, 4, Some(2)));
    assert_eq!(
        (agent.vault.free_balance, agent.vault.reserved_balance, agent.vault.open_channels),
        (995, 0, 0)
    );

    // The epoch has two units left and the vault five above its floor.
    // Three more is over the cap. After the epoch rolls, six is under the
    // new cap and would leave the vault below its floor.
    agent.state.schedule_self_wakeup().unwrap();
    let later = anchor(&[], 14, 0x91);
    let ask = |agent: &OpenAgent, spend| {
        agent
            .keeper_step(&worker, BOND, KEEPER, &later, &[], wake, spend, 1, None)
            .unwrap()
    };
    let over = refusal(agent.apply(&recomputing, later, &ask(&agent, 3)));
    assert!(over.contains("epoch spend cap exceeded: 7 + 3 > 9"), "{over}");
    agent.state.roll_epoch(1).unwrap();
    let under = refusal(agent.apply(&recomputing, later, &ask(&agent, 6)));
    assert!(under.contains("floor reserve breach: 989 < 990"), "{under}");
    let last = ask(&agent, 5);
    let accepted = agent.apply(&recomputing, later, &last).unwrap();
    assert_eq!((accepted.keeper_fee, agent.vault.free_balance), (5, 990));
    let grant = accepted.check.spend_grant(&spec, &last).unwrap();
    assert_eq!((grant.offset, grant.cap, grant.expiry_era), (0, 5, 1));
    // Seven tokens of cortex by now, kept to the newest six.
    assert_eq!(agent.cortex.len(), 6);
}

/// The same episode on the registered Bonsai 2B weights, on the CPU.
///
/// ```text
/// DREGG_BONSAI_2B_GGUF=/path/to/Ternary-Bonsai-2-2B-PTQ1_0.gguf \
///   cargo test --locked -p dreggference-node --lib -- \
///   open_agent::tests::registered_bonsai_thinks_about_its_mail --ignored --nocapture
/// ```
#[test]
#[ignore = "requires pinned DREGG_BONSAI_2B_GGUF"]
fn registered_bonsai_thinks_about_its_mail() {
    use crate::paid_service::{PaidModel, BONSAI_2B};

    dark_3pc_core::par::set_num_threads(2);
    let path = std::path::PathBuf::from(std::env::var_os("DREGG_BONSAI_2B_GGUF").unwrap());
    let weights = OpenModel::new(PaidModel::load(&path).unwrap().into_weights()).unwrap();
    // The pin an agent names is the one the funded market sells.
    let pin = weights.pin(65_536, 3, 6);
    assert_eq!((pin.plan, pin.model), (BONSAI_2B.plan, BONSAI_2B.commitment));
    let key = ReceiptPqKey::from_xi(&[8; 32]);
    let workers = BTreeMap::from([(BOND, (*key.pk(), 100))]);
    let worker = OpenWorker {
        weights: &weights,
        key: &key,
    };
    let recomputing = OpenHost {
        workers: &workers,
        weights: Some(&weights),
    };
    let mut agent = genesis(&weights, &[760, 6511], &[314]);
    agent.state.fund_mail_gas(1).unwrap();
    let mail = vec![vec![9338u32, 369]];
    let inbox = anchor(&mail, 10, 0x88);
    let gas = WakeupKind::ExternalMail { mail_gas_escrow: 1 };
    let started = std::time::Instant::now();
    let step = agent
        .keeper_step(&worker, BOND, KEEPER, &inbox, &mail, gas, 0, 2, None)
        .unwrap();
    let thought_s = started.elapsed().as_secs_f64();
    let started = std::time::Instant::now();
    agent.apply(&recomputing, inbox, &step).unwrap();
    println!(
        "cortex {:?}; worker {thought_s:.2} s, host recompute {:.2} s",
        agent.cortex,
        started.elapsed().as_secs_f64()
    );
    assert_eq!(agent.cortex.len(), 3);
}

/// A thought bought as an open run reads back as the same evidence the in-process worker gives:
/// the receipts an operator signs with the episode's lease and fixed draws are the ones
/// `OpenWorker::think` signs, and a keeper refuses receipts of another episode or step.
#[test]
fn a_thought_bought_as_an_open_run_is_the_episode_s_evidence() {
    let weights = OpenModel::new(synth_bonsai_model(false, &mut 0x57A9_1ED1)).unwrap();
    let key = ReceiptPqKey::from_xi(&[8; 32]);
    let workers = BTreeMap::from([(BOND, (*key.pk(), 100))]);
    let worker = OpenWorker { weights: &weights, key: &key };
    let recomputing = OpenHost { workers: &workers, weights: Some(&weights) };
    let mut agent = genesis(&weights, &[7u32, 8, 21], &[1, 2]);
    agent.state.fund_mail_gas(3).unwrap();
    let mail = vec![vec![9u32, 10, 11], vec![40]];
    let inbox = anchor(&mail, 10, 0x88);
    let gas = WakeupKind::ExternalMail { mail_gas_escrow: 3 };

    // The order the agent places, served here by the same weights under the order's own lease,
    // prompt, temperature and nonces, as a market operator serves an open run.
    let episode = agent.episode(&inbox, &mail).unwrap();
    let order = agent.open_run(&episode, 2);
    let run = OpenRun {
        model: &weights.model,
        pin: weights.pin,
        prompt: &order.tokens,
        temperature: order.temperature_q16,
        lease: order.lease,
    };
    let (_, receipts) = run.issue(2, |step| order.draws[step as usize], &key).unwrap();
    let bought = BoughtThought { receipts: receipts.clone(), worker: *key.pk() };
    let direct = agent.keeper_step(&worker, BOND, KEEPER, &inbox, &mail, gas, 0, 2, None).unwrap();
    let step = agent.keeper_step(&bought, BOND, KEEPER, &inbox, &mail, gas, 0, 2, None).unwrap();
    assert_eq!(step, direct);
    agent.apply(&recomputing, inbox, &step).unwrap();

    // Receipts of another episode, out of order, or too few, are not this thought.
    let other = agent.episode(&anchor(&mail, 10, 0x89), &mail).unwrap();
    let elsewhere = BoughtThought { receipts: run_receipts(&weights, &key, &agent.open_run(&other, 2)), worker: *key.pk() };
    assert!(elsewhere.think(&agent.spec, &episode.canonical, &episode.seed, &episode.prompt, 2).is_err());
    let swapped = BoughtThought { receipts: vec![receipts[1].clone(), receipts[0].clone()], worker: *key.pk() };
    assert!(swapped.think(&agent.spec, &episode.canonical, &episode.seed, &episode.prompt, 2).is_err());
    assert!(bought.think(&agent.spec, &episode.canonical, &episode.seed, &episode.prompt, 3).is_err());
}

fn run_receipts(weights: &OpenModel, key: &ReceiptPqKey, order: &OpenRunOrder) -> Vec<Vec<u8>> {
    OpenRun {
        model: &weights.model,
        pin: weights.pin,
        prompt: &order.tokens,
        temperature: order.temperature_q16,
        lease: order.lease,
    }
    .issue(order.draws.len(), |step| order.draws[step as usize], key)
    .unwrap()
    .1
}

/// An agent whose constitution pins the Lean-emitted integer model takes a step on a proof: the
/// keeper proves the thought, the host holds the model file and checks one certificate, and no
/// worker or bond appears anywhere in the step.
#[test]
fn a_thought_is_kept_on_its_proof_with_no_worker() {
    use panzk_zkvm::commons_mind::proved_pin;
    let path = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../dsig-v2/crates/dsig-hypergraph/descriptors/clear_infer_nano.dsig.cbor"
    );
    let model = clear_infer::Model::load_pinned(
        &std::fs::read(path).unwrap(),
        clear_infer::CLEAR_INFER_NANO_PIN,
    )
    .unwrap();
    // The spec of `genesis` with the integer model's pin: two prompt tokens, three of thought.
    let weights = OpenModel::new(synth_bonsai_model(false, &mut 0x57A9_1ED1)).unwrap();
    let mut agent = genesis(&weights, &[7], &[]);
    agent.spec.open_weights = proved_pin(&model, 65_536, 3, 6);
    agent.state = CommonsMindState::new(&agent.spec, agent.tree.root(), 0, agent.vault.free_balance, 0);
    agent.state.fund_mail_gas(3).unwrap();
    let mail = vec![vec![9u32]];
    let inbox = anchor(&mail, 10, 0x88);
    // The first episode answers mail: its gas comes from the mail escrow, nothing from the vault.
    let step = agent
        .keeper_step_proved(&model, KEEPER, &inbox, &mail, WakeupKind::ExternalMail { mail_gas_escrow: 3 }, 0, 3)
        .unwrap();
    let CognitionEvidence::OpenWeightsProved { thought, certificate, .. } = &step.cognition else {
        unreachable!()
    };
    let (thought, certificate_len) = (thought.clone(), certificate.len());
    assert_eq!(thought.len(), 3);
    let host = ProvedHost { model: &model };

    // A step that lists another thought with the same certificate is refused and changes nothing.
    let mut other = step.clone();
    if let CognitionEvidence::OpenWeightsProved { thought, .. } = &mut other.cognition {
        thought[2] = (thought[2] + 1) % 16;
    }
    let before = (agent.cortex.clone(), agent.vault.free_balance, *agent.state.current_tree_root());
    assert!(agent.apply(&host, inbox, &other).is_err());
    assert_eq!((agent.cortex.clone(), agent.vault.free_balance, *agent.state.current_tree_root()), before);
    // A host that reads signed replay has nothing to read in a proved step.
    let workers = BTreeMap::new();
    let replay_host = OpenHost { workers: &workers, weights: Some(&weights) };
    assert!(agent.apply(&replay_host, inbox, &step).is_err());

    let accepted = agent.apply(&host, inbox, &step).unwrap();
    assert_eq!(agent.cortex, thought);
    assert!(accepted.channel.is_none());
    assert_eq!((accepted.keeper_fee, agent.vault.free_balance, agent.state.mail_gas_escrow), (0, 1000, 2));
    eprintln!("proved thought {thought:?}: certificate {certificate_len} B");
}
