//! The fill adapter holds the checked Ethereum head. Its upgrade authority
//! anchors a head at a bootstrap it trusts (op 9); anyone seals a sync
//! committee (op 10) and advances the head with a light-client step the
//! program checks in full (op 12): SSZ openings, the BLS aggregate through
//! the SIMD-0388 syscalls, and Lean's compiled admission decision. No
//! built-in is installed; the VM enables only the BLS12-381 syscall feature
//! beyond LiteSVM's defaults, as Devnet does (activated at slot 457,488,000).
use checkpoint_relay::ethereum::{self as eth, onchain, Anchor, Network};
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use dreggference_sdk::spine_vault::origin::adapter::ethereum;
use dreggference_wire::solana_fill::{
    evidence::{Checkpoint, ETH_FINAL, ETH_HEAD_BYTES, ETH_PENDING},
    SolanaFillLane,
};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_program_runtime::__private::InstructionError;
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

const MAINNET: &[u8] = include_bytes!("../../../../../consensus/research/eth/mainnet.json");
const SEPOLIA: &[u8] =
    include_bytes!("../../../../../consensus/research/eth/sepolia-2026-12-17.json");

/// A VM with the BLS12-381 syscalls on.
pub fn vm() -> LiteSVM {
    let mut features = agave_feature_set::FeatureSet::default();
    features.activate(&agave_feature_set::enable_bls12_381_syscall::id(), 0);
    LiteSVM::new().with_feature_set(features)
}

fn key(adapter: Address, role: &[u8]) -> Keypair {
    let seed: [u8; 32] = Sha256::new()
        .chain_update(adapter)
        .chain_update(role)
        .finalize()
        .into();
    Keypair::new_from_array(seed)
}

/// The test's fixed head account for this adapter.
pub fn head(adapter: Address) -> Address {
    key(adapter, b"head").pubkey()
}

/// LiteSVM installs programs without an upgrade authority. Record one, as a
/// deployment's `solana program deploy` does.
fn authority(vm: &mut LiteSVM, adapter: Address) -> Keypair {
    let owner = key(adapter, b"upgrade authority");
    let (programdata, _) = Address::find_program_address(
        &[adapter.as_ref()],
        &dreggference_sdk::loader_program_address(),
    );
    let mut account = vm.get_account(&programdata).expect("adapter program data");
    if account.data[12] == 0 {
        account.data[12] = 1;
        account.data[13..45].copy_from_slice(owner.pubkey().as_ref());
        vm.set_account(programdata, account).unwrap();
        vm.airdrop(&owner.pubkey(), 1_000_000_000).unwrap();
    }
    owner
}

pub(super) fn tx(
    vm: &mut LiteSVM,
    ixs: &[Instruction],
    keys: &[&Keypair],
) -> Result<(), TransactionError> {
    vm.expire_blockhash();
    let tx = build_zk_tx_v1(
        ixs,
        &keys[0].pubkey(),
        keys,
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    assert!(tx.message.serialize().len() + tx.signatures.len() * 64 <= 4096);
    vm.send_transaction(tx).map(|_| ()).map_err(|e| e.err)
}

fn refused(result: Result<(), TransactionError>, code: u32) {
    assert!(
        matches!(result,Err(TransactionError::InstructionError(_,InstructionError::Custom(n))) if n == code),
        "{result:?}"
    );
}

fn lane(spine: [u8; 32], p: &Checkpoint) -> [u8; 92] {
    let mut l = [0; 92];
    l[..32].copy_from_slice(&spine);
    l[32..40].copy_from_slice(&p.chain_id.to_be_bytes());
    l[40..60].copy_from_slice(&p.vault);
    l[60..].copy_from_slice(&p.code_hash);
    l
}

/// Anchor the adapter's head at `bootstrap` (a beacon API light-client
/// bootstrap) under `pin`, for this lane policy.
fn install(
    vm: &mut LiteSVM,
    adapter: Address,
    pin: Anchor,
    bootstrap: &Value,
    spine: [u8; 32],
    policy: Checkpoint,
) -> Address {
    let owner = authority(vm, adapter);
    let account = key(adapter, b"head");
    let data = onchain::anchor(&lane(spine, &policy), bootstrap, pin).unwrap();
    let ixs = ethereum::anchor(adapter, owner.pubkey(), account.pubkey(), &data, |n| {
        vm.minimum_balance_for_rent_exemption(n)
    });
    // Only the upgrade authority anchors.
    let other = Keypair::new();
    vm.airdrop(&other.pubkey(), 1_000_000_000).unwrap();
    let mut wrong = ixs[1].clone();
    wrong.accounts[0].pubkey = other.pubkey();
    let mut copy = vm.clone();
    tx(&mut copy, &ixs[..1], &[&owner, &account]).unwrap();
    assert!(tx(&mut copy, &[wrong], &[&other]).is_err());
    tx(vm, &ixs, &[&owner, &account]).unwrap();
    let address = account.pubkey();
    assert_eq!(&vm.get_account(&address).unwrap().data[..8], ETH_PENDING);
    address
}

fn local() -> Network {
    Network {
        genesis: LOCAL_GENESIS,
        ..Network::MAINNET
    }
}

/// The current head as the adapter holds it, as an anchor for the next step.
fn current(vm: &LiteSVM, head: &Address, network: Network) -> Anchor {
    let d = vm.get_account(head).unwrap().data;
    Anchor {
        beacon: d[132..164].try_into().unwrap(),
        slot: u64::from_be_bytes(d[164..172].try_into().unwrap()),
        observed: u64::from_be_bytes(d[204..212].try_into().unwrap()),
        network,
    }
}

fn seal(vm: &mut LiteSVM, adapter: Address, keys: &[u8]) -> Address {
    let payer = Keypair::new();
    vm.airdrop(&payer.pubkey(), 2_000_000_000).unwrap();
    let account = Keypair::new();
    let (page, seal) = ethereum::committee(adapter, payer.pubkey(), account.pubkey(), keys, |n| {
        vm.minimum_balance_for_rent_exemption(n)
    })
    .unwrap();
    for packet in &page.upload {
        tx(vm, packet, &[&payer, &account]).unwrap();
    }
    tx(vm, &[seal], &[&payer, &account]).unwrap();
    account.pubkey()
}

/// Seal the committees a step needs, stage it, and advance the head. The
/// step is encoded against `pin`, normally the head as it stands.
fn send_step(
    vm: &mut LiteSVM,
    adapter: Address,
    head: Address,
    pin: Anchor,
    evidence: &[u8],
    target: [u8; 32],
    edit: &dyn Fn(&mut [u8]),
) -> Result<(), TransactionError> {
    let mut step = onchain::advance(pin, evidence).expect("a capture that checks natively");
    let committees: Vec<_> = step
        .committees
        .iter_mut()
        .map(|keys| {
            edit(keys);
            seal(vm, adapter, keys)
        })
        .collect();
    let payer = Keypair::new();
    vm.airdrop(&payer.pubkey(), 2_000_000_000).unwrap();
    let pages: Vec<_> = (0..ethereum::page_count(step.update.len()).unwrap())
        .map(|_| Keypair::new())
        .collect();
    let ids: Vec<_> = pages.iter().map(Signer::pubkey).collect();
    let (staged, write) = ethereum::stage(
        adapter,
        payer.pubkey(),
        head,
        &committees,
        &ids,
        &step.update,
        target,
        |n| vm.minimum_balance_for_rent_exemption(n),
    )
    .unwrap();
    for (page, signer) in staged.iter().zip(&pages) {
        for packet in &page.upload {
            tx(vm, packet, &[&payer, signer]).unwrap();
        }
    }
    vm.expire_blockhash();
    let t = build_zk_tx_v1(
        &[write],
        &payer.pubkey(),
        &[&payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    let result = vm.send_transaction(t);
    match &result {
        Ok(meta) => eprintln!(
            "light-client step: {} bytes, {} committee(s), {} compute units",
            step.update.len(),
            committees.len(),
            meta.compute_units_consumed
        ),
        Err(failed) => eprintln!(
            "light-client step refused after {} compute units: {:?}",
            failed.meta.compute_units_consumed, failed.err
        ),
    }
    for (page, signer) in staged.into_iter().zip(&pages) {
        tx(vm, &[page.close], &[&payer, signer]).unwrap();
    }
    result.map(|_| ()).map_err(|e| e.err)
}

fn publish(
    vm: &mut LiteSVM,
    adapter: Address,
    head: Address,
    network: Network,
    evidence: &[u8],
    target: [u8; 32],
) -> Result<(), TransactionError> {
    let pin = current(vm, &head, network);
    send_step(vm, adapter, head, pin, evidence, target, &|_| {})
}

fn trace(name: &str, chain: &[&[u8]]) {
    if let Some(dir) = std::env::var_os("DWW_FINALITY_TRACE") {
        use std::io::Write;
        let mut out = std::fs::File::create_new(std::path::PathBuf::from(dir).join(name)).unwrap();
        for pair in chain.windows(2) {
            for image in pair {
                out.write_all(&image[..ETH_HEAD_BYTES]).unwrap();
            }
        }
        out.sync_all().unwrap();
    }
}

fn adapter_so() -> std::path::PathBuf {
    std::env::var_os("DREGG_FILL_ADAPTER_SO")
        .map(Into::into)
        .unwrap_or_else(|| {
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../dreggference-fill-adapter/target/deploy/dreggference_fill_adapter.so")
        })
}

fn loaded() -> (LiteSVM, Address) {
    let mut v = vm();
    let adapter = Address::new_unique();
    v.add_program_from_file(adapter, adapter_so()).unwrap();
    (v, adapter)
}

/// Ethereum Sepolia, captured today: anchor the head at the bootstrap the
/// capture opens, dated at capture time, and advance it with the finality
/// update served at that moment.
#[test]
#[ignore = "requires the fill adapter SBF binary (DREGG_FILL_ADAPTER_SO)"]
fn sepolia_capture_advances_the_head_on_chain() {
    let (mut vm, adapter) = loaded();
    let d: Value = serde_json::from_slice(SEPOLIA).unwrap();
    let root = hex::decode("a2949c336ef7afdec35c5856885977562dfc569fd57184915bb1c72c1fef15f9")
        .unwrap()
        .try_into()
        .unwrap();
    let pin = Anchor::dated(Network::SEPOLIA, root, 11_812_896, 1_797_497_691).unwrap();
    let policy = Checkpoint {
        chain_id: 11_155_111,
        vault: [9; 20],
        code_hash: [10; 32],
        block_hash: [0; 32],
    };
    let head = install(&mut vm, adapter, pin, &d["bootstrap"], [8; 32], policy);
    let initial = vm.get_account(&head).unwrap();
    let target: [u8; 32] = eth::finalized(pin, SEPOLIA).unwrap().block;
    refused(
        publish(&mut vm, adapter, head, Network::SEPOLIA, SEPOLIA, [0; 32]),
        2,
    );
    assert_eq!(vm.get_account(&head).unwrap(), initial);
    let mut corrupt = d.clone();
    corrupt["finality"]["data"]["sync_aggregate"]["sync_committee_signature"] =
        json!(format!("0x{}", "00".repeat(96)));
    assert!(onchain::advance(pin, &serde_json::to_vec(&corrupt).unwrap()).is_err());
    publish(&mut vm, adapter, head, Network::SEPOLIA, SEPOLIA, target).unwrap();
    let after = vm.get_account(&head).unwrap();
    assert_eq!(&after.data[..8], ETH_FINAL);
    assert_eq!(&after.data[40..72], target);
    assert_eq!(&after.data[164..172], &11_813_600u64.to_be_bytes());
    // The same step does not apply twice: its finalized slot is no longer later.
    refused(
        send_step(&mut vm, adapter, head, pin, SEPOLIA, target, &|_| {}),
        1,
    );
    assert_eq!(vm.get_account(&head).unwrap(), after);
}

#[test]
#[ignore = "requires the fill adapter SBF binary (DREGG_FILL_ADAPTER_SO)"]
fn mainnet_attested_execution_is_not_a_finalized_checkpoint() {
    let (mut vm, adapter) = loaded();
    let d: Value = serde_json::from_slice(MAINNET).unwrap();
    let policy = Checkpoint {
        chain_id: 1,
        vault: [9; 20],
        code_hash: [10; 32],
        block_hash: [0; 32],
    };
    let pin = eth::historical_mainnet();
    let head = install(&mut vm, adapter, pin, &d["bootstrap"], [8; 32], policy);
    let initial = vm.get_account(&head).unwrap();
    // Both hashes occur in the same valid, signed 511-participant update.
    let attested = hex::decode("79c0e49d046e4f1c542e108b81cad38d611da4005c68acff01a93ea9a52e591a")
        .unwrap()
        .try_into()
        .unwrap();
    let finalized = hex::decode("86df9345961b5da27d7f75a1db0d95f1d04e2c28d6aaaf9d6d6c34da695054b3")
        .unwrap()
        .try_into()
        .unwrap();
    refused(
        publish(&mut vm, adapter, head, Network::MAINNET, MAINNET, attested),
        2,
    );
    assert_eq!(vm.get_account(&head).unwrap(), initial);
    publish(&mut vm, adapter, head, Network::MAINNET, MAINNET, finalized).unwrap();
    let published = vm.get_account(&head).unwrap();
    assert_eq!(&published.data[..8], ETH_FINAL);
    assert_eq!(
        Checkpoint::decode(&published.data[40..132]),
        Some(Checkpoint {
            block_hash: finalized,
            ..policy
        })
    );
    assert_eq!(&published.data[164..172], &15_876_128u64.to_be_bytes());
    trace("mainnet.head", &[&initial.data, &published.data]);
}

// Test consensus only. The Osaka execution hash and the SBF's RLP, storage
// and receipt checks are real. The SSZ envelopes below are synthetic. They
// model a private Fulu committee attesting to the captured Anvil headers,
// without claiming the local vault or order exists on Ethereum mainnet.
use blst::min_pk::{AggregatePublicKey, AggregateSignature, SecretKey};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::sync::OnceLock;
type Word = [u8; 32];
const ZERO: Word = [0; 32];
const LOCAL_GENESIS: Word = [0x53; 32];
const FIRST: u64 = 15_867_904;

fn h(left: Word, right: Word) -> Word {
    Sha256::digest([left, right].concat()).into()
}
fn tree(mut leaves: Vec<Word>) -> Word {
    leaves.resize(leaves.len().next_power_of_two(), ZERO);
    while leaves.len() > 1 {
        leaves = leaves
            .as_chunks::<2>()
            .0
            .iter()
            .map(|&[l, r]| h(l, r))
            .collect();
    }
    leaves[0]
}
fn path(mut x: Word, mut index: usize) -> Word {
    while index > 1 {
        x = if index & 1 == 0 {
            h(x, ZERO)
        } else {
            h(ZERO, x)
        };
        index >>= 1;
    }
    x
}
fn enc(x: impl AsRef<[u8]>) -> String {
    format!("0x{}", hex::encode(x))
}
fn key_root(k: [u8; 48]) -> Word {
    let mut padded = [0; 64];
    padded[..48].copy_from_slice(&k);
    Sha256::digest(padded).into()
}
struct Local {
    keys: Vec<SecretKey>,
    committee: Value,
    state: Word,
}
fn local_committee() -> &'static Local {
    static INSTANCE: OnceLock<Local> = OnceLock::new();
    INSTANCE.get_or_init(|| {
        let keys: Vec<_> = (0u32..512)
            .map(|i| {
                SecretKey::key_gen(&Sha256::digest(i.to_le_bytes()), b"private exercise").unwrap()
            })
            .collect();
        let pks: Vec<_> = keys.iter().map(SecretKey::sk_to_pk).collect();
        let agg = AggregatePublicKey::aggregate(&pks.iter().collect::<Vec<_>>(), true)
            .unwrap()
            .to_public_key()
            .to_bytes();
        let leaves = pks.iter().map(|p| key_root(p.to_bytes())).collect();
        let root = h(tree(leaves), key_root(agg));
        let committee = json!({
            "pubkeys": pks.iter().map(|p| enc(p.to_bytes())).collect::<Vec<_>>(),
            "aggregate_pubkey": enc(agg)
        });
        Local {
            keys,
            committee,
            state: path(root, 86),
        }
    })
}
fn header(slot: u64, block: Word, state: Word) -> (Value, Word) {
    let mut payload = vec![ZERO; 17];
    payload[4] = tree(vec![ZERO; 8]); // 256-byte logs bloom
    payload[10] = h(ZERO, ZERO); // empty extra_data
    payload[12] = block;
    let body = path(tree(payload), 25);
    let mut n = ZERO;
    n[..8].copy_from_slice(&slot.to_le_bytes());
    let root = tree(vec![n, ZERO, ZERO, state, body]);
    let zero = enc(ZERO);
    (
        json!({
            "beacon":{"slot":slot.to_string(),"proposer_index":"0","parent_root":zero,
                "state_root":enc(state),"body_root":enc(body)},
            "execution":{"parent_hash":zero,"fee_recipient":enc([0;20]),"state_root":zero,"receipts_root":zero,
             "logs_bloom":enc([0;256]),"prev_randao":zero,"block_number":"0","gas_limit":"0","gas_used":"0","timestamp":"0",
             "extra_data":"0x","base_fee_per_gas":"0","block_hash":enc(block),"transactions_root":zero,"withdrawals_root":zero,
             "blob_gas_used":"0","excess_blob_gas":"0"},
            "execution_branch":vec![&zero;4]
        }),
        root,
    )
}

fn bootstrap(slot: u64, block: Word) -> Value {
    let c = local_committee();
    json!({"version":"fulu","data":{"header":header(slot, block, c.state).0,
        "current_sync_committee":c.committee,"current_sync_committee_branch":vec![enc(ZERO);6]}})
}

/// Runtime digest of the vault that the recorded evidence ran against.
#[allow(dead_code)] // this file is a module of two test targets; one does not call it
pub fn recorded_vault() -> Word {
    let approved =
        include_bytes!("../../../dreggference-wire/tests/fixtures/solana-fill-evidence/pin.bin");
    Checkpoint::decode(approved).unwrap().code_hash
}

/// Runtime digest of the vault bytecode on disk, which freshly generated evidence runs.
#[allow(dead_code)] // this file is a module of two test targets; one does not call it
pub fn emitted_vault() -> Word {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../evm/artifacts/DreggFiVault.bin");
    dsig_field::keccak::keccak256(&std::fs::read(path).unwrap())
}

/// Anchor the adapter's head for a lane under the private test committee. `code_hash` is the
/// digest of the vault runtime that the evidence to come was made with. The reservation supplies
/// chain and vault.
pub fn enroll(
    vm: &mut LiteSVM,
    adapter: Address,
    lane: &SolanaFillLane,
    code_hash: Word,
) -> Address {
    let pin = Anchor {
        beacon: header(FIRST, ZERO, local_committee().state).1,
        slot: FIRST,
        observed: FIRST + 512,
        network: local(),
    };
    install(
        vm,
        adapter,
        pin,
        &bootstrap(FIRST, ZERO),
        lane.spine_scope,
        Checkpoint {
            chain_id: lane.chain_id,
            vault: lane.vault,
            code_hash,
            block_hash: ZERO,
        },
    )
}

/// One synthetic update of the private committee: `finalized` at `offset`
/// slots past the head, attested one slot later. The head's own header
/// (slot and block) is the bootstrap it opens.
fn update(prior: &[u8], offset: u64, finalized: Word, attested: Word) -> Vec<u8> {
    let c = local_committee();
    let old = u64::from_be_bytes(prior[164..172].try_into().unwrap());
    let block = prior[40..72].try_into().unwrap();
    let (previous, root) = header(old, block, c.state);
    assert_eq!(root, prior[132..164]);
    let (f, leaf) = header(old + offset, finalized, c.state);
    let (a, att) = header(old + offset + 1, attested, path(leaf, 169));
    let mut version = ZERO;
    version[0] = 6;
    let mut domain = ZERO;
    domain[0] = 7;
    domain[4..].copy_from_slice(&h(version, LOCAL_GENESIS)[..28]);
    let msg = h(att, domain);
    let signatures: Vec<_> = c
        .keys
        .iter()
        .map(|k| k.sign(&msg, b"BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_", &[]))
        .collect();
    let sig = AggregateSignature::aggregate(&signatures.iter().collect::<Vec<_>>(), true)
        .unwrap()
        .to_signature();
    serde_json::to_vec(&json!({
        "bootstrap":{"version":"fulu","data":{"header":previous,"current_sync_committee":c.committee,
            "current_sync_committee_branch":vec![enc(ZERO);6]}},
        "finality":{"version":"fulu","data":{"attested_header":a,"finalized_header":f,
            "finality_branch":vec![enc(ZERO);7],"signature_slot":(old + offset + 2).to_string(),
            "sync_aggregate":{"sync_committee_bits":enc([255;64]),"sync_committee_signature":enc(sig.to_bytes())}}}
    })).unwrap()
}

#[test]
#[ignore = "requires the fill adapter SBF binary (DREGG_FILL_ADAPTER_SO)"]
fn second_update_must_open_the_published_beacon_root() {
    let (mut vm, adapter) = loaded();
    let pin = Anchor {
        beacon: header(FIRST, ZERO, local_committee().state).1,
        slot: FIRST,
        observed: FIRST + 80,
        network: local(),
    };
    let head = install(
        &mut vm,
        adapter,
        pin,
        &bootstrap(FIRST, ZERO),
        [1; 32],
        Checkpoint {
            chain_id: 31337,
            vault: [2; 20],
            code_hash: [3; 32],
            block_hash: ZERO,
        },
    );
    let initial = vm.get_account(&head).unwrap();
    let target = [4; 32];
    publish(
        &mut vm,
        adapter,
        head,
        local(),
        &update(&initial.data, 32, target, [5; 32]),
        target,
    )
    .unwrap();
    let prior = vm.get_account(&head).unwrap();
    // The same signed step checked against a committee whose sealed root
    // is not the head's (one key's x coordinate changed) is refused.
    let target = [7; 32];
    let pin = current(&vm, &head, local());
    refused(
        send_step(
            &mut vm,
            adapter,
            head,
            pin,
            &update(&prior.data, 32, target, [8; 32]),
            target,
            &|keys| keys[47] ^= 1,
        ),
        1,
    );
    assert_eq!(vm.get_account(&head).unwrap(), prior);
    publish(
        &mut vm,
        adapter,
        head,
        local(),
        &update(&prior.data, 32, target, [8; 32]),
        target,
    )
    .unwrap();
    let after = vm.get_account(&head).unwrap();
    trace(
        "succession.head",
        &[&initial.data, &prior.data, &after.data],
    );
    assert_eq!(&after.data[40..72], target);
    assert_eq!(&after.data[164..172], &(FIRST + 64).to_be_bytes());
    // The cutoff is independent of submitted slots and cannot slide with
    // progress: a step past it is refused natively and on chain.
    let stale = current(&vm, &head, local());
    let late = update(&after.data, 32, [10; 32], [11; 32]);
    assert!(onchain::advance(stale, &late).is_err());
    let unbounded = Anchor {
        observed: stale.slot + 64,
        ..stale
    };
    refused(
        send_step(&mut vm, adapter, head, unbounded, &late, [10; 32], &|_| {}),
        1,
    );
    assert_eq!(vm.get_account(&head).unwrap(), after);
}

#[allow(dead_code, reason = "personal harness has no paid trace")]
pub fn write(vm: &mut LiteSVM, adapter: Address, raw: &[u8]) -> Address {
    write_capture(vm, adapter, raw, false)
}

pub fn write_capture(vm: &mut LiteSVM, adapter: Address, raw: &[u8], paid: bool) -> Address {
    let address = head(adapter);
    let old = vm.get_account(&address).unwrap();
    let target = Checkpoint::decode(raw).unwrap().block_hash;
    let evidence = update(&old.data, 32, target, [0xaa; 32]);
    publish(vm, adapter, address, local(), &evidence, target).unwrap();
    let new = vm.get_account(&address).unwrap();
    assert_eq!(&new.data[40..132], raw);
    if paid {
        trace("paid.head", &[&old.data, &new.data]);
        if let Some(dir) = std::env::var_os("DWW_FINALITY_TRACE") {
            use std::io::Write;
            std::fs::File::create_new(std::path::PathBuf::from(dir).join("paid.update"))
                .unwrap()
                .write_all(&evidence)
                .unwrap();
        }
    }
    address
}

/// These are actual, mutually exclusive Osaka block 3 captures.
/// Check each canonical header against its own execution hash, then descend
/// once from each. This distinguishes a competing fork from a later tip.
#[test]
fn captured_siblings() {
    use dreggference_wire::solana_fill::evidence::{
        self,
        history::{execution_header, Cursor},
    };
    macro_rules! fixture {
        ($file:literal) => {
            include_bytes!(concat!(
                "../../../dreggference-wire/tests/fixtures/solana-fill-evidence/",
                $file
            ))
        };
    }
    let fill = fixture!("fill.bin");
    let absence = fixture!("at-expiry.bin");
    let a = Checkpoint::decode(fixture!("pin.bin")).unwrap();
    let b = Checkpoint::decode(fixture!("at-expiry-pin.bin")).unwrap();
    assert_ne!(a.block_hash, b.block_hash);
    assert_eq!(
        Checkpoint {
            block_hash: b.block_hash,
            ..a
        },
        b
    );
    let parent = |pin, proof: &[u8]| {
        Cursor::new(ZERO, pin)
            .advance_at(execution_header(proof).unwrap(), 3, None)
            .unwrap()
            .pin
    };
    assert_eq!(parent(a, fill), parent(b, absence));
    assert!(evidence::verify(&a, fill).is_ok());
    assert_eq!(evidence::verify(&b, fill).unwrap_err(), "untrusted header");
    // The other block has valid account evidence too. It is exactly at
    // expiry, which is still too early for a refund.
    assert_eq!(
        evidence::verify_empty(&b, absence).unwrap_err(),
        "still fillable"
    );
}

/// Install a valid, different finalized block. The desired fill is only
/// attested. The exact same upload and payout must fail on this fork.
#[allow(dead_code, reason = "only the origin harness tests competing branches")]
pub fn optimistic(vm: &mut LiteSVM, adapter: Address, raw: &[u8]) {
    let address = head(adapter);
    let before = vm.get_account(&address).unwrap();
    let target = Checkpoint::decode(raw).unwrap().block_hash;
    let sibling = Checkpoint::decode(include_bytes!(
        "../../../dreggference-wire/tests/fixtures/solana-fill-evidence/at-expiry-pin.bin"
    ))
    .unwrap()
    .block_hash;
    assert_ne!(target, sibling);
    use dreggference_wire::solana_fill::evidence::history::{execution_header, Cursor};
    let parent = Cursor::new(ZERO, Checkpoint::decode(raw).unwrap())
        .advance_at(
            execution_header(include_bytes!(
                "../../../dreggference-wire/tests/fixtures/solana-fill-evidence/fill.bin"
            ))
            .unwrap(),
            3,
            None,
        )
        .unwrap()
        .pin
        .block_hash;
    // A committee signs the fill at height 3 with only its parent finalized.
    let evidence = update(&before.data, 32, parent, target);
    refused(publish(vm, adapter, address, local(), &evidence, target), 2);
    assert_eq!(vm.get_account(&address).unwrap(), before);
    // The subsequent update finalizes the competing height 3. Its own
    // attested payload is the captured child of that fork.
    let child = Checkpoint::decode(include_bytes!(
        "../../../dreggference-wire/tests/fixtures/solana-fill-evidence/empty-pin.bin"
    ))
    .unwrap();
    let prior = Cursor::new(ZERO, child)
        .advance_at(
            execution_header(include_bytes!(
                "../../../dreggference-wire/tests/fixtures/solana-fill-evidence/empty.bin"
            ))
            .unwrap(),
            4,
            None,
        )
        .unwrap();
    assert_eq!(prior.pin.block_hash, sibling);
    let later = update(&before.data, 64, sibling, child.block_hash);
    publish(vm, adapter, address, local(), &later, sibling).unwrap();
    assert_eq!(&vm.get_account(&address).unwrap().data[40..72], sibling);
}
