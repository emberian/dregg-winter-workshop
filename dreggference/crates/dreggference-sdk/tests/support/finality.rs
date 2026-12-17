//! The only installed trust is the bootstrap. The writer runs inside the SVM.
//! The supplied proof account is untrusted, just like an uploaded witness.
use dreggference_eth_checkpoint::{self as eth, Anchor, ETH_FINAL, ETH_HEAD, ETH_WRITER};
use dreggference_sdk::pool_tab::build_zk_tx_v1;
use dreggference_wire::solana_fill::{evidence::Checkpoint, SolanaFillLane};
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_program_runtime::{
    __private::InstructionError, solana_sbpf::program::BuiltinFunctionDefinition,
};
use solana_signer::Signer;
use solana_transaction_error::TransactionError;

const MAINNET: &[u8] = include_bytes!("../../../../../consensus/research/eth/mainnet.json");

fn trace(name: &str, chain: &[&Account]) {
    if let Some(dir) = std::env::var_os("DWW_FINALITY_TRACE") {
        use std::io::Write;
        let mut out = std::fs::File::create_new(std::path::PathBuf::from(dir).join(name)).unwrap();
        for pair in chain.windows(2) {
            for account in pair {
                assert_eq!(account.owner.to_bytes(), ETH_WRITER);
                out.write_all(&account.data).unwrap();
            }
        }
        out.sync_all().unwrap();
    }
}

fn install(vm: &mut LiteSVM, pin: Anchor, spine: [u8; 32], policy: Checkpoint) {
    vm.add_builtin(ETH_WRITER.into(), eth::EthereumCheckpoint::register);
    let data = eth::genesis(pin, spine, policy.chain_id, policy.vault, policy.code_hash);
    assert_ne!(&data[..8], ETH_FINAL);
    vm.set_account(
        ETH_HEAD.into(),
        Account {
            lamports: vm.minimum_balance_for_rent_exemption(data.len()),
            data: data.to_vec(),
            owner: ETH_WRITER.into(),
            ..Account::default()
        },
    )
    .unwrap();
}

fn publish(
    vm: &mut LiteSVM,
    payer: &Keypair,
    evidence: &[u8],
    target: [u8; 32],
) -> Result<(), TransactionError> {
    let archive = Address::new_unique();
    vm.set_account(
        archive,
        Account {
            lamports: vm.minimum_balance_for_rent_exemption(evidence.len()),
            data: evidence.to_vec(),
            owner: Address::new_unique(),
            ..Account::default()
        },
    )
    .unwrap();
    vm.expire_blockhash();
    let ix = Instruction {
        program_id: ETH_WRITER.into(),
        accounts: vec![
            AccountMeta::new(ETH_HEAD.into(), false),
            AccountMeta::new_readonly(archive, false),
        ],
        data: target.to_vec(),
    };
    let tx = build_zk_tx_v1(
        &[ix],
        &payer.pubkey(),
        &[payer],
        vm.latest_blockhash(),
        Some(1_400_000),
    )
    .unwrap();
    vm.send_transaction(tx).map(|_| ()).map_err(|e| e.err)
}

fn refused(result: Result<(), TransactionError>, code: u32) {
    assert!(
        matches!(result,Err(TransactionError::InstructionError(_,InstructionError::Custom(n))) if n == code),
        "{result:?}"
    );
}

#[test]
fn mainnet_attested_execution_is_not_a_finalized_checkpoint() {
    let mut vm = LiteSVM::new();
    let payer = Keypair::new();
    vm.airdrop(&payer.pubkey(), 10_000_000).unwrap();
    let policy = Checkpoint {
        chain_id: 1,
        vault: [9; 20],
        code_hash: [10; 32],
        block_hash: [0; 32],
    };
    install(&mut vm, eth::historical_mainnet(), [8; 32], policy);
    let address = Address::from(ETH_HEAD);
    let initial = vm.get_account(&address).unwrap();
    // Both hashes occur in the same valid, signed 511-participant update.
    let attested = hex::decode("79c0e49d046e4f1c542e108b81cad38d611da4005c68acff01a93ea9a52e591a")
        .unwrap()
        .try_into()
        .unwrap();
    let finalized = hex::decode("86df9345961b5da27d7f75a1db0d95f1d04e2c28d6aaaf9d6d6c34da695054b3")
        .unwrap()
        .try_into()
        .unwrap();
    refused(publish(&mut vm, &payer, MAINNET, attested), 2);
    assert_eq!(vm.get_account(&address).unwrap(), initial);
    let mut corrupt: serde_json::Value = serde_json::from_slice(MAINNET).unwrap();
    corrupt["finality"]["data"]["sync_aggregate"]["sync_committee_signature"] =
        serde_json::json!(format!("0x{}", "00".repeat(96)));
    refused(
        publish(
            &mut vm,
            &payer,
            &serde_json::to_vec(&corrupt).unwrap(),
            finalized,
        ),
        1,
    );
    assert_eq!(vm.get_account(&address).unwrap(), initial);
    publish(&mut vm, &payer, MAINNET, finalized).unwrap();
    let published = vm.get_account(&address).unwrap();
    assert_eq!(&published.data[..8], ETH_FINAL);
    assert_eq!(
        Checkpoint::decode(&published.data[40..132]),
        Some(Checkpoint {
            block_hash: finalized,
            ..policy
        })
    );
    assert_eq!(&published.data[164..172], &15_876_128u64.to_be_bytes());
    refused(publish(&mut vm, &payer, MAINNET, finalized), 1);
    assert_eq!(vm.get_account(&address).unwrap(), published);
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
fn local() -> &'static Local {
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

pub fn enroll(vm: &mut LiteSVM, lane: &SolanaFillLane) {
    // Read only the pinned runtime digest. The fixture block hash is
    // deliberately discarded. The reservation supplies chain and vault.
    let approved =
        include_bytes!("../../../dreggference-wire/tests/fixtures/solana-fill-evidence/pin.bin");
    let code_hash = Checkpoint::decode(approved).unwrap().code_hash;
    let anchor = Anchor {
        beacon: header(FIRST, ZERO, local().state).1,
        slot: FIRST,
        genesis: LOCAL_GENESIS,
        observed: FIRST + 512,
    };
    install(
        vm,
        anchor,
        lane.spine_scope,
        Checkpoint {
            chain_id: lane.chain_id,
            vault: lane.vault,
            code_hash,
            block_hash: ZERO,
        },
    );
}

fn update(prior: &Account, offset: u64, finalized: Word, attested: Word) -> Vec<u8> {
    let c = local();
    let old = u64::from_be_bytes(prior.data[164..172].try_into().unwrap());
    let block = prior.data[40..72].try_into().unwrap();
    let (previous, root) = header(old, block, c.state);
    assert_eq!(root, prior.data[132..164]);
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
fn second_update_must_open_the_published_beacon_root() {
    let mut vm = LiteSVM::new();
    let payer = Keypair::new();
    vm.airdrop(&payer.pubkey(), 10_000_000).unwrap();
    let pin = Anchor {
        beacon: header(FIRST, ZERO, local().state).1,
        slot: FIRST,
        genesis: LOCAL_GENESIS,
        observed: FIRST + 80,
    };
    install(
        &mut vm,
        pin,
        [1; 32],
        Checkpoint {
            chain_id: 31337,
            vault: [2; 20],
            code_hash: [3; 32],
            block_hash: ZERO,
        },
    );
    let addr = Address::from(ETH_HEAD);
    let initial = vm.get_account(&addr).unwrap();
    let target = [4; 32];
    publish(
        &mut vm,
        &payer,
        &update(&initial, 32, target, [5; 32]),
        target,
    )
    .unwrap();
    let prior = vm.get_account(&addr).unwrap();
    // A signed, later-slot update from a different checkpoint at the
    // same prior slot must fail even though it uses the same committee.
    let mut fork = prior.clone();
    fork.data[40..72].copy_from_slice(&[6; 32]);
    fork.data[132..164].copy_from_slice(&header(FIRST + 32, [6; 32], local().state).1);
    let target = [7; 32];
    refused(
        publish(&mut vm, &payer, &update(&fork, 32, target, [8; 32]), target),
        1,
    );
    assert_eq!(vm.get_account(&addr).unwrap(), prior);
    let second = update(&prior, 32, target, [8; 32]);
    let mut bad: Value = serde_json::from_slice(&second).unwrap();
    // This leaves the signed attestation intact and changes only the
    // purported opening of its finalized checkpoint.
    bad["finality"]["data"]["finality_branch"][0] = json!(enc([9; 32]));
    refused(
        publish(&mut vm, &payer, &serde_json::to_vec(&bad).unwrap(), target),
        1,
    );
    assert_eq!(vm.get_account(&addr).unwrap(), prior);
    publish(&mut vm, &payer, &second, target).unwrap();
    let current = vm.get_account(&addr).unwrap();
    trace("succession.head", &[&initial, &prior, &current]);
    assert_eq!(&current.data[40..72], target);
    assert_eq!(&current.data[164..172], &(FIRST + 64).to_be_bytes());
    // Cutoff is independent of submitted slots and cannot slide with progress.
    refused(
        publish(
            &mut vm,
            &payer,
            &update(&current, 32, [10; 32], [11; 32]),
            [10; 32],
        ),
        1,
    );
    assert_eq!(vm.get_account(&addr).unwrap(), current);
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

fn upload(
    vm: &mut LiteSVM,
    adapter: Address,
    evidence: &[u8],
    target: Word,
) -> Result<(), TransactionError> {
    use dreggference_sdk::spine_vault::origin::adapter::ethereum;
    let payer = Keypair::new();
    vm.airdrop(&payer.pubkey(), 2_000_000_000).unwrap();
    let keys: Vec<_> = (0..ethereum::page_count(evidence.len()).unwrap())
        .map(|_| Keypair::new())
        .collect();
    let ids: Vec<_> = keys.iter().map(Signer::pubkey).collect();
    let (pages, write) = ethereum::stage(adapter, payer.pubkey(), &ids, evidence, target, |n| {
        vm.minimum_balance_for_rent_exemption(n)
    })
    .unwrap();
    let before = vm.get_balance(&payer.pubkey()).unwrap();
    let mut packets = 0;
    for (page, key) in pages.iter().zip(&keys) {
        for packet in &page.upload {
            tx(vm, packet, &[&payer, key]).unwrap();
            packets += 1;
        }
    }
    let peak_rent: u64 = ids.iter().map(|id| vm.get_balance(id).unwrap()).sum();
    let head = Address::from(ETH_HEAD);
    let prior = vm.get_account(&head).unwrap();
    if pages.len() > 1 {
        let mut controls = vm.clone();
        let mut writable = write.clone();
        writable.accounts[1].is_writable = true;
        assert!(matches!(
            tx(&mut controls, &[writable], &[&payer]),
            Err(TransactionError::InstructionError(
                _,
                InstructionError::InvalidAccountData
            ))
        ));
        assert_eq!(controls.get_account(&head).unwrap(), prior);
        let mut swapped = write.clone();
        swapped.accounts.swap(1, 2);
        refused(tx(&mut controls, &[swapped], &[&payer]), 1);
        assert_eq!(controls.get_account(&head).unwrap(), prior);
    }
    let start = std::time::Instant::now();
    let result = tx(vm, &[write], &[&payer]);
    eprintln!(
        "Ethereum writer {} bytes, {} signed upload packets, {} pages, publication {:?} {:?}",
        evidence.len(),
        packets,
        pages.len(),
        start.elapsed(),
        result
    );
    for (page, key) in pages.into_iter().zip(&keys) {
        tx(vm, &[page.close], &[&payer, key]).unwrap();
        assert_eq!(vm.get_balance(&page.signer).unwrap_or_default(), 0);
    }
    let fees = before - vm.get_balance(&payer.pubkey()).unwrap();
    let signatures = 2 * (packets + keys.len()) + 1;
    eprintln!(
        "{} transactions, {signatures} signatures, peak rent {peak_rent}, fees {fees}",
        packets + keys.len() + 1
    );
    assert_eq!(fees, signatures as u64 * 5000);
    result
}

#[test]
#[ignore = "requires the workshop fill adapter SBF binary"]
fn signed_mainnet_upload() {
    let adapter = Address::new_unique();
    let mut vm = LiteSVM::new();
    vm.add_program_from_file(adapter, std::env::var_os("DREGG_FILL_ADAPTER_SO").unwrap())
        .unwrap();
    install(
        &mut vm,
        eth::historical_mainnet(),
        [8; 32],
        Checkpoint {
            chain_id: 1,
            vault: [9; 20],
            code_hash: [10; 32],
            block_hash: ZERO,
        },
    );
    let target = hex::decode("86df9345961b5da27d7f75a1db0d95f1d04e2c28d6aaaf9d6d6c34da695054b3")
        .unwrap()
        .try_into()
        .unwrap();
    let before = vm.get_account(&ETH_HEAD.into()).unwrap();
    upload(&mut vm, adapter, MAINNET, target).unwrap();
    trace(
        "mainnet.head",
        &[&before, &vm.get_account(&ETH_HEAD.into()).unwrap()],
    );
    assert_eq!(
        &vm.get_account(&ETH_HEAD.into()).unwrap().data[40..72],
        target
    );
}

#[allow(dead_code, reason = "personal harness has no paid trace")]
pub fn write(vm: &mut LiteSVM, adapter: Address, raw: &[u8]) -> Address {
    write_capture(vm, adapter, raw, false)
}

pub fn write_capture(vm: &mut LiteSVM, adapter: Address, raw: &[u8], paid: bool) -> Address {
    let addr = Address::from(ETH_HEAD);
    let old = vm.get_account(&addr).unwrap();
    let target = Checkpoint::decode(raw).unwrap().block_hash;
    let evidence = update(&old, 32, target, [0xaa; 32]);
    upload(vm, adapter, &evidence, target).unwrap();
    let head = vm.get_account(&addr).unwrap();
    assert_eq!(&head.data[40..132], raw);
    if paid {
        trace("paid.head", &[&old, &head]);
        if let Some(dir) = std::env::var_os("DWW_FINALITY_TRACE") {
            use std::io::Write;
            std::fs::File::create_new(std::path::PathBuf::from(dir).join("paid.update"))
                .unwrap()
                .write_all(&evidence)
                .unwrap();
        }
    }
    addr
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
    let addr = Address::from(ETH_HEAD);
    let before = vm.get_account(&addr).unwrap();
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
    let evidence = update(&before, 32, parent, target);
    refused(upload(vm, adapter, &evidence, target), 2);
    assert_eq!(vm.get_account(&addr).unwrap(), before);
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
    let later = update(&before, 64, sibling, child.block_hash);
    upload(vm, adapter, &later, sibling).unwrap();
    assert_eq!(&vm.get_account(&addr).unwrap().data[40..72], sibling);
}
