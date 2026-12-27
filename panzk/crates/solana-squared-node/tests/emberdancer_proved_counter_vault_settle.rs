// SPDX-License-Identifier: AGPL-3.0-or-later
//! Single end-to-end milestone: authentic Emberdancer `ab812da46` 2-tx EXECWIT1 block ->
//! deploy-time static sBPF CFG proof (`SolanaLift.TrjittBatch.Static`, `features = 7`) ->
//! live LiteSVM `vault_node.so` `OP_ENQUEUE` -> `JoinedEvidenceBook` (slot 6) ->
//! `ClosingBook` region 20 (`Shown::Executed`) -> mandatory `CustodyWrap` 16-region SemVM
//! (`SettleStatementV3`, all 32 words) -> LiteSVM production `wired_decider.so` (`SSQBWIR1`
//! `k = 10`, Lean-emitted `k10.rows`) + `vault_node.so` `OP_SETTLE`, plus planted
//! wrong-witness and authorization refusals at every layer.
//!
//! Boundary note (no overclaim): `TrjittBatch.Static` proves the authentic direct-mapped
//! (`features = 7`) executions against deploy-time static keys and is cross-checked field-for-
//! field against `JoinedEvidenceBook`; `JoinedEvidenceBook -> ClosingBook R20 -> CustodyWrap`
//! composes cryptographically inside SemVM to output all 32 `SettleStatementV3` words; and
//! `wired_decider.so` (`SSQBWIR1` `k = 10`) verifies the `SettleStatementV3` transport frame
//! on LiteSVM to mint the verifier-owned receipt checked by `vault_node.so` `OP_SETTLE`.
//!
//! Run with one command:
//!   cargo test --locked -p solana-squared-node \
//!     --test emberdancer_proved_counter_vault_settle -- --nocapture

#![cfg(feature = "litesvm-backend")]

use dsig_binfield::BinZkProfile;
use dsig_slab::sbpf_cfg::trjitt_batch::{
    AccountState, ExecwitBlock, Post, Registration, capture_checksum,
    prove_trjitt_batch_transparent, verify_trjitt_batch_transparent,
};
use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3},
    claim_run::{TOKEN, dg},
    field::Ext3,
    keccak::HostKeccak256,
    ledger_run,
    ssqbdec2::{self, WiredCircuit, WiredConfig, WiredProverKey, decode_rows},
};
use ed25519_dalek::{Signature, VerifyingKey};
use panzk_zkvm::{
    sbpf_zk_exec::{
        cpi::{Programs, RENT, Reserved},
        elf,
    },
    sem_vm::{SemOutcome, SemVmProgram},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction},
        solana_key,
        step::{
            Batch, Ledger, StepError,
            claims::Claim,
            closed::Opening,
            closing::{ClosingBook, Shown, closing_book},
            fold::Keys,
            sbpf_closing::{Engine, Executed, custody::CustodyWrap, with_execution},
            sbpf_evidence_book::{self, PostedRun, Stretch},
        },
    },
    verifier_machine::Descriptor,
};
use sha2::{Digest as _, Sha256};
use solana_address::Address as Pubkey;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction as SolInstruction};
use solana_keypair::Keypair;
use solana_message::{Message, VersionedMessage};
use solana_signer::Signer as _;
use solana_squared_node::{
    cli::{KeygenOptions, generate_cluster_configs},
    config::{L1ExecutionKind, load_solana_keypair},
    l1::{
        InMemoryLiteSvmL1, L1Rpc,
        clean::{self, Kind},
        vault_address,
    },
    vault_program,
};
use solana_transaction::versioned::VersionedTransaction;
use std::{
    fs,
    path::{Path, PathBuf},
};

const VAULT_PROGRAM_ID: [u8; 32] = [97; 32];
const VAULT_NAMESPACE: [u8; 32] = [
    0x91, 0x91, 0x91, 0x91, 0x91, 0x91, 0x91, 0x91, 0x31, 0xf6, 0xf1, 0x8c, 0x8f, 0x74, 0x72, 0x82,
    0x31, 0x00, 0x17, 0x8e, 0x51, 0x48, 0x87, 0xfa, 0x75, 0xeb, 0xbf, 0x19, 0x6c, 0x49, 0x8a, 0xd3,
];
const AUTHORITY_SEED: [u8; 32] = [2; 32];

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const MINT: [u8; 32] = [0x11; 32];

const COUNTER_ELF_SHA256: &str =
    "ecdc1086bf04b8f6c77d67a9151f48fa18259dd440e31bf686c34775c50a390b";
const SPL_ELF_SHA256: &str =
    "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697";

const DECIDER_STATE: usize = vault::VERIFIED_RECEIPT_V3_MIN_LEN;
const HEAVY_UNITS: u32 = 1_400_000;
const ZERO: [u64; 4] = [0; 4];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("workspace root")
}

fn sha256(bytes: &[u8]) -> [u8; 32] {
    Sha256::digest(bytes).into()
}

fn u64_at(bytes: &[u8], off: usize) -> u64 {
    u64::from_le_bytes(bytes[off..off + 8].try_into().expect("8 bytes"))
}

fn ensure_lean_exe(root: &Path, env_var: &str, lean_dir: &str, exe_name: &str) -> PathBuf {
    if let Some(p) = std::env::var_os(env_var) {
        let p = PathBuf::from(p);
        assert!(p.exists(), "{env_var} points to missing binary: {}", p.display());
        return p;
    }
    let dir = root.join(lean_dir);
    let bin = dir.join(".lake/build/bin").join(exe_name);
    if !bin.exists() {
        let status = std::process::Command::new("lake")
            .args(["build", exe_name])
            .current_dir(&dir)
            .status()
            .unwrap_or_else(|e| {
                panic!(
                    "missing {} and failed to run `lake build {exe_name}` in {}: {e}",
                    bin.display(),
                    dir.display()
                )
            });
        assert!(
            status.success() && bin.exists(),
            "`lake build {exe_name}` in {} did not produce {} (status: {status})",
            dir.display(),
            bin.display()
        );
    }
    bin
}

fn read_hex_fixture(path: &Path) -> Vec<u8> {
    let text = fs::read_to_string(path)
        .unwrap_or_else(|e| panic!("read fixture {}: {e}", path.display()));
    text.lines()
        .flat_map(|line| {
            line.trim()
                .as_bytes()
                .chunks_exact(2)
                .map(|pair| u8::from_str_radix(std::str::from_utf8(pair).unwrap(), 16).unwrap())
        })
        .collect()
}

fn snapshot(pubkey: [u8; 32], s: AccountState<'_>) -> Image {
    Image {
        pubkey,
        owner: s.owner,
        data: s.data.to_vec(),
        lamports: s.lamports,
        executable: s.executable,
    }
}

/// Lean-emitted sparse-wired `SSQBWIR1` circuit (`solift/wired-rows`, `k = 10`, Law #1 single-source).
struct WiredFixture {
    key: WiredProverKey,
    bit_wires: [u32; 64],
    digest_wire: u32,
    secret_wire: u32,
    target: Ext3,
}

impl WiredFixture {
    fn load(root: &Path) -> Self {
        let path = root.join("dsig-v2/crates/dsig-solana-wire/artifacts/ssqbdec2/k10.rows");
        let bytes = fs::read(&path).unwrap_or_else(|e| {
            panic!("read {}: {e} (run: scripts/emit-all solift/wired-rows)", path.display())
        });
        let rest = bytes.strip_prefix(b"SSQROWS1").expect("SSQROWS1 magic");
        let cfg = WiredConfig::from_bytes(rest).expect("SSQROWS1 config");
        assert_eq!(cfg, WiredConfig::for_k(10), "expected k=10 SSQBWIR1 rows");
        let (meta, table) = rest[16..].split_at(66 * 4);
        let wire = |i: usize| u32::from_le_bytes(meta[4 * i..4 * i + 4].try_into().unwrap());
        let bit_wires = core::array::from_fn(wire);
        let digest_wire = wire(64);
        let secret_wire = wire(65);
        let rows = decode_rows(table).expect("decode SSQROWS1 rows");
        let circuit = WiredCircuit::from_rows(cfg, &rows).expect("build WiredCircuit from Lean rows");
        let (_, selectors) = rows.get(secret_wire as usize + 1).expect("secret row");
        let target = selectors[0];
        let key = WiredProverKey::new(sha256, circuit).expect("build SSQBWIR1 k=10 WiredProverKey");
        Self {
            key,
            bit_wires,
            digest_wire,
            secret_wire,
            target,
        }
    }

    fn witness(&self, frame: &[u8; 256]) -> Vec<Ext3> {
        let word = u64_at(frame, 0);
        let mut advice: Vec<(u32, Ext3)> = self
            .bit_wires
            .iter()
            .enumerate()
            .map(|(i, &w)| (w, Ext3::from_bit((word >> i) & 1 != 0)))
            .collect();
        let v = self.key.circuit.eval_witness(frame, &advice).expect("eval prefix witness");
        let digest = v[self.digest_wire as usize];
        advice.push((self.secret_wire, self.target * digest.inverse()));
        self.key.circuit.eval_witness(frame, &advice).expect("eval full SSQBWIR1 witness")
    }
}

/// Submit a raw `vault_node.so` `OP_SETTLE` directly through `l.rpc` (bypassing client preflight)
/// and assert the Lean vault program itself refuses with `Custom(check + 1)` without mutating state.
fn assert_vault_refuses_settle(
    l: &InMemoryLiteSvmL1,
    payer: &Keypair,
    receipt_at: [u8; 32],
    last_inbox: [u8; 32],
    check: u32,
) {
    let v = l.vault_address;
    let prog = Pubkey::new_from_array(l.program_id);
    let out =
        Pubkey::find_program_address(&[vault::OUTBOX_V3_SEED, &v, &0u64.to_le_bytes()], &prog).0;
    let accounts = vault::settle_v3_accounts(
        payer.pubkey().to_bytes(),
        v,
        receipt_at,
        out.to_bytes(),
        [0; 32],
        last_inbox,
        v,
    )
    .map(|m| AccountMeta {
        pubkey: m.pubkey.into(),
        is_signer: m.is_signer,
        is_writable: m.is_writable,
    });
    let ix = SolInstruction {
        program_id: prog,
        accounts: accounts.into(),
        data: vault::encode_settle_v3(None),
    };
    let v_pk = Pubkey::new_from_array(v);
    let before = l.rpc.accounts(&[v_pk]).unwrap().pop().flatten().unwrap().data;
    let bh = l.rpc.latest_blockhash().unwrap();
    let ixs = [ComputeBudgetInstruction::set_compute_unit_limit(HEAVY_UNITS), ix];
    let msg = Message::new_with_blockhash(&ixs, Some(&payer.pubkey()), &bh);
    let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[payer]).unwrap();
    let err = format!("{:?}", l.rpc.submit(&tx).unwrap_err());
    assert!(
        err.contains(&format!("Custom({})", check + 1)),
        "expected vault refusal check {check} (Custom({})), got: {err}",
        check + 1
    );
    let after = l.rpc.accounts(&[v_pk]).unwrap().pop().flatten().unwrap().data;
    assert_eq!(after, before, "refused OP_SETTLE must not mutate vault");
}

#[test]
fn emberdancer_execwit_static_joined_closing_and_litesvm_op_settle_with_refusals() {
    let root = repo_root();
    let compiler = ensure_lean_exe(&root, "SOLANA_TRJITT_BATCH", "solana-lift/lean", "solana-trjitt-batch");

    // -------------------------------------------------------------------------
    // 1. Load authentic Emberdancer slot-101 EXECWIT1 + SVMWIRE1 capture and
    //    verify envelope, account continuity, ELF hashes, and Ed25519 signatures.
    // -------------------------------------------------------------------------
    let data_dir = root.join("dsig-v2/crates/dsig-slab/tests/data");
    let execwit_bytes = read_hex_fixture(&data_dir.join("block-101-vault.execwit.hex.txt"));
    let wire_bytes = read_hex_fixture(&data_dir.join("block-101-vault.wire.hex.txt"));

    let block = ExecwitBlock::read(&execwit_bytes).expect("parse EXECWIT1 capture");
    assert_eq!(block.len(), 2, "expected slot-101 2-tx capture (counter + SPL Token)");
    block.check_post_chain().expect("EXECWIT1 account chain continuity");

    // Pin the deployed program ELFs by their exact SHA-256 digests BEFORE invoking any compiler.
    // (`crossing_counter.so` rebuilt across hosts can vary in metadata; the captured ProgramData
    // account carries the exact deployed v3 ELF that Emberdancer executed and signed for.)
    let tx0 = block.transaction(0).unwrap();
    let tx1 = block.transaction(1).unwrap();
    let counter_elf = tx0.changes().unwrap()[3].before.data[45..].to_vec();
    let spl_elf = fs::read(root.join("solana-lift/programs/spl_token.so"))
        .expect("read solana-lift/programs/spl_token.so");
    assert_eq!(hex::encode(sha256(&counter_elf)), COUNTER_ELF_SHA256);
    assert_eq!(hex::encode(sha256(&spl_elf)), SPL_ELF_SHA256);
    assert_eq!(tx1.changes().unwrap()[4].before.data, spl_elf.as_slice());

    let mut wire_tail = wire_bytes.strip_prefix(b"SVMWIRE1").expect("SVMWIRE1 magic");
    let mut signed_wires = Vec::with_capacity(2);
    for i in 0..2u64 {
        let len = u16::from_le_bytes(wire_tail[..2].try_into().unwrap()) as usize;
        let (w, rest) = wire_tail[2..].split_at(len);
        wire_tail = rest;
        let tx = block.transaction(i).unwrap();
        assert_eq!(tx.wire, w, "EXECWIT1 wire must match SVMWIRE1 stream for tx {i}");
        assert_eq!(tx.features, 7, "authentic Emberdancer direct-mapping capture has features=7");
        signed_wires.push(w);
    }
    assert!(wire_tail.is_empty());

    // Deterministic LiteSVM authority & payer matching the exact Emberdancer slot-101 capture.
    let authority_kp = Keypair::new_from_array(AUTHORITY_SEED);
    let authority_pub = authority_kp.pubkey().to_bytes();
    let expected_vault = vault_address(&VAULT_PROGRAM_ID, &authority_pub, &VAULT_NAMESPACE);
    let payer_kp = Keypair::new_from_array(sha256(b"test-conveyor-execwit-0"));
    let payer_pub = payer_kp.pubkey().to_bytes();

    let chain = Chain {
        id: solana_key(&expected_vault),
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![
                (PROGRAM, elf::load(&counter_elf).expect("load v3 crossing_counter.so")),
                (TOKEN, elf::load(&spl_elf).expect("load v0 spl_token.so")),
            ],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
    .with_sparse_programs();
    let opening = Opening {
        id: chain.id,
        chain: chain.digest(),
    };
    let inst = opening.instance();

    assert_eq!((tx0.units, tx0.fee), (110, 5_000));
    assert_eq!((tx1.units, tx1.fee), (105, 5_000));
    let posted0 = tx0.posted_instruction(&PROGRAM, &counter_elf).expect("tx0 posted instruction");
    let posted1 = tx1.posted_instruction(&TOKEN, &spl_elf).expect("tx1 posted instruction");
    assert_eq!(posted0.rows[0].key, payer_pub, "tx0 signer must match deterministic payer");
    assert_eq!(posted1.rows[0].key, payer_pub, "tx1 signer must match deterministic payer");
    assert!(chain.names(posted0.message), "tx0 recent_blockhash must equal vault_chain.lifetime(101)");
    assert!(chain.names(posted1.message), "tx1 recent_blockhash must equal vault_chain.lifetime(101)");
    let vk = VerifyingKey::from_bytes(&payer_pub).unwrap();
    vk.verify_strict(posted0.message, &Signature::from_bytes(posted0.signature))
        .expect("tx0 Ed25519 signature");
    vk.verify_strict(posted1.message, &Signature::from_bytes(posted1.signature))
        .expect("tx1 Ed25519 signature");
    assert_eq!(u64_at(posted0.rows[1].before.data, 32), 0);
    assert_eq!(u64_at(posted0.rows[1].after.data, 32), 7);
    assert_eq!(u64_at(posted1.rows[1].before.data, 64), 1000);
    assert_eq!(u64_at(posted1.rows[1].after.data, 64), 993);
    assert_eq!(u64_at(posted1.rows[2].before.data, 64), 1000);
    assert_eq!(u64_at(posted1.rows[2].after.data, 64), 1007);

    // -------------------------------------------------------------------------
    // 2. Deploy-time static sBPF CFG keygen & proof (`SolanaLift.TrjittBatch.Static`),
    //    plus planted wrong-witness refusal on mutated EXECWIT1 counter (7 -> 8).
    // -------------------------------------------------------------------------
    let counter_key = Registration::deploy(&compiler, &counter_elf)
        .expect("deploy-time static key for crossing_counter.so");
    let spl_key = Registration::deploy(&compiler, &spl_elf)
        .expect("deploy-time static key for spl_token.so");
    let static_keys = [counter_key.clone(), spl_key.clone()];
    let static_posts = [
        Post {
            key: &counter_key,
            program: PROGRAM,
            signed_wire: signed_wires[0],
        },
        Post {
            key: &spl_key,
            program: TOKEN,
            signed_wire: signed_wires[1],
        },
    ];
    let static_runs = block
        .compile_posts(&compiler, &static_posts)
        .expect("compile static witnesses from EXECWIT1 block");
    assert_eq!(static_runs[0].statement().ix_data, [7]);
    assert_eq!(static_runs[1].statement().ix_data, [12, 7, 0, 0, 0, 0, 0, 0, 0, 6]);
    let (static_stmt, static_proof) =
        prove_trjitt_batch_transparent(&static_runs).expect("prove static TrjittBatch");
    verify_trjitt_batch_transparent(&static_keys, &static_stmt, &static_proof)
        .expect("verify static TrjittBatch proof");
    println!(
        "[1/5] Static TrjittBatch VERIFIED: crossing_counter={} regions (110 CU), spl_token={} regions (105 CU), {} committed words, {} proof bytes",
        counter_key.region_count(),
        spl_key.region_count(),
        static_proof.committed_words,
        static_proof.bytes.len(),
    );

    // Planted wrong witness #1: mutate counter post-image in EXECWIT1 from 7 to 8, re-seal XXH64.
    let counter_post_offset = {
        let tx_table = u64_at(&execwit_bytes, 32) as usize;
        let acct_table = u64_at(&execwit_bytes, tx_table + 40) as usize;
        let after_state = u64_at(&execwit_bytes, acct_table + 72 + 64) as usize;
        after_state + 48 + 32
    };
    assert_eq!(u64_at(&execwit_bytes, counter_post_offset), 7);
    let mut wrong_execwit = execwit_bytes.clone();
    wrong_execwit[counter_post_offset..counter_post_offset + 8].copy_from_slice(&8u64.to_le_bytes());
    let body_len = wrong_execwit.len() - 8;
    let resealed = capture_checksum(&wrong_execwit[..body_len]);
    wrong_execwit[body_len..].copy_from_slice(&resealed.to_le_bytes());
    let wrong_block =
        ExecwitBlock::read(&wrong_execwit).expect("re-sealed wrong-witness EXECWIT1 parses");
    let wrong_static_err = wrong_block
        .compile_posts(&compiler, &static_posts)
        .err()
        .expect("planted wrong EXECWIT1 witness (counter 7 -> 8) MUST be refused by static compiler");
    assert!(
        wrong_static_err.contains("region 1 differs")
            && wrong_static_err.contains("first byte (some 32)"),
        "expected Lean StaticWitness byte-32 post-image mismatch error, got: {wrong_static_err}"
    );
    let mut wrong_static_proof = dsig_slab::sbpf_cfg::trjitt_batch::BatchProof {
        bytes: static_proof.bytes.clone(),
        committed_words: static_proof.committed_words,
    };
    *wrong_static_proof.bytes.last_mut().unwrap() ^= 1;
    assert!(
        verify_trjitt_batch_transparent(&static_keys, &static_stmt, &wrong_static_proof).is_err(),
        "1-bit tampered static proof MUST be refused"
    );
    let mut wrong_static_stmt = static_stmt.clone();
    let changed_acct = wrong_static_stmt.invocations[0]
        .accounts
        .iter_mut()
        .find(|a| a.before != a.after && a.after.len() == 40)
        .expect("counter data mapping");
    changed_acct.after[32] ^= 1;
    assert!(
        verify_trjitt_batch_transparent(&static_keys, &wrong_static_stmt, &static_proof).is_err(),
        "tampered static post-image statement MUST be refused"
    );
    println!("[refusal 1/3] Planted wrong EXECWIT1 witness (counter=8) & tampered static proof REFUSED");

    // -------------------------------------------------------------------------
    // 3. Bootstrap proof-mandatory Lean `vault_node.so` + `decider.so` in LiteSVM
    //    at the exact vault PDA signed in `block-101.execwit`, and run OP_ENQUEUE.
    // -------------------------------------------------------------------------
    let counter_before_img = snapshot(posted0.rows[1].key, posted0.rows[1].before);
    let src_before_img = snapshot(posted1.rows[1].key, posted1.rows[1].before);
    let dst_before_img = snapshot(posted1.rows[2].key, posted1.rows[2].before);
    let mint_before_img = snapshot(posted1.rows[3].key, posted1.rows[3].before);
    let counter_aside = Aside::from([(COUNTER, 1u64)].into_iter().collect::<evidence::Marks>());

    // Conservation-exact zero-lamport genesis ledger (inbox=0, vault=0):
    // every lamport enters through live LiteSVM OP_ENQUEUE below.
    let zero_lam = |mut img: Image| {
        img.lamports = 0;
        img
    };
    let genesis_accounts = vec![
        (
            dg(&COUNTER),
            evidence::step_account_of(&zero_lam(counter_before_img.clone()), &counter_aside.marks)
                .expect("marked counter genesis account"),
        ),
        (
            dg(&src_before_img.pubkey),
            evidence::step_account(&zero_lam(src_before_img.clone())).expect("src genesis account"),
        ),
        (
            dg(&dst_before_img.pubkey),
            evidence::step_account(&zero_lam(dst_before_img.clone())).expect("dst genesis account"),
        ),
        (
            dg(&mint_before_img.pubkey),
            evidence::step_account(&zero_lam(mint_before_img.clone())).expect("mint genesis account"),
        ),
    ];
    let genesis_ledger =
        Ledger::genesis_with(genesis_accounts, &[], &[dg(&MINT)]).expect("zero-lamport genesis");

    let tmp = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x47; 32]),
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 2,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(tmp.path().join("net"))
    })
    .unwrap();

    let wired_fixture = WiredFixture::load(&root);
    let m = &mut made.manifest;
    m.program_id_hex = hex::encode(VAULT_PROGRAM_ID);
    m.namespace_hex = hex::encode(VAULT_NAMESPACE);
    m.authority_pubkey_hex = hex::encode(authority_pub);
    m.vault_address_hex = hex::encode(expected_vault);
    let dregg_mint = m.dregg_mint().unwrap();
    m.sealer_pubkey_hex = hex::encode(payer_pub);
    m.genesis_ledger_hex = hex::encode(genesis_ledger.to_snapshot_bytes());
    let step_ch = evidence::StepChain {
        id: solana_key(&expected_vault),
        profile: m.bin_profile(),
        solana: None,
        floors: None,
    };
    m.chain_digest_hex = hex::encode(step_ch.digest());
    m.step_instance_hex = hex::encode(ledger_run::bytes(&step_ch.instance()));
    let bonds_addr = {
        let cust = m.custody.as_mut().unwrap();
        cust.batch_circuit = wired_fixture.key.key_id;
        cust.escape_circuit = [0xee; 32]; // Distinct non-zero escape circuit ID per l1_clean.rs:523.
        cust.allow_forced_public_tx = true;
        cust.bonds(&expected_vault, &dregg_mint).to_bytes()
    };
    m.bond_account_hex = hex::encode(bonds_addr);

    let operator_kp = load_solana_keypair(made.keys_dir.join("operator.key")).unwrap();
    let verifier_so = vault_program::wired_decider_of(None)
        .unwrap()
        .expect("emit solift/wired-decider");
    let l = InMemoryLiteSvmL1::open_with_verifier(
        m,
        vault_program::LEAN,
        authority_kp,
        Keypair::new_from_array(sha256(b"test-conveyor-execwit-0")),
        operator_kp,
        Some(&verifier_so),
    )
    .expect("bootstrap proof-mandatory Lean vault_node.so + wired_decider.so in LiteSVM");
    assert_eq!(l.vault_address, expected_vault);
    assert_eq!(l.head().unwrap().state, ledger_run::bytes(&genesis_ledger.root()));
    l.airdrop(&payer_pub, 20_000_000_000).unwrap();

    // Enqueue 4 funding deposits (0.1 SOL each for counter/src/dst/mint) + 2 forced public calls
    // carrying the exact authentic Emberdancer signed messages (tx0 deposits 10 SOL to payer).
    let deposits_plan = [
        (COUNTER, counter_before_img.lamports),
        (src_before_img.pubkey, src_before_img.lamports),
        (dst_before_img.pubkey, dst_before_img.lamports),
        (mint_before_img.pubkey, mint_before_img.lamports),
    ];
    for (recipient, lamports) in deposits_plan {
        l.enqueue(Kind::Deposit, recipient, lamports, Some(payer_pub), &[], None)
            .expect("OP_ENQUEUE deposit");
    }
    let tx0_funding = posted0.rows[0].before.lamports;
    l.enqueue(Kind::Public, payer_pub, tx0_funding, Some(payer_pub), posted0.message, None)
        .expect("OP_ENQUEUE forced public tx0 (crossing_counter.so [7])");
    l.enqueue(Kind::Public, payer_pub, 0, Some(payer_pub), posted1.message, None)
        .expect("OP_ENQUEUE forced public tx1 (spl_token.so TransferChecked 7)");
    assert_eq!(l.head().unwrap().total, 6);

    let mut live_records = Vec::with_capacity(6);
    for seq in 0..6u64 {
        let rec = l.inbox_record(seq).expect("read live InboxRecordV3 from LiteSVM");
        assert_eq!(rec.seq, seq);
        assert_eq!(rec.refund, payer_pub);
        match seq {
            0..=3 => {
                let (exp_recip, exp_amt) = deposits_plan[seq as usize];
                assert_eq!((rec.kind, rec.recipient, rec.amount), (Kind::Deposit, exp_recip, exp_amt));
                assert!(rec.payload.is_empty());
            }
            4 => {
                assert_eq!((rec.kind, rec.recipient, rec.amount), (Kind::Public, payer_pub, tx0_funding));
                assert_eq!(rec.payload.as_slice(), posted0.message);
            }
            5 => {
                assert_eq!((rec.kind, rec.recipient, rec.amount), (Kind::Public, payer_pub, 0));
                assert_eq!(rec.payload.as_slice(), posted1.message);
            }
            _ => unreachable!(),
        }
        live_records.push(InboxRecordV3 {
            seq: rec.seq,
            posted_slot: rec.posted_slot,
            mint: rec.mint,
            amount: rec.amount,
            refund_to: rec.refund,
            l2_recipient: rec.recipient,
            decimals: rec.decimals,
            kind: rec.kind as u32,
            payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &rec.payload),
            chain: rec.chain,
        });
    }
    println!(
        "[2/5] LiteSVM vault_node.so bootstrapped at {} & 6 live OP_ENQUEUE records written (4 deposits + 2 Emberdancer signed calls)",
        hex::encode(&expected_vault[..8])
    );

    // -------------------------------------------------------------------------
    // 4. Independent JoinedEvidenceBook re-execution + universal slot-6 proof +
    //    recursive `open` StepBook child + ClosingBook region 20 + CustodyWrap.
    // -------------------------------------------------------------------------
    let tx0_before: Vec<Image> = posted0.rows.iter().map(|r| snapshot(r.key, r.before)).collect();
    let tx0_after: Vec<Image> = posted0.rows.iter().map(|r| snapshot(r.key, r.after)).collect();
    let tx1_before: Vec<Image> = posted1.rows.iter().map(|r| snapshot(r.key, r.before)).collect();
    let tx1_after: Vec<Image> = posted1.rows.iter().map(|r| snapshot(r.key, r.after)).collect();

    // Never relabel features=7 as 0: PostedRun::replay must explicitly refuse features=7.
    let features_err =
        PostedRun::replay(&chain, posted0.message, &tx0_before, &counter_aside, tx0.features)
            .expect_err("PostedRun::replay must refuse direct-mapped features=7");
    assert!(
        features_err.contains("legacy contiguous ABI"),
        "expected legacy contiguous ABI refusal, got: {features_err}"
    );
    let run0 = PostedRun::reexecute(&chain, posted0.message, &tx0_before, &counter_aside)
        .expect("JoinedEvidenceBook reexecute tx0");
    assert_eq!(run0.transaction().fee, tx0.fee);
    run0.check_capture(tx0.units, 0, &tx0_after)
        .expect("tx0 JoinedEvidenceBook replay matches Emberdancer capture bit-for-bit");
    // Cross-check verified static TrjittBatch statement against JoinedEvidenceBook re-execution.
    assert_eq!(static_stmt.registrations, [counter_key.digest(), spl_key.digest()]);
    assert_eq!(static_stmt.invocations[0].cu_used, run0.io().cu_used);
    assert_eq!(static_stmt.invocations[0].exit_code, run0.io().exit_code);
    assert_eq!(static_stmt.invocations[0].ix_data, [7]);
    assert!(
        static_stmt.invocations[0]
            .accounts
            .iter()
            .any(|a| a.before == tx0_before[1].data && a.after == run0.after()[1].data),
        "static invocation 0 post-image must match JoinedEvidenceBook counter account"
    );

    // Planted wrong witness check against JoinedEvidenceBook capture verification (counter 7 -> 8).
    let mut wrong_tx0_after = tx0_after.clone();
    wrong_tx0_after[1].data[32..40].copy_from_slice(&8u64.to_le_bytes());
    assert!(
        run0.check_capture(tx0.units, 0, &wrong_tx0_after).is_err(),
        "JoinedEvidenceBook check_capture MUST refuse counter=8 wrong witness"
    );

    let run1 = PostedRun::reexecute(&chain, posted1.message, &tx1_before, &Aside::default())
        .expect("JoinedEvidenceBook reexecute tx1");
    assert_eq!(run1.transaction().fee, tx1.fee);
    run1.check_capture(tx1.units, 0, &tx1_after)
        .expect("tx1 JoinedEvidenceBook replay matches Emberdancer capture bit-for-bit");
    assert_eq!(static_stmt.invocations[1].cu_used, run1.io().cu_used);
    assert_eq!(static_stmt.invocations[1].exit_code, run1.io().exit_code);
    assert!(
        static_stmt.invocations[1]
            .accounts
            .iter()
            .any(|a| a.before == tx1_before[1].data && a.after == run1.after()[1].data),
        "static invocation 1 post-image must match JoinedEvidenceBook SPL source account"
    );
    assert!(
        static_stmt.invocations[1]
            .accounts
            .iter()
            .any(|a| a.before == tx1_before[2].data && a.after == run1.after()[2].data),
        "static invocation 1 post-image must match JoinedEvidenceBook SPL dest account"
    );

    let mut batch = Batch::new(inst, &genesis_ledger);
    for (recipient, lamports) in deposits_plan {
        batch
            .deposit_back(dg(&recipient), lamports, dg(&payer_pub))
            .expect("batch deposit_back");
    }
    batch
        .call(dg(&payer_pub), tx0_funding, dg(&payer_pub), run0.transaction())
        .expect("batch call tx0");
    batch
        .call(dg(&payer_pub), 0, dg(&payer_pub), run1.transaction())
        .expect("batch call tx1");
    let claims = batch.claims().to_vec();
    assert_eq!(claims.len(), 2);
    for (run, claim) in [&run0, &run1].into_iter().zip(&claims) {
        let Claim::Evidence { slot, .. } = claim else {
            panic!("expected Claim::Evidence");
        };
        assert_eq!(*claim, run.claim(*slot));
    }

    let step_child = batch
        .proving_tape()
        .prove_child("open", [0x11; 32])
        .expect("prove recursive open-room StepBook child");

    let evidence_vm: &'static SemVmProgram = if let Some(path) = std::env::var_os("SSQ_SBPF_EVIDENCE_BOOK") {
        Box::leak(Box::new(
            SemVmProgram::from_lean_state_book_bytes(&fs::read(path).unwrap()).unwrap(),
        ))
    } else {
        sbpf_evidence_book::sbpf_evidence_book()
    };
    let joined_room = sbpf_evidence_book::room();
    let verifier_dir: PathBuf = std::env::var_os("SSQ_VERIFIER_DIR")
        .map(Into::into)
        .unwrap_or_else(|| root.join("panzk/crates/panzk-zkvm/artifacts/sem_vm/verifier"));
    let mut keys = Keys::read(&verifier_dir).expect("read verifier keys");
    if let Some(desc_path) = std::env::var_os("SSQ_SBPF_EVIDENCE_DESC") {
        let desc = Descriptor::from_bytes(&fs::read(desc_path).unwrap()).unwrap();
        keys = with_execution(keys, desc, None).unwrap();
    }
    assert!(
        panzk_zkvm::solana_squared::step::sbpf_closing::supports(&keys, Engine::Sparse),
        "slot-6 verifier/sbpf-evidence/verifier.desc must be present"
    );

    let joined_proof = Stretch::new(&chain, ZERO, &[run0.clone(), run1.clone()], &claims)
        .expect("build 2-run JoinedEvidenceBook Stretch")
        .prove(evidence_vm, &joined_room, [0x22; 32])
        .expect("prove 2-run JoinedEvidenceBook child in universal slot-6 room");
    let executed_good = Executed::new(Engine::Sparse, inst, ZERO, &claims, joined_proof.clone())
        .expect("bind genuine 2-run Executed child");
    println!(
        "[3/5] JoinedEvidenceBook slot-6 child PROVED: 2 Emberdancer runs (counter 0->7 + SPL 1000->993), {} bytes",
        joined_proof.proof.to_bytes().len()
    );

    // Planted wrong witness #2: cryptographically valid slot-6 child proof for counter +8 (0 -> 8)
    // handed directly into ClosingBook region 20 against the genuine counter +7 batch child.
    let closing: &'static ClosingBook = if let Some(path) = std::env::var_os("SSQ_CLOSING_BOOK") {
        Box::leak(Box::new(ClosingBook::from_program(
            SemVmProgram::from_lean_state_book_bytes(&fs::read(path).unwrap()).unwrap(),
        )))
    } else {
        closing_book()
    };
    {
        let wrong_msg_8 = evidence::message(
            &chain,
            101,
            &payer_pub,
            &[Instruction {
                program: PROGRAM,
                accounts: vec![(COUNTER, false, true), (payer_pub, true, false)],
                data: vec![8],
            }],
        );
        let run_8 = PostedRun::reexecute(&chain, &wrong_msg_8, &tx0_before, &counter_aside)
            .expect("reexecute altered +8 counter for negative control");
        assert_eq!(u64_at(&run_8.after()[1].data, 32), 8);
        let mut wrong_batch = Batch::new(inst, &genesis_ledger);
        for (recipient, lamports) in deposits_plan {
            wrong_batch
                .deposit_back(dg(&recipient), lamports, dg(&payer_pub))
                .unwrap();
        }
        wrong_batch
            .call(dg(&payer_pub), tx0_funding, dg(&payer_pub), run_8.transaction())
            .unwrap();
        wrong_batch
            .call(dg(&payer_pub), 0, dg(&payer_pub), run1.transaction())
            .unwrap();
        let wrong_claims = wrong_batch.claims().to_vec();
        let wrong_joined = Stretch::new(&chain, ZERO, &[run_8, run1.clone()], &wrong_claims)
            .unwrap()
            .prove(evidence_vm, &joined_room, [0x33; 32])
            .expect("prove valid slot-6 child for altered counter=8");
        assert!(
            Executed::new(Engine::Sparse, inst, ZERO, &claims, wrong_joined.clone()).is_err(),
            "Executed::new must refuse altered counter=8 child against counter=7 claims"
        );
        let executed_wrong = Executed::new(Engine::Sparse, inst, ZERO, &wrong_claims, wrong_joined)
            .expect("bind altered counter=8 Executed for VM-level refusal test");
        assert!(
            closing
                .run(&inst, &keys, &step_child, &[Shown::Executed(&executed_wrong)])
                .is_err(),
            "ClosingBook::run host preflight must refuse altered counter=8 child"
        );
        let vm_refusal = closing.run_unchecked_executed(&inst, &keys, &step_child, &executed_wrong);
        assert!(
            matches!(vm_refusal, Err(StepError::Refused)),
            "ClosingBook region 20 VM itself MUST refuse valid counter=8 child proof, got: {vm_refusal:?}"
        );
        println!("[refusal 2/3] Planted valid counter=8 child REFUSED inside ClosingBook region 20 VM");
    }

    // Close the genuine 2-tx batch through ClosingBook region 20 (`Shown::Executed`).
    let closed_child = closing
        .prove_child(&inst, &keys, &step_child, &[Shown::Executed(&executed_good)], [0x44; 32])
        .expect("prove ClosingBook region 20 child");
    assert!(closed_child.claims.is_empty(), "closed child must have zero residual claims");
    assert_eq!(closed_child.statement().settled_root, batch.ledger().root());
    println!(
        "[4/5] ClosingBook region 20 PROVED: 0 residual claims, settled_root={}",
        hex::encode(ledger_run::bytes(&batch.ledger().root()))
    );

    // Before force_window elapses, permissionless OP_SETTLE (proved_committee_root = 0) must be refused.
    let head_before = l.head().unwrap();
    {
        let early_wrap = CustodyWrap {
            before: &genesis_ledger,
            opening,
            vault: expected_vault,
            records: &live_records,
            previous: [0; 32],
            reference_slot: head_before.slot,
            child: &closed_child,
        };
        let early_stmt = early_wrap.statement().expect("early statement");
        let early_frame = clean::Frame {
            batch: 0,
            statement: early_stmt,
            rotation: None,
        };
        let early_bytes = early_frame.bytes();
        let early_proof = l
            .prove_wired_decider_settlement(&early_frame, &wired_fixture.key, &wired_fixture.witness(&early_bytes))
            .expect("prove early statement");
        let early_receipt = l
            .verify_external(&early_proof, DECIDER_STATE, false)
            .expect("wired_decider writes receipt for early statement");
        let last_inbox_pda = Pubkey::find_program_address(
            &[vault::INBOX_V3_SEED, &expected_vault, &5u64.to_le_bytes()],
            &Pubkey::new_from_array(l.program_id),
        )
        .0
        .to_bytes();
        assert_vault_refuses_settle(&l, &payer_kp, early_receipt, last_inbox_pda, 317);
        l.close_receipt(early_receipt).unwrap();
        assert_eq!(l.head().unwrap().batch, 0);
    }

    // Advance LiteSVM past force_window so permissionless CustodyWrap (proved_committee_root = 0) settles.
    l.warp_slots(head_before.force + 1).unwrap();
    let ref_slot = l.head().unwrap().slot;

    let wrap = CustodyWrap {
        before: &genesis_ledger,
        opening,
        vault: expected_vault,
        records: &live_records,
        previous: [0; 32],
        reference_slot: ref_slot,
        child: &closed_child,
    };
    let stmt = wrap.statement().expect("compute SettleStatementV3 from CustodyWrap");
    // Mandatory CustodyWrap SemVM execution (no silent fallback).
    let wrap_book_path: PathBuf = if let Some(p) = std::env::var_os("SSQ_CUSTODY_WRAP_BOOK") {
        let p = PathBuf::from(p);
        assert!(p.exists(), "SSQ_CUSTODY_WRAP_BOOK points to missing file: {}", p.display());
        p
    } else {
        let emitter = ensure_lean_exe(&root, "SSQ_CLOSING_EMIT", "panzk/lean", "ssq-closing-emit");
        let wrap_dir = tmp.path().join("custody_wrap");
        fs::create_dir_all(&wrap_dir).unwrap();
        let kd = keys.digest();
        let status = std::process::Command::new(&emitter)
            .arg("--custody-wrap")
            .arg(&wrap_dir)
            .args(kd.map(|w| w.to_string()))
            .status()
            .expect("run ssq-closing-emit --custody-wrap");
        assert!(status.success(), "ssq-closing-emit --custody-wrap failed");
        wrap_dir.join("solana_squared_custody_wrap.semstate")
    };
    let wrap_vm = SemVmProgram::from_lean_state_book_bytes(&fs::read(&wrap_book_path).unwrap()).unwrap();
    let wrap_exec = wrap.run(&wrap_vm, &keys).expect("CustodyWrap::run must accept closed batch");
    let stmt_words = stmt.to_words();
    assert_eq!(wrap_exec.statement.outcome, SemOutcome::Ok);
    assert_eq!(wrap_exec.statement.args.as_slice(), &stmt_words[..4]);
    assert_eq!(wrap_exec.statement.pre_root.as_slice(), &stmt_words[4..8]);
    assert_eq!(wrap_exec.statement.settled_root.as_slice(), &stmt_words[8..12]);
    assert_eq!(wrap_exec.statement.outs.as_slice(), &stmt_words[12..]);
    // CustodyWrap inbox-record binding refusals: mutated payload_hash or deposit amount must fail.
    {
        let mut bad_recs = live_records.clone();
        bad_recs[4].payload_hash[0] ^= 1;
        assert!(
            CustodyWrap { records: &bad_recs, ..wrap }.run(&wrap_vm, &keys).is_err(),
            "CustodyWrap must refuse mutated forced-tx payload_hash"
        );
        let mut bad_amt = live_records.clone();
        bad_amt[0].amount += 1;
        assert!(
            CustodyWrap { records: &bad_amt, ..wrap }.run(&wrap_vm, &keys).is_err(),
            "CustodyWrap must refuse mutated deposit amount"
        );
    }
    println!("[4b/5] CustodyWrap SemVM book VERIFIED all 32 words of SettleStatementV3 (+ record-binding refusals)");
    assert_eq!(stmt.consumed_inbox_chain, live_records[5].chain);
    assert_eq!(stmt.consumed_to, 6);
    assert_eq!(stmt.post_root, ledger_run::bytes(&batch.ledger().root()));

    // -------------------------------------------------------------------------
    // 5. LiteSVM production `wired_decider.so` (`SSQBWIR1` k=10) + `vault_node.so` `OP_SETTLE`:
    //    refuse planted 1-word mutations, then accept and verify vault advances.
    // -------------------------------------------------------------------------
    let frame = clean::Frame {
        batch: 0,
        statement: stmt,
        rotation: None,
    };
    let good_frame_bytes = frame.bytes();
    let good_witness = wired_fixture.witness(&good_frame_bytes);
    let good_proof = l
        .prove_wired_decider_settlement(&frame, &wired_fixture.key, &good_witness)
        .expect("prove SSQBWIR1 k=10 settlement frame");
    ssqbdec2::verify(sha256, wired_fixture.key.key_id, &good_frame_bytes, &good_proof)
        .expect("host SSQBWIR1 verify matches Lean wired_decider.so");

    // Planted wrong witness #3a: 1-bit flip in post_root inside proof frame -> wired_decider refuses.
    {
        let mut altered = good_proof.clone();
        let w = u64_at(&altered, 64) ^ 1;
        altered[64..72].copy_from_slice(&w.to_le_bytes());
        assert!(
            l.verify_external(&altered, DECIDER_STATE, false).is_err(),
            "production wired_decider.so MUST refuse proof with mutated post_root"
        );
        let h = l.head().unwrap();
        assert_eq!((h.batch, h.consumed, h.state), (0, 0, ledger_run::bytes(&genesis_ledger.root())));
    }

    // Planted wrong witness #3b: mutated instance_id is refused by external verifier staging;
    // mutated pre_root / consumed_inbox_chain / consumed_to pass wired_decider.so (minting a real
    // verifier-owned receipt) and are REFUSED on-chain by Lean `vault_node.so` `OP_SETTLE`.
    {
        let mut bad_inst = stmt;
        bad_inst.instance_id[0] ^= 1;
        let bad_bytes = bad_inst.to_bytes();
        let bad_witness = wired_fixture.witness(&bad_bytes);
        let bad_proof = wired_fixture
            .key
            .prove(sha256, &bad_bytes, &bad_witness)
            .expect("prove wrong-instance statement");
        assert!(
            l.verify_external(&bad_proof, DECIDER_STATE, false).is_err(),
            "wrong instance_id statement MUST be refused"
        );
    }
    let last_inbox_pda = Pubkey::find_program_address(
        &[vault::INBOX_V3_SEED, &expected_vault, &5u64.to_le_bytes()],
        &Pubkey::new_from_array(l.program_id),
    )
    .0
    .to_bytes();
    let mutations: [(&str, fn(&mut vault::SettleStatementV3), u32); 3] = [
        ("pre_root", |s| s.pre_root[0] ^= 1, 311),
        ("consumed_inbox_chain", |s| s.consumed_inbox_chain[0] ^= 1, 321),
        ("consumed_to", |s| s.consumed_to += 1, 315),
    ];
    for (label, mutate, expected_check) in mutations {
        let mut bad_stmt = stmt;
        mutate(&mut bad_stmt);
        let bad_bytes = bad_stmt.to_bytes();
        let bad_witness = wired_fixture.witness(&bad_bytes);
        let bad_proof = wired_fixture
            .key
            .prove(sha256, &bad_bytes, &bad_witness)
            .expect("prove mutated statement under SSQBWIR1 for vault refusal test");
        let receipt_at = l
            .verify_external(&bad_proof, DECIDER_STATE, false)
            .expect("wired_decider.so writes receipt for mutated statement");
        assert_vault_refuses_settle(&l, &payer_kp, receipt_at, last_inbox_pda, expected_check);
        l.close_receipt(receipt_at).unwrap();
        let h = l.head().unwrap();
        assert_eq!(
            (h.batch, h.consumed, h.state),
            (0, 0, ledger_run::bytes(&genesis_ledger.root())),
            "vault must remain unsettled after refused {label}"
        );
    }
    println!("[refusal 3/3] Planted post_root & 4 vault statement mutations REFUSED by wired_decider.so & vault_node.so OP_SETTLE");

    // Genuine settlement accepted by `wired_decider.so` (`SSQBWIR1`) + `vault_node.so` `OP_SETTLE` in LiteSVM!
    let settle_cu = l
        .verify_and_settle(&frame, &good_proof, DECIDER_STATE)
        .expect("genuine Emberdancer batch MUST settle via wired_decider.so + vault_node.so OP_SETTLE in LiteSVM");
    let settled = l.head().unwrap();
    assert_eq!(
        (settled.batch, settled.consumed, settled.reserve, settled.state),
        (
            1,
            6,
            10_400_000_000,
            ledger_run::bytes(&batch.ledger().root()),
        ),
        "vault settled state root must advance to exact post-Emberdancer ledger root"
    );
    println!(
        "[5/5] LiteSVM wired_decider.so (SSQBWIR1 k=10) + vault_node.so OP_SETTLE ACCEPTED ({settle_cu} CU): batch=1, consumed=6, reserve=10.4 SOL, state={}",
        hex::encode(settled.state)
    );
    // Replay refusal: re-settling the already-settled frame must be rejected with vault untouched.
    assert!(
        l.verify_and_settle(&frame, &good_proof, DECIDER_STATE).is_err(),
        "replaying settled batch 0 MUST be refused"
    );
    let replay_receipt = l
        .verify_external(&good_proof, DECIDER_STATE, false)
        .expect("decider can re-verify old proof bytes");
    assert_vault_refuses_settle(&l, &payer_kp, replay_receipt, last_inbox_pda, 311);
    l.close_receipt(replay_receipt).unwrap();
    assert_eq!(l.head().unwrap(), settled, "replay refusal must leave settled vault untouched");
}
