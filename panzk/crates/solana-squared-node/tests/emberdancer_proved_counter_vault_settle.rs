// SPDX-License-Identifier: AGPL-3.0-or-later
//! A block that emberdancer ran settles in the vault on the test chain, by a last proof whose circuit checks the whole of it.
//!
//! The block has two transactions, one of `crossing_counter.so` and one `TransferChecked` of `spl_token.so`. The steps:
//!
//! 1. `SolanaLift.TrjittBatch.Static` proves the captured runs as emberdancer made them (`features = 7`). Nothing below reads
//!    this proof: the test compares its statement with the runs of step 3.
//! 2. `vault_node.so` in LiteSVM takes four deposits and the two messages into its queue. They are the recorded ones but for their
//!    lifetime, which names the ledger, and with it today's step book.
//! 3. The step book proves the batch, which leaves one claim for each run. The evidence book proves the two runs.
//!    Region 20 of the closing book checks both proofs, and no claim is left.
//! 4. The custody span book checks the closed proof against the queue's records and states the 32 words that the vault reads.
//!    Its last proof is of a circuit that has that check in it.
//! 5. `last_proof_span.so` checks the last proof in LiteSVM and writes the receipt. `vault_node.so` settles on it.
//!
//! The vault is opened for that program and that circuit. No committee signs: the vault's force window has passed.
//!
//! Beside the accepted run stand the ones that are refused, each with who refuses it: a run of another message, a batch that
//! says 8 where the program wrote 7, the last proof with 8 in place of 7, the last proof before the force window has passed,
//! the last proof in another vault, a proof and a receipt of the test circuit `k10.rows`, and the last proof once more.
//!
//!   cargo test --locked -p solana-squared-node --features last-proof \
//!     --test emberdancer_proved_counter_vault_settle -- --nocapture

#![cfg(all(feature = "litesvm-backend", feature = "last-proof"))]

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
    ledger_name, ledger_run,
    ssqbdec2::{self, WiredCircuit, WiredConfig, WiredProverKey, decode_rows},
};
use ed25519_dalek::{Signature, VerifyingKey};
use panzk_zkvm::{
    sbpf_zk_exec::{
        cpi::{Programs, RENT, Reserved},
        elf,
    },
    sem_vm::{SemTileCounts, SemVmProgram},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        evidence::{self, Aside, Chain, Instruction},
        solana_key,
        step::{
            Batch, Ledger, StepError,
            claims::Claim,
            closed::{Opening, custody_span::{CustodySpan, custody_span_room}},
            closing::{ClosingBook, Shown, closing_book},
            fold::Keys,
            sbpf_closing::{Engine, Executed, with_execution},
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
        CustodySpanProver, InMemoryLiteSvmL1, L1Rpc,
        clean::{self, Kind},
        vault_address,
    },
    vault_program,
};
use solana_transaction::versioned::VersionedTransaction;
use std::{
    fs,
    path::{Path, PathBuf},
    sync::Arc,
    time::Instant,
};

const VAULT_PROGRAM_ID: [u8; 32] = [97; 32];
/// The profile that `keygen` gives a network.
const LEDGER_PROFILE: BinZkProfile = BinZkProfile::Everyday80;
const AUTHORITY_SEED: [u8; 32] = [2; 32];

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const MINT: [u8; 32] = [0x11; 32];

const COUNTER_ELF_SHA256: &str =
    "ecdc1086bf04b8f6c77d67a9151f48fa18259dd440e31bf686c34775c50a390b";
const SPL_ELF_SHA256: &str =
    "8190d3f7ceb6cb7a7a8d8924bff89f9f611e15ce1f806f2b6237f3311a98f697";

const RECEIPT_LEN: usize = vault::VERIFIED_RECEIPT_V3_MIN_LEN;
/// Where the test circuit's program stands, which no vault here is opened for.
const FIXTURE_PROGRAM: [u8; 32] = [0xf1; 32];
const HEAVY_UNITS: u32 = 1_400_000;
const ZERO: [u64; 4] = [0; 4];

/// The namespace with this salt of a vault for a ledger that runs no Solana programs. It has the digest of today's step book in it, and so
/// has the vault's address, and by that the lifetime of the messages that this ledger runs.
fn namespace_of(salt: [u8; 8]) -> [u8; 32] {
    let of = evidence::StepChain { id: [0; 50], profile: LEDGER_PROFILE, solana: None, floors: None };
    ledger_name::namespace(salt, &of.code(&evidence::World::default()).unwrap())
}

/// A recorded message with the lifetime of `chain`: a legacy message of fewer than 128 keys has it behind its header and its keys.
fn for_ledger(chain: &Chain, recorded: &[u8]) -> Vec<u8> {
    assert!(recorded[0] < 0x80 && recorded[3] < 0x80);
    let at = 4 + 32 * usize::from(recorded[3]);
    let mut m = recorded.to_vec();
    m[at..at + 32].copy_from_slice(&chain.lifetime(101));
    assert!(chain.names(&m));
    m
}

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

/// The seconds of each step and the most memory that this process has had (`VmHWM`, in GB; Linux alone says it).
struct Laps(Instant);

impl Laps {
    fn lap(&mut self, what: &str) {
        let status = fs::read_to_string("/proc/self/status").unwrap_or_default();
        let kb = status.lines().find_map(|l| l.strip_prefix("VmHWM:")?.trim().strip_suffix(" kB")?.trim().parse::<f64>().ok());
        println!("[measured] {what}: {:.1} s, peak so far {:.1} GB", self.0.elapsed().as_secs_f64(), kb.unwrap_or(0.0) / 1e6);
        self.0 = Instant::now();
    }
}

/// Lean's test circuit for `wired_decider.so` (`solift/wired-rows`, `k = 10`). [`Self::witness`] computes a private witness for any
/// frame, so its receipts say nothing.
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

/// Have `wired_decider.so` at [`FIXTURE_PROGRAM`] check `proof`, laid in an account as an upload leaves it, and return the
/// account of its receipt. No client is asked: ours refuses the circuit before it sends anything.
fn fixture_receipt(l: &InMemoryLiteSvmL1, payer: &Keypair, proof: &[u8]) -> [u8; 32] {
    let (buffer, state) = ([0xf2; 32], [0xf3; 32]);
    l.rpc.put(&buffer, &FIXTURE_PROGRAM, [&[0; ssqbdec2::PROOF_PREFIX][..], proof].concat()).unwrap();
    l.rpc.put(&state, &FIXTURE_PROGRAM, vec![0; RECEIPT_LEN]).unwrap();
    let data = || l.rpc.accounts(&[Pubkey::new_from_array(state)]).unwrap().pop().flatten().unwrap().data;
    for call in 0..=ssqbdec2::MAX_QUERY_CRANKS {
        let mut accounts = vec![AccountMeta::new_readonly(buffer.into(), false), AccountMeta::new(state.into(), false)];
        if call == 0 {
            accounts.push(AccountMeta::new_readonly(payer.pubkey(), true));
        }
        let ix = SolInstruction { program_id: FIXTURE_PROGRAM.into(), accounts, data: vec![if call == 0 { 1 } else { 3 }] };
        submit(l, payer, ix).expect("the test circuit's program checks its proof");
        if u64_at(&data(), 0) == 2 {
            return state;
        }
    }
    panic!("the test circuit's program wrote no receipt");
}

/// A record of the queue as the span book's heap has it.
fn record_words(r: &InboxRecordV3) -> Vec<u64> {
    let mut w = vec![r.seq, r.posted_slot];
    w.extend(dg(&r.mint));
    w.extend([r.amount, InboxRecordV3::kind_and_decimals_u64(r.kind, r.decimals)]);
    [&r.refund_to, &r.l2_recipient, &r.payload_hash].into_iter().for_each(|b| w.extend(dg(b)));
    w
}

fn submit(l: &InMemoryLiteSvmL1, payer: &Keypair, ix: SolInstruction) -> Result<u64, String> {
    let bh = l.rpc.latest_blockhash().unwrap();
    let ixs = [ComputeBudgetInstruction::set_compute_unit_limit(HEAVY_UNITS), ix];
    let msg = Message::new_with_blockhash(&ixs, Some(&payer.pubkey()), &bh);
    let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), &[payer]).unwrap();
    l.rpc.submit(&tx).map_err(|e| format!("{e:?}"))
}

/// Send `OP_SETTLE` for the vault of `l` on the receipt at `receipt_at`, past our client's own checks. The vault program has to
/// refuse it at `check` and stay as it was.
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
    let err = submit(l, payer, ix).unwrap_err();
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
    let mut laps = Laps(Instant::now());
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
    let vault_namespace = namespace_of([0x91; 8]);
    let expected_vault = vault_address(&VAULT_PROGRAM_ID, &authority_pub, &vault_namespace);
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
    let vk = VerifyingKey::from_bytes(&payer_pub).unwrap();
    vk.verify_strict(posted0.message, &Signature::from_bytes(posted0.signature))
        .expect("tx0 Ed25519 signature");
    vk.verify_strict(posted1.message, &Signature::from_bytes(posted1.signature))
        .expect("tx1 Ed25519 signature");
    // The recorded messages have the lifetime of the ledger of the day they were recorded. The vault's queue gets them with this
    // ledger's, in the 32 bytes where Solana has a blockhash, which no program reads. The payer signs for them there again.
    let message0 = for_ledger(&chain, posted0.message);
    let message1 = for_ledger(&chain, posted1.message);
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

    laps.lap("static keys and proof of the captured runs, not read below");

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
    println!("[refused] the static compiler: a capture that says 8 for 7. The static verifier: a changed proof, a changed statement");

    // -------------------------------------------------------------------------
    // 3. Open `vault_node.so` in LiteSVM for `last_proof_span.so` and its circuit,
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

    let last_proof_dir = root.join("dsig-v2/crates/dsig-lastproof/artifacts");
    let decider_id = made.manifest.custody.as_ref().unwrap().decider;
    let span_prover = CustodySpanProver::read(
        &root.join("panzk/crates/panzk-zkvm/artifacts/sem_vm"),
        &last_proof_dir,
        decider_id,
    )
    .expect("scripts/emit-all solift/last-proof-custody-span");
    laps.lap("the last proof's circuit and its key");
    let m = &mut made.manifest;
    m.program_id_hex = hex::encode(VAULT_PROGRAM_ID);
    assert_eq!(m.bin_profile(), LEDGER_PROFILE);
    m.namespace_hex = hex::encode(vault_namespace);
    m.authority_pubkey_hex = hex::encode(authority_pub);
    m.vault_address_hex = hex::encode(expected_vault);
    let dregg_mint = m.dregg_mint().unwrap();
    m.sealer_pubkey_hex = hex::encode(payer_pub);
    m.genesis_ledger_hex = hex::encode(genesis_ledger.to_snapshot_bytes());
    // The manifest's instance is of a ledger that runs no Solana programs, for a node takes no other yet. The proofs below are of the
    // instance with the two programs (`opening`). The vault knows neither: it is bound by its address, its state and its queue.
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
        cust.batch_circuit = span_prover.last.circuit_name();
        cust.escape_circuit = [0xee; 32]; // Distinct non-zero escape circuit ID per l1_clean.rs:523.
        cust.allow_forced_public_tx = true;
        cust.bonds(&expected_vault, &dregg_mint).to_bytes()
    };
    m.bond_account_hex = hex::encode(bonds_addr);

    let operator_kp = load_solana_keypair(made.keys_dir.join("operator.key")).unwrap();
    let verifier_so = vault_program::last_proof_of(Some(&last_proof_dir.join("last_proof_span.so")))
        .unwrap()
        .expect("scripts/emit-all solift/last-proof-custody-span");
    let l = InMemoryLiteSvmL1::open_with_verifier(
        m,
        vault_program::LEAN,
        authority_kp,
        Keypair::new_from_array(sha256(b"test-conveyor-execwit-0")),
        operator_kp,
        Some(&verifier_so),
    )
    .expect("open the vault beside last_proof_span.so");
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
    l.enqueue(Kind::Public, payer_pub, tx0_funding, Some(payer_pub), &message0, None)
        .expect("OP_ENQUEUE forced public tx0 (crossing_counter.so [7])");
    l.enqueue(Kind::Public, payer_pub, 0, Some(payer_pub), &message1, None)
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
                assert_eq!(rec.payload.as_slice(), message0);
            }
            5 => {
                assert_eq!((rec.kind, rec.recipient, rec.amount), (Kind::Public, payer_pub, 0));
                assert_eq!(rec.payload.as_slice(), message1);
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
    //    recursive `open` StepBook child + ClosingBook region 20.
    // -------------------------------------------------------------------------
    let tx0_before: Vec<Image> = posted0.rows.iter().map(|r| snapshot(r.key, r.before)).collect();
    let tx0_after: Vec<Image> = posted0.rows.iter().map(|r| snapshot(r.key, r.after)).collect();
    let tx1_before: Vec<Image> = posted1.rows.iter().map(|r| snapshot(r.key, r.before)).collect();
    let tx1_after: Vec<Image> = posted1.rows.iter().map(|r| snapshot(r.key, r.after)).collect();

    // Never relabel features=7 as 0: PostedRun::replay must explicitly refuse features=7.
    let features_err =
        PostedRun::replay(&chain, &message0, &tx0_before, &counter_aside, tx0.features)
            .expect_err("PostedRun::replay must refuse direct-mapped features=7");
    assert!(
        features_err.contains("legacy contiguous ABI"),
        "expected legacy contiguous ABI refusal, got: {features_err}"
    );
    let run0 = PostedRun::reexecute(&chain, &message0, &tx0_before, &counter_aside)
        .expect("JoinedEvidenceBook reexecute tx0");
    assert_eq!(run0.transaction().fee, tx0.fee);
    run0.check_capture(tx0.units, 0, &tx0_after)
        .expect("tx0 JoinedEvidenceBook replay matches Emberdancer capture bit-for-bit");
    // Cross-check verified static TrjittBatch statement against JoinedEvidenceBook re-execution.
    assert_eq!(static_stmt.registrations, [counter_key.digest(), spl_key.digest()]);
    assert_eq!(static_stmt.invocations[0].cu_used, run0.io().unwrap().cu_used);
    assert_eq!(static_stmt.invocations[0].exit_code, run0.io().unwrap().exit_code);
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

    let run1 = PostedRun::reexecute(&chain, &message1, &tx1_before, &Aside::default())
        .expect("JoinedEvidenceBook reexecute tx1");
    assert_eq!(run1.transaction().fee, tx1.fee);
    run1.check_capture(tx1.units, 0, &tx1_after)
        .expect("tx1 JoinedEvidenceBook replay matches Emberdancer capture bit-for-bit");
    assert_eq!(static_stmt.invocations[1].cu_used, run1.io().unwrap().cu_used);
    assert_eq!(static_stmt.invocations[1].exit_code, run1.io().unwrap().exit_code);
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
    laps.lap("the step book's proof of the batch");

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

    let joined_proof = Stretch::new(&chain, &genesis_ledger, ZERO, &[run0.clone(), run1.clone()], &claims)
        .expect("build 2-run JoinedEvidenceBook Stretch")
        .prove(evidence_vm, &joined_room, [0x22; 32])
        .expect("prove 2-run JoinedEvidenceBook child in universal slot-6 room");
    laps.lap("the evidence book's proof of the two runs");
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
        let wrong_joined = Stretch::new(&chain, &genesis_ledger, ZERO, &[run_8, run1.clone()], &wrong_claims)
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
        println!("[refused] the closing book, region 20: a true run of another message, which leaves the counter at 8");
    }

    // A batch of the right message that says the counter is 8 after it, where the program wrote 7. The step book proves it,
    // for a run is only a claim there. The refusals follow the claim as far as anything takes it.
    let forged = {
        let mut said = run0.transaction().clone();
        let mut after = run0.after()[1].clone();
        assert_eq!(u64_at(&after.data, 32), 7);
        after.data[32..40].copy_from_slice(&8u64.to_le_bytes());
        let eight = evidence::step_account_of(&after, &counter_aside.marks).unwrap();
        let write = said.writes.iter_mut().find(|(k, _)| *k == dg(&COUNTER)).expect("the counter is written");
        assert_ne!(write.1, eight);
        write.1 = eight;
        let mut b = Batch::new(inst, &genesis_ledger);
        for (recipient, lamports) in deposits_plan {
            b.deposit_back(dg(&recipient), lamports, dg(&payer_pub)).unwrap();
        }
        b.call(dg(&payer_pub), tx0_funding, dg(&payer_pub), &said).unwrap();
        b.call(dg(&payer_pub), 0, dg(&payer_pub), run1.transaction()).unwrap();
        b
    };
    let forged_root = forged.ledger().root();
    assert_ne!(forged_root, batch.ledger().root());
    let forged_child = forged
        .proving_tape()
        .prove_child("open", [0x55; 32])
        .expect("the step book proves a batch whatever its runs are said to have written");
    forged_child.holds().expect("the proof of the batch that says 8 holds");
    let forged_claims = forged.claims().to_vec();
    assert!(
        Stretch::new(&chain, &genesis_ledger, ZERO, &[run0.clone(), run1.clone()], &forged_claims).is_err(),
        "the evidence book has no run for the claim that says 8"
    );
    assert!(closing.run(&inst, &keys, &forged_child, &[Shown::Executed(&executed_good)]).is_err());
    let refused = closing.run_unchecked_executed(&inst, &keys, &forged_child, &executed_good);
    assert!(matches!(refused, Err(StepError::Refused)), "the closing book on a batch that says 8: {refused:?}");
    println!("[refused] the closing book, region 20: a batch that says 8 where the proved run says 7");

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

    laps.lap("the closing book's proof, which checks both");

    // The span book over the closed proof: the queue's six records and the 32 words that the vault reads. The slot is one
    // from before the force window has passed, which the vault takes afterwards too.
    let head_before = l.head().unwrap();
    let ref_slot = head_before.slot;
    let span_of = |child: &panzk_zkvm::solana_squared::step::fold::Child, records: &[InboxRecordV3]| {
        CustodySpan::new(child.clone(), expected_vault, opening, &genesis_ledger, records.to_vec(), [0; 32], ref_slot)
    };
    let (span_book, span_keys) = (span_prover.book, &span_prover.keys);
    assert_eq!(span_keys.digest(), keys.digest(), "one registry of keys for the closing and the span");
    let span = span_of(&closed_child, &live_records).expect("a closed batch is a span");
    let stmt = span.statement();
    assert_eq!(stmt.proved_committee_root, [0; 32]);
    assert_eq!(stmt.consumed_inbox_chain, live_records[5].chain);
    assert_eq!(stmt.consumed_to, 6);
    assert_eq!(stmt.post_root, ledger_run::bytes(&batch.ledger().root()));
    let ran = SemTileCounts::of(&span_book.run(span_keys, &span).expect("the span book takes the closed batch"));
    let room = custody_span_room();
    println!("[measured] the span book on a closing by region 20: {:?}, {} words, {} hashes", ran.activations, ran.arena_words, ran.hash_ops);
    println!("[measured] its room: {:?}, {} words, {} hashes", room.activations, room.arena_words, room.hash_ops);
    assert!(ran.fits(&room), "the span's room is too small for a batch closed by region 20");

    // The batch that says 8 is not closed, so it is no span. Put in the closed one's place, with the same queue before the
    // book, it is refused there: its proof holds, and leaves two claims.
    assert!(span_of(&forged_child, &live_records).err().unwrap().contains("zero claims"));
    let open = span.clone().over_unchecked(forged_child);
    let arena = open.arena(span_keys).unwrap();
    let refused = span_book.run_input(&open.statement(), arena);
    assert!(matches!(refused, Err(StepError::Refused)), "the span book on a child with claims: {:?}", refused.err());
    println!("[refused] the span book: the batch that says 8, whose runs nobody proved");

    // The queue as it is, and no other: the message and the lamports of each record are in the chain that the vault keeps.
    for change in [|r: &mut InboxRecordV3| r.payload_hash[0] ^= 1, |r: &mut InboxRecordV3| r.amount += 1] {
        let mut other = live_records.clone();
        change(&mut other[4]);
        assert!(span_of(&closed_child, &other).is_err());
        let (was, is) = (record_words(&live_records[4]), record_words(&other[4]));
        let mut arena = span.arena(span_keys).unwrap();
        let at = arena.windows(was.len()).position(|w| w == was).expect("the record is in the heap");
        arena[at..at + is.len()].copy_from_slice(&is);
        assert!(matches!(span_book.run_input(&stmt, arena), Err(StepError::Refused)));
    }
    println!("[4b/5] the span book states the 32 words, and takes no other message or amount");
    laps.lap("the span book's runs");

    // -------------------------------------------------------------------------
    // 5. The last proof, `last_proof_span.so` and `OP_SETTLE`.
    // -------------------------------------------------------------------------
    let frame = clean::Frame { batch: 0, statement: stmt, rotation: None };
    let proof = l
        .prove_custody_span(&frame, &span, span_book, span_keys, &span_prover.last, [0x66; 32])
        .expect("the last proof of the emberdancer block");
    laps.lap("the last proof");
    println!("[measured] the last proof: {} bytes", proof.bytes.len());
    let pair = (proof.program, proof.circuit);
    let untouched = |why: &str| {
        let h = l.head().unwrap();
        assert_eq!((h.batch, h.consumed, h.state), (0, 0, ledger_run::bytes(&genesis_ledger.root())), "{why}");
    };
    let record_at = |vault: [u8; 32], seq: u64| {
        let seeds: &[&[u8]] = &[vault::INBOX_V3_SEED, &vault, &seq.to_le_bytes()];
        Pubkey::find_program_address(seeds, &Pubkey::new_from_array(l.program_id)).0.to_bytes()
    };
    let last_inbox = record_at(expected_vault, 5);

    // The state in which the counter is 8, under the proof of the one in which it is 7; and one changed byte of the proof.
    {
        let mut says_eight = proof.bytes.clone();
        says_eight[64..96].copy_from_slice(&ledger_run::bytes(&forged_root));
        let mut damaged = proof.bytes.clone();
        *damaged.last_mut().unwrap() ^= 1;
        for (what, bytes) in [("the last proof with 8 for 7", says_eight), ("a changed last proof", damaged)] {
            let err = l.verify_batch_with(&bytes, proof.state, pair).unwrap_err();
            assert!(err.contains("verifier phase"), "{what}: {err}");
            untouched(what);
            println!("[refused] last_proof_span.so: {what}");
        }
    }

    // The test circuit. Its proof is of the very words that the last proof is of, and holds.
    {
        let fixture = WiredFixture::load(&root);
        let bytes = frame.bytes();
        let easy = fixture.key.prove(sha256, &bytes, &fixture.witness(&bytes)).unwrap();
        ssqbdec2::verify(sha256, fixture.key.key_id, &bytes, &easy).expect("the test circuit's proof holds");
        // Our client sends it to nobody under its own name.
        let err = l.verify_batch_with(&easy, RECEIPT_LEN, (FIXTURE_PROGRAM, fixture.key.key_id)).unwrap_err();
        assert!(err.contains("unapproved"), "{err}");
        // The vault's verifier is given it as a proof of its own circuit: the same statement, and the length of the true proof.
        let mut posed = proof.bytes.clone();
        let body = easy[bytes.len()..].iter().copied().cycle();
        posed[312..].iter_mut().zip(body).for_each(|(to, from)| *to = from);
        assert_eq!(posed[..312], proof.bytes[..312]);
        let err = l.verify_batch_with(&posed, proof.state, pair).unwrap_err();
        assert!(err.contains("verifier phase"), "{err}");
        println!("[refused] last_proof_span.so: a proof of the test circuit for the same words");
        // Its own program writes a receipt, and the vault does not take it.
        let so = fs::read(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/wired_decider.so")).expect("scripts/emit-all solift/wired-decider");
        l.rpc.add_program(&FIXTURE_PROGRAM, &so).unwrap();
        let receipt = fixture_receipt(&l, &payer_kp, &easy);
        assert_vault_refuses_settle(&l, &payer_kp, receipt, last_inbox, 305);
        untouched("a receipt of the test circuit");
        println!("[refused] vault_node.so, check 305: a receipt that wired_decider.so wrote, which is not the vault's program");
        // And if the vault's own program had written one for that circuit.
        let laid = [0xf4; 32];
        let by_ours = stmt.to_verified_receipt(&fixture.key.key_id, &[1; 32], &[2; 32], &payer_pub).to_vec();
        l.rpc.put(&laid, &decider_id, by_ours).unwrap();
        assert_vault_refuses_settle(&l, &payer_kp, laid, last_inbox, 309);
        untouched("a receipt under the test circuit's name");
        println!("[refused] vault_node.so, check 309: a receipt under the test circuit's name");
    }

    // One checked receipt, offered where it is not good yet and where it is never good.
    let receipt = l.verify_batch_with(&proof.bytes, proof.state, pair).expect("last_proof_span.so accepts the last proof");
    assert_vault_refuses_settle(&l, &payer_kp, receipt, last_inbox, 317);
    println!("[refused] vault_node.so, check 317: the true receipt before the force window has passed");
    l.warp_slots(head_before.force + 1).unwrap();
    {
        // Another vault on this cluster, for the same programs and the same circuit, in the same first state.
        let mut other = made.manifest.clone();
        let namespace = namespace_of([0x92; 8]);
        other.namespace_hex = hex::encode(namespace);
        let authority = Keypair::new_from_array(AUTHORITY_SEED);
        let address = vault_address(&VAULT_PROGRAM_ID, &authority.pubkey().to_bytes(), &namespace);
        other.vault_address_hex = hex::encode(address);
        let step = evidence::StepChain { id: solana_key(&address), profile: other.bin_profile(), solana: None, floors: None };
        other.chain_digest_hex = hex::encode(step.digest());
        other.step_instance_hex = hex::encode(ledger_run::bytes(&step.instance()));
        other.bond_account_hex = hex::encode(other.custody.as_ref().unwrap().bonds(&address, &dregg_mint).to_bytes());
        let l2 = InMemoryLiteSvmL1::new(
            l.rpc.clone(),
            &other,
            Some(Arc::new(Keypair::new_from_array(sha256(b"test-conveyor-execwit-0")))),
            Some(Arc::new(load_solana_keypair(made.keys_dir.join("operator.key")).unwrap())),
        )
        .unwrap();
        l2.open_and_bond(&other, &authority).expect("a second vault on the same cluster");
        assert_eq!(l2.head().unwrap().state, l.head().unwrap().state);
        let err = l2.verify_and_settle(&frame, &proof.bytes, proof.state).unwrap_err();
        assert!(err.contains("invalid statement"), "{err}");
        assert_vault_refuses_settle(&l2, &payer_kp, receipt, record_at(address, 5), 309);
        println!("[refused] vault_node.so, check 309: the true receipt in another vault of the same circuit and state");
    }
    untouched("before the settlement");
    l.close_receipt(receipt).unwrap();
    laps.lap("the refusals in LiteSVM");

    // The true proof, in its vault, in its time.
    let (spent, fees) = (l.rpc.spent(&decider_id).len(), l.rpc.fees_paid(&payer_kp.pubkey()));
    let settle_cu = l.settle_custody_span(&frame, &proof).expect("the emberdancer block settles by its last proof");
    let settled = l.head().unwrap();
    assert_eq!(
        (settled.batch, settled.consumed, settled.reserve, settled.state),
        (1, 6, 10_400_000_000, ledger_run::bytes(&batch.ledger().root())),
    );
    let txs = l.rpc.spent(&decider_id).split_off(spent);
    let (steps, uploads): (Vec<_>, Vec<_>) = txs.iter().flat_map(|t| t.ops.iter().copied()).partition(|(op, _)| *op < 250);
    println!(
        "[measured] on LiteSVM: {} transactions of {} units in all, {} uploads of {} units, calls of last_proof_span.so {:?}, OP_SETTLE {settle_cu} units, {} lamports of fees",
        txs.len(),
        txs.iter().map(|t| t.units).sum::<u64>(),
        uploads.len(),
        uploads.iter().map(|u| u.1).sum::<u64>(),
        steps,
        l.rpc.fees_paid(&payer_kp.pubkey()) - fees,
    );
    println!("[5/5] vault_node.so SETTLED on the receipt of last_proof_span.so: batch 1, 6 entries taken in, state {}", hex::encode(settled.state));

    // The same proof once more. It still holds, and the vault is past the state that it begins from.
    assert!(l.settle_custody_span(&frame, &proof).unwrap_err().contains("not current"));
    let again = l.verify_batch_with(&proof.bytes, proof.state, pair).expect("a true proof stays true");
    assert_vault_refuses_settle(&l, &payer_kp, again, last_inbox, 311);
    l.close_receipt(again).unwrap();
    assert_eq!(l.head().unwrap(), settled);
    println!("[refused] vault_node.so, check 311: the same proof a second time");
    laps.lap("the settlement and its repetition");
}
