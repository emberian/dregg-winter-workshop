// SPDX-License-Identifier: AGPL-3.0-or-later
//! `SINGLE_HOP_COLUMN_SLASH` on the compiled program: a `BF16` x `FP8` product served in ordinary `f32`
//! arithmetic, the operator's `ML-DSA-44` receipt for it, and the one transaction that judges a
//! cell. Build the program first (`cargo-build-sbf`), or point `DREGG_PROGRAM_SO` at a build.

use std::path::PathBuf;

use dreggference_wire::ed448_slash::{OperatorNodeIdentity, SEED_NODE_ID};
use dreggference_wire::hop_slash::host::{
    build_opening, build_payload, column_tree, row_tree, Outputs, Scaled,
};
use dreggference_wire::hop_slash::{
    fmt, ix as hop_ix, matrix_root, HopReceipt, RoundingContract, MAX_HOP_K,
};
use dreggference_wire::pq_receipt::{
    ix as job_ix, MldsaJobKind, PqAttestation, MAX_WRITE_CHUNK as JOB_CHUNK, SEED_MLDSA_JOB,
};
use dreggference_wire::protocol::{
    seeds, DreggError, ModelRecord, OperatorBond, ProtocolConfig, DEFAULT_SLASH_BPS,
    DEFAULT_TREASURY_BPS, DREGG_MINT,
};
use dreggference_wire::receipt::{sha256, DeploymentDomain, TabPayerProof, SEED_OPSLASH};
use dreggference_wire::scan_slash::{ix as scan_ix, ScanEvidenceHeader, MAX_WRITE_CHUNK};
use dreggference_wire::tab_escrow::SEED_PQ_TAB;
use litesvm::LiteSVM;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{legacy::Message, VersionedMessage};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

const K: usize = 4096;
const N: usize = 128;
const GENESIS: [u8; 32] = [0x47; 32];
const WINDOW: u64 = 1000;
const START: u64 = 10_000;
const BONDED: u64 = 50_000_000_000;
const MODEL: u64 = 7;

fn token_2022() -> Address {
    "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb".parse().unwrap()
}

fn system() -> Address {
    Address::default()
}

// ----- the engine -------------------------------------------------------------------------------

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }
}

fn to_bf16(v: f32) -> u16 {
    let b = v.to_bits();
    let (hi, lo) = ((b >> 16) as u16, b & 0xFFFF);
    if lo > 0x8000 || (lo == 0x8000 && hi & 1 == 1) { hi + 1 } else { hi }
}

fn from_bf16(b: &[u8]) -> f32 {
    f32::from_bits(u32::from(u16::from_le_bytes([b[0], b[1]])) << 16)
}

fn from_e4m3(b: u8) -> f32 {
    let (e, m) = (i32::from(b >> 3 & 15), f32::from(b & 7));
    let v = if e == 0 { m * 2f32.powi(-9) } else { (8.0 + m) * 2f32.powi(e - 10) };
    if b & 0x80 != 0 { -v } else { v }
}

fn operands(seed: u64, k: usize) -> Vec<Scaled> {
    let mut rng = Lcg(seed);
    (0..2u8)
        .map(|t| Scaled {
            data: (0..k).flat_map(|_| to_bf16((rng.next() % 4001) as f32 / 1000.0 - 2.0).to_le_bytes()).collect(),
            scale: 1.0,
            salt: [t + 1; 32],
        })
        .collect()
}

/// `N` columns of `E4M3` codes of magnitude 1/4 to 4.
fn weights(seed: u64, k: usize) -> Vec<Scaled> {
    let mut rng = Lcg(seed);
    (0..N)
        .map(|j| Scaled {
            data: (0..k).map(|_| (rng.next() & 0x80) as u8 | (40 + (rng.next() % 32) as u8)).collect(),
            scale: 0.01 + j as f32 / 7000.0,
            salt: sha256(&[b"column", &seed.to_le_bytes(), &(j as u32).to_le_bytes()]),
        })
        .collect()
}

/// `lanes` interleaved `f32` accumulators, reduced left to right: two lane counts are two hardware
/// tile orders of one product.
fn serve(rows: &[Scaled], cols: &[Scaled], lanes: usize) -> Vec<Vec<u8>> {
    let row = |r: &Scaled| -> Vec<u8> {
        let x: Vec<f32> = r.data.chunks(2).map(from_bf16).collect();
        let y = cols.iter().map(|c| {
            let mut acc = vec![0f32; lanes];
            for (i, (a, b)) in x.iter().zip(&c.data).enumerate() {
                acc[i % lanes] += a * from_e4m3(*b);
            }
            acc.iter().fold(0f32, |s, v| s + v) * c.scale
        });
        y.flat_map(|v| to_bf16(v).to_le_bytes()).collect()
    };
    rows.iter().map(row).collect()
}

// ----- the chain --------------------------------------------------------------------------------

struct World {
    svm: LiteSVM,
    program: Address,
    operator: Keypair,
    op_sk: dsig_mldsa::MlDsaSigningKey,
    op_pk: Vec<u8>,
    treasury_dregg: Address,
    contract: RoundingContract,
    rows: Vec<Scaled>,
    cols: Vec<Scaled>,
}

fn token_account(svm: &mut LiteSVM, at: Address, owner: &Address, amount: u64) {
    let mut data = vec![0u8; 165];
    data[..32].copy_from_slice(&DREGG_MINT);
    data[32..64].copy_from_slice(owner.as_ref());
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1; // initialized
    put(svm, at, data, token_2022());
}

fn put(svm: &mut LiteSVM, at: Address, data: Vec<u8>, owner: Address) {
    let account = Account { lamports: 1_000_000_000, data, owner, executable: false, rent_epoch: 0 };
    svm.set_account(at, account).unwrap();
}

impl World {
    fn new() -> Self {
        Self::with_width(K)
    }

    fn with_width(k: usize) -> Self {
        // `serve` with 64 lanes meets the tiled contract, which is what a wide product needs; the narrow
        // tests serve two orders and register the contract that admits every order.
        let contract = if k == K {
            RoundingContract::any_order(fmt::BF16, fmt::FP8_E4M3, fmt::BF16, k as u32)
        } else {
            RoundingContract::tiled(fmt::BF16, fmt::FP8_E4M3, fmt::BF16, k as u32, 64)
        };
        let mut svm = LiteSVM::new();
        let program = Address::new_unique();
        let so = std::env::var_os("DREGG_PROGRAM_SO").map(PathBuf::from).unwrap_or_else(|| {
            PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/deploy/dreggference_program.so")
        });
        assert!(so.exists(), "missing {}; build it with cargo-build-sbf", so.display());
        svm.add_program_from_file(program, so).unwrap();
        let mut clock = svm.get_sysvar::<Clock>();
        clock.slot = START;
        svm.set_sysvar::<Clock>(&clock);

        let mut mint = vec![0u8; 82];
        mint[..4].copy_from_slice(&1u32.to_le_bytes());
        mint[4..36].copy_from_slice(&[9; 32]);
        mint[36..44].copy_from_slice(&1_000_000_000_000_000u64.to_le_bytes());
        mint[44] = 6;
        mint[45] = 1;
        put(&mut svm, Address::new_from_array(DREGG_MINT), mint, token_2022());

        let treasury = Address::new_unique();
        let treasury_dregg = Address::new_unique();
        token_account(&mut svm, treasury_dregg, &treasury, 0);
        let find = |s: &[&[u8]]| Address::find_program_address(s, &program);

        let (config, bump) = find(&[seeds::CONFIG]);
        let mut data = vec![0u8; ProtocolConfig::LEN];
        let record = ProtocolConfig {
            authority: [1; 32],
            dregg_mint: DREGG_MINT,
            builder_treasury: treasury.to_bytes(),
            col_dispute_program_id: [2; 32],
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: ProtocolConfig::min_required_unbond_slots(WINDOW).unwrap(),
            challenge_window_slots: WINDOW,
            max_bond_cap: 100_000_000_000,
            min_operator_bond: 1_000_000_000,
            dregg_decimals: 6,
            bump,
        };
        record.pack(&mut data).unwrap();
        put(&mut svm, config, data, program);

        let operator = Keypair::new();
        svm.airdrop(&operator.pubkey(), 100_000_000_000).unwrap();
        let op = operator.pubkey().to_bytes();
        let (bond, bump) = find(&[seeds::OPERATOR, &op]);
        let (vault, vault_bump) = find(&[seeds::OPERATOR_VAULT, &op]);
        token_account(&mut svm, vault, &bond, BONDED);
        let mut data = vec![0u8; OperatorBond::LEN];
        let record = OperatorBond {
            operator: op,
            vault: vault.to_bytes(),
            bonded_amount: BONDED,
            unbonding_amount: 0,
            unbond_requested_slot: 0,
            unbond_ready_slot: 0,
            withdraw_locked_until_slot: 0,
            epochs_clean: 0,
            reputation_weight: 1,
            slashed_count: 0,
            active_challenges: 0,
            active_disputes: 0,
            total_slashed: 0,
            auto_compound: 0,
            active: 1,
            bump,
            vault_bump,
            last_clean_epoch: 0,
        };
        record.pack(&mut data).unwrap();
        put(&mut svm, bond, data, program);

        let (op_pk, op_sk) =
            dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa44, &[0x5A; 32]);
        let (node, bump) = find(&[SEED_NODE_ID, &op]);
        let mut data = vec![0u8; OperatorNodeIdentity::LEN];
        let record = OperatorNodeIdentity {
            operator: op,
            operator_id: [3; 32],
            ed448_pk: [4; 57],
            x448_pk: [5; 56],
            pq_root: [6; 32],
            verified: 1,
            bump,
            mldsa44_pk_hash: sha256(&[&op_pk]),
            prev_operator_id: [0; 32],
            prev_ed448_pk: [0; 57],
            prev_pq_root: [0; 32],
            prev_mldsa44_pk_hash: [0; 32],
            rotated_at_slot: 0,
            prev_valid_until_slot: 0,
            generation: 0,
        };
        record.pack(&mut data).unwrap();
        put(&mut svm, node, data, program);

        let (rows, cols) = (operands(1, k), weights(2, k));
        let mut world = Self { svm, program, operator, op_sk, op_pk, treasury_dregg, contract, rows, cols };
        world.register();
        world
    }

    /// Register `cols` as the model's one matrix.
    fn register(&mut self) {
        let k = self.cols[0].data.len();
        let root = matrix_root(sha256, &self.contract, k as u32, N as u32, &column_tree(&self.cols).root());
        let seeds: [&[u8]; 2] = [seeds::MODEL, &MODEL.to_le_bytes()];
        let (model, bump) = Address::find_program_address(&seeds, &self.program);
        let mut data = vec![0u8; ModelRecord::LEN];
        let record = ModelRecord {
            model_id: MODEL,
            registrar: [1; 32],
            ptq1_merkle_root: root,
            dim_m: 1,
            dim_k: k as u32,
            dim_n: N as u32,
            dim_r: 128,
            num_layers: 1,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
            bump,
            w_mat_root: root,
            h_mat_root: [0; 32],
            case_a_len: 0,
            scale_mode: 0,
            scale_shift_s: 0,
        };
        record.pack(&mut data).unwrap();
        put(&mut self.svm, model, data, self.program);
    }

    fn pda(&self, s: &[&[u8]]) -> Address {
        Address::find_program_address(s, &self.program).0
    }

    fn funded(&mut self) -> Keypair {
        let k = Keypair::new();
        self.svm.airdrop(&k.pubkey(), 100_000_000_000).unwrap();
        k
    }

    /// The program error code, or the compute units used.
    fn send(&mut self, ixs: &[Instruction], signers: &[&Keypair]) -> Result<u64, String> {
        self.svm.expire_blockhash();
        let payer = signers[0].pubkey();
        let msg = Message::new_with_blockhash(ixs, Some(&payer), &self.svm.latest_blockhash());
        let tx = VersionedTransaction::try_new(VersionedMessage::Legacy(msg), signers).unwrap();
        match self.svm.send_transaction(tx) {
            Ok(meta) => Ok(meta.compute_units_consumed),
            Err(e) => Err(format!("{:?}", e.err)),
        }
    }

    /// The tab a payer opened: its address and the proof of who pays it.
    fn tab(&self, payer: &Address) -> ([u8; 32], TabPayerProof) {
        let nonce = [0x33; 32];
        let seeds: [&[u8]; 3] = [SEED_PQ_TAB, payer.as_ref(), &nonce];
        let (tab, bump) = Address::find_program_address(&seeds, &self.program);
        (tab.to_bytes(), TabPayerProof::PqTab { payer: payer.to_bytes(), nonce, bump })
    }

    /// The receipt an operator signs after writing `y`.
    fn receipt(&self, tab: [u8; 32], y: &Outputs, seq: u64) -> HopReceipt {
        HopReceipt {
            tab,
            worker: self.operator.pubkey().to_bytes(),
            model_id: MODEL,
            layer_idx: 0,
            rows: self.rows.len() as u32,
            seq,
            issued_slot: self.svm.get_sysvar::<Clock>().slot,
            fee: 1,
            contract: self.contract,
            x_in_root: row_tree(&self.rows).root(),
            y_out_root: y.tree.root(),
            mldsa44_pk_hash: sha256(&[&self.op_pk]),
        }
    }

    fn digest(&self, r: &HopReceipt) -> [u8; 32] {
        r.digest_in(sha256, &DeploymentDomain::new(self.program.to_bytes(), GENESIS))
    }

    fn payload(&self, r: &HopReceipt, y: &Outputs, t: usize, j: usize) -> Vec<u8> {
        let (xt, wt) = (row_tree(&self.rows), column_tree(&self.cols));
        let opening =
            build_opening(N as u32, t as u32, j as u32, &self.rows[t], &xt, &self.cols[j], &wt, y).unwrap();
        build_payload(r, &GENESIS, None, &wt.root(), &opening)
    }

    /// Prove the operator's signature in a job `who` owns; `opcode` and `kind` name the kind.
    fn prove(&mut self, who: &Keypair, r: &HopReceipt, kind: MldsaJobKind, opcode: u8) {
        let digest = self.digest(r);
        let domain = DeploymentDomain::new(self.program.to_bytes(), GENESIS);
        let msg = kind.attest_message_in(&domain, &digest);
        let sig = dsig_mldsa::ml_dsa_sign_deterministic(&self.op_sk, &msg, kind.ctx()).unwrap();
        let att = [&self.op_pk[..], &sig[..]].concat();
        assert_eq!(att.len(), PqAttestation::LEN);
        let (owner, program) = (who.pubkey(), self.program);
        let job = self.pda(&[SEED_MLDSA_JOB, &digest, owner.as_ref()]);
        let node = self.pda(&[SEED_NODE_ID, self.operator.pubkey().as_ref()]);
        let ix = |accounts, data| Instruction { program_id: program, accounts, data };
        let open = ix(
            vec![
                AccountMeta::new(owner, true),
                AccountMeta::new_readonly(node, false),
                AccountMeta::new(job, false),
                AccountMeta::new_readonly(system(), false),
            ],
            [&[opcode][..], &digest, &GENESIS].concat(),
        );
        self.send(&[open], &[who]).unwrap();
        for (i, chunk) in att.chunks(JOB_CHUNK).enumerate() {
            let at = ((i * JOB_CHUNK) as u16).to_le_bytes();
            let data = [&[job_ix::WRITE_MLDSA_RECEIPT_JOB][..], &at, chunk].concat();
            let accounts = vec![AccountMeta::new_readonly(owner, true), AccountMeta::new(job, false)];
            self.send(&[ix(accounts, data)], &[who]).unwrap();
        }
        let step = ix(
            vec![
                AccountMeta::new(job, false),
                AccountMeta::new_readonly(node, false),
                AccountMeta::new_readonly(owner, true),
            ],
            vec![job_ix::STEP_MLDSA_RECEIPT_JOB, 4],
        );
        self.send(&[max_cu(), step], &[who]).unwrap();
    }

    /// Stage `payload` in an evidence account of `who` and let it age.
    fn stage(&mut self, who: &Keypair, payload: &[u8]) -> Address {
        let evidence = Address::new_unique();
        put(&mut self.svm, evidence, vec![0; ScanEvidenceHeader::LEN + payload.len()], self.program);
        let program_id = self.program;
        let accounts = vec![AccountMeta::new(who.pubkey(), true), AccountMeta::new(evidence, false)];
        let mut ixs = vec![Instruction { program_id, accounts: accounts.clone(), data: vec![scan_ix::INIT_SCAN_EVIDENCE] }];
        for (i, chunk) in payload.chunks(MAX_WRITE_CHUNK).enumerate() {
            let at = ((i * MAX_WRITE_CHUNK) as u32).to_le_bytes();
            let data = [&[scan_ix::WRITE_SCAN_EVIDENCE][..], &at, chunk].concat();
            ixs.push(Instruction { program_id, accounts: accounts.clone(), data });
        }
        for ix in ixs {
            self.send(&[ix], &[who]).unwrap();
        }
        let mut clock = self.svm.get_sysvar::<Clock>();
        clock.slot += 2;
        self.svm.set_sysvar::<Clock>(&clock);
        evidence
    }

    fn slash(
        &mut self,
        who: &Keypair,
        r: &HopReceipt,
        evidence: Address,
        finder: Option<(&TabPayerProof, Address)>,
    ) -> Result<u64, String> {
        let op = self.operator.pubkey();
        let digest = self.digest(r);
        let w = |a| AccountMeta::new(a, false);
        let ro = |a| AccountMeta::new_readonly(a, false);
        let accounts = vec![
            AccountMeta::new(who.pubkey(), true),
            ro(self.pda(&[seeds::CONFIG])),
            w(self.pda(&[seeds::OPERATOR, op.as_ref()])),
            w(self.pda(&[seeds::OPERATOR_VAULT, op.as_ref()])),
            w(finder.map_or(self.treasury_dregg, |f| f.1)),
            w(self.treasury_dregg),
            ro(Address::new_from_array(DREGG_MINT)),
            ro(token_2022()),
            ro(self.pda(&[seeds::MODEL, &MODEL.to_le_bytes()])),
            w(evidence),
            w(self.pda(&[SEED_MLDSA_JOB, &digest, who.pubkey().as_ref()])),
            w(self.pda(&[SEED_OPSLASH, op.as_ref(), &digest])),
            ro(system()),
        ];
        let mut data = vec![hop_ix::SINGLE_HOP_COLUMN_SLASH];
        data.extend(finder.map(|f| f.0.encode()).unwrap_or_default());
        let ix = Instruction { program_id: self.program, accounts, data };
        self.send(&[max_cu(), ix], &[who])
    }

    /// Everything of the operator's a dispute could touch: the raw bond account and the vault balance.
    fn stake(&self) -> (Vec<u8>, u64) {
        let op = self.operator.pubkey();
        let bond = self.svm.get_account(&self.pda(&[seeds::OPERATOR, op.as_ref()])).unwrap().data;
        (bond, self.balance(&self.pda(&[seeds::OPERATOR_VAULT, op.as_ref()])))
    }

    fn balance(&self, at: &Address) -> u64 {
        let data = self.svm.get_account(at).unwrap().data;
        u64::from_le_bytes(data[64..72].try_into().unwrap())
    }

    fn gone(&self, at: &Address) -> bool {
        self.svm.get_account(at).is_none_or(|a| a.lamports == 0 || a.data.is_empty())
    }
}

/// `SetComputeUnitLimit(1_400_000)`.
fn max_cu() -> Instruction {
    let mut data = vec![2u8];
    data.extend_from_slice(&1_400_000u32.to_le_bytes());
    Instruction {
        program_id: "ComputeBudget111111111111111111111111111111".parse().unwrap(),
        accounts: vec![],
        data,
    }
}

fn commit(y: &[Vec<u8>]) -> Outputs {
    Outputs::commit(fmt::BF16, y, |i| sha256(&[b"y", &i.to_le_bytes()]))
}

fn assert_code(got: Result<u64, String>, want: DreggError) {
    let text = got.expect_err("the transaction must fail");
    assert!(text.contains(&format!("Custom({})", want as u32)), "want {want:?}, got {text}");
}

const LAYER: (MldsaJobKind, u8) = (MldsaJobKind::LayerReceipt, hop_ix::OPEN_MLDSA_LAYER_JOB);

#[test]
fn an_honest_native_float_operator_is_never_slashed_or_frozen() {
    let mut w = World::new();
    let (client, challenger) = (w.funded(), w.funded());
    let (tab, proof) = w.tab(&client.pubkey());
    let client_dregg = Address::new_unique();
    token_account(&mut w.svm, client_dregg, &client.pubkey(), 0);
    let before = w.stake();

    // A pair of massive activations that cancel, early in one tile order and late in the other.
    for row in &mut w.rows {
        row.data[14..16].copy_from_slice(&to_bf16(65536.0).to_le_bytes());
        row.data[2000..2002].copy_from_slice(&to_bf16(-65536.0).to_le_bytes());
    }
    for col in &mut w.cols {
        col.data[1000] = col.data[7];
    }
    w.register();

    // Two tile orders of one product: different bytes, both within the contract.
    let orders = [serve(&w.rows, &w.cols, 1), serve(&w.rows, &w.cols, 64)];
    assert_ne!(orders[0], orders[1], "the tile orders must round differently somewhere");
    for (seq, y) in orders.iter().enumerate() {
        let out = commit(y);
        let r = w.receipt(tab, &out, seq as u64);
        w.prove(&challenger, &r, LAYER.0, LAYER.1);
        // A cell on which the two orders disagree, and two others.
        let cell = (0..N).find(|j| orders[0][0][2 * j..2 * j + 2] != orders[1][0][2 * j..2 * j + 2]);
        for (t, j) in [(0, cell.unwrap_or(5)), (1, 0), (1, N - 1)] {
            let evidence = w.stage(&challenger, &w.payload(&r, &out, t, j));
            let got = w.slash(&challenger, &r, evidence, Some((&proof, client_dregg)));
            assert_code(got, DreggError::HopWithinRadius);
        }
        let op = w.operator.pubkey();
        assert!(w.gone(&w.pda(&[SEED_OPSLASH, op.as_ref(), &w.digest(&r)])));
    }
    assert_eq!(w.stake(), before, "neither the vault nor one byte of the bond account may move");
    assert_eq!(w.balance(&client_dregg), 0);
}

#[test]
fn a_tampered_column_and_a_swapped_model_convict_in_one_transaction() {
    for swapped in [false, true] {
        let mut w = World::new();
        let (client, challenger) = (w.funded(), w.funded());
        let (tab, proof) = w.tab(&client.pubkey());
        let client_dregg = Address::new_unique();
        token_account(&mut w.svm, client_dregg, &client.pubkey(), 0);
        let (t, j) = (1usize, 77usize);
        let mut y = serve(&w.rows, &w.cols, 64);
        if swapped {
            // Every output comes from another model's weights.
            y = serve(&w.rows, &weights(3, K), 64);
        } else {
            // One output of an honest run, moved by about a quarter.
            y[t][2 * j] ^= 0x20;
        }
        let out = commit(&y);
        let r = w.receipt(tab, &out, 1);
        w.prove(&challenger, &r, LAYER.0, LAYER.1);
        let evidence = w.stage(&challenger, &w.payload(&r, &out, t, j));
        let (_, vault) = w.stake();

        // Within the payer's priority nobody can send its share to the treasury, and only an account the
        // payer owns can receive it.
        assert_code(w.slash(&challenger, &r, evidence, None), DreggError::ChallengeWindowActive);
        let other = Address::new_unique();
        token_account(&mut w.svm, other, &challenger.pubkey(), 0);
        assert_code(w.slash(&challenger, &r, evidence, Some((&proof, other))), DreggError::Unauthorized);

        let cu = w.slash(&challenger, &r, evidence, Some((&proof, client_dregg))).unwrap();
        println!("CU[SINGLE_HOP_COLUMN_SLASH, K = {K}, BF16 x FP8, swapped = {swapped}]: {cu}");
        let slashed = BONDED / 2;
        assert_eq!(w.balance(&client_dregg), slashed / 10);
        assert_eq!(w.balance(&w.treasury_dregg), slashed / 10 * 9);
        assert_eq!(w.stake().1, vault - slashed);
        let bond = OperatorBond::unpack(&w.stake().0).unwrap();
        assert_eq!((bond.bonded_amount, bond.slashed_count, bond.active_disputes), (BONDED - slashed, 1, 0));
        let job = w.pda(&[SEED_MLDSA_JOB, &w.digest(&r), challenger.pubkey().as_ref()]);
        assert!(w.gone(&evidence) && w.gone(&job));

        // The receipt is spent, for every challenger.
        let again = w.funded();
        w.prove(&again, &r, LAYER.0, LAYER.1);
        let evidence = w.stage(&again, &w.payload(&r, &out, t, j));
        let got = w.slash(&again, &r, evidence, Some((&proof, client_dregg)));
        assert_code(got, DreggError::ReceiptAlreadySlashed);
    }
}

#[test]
fn the_widest_product_is_judged_in_one_transaction() {
    let mut w = World::with_width(MAX_HOP_K as usize);
    let challenger = w.funded();
    let mut y = serve(&w.rows, &w.cols, 64);
    y[0][0] ^= 0x20;
    let out = commit(&y);
    let r = w.receipt([0; 32], &out, 1);
    w.prove(&challenger, &r, LAYER.0, LAYER.1);
    let evidence = w.stage(&challenger, &w.payload(&r, &out, 0, 0));
    let mut clock = w.svm.get_sysvar::<Clock>();
    clock.slot += WINDOW / 2;
    w.svm.set_sysvar::<Clock>(&clock);
    let cu = w.slash(&challenger, &r, evidence, None).unwrap();
    println!("CU[SINGLE_HOP_COLUMN_SLASH, K = {MAX_HOP_K}, BF16 x FP8]: {cu}");
    assert!(cu < 1_350_000, "{cu} CU leaves no room under the 1.4M limit");
}

#[test]
fn an_operator_cannot_recover_the_ninety_percent_by_challenging_itself() {
    let mut w = World::new();
    let operator = w.operator.insecure_clone();
    let sybil = w.funded();
    let mut y = serve(&w.rows, &w.cols, 64);
    y[0][0] ^= 0x20;
    let out = commit(&y);
    let sybil_dregg = Address::new_unique();
    token_account(&mut w.svm, sybil_dregg, &sybil.pubkey(), 0);
    let before = w.stake();

    // Under its own key it may not challenge at all.
    let (own_tab, own_proof) = w.tab(&operator.pubkey());
    let own_dregg = Address::new_unique();
    token_account(&mut w.svm, own_dregg, &operator.pubkey(), 0);
    let r = w.receipt(own_tab, &out, 1);
    w.prove(&operator, &r, LAYER.0, LAYER.1);
    let evidence = w.stage(&operator, &w.payload(&r, &out, 0, 0));
    let got = w.slash(&operator, &r, evidence, Some((&own_proof, own_dregg)));
    assert_code(got, DreggError::OffenderCannotSelfChallenge);
    // Nor, through a second wallet, be the finder of its own tab.
    w.prove(&sybil, &r, LAYER.0, LAYER.1);
    let evidence = w.stage(&sybil, &w.payload(&r, &out, 0, 0));
    let got = w.slash(&sybil, &r, evidence, Some((&own_proof, own_dregg)));
    assert_code(got, DreggError::OffenderCannotSelfChallenge);
    assert_eq!(w.stake(), before);

    // With a second wallet that also paid for the answer, it gets the tenth and loses the rest.
    let (tab, proof) = w.tab(&sybil.pubkey());
    let r = w.receipt(tab, &out, 2);
    w.prove(&sybil, &r, LAYER.0, LAYER.1);
    let evidence = w.stage(&sybil, &w.payload(&r, &out, 0, 0));
    w.slash(&sybil, &r, evidence, Some((&proof, sybil_dregg))).unwrap();
    let slashed = BONDED / 2;
    let kept = w.stake().1 + w.balance(&sybil_dregg) + w.balance(&own_dregg);
    assert_eq!(before.1 - kept, slashed / 10 * 9);
    assert_eq!(w.balance(&w.treasury_dregg), slashed / 10 * 9);
}

#[test]
fn a_fault_convicts_only_on_a_fresh_receipt_the_operator_signed_under_the_registered_contract() {
    let mut w = World::new();
    let challenger = w.funded();
    let mut y = serve(&w.rows, &w.cols, 64);
    y[0][0] ^= 0x20;
    let out = commit(&y);
    let before = w.stake();

    // No signature at all, then a signature of another kind over the same digest.
    let r = w.receipt([0; 32], &out, 1);
    let evidence = w.stage(&challenger, &w.payload(&r, &out, 0, 0));
    assert!(w.slash(&challenger, &r, evidence, None).is_err());
    w.prove(&challenger, &r, MldsaJobKind::StreamReceipt, job_ix::OPEN_MLDSA_RECEIPT_JOB);
    assert_code(w.slash(&challenger, &r, evidence, None), DreggError::MldsaJobInvalid);

    // The signed receipt is for one `y`; evidence with another receipt does not match the job.
    let moved = HopReceipt { seq: 9, ..r };
    let evidence = w.stage(&challenger, &w.payload(&moved, &out, 0, 0));
    assert!(w.slash(&challenger, &r, evidence, None).is_err());

    // A receipt naming a radius the registry does not hold cannot be judged; clients refuse it.
    let wide = HopReceipt { contract: RoundingContract { store_bits: 7, ..w.contract }, ..r };
    assert!(!wide.client_accepts(&[0; 32], &w.contract, 0, wide.issued_slot, 10));
    w.prove(&challenger, &wide, LAYER.0, LAYER.1);
    let evidence = w.stage(&challenger, &w.payload(&wide, &out, 0, 0));
    assert_code(w.slash(&challenger, &wide, evidence, None), DreggError::HopEvidenceInvalid);

    // Past the challenge window the receipt is dead.
    let late = w.receipt([0; 32], &out, 2);
    w.prove(&challenger, &late, LAYER.0, LAYER.1);
    let evidence = w.stage(&challenger, &w.payload(&late, &out, 0, 0));
    let mut clock = w.svm.get_sysvar::<Clock>();
    clock.slot = late.issued_slot + WINDOW + 1;
    w.svm.set_sysvar::<Clock>(&clock);
    assert_code(w.slash(&challenger, &late, evidence, None), DreggError::ReceiptExpiredOrSkewed);
    assert_eq!(w.stake(), before);

    // An unbilled receipt inside the window pays no finder.
    clock.slot = late.issued_slot + WINDOW;
    w.svm.set_sysvar::<Clock>(&clock);
    w.slash(&challenger, &late, evidence, None).unwrap();
    assert_eq!(w.balance(&w.treasury_dregg), BONDED / 2);
}
