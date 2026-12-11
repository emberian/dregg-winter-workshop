//! End-to-end `LiteSVM` (Agave 4.3.2) `SBPFv3` execution, CU measurement, zero-rent CPI & MMR
//! verification, multi-statement algebraic batching (`B = 4`), and adversarial tamper suite for
//! `dsig-solana-sbf` (`SolanaKeccakSlab` v2 over `256 KiB` `.rodata` `GF(2^16)` Wiedemann tower).

use std::path::PathBuf;

use dsig_solana_sbf::keccak::{Digest, HostKeccak256};
use dsig_solana_sbf::mmr::{hash_stmt_leaf, host::HostMmr};
use dsig_solana_sbf::pcs::TIER_EVERYDAY80;
use dsig_solana_sbf::prover::{
    LeanWprgBuilder, SlbcBlock, SlbcBuilder, SlbcLin, SlbcRead, SlbcTable, encode_batched_statements,
    encode_vk_payload, prove_slbc_for_sbf, prove_solana_slab, prove_solana_slab_batch,
    solve_lean_wprg_trace,
};
use dsig_solana_sbf::slbc::BlockRef;
use dsig_solana_sbf::slab::{
    DEFAULT_ROW_CHUNK, PROOF_HEADER_BYTES, STEP_BF_SUMCHECK, STEP_BF_WFINAL, STEP_DONE,
    STEP_FINAL_CHECK, STEP_INNER_EQ, STEP_INNER_FINAL, STEP_INNER_TREES, STEP_OUTER,
    STEP_OUTER_CONST, STEP_OUTER_EQ, STEP_PUB_AND_INNER, STEP_RING_SWITCH, STEP_SHOUT_GKR,
    STEP_SHOUT_T, STEP_SLIR_CONST, STEP_SLIR_WEIGHTS, STEP_TREE0_LEAVES, STEP_TREE0_MERKLE,
    STEP_WEIGHT_FOLD, STEP_WPRG_WEIGHTS, compute_statements_root, parse_batched_pub_io, verify_crank_step,
};
use dsig_solana_sbf::wire::*;
use dsig_solana_sbf::wprg::{LeanShiftOp, VkView, WprgView};
use litesvm::{
    LiteSVM,
    types::{FailedTransactionMetadata, TransactionMetadata, TransactionResult},
};
use sha2::{Digest as _, Sha256};
use solana_account::Account;
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_signer::Signer;
use solana_transaction::Transaction;
use solana_transaction_error::TransactionError;

const PROGRAM: Address = Address::new_from_array([97; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);

fn payer() -> Keypair {
    Keypair::new_from_array([41; 32])
}

fn rw(key: Address) -> AccountMeta {
    AccountMeta::new(key, false)
}

fn ro(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
}

fn prefund_one_lamport(svm: &mut LiteSVM, address: Address) {
    svm.set_account(
        address,
        Account {
            lamports: 1,
            data: Vec::new(),
            owner: SYSTEM,
            ..Account::default()
        },
    )
    .unwrap();
}

fn custom(e: FailedTransactionMetadata, code: u32) {
    assert!(
        matches!(
            e.err,
            TransactionError::InstructionError(_, InstructionError::Custom(c)) if c == code
        ),
        "expected custom error {code}, got: {e:?}"
    );
}

fn borrow64_word(x: u64, y: u64) -> u64 {
    let mut c = 0u64;
    let mut b = 0u64;
    for i in 0..64u32 {
        let xb = (x >> i) & 1;
        let yb = (y >> i) & 1;
        let next_b = ((xb ^ yb) & (yb ^ b)) ^ b;
        c |= next_b << i;
        b = next_b;
    }
    c
}

/// Build the `zkLean`-shaped word + 16-read 256-entry `ShoutRead` circuit (`word_vars = 8`)
/// and generate witness + `pub_words` for arbitrary `(acc0, key0)` inputs (supporting `B >= 1`!).
fn build_zklean_word_shout_instance(acc0: u64, key0: u64) -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    const MIX_C: u64 = 0xA5A5_5A5A_1357_9BDF;
    let table: Vec<u64> = (0..256u64)
        .map(|i| {
            let x = i.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17) ^ 0xCAFE_BABE_DEAD_BEEF;
            x ^ (x >> 29)
        })
        .collect();

    let mut b = LeanWprgBuilder::new(2);
    let mut vals = vec![acc0, key0];
    let mut acc = 0usize;
    let key = 1usize;
    let mut shout_pairs = Vec::new();

    for step in 0..16usize {
        // 1. s = acc + key (Add64Eq)
        let s = b.alloc_word();
        let s_val = vals[acc].wrapping_add(vals[key]);
        vals.push(s_val);
        b.push_row(
            0,
            vec![(key, LeanShiftOp::Sll(1)), (s, LeanShiftOp::Sll(1))],
            0,
            vec![(acc, LeanShiftOp::Sll(1)), (s, LeanShiftOp::Sll(1))],
            0,
            vec![
                (acc, LeanShiftOp::Sll(1)),
                (key, LeanShiftOp::Sll(1)),
                (s, LeanShiftOp::Sll(1)),
                (acc, LeanShiftOp::Id),
                (key, LeanShiftOp::Id),
                (s, LeanShiftOp::Id),
            ],
        );

        // 2. idx = s & 0xFF
        let idx = b.alloc_word();
        let idx_val = s_val & 0xFF;
        vals.push(idx_val);
        b.push_row(0, vec![(s, LeanShiftOp::Id)], 0xFF, vec![], 0, vec![(idx, LeanShiftOp::Id)]);

        // 3. lu = table[idx] (enforced by ShoutRead)
        let lu = b.alloc_word();
        let lu_val = table[idx_val as usize];
        vals.push(lu_val);
        shout_pairs.push((idx as u16, lu as u16));

        // 4. bw = borrow64(acc, s) (Borrow64Eq)
        let bw = b.alloc_word();
        let bw_val = borrow64_word(vals[acc], s_val);
        vals.push(bw_val);
        b.push_row(
            0,
            vec![(acc, LeanShiftOp::Id), (s, LeanShiftOp::Id)],
            0,
            vec![(s, LeanShiftOp::Id), (bw, LeanShiftOp::Sll(1))],
            0,
            vec![(bw, LeanShiftOp::Sll(1)), (bw, LeanShiftOp::Id)],
        );

        // 5. next_acc = (rotr64(s, 13) & (lu ^ MIX_C)) ^ (acc >> 3) ^ (bw >> 63) ^ step
        let next_acc = b.alloc_word();
        let next_val = (s_val.rotate_right(13) & (lu_val ^ MIX_C))
            ^ (vals[acc] >> 3)
            ^ (bw_val >> 63)
            ^ (step as u64);
        vals.push(next_val);
        b.push_row(
            0,
            vec![(s, LeanShiftOp::Rotr64(13))],
            MIX_C,
            vec![(lu, LeanShiftOp::Id)],
            step as u64,
            vec![
                (next_acc, LeanShiftOp::Id),
                (acc, LeanShiftOp::Srl(3)),
                (bw, LeanShiftOp::Srl(63)),
            ],
        );
        acc = next_acc;
    }

    b.output_offset = acc;
    b.output_words = 1;
    let wprg = b.encode();
    let (vk_payload, vk_digest) = encode_vk_payload(&wprg, &shout_pairs, &table);
    let pub_words = vec![(0u16, vals[0]), (1u16, vals[1]), (acc as u16, vals[acc])];
    (vk_payload, vk_digest, vals, pub_words)
}

fn build_zklean_word_shout_circuit() -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    build_zklean_word_shout_instance(0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3211)
}

/// `WPRG` v1 bytes of `PanZk.Layerless.WprgEmit.conservationKernelWprg`, the `K = 4` multi-asset
/// conservation kernel compiled by `compileWordRegion` (`panzk-zkvm-emit layerless-conservation`).
const CONSERVATION_K4_WPROG: &[u8] =
    include_bytes!("../../../../panzk/crates/panzk-zkvm/artifacts/conservation_k4.wprog");

const CONSERVATION_K4_SHA256: &str =
    "295bc340fe68b922b39a4df79a48f4fe00994728b1ec18f1e5881ee74c6d2d73";

/// `STEP_WPRG_WEIGHTS` row chunk keeping each crank over the 440-row kernel under `1.4M CU`.
const CONSERVATION_K4_ROW_CHUNK: u16 = 224;

/// Input words `7` (native asset id) and `8` (burned fee) of the kernel's 25-word environment.
const CONSERVATION_NATIVE_WORD: usize = 7;
const CONSERVATION_FEE_WORD: usize = 8;

/// Lean `honestEnv`: native asset `1`, fee `2`; legs `(1, 7, in)`, `(1, 5, out)`, `(9, 40, in)`,
/// `(9, 40, out)` declared as runs `{0, 1}` and `{2, 3}` (`tooth_honest_accepted`).
const CONSERVATION_HONEST_ENV: [u64; 25] = [
    0, 0, 0, 0, 0, 0, 0, 1, 2,
    1, 7, 0, 1,
    1, 5, 1, 0,
    9, 40, 0, 1,
    9, 40, 1, 0,
];

/// Lean `splitEnv`: the same turn with the native asset split into two runs and the boundary
/// `1 <= 1` (`tooth_split_rejected`).
const CONSERVATION_SPLIT_ENV: [u64; 25] = [
    0, 0, 0, 0, 0, 0, 0, 1, 2,
    1, 7, 0, 0,
    1, 5, 1, 0,
    9, 40, 0, 1,
    9, 40, 1, 0,
];

/// Parse the pinned Lean artifact through the verifier's own `WprgView`.
fn conservation_k4_wprg() -> WprgView<'static> {
    let digest = Sha256::digest(CONSERVATION_K4_WPROG);
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(hex, CONSERVATION_K4_SHA256, "conservation_k4.wprog must be Lean's conservationKernelWprg");
    let wprg = WprgView::parse(CONSERVATION_K4_WPROG).expect("Lean WPRG v1 bytes parse");
    // `PanZk.Layerless.WprgEmit.conservationCircuit_shape`.
    assert_eq!(
        (wprg.num_words, wprg.input_words, wprg.output_offset, wprg.output_words, wprg.num_and_rows),
        (465, 25, 440, 25, 440)
    );
    wprg
}

/// The Lean `K = 4` conservation kernel as a `WprgVk` (no `ShoutRead`: the compiled kernel has
/// no lookups), the full word trace of `env`, and the public words: native asset, fee, and the
/// verdict word `output_offset + 4` as computed by the circuit. Leg words stay private.
fn conservation_k4_instance(env: &[u64; 25]) -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    let wprg = conservation_k4_wprg();
    let witness = solve_lean_wprg_trace(&wprg, env).expect("compiled kernel rows are causal");
    assert!(wprg.eval_check(&witness));
    let verdict_word = wprg.output_offset + 4;
    let (vk_payload, vk_digest) = encode_vk_payload(CONSERVATION_K4_WPROG, &[], &[]);
    let pub_words = vec![
        (CONSERVATION_NATIVE_WORD as u16, env[CONSERVATION_NATIVE_WORD]),
        (CONSERVATION_FEE_WORD as u16, env[CONSERVATION_FEE_WORD]),
        (verdict_word as u16, witness[verdict_word]),
    ];
    (vk_payload, vk_digest, witness, pub_words)
}

fn conservation_k4_honest() -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    let inst = conservation_k4_instance(&CONSERVATION_HONEST_ENV);
    assert_eq!(inst.3[2].1, 1, "honestEnv verdict must be 1");
    inst
}

/// Run the no-std verifier on the host over a frozen stage built from `proof_bytes`.
fn host_verify(
    vk_payload: &[u8],
    vk_digest: Digest,
    statements_root: Digest,
    batch_count: u16,
    tier: u8,
    proof_bytes: &[u8],
) -> Result<usize, u32> {
    let vk_view = VkView::parse(vk_payload).unwrap();
    let tail = vk_view.wprg.scratch_tail_bytes();
    // `SLBC` block sums add a few sub-steps per block.
    let step_cap = if tail == 0 && vk_view.slbc.is_none() { 24 } else { 2_000 };
    let mut stage = vec![0u8; STAGE_PAYLOAD_OFF + proof_bytes.len() + tail];
    stage[0..8].copy_from_slice(STAGE_MAGIC);
    stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&vk_digest);
    stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&statements_root);
    stage[STAGE_TIER] = tier;
    stage[STAGE_PHASE] = PHASE_FROZEN;
    stage[STAGE_PROOF_LEN..STAGE_WRITTEN].copy_from_slice(&(proof_bytes.len() as u32).to_le_bytes());
    stage[STAGE_BATCH_COUNT..STAGE_RESERVED].copy_from_slice(&batch_count.to_le_bytes());
    stage[STAGE_PAYLOAD_OFF..STAGE_PAYLOAD_OFF + proof_bytes.len()].copy_from_slice(proof_bytes);
    // The scratch tail is not trusted to arrive zeroed.
    stage[STAGE_PAYLOAD_OFF + proof_bytes.len()..].fill(0xA5);

    let mut steps = 0usize;
    loop {
        steps += 1;
        if verify_crank_step(&HostKeccak256, &vk_view, &mut stage, DEFAULT_ROW_CHUNK)? {
            break;
        }
        assert!(steps <= step_cap);
    }
    assert_eq!(stage[STAGE_PHASE], PHASE_VERIFIED);
    Ok(steps)
}

fn assert_receipt(
    meta: &TransactionMetadata,
    vk_digest: Digest,
    statements_root: Digest,
    batch_count: u16,
    tier: u8,
    proof_len: usize,
) {
    assert_eq!(meta.return_data.program_id, PROGRAM, "return_data must come from verifier program");
    let rd = &meta.return_data.data;
    assert_eq!(rd.len(), RECEIPT_BYTES, "VerifiedProofReceipt must be exact 80 B");
    assert_eq!(&rd[0..8], RECEIPT_MAGIC);
    assert_eq!(&rd[RECEIPT_VK_DIGEST..RECEIPT_STATEMENTS_ROOT], &vk_digest);
    assert_eq!(&rd[RECEIPT_STATEMENTS_ROOT..RECEIPT_BATCH_COUNT], &statements_root);
    assert_eq!(u16::from_le_bytes(rd[RECEIPT_BATCH_COUNT..RECEIPT_TIER].try_into().unwrap()), batch_count);
    assert_eq!(rd[RECEIPT_TIER], tier);
    assert_eq!(rd[RECEIPT_RESERVED], 0);
    assert_eq!(u32::from_le_bytes(rd[RECEIPT_PROOF_LEN..RECEIPT_BYTES].try_into().unwrap()), proof_len as u32);
}

struct SvmHarness {
    svm: LiteSVM,
    writer: Keypair,
}

impl SvmHarness {
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let path = std::env::var_os("DSIG_SOLANA_SBF_SO")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/deploy/dsig_solana_sbf.so")
            });
        svm.add_program_from_file(PROGRAM, &path)
            .unwrap_or_else(|e| panic!("failed to load {}: {e}", path.display()));
        let writer = payer();
        svm.airdrop(&writer.pubkey(), 20_000_000_000).unwrap();
        Self { svm, writer }
    }

    fn signer(&self) -> AccountMeta {
        AccountMeta::new(self.writer.pubkey(), true)
    }

    fn send_with_cu(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>, cu_limit: Option<u32>) -> (TransactionResult, usize) {
        let ix = Instruction { program_id: PROGRAM, accounts, data };
        let ixs = match cu_limit {
            Some(limit) => vec![ComputeBudgetInstruction::set_compute_unit_limit(limit), ix],
            None => vec![ix],
        };
        self.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(
            &ixs,
            Some(&self.writer.pubkey()),
            &[&self.writer],
            self.svm.latest_blockhash(),
        );
        let packet = wincode::serialize(&tx).unwrap().len();
        assert!(packet <= 1232, "tx packet {packet} B exceeds 1,232 B Solana MTU");
        (self.svm.send_transaction(tx), packet)
    }

    fn upload_vk(&mut self, salt: [u8; 32], vk_payload: &[u8]) -> (Address, Vec<u64>, u64) {
        let vk_pda = Address::find_program_address(&[VK_SEED, self.writer.pubkey().as_ref(), &salt], &PROGRAM).0;
        let mut init = vec![OP_INIT_VK];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&(vk_payload.len() as u32).to_le_bytes());
        let (res, _) = self.send_with_cu(vec![self.signer(), rw(vk_pda), ro(SYSTEM)], init, None);
        let init_cu = res.unwrap().compute_units_consumed;

        let mut write_cus = Vec::new();
        for (i, chunk) in vk_payload.chunks(MAX_CHUNK).enumerate() {
            let mut ix = vec![OP_WRITE_VK];
            ix.extend_from_slice(&((i * MAX_CHUNK) as u32).to_le_bytes());
            ix.extend_from_slice(chunk);
            let (r, _) = self.send_with_cu(vec![self.signer(), rw(vk_pda)], ix, None);
            write_cus.push(r.unwrap().compute_units_consumed);
        }

        let (r_freeze, _) = self.send_with_cu(vec![self.signer(), rw(vk_pda)], vec![OP_FREEZE_VK], Some(400_000));
        let freeze_cu = r_freeze.unwrap().compute_units_consumed;
        (vk_pda, [vec![init_cu], write_cus].concat(), freeze_cu)
    }

    fn upload_stage_raw(
        &mut self,
        vk_pda: Address,
        salt: [u8; 32],
        statements_root: Digest,
        batch_count: u16,
        tier: u8,
        proof: &[u8],
    ) -> (Address, u64, Vec<u64>) {
        let stage_pda = Address::find_program_address(&[STAGE_SEED, self.writer.pubkey().as_ref(), &salt], &PROGRAM).0;
        let mut init = vec![OP_INIT_STAGE];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&statements_root);
        init.extend_from_slice(&batch_count.to_le_bytes());
        init.push(tier);
        init.extend_from_slice(&(proof.len() as u32).to_le_bytes());
        let (r_init, _) = self.send_with_cu(
            vec![self.signer(), ro(vk_pda), rw(stage_pda), ro(SYSTEM)],
            init,
            None,
        );
        let init_cu = r_init.unwrap().compute_units_consumed;

        let mut write_cus = Vec::new();
        while self.svm.get_account(&stage_pda).unwrap().data.len() < STAGE_PAYLOAD_OFF + MAX_CHUNK {
            let mut grow = vec![OP_WRITE_STAGE];
            grow.extend_from_slice(&u32::MAX.to_le_bytes());
            let (r, _) = self.send_with_cu(vec![self.signer(), rw(stage_pda)], grow, None);
            write_cus.push(r.unwrap().compute_units_consumed);
        }
        for (i, chunk) in proof.chunks(MAX_CHUNK).enumerate() {
            let mut ix = vec![OP_WRITE_STAGE];
            ix.extend_from_slice(&((i * MAX_CHUNK) as u32).to_le_bytes());
            ix.extend_from_slice(chunk);
            let (r, _) = self.send_with_cu(vec![self.signer(), rw(stage_pda)], ix, None);
            write_cus.push(r.unwrap().compute_units_consumed);
        }
        (stage_pda, init_cu, write_cus)
    }

    fn freeze_stage(&mut self, vk_pda: Address, stage_pda: Address) -> TransactionResult {
        self.send_with_cu(vec![self.signer(), ro(vk_pda), rw(stage_pda)], vec![OP_FREEZE_STAGE], None).0
    }

    fn crank(&mut self, vk_pda: Address, stage_pda: Address, max_steps: u8, row_chunk: u16) -> TransactionResult {
        let mut ix = vec![OP_VERIFY_CRANK, max_steps];
        ix.extend_from_slice(&row_chunk.to_le_bytes());
        self.send_with_cu(vec![ro(vk_pda), rw(stage_pda)], ix, Some(1_400_000)).0
    }

    fn finalize_ephemeral_close(&mut self, stage_pda: Address) -> TransactionResult {
        self.send_with_cu(vec![self.signer(), rw(stage_pda)], vec![OP_FINALIZE_EPHEMERAL_CLOSE], None).0
    }

    fn init_mmr(
        &mut self,
        namespace: [u8; 32],
        pinned_vk_digest: Digest,
    ) -> (Address, TransactionResult) {
        let authority = self.writer.pubkey().to_bytes();
        let mmr_pda =
            Address::find_program_address(&mmr_seeds(&authority, &namespace, &pinned_vk_digest), &PROGRAM).0;
        let ix = init_mmr_ix_data(&namespace, &pinned_vk_digest).to_vec();
        let res = self.send_with_cu(vec![self.signer(), rw(mmr_pda), ro(SYSTEM)], ix, None).0;
        (mmr_pda, res)
    }

    fn close_vk(&mut self, vk_pda: Address) -> TransactionResult {
        self.send_with_cu(vec![self.signer(), rw(vk_pda)], close_vk_ix_data().to_vec(), None).0
    }

    fn close_mmr(&mut self, mmr_pda: Address, recipient: Address) -> TransactionResult {
        self.send_with_cu(
            vec![AccountMeta::new_readonly(self.writer.pubkey(), true), rw(mmr_pda), rw(recipient)],
            close_mmr_ix_data().to_vec(),
            None,
        )
        .0
    }

    fn finalize_append_mmr(&mut self, stage_pda: Address, mmr_pda: Address) -> TransactionResult {
        self.send_with_cu(
            vec![self.signer(), rw(stage_pda), rw(mmr_pda)],
            vec![OP_FINALIZE_APPEND_MMR],
            None,
        )
        .0
    }

    fn verify_mmr_inclusion(
        &mut self,
        mmr_pda: Address,
        leaf_index: u64,
        vk_digest: Digest,
        statements_root: Digest,
        batch_count: u16,
        tier: u8,
        siblings: &[u8],
    ) -> TransactionResult {
        assert_eq!(siblings.len() % 32, 0);
        let mut ix = Vec::with_capacity(1 + 76 + siblings.len());
        ix.push(OP_VERIFY_MMR_INCLUSION);
        ix.extend_from_slice(&leaf_index.to_le_bytes());
        ix.extend_from_slice(&vk_digest);
        ix.extend_from_slice(&statements_root);
        ix.extend_from_slice(&batch_count.to_le_bytes());
        ix.push(tier);
        ix.push((siblings.len() / 32) as u8);
        ix.extend_from_slice(siblings);
        self.send_with_cu(vec![ro(mmr_pda)], ix, None).0
    }

    fn close_stage(&mut self, stage_pda: Address) -> TransactionResult {
        self.send_with_cu(vec![self.signer(), rw(stage_pda)], vec![OP_CLOSE_STAGE], None).0
    }

    /// Run a frozen stage to `PHASE_VERIFIED` using an explicit packed `(max_steps, label)` schedule,
    /// asserting every crank stays strictly under `1,400,000 CU`.
    fn run_packed_cranks(
        &mut self,
        vk_pda: Address,
        stage_pda: Address,
        schedule: &[(u8, &str)],
        row_chunk: u16,
        verbose: bool,
    ) -> Vec<u64> {
        let mut cus = Vec::with_capacity(schedule.len());
        for &(max_steps, label) in schedule {
            let meta = self.crank(vk_pda, stage_pda, max_steps, row_chunk)
                .unwrap_or_else(|e| panic!("crank [{label}] failed: {e:?}"));
            assert!(
                meta.compute_units_consumed <= 1_400_000,
                "crank [{label}] exceeded 1.4M CU: {}",
                meta.compute_units_consumed
            );
            if verbose {
                let acc = self.svm.get_account(&stage_pda).unwrap();
                println!(
                    "  OP_VERIFY_CRANK [{label}] (max_steps={max_steps}): {} CU (next_step={}, next_tree={}, phase={})",
                    meta.compute_units_consumed,
                    acc.data[STAGE_CRANK_STEP],
                    acc.data[STAGE_TREE_CURSOR],
                    acc.data[STAGE_PHASE]
                );
            }
            cus.push(meta.compute_units_consumed);
        }
        let acc = self.svm.get_account(&stage_pda).unwrap();
        assert_eq!(acc.data[STAGE_PHASE], PHASE_VERIFIED, "schedule must complete verification");
        cus
    }
}

fn step_name(step: u8, tree: u8) -> String {
    match step {
        STEP_OUTER => "Outer".into(),
        STEP_SHOUT_T => "ShoutT".into(),
        STEP_SHOUT_GKR => "ShoutGKR".into(),
        STEP_PUB_AND_INNER => "PubInner".into(),
        STEP_WPRG_WEIGHTS => "WprgWeights".into(),
        STEP_INNER_FINAL => "InnerFinal".into(),
        STEP_RING_SWITCH => "RingSwitch(64,d4)".into(),
        STEP_BF_SUMCHECK => "BfSumcheck+Wf0".into(),
        STEP_BF_WFINAL => "BfWf1+PoW+Dom".into(),
        STEP_TREE0_LEAVES => "Tree0Leaves".into(),
        STEP_TREE0_MERKLE => "Tree0Merkle".into(),
        STEP_INNER_TREES => format!("InnerTree{tree}"),
        STEP_FINAL_CHECK => "FinalPoly".into(),
        STEP_DONE => "Done".into(),
        STEP_OUTER_EQ => "OuterEq".into(),
        STEP_OUTER_CONST => "OuterConst".into(),
        STEP_INNER_EQ => "InnerEq".into(),
        STEP_WEIGHT_FOLD => "WeightFold".into(),
        STEP_SLIR_CONST => "SlirConst".into(),
        STEP_SLIR_WEIGHTS => "SlirWeights".into(),
        _ => format!("Step{step}"),
    }
}

#[test]
fn host_prover_and_nostd_verifier_roundtrip_single_and_batched() {
    let (vk1, d1, w1, p1) = build_zklean_word_shout_circuit();
    let (vk2, d2, w2, p2) = conservation_k4_honest();

    // Build B = 4 distinct zkLean instances sharing ONE WprgVk!
    let mut b4_w = Vec::new();
    let mut b4_p = Vec::new();
    for inst in 0..4u64 {
        let (vki, di, wi, pi) = build_zklean_word_shout_instance(
            0x0123_4567_89AB_CDEFu64.wrapping_add(inst.wrapping_mul(0x1111_2222_3333_4444)),
            0xFEDC_BA98_7654_3211u64 ^ (inst.wrapping_mul(0x9E37_79B9_7F4A_7C15)),
        );
        assert_eq!(vki, vk1);
        assert_eq!(di, d1);
        b4_w.push(wi);
        b4_p.push(pi);
    }
    let w_refs: Vec<&[u64]> = b4_w.iter().map(|v| v.as_slice()).collect();
    let p_refs: Vec<&[(u16, u64)]> = b4_p.iter().map(|v| v.as_slice()).collect();

    let cases = [
        ("zklean_b1_m10", vk1.as_slice(), d1, prove_solana_slab(&vk1, &w1, &p1, &[0xA1; 32])),
        ("conservation_k4_b1_m11", vk2.as_slice(), d2, prove_solana_slab(&vk2, &w2, &p2, &[0xB2; 32])),
        ("zklean_b4_m12", vk1.as_slice(), d1, prove_solana_slab_batch(&vk1, &w_refs, &p_refs, &[0xC3; 32])),
    ];

    for (name, vk_payload, vk_digest, proved) in cases {
        assert_eq!(proved.vk_digest, vk_digest);
        let vk_view = VkView::parse(vk_payload).unwrap();
        let steps = host_verify(
            vk_payload,
            proved.vk_digest,
            proved.statements_root,
            proved.batch_count,
            proved.security_tier,
            &proved.proof_bytes,
        )
        .unwrap_or_else(|e| panic!("{name} rejected: err={e}"));
        println!(
            "[host] {name}: B={}, words={}, rows={}, shout_reads={}, proof={} B ({:.2} KiB, {:.2} KiB/stmt), substeps={steps}",
            proved.batch_count,
            vk_view.wprg.num_words,
            vk_view.wprg.num_and_rows,
            vk_view.shout.num_reads,
            proved.proof_bytes.len(),
            proved.proof_bytes.len() as f64 / 1024.0,
            proved.proof_bytes.len() as f64 / (1024.0 * proved.batch_count as f64),
        );
    }
}

/// The Lean kernel's split-run rejection carried through the verifier: `splitEnv` drives the
/// verdict word to `0`, an honest proof of that verdict verifies, and the same proof with the
/// public verdict forged to `1` (statements root recomputed to match) is rejected.
#[test]
fn host_conservation_k4_split_run_verdict_cannot_be_forged() {
    let (vk, vk_digest, witness, pub_words) = conservation_k4_instance(&CONSERVATION_SPLIT_ENV);
    let verdict_word = pub_words[2].0 as usize;
    assert_eq!(witness[verdict_word], 0, "splitEnv verdict must be 0 (tooth_split_rejected)");

    let proved = prove_solana_slab(&vk, &witness, &pub_words, &[0xD4; 32]);
    host_verify(&vk, vk_digest, proved.statements_root, 1, proved.security_tier, &proved.proof_bytes)
        .expect("honest verdict-0 statement verifies");

    // Single `pub_io` block: `[count: u16]` then `(word: u16, value: u64)` entries; the verdict is
    // entry 2, its value's low byte at `2 + 2 * 10 + 2`.
    let verdict_val_off = PROOF_HEADER_BYTES + 2 + 2 * 10 + 2;
    let mut forged = proved.proof_bytes.clone();
    assert_eq!(forged[verdict_val_off], 0);
    forged[verdict_val_off] = 1;
    let (log_b, pub_blocks) = parse_batched_pub_io(&forged).unwrap();
    let forged_root =
        compute_statements_root(&HostKeccak256, log_b, pub_blocks, witness.len()).unwrap();
    let (_, honest_accept_root) = encode_batched_statements(&[&[
        pub_words[0],
        pub_words[1],
        (verdict_word as u16, 1),
    ]]);
    assert_eq!(forged_root, honest_accept_root, "forged block claims verdict 1");
    let err = host_verify(&vk, vk_digest, forged_root, 1, proved.security_tier, &forged)
        .expect_err("forged verdict-1 claim on a split-run turn must be rejected");
    assert_eq!(err, ERR_OUTER_SUMCHECK);
}

/// `OP_CLOSE_VK` answers only to the VK's writer and `OP_CLOSE_MMR` only to the MMR's authority;
/// each returns the account's whole balance and leaves no data behind. Another key cannot create
/// an accumulator at the authority's address.
#[test]
fn litesvm_close_vk_and_mmr_refuse_strangers_and_reclaim_rent_for_the_owner() {
    let (vk_payload, vk_digest, _, _) = build_zklean_word_shout_circuit();
    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([0xC1; 32], &vk_payload);
    let namespace = [0xC2; 32];
    let (mmr_pda, init) = h.init_mmr(namespace, vk_digest);
    init.unwrap();
    let authority_error = |e: FailedTransactionMetadata| {
        assert!(
            matches!(e.err, TransactionError::InstructionError(_, InstructionError::IncorrectAuthority)),
            "expected IncorrectAuthority, got {e:?}"
        );
    };

    let owner = std::mem::replace(&mut h.writer, Keypair::new());
    h.svm.airdrop(&h.writer.pubkey(), 1_000_000_000).unwrap();
    let stranger = h.writer.pubkey();
    authority_error(h.close_vk(vk_pda).unwrap_err());
    authority_error(h.close_mmr(mmr_pda, stranger).unwrap_err());
    let (stranger_mmr, _) = h.init_mmr(namespace, vk_digest);
    assert_ne!(stranger_mmr, mmr_pda, "the authority is part of the accumulator's address");
    assert_eq!(h.svm.get_account(&vk_pda).unwrap().data[0..8], VK_MAGIC[..]);
    assert_eq!(h.svm.get_account(&mmr_pda).unwrap().data[0..8], MMR_MAGIC[..]);

    h.writer = owner;
    let recipient = Address::new_unique();
    let mmr_rent = h.svm.get_balance(&mmr_pda).unwrap();
    h.close_mmr(mmr_pda, recipient).unwrap();
    assert_eq!(h.svm.get_balance(&recipient), Some(mmr_rent));
    assert!(h.svm.get_account(&mmr_pda).is_none_or(|a| a.lamports == 0 && a.data.is_empty()));

    let vk_rent = h.svm.get_balance(&vk_pda).unwrap();
    let before = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    h.close_vk(vk_pda).unwrap();
    let after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert!(after > before && after <= before + vk_rent && after + 10_000 >= before + vk_rent);
    assert!(h.svm.get_account(&vk_pda).is_none_or(|a| a.lamports == 0 && a.data.is_empty()));

    // The authority can start a fresh accumulator at the same address.
    let (again, init) = h.init_mmr(namespace, vk_digest);
    init.unwrap();
    assert_eq!(again, mmr_pda);
    let fresh = h.svm.get_account(&mmr_pda).unwrap();
    assert_eq!(u64::from_le_bytes(fresh.data[MMR_LEAF_COUNT..MMR_ROOT].try_into().unwrap()), 0);
}

#[test]
fn litesvm_prefunded_vk_stage_and_mmr_initialize_and_finalize() {
    let (vk_payload, vk_digest, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x1A; 32]);
    let mut h = SvmHarness::new();

    // A one-lamport donation used to make plain CreateAccount fail permanently for each PDA.
    let vk_salt = [0xA1; 32];
    let vk_pda = Address::find_program_address(
        &[VK_SEED, h.writer.pubkey().as_ref(), &vk_salt],
        &PROGRAM,
    )
    .0;
    prefund_one_lamport(&mut h.svm, vk_pda);
    assert_eq!(h.svm.get_balance(&vk_pda), Some(1));
    let (created_vk, _, _) = h.upload_vk(vk_salt, &vk_payload);
    assert_eq!(created_vk, vk_pda);
    assert_eq!(h.svm.get_account(&vk_pda).unwrap().data[VK_PHASE], PHASE_FROZEN);

    let namespace = [0xA2; 32];
    let authority = h.writer.pubkey().to_bytes();
    let mmr_pda =
        Address::find_program_address(&mmr_seeds(&authority, &namespace, &vk_digest), &PROGRAM).0;
    let legacy_address = Address::find_program_address(&[MMR_SEED, &namespace], &PROGRAM).0;
    let unowned_address =
        Address::find_program_address(&[MMR_SEED, &namespace, &vk_digest], &PROGRAM).0;
    let other_vk_address =
        Address::find_program_address(&mmr_seeds(&authority, &namespace, &[0xEE; 32]), &PROGRAM).0;
    assert_ne!(mmr_pda, legacy_address);
    assert_ne!(mmr_pda, unowned_address);
    assert_ne!(mmr_pda, other_vk_address);
    prefund_one_lamport(&mut h.svm, mmr_pda);
    assert_eq!(h.svm.get_balance(&mmr_pda), Some(1));
    let (created_mmr, init_mmr) = h.init_mmr(namespace, vk_digest);
    assert_eq!(created_mmr, mmr_pda);
    init_mmr.unwrap();

    let (_, zero_pin) = h.init_mmr([0xA3; 32], [0u8; 32]);
    custom(zero_pin.unwrap_err(), ERR_INVALID_MMR);

    let stage_salt = [0xA4; 32];
    let stage_pda = Address::find_program_address(
        &[STAGE_SEED, h.writer.pubkey().as_ref(), &stage_salt],
        &PROGRAM,
    )
    .0;
    prefund_one_lamport(&mut h.svm, stage_pda);
    assert_eq!(h.svm.get_balance(&stage_pda), Some(1));
    let (created_stage, _, _) = h.upload_stage_raw(
        vk_pda,
        stage_salt,
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    assert_eq!(created_stage, stage_pda);
    h.freeze_stage(vk_pda, stage_pda).unwrap();
    let mut cranks = 0;
    while h.svm.get_account(&stage_pda).unwrap().data[STAGE_PHASE] != PHASE_VERIFIED {
        h.crank(vk_pda, stage_pda, 1, DEFAULT_ROW_CHUNK as u16).unwrap();
        cranks += 1;
        assert!(cranks <= 32, "small proof did not reach PHASE_VERIFIED");
    }
    let finalized = h.finalize_append_mmr(stage_pda, mmr_pda).unwrap();
    assert_receipt(
        &finalized,
        vk_digest,
        proved.statements_root,
        1,
        TIER_EVERYDAY80,
        proved.proof_bytes.len(),
    );
    assert!(h.svm.get_account(&stage_pda).is_none(), "stage rent must be refunded");
    let mmr = h.svm.get_account(&mmr_pda).unwrap();
    assert_eq!(&mmr.data[MMR_AUTHORITY..MMR_NAMESPACE], &authority);
    assert_eq!(&mmr.data[MMR_NAMESPACE..MMR_PINNED_VK_DIGEST], &namespace);
    assert_eq!(&mmr.data[MMR_PINNED_VK_DIGEST..MMR_LEAF_COUNT], &vk_digest);
    assert_eq!(
        u64::from_le_bytes(mmr.data[MMR_LEAF_COUNT..MMR_ROOT].try_into().unwrap()),
        1
    );
}

#[test]
fn litesvm_sbfv3_profile_substeps_and_benchmark1_zklean_b1() {
    let (vk_payload, vk_digest, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x11; 32]);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    println!(
        "\n=== Benchmark 1: zkLean Word + 16x256 ShoutRead (B=1, m=11, Everyday80 >=81.364634b QROM@2^40 / >=113.893740b classical@2^64) ==="
    );
    println!(
        "VK payload: {} B (words={}, rows={}, terms={}, shout={}x{}) | Proof: {} B ({:.2} KiB)",
        vk_payload.len(),
        vk_view.wprg.num_words,
        vk_view.wprg.num_and_rows,
        vk_view.wprg.total_terms,
        vk_view.shout.num_reads,
        vk_view.shout.table_len(),
        proved.proof_bytes.len(),
        proved.proof_bytes.len() as f64 / 1024.0
    );

    let mut h = SvmHarness::new();
    let (vk_pda, vk_upload_cus, vk_freeze_cu) = h.upload_vk([1u8; 32], &vk_payload);
    println!(
        "WprgVk upload: {} txs (init={} CU, freeze={} CU)",
        vk_upload_cus.len() + 1,
        vk_upload_cus[0],
        vk_freeze_cu
    );

    // First run a per-substep CU profile on stage A (then close for 100% rent refund) to inspect exact sub-step budgets!
    let (st_prof, _, _) = h.upload_stage_raw(
        vk_pda,
        [2u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    h.freeze_stage(vk_pda, st_prof).unwrap();
    let mut prof_total = 0u64;
    println!("  [Substep CU profile]:");
    loop {
        let acc = h.svm.get_account(&st_prof).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let cu = h.crank(vk_pda, st_prof, 1, DEFAULT_ROW_CHUNK as u16).unwrap().compute_units_consumed;
        prof_total += cu;
        println!("    - {lbl}: {cu} CU");
    }
    println!("  [Substep sum]: {prof_total} CU");
    let fin_prof = h.finalize_ephemeral_close(st_prof).unwrap();
    assert_receipt(&fin_prof, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    println!("  OP_FINALIZE_EPHEMERAL_CLOSE (0 permanent accounts, 0 lamports): {} CU", fin_prof.compute_units_consumed);

    // Now run packed verification schedule and verify 100% rent refund (0 permanent lamports locked)!
    let bal_before = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st_pack, stage_init_cu, stage_write_cus) = h.upload_stage_raw(
        vk_pda,
        [3u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let stage_rent = h.svm.get_balance(&st_pack).unwrap();
    let freeze_cu = h.freeze_stage(vk_pda, st_pack).unwrap().compute_units_consumed;

    let mut crank_cus = Vec::new();
    // 16 substeps (`word_vars = 8` commits at m = 11 since the HVZK mask; 4 inner trees) packed
    // into 8 cranks (every crank strictly < 1.34M CU).
    let schedule = [
        (2u8, "Crank1:Outer+ShoutT"),
        (3u8, "Crank2:ShoutGKR+PubInner+WprgWeights"),
        (3u8, "Crank3:InnerFinal+RingSwitch(d4)+BfSumcheck+Wf0"),
        (1u8, "Crank4:BfWf1+Mask+PoW+Dom"),
        (2u8, "Crank5:Tree0Leaves+Tree0Merkle"),
        (1u8, "Crank6:InnerTree1"),
        (2u8, "Crank7:InnerTree2+InnerTree3"),
        (2u8, "Crank8:InnerTree4+FinalPoly"),
    ];
    crank_cus.extend(h.run_packed_cranks(vk_pda, st_pack, &schedule, DEFAULT_ROW_CHUNK as u16, true));

    let fin_meta = h.finalize_ephemeral_close(st_pack).unwrap();
    assert_receipt(&fin_meta, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    let fin_cu = fin_meta.compute_units_consumed;
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin_cu;
    println!(
        "Benchmark 1 TOTAL: {} CU across {} packed verify cranks (+1 ephemeral finalize {} CU) | Stage upload: {} txs (init={}, freeze={}) | Permanent rent: 0 lamports (100% of {} stage lamports refunded)",
        total_verify_cu,
        crank_cus.len(),
        fin_cu,
        1 + stage_write_cus.len() + 1,
        stage_init_cu,
        freeze_cu,
        stage_rent
    );

    assert!(h.svm.get_account(&st_pack).is_none(), "stage PDA must be closed");
    let total_txs = (1 + stage_write_cus.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(
        bal_before - bal_after,
        total_txs * 5_000,
        "0 permanent lamports locked — 100% of temporary staging rent must be refunded!"
    );
}

#[test]
fn litesvm_sbfv3_benchmark2_conservation_k4_b1_and_mmr() {
    let (vk_payload, vk_digest, witness, pub_words) = conservation_k4_honest();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x33; 32]);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    println!(
        "\n=== Benchmark 2: Lean K=4 Conservation Kernel conservation_k4.wprog (B=1, m=11, Everyday80) ==="
    );
    assert!(!vk_view.shout.enabled());
    println!(
        "VK payload: {} B (words={}, rows={}, terms={}) | Proof: {} B ({:.2} KiB)",
        vk_payload.len(),
        vk_view.wprg.num_words,
        vk_view.wprg.num_and_rows,
        vk_view.wprg.total_terms,
        proved.proof_bytes.len(),
        proved.proof_bytes.len() as f64 / 1024.0
    );

    let mut h = SvmHarness::new();
    let (vk_pda, vk_upload_cus, vk_freeze_cu) = h.upload_vk([11u8; 32], &vk_payload);
    println!("WprgVk upload: {} txs (freeze={} CU)", vk_upload_cus.len() + 1, vk_freeze_cu);

    // Initialize fixed-size 1,680 B MMR accumulator ONCE.
    let (mmr_pda, mmr_init_res) = h.init_mmr([0xAA; 32], vk_digest);
    let mmr_init_cu = mmr_init_res.unwrap().compute_units_consumed;
    let mmr_rent = h.svm.get_balance(&mmr_pda).unwrap();
    assert_eq!(h.svm.get_account(&mmr_pda).unwrap().data.len(), MMR_BYTES);
    println!("OP_INIT_MMR (1,680 B fixed forever): {} CU (one-time rent={} lamports)", mmr_init_cu, mmr_rent);
    let foreign_vk = [0xEE; 32];
    assert_ne!(foreign_vk, vk_digest);
    let (foreign_pinned_mmr, foreign_init) = h.init_mmr([0xAD; 32], foreign_vk);
    foreign_init.unwrap();

    // Profile substeps first on stage A.
    let (st_prof, _, _) = h.upload_stage_raw(
        vk_pda,
        [12u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    h.freeze_stage(vk_pda, st_prof).unwrap();
    let mut prof_total = 0u64;
    println!("  [Substep CU profile]:");
    loop {
        let acc = h.svm.get_account(&st_prof).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let cu = h.crank(vk_pda, st_prof, 1, CONSERVATION_K4_ROW_CHUNK).unwrap().compute_units_consumed;
        prof_total += cu;
        println!("    - {lbl}: {cu} CU");
    }
    println!("  [Substep sum]: {prof_total} CU");
    // A stage verified under `vk_digest` is foreign to an MMR pinned to `foreign_vk`.
    custom(h.finalize_append_mmr(st_prof, foreign_pinned_mmr).unwrap_err(), ERR_VK_MISMATCH);
    let rejected_mmr = h.svm.get_account(&foreign_pinned_mmr).unwrap();
    assert_eq!(&rejected_mmr.data[MMR_PINNED_VK_DIGEST..MMR_LEAF_COUNT], &foreign_vk);
    assert_eq!(&rejected_mmr.data[MMR_LEAF_COUNT..MMR_ROOT], &[0u8; 8]);
    assert_eq!(h.svm.get_account(&st_prof).unwrap().data[STAGE_PHASE], PHASE_VERIFIED);
    h.finalize_ephemeral_close(st_prof).unwrap();

    // Run packed cranks + OP_FINALIZE_APPEND_MMR + OP_VERIFY_MMR_INCLUSION.
    let bal_before = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st_pack, stage_init_cu, stage_write_cus) = h.upload_stage_raw(
        vk_pda,
        [13u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let stage_rent = h.svm.get_balance(&st_pack).unwrap();
    let freeze_cu = h.freeze_stage(vk_pda, st_pack).unwrap().compute_units_consumed;

    // 15 substeps (no ShoutRead; 440 rows in two 224-row WprgWeights chunks; 4 inner trees)
    // packed into 10 cranks.
    let schedule = [
        (1u8, "Crank1:Outer"),
        (1u8, "Crank2:PubInner"),
        (1u8, "Crank3:WprgWeights(rows 0..224)"),
        (2u8, "Crank4:WprgWeights(rows 224..440)+InnerFinal"),
        (2u8, "Crank5:RingSwitch(d4)+BfSumcheck+Wf0"),
        (1u8, "Crank6:BfWf1+Mask+PoW+Dom"),
        (2u8, "Crank7:Tree0Leaves+Tree0Merkle"),
        (1u8, "Crank7b:InnerTree1"),
        (2u8, "Crank8:InnerTree2+InnerTree3"),
        (2u8, "Crank9:InnerTree4+FinalPoly"),
    ];
    let crank_cus = h.run_packed_cranks(vk_pda, st_pack, &schedule, CONSERVATION_K4_ROW_CHUNK, true);

    let fin_meta = h.finalize_append_mmr(st_pack, mmr_pda).unwrap();
    assert_receipt(&fin_meta, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    let fin_cu = fin_meta.compute_units_consumed;
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin_cu;

    // Verify 0 new lamports locked in MMR and 100% stage rent refunded!
    assert!(h.svm.get_account(&st_pack).is_none());
    assert_eq!(h.svm.get_account(&mmr_pda).unwrap().data.len(), MMR_BYTES);
    assert_eq!(h.svm.get_balance(&mmr_pda).unwrap(), mmr_rent);
    let total_txs = (1 + stage_write_cus.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(bal_before - bal_after, total_txs * 5_000, "0 new permanent lamports locked on MMR append!");

    // Check MMR inclusion via recent_ring fast path (0 siblings).
    let inc_cu = h
        .verify_mmr_inclusion(mmr_pda, 0, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, &[])
        .unwrap()
        .compute_units_consumed;
    println!(
        "Benchmark 2 TOTAL: {} CU across {} packed cranks (+OP_FINALIZE_APPEND_MMR={} CU) | OP_VERIFY_MMR_INCLUSION(recent)={} CU | Stage upload: {} txs (init={}, freeze={}, temp_rent={}) | Permanent rent delta: 0 lamports",
        total_verify_cu,
        crank_cus.len(),
        fin_cu,
        inc_cu,
        1 + stage_write_cus.len() + 1,
        stage_init_cu,
        freeze_cu,
        stage_rent
    );
}

#[test]
fn litesvm_sbfv3_benchmark3_batched_b4_zklean_shout_cpi_and_mmr_history() {
    let mut witnesses = Vec::new();
    let mut pub_words_owned = Vec::new();
    let mut vk_payload = Vec::new();
    let mut vk_digest = [0u8; 32];
    for inst in 0..4u64 {
        let (vp, vd, w, pw) = build_zklean_word_shout_instance(
            0x1020_3040_5060_7080u64.wrapping_add(inst.wrapping_mul(0x2468_ACE0_1357_9BDF)),
            0xAAAA_BBBB_CCCC_DDDDu64 ^ inst.wrapping_mul(0x0101_0101_0101_0101),
        );
        if inst == 0 {
            vk_payload = vp;
            vk_digest = vd;
        } else {
            assert_eq!(vd, vk_digest);
        }
        witnesses.push(w);
        pub_words_owned.push(pw);
    }
    let w_refs: Vec<&[u64]> = witnesses.iter().map(|v| v.as_slice()).collect();
    let p_refs: Vec<&[(u16, u64)]> = pub_words_owned.iter().map(|v| v.as_slice()).collect();
    let proved = prove_solana_slab_batch(&vk_payload, &w_refs, &p_refs, &[0x77; 32]);
    let vk_view = VkView::parse(&vk_payload).unwrap();

    println!(
        "\n=== Benchmark 3: B=4 Batched zkLean Word + 16x256 ShoutRead in ONE Proof (m=12, Everyday80 >=81.360033b QROM@2^40 / >=112.945892b classical@2^64) ==="
    );
    println!(
        "VK payload: {} B | Proof: {} B ({:.2} KiB total, {:.2} KiB / statement)",
        vk_payload.len(),
        proved.proof_bytes.len(),
        proved.proof_bytes.len() as f64 / 1024.0,
        proved.proof_bytes.len() as f64 / (1024.0 * 4.0)
    );

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([21u8; 32], &vk_payload);

    // Profile substeps first for B=4 (m=12).
    let (st_prof, _, _) = h.upload_stage_raw(
        vk_pda,
        [22u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    h.freeze_stage(vk_pda, st_prof).unwrap();
    let mut prof_total = 0u64;
    println!("  [B=4 Substep CU profile]:");
    loop {
        let acc = h.svm.get_account(&st_prof).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let cu = h.crank(vk_pda, st_prof, 1, DEFAULT_ROW_CHUNK as u16).unwrap().compute_units_consumed;
        prof_total += cu;
        println!("    - {lbl}: {cu} CU");
    }
    println!("  [B=4 Substep sum]: {prof_total} CU ({} CU / statement)", prof_total / 4);
    h.finalize_ephemeral_close(st_prof).unwrap();

    // Sink A: Zero-rent OP_FINALIZE_EPHEMERAL_CLOSE on B=4 proof.
    let bal_before_a = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st_a, _, w_a) = h.upload_stage_raw(
        vk_pda,
        [23u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let freeze_cu = h.freeze_stage(vk_pda, st_a).unwrap().compute_units_consumed;
    // 16 substeps for B=4 (m=12, 4 inner trees) packed into 9 cranks (2.25 cranks/stmt, all <= 1.32M CU).
    let schedule = [
        (2u8, "Crank1:Outer(B=4)+ShoutT"),
        (2u8, "Crank2:ShoutGKR+PubInner"),
        (3u8, "Crank3:WprgWeights+InnerFinal+RingSwitch(d4)"),
        (1u8, "Crank4:BfSumcheck(m=12)+Wf0"),
        (1u8, "Crank4b:BfWf1+Mask+PoW+Dom"),
        (2u8, "Crank5:Tree0Leaves+Tree0Merkle"),
        (1u8, "Crank6:InnerTree1"),
        (1u8, "Crank7:InnerTree2"),
        (3u8, "Crank8:InnerTree3+InnerTree4+FinalPoly"),
    ];
    let crank_cus = h.run_packed_cranks(vk_pda, st_a, &schedule, DEFAULT_ROW_CHUNK as u16, true);
    let fin_a = h.finalize_ephemeral_close(st_a).unwrap();
    assert_receipt(&fin_a, vk_digest, proved.statements_root, 4, TIER_EVERYDAY80, proved.proof_bytes.len());
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin_a.compute_units_consumed;
    let total_txs_a = (1 + w_a.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after_a = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(bal_before_a - bal_after_a, total_txs_a * 5_000, "0 permanent lamports locked!");
    println!(
        "Benchmark 3 (B=4 Ephemeral CPI) TOTAL: {} CU ({} CU / statement) across {} packed cranks | freeze={} CU | finalize={} CU | upload={} txs ({:.1} txs / stmt) | 0 permanent lamports",
        total_verify_cu,
        total_verify_cu / 4,
        crank_cus.len(),
        freeze_cu,
        fin_a.compute_units_consumed,
        1 + w_a.len() + 1,
        (1 + w_a.len() + 1) as f64 / 4.0
    );

    // Sink B: Fixed-size 1,680 B MMR accumulator tested across 17 real verified proofs (testing BOTH
    // recent_ring `< 1,000 CU` fast path AND evicted historical peak `< 5,000 CU` proof!).
    // Use a distinct `B = 1` verified proof at `leaf_index = 0` and `B = 4` verified proofs at
    // `leaf_index = 1..17` so `leaf 0 != leaf 1` and wrong-index tamper testing is cryptographically strict!
    let (_, _, w0_single, p0_single) = build_zklean_word_shout_circuit();
    let proved_leaf0 = prove_solana_slab(&vk_payload, &w0_single, &p0_single, &[0x10; 32]);
    let schedule_b1 = [
        (2u8, "B1-1"),
        (3u8, "B1-2"),
        (3u8, "B1-3"),
        (1u8, "B1-4"),
        (2u8, "B1-5"),
        (1u8, "B1-6"),
        (2u8, "B1-7"),
        (2u8, "B1-8"),
    ];

    let (mmr_pda, mmr_init) = h.init_mmr([0xBB; 32], vk_digest);
    mmr_init.unwrap();
    let mmr_rent = h.svm.get_balance(&mmr_pda).unwrap();
    let mut host_mmr = HostMmr::new();

    let leaf0 = hash_stmt_leaf(&HostKeccak256, &vk_digest, &proved_leaf0.statements_root, 1, TIER_EVERYDAY80);
    let leaf_b4 = hash_stmt_leaf(&HostKeccak256, &vk_digest, &proved.statements_root, 4, TIER_EVERYDAY80);
    assert_ne!(leaf0, leaf_b4);
    let mut max_append_cu = 0u64;
    for round in 0..17u8 {
        let bal0 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
        let salt = [100 + round; 32];
        let (p_cur, sched_cur, leaf_cur) = if round == 0 {
            (&proved_leaf0, &schedule_b1[..], leaf0)
        } else {
            (&proved, &schedule[..], leaf_b4)
        };
        let (st, _, w_cus) = h.upload_stage_raw(
            vk_pda,
            salt,
            p_cur.statements_root,
            p_cur.batch_count,
            p_cur.security_tier,
            &p_cur.proof_bytes,
        );
        h.freeze_stage(vk_pda, st).unwrap();
        let _ = h.run_packed_cranks(vk_pda, st, sched_cur, DEFAULT_ROW_CHUNK as u16, false);
        let fin_m = h.finalize_append_mmr(st, mmr_pda).unwrap();
        assert_receipt(
            &fin_m,
            vk_digest,
            p_cur.statements_root,
            p_cur.batch_count,
            TIER_EVERYDAY80,
            p_cur.proof_bytes.len(),
        );
        max_append_cu = max_append_cu.max(fin_m.compute_units_consumed);
        host_mmr.push(leaf_cur);
        assert_eq!(h.svm.get_account(&mmr_pda).unwrap().data.len(), MMR_BYTES);
        assert_eq!(h.svm.get_balance(&mmr_pda).unwrap(), mmr_rent, "0 new lamports per MMR append!");
        let bal1 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
        let txs = (1 + w_cus.len() + 1 + sched_cur.len() + 1) as u64;
        assert_eq!(bal0 - bal1, txs * 5_000, "100% stage rent refunded on MMR append #{round}!");
    }

    // Check recent_ring fast path on leaf_index = 16 (0 siblings).
    let recent_cu = h
        .verify_mmr_inclusion(mmr_pda, 16, vk_digest, proved.statements_root, 4, TIER_EVERYDAY80, &[])
        .unwrap()
        .compute_units_consumed;
    // Check historical mountain-peak inclusion on evicted leaf_index = 0 (height-4 peak -> 4 siblings).
    let sibs_0 = host_mmr.inclusion_siblings_bytes(0);
    assert_eq!(sibs_0.len(), 4 * 32);
    let hist_cu = h
        .verify_mmr_inclusion(mmr_pda, 0, vk_digest, proved_leaf0.statements_root, 1, TIER_EVERYDAY80, &sibs_0)
        .unwrap()
        .compute_units_consumed;
    println!(
        "MMR 17-proof test (65 total statements in 1,680 B PDA, 0 lamports/proof): max OP_FINALIZE_APPEND_MMR={} CU | OP_VERIFY_MMR_INCLUSION(recent_ring, 0 sibs)={} CU | OP_VERIFY_MMR_INCLUSION(evicted leaf 0, 4 sibs)={} CU",
        max_append_cu, recent_cu, hist_cu
    );
    assert!(recent_cu < 1_000, "recent_ring inclusion should be < 1,000 CU, got {recent_cu}");
    assert!(hist_cu < 5_000, "historical peak inclusion should be < 5,000 CU, got {hist_cu}");

    // Adversarial MMR inclusion tamper checks on the 17-leaf MMR!
    // 1. Evicted leaf 0 attempting recent_ring (0 siblings) -> ERR_MMR_INCLUSION.
    custom(
        h.verify_mmr_inclusion(mmr_pda, 0, vk_digest, proved_leaf0.statements_root, 1, TIER_EVERYDAY80, &[]).unwrap_err(),
        ERR_MMR_INCLUSION,
    );
    // 2. Forged sibling byte on leaf 0 -> ERR_MMR_INCLUSION.
    let mut bad_sibs = sibs_0.clone();
    bad_sibs[32] ^= 1;
    custom(
        h.verify_mmr_inclusion(mmr_pda, 0, vk_digest, proved_leaf0.statements_root, 1, TIER_EVERYDAY80, &bad_sibs).unwrap_err(),
        ERR_MMR_INCLUSION,
    );
    // 3. Wrong leaf_index (1 with leaf 0's preimage & siblings) -> ERR_MMR_INCLUSION.
    custom(
        h.verify_mmr_inclusion(mmr_pda, 1, vk_digest, proved_leaf0.statements_root, 1, TIER_EVERYDAY80, &sibs_0).unwrap_err(),
        ERR_MMR_INCLUSION,
    );
    // 4. Forged batch_count (2 instead of 4) on recent_ring leaf 16 -> ERR_MMR_INCLUSION.
    custom(
        h.verify_mmr_inclusion(mmr_pda, 16, vk_digest, proved.statements_root, 2, TIER_EVERYDAY80, &[]).unwrap_err(),
        ERR_MMR_INCLUSION,
    );
    // 5. Out-of-bounds leaf_index = 17 -> ERR_MMR_INCLUSION.
    custom(
        h.verify_mmr_inclusion(mmr_pda, 17, vk_digest, proved.statements_root, 4, TIER_EVERYDAY80, &[]).unwrap_err(),
        ERR_MMR_INCLUSION,
    );
    let _ = vk_view;
    println!("  [tamper PASS] All 5 adversarial MMR inclusion attacks deterministically rejected with ERR_MMR_INCLUSION");
}

#[test]
fn litesvm_sbfv3_benchmark4_batched_b8_zklean_shout_sub_1_tx_per_statement() {
    let mut witnesses = Vec::new();
    let mut pub_words_owned = Vec::new();
    let mut vk_payload = Vec::new();
    let mut vk_digest = [0u8; 32];
    for inst in 0..8u64 {
        let (vp, vd, w, pw) = build_zklean_word_shout_instance(
            0x3141_5926_5358_9793u64.wrapping_add(inst.wrapping_mul(0x1234_5678_9ABC_DEF1)),
            0x5555_AAAA_3333_CCCCu64 ^ inst.wrapping_mul(0x0F0F_0F0F_0F0F_0F0F),
        );
        if inst == 0 {
            vk_payload = vp;
            vk_digest = vd;
        } else {
            assert_eq!(vd, vk_digest);
        }
        witnesses.push(w);
        pub_words_owned.push(pw);
    }
    let w_refs: Vec<&[u64]> = witnesses.iter().map(|v| v.as_slice()).collect();
    let p_refs: Vec<&[(u16, u64)]> = pub_words_owned.iter().map(|v| v.as_slice()).collect();
    let proved = prove_solana_slab_batch(&vk_payload, &w_refs, &p_refs, &[0x88; 32]);
    println!(
        "\n=== Benchmark 4: B=8 Batched zkLean Word + 16x256 ShoutRead in ONE Proof (m=13, Everyday80 >=81.350876b QROM@2^40 / >=111.972692b classical@2^64) ==="
    );
    println!(
        "VK payload: {} B | Proof: {} B ({:.2} KiB total, {:.2} KiB / statement)",
        vk_payload.len(),
        proved.proof_bytes.len(),
        proved.proof_bytes.len() as f64 / 1024.0,
        proved.proof_bytes.len() as f64 / (1024.0 * 8.0)
    );

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([61u8; 32], &vk_payload);
    let bal_before = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st, _, w_cus) = h.upload_stage_raw(
        vk_pda,
        [62u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let freeze_cu = h.freeze_stage(vk_pda, st).unwrap().compute_units_consumed;
    // 17 substeps for B=8 (m=13, 5 inner trees) packed into 9 cranks (1.125 cranks / statement, all < 1.38M CU!).
    let schedule = [
        (2u8, "Crank1:Outer(B=8)+ShoutT"),
        (2u8, "Crank2:ShoutGKR+PubInner"),
        (3u8, "Crank3:WprgWeights+InnerFinal+RingSwitch(d4)"),
        (1u8, "Crank4:BfSumcheck(m=13)+Wf0"),
        (1u8, "Crank5:BfWf1+PoW"),
        (2u8, "Crank6:Dom+Tree0Leaves+Tree0Merkle"),
        (1u8, "Crank7:InnerTree1"),
        (1u8, "Crank8:InnerTree2"),
        (1u8, "Crank9:InnerTree3"),
        (3u8, "Crank10:InnerTree4+InnerTree5+FinalPoly"),
    ];
    let crank_cus = h.run_packed_cranks(vk_pda, st, &schedule, DEFAULT_ROW_CHUNK as u16, true);
    let fin = h.finalize_ephemeral_close(st).unwrap();
    assert_receipt(&fin, vk_digest, proved.statements_root, 8, TIER_EVERYDAY80, proved.proof_bytes.len());
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin.compute_units_consumed;
    let total_txs = (1 + w_cus.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(bal_before - bal_after, total_txs * 5_000, "0 permanent lamports locked!");
    println!(
        "Benchmark 4 (B=8 Ephemeral CPI) TOTAL: {} CU ({} CU / statement!) across {} packed cranks ({:.2} cranks / stmt) | freeze={} CU | finalize={} CU | upload={} txs ({:.1} txs / stmt) | 0 permanent lamports",
        total_verify_cu,
        total_verify_cu / 8,
        crank_cus.len(),
        crank_cus.len() as f64 / 8.0,
        freeze_cu,
        fin.compute_units_consumed,
        1 + w_cus.len() + 1,
        (1 + w_cus.len() + 1) as f64 / 8.0
    );
}

#[test]
fn litesvm_sbfv3_adversarial_tamper_suite_batch_instance_and_all_phases() {
    let (vk_payload, vk_digest, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x55; 32]);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    let rv = vk_view.wprg.row_vars();
    let wv = vk_view.wprg.word_vars();

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([31u8; 32], &vk_payload);
    let (mmr_pda, init_mmr) = h.init_mmr([0xCC; 32], vk_digest);
    init_mmr.unwrap();

    // 1. Wrong statements_root rejected at OP_FREEZE_STAGE, premature cranks/finalizes rejected,
    //    and OP_CLOSE_STAGE refunds 100% of temporary rent!
    let mut wrong_root = proved.statements_root;
    wrong_root[0] ^= 1;
    let bal0 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st1, _, w1) = h.upload_stage_raw(vk_pda, [41u8; 32], wrong_root, 1, TIER_EVERYDAY80, &proved.proof_bytes);
    custom(h.crank(vk_pda, st1, 1, DEFAULT_ROW_CHUNK as u16).unwrap_err(), ERR_NOT_FROZEN);
    custom(h.freeze_stage(vk_pda, st1).unwrap_err(), ERR_PUBLIC_IO_MISMATCH);
    custom(h.finalize_ephemeral_close(st1).unwrap_err(), ERR_NOT_VERIFIED);
    custom(h.finalize_append_mmr(st1, mmr_pda).unwrap_err(), ERR_NOT_VERIFIED);
    h.close_stage(st1).unwrap();
    assert!(h.svm.get_account(&st1).is_none());
    let bal1 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let expected_fees = (1 + w1.len() + 4 + 1) as u64 * 5_000;
    assert_eq!(bal0 - bal1, expected_fees, "100% of aborted stage rent must be refunded");
    println!("  [tamper PASS] Premature crank/finalize + wrong statements_root rejected; 100% rent refunded");

    // 2. Tampered batch instance `b = 2` `pub_io` inside a real `B = 4` proof!
    let mut witnesses_b4 = Vec::new();
    let mut pubs_b4 = Vec::new();
    for inst in 0..4u64 {
        let (_, _, w, pw) = build_zklean_word_shout_instance(
            0x2000u64 + inst * 0x1337,
            0x9000u64 ^ (inst * 0x4242),
        );
        witnesses_b4.push(w);
        pubs_b4.push(pw);
    }
    let w_refs: Vec<&[u64]> = witnesses_b4.iter().map(|v| v.as_slice()).collect();
    let p_refs: Vec<&[(u16, u64)]> = pubs_b4.iter().map(|v| v.as_slice()).collect();
    let proved_b4 = prove_solana_slab_batch(&vk_payload, &w_refs, &p_refs, &[0x99; 32]);

    // Offset to instance `b = 2`'s output value inside proof_bytes:
    // Each pub_io block has 3 words -> `2 + 3 * 10 = 32 B`, so instance 2 starts at `44 + 2 * 32 = 108`.
    let b2_val_off = PROOF_HEADER_BYTES + 2 * (2 + 10 * 3) + 2 + 2 * 10 + 2;
    let mut bad_b4 = proved_b4.proof_bytes.clone();
    bad_b4[b2_val_off] ^= 1;

    // 2a. With honest statements_root -> rejected immediately at OP_FREEZE_STAGE (ERR_PUBLIC_IO_MISMATCH).
    let (st_b2a, _, _) = h.upload_stage_raw(
        vk_pda,
        [42u8; 32],
        proved_b4.statements_root,
        4,
        TIER_EVERYDAY80,
        &bad_b4,
    );
    custom(h.freeze_stage(vk_pda, st_b2a).unwrap_err(), ERR_PUBLIC_IO_MISMATCH);
    h.close_stage(st_b2a).unwrap();

    // 2b. Even if attacker recomputes statements_root to match forged b=2 pub_io -> rejected cryptographically!
    let (log_b, bad_pub_blocks) = parse_batched_pub_io(&bad_b4).unwrap();
    let forged_root = compute_statements_root(&HostKeccak256, log_b, bad_pub_blocks, vk_view.wprg.num_words).unwrap();
    assert_ne!(forged_root, proved_b4.statements_root);
    let (st_b2b, _, _) = h.upload_stage_raw(vk_pda, [43u8; 32], forged_root, 4, TIER_EVERYDAY80, &bad_b4);
    h.freeze_stage(vk_pda, st_b2b).unwrap();
    custom(h.crank(vk_pda, st_b2b, 1, DEFAULT_ROW_CHUNK as u16).unwrap_err(), ERR_OUTER_SUMCHECK);
    h.close_stage(st_b2b).unwrap();
    println!("  [tamper PASS] Tampered batch instance b=2 pub_io rejected (both statements_root & transcript binding)");

    // 3. All 7 cryptographic phase tamper checks on v2 proof!
    let pub_io_len = 2 + 10 * pub_words.len();
    let outer_off = PROOF_HEADER_BYTES + pub_io_len;
    let outer_bytes = (6 + rv + 1) * 72 + 72;
    let shout_off = outer_off + outer_bytes;
    let shout_bytes = 24 + 8 * 48 + 24 + (4 + 5 + 6) * 72 + 3 * 48;
    let inner_off = shout_off + shout_bytes;
    // HVZK mask sum `G`, the rounds, `seg_val`, and the mask evaluation `g(rho)`.
    let inner_bytes = 24 + (6 + wv + 1) * 48 + 2 * 24;
    let rs_off = inner_off + inner_bytes;
    let bf_off = rs_off + 64 * 24;
    let bf = dsig_solana_sbf::pcs::BaseFoldParams::everyday80(wv).unwrap();
    let pow_off = bf_off + 24 + bf.total_folds() * 48 + (bf.num_trees - 1) * 32 + (1 << bf.final_vars) * 24;
    let last_byte = proved.proof_bytes.len() - 1;

    for (case_idx, (name, flip_off, expect_err)) in [
        ("tampered WPRG outer sumcheck", outer_off + 72, ERR_OUTER_SUMCHECK),
        ("tampered ShoutRead v_read", shout_off, ERR_SHOUT_SUMCHECK),
        ("tampered unified inner sumcheck", inner_off, ERR_INNER_SUMCHECK),
        ("tampered Ring-Switching s[0]", rs_off, ERR_RING_SWITCH),
        ("tampered BaseFold sumcheck", bf_off + 24, ERR_BASEFOLD_SUMCHECK),
        ("tampered PoW grinding nonce", pow_off, ERR_POW_FAILED),
        ("tampered trailing Merkle sibling", last_byte, ERR_MERKLE_FAILED),
    ]
    .into_iter()
    .enumerate()
    {
        let mut bad = proved.proof_bytes.clone();
        bad[flip_off] ^= 1;
        let salt = [50 + case_idx as u8; 32];
        let (st, _, _) = h.upload_stage_raw(vk_pda, salt, proved.statements_root, 1, TIER_EVERYDAY80, &bad);
        h.freeze_stage(vk_pda, st).unwrap();

        let mut caught = None;
        for _ in 0..20 {
            let acc = h.svm.get_account(&st).unwrap();
            if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
                break;
            }
            match h.crank(vk_pda, st, 1, DEFAULT_ROW_CHUNK as u16) {
                Ok(_) => continue,
                Err(e) => {
                    caught = Some(e);
                    break;
                }
            }
        }
        let err = caught.unwrap_or_else(|| panic!("case '{name}' MUST be rejected on-chain!"));
        custom(err, expect_err);
        h.close_stage(st).unwrap();
        assert!(h.svm.get_account(&st).is_none());
        println!("  [tamper PASS] {name} deterministically rejected with Custom({expect_err})");
    }
}


/// A causal circuit with the term density of a Keccak chi row: row `r` defines word `20 + r` as
/// `(~A & B) ^ C`, each of `A`, `B`, `C` an XOR of 11 earlier words under two rotation amounts.
/// Words `0..12` are public.
fn build_dense_chain_instance(rows: usize, seed: u64) -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    let mut st = seed;
    let mut next = move || {
        st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        st >> 11
    };
    let mut b = LeanWprgBuilder::new(20);
    let mut words: Vec<u64> = (0..20).map(|_| next().wrapping_mul(0x9E37_79B9_7F4A_7C15)).collect();
    for r in 0..rows {
        let out = b.alloc_word();
        assert_eq!(out, 20 + r);
        let mut side = |words: &[u64]| {
            let rot = (next() % 63 + 1) as u8;
            let rot1 = (rot % 63) + 1;
            let mut terms = Vec::with_capacity(11);
            let mut val = 0u64;
            for k in 0..11 {
                let w = out - 1 - (next() as usize % out.min(50));
                let op = LeanShiftOp::Rotr64(if k < 6 { rot } else { rot1 });
                val ^= op.apply(words[w]);
                terms.push((w, op));
            }
            (terms, val)
        };
        let (ta, va) = side(&words);
        let (tb, vb) = side(&words);
        let (mut tc, vc) = side(&words);
        let cc = if r % 25 == 0 { next() } else { 0 };
        tc.push((out, LeanShiftOp::Id));
        words.push((!va & vb) ^ vc ^ cc);
        b.push_row(u64::MAX, ta, 0, tb, cc, tc);
    }
    b.output_words = 12;
    let wprg = b.encode();
    let (vk_payload, vk_digest) = encode_vk_payload(&wprg, &[], &[]);
    let pub_words: Vec<(u16, u64)> = (0..12).map(|i| (i as u16, words[i])).collect();
    (vk_payload, vk_digest, words, pub_words)
}

#[test]
fn host_scratch_tail_circuit_roundtrip_and_tamper() {
    // 1,000 rows / 1,020 words: `word_vars = row_vars = 10`, above the fixed-scratch `2^9`.
    let (vk_payload, vk_digest, witness, pub_words) = build_dense_chain_instance(1_000, 0xD15E_A5E);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    assert_eq!((vk_view.wprg.word_vars(), vk_view.wprg.row_vars()), (10, 10));
    assert!(vk_view.wprg.needs_scratch_tail());
    assert_eq!(vk_view.wprg.scratch_tail_bytes(), (1024 + 1024 + 1536) * 24);

    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x7A; 32]);
    let steps = host_verify(
        &vk_payload,
        vk_digest,
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    )
    .expect("honest scratch-tail proof must verify");
    println!("scratch-tail (10, 10) proof: {} B, {steps} crank steps", proved.proof_bytes.len());

    // A stage without its scratch tail is refused before any step runs.
    let mut short = vec![0u8; STAGE_PAYLOAD_OFF + proved.proof_bytes.len()];
    short[0..8].copy_from_slice(STAGE_MAGIC);
    short[STAGE_PHASE] = PHASE_FROZEN;
    short[STAGE_PROOF_LEN..STAGE_WRITTEN]
        .copy_from_slice(&(proved.proof_bytes.len() as u32).to_le_bytes());
    assert_eq!(verify_crank_step(&HostKeccak256, &vk_view, &mut short, 0), Err(ERR_PROOF_FORMAT));

    // One flipped bit anywhere past the public header is rejected.
    let hdr = PROOF_HEADER_BYTES + 2 + 10 * pub_words.len();
    for &at in &[hdr + 5, hdr + 2_000, proved.proof_bytes.len() / 2, proved.proof_bytes.len() - 7] {
        let mut bad = proved.proof_bytes.clone();
        bad[at] ^= 0x10;
        assert!(
            host_verify(&vk_payload, vk_digest, proved.statements_root, 1, proved.security_tier, &bad)
                .is_err(),
            "tampered byte {at} must be rejected"
        );
    }

    // The proof is bound to its public words: it does not verify under another statement.
    let mut other_pub = pub_words.clone();
    other_pub[3].1 ^= 1;
    let (_, other_root) = encode_batched_statements(&[&other_pub]);
    assert!(
        host_verify(&vk_payload, vk_digest, other_root, 1, proved.security_tier, &proved.proof_bytes)
            .is_err()
    );
}

/// Per-crank compute ceiling asserted for circuits with a scratch tail.
const TAIL_CRANK_CU_CEILING: u64 = 1_250_000;

#[test]
fn litesvm_sbfv3_benchmark5_dense_3793_rows_scratch_tail() {
    // The shape of an 11-permutation `TurboSHAKE256` membership circuit: 3,793 rows, 3,813 words,
    // 34 terms per row (`word_vars = row_vars = 12`, `m = 14`).
    let (vk_payload, vk_digest, witness, pub_words) = build_dense_chain_instance(3_793, 0x5EED_0012);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    assert_eq!((vk_view.wprg.word_vars(), vk_view.wprg.row_vars()), (12, 12));
    let tail = vk_view.wprg.scratch_tail_bytes();
    assert_eq!(tail, (4096 + 4096 + 1536) * 24);
    let t0 = std::time::Instant::now();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x7B; 32]);
    println!(
        "\n=== Benchmark 5: dense 3,793-row circuit (B=1, m=14, scratch tail {tail} B) ===\n\
         VK payload: {} B (words={}, rows={}, terms={}) | Proof: {} B ({:.2} KiB) | host prove {:.1} s",
        vk_payload.len(),
        vk_view.wprg.num_words,
        vk_view.wprg.num_and_rows,
        vk_view.wprg.total_terms,
        proved.proof_bytes.len(),
        proved.proof_bytes.len() as f64 / 1024.0,
        t0.elapsed().as_secs_f64()
    );
    assert!(proved.proof_bytes.len() <= MAX_PROOF_BYTES);

    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 200_000_000_000).unwrap();
    let writer_key = h.writer.pubkey();

    // VK upload, then `OP_FREEZE_VK` until frozen.
    let vk_pda = Address::find_program_address(&[VK_SEED, writer_key.as_ref(), &[51u8; 32]], &PROGRAM).0;
    let mut init = vec![OP_INIT_VK];
    init.extend_from_slice(&[51u8; 32]);
    init.extend_from_slice(&(vk_payload.len() as u32).to_le_bytes());
    h.send_with_cu(vec![h.signer(), rw(vk_pda), ro(SYSTEM)], init, None).0.unwrap();
    let mut vk_txs = 1usize;
    for (i, chunk) in vk_payload.chunks(MAX_CHUNK).enumerate() {
        let mut ix = vec![OP_WRITE_VK];
        ix.extend_from_slice(&((i * MAX_CHUNK) as u32).to_le_bytes());
        ix.extend_from_slice(chunk);
        h.send_with_cu(vec![h.signer(), rw(vk_pda)], ix, None).0.unwrap();
        vk_txs += 1;
    }
    let mut freeze_cus = Vec::new();
    while h.svm.get_account(&vk_pda).unwrap().data[VK_PHASE] != PHASE_FROZEN {
        let (r, _) = h.send_with_cu(vec![h.signer(), rw(vk_pda)], vec![OP_FREEZE_VK], Some(1_400_000));
        freeze_cus.push(r.unwrap().compute_units_consumed);
        assert!(freeze_cus.len() <= 64);
    }
    let vk_acc = h.svm.get_account(&vk_pda).unwrap();
    assert_eq!(&vk_acc.data[VK_DIGEST..VK_PHASE], &vk_digest);
    println!(
        "WprgVk upload: {vk_txs} txs + {} freeze calls {freeze_cus:?} CU (max {}), rent {} lamports",
        freeze_cus.len(),
        freeze_cus.iter().max().unwrap(),
        vk_acc.lamports
    );
    assert!(*freeze_cus.iter().max().unwrap() <= TAIL_CRANK_CU_CEILING);
    // A frozen VK refuses another freeze.
    custom(
        h.send_with_cu(vec![h.signer(), rw(vk_pda)], vec![OP_FREEZE_VK], Some(1_400_000)).0.unwrap_err(),
        ERR_FROZEN,
    );

    // Stage upload: the account ends at header + state + scratch + proof + tail.
    let bal_before = h.svm.get_balance(&writer_key).unwrap();
    let (stage_pda, _init_cu, write_cus) = h.upload_stage_raw(
        vk_pda,
        [52u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let full = STAGE_PAYLOAD_OFF + proved.proof_bytes.len() + tail;
    let mut grows = 0usize;
    while h.svm.get_account(&stage_pda).unwrap().data.len() < full {
        // Freezing short of the full size is refused.
        if grows == 0 {
            custom(h.freeze_stage(vk_pda, stage_pda).unwrap_err(), ERR_INCOMPLETE_UPLOAD);
        }
        let mut grow = vec![OP_WRITE_STAGE];
        grow.extend_from_slice(&u32::MAX.to_le_bytes());
        h.send_with_cu(vec![h.signer(), rw(stage_pda)], grow, None).0.unwrap();
        grows += 1;
    }
    let stage_acc = h.svm.get_account(&stage_pda).unwrap();
    assert_eq!(stage_acc.data.len(), full);
    let stage_rent = stage_acc.lamports;
    h.freeze_stage(vk_pda, stage_pda).unwrap();
    println!(
        "Stage upload: {} txs (+{grows} grow-only), {full} B, temp rent {stage_rent} lamports",
        write_cus.len() + 2
    );

    // One sub-step per transaction, default row chunk.
    let mut total = 0u64;
    let mut max_cu = 0u64;
    let mut cranks = 0usize;
    let mut by_step: Vec<(String, usize, u64, u64)> = Vec::new();
    loop {
        let acc = h.svm.get_account(&stage_pda).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let meta = h
            .send_with_cu(vec![ro(vk_pda), rw(stage_pda)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000))
            .0
            .unwrap_or_else(|e| panic!("crank [{lbl}] failed: {e:?}"));
        let cu = meta.compute_units_consumed;
        total += cu;
        max_cu = max_cu.max(cu);
        cranks += 1;
        match by_step.last_mut() {
            Some((l, n, sum, mx)) if *l == lbl => {
                *n += 1;
                *sum += cu;
                *mx = (*mx).max(cu);
            }
            _ => by_step.push((lbl, 1, cu, cu)),
        }
        assert!(cranks <= 400);
    }
    for (lbl, n, sum, mx) in &by_step {
        println!("    - {lbl}: {n} crank(s), {sum} CU total, max {mx} CU");
    }
    println!("Verify: {cranks} cranks, {total} CU total, max {max_cu} CU per crank");
    assert!(max_cu <= TAIL_CRANK_CU_CEILING, "a crank used {max_cu} CU");

    let meta = h.finalize_ephemeral_close(stage_pda).unwrap();
    assert_receipt(&meta, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    println!("OP_FINALIZE_EPHEMERAL_CLOSE: {} CU", meta.compute_units_consumed);
    assert!(h.svm.get_account(&stage_pda).map_or(true, |a| a.lamports == 0));
    // Every lamport of stage rent is back with the writer; only signature fees are spent.
    let bal_after = h.svm.get_balance(&writer_key).unwrap();
    let fees = bal_before - bal_after;
    assert!(fees < 5_000 * 2 * (write_cus.len() + grows + cranks + 8) as u64, "fees {fees}");
    assert!(fees < stage_rent / 100, "stage rent {stage_rent} must be refunded (spent {fees})");

    // A tampered proof on the same VK fails closed on-chain.
    let mut bad = proved.proof_bytes.clone();
    let at = bad.len() - 40;
    bad[at] ^= 1;
    let (bad_stage, _, _) =
        h.upload_stage_raw(vk_pda, [53u8; 32], proved.statements_root, 1, proved.security_tier, &bad);
    while h.svm.get_account(&bad_stage).unwrap().data.len() < full {
        let mut grow = vec![OP_WRITE_STAGE];
        grow.extend_from_slice(&u32::MAX.to_le_bytes());
        h.send_with_cu(vec![h.signer(), rw(bad_stage)], grow, None).0.unwrap();
    }
    h.freeze_stage(vk_pda, bad_stage).unwrap();
    let mut rejected = false;
    for _ in 0..400 {
        match h.send_with_cu(vec![ro(vk_pda), rw(bad_stage)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000)).0 {
            Ok(_) => {
                assert_ne!(h.svm.get_account(&bad_stage).unwrap().data[STAGE_PHASE], PHASE_VERIFIED);
            }
            Err(e) => {
                custom(e, ERR_MERKLE_FAILED);
                rejected = true;
                break;
            }
        }
    }
    assert!(rejected, "tampered Merkle sibling must be rejected");
    custom(h.finalize_ephemeral_close(bad_stage).unwrap_err(), ERR_NOT_VERIFIED);
    h.close_stage(bad_stage).unwrap();
}

/// A Lean-shaped `SLBC` v2 circuit: a 6-instance stride-3 block (`c = a & b`, and a read of a
/// public 16-entry table at the instance index), one flat AND row and, with `with_mul`, one
/// `IntMul` row; public words are the product and the masked operand.
fn build_slbc_v2_instance(with_mul: bool, seed: u64) -> (Vec<u8>, Vec<u64>) {
    use LeanShiftOp::*;
    let mut x = seed | 1;
    let mut rnd = move || {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x
    };
    let table: Vec<u64> = (0..16u64).map(|k| k.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0x0F0F).collect();
    let block = SlbcBlock {
        count: 6,
        idx_base: 2,
        refs: vec![
            BlockRef::Affine { off: 0, stride: 3 },
            BlockRef::Affine { off: 1, stride: 3 },
            BlockRef::Affine { off: 2, stride: 3 },
            BlockRef::Index,
        ],
        and_rows: vec![[SlbcLin::word(0), SlbcLin::word(1), SlbcLin::word(2)]],
        reads: vec![SlbcRead {
            table: 0,
            addr: SlbcLin::word(3),
            vals: vec![SlbcLin::new(0x1234, &[(2, Rotr64(9))])],
        }],
    };
    let circuit = SlbcBuilder {
        num_words: 22,
        pub_words: if with_mul { vec![19, 20, 21] } else { vec![21] },
        and_rows: vec![[SlbcLin::word(18), SlbcLin::new(0xFF, &[]), SlbcLin::word(21)]],
        mul_rows: if with_mul {
            vec![[SlbcLin::new(0, &[(0, Id), (4, Id)]), SlbcLin::word(18), SlbcLin::word(19), SlbcLin::word(20)]]
        } else {
            vec![]
        },
        tables: vec![SlbcTable::Public { addr_bits: 4, tuple: 1, rows: table.clone() }],
        reads: vec![],
        blocks: vec![block],
    };
    let mut w = vec![0u64; 22];
    for r in 0..6usize {
        let c = (table[2 + r] ^ 0x1234).rotate_left(9);
        w[3 * r..3 * r + 3].copy_from_slice(&[u64::MAX, c, c]);
    }
    w[18] = rnd();
    let prod = (w[0] ^ w[4]) as u128 * w[18] as u128;
    if with_mul {
        w[19] = prod as u64;
        w[20] = (prod >> 64) as u64;
    }
    w[21] = w[18] & 0xFF;
    (circuit.encode(), w)
}

#[test]
fn host_slbc_v2_roundtrip_and_tamper() {
    for with_mul in [false, true] {
        let (slbc, w) = build_slbc_v2_instance(with_mul, 0x5B1C);
        let out = prove_slbc_for_sbf(&slbc, &[&w], &[0xA1; 32]).expect("honest SLBC witness proves");
        let p = &out.proved;
        let steps = host_verify(&out.vk_payload, p.vk_digest, p.statements_root, 1, p.security_tier, &p.proof_bytes)
            .expect("no_std crank verifies an SLBC proof");
        let mut bad = p.proof_bytes.clone();
        let at = bad.len() / 2;
        bad[at] ^= 1;
        assert!(host_verify(&out.vk_payload, p.vk_digest, p.statements_root, 1, p.security_tier, &bad).is_err());
        let mut wrong = w.clone();
        wrong[21] ^= 0x100;
        assert!(prove_slbc_for_sbf(&slbc, &[&wrong], &[1; 32]).is_err());
        println!("SLBC v2 (IntMul: {with_mul}) host crank: {steps} sub-steps");
    }
}

/// Upload, freeze (as many `OP_FREEZE_VK` calls as it takes), stage, crank one sub-step per
/// transaction and append to a VK-pinned MMR, asserting every transaction stays under 1.4M CU.
fn run_slbc_on_chain(h: &mut SvmHarness, with_mul: bool, salt: u8) {
    let (slbc, w) = build_slbc_v2_instance(with_mul, 0xC0FFEE ^ salt as u64);
    let t0 = std::time::Instant::now();
    let out = prove_slbc_for_sbf(&slbc, &[&w], &[0x51 ^ salt; 32]).expect("proves");
    let (vk_payload, proved) = (&out.vk_payload, &out.proved);
    let vk_view = VkView::parse(vk_payload).unwrap();
    let s = vk_view.slbc.unwrap();
    let tail = vk_view.wprg.scratch_tail_bytes();
    println!(
        "\n=== SLBC v2 on SBF (IntMul: {with_mul}) ===\n\
         SLBC {} B -> SLIR: ext words {}, rows {} (flat {} + {} blocks), tail {tail} B | proof {} B | host prove {:.2} s",
        slbc.len(),
        s.ext_words,
        s.row_span,
        vk_view.wprg.num_and_rows,
        s.n_blocks,
        proved.proof_bytes.len(),
        t0.elapsed().as_secs_f64()
    );
    let writer_key = h.writer.pubkey();

    let vk_pda = Address::find_program_address(&[VK_SEED, writer_key.as_ref(), &[salt; 32]], &PROGRAM).0;
    let mut init = vec![OP_INIT_VK];
    init.extend_from_slice(&[salt; 32]);
    init.extend_from_slice(&(vk_payload.len() as u32).to_le_bytes());
    h.send_with_cu(vec![h.signer(), rw(vk_pda), ro(SYSTEM)], init, None).0.unwrap();
    for (i, chunk) in vk_payload.chunks(MAX_CHUNK).enumerate() {
        let mut ix = vec![OP_WRITE_VK];
        ix.extend_from_slice(&((i * MAX_CHUNK) as u32).to_le_bytes());
        ix.extend_from_slice(chunk);
        h.send_with_cu(vec![h.signer(), rw(vk_pda)], ix, None).0.unwrap();
    }
    let mut freeze_cus = Vec::new();
    while h.svm.get_account(&vk_pda).unwrap().data[VK_PHASE] != PHASE_FROZEN {
        let (r, _) = h.send_with_cu(vec![h.signer(), rw(vk_pda)], vec![OP_FREEZE_VK], Some(1_400_000));
        freeze_cus.push(r.unwrap().compute_units_consumed);
        assert!(freeze_cus.len() <= 64);
    }
    assert_eq!(&h.svm.get_account(&vk_pda).unwrap().data[VK_DIGEST..VK_PHASE], &proved.vk_digest);
    println!("OP_FREEZE_VK (SLIR check): {freeze_cus:?} CU");
    assert!(freeze_cus.iter().all(|&cu| cu <= 1_400_000));

    let (stage_pda, _, _) = h.upload_stage_raw(
        vk_pda,
        [salt.wrapping_add(1); 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let full = STAGE_PAYLOAD_OFF + proved.proof_bytes.len() + tail;
    while h.svm.get_account(&stage_pda).unwrap().data.len() < full {
        let mut grow = vec![OP_WRITE_STAGE];
        grow.extend_from_slice(&u32::MAX.to_le_bytes());
        h.send_with_cu(vec![h.signer(), rw(stage_pda)], grow, None).0.unwrap();
    }
    h.freeze_stage(vk_pda, stage_pda).unwrap();

    let mut by_step: Vec<(String, usize, u64)> = Vec::new();
    let mut cranks = 0usize;
    loop {
        let acc = h.svm.get_account(&stage_pda).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let meta = h
            .send_with_cu(vec![ro(vk_pda), rw(stage_pda)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000))
            .0
            .unwrap_or_else(|e| panic!("crank [{lbl}] failed: {e:?}"));
        let cu = meta.compute_units_consumed;
        cranks += 1;
        match by_step.iter_mut().find(|(l, _, _)| *l == lbl) {
            Some((_, n, mx)) => {
                *n += 1;
                *mx = (*mx).max(cu);
            }
            None => by_step.push((lbl, 1, cu)),
        }
        assert!(cranks <= 600);
    }
    for (lbl, n, mx) in &by_step {
        println!("    - {lbl}: {n} sub-step(s), max {mx} CU");
    }
    assert!(by_step.iter().any(|(l, _, _)| l == "SlirConst") && by_step.iter().any(|(l, _, _)| l == "SlirWeights"));
    assert!(by_step.iter().all(|&(_, _, mx)| mx <= 1_400_000));

    let (mmr_pda, res) = h.init_mmr([salt.wrapping_add(2); 32], proved.vk_digest);
    res.unwrap();
    let meta = h.finalize_append_mmr(stage_pda, mmr_pda).unwrap();
    assert_receipt(&meta, proved.vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());

    // A tampered proof on the same SLBC VK fails closed.
    let mut bad = proved.proof_bytes.clone();
    let at = bad.len() / 3;
    bad[at] ^= 4;
    let (bad_stage, _, _) =
        h.upload_stage_raw(vk_pda, [salt.wrapping_add(3); 32], proved.statements_root, 1, proved.security_tier, &bad);
    while h.svm.get_account(&bad_stage).unwrap().data.len() < full {
        let mut grow = vec![OP_WRITE_STAGE];
        grow.extend_from_slice(&u32::MAX.to_le_bytes());
        h.send_with_cu(vec![h.signer(), rw(bad_stage)], grow, None).0.unwrap();
    }
    h.freeze_stage(vk_pda, bad_stage).unwrap();
    let mut rejected = false;
    for _ in 0..600 {
        if h.send_with_cu(vec![ro(vk_pda), rw(bad_stage)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000)).0.is_err() {
            rejected = true;
            break;
        }
        assert_ne!(h.svm.get_account(&bad_stage).unwrap().data[STAGE_PHASE], PHASE_VERIFIED);
    }
    assert!(rejected, "tampered SLBC proof must be rejected");
    custom(h.finalize_append_mmr(bad_stage, mmr_pda).unwrap_err(), ERR_NOT_VERIFIED);
    h.close_stage(bad_stage).unwrap();

    // An uploaded `SLIR` that is not the canonical lowering of its `SLBC` bytes never freezes.
    let mut forged = vk_payload.clone();
    let at = forged.len() - 3;
    forged[at] ^= 1;
    let forged_pda = Address::find_program_address(&[VK_SEED, writer_key.as_ref(), &[salt ^ 0x80; 32]], &PROGRAM).0;
    let mut init = vec![OP_INIT_VK];
    init.extend_from_slice(&[salt ^ 0x80; 32]);
    init.extend_from_slice(&(forged.len() as u32).to_le_bytes());
    h.send_with_cu(vec![h.signer(), rw(forged_pda), ro(SYSTEM)], init, None).0.unwrap();
    for (i, chunk) in forged.chunks(MAX_CHUNK).enumerate() {
        let mut ix = vec![OP_WRITE_VK];
        ix.extend_from_slice(&((i * MAX_CHUNK) as u32).to_le_bytes());
        ix.extend_from_slice(chunk);
        h.send_with_cu(vec![h.signer(), rw(forged_pda)], ix, None).0.unwrap();
    }
    let mut res = Ok(());
    for _ in 0..64 {
        match h.send_with_cu(vec![h.signer(), rw(forged_pda)], vec![OP_FREEZE_VK], Some(1_400_000)).0 {
            Ok(_) if h.svm.get_account(&forged_pda).unwrap().data[VK_PHASE] == PHASE_FROZEN => break,
            Ok(_) => continue,
            Err(e) => {
                res = Err(e);
                break;
            }
        }
    }
    custom(res.expect_err("forged SLIR must not freeze"), ERR_INVALID_VK);
}

#[test]
fn litesvm_sbfv3_slbc_v2_blocks_shout_intmul_crank_and_mmr() {
    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 100_000_000_000).unwrap();
    run_slbc_on_chain(&mut h, false, 71);
    run_slbc_on_chain(&mut h, true, 91);
}
