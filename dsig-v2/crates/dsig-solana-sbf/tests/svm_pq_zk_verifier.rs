//! The slab verifier program (`dsig_solana_sbf.so`) in LiteSVM: keys, stages, cranks and receipts at both tiers, what they cost, and
//! what the program turns away.

use std::path::PathBuf;

use dsig_solana_sbf::keccak::{Digest, HostKeccak256};
use dsig_solana_sbf::pcs::{SolanaSecurityTier, TIER_EVERYDAY80, TIER_STANDARD128};
use dsig_solana_sbf::prover::{
    LeanWprgBuilder, ProvedSlab, SlbcBlock, SlbcBuilder, SlbcLin, SlbcRead, SlbcTable, encode_batched_statements,
    encode_vk_payload, prove_slbc_for_sbf, prove_solana_slab, prove_solana_slab_batch,
    prove_solana_slab_with_tier, solve_lean_wprg_trace,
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
use solana_instruction::{AccountMeta, Instruction};
use solana_instruction_error::InstructionError;
use solana_keypair::Keypair;
use solana_message::{
    VersionedMessage,
    v1::{self as msg_v1, TransactionConfig as V1TransactionConfig},
};
use solana_signer::Signer;
use solana_transaction::{Transaction, versioned::VersionedTransaction};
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
/// and generate witness + `pub_words` for arbitrary `(acc0, key0)` inputs (for `B >= 1`).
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
    "d80cb7cbe89e8875738aeab4cf136c5ea129495c235aab2e92f070d1ef650fef";

/// Rows per `STEP_WPRG_WEIGHTS` substep: a 224-row substep of this kernel's rows measured under
/// `1.4M CU`. The 222-row kernel takes one; the packed schedule is profiled, not fixed.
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
    // The `#guard` on `conservationCircuit` in `PanZk.Layerless.WprgEmit`.
    assert_eq!(
        (wprg.num_words, wprg.input_words, wprg.output_offset, wprg.output_words, wprg.num_and_rows),
        (247, 25, 222, 25, 222)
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

/// What a crank may cost, with room for what shares its transaction.
const LIMIT: u64 = 1_370_000;

/// Pack a fixed proof's consecutive measured steps, reserving 30k CU for
/// transaction fusion. This is a replay benchmark, not a budget guarantee
/// for arbitrary inputs. The packed verifier still runs under 1.4M CU.
fn profiled_schedule(costs: &[u64]) -> Vec<u8> {
    let mut steps = Vec::new();
    let mut used = 0;
    for &cu in costs {
        assert!(cu <= LIMIT);
        if steps.is_empty() || used + cu > LIMIT {
            steps.push(0u8);
            used = 0;
        }
        used += cu;
        *steps.last_mut().unwrap() += 1;
    }
    steps
}

#[derive(Debug, Default)]
struct PacketCost {
    packets: usize,
    bytes: usize,
    max_bytes: usize,
    cu: u64,
    peak: u64,
}

struct SvmHarness {
    price: PacketCost,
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
        // Hash and load the same bytes. CI can pin an artifact produced by a
        // particular source revision, toolchain and feature set.
        let bytes = std::fs::read(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let digest = format!("{:x}", Sha256::digest(&bytes));
        eprintln!("LiteSVM program {} ({} B) sha256={digest}", path.display(), bytes.len());
        if let Some(pin) = std::env::var_os("DSIG_SOLANA_SBF_SHA256") {
            assert_eq!(pin.to_str(), Some(digest.as_str()), "unexpected SBF artifact at {}", path.display());
        }
        svm.add_program(PROGRAM, &bytes)
            .unwrap_or_else(|e| panic!("failed to load {}: {e}", path.display()));
        let writer = payer();
        svm.airdrop(&writer.pubkey(), 20_000_000_000).unwrap();
        Self { svm, writer, price: PacketCost::default() }
    }

    fn signer(&self) -> AccountMeta {
        AccountMeta::new(self.writer.pubkey(), true)
    }

    fn send_ixs_v1(
        &mut self,
        ixs: &[Instruction],
        cu_limit: Option<u32>,
    ) -> (TransactionResult, usize) {
        self.svm.expire_blockhash();
        let bh = self.svm.latest_blockhash();
        let cfg = V1TransactionConfig::empty()
            .with_compute_unit_limit(cu_limit.unwrap_or(200_000))
            .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
        let v1_msg = msg_v1::Message::try_compile_with_config(
            &self.writer.pubkey(),
            ixs,
            bh,
            cfg,
        )
        .expect("v1 message compilation");
        let v1_tx = VersionedTransaction::try_new(VersionedMessage::V1(v1_msg), &[&self.writer])
            .expect("v1 transaction signing");
        let v1_packet = wincode::serialize(&v1_tx).unwrap().len();
        assert!(
            v1_packet <= SOLANA_V1_TX_MAX_BYTES,
            "v1 tx packet {v1_packet} B exceeds 4,096 B Solana v1 ceiling"
        );
        let result = self.svm.send_transaction(v1_tx);
        if let Ok(meta) = &result {
            self.price.packets += 1;
            self.price.bytes += v1_packet;
            self.price.max_bytes = self.price.max_bytes.max(v1_packet);
            self.price.cu += meta.compute_units_consumed;
            self.price.peak = self.price.peak.max(meta.compute_units_consumed);
        }
        (result, v1_packet)
    }

    fn stage_packets(
        &self, stage: Address, init: Instruction, payload: &[u8],
        off: usize, total: usize, finish: Vec<Instruction>,
    ) -> Vec<Vec<Instruction>> {
        let write = |offset: u32, chunk: &[u8]| {
            let mut data = vec![OP_WRITE_STAGE];
            data.extend_from_slice(&offset.to_le_bytes());
            data.extend_from_slice(chunk);
            Instruction { program_id: PROGRAM, accounts: vec![self.signer(), rw(stage)], data }
        };
        dsig_solana_sbf::packets::upload_account(
            init, write, finish, payload, off, total,
            |ixs| {
                let cfg = V1TransactionConfig::empty().with_compute_unit_limit(1_400_000)
                    .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
                let msg = msg_v1::Message::try_compile_with_config(
                    &self.writer.pubkey(), ixs, self.svm.latest_blockhash(), cfg,
                ).ok()?;
                SOLANA_V1_TX_MAX_BYTES.checked_sub(1 + msg.size() + 64)
            },
        ).expect("v1 packet plan")
    }

    fn send_with_cu(
        &mut self,
        accounts: Vec<AccountMeta>,
        data: Vec<u8>,
        cu_limit: Option<u32>,
    ) -> (TransactionResult, usize) {
        let ix = Instruction { program_id: PROGRAM, accounts, data };
        self.send_ixs_v1(&[ix], cu_limit)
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

        let payload_off = stage_payload_off_for_tier(tier).unwrap();
        let mut write_cus = Vec::new();
        while self.svm.get_account(&stage_pda).unwrap().data.len() < payload_off + MAX_CHUNK {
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

    /// Both benchmark keys fit one validation pass. Allow the short
    /// first write to share init, and freeze beside the final write.
    fn fused_small_vk(&mut self, salt: [u8; 32], payload: &[u8], digest: Digest) -> (Address, usize) {
        let vk = Address::find_program_address(&[VK_SEED, self.writer.pubkey().as_ref(), &salt], &PROGRAM).0;
        let mut init = vec![OP_INIT_VK];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        let mut ixs = vec![Instruction {
            program_id: PROGRAM, accounts: vec![self.signer(), rw(vk), ro(SYSTEM)], data: init,
        }];
        let count = payload.len().div_ceil(MAX_CHUNK_V1);
        let mut start = 0;
        let mut peak_bytes = 0;
        let mut total_cu = 0;
        for i in 0..count {
            let end = payload.len() - (count - i - 1) * MAX_CHUNK_V1;
            let mut data = vec![OP_WRITE_VK];
            data.extend_from_slice(&(start as u32).to_le_bytes());
            data.extend_from_slice(&payload[start..end]);
            let op = |data| Instruction { program_id: PROGRAM, accounts: vec![self.signer(), rw(vk)], data };
            ixs.push(op(data));
            if end == payload.len() {
                ixs.push(op(vec![OP_FREEZE_VK]));
            }
            let (res, bytes) = self.send_ixs_v1(&ixs, Some(400_000));
            total_cu += res.unwrap().compute_units_consumed;
            peak_bytes = peak_bytes.max(bytes);
            ixs.clear();
            start = end;
        }
        let frozen = self.svm.get_account(&vk).unwrap();
        assert_eq!(frozen.data[VK_PHASE], PHASE_FROZEN);
        assert_eq!(&frozen.data[VK_DIGEST..VK_PHASE], &digest);
        println!("Fused VK: {} B, txs={count}, peak_bytes={peak_bytes}, total_CU={total_cu}", payload.len());
        (vk, count)
    }

    /// Replay a profiled schedule through signed packets. For these two fixed
    /// circuits the SDK plan shares growth and writes. Freeze and start
    /// verification on the last write, then close beside the final crank.
    fn fused_stage(
        &mut self,
        vk: Address,
        salt: [u8; 32],
        pf: &dsig_solana_sbf::prover::ProvedSlab,
        schedule: &[u8],
        row_chunk: u16,
    ) -> usize {
        println!("Profiled substeps per crank: {schedule:?}");
        let writer = self.writer.pubkey();
        let before = self.svm.get_balance(&writer).unwrap();
        let stage = Address::find_program_address(&[STAGE_SEED, writer.as_ref(), &salt], &PROGRAM).0;
        let payload = &pf.proof_bytes;
        assert!(schedule.len() >= 2);
        let off = stage_payload_off_for_tier(pf.security_tier).unwrap();
        let frozen = self.svm.get_account(&vk).unwrap();
        let view = VkView::from_frozen(&frozen.data[VK_HEADER_BYTES..]).unwrap();
        let tail = view.wprg.scratch_tail_bytes_for_tier(pf.security_tier);
        let ix = |accounts, data| Instruction { program_id: PROGRAM, accounts, data };
        let crank = |steps| {
            let mut data = vec![OP_VERIFY_CRANK, steps];
            data.extend_from_slice(&row_chunk.to_le_bytes());
            ix(vec![ro(vk), rw(stage)], data)
        };
        let mut init = vec![OP_INIT_STAGE];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&pf.statements_root);
        init.extend_from_slice(&pf.batch_count.to_le_bytes());
        init.push(pf.security_tier);
        init.extend_from_slice(&(payload.len() as u32).to_le_bytes());
        let init = ix(vec![self.signer(), ro(vk), rw(stage), ro(SYSTEM)], init);
        let finish = vec![
            ix(vec![self.signer(), ro(vk), rw(stage)], vec![OP_FREEZE_STAGE]),
            crank(schedule[0]),
        ];
        let plan = self.stage_packets(stage, init, payload, off, off + payload.len() + tail, finish);
        let uploads = plan.len();
        let writes = plan.iter().flatten().filter(|i| i.data[0] == OP_WRITE_STAGE && i.data.len() > 5).count();
        let grows = plan.iter().flatten().filter(|i| i.data[0] == OP_WRITE_STAGE && i.data.len() == 5).count();

        let mut packets = 0;
        let mut peak_bytes = 0;
        let mut peak_cu = 0;
        let mut total_cu = 0;
        let mut send = |host: &mut Self, ixs: &[Instruction]| {
            let (res, bytes) = host.send_ixs_v1(ixs, Some(1_400_000));
            let meta = res.unwrap_or_else(|e| panic!("fused packet {packets}: {e:?}"));
            packets += 1;
            peak_bytes = peak_bytes.max(bytes);
            peak_cu = peak_cu.max(meta.compute_units_consumed);
            total_cu += meta.compute_units_consumed;
            meta
        };
        for packet in &plan {
            send(self, packet);
        }
        assert_eq!(&self.svm.get_account(&stage).unwrap().data[off..off + payload.len()], payload);
        for &steps in &schedule[1..schedule.len() - 1] {
            send(self, &[crank(steps)]);
        }
        let close = ix(vec![self.signer(), rw(stage)], vec![OP_FINALIZE_EPHEMERAL_CLOSE]);
        let meta = send(self, &[crank(*schedule.last().unwrap()), close]);
        assert_receipt(&meta, pf.vk_digest, pf.statements_root, pf.batch_count, pf.security_tier, payload.len());
        assert!(self.svm.get_account(&stage).is_none());
        assert_eq!(before - self.svm.get_balance(&writer).unwrap(), packets as u64 * 5_000);
        assert_eq!(packets, uploads + schedule.len() - 1);
        println!(
            "Fused {:?}: {} B, grows={grows} writes={writes} uploads={uploads} cranks={} txs={packets} peak_bytes={peak_bytes} peak_CU={peak_cu} total_CU={total_cu}",
            pf.tier().unwrap(), payload.len(), schedule.len()
        );
        packets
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

    fn close_vk(&mut self, vk_pda: Address) -> TransactionResult {
        self.send_with_cu(vec![self.signer(), rw(vk_pda)], close_vk_ix_data().to_vec(), None).0
    }

    /// What each sub-step of `proved` costs at the row chunk, one a transaction.
    fn step_costs(&mut self, vk: Address, salt: [u8; 32], proved: &ProvedSlab, row_chunk: u16) -> Vec<u64> {
        let (stage, _, _) =
            self.upload_stage_raw(vk, salt, proved.statements_root, proved.batch_count, proved.security_tier, &proved.proof_bytes);
        self.freeze_stage(vk, stage).unwrap();
        let mut costs = Vec::new();
        while self.svm.get_account(&stage).unwrap().data[STAGE_PHASE] != PHASE_VERIFIED {
            costs.push(self.crank(vk, stage, 1, row_chunk).unwrap().compute_units_consumed);
        }
        self.finalize_ephemeral_close(stage).unwrap();
        costs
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

    // Build B = 4 distinct zkLean instances sharing one WprgVk.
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

/// `OP_CLOSE_VK` answers only to the key's writer, returns the account's whole balance and leaves no data behind.
#[test]
fn litesvm_close_vk_refuses_strangers_and_refunds_the_writer() {
    let (vk_payload, _, _, _) = build_zklean_word_shout_circuit();
    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([0xC1; 32], &vk_payload);

    let owner = std::mem::replace(&mut h.writer, Keypair::new());
    h.svm.airdrop(&h.writer.pubkey(), 1_000_000_000).unwrap();
    let e = h.close_vk(vk_pda).unwrap_err();
    assert!(matches!(e.err, TransactionError::InstructionError(_, InstructionError::IncorrectAuthority)), "{e:?}");
    assert_eq!(h.svm.get_account(&vk_pda).unwrap().data[0..8], VK_MAGIC[..]);

    h.writer = owner;
    let vk_rent = h.svm.get_balance(&vk_pda).unwrap();
    let before = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    h.close_vk(vk_pda).unwrap();
    let after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert!(after > before && after <= before + vk_rent && after + 10_000 >= before + vk_rent);
    assert!(h.svm.get_account(&vk_pda).is_none_or(|a| a.lamports == 0 && a.data.is_empty()));
}

/// A key that is kept is closed by nobody, also not by who sealed it, and one that is not sealed is not kept.
#[test]
fn litesvm_a_kept_vk_is_closed_by_nobody() {
    let (payload, digest, _, _) = build_zklean_word_shout_circuit();
    let mut h = SvmHarness::new();
    let half = Address::find_program_address(&[VK_SEED, h.writer.pubkey().as_ref(), &[0xC2; 32]], &PROGRAM).0;
    h.send_with_cu(vec![h.signer(), rw(half), ro(SYSTEM)], [&[OP_INIT_VK][..], &[0xC2; 32], &(payload.len() as u32).to_le_bytes()].concat(), None).0.unwrap();
    let keep = |h: &mut SvmHarness, at: Address, n: u32| h.send_with_cu(vec![h.signer(), rw(at)], vec![OP_KEEP_VK], Some(200_000 - n)).0;
    assert!(keep(&mut h, half, 0).is_err());
    h.close_vk(half).unwrap();

    let (vk, _, _) = h.upload_vk([0xC1; 32], &payload);
    let owner = std::mem::replace(&mut h.writer, Keypair::new());
    h.svm.airdrop(&h.writer.pubkey(), 1_000_000_000).unwrap();
    assert!(keep(&mut h, vk, 1).is_err());
    h.writer = owner;
    let before = h.svm.get_account(&vk).unwrap();
    keep(&mut h, vk, 2).unwrap();
    let e = h.close_vk(vk).unwrap_err();
    assert!(matches!(e.err, TransactionError::InstructionError(_, InstructionError::IncorrectAuthority)), "{e:?}");
    let after = h.svm.get_account(&vk).unwrap();
    assert_eq!((after.lamports, &after.data[VK_DIGEST..]), (before.lamports, &before.data[VK_DIGEST..]));
    assert_eq!(after.data[VK_DIGEST..VK_PHASE], digest);
}

/// Seven banks of one row, `w[3r] & w[3r + 1] = w[3r + 2]`, and a flat one: a key whose check takes several calls.
fn build_banked_slbc() -> (Vec<u8>, Vec<u64>) {
    let and = || [SlbcLin::word(0), SlbcLin::word(1), SlbcLin::word(2)];
    let bank = |b: u32| SlbcBlock { count: 2, idx_base: 0, refs: (0..3).map(|k| BlockRef::Affine { off: 6 * b + k, stride: 3 }).collect(), and_rows: vec![and()], reads: vec![] };
    let c = SlbcBuilder { num_words: 42, pub_words: vec![2, 41], and_rows: vec![and()], blocks: (0..7).map(bank).collect(), ..Default::default() };
    let w = (0..14u64).flat_map(|r| [r * 77 + 13, r * 31 + 7, (r * 77 + 13) & (r * 31 + 7)]).collect();
    (c.encode(), w)
}

/// A key is slimmed when it is sealed and not before, by who sealed it, and once; one that is kept stays as it is whatever is asked of it.
#[test]
fn litesvm_a_key_is_slimmed_once_after_its_freeze_and_not_when_it_is_kept() {
    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 100_000_000_000).unwrap();
    let (slbc, w) = build_banked_slbc();
    let payload = prove_slbc_for_sbf(&slbc, &[&w], &[3; 32]).unwrap().vk_payload;
    let mut n = 0u32;
    let mut call = |h: &mut SvmHarness, at: Address, data: Vec<u8>| {
        n += 1;
        let accounts = if data[0] == OP_INIT_VK { vec![h.signer(), rw(at), ro(SYSTEM)] } else { vec![h.signer(), rw(at)] };
        h.send_with_cu(accounts, data, Some(1_400_000 - n)).0
    };
    let address = |h: &SvmHarness, salt: u8| Address::find_program_address(&[VK_SEED, h.writer.pubkey().as_ref(), &[salt; 32]], &PROGRAM).0;
    let init = |salt: u8| [&[OP_INIT_VK][..], &[salt; 32], &(payload.len() as u32).to_le_bytes()].concat();
    let sealed = |h: &mut SvmHarness, call: &mut dyn FnMut(&mut SvmHarness, Address, Vec<u8>) -> TransactionResult, salt: u8| {
        let at = address(h, salt);
        call(h, at, init(salt)).unwrap();
        for (i, piece) in payload.chunks(MAX_CHUNK).enumerate() {
            call(h, at, [&[OP_WRITE_VK][..], &((i * MAX_CHUNK) as u32).to_le_bytes(), piece].concat()).unwrap();
        }
        let mut phases = vec![];
        loop {
            let before = h.svm.get_account(&at).unwrap();
            if before.data[VK_PHASE] == PHASE_FROZEN {
                break;
            }
            phases.push(before.data[VK_PHASE]);
            for op in [OP_SLIM_VK, OP_KEEP_VK] {
                call(h, at, vec![op]).unwrap_err();
            }
            assert_eq!(h.svm.get_account(&at).unwrap(), before);
            call(h, at, vec![OP_FREEZE_VK]).unwrap();
        }
        phases.dedup();
        assert!(phases.len() > 1, "a key that is checked in one call: {phases:?}");
        at
    };
    let stays = |h: &mut SvmHarness, call: &mut dyn FnMut(&mut SvmHarness, Address, Vec<u8>) -> TransactionResult, at: Address, all: Vec<Vec<u8>>| {
        let before = h.svm.get_account(&at).unwrap();
        for data in all {
            let op = data[0];
            assert!(call(h, at, data).is_err(), "instruction {op}");
            assert_eq!(h.svm.get_account(&at).unwrap(), before, "instruction {op}");
        }
    };
    let others = |salt: u8| vec![init(salt), [&[OP_WRITE_VK][..], &[0; 8]].concat(), [&[OP_WRITE_VK][..], &u32::MAX.to_le_bytes()].concat(), vec![OP_FREEZE_VK], vec![OP_CLOSE_STAGE], vec![OP_SHRINK_VERIFIED], vec![OP_FINALIZE_EPHEMERAL_CLOSE], [&[OP_WRITE_STAGE][..], &[0; 8]].concat()];

    // Slimmed: nothing makes it whole again, and a second time takes nothing.
    let a = sealed(&mut h, &mut call, 0xD1);
    let whole = h.svm.get_account(&a).unwrap();
    call(&mut h, a, vec![OP_SLIM_VK]).unwrap();
    let slim = h.svm.get_account(&a).unwrap();
    assert!(slim.data.len() < whole.data.len());
    assert_eq!(slim.data[VK_WRITER..VK_TOTAL_LEN], whole.data[VK_WRITER..VK_TOTAL_LEN]);
    stays(&mut h, &mut call, a, others(0xD1));
    call(&mut h, a, vec![OP_SLIM_VK]).unwrap();
    assert_eq!(h.svm.get_account(&a).unwrap(), slim);

    // Kept: no instruction of the program changes it, also not one that could before.
    for (salt, slim_first) in [(0xD1, true), (0xD2, false)] {
        let at = if slim_first { a } else { sealed(&mut h, &mut call, salt) };
        call(&mut h, at, vec![OP_KEEP_VK]).unwrap();
        stays(&mut h, &mut call, at, [others(salt), vec![vec![OP_SLIM_VK], vec![OP_KEEP_VK], vec![OP_CLOSE_VK]]].concat());
    }

    // A circuit of the other format has no source to take out.
    let (wprg, digest, _, _) = build_zklean_word_shout_circuit();
    let (b, _, _) = h.upload_vk([0xD3; 32], &wprg);
    stays(&mut h, &mut call, b, vec![vec![OP_SLIM_VK]]);
    assert_eq!(h.svm.get_account(&b).unwrap().data[VK_DIGEST..VK_PHASE], digest);
}

/// The source of a key goes between two calls of a check, and the check ends as one under the whole key does, call by call.
#[test]
fn litesvm_a_key_is_slimmed_while_a_proof_is_checked() {
    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 100_000_000_000).unwrap();
    let (slbc, w) = build_slbc_v2_instance(false, 0xBEEF);
    let out = prove_slbc_for_sbf(&slbc, &[&w], &[0x44; 32]).unwrap();
    let p = &out.proved;
    let (whole, _, _) = h.upload_vk([0xE1; 32], &out.vk_payload);
    let (slim, _, _) = h.upload_vk([0xE2; 32], &out.vk_payload);
    let stages = [(whole, 0xE3), (slim, 0xE4)].map(|(vk, salt)| {
        let (at, _, _) = h.upload_stage_raw(vk, [salt; 32], p.statements_root, 1, p.security_tier, &p.proof_bytes);
        h.freeze_stage(vk, at).unwrap();
        at
    });
    for i in 0.. {
        assert!(i < 200);
        let [x, y] = stages.map(|at| h.svm.get_account(&at).unwrap().data);
        assert!(x[STAGE_TIER..] == y[STAGE_TIER..], "call {i}");
        if x[STAGE_PHASE] == PHASE_VERIFIED {
            assert!(i > 3, "a check that was over before the source went");
            break;
        }
        if i == 3 {
            h.send_with_cu(vec![h.signer(), rw(slim)], vec![OP_SLIM_VK], None).0.unwrap();
            assert!(h.svm.get_account(&slim).unwrap().data.len() < h.svm.get_account(&whole).unwrap().data.len());
        }
        for (vk, at) in [whole, slim].into_iter().zip(stages) {
            h.send_with_cu(vec![ro(vk), rw(at)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000)).0.unwrap();
        }
    }
    for at in stages {
        let meta = h.finalize_ephemeral_close(at).unwrap();
        assert_receipt(&meta, p.vk_digest, p.statements_root, 1, TIER_EVERYDAY80, p.proof_bytes.len());
    }
}

/// The program answers none of SolanaSquared's opcodes, nor seals its keys: that is another program.
#[test]
fn litesvm_solana_squared_is_another_program() {
    use dsig_solana_sbf::bridge_vault as op;
    let mut h = SvmHarness::new();
    for op in [op::OPEN, op::RUN_CLOSE, op::WIND_OUT, op::CHECK_OPEN, op::CLAIMS_OPEN, op::CLAIMS_ADMITTED] {
        let e = h.send_with_cu(vec![h.signer()], vec![op], None).0.unwrap_err();
        assert!(matches!(e.err, TransactionError::InstructionError(_, InstructionError::InvalidInstructionData)), "{op}: {e:?}");
    }
}

#[test]
fn litesvm_prefunded_vk_and_stage_initialize_and_finalize() {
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
    // Retain the authenticated header through shrink and retry. Account
    // separately for the fees charged to the writer on each transaction.
    let writer = h.writer.pubkey();
    let before = h.svm.get_account(&stage_pda).unwrap();
    let keep = h.svm.minimum_balance_for_rent_exemption(STAGE_STATE_OFF);
    assert!(before.lamports > keep);
    for refund in [before.lamports - keep, 0] {
        let balance = h.svm.get_balance(&writer).unwrap();
        let meta = h.send_with_cu(vec![h.signer(), rw(stage_pda)], vec![OP_SHRINK_VERIFIED], None).0.unwrap();
        let retained = h.svm.get_account(&stage_pda).unwrap();
        assert_eq!(retained.data.as_slice(), &before.data[..STAGE_STATE_OFF]);
        assert_eq!(retained.lamports, keep);
        assert_eq!(h.svm.get_balance(&writer), Some(balance + refund - meta.fee));
    }
    let balance = h.svm.get_balance(&writer).unwrap();
    let finalized = h.finalize_ephemeral_close(stage_pda).unwrap();
    assert_eq!(h.svm.get_balance(&writer), Some(balance + keep - finalized.fee));
    assert_receipt(
        &finalized,
        vk_digest,
        proved.statements_root,
        1,
        TIER_EVERYDAY80,
        proved.proof_bytes.len(),
    );
    assert!(h.svm.get_account(&stage_pda).is_none(), "stage rent must be refunded");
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

    // Each sub-step's CU on stage A, which is then closed.
    let (st_prof, _, _) = h.upload_stage_raw(
        vk_pda,
        [2u8; 32],
        proved.statements_root,
        proved.batch_count,
        proved.security_tier,
        &proved.proof_bytes,
    );
    h.freeze_stage(vk_pda, st_prof).unwrap();
    let mut costs = Vec::new();
    println!("  [Substep CU profile]:");
    loop {
        let acc = h.svm.get_account(&st_prof).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let cu = h.crank(vk_pda, st_prof, 1, DEFAULT_ROW_CHUNK as u16).unwrap().compute_units_consumed;
        costs.push(cu);
        println!("    - {lbl}: {cu} CU");
    }
    println!("  [Substep sum]: {} CU", costs.iter().sum::<u64>());
    let fin_prof = h.finalize_ephemeral_close(st_prof).unwrap();
    assert_receipt(&fin_prof, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    println!("  OP_FINALIZE_EPHEMERAL_CLOSE: {} CU", fin_prof.compute_units_consumed);

    // The packed schedule on a second stage: everything but the fees comes back.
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
    // into a fixed 8-crank control. The fused run below profiles its own schedule.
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
        "the whole of the stage's rent must be refunded"
    );
    let steps = profiled_schedule(&costs);
    let (packed_vk, key_txs) = h.fused_small_vk([5; 32], &vk_payload, vk_digest);
    let fused = h.fused_stage(packed_vk, [4; 32], &proved, &steps, DEFAULT_ROW_CHUNK as u16);
    assert!(fused < total_txs as usize);
    println!("Everyday80 cold txs including VK: {} -> {}", total_txs as usize + vk_upload_cus.len() + 1, key_txs + fused);
}

#[test]
fn litesvm_sbfv3_benchmark2_conservation_k4_b1() {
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
    let mut profile: Vec<(String, u64)> = Vec::new();
    println!("  [Substep CU profile]:");
    loop {
        let acc = h.svm.get_account(&st_prof).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let cu = h.crank(vk_pda, st_prof, 1, CONSERVATION_K4_ROW_CHUNK).unwrap().compute_units_consumed;
        println!("    - {lbl}: {cu} CU");
        profile.push((lbl, cu));
    }
    let costs: Vec<u64> = profile.iter().map(|&(_, cu)| cu).collect();
    let weight_steps = profile.iter().filter(|(lbl, _)| lbl == "WprgWeights").count();
    assert_eq!(
        weight_steps,
        vk_view.wprg.num_and_rows.div_ceil(CONSERVATION_K4_ROW_CHUNK as usize),
        "one WprgWeights substep per row chunk"
    );
    println!("  [Substep sum]: {} CU over {} substeps", costs.iter().sum::<u64>(), costs.len());
    h.finalize_ephemeral_close(st_prof).unwrap();

    // Run packed cranks and take the receipt.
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

    // The measured substeps (no ShoutRead; 4 inner trees) packed in order into cranks, so the
    // schedule follows the kernel the Lean compiler emits instead of a fixed row count.
    let mut next = 0;
    let schedule: Vec<(u8, String)> = profiled_schedule(&costs)
        .into_iter()
        .enumerate()
        .map(|(k, n)| {
            let names: Vec<&str> = profile[next..next + n as usize].iter().map(|(l, _)| l.as_str()).collect();
            next += n as usize;
            (n, format!("Crank{}:{}", k + 1, names.join("+")))
        })
        .collect();
    let schedule: Vec<(u8, &str)> = schedule.iter().map(|(n, l)| (*n, l.as_str())).collect();
    let crank_cus = h.run_packed_cranks(vk_pda, st_pack, &schedule, CONSERVATION_K4_ROW_CHUNK, true);

    let fin_meta = h.finalize_ephemeral_close(st_pack).unwrap();
    assert_receipt(&fin_meta, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    let fin_cu = fin_meta.compute_units_consumed;
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin_cu;

    // The stage's rent comes back: the whole costs its fees.
    assert!(h.svm.get_account(&st_pack).is_none());
    let total_txs = (1 + stage_write_cus.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(bal_before - bal_after, total_txs * 5_000);

    println!(
        "Benchmark 2 TOTAL: {} CU across {} packed cranks (+receipt={} CU) | Stage upload: {} txs (init={}, freeze={}, temp_rent={}) | Permanent rent delta: 0 lamports",
        total_verify_cu,
        crank_cus.len(),
        fin_cu,
        1 + stage_write_cus.len() + 1,
        stage_init_cu,
        freeze_cu,
        stage_rent
    );
}

#[test]
fn litesvm_sbfv3_benchmark3_batched_b4_zklean_shout_cpi() {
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
    // Price the same aggregate with the common upload plan, including
    // its last-write verification and ephemeral receipt packet.
    let steps = profiled_schedule(&h.step_costs(vk_pda, [24; 32], &proved, DEFAULT_ROW_CHUNK as u16));
    h.fused_stage(vk_pda, [23; 32], &proved, &steps, DEFAULT_ROW_CHUNK as u16);
}

#[test]
fn litesvm_sbfv3_benchmark4_batched_b8_zklean_shout() {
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
    let (vk_pda, _) = h.fused_small_vk([61; 32], &vk_payload, vk_digest);
    // Count the proof bytes and finalization as well as the cranks.
    let steps = profiled_schedule(&h.step_costs(vk_pda, [63; 32], &proved, DEFAULT_ROW_CHUNK as u16));
    let txs = h.fused_stage(vk_pda, [62; 32], &proved, &steps, DEFAULT_ROW_CHUNK as u16);
    println!("B=8 warm signed packets per statement: {:.2}", txs as f64 / 8.0);
}

#[test]
fn litesvm_sbfv3_adversarial_tamper_suite_batch_instance_and_all_phases() {
    let (vk_payload, _, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, &[0x55; 32]);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    let rv = vk_view.wprg.row_vars();
    let wv = vk_view.wprg.word_vars();

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([31u8; 32], &vk_payload);

    // 1. Wrong statements_root rejected at OP_FREEZE_STAGE, premature cranks/finalizes rejected,
    //    and OP_CLOSE_STAGE refunds the whole rent.
    let mut wrong_root = proved.statements_root;
    wrong_root[0] ^= 1;
    let bal0 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st1, _, w1) = h.upload_stage_raw(vk_pda, [41u8; 32], wrong_root, 1, TIER_EVERYDAY80, &proved.proof_bytes);
    custom(h.crank(vk_pda, st1, 1, DEFAULT_ROW_CHUNK as u16).unwrap_err(), ERR_NOT_FROZEN);
    custom(h.freeze_stage(vk_pda, st1).unwrap_err(), ERR_PUBLIC_IO_MISMATCH);
    custom(h.finalize_ephemeral_close(st1).unwrap_err(), ERR_NOT_VERIFIED);
    h.close_stage(st1).unwrap();
    assert!(h.svm.get_account(&st1).is_none());
    let bal1 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let expected_fees = (1 + w1.len() + 3 + 1) as u64 * 5_000;
    assert_eq!(bal0 - bal1, expected_fees, "the aborted stage's rent must be refunded");
    println!("  [tamper PASS] Premature crank/finalize + wrong statements_root rejected; rent refunded");

    // 2. Tampered batch instance `b = 2` `pub_io` inside a real `B = 4` proof.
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

    // 2b. The same with statements_root recomputed to match: the freeze takes it, a crank refuses it.
    let (log_b, bad_pub_blocks) = parse_batched_pub_io(&bad_b4).unwrap();
    let forged_root = compute_statements_root(&HostKeccak256, log_b, bad_pub_blocks, vk_view.wprg.num_words).unwrap();
    assert_ne!(forged_root, proved_b4.statements_root);
    let (st_b2b, _, _) = h.upload_stage_raw(vk_pda, [43u8; 32], forged_root, 4, TIER_EVERYDAY80, &bad_b4);
    h.freeze_stage(vk_pda, st_b2b).unwrap();
    custom(h.crank(vk_pda, st_b2b, 1, DEFAULT_ROW_CHUNK as u16).unwrap_err(), ERR_OUTER_SUMCHECK);
    h.close_stage(st_b2b).unwrap();
    println!("  [tamper PASS] Tampered batch instance b=2 pub_io rejected (both statements_root & transcript binding)");

    // 3. One changed bit in each part of the proof, each refused by the step that reads it.
    let pub_io_len = 2 + 10 * pub_words.len();
    let outer_off = PROOF_HEADER_BYTES + pub_io_len;
    // The outer mask's sum, the rounds, the three finals, the outer mask's evaluation.
    let outer_bytes = 24 + (6 + rv + 1) * 72 + 72 + 24;
    let shout_off = outer_off + outer_bytes;
    let shout_bytes = 24 + 8 * 48 + 24 + (4 + 5 + 6) * 72 + 3 * 48;
    let inner_off = shout_off + shout_bytes;
    // HVZK mask sum `G`, the rounds, `seg_val`, and the mask evaluation `g(rho)`.
    let inner_bytes = 24 + (6 + wv + 1) * 48 + 2 * 24;
    let rs_off = inner_off + inner_bytes;
    let bf_off = rs_off + 64 * 24;
    let bf = dsig_solana_sbf::pcs::BaseFoldParams::everyday80(wv).unwrap();
    // The mask join's two values, four values a fold round, the inner roots, the final
    // coefficients and their high coefficient; then the grinding nonce.
    let pow_off = bf_off + 2 * 24 + bf.total_folds() * 4 * 24 + (bf.num_trees - 1) * 32 + ((1 << bf.final_vars) + 1) * 24;
    let last_byte = proved.proof_bytes.len() - 1;

    for (case_idx, (name, flip_off, expect_err)) in [
        ("changed outer mask sum", outer_off, ERR_OUTER_SUMCHECK),
        ("tampered WPRG outer sumcheck", outer_off + 24 + 72, ERR_OUTER_SUMCHECK),
        ("changed outer mask evaluation", outer_off + outer_bytes - 24, ERR_OUTER_SUMCHECK),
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
        let err = caught.unwrap_or_else(|| panic!("case '{name}' must be rejected on chain"));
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
    assert_eq!(vk_view.wprg.scratch_tail_bytes(), (1000 + 1020 + 1536) * 24);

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

/// The pieces of a key make the same key in whatever order they come, one that lacks a piece is not that key, and from the first call that checks it on nothing of it changes: a check of several calls
/// goes on from what the one before has seen.
#[test]
fn a_key_is_written_in_any_order_and_not_once_it_is_being_checked() {
    let (payload, digest, _, _) = build_dense_chain_instance(3_793, 0x5EED_0012);
    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 200_000_000_000).unwrap();
    let writer = h.writer.pubkey();
    let write = |at: usize, piece: &[u8]| [&[OP_WRITE_VK][..], &(at as u32).to_le_bytes(), piece].concat();
    let whole = VK_HEADER_BYTES + payload.len();
    let begun = |h: &mut SvmHarness, salt: [u8; 32], lacks: Option<usize>| {
        let at = Address::find_program_address(&[VK_SEED, writer.as_ref(), &salt], &PROGRAM).0;
        h.send_with_cu(vec![h.signer(), rw(at), ro(SYSTEM)], [&[OP_INIT_VK][..], &salt, &(payload.len() as u32).to_le_bytes()].concat(), None).0.unwrap();
        // Before the account has its size there is no place for the last piece.
        let last = payload.len().div_ceil(MAX_CHUNK) - 1;
        custom(h.send_with_cu(vec![h.signer(), rw(at)], write(last * MAX_CHUNK, &payload[last * MAX_CHUNK..]), None).0.unwrap_err(), ERR_INCOMPLETE_UPLOAD);
        for i in 0..whole.div_ceil(MAX_RESIZE_STEP) {
            h.send_with_cu(vec![h.signer(), rw(at)], write(i, &[]), None).0.unwrap();
        }
        assert_eq!(h.svm.get_account(&at).unwrap().data.len(), whole);
        for (i, piece) in payload.chunks(MAX_CHUNK).enumerate().rev().filter(|(i, _)| Some(*i) != lacks) {
            h.send_with_cu(vec![h.signer(), rw(at)], write(i * MAX_CHUNK, piece), None).0.unwrap();
        }
        at
    };
    let phase = |h: &SvmHarness, at: &Address| h.svm.get_account(at).unwrap().data[VK_PHASE];
    let freeze = |h: &mut SvmHarness, at: Address, n: u32| h.send_with_cu(vec![h.signer(), rw(at)], vec![OP_FREEZE_VK], Some(1_400_000 - n)).0;

    let at = begun(&mut h, [61; 32], None);
    freeze(&mut h, at, 0).unwrap();
    assert!(![PHASE_WRITING, PHASE_FROZEN].contains(&phase(&h, &at)), "its check takes more than one call");
    let mut bent = payload[..MAX_CHUNK].to_vec();
    bent[MAX_CHUNK - 1] ^= 1;
    for data in [write(0, &bent), write(0, &payload[..MAX_CHUNK]), write(0, &[])] {
        custom(h.send_with_cu(vec![h.signer(), rw(at)], data, None).0.unwrap_err(), ERR_FROZEN);
    }
    for n in 1..64 {
        if phase(&h, &at) == PHASE_FROZEN {
            break;
        }
        freeze(&mut h, at, n).unwrap();
    }
    let a = h.svm.get_account(&at).unwrap();
    assert_eq!((a.data[VK_PHASE], &a.data[VK_DIGEST..VK_PHASE]), (PHASE_FROZEN, &digest[..]));

    let at = begun(&mut h, [62; 32], Some(1));
    for n in 0..64 {
        if phase(&h, &at) == PHASE_FROZEN || freeze(&mut h, at, n).is_err() {
            break;
        }
    }
    let a = h.svm.get_account(&at).unwrap();
    assert!(a.data[VK_PHASE] != PHASE_FROZEN || a.data[VK_DIGEST..VK_PHASE] != digest[..]);
}

#[test]
fn litesvm_sbfv3_benchmark5_dense_3793_rows_scratch_tail() {
    // The shape of an 11-permutation `TurboSHAKE256` membership circuit: 3,793 rows, 3,813 words,
    // 34 terms per row (`word_vars = row_vars = 12`, `m = 14`).
    let (vk_payload, vk_digest, witness, pub_words) = build_dense_chain_instance(3_793, 0x5EED_0012);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    assert_eq!((vk_view.wprg.word_vars(), vk_view.wprg.row_vars()), (12, 12));
    let tail = vk_view.wprg.scratch_tail_bytes();
    assert_eq!(tail, (3793 + 3813 + 1536) * 24);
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
    assert!(*freeze_cus.iter().max().unwrap() <= LIMIT);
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
    assert!(max_cu <= LIMIT, "a crank used {max_cu} CU");

    let meta = h.finalize_ephemeral_close(stage_pda).unwrap();
    assert_receipt(&meta, vk_digest, proved.statements_root, 1, TIER_EVERYDAY80, proved.proof_bytes.len());
    println!("OP_FINALIZE_EPHEMERAL_CLOSE: {} CU", meta.compute_units_consumed);
    assert!(h.svm.get_account(&stage_pda).map_or(true, |a| a.lamports == 0));
    // Every lamport of stage rent is back with the writer; only signature fees are spent.
    let bal_after = h.svm.get_balance(&writer_key).unwrap();
    let fees = bal_before - bal_after;
    assert!(fees < 5_000 * 2 * (write_cus.len() + grows + cranks + 8) as u64, "fees {fees}");
    assert!(fees < stage_rent / 100, "stage rent {stage_rent} must be refunded (spent {fees})");

    // Replay the same proof over a compact account. Only the head may
    // be written until the verifier retires overlapping scratch.
    let salt = [54u8; 32];
    let compact = Address::find_program_address(&[STAGE_SEED, writer_key.as_ref(), &salt], &PROGRAM).0;
    let proof = &proved.proof_bytes;
    let mut init = vec![OP_INIT_STAGE];
    init.extend_from_slice(&salt);
    init.extend_from_slice(&proved.statements_root);
    init.extend_from_slice(&proved.batch_count.to_le_bytes());
    init.push(proved.security_tier);
    init.extend_from_slice(&(proof.len() as u32).to_le_bytes());
    init.push(COMPACT_SHARED);
    h.send_with_cu(vec![h.signer(), ro(vk_pda), rw(compact), ro(SYSTEM)], init, None).0.unwrap();
    let target = compact_size(proved.security_tier, COMPACT_SHARED, proof.len(), compact_tail_len(&vk_view)).unwrap();
    assert!(target < full);
    while h.svm.get_account(&compact).unwrap().data.len() < target {
        let old = h.svm.get_account(&compact).unwrap().data.len();
        let mut grow = vec![OP_WRITE_STAGE];
        grow.extend_from_slice(&u32::MAX.to_le_bytes());
        h.send_with_cu(vec![h.signer(), rw(compact)], grow, None).0.unwrap();
        assert!(h.svm.get_account(&compact).unwrap().data.len() > old);
    }
    let append = |h: &mut SvmHarness, at: usize, end: usize| {
        let mut ix = vec![OP_WRITE_STAGE];
        ix.extend_from_slice(&(at as u32).to_le_bytes());
        ix.extend_from_slice(&proof[at..end]);
        h.send_with_cu(vec![h.signer(), rw(compact)], ix, None).0
    };
    let mut written = 0;
    while written < STAGE_COMPACT_HEAD - 1 {
        let end = (written + MAX_CHUNK_V1).min(STAGE_COMPACT_HEAD - 1);
        append(&mut h, written, end).unwrap();
        written = end;
    }
    custom(h.freeze_stage(vk_pda, compact).unwrap_err(), ERR_INCOMPLETE_UPLOAD);
    let err = append(&mut h, written, written + 2).unwrap_err();
    assert!(matches!(err.err, TransactionError::InstructionError(_, InstructionError::InvalidInstructionData)));
    append(&mut h, written, written + 1).unwrap();
    written += 1;
    h.freeze_stage(vk_pda, compact).unwrap();
    let mut overlap = false;
    for _ in 0..=400 {
        let account = h.svm.get_account(&compact).unwrap();
        if account.data[STAGE_PHASE] == PHASE_VERIFIED { break; }
        let limit = compact_write_limit(&account.data).unwrap();
        assert!(limit >= written);
        overlap |= limit > STAGE_COMPACT_HEAD && limit < proof.len();
        while written < limit {
            let end = (written + MAX_CHUNK_V1).min(limit);
            append(&mut h, written, end).unwrap();
            written = end;
        }
        h.crank(vk_pda, compact, 1, 0).unwrap();
    }
    assert!(overlap);
    assert_eq!(written, proof.len());
    let replay = h.finalize_ephemeral_close(compact).unwrap();
    assert_eq!(replay.return_data.data, meta.return_data.data);
    assert!(h.svm.get_account(&compact).is_none());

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
/// transaction and take the receipt, asserting every transaction stays under 1.4M CU.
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

    // Its writer alone takes the circuit's source out, and has its rent back. All that follows is checked without it.
    let stranger = std::mem::replace(&mut h.writer, Keypair::new());
    h.svm.airdrop(&h.writer.pubkey(), 1_000_000_000).unwrap();
    assert!(h.send_with_cu(vec![h.signer(), rw(vk_pda)], vec![OP_SLIM_VK], None).0.is_err());
    h.writer = stranger;
    let (whole, had) = (h.svm.get_account(&vk_pda).unwrap(), h.svm.get_balance(&writer_key).unwrap());
    let cu = h.send_with_cu(vec![h.signer(), rw(vk_pda)], vec![OP_SLIM_VK], None).0.unwrap().compute_units_consumed;
    let slim = h.svm.get_account(&vk_pda).unwrap();
    let source = u32::from_le_bytes(vk_payload[..4].try_into().unwrap()) as usize - s.hdr.and_off;
    println!("OP_SLIM_VK: {} -> {} B in {cu} CU", whole.data.len(), slim.data.len());
    assert_eq!(whole.data.len() - slim.data.len(), source);
    assert_eq!(slim.lamports, h.svm.minimum_balance_for_rent_exemption(slim.data.len()));
    assert_eq!(h.svm.get_balance(&writer_key).unwrap() + 5_000, had + whole.lamports - slim.lamports);
    assert_eq!(slim.data[..VK_TOTAL_LEN], whole.data[..VK_TOTAL_LEN], "the digest is that of all of it");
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

    let meta = h.finalize_ephemeral_close(stage_pda).unwrap();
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
    custom(h.finalize_ephemeral_close(bad_stage).unwrap_err(), ERR_NOT_VERIFIED);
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
fn litesvm_sbfv3_slbc_v2_blocks_shout_intmul_crank_and_receipt() {
    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 100_000_000_000).unwrap();
    run_slbc_on_chain(&mut h, false, 71);
    run_slbc_on_chain(&mut h, true, 91);
}

#[test]
fn litesvm_sbfv3_standard128_roundtrip_and_downgrade_rejection() {
    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 100_000_000_000).unwrap();

    // Small HVZK WPRG circuit (zero ShoutRead -> full HVZK).
    let mut b = LeanWprgBuilder::new(2);
    let w2 = b.alloc_word();
    let _secret = b.alloc_word();
    b.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(1, LeanShiftOp::Id)], 0, vec![(w2, LeanShiftOp::Id)]);
    let wprg = b.encode();
    let (vk_payload, vk_digest) = encode_vk_payload(&wprg, &[], &[]);
    let (vk_pda, _, _) = h.upload_vk([0x51; 32], &vk_payload);

    let (a, bv) = (0xCAFE_BABE_1234_5678u64, 0x0F0F_F0F0_AAAA_5555u64);
    let witness = [a, bv, a & bv, 0xDEAD_BEEF_9999_0001u64];
    let pub_words = [(2u16, a & bv)];

    // 1. Prove under Standard128 (`Ext5`, 48 B double-Keccak digests).
    let s128 = prove_solana_slab_with_tier(
        &vk_payload,
        &witness,
        &pub_words,
        SolanaSecurityTier::Standard128,
        &[0xA8; 32],
    );
    assert_eq!(s128.security_tier, TIER_STANDARD128);
    assert_eq!(s128.vk_digest, vk_digest);
    println!(
        "\n=== Standard128 On-Chain SBF Test: proof={} B ({:.2} KiB) ===",
        s128.proof_bytes.len(),
        s128.proof_bytes.len() as f64 / 1024.0
    );

    let (stage_pda, _, baseline_writes) = h.upload_stage_raw(
        vk_pda,
        [0x52; 32],
        s128.statements_root,
        1,
        TIER_STANDARD128,
        &s128.proof_bytes,
    );
    h.freeze_stage(vk_pda, stage_pda).unwrap();

    let mut by_step: Vec<(String, usize, u64)> = Vec::new();
    let mut cranks = 0usize;
    let mut costs = Vec::new();
    loop {
        let acc = h.svm.get_account(&stage_pda).unwrap();
        if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
            break;
        }
        let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
        let meta = h
            .send_with_cu(vec![ro(vk_pda), rw(stage_pda)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000))
            .0
            .unwrap_or_else(|e| panic!("S128 crank [{lbl}] failed: {e:?}"));
        let cu = meta.compute_units_consumed;
        cranks += 1;
        costs.push(cu);
        println!("S128 substep {cranks} {lbl}: {cu} CU");
        assert!(cu <= 1_400_000, "S128 crank {lbl} exceeded 1.4M CU: {cu}");
        match by_step.iter_mut().find(|(l, _, _)| *l == lbl) {
            Some((_, n, mx)) => {
                *n += 1;
                *mx = (*mx).max(cu);
            }
            None => by_step.push((lbl, 1, cu)),
        }
        assert!(cranks <= 250);
    }
    for (lbl, n, mx) in &by_step {
        println!("    - S128 {lbl}: {n} sub-step(s), max {mx} CU");
    }

    println!("S128 single-step sum: {} CU", costs.iter().sum::<u64>());
    let steps = profiled_schedule(&costs);
    let (packed_vk, key_txs) = h.fused_small_vk([0x5a; 32], &vk_payload, vk_digest);
    let fused = h.fused_stage(packed_vk, [0x59; 32], &s128, &steps, 0);
    let unfused = 1 + baseline_writes.len() + 1 + steps.len() + 1;
    println!("S128 same packed schedule without fusion: {unfused} txs, single-step reference: {} txs", unfused - steps.len() + cranks);
    assert!(fused < unfused);
    println!("Standard128 cold txs including VK: {} -> {}", unfused + vk_payload.len().div_ceil(MAX_CHUNK) + 2, key_txs + fused);

    // 2. The receipt carries TIER_STANDARD128 and passes a consumer that wants it.
    let fin = h.finalize_ephemeral_close(stage_pda).unwrap();
    assert_receipt(&fin, vk_digest, s128.statements_root, 1, TIER_STANDARD128, s128.proof_bytes.len());
    assert_eq!(
        check_receipt_min_tier(
            &fin.return_data.data,
            &vk_digest,
            &s128.statements_root,
            1,
            SolanaSecurityTier::Standard128,
        ),
        Ok(SolanaSecurityTier::Standard128)
    );
    // 3. Downgrade rejection on-chain: submitting an Everyday80 proof into a Standard128 Stage PDA
    //    fails at OP_FREEZE_STAGE with ERR_TIER_DOWNGRADE.
    let e80 = prove_solana_slab_with_tier(
        &vk_payload,
        &witness,
        &pub_words,
        SolanaSecurityTier::Everyday80,
        &[0xA9; 32],
    );
    let (down_stage, _, _) = h.upload_stage_raw(
        vk_pda,
        [0x54; 32],
        e80.statements_root,
        1,
        TIER_STANDARD128,
        &e80.proof_bytes,
    );
    custom(h.freeze_stage(vk_pda, down_stage).unwrap_err(), ERR_TIER_DOWNGRADE);
    h.close_stage(down_stage).unwrap();

    // 4. A consumer that wants Standard128 turns an Everyday80 receipt away.
    let (e80_stage, _, _) = h.upload_stage_raw(
        vk_pda,
        [0x55; 32],
        e80.statements_root,
        1,
        TIER_EVERYDAY80,
        &e80.proof_bytes,
    );
    h.freeze_stage(vk_pda, e80_stage).unwrap();
    while h.svm.get_account(&e80_stage).unwrap().data[STAGE_PHASE] != PHASE_VERIFIED {
        h.send_with_cu(vec![ro(vk_pda), rw(e80_stage)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000))
            .0
            .unwrap();
    }
    let e80_fin = h.finalize_ephemeral_close(e80_stage).unwrap();
    assert_receipt(&e80_fin, vk_digest, e80.statements_root, 1, TIER_EVERYDAY80, e80.proof_bytes.len());
    assert_eq!(
        check_receipt_min_tier(
            &e80_fin.return_data.data,
            &vk_digest,
            &e80.statements_root,
            1,
            SolanaSecurityTier::Standard128,
        ),
        Err(ERR_TIER_DOWNGRADE)
    );
}

/// Single-source Lean 4 **universally quantified (`∀ x : UInt64`)** symbolic 64-bit wire-partition
/// `WPRG` v1 circuit (`PanZk.ZkLean.U64RoundtripFutamura.u64ForallSymbolicWordCircuit`, 41 words,
/// 38 `WordAnd` rows, 0 `IntMul` rows, its byte lanes read as fields (`ShiftOp.field`); no word is a concrete `x`: it states `∀ x : UInt64` across
/// all `2^64` inputs via Lean 4 `u64ForallSymbolic_implies_u64_roundtrip`).
const U64_ROUNDTRIP_FORALL_WPROG: &[u8] =
    include_bytes!("../../../../panzk/benchmarks/zklean_reproducible/u64_roundtrip_forall_symbolic.wprog");

const U64_ROUNDTRIP_FORALL_WPROG_SHA256: &str =
    "d7c514274e043a64d98938393ba18bce1307f16a822f1e90fedb8ffe56259bb5";

fn solve_semreg_wprg_trace(wprg: &WprgView<'_>, inputs: &[u64]) -> Option<Vec<u64>> {
    if inputs.len() != wprg.input_words {
        return None;
    }
    let mut w = vec![0u64; wprg.num_words];
    let mut known = vec![false; wprg.num_words];
    for (i, &v) in inputs.iter().enumerate() {
        w[i] = v;
        known[i] = true;
    }
    loop {
        let mut progress = false;
        for row in 0..wprg.num_and_rows {
            let mut unknown: Option<usize> = None;
            let mut multi = false;
            for side in 0..3 {
                let (lo, hi) = wprg.row_term_range(row, side);
                for idx in lo..hi {
                    let (wid, _) = wprg.term(idx);
                    if !known[wid] {
                        match unknown {
                            None => unknown = Some(wid),
                            Some(prev) if prev == wid => {}
                            Some(_) => {
                                multi = true;
                                break;
                            }
                        }
                    }
                }
                if multi {
                    break;
                }
            }
            if multi {
                continue;
            }
            if let Some(target) = unknown {
                let mut val = 0u64;
                for bit in 0..64 {
                    w[target] = val;
                    let [a, b, c] = wprg.eval_row(row, &w);
                    val |= (((a & b) ^ c) >> bit & 1) << bit;
                }
                w[target] = val;
                let [a, b, c] = wprg.eval_row(row, &w);
                if (a & b) ^ c != 0 {
                    let mut val_hi = 0u64;
                    for bit in (0..64).rev() {
                        w[target] = val_hi;
                        let [a2, b2, c2] = wprg.eval_row(row, &w);
                        val_hi |= (((a2 & b2) ^ c2) >> bit & 1) << bit;
                    }
                    w[target] = val_hi;
                    let [a2, b2, c2] = wprg.eval_row(row, &w);
                    if (a2 & b2) ^ c2 != 0 {
                        return None;
                    }
                }
                known[target] = true;
                progress = true;
            }
        }
        if !progress {
            break;
        }
    }
    if known.iter().all(|&k| k) && wprg.eval_check(&w) {
        Some(w)
    } else {
        None
    }
}

#[test]
fn litesvm_sbfv3_u64_roundtrip_forall_symbolic_standard128() {
    use std::time::Instant;

    let digest = Sha256::digest(U64_ROUNDTRIP_FORALL_WPROG);
    let hex: String = digest.iter().map(|b| format!("{b:02x}")).collect();
    assert_eq!(
        hex, U64_ROUNDTRIP_FORALL_WPROG_SHA256,
        "u64_roundtrip_forall_symbolic.wprog SHA-256 pin mismatch"
    );
    let wprg = WprgView::parse(U64_ROUNDTRIP_FORALL_WPROG).expect("Lean WPRG v1 parses");
    assert_eq!(
        (wprg.num_words, wprg.input_words, wprg.output_offset, wprg.output_words, wprg.num_and_rows),
        (41, 4, 40, 1, 38)
    );

    // Solve causal witness for the universally quantified `∀ x : UInt64` symbolic 8-lane partition
    // (`en = !0`, `arg0 = loMasks = 0x00FF_00FF_00FF_00FF`, `arg1 = hiMasks = 0x00FF_00FF_00FF_00FF`, `fuel_in = 10`).
    const CANON_MASK_WORD: u64 = 0x00FF_00FF_00FF_00FF;
    let honest_inputs = [u64::MAX, CANON_MASK_WORD, CANON_MASK_WORD, 10u64];
    let witness = solve_semreg_wprg_trace(&wprg, &honest_inputs).expect("causal witness solves");
    assert!(wprg.eval_check(&witness), "honest witness must satisfy every row");
    let ret_word = wprg.output_offset; // `ret0 = raw & st.ok` (1 iff honest & status==0)
    let fuel_out_word = wprg.output_offset - 1; // `fuel_out = fuel_in - cost = 8`
    let status_word = wprg.output_offset - 2; // `status` (0 iff no trap)
    assert_eq!(witness[ret_word], 1, "honest symbolic forall-u64 partition must return ret0 == 1");
    assert_eq!(witness[fuel_out_word], 8, "honest fuel_out == 10 - 2");
    assert_eq!(witness[status_word], 0, "honest symbolic forall-u64 partition must halt with status == 0");

    // Negative falsifiability teeth (matching Lean `#assert_std_axioms` teeth 1..3):
    for (tooth_lbl, lo_m, hi_m) in [
        ("missing bit 0 (0x00FE)", 0x00FF_00FF_00FF_00FE, CANON_MASK_WORD),
        ("overlapping lane 0/1 (0x01FF)", 0x00FF_00FF_00FF_01FF, CANON_MASK_WORD),
        ("lane 7 bit-64 overflow (0x01FF)", CANON_MASK_WORD, 0x01FF_00FF_00FF_00FF),
    ] {
        let bad = solve_semreg_wprg_trace(&wprg, &[u64::MAX, lo_m, hi_m, 10u64])
            .unwrap_or_else(|| panic!("causal witness solves for tooth {tooth_lbl}"));
        assert!(wprg.eval_check(&bad));
        assert_eq!(bad[ret_word], 0, "tooth {tooth_lbl} must zero ret0");
        assert_ne!(bad[status_word], 0, "tooth {tooth_lbl} must set non-zero trap status");
    }

    // Public statement binds `en = !0`, symbolic `loMasks = 0x00FF00FF00FF00FF`,
    // `hiMasks = 0x00FF00FF00FF00FF`, `fuel_in = 10`, `status == 0`, and `ret0 == 1`.
    let pub_words = [
        (0u16, u64::MAX),
        (1u16, CANON_MASK_WORD),
        (2u16, CANON_MASK_WORD),
        (3u16, 10u64),
        (status_word as u16, 0u64),
        (ret_word as u16, 1u64),
    ];
    let (vk_payload, vk_digest) = encode_vk_payload(U64_ROUNDTRIP_FORALL_WPROG, &[], &[]);

    let mut h = SvmHarness::new();
    h.svm.airdrop(&h.writer.pubkey(), 100_000_000_000).unwrap();
    let (vk_pda, _, _) = h.upload_vk([0x71; 32], &vk_payload);

    for (label, tier_enum, tier_u8, stage_seed, proof_seed) in [
        ("Everyday80", SolanaSecurityTier::Everyday80, TIER_EVERYDAY80, [0x72; 32], [0xB1; 32]),
        ("Standard128", SolanaSecurityTier::Standard128, TIER_STANDARD128, [0x74; 32], [0xB2; 32]),
    ] {
        let tp0 = Instant::now();
        let pf = prove_solana_slab_with_tier(
            &vk_payload,
            &witness,
            &pub_words,
            tier_enum,
            &proof_seed,
        );
        let prove_ms = tp0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(pf.security_tier, tier_u8);
        assert_eq!(pf.vk_digest, vk_digest);

        let (stage_pda, _, _) = h.upload_stage_raw(
            vk_pda,
            stage_seed,
            pf.statements_root,
            1,
            tier_u8,
            &pf.proof_bytes,
        );
        let freeze_meta = h.freeze_stage(vk_pda, stage_pda).unwrap();

        let mut total_crank_cu = 0u64;
        let mut max_crank_cu = 0u64;
        let mut cranks = 0usize;
        let mut by_step: Vec<(String, usize, u64, u64)> = Vec::new();
        loop {
            let acc = h.svm.get_account(&stage_pda).unwrap();
            if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
                break;
            }
            let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
            let row_chunk: u16 = if tier_u8 == TIER_STANDARD128 { 16 } else { DEFAULT_ROW_CHUNK as u16 };
            let meta = h
                .crank(vk_pda, stage_pda, 1, row_chunk)
                .unwrap_or_else(|e| panic!("u64_roundtrip {label} crank [{lbl}] failed: {e:?}"));
            let cu = meta.compute_units_consumed;
            assert!(cu <= 1_400_000, "{label} crank {lbl} exceeded 1.4M CU: {cu}");
            total_crank_cu += cu;
            max_crank_cu = max_crank_cu.max(cu);
            cranks += 1;
            match by_step.iter_mut().find(|(l, _, _, _)| *l == lbl) {
                Some((_, n, sum, mx)) => {
                    *n += 1;
                    *sum += cu;
                    *mx = (*mx).max(cu);
                }
                None => by_step.push((lbl, 1, cu, cu)),
            }
            assert!(cranks <= 250);
        }

        let fin = h.finalize_ephemeral_close(stage_pda).unwrap();
        assert_receipt(&fin, vk_digest, pf.statements_root, 1, tier_u8, pf.proof_bytes.len());
        assert_eq!(
            check_receipt_min_tier(
                &fin.return_data.data,
                &vk_digest,
                &pf.statements_root,
                1,
                tier_enum,
            ),
            Ok(tier_enum)
        );

        println!(
            "\n=== Solana SBPFv3 ({label}) u64_roundtrip_forall_symbolic.wprog (∀x:UInt64, 38 WordAnd rows, 0 IntMul) ==="
        );
        println!(
            "  prove={prove_ms:.2} ms | proof={} B ({:.2} KiB) | freeze={} CU | cranks={cranks} txs | total_crank_cu={total_crank_cu} CU (max/tx={max_crank_cu} CU) | finalize={} CU",
            pf.proof_bytes.len(),
            pf.proof_bytes.len() as f64 / 1024.0,
            freeze_meta.compute_units_consumed,
            fin.compute_units_consumed,
        );
        for (lbl, n, sum, mx) in &by_step {
            println!("    - {lbl:18}: {n:2} tx(s), sum={sum:9} CU, max={mx:7} CU");
        }
    }
}

#[test]
fn litesvm_sbfv3_4kb_v1_staging_vs_legacy_920b_and_oversize_rejection() {
    let mut b = LeanWprgBuilder::new(2);
    let out_w = b.alloc_word();
    let _pad = b.alloc_word();
    b.push_row(0, vec![(0, LeanShiftOp::Id)], 0, vec![(1, LeanShiftOp::Id)], 0, vec![(out_w, LeanShiftOp::Id)]);
    b.output_offset = out_w;
    b.output_words = 1;
    let wprg = b.encode();
    let (vk_payload, vk_digest) = encode_vk_payload(&wprg, &[], &[]);

    let (a, bv) = (0x1234_5678_9ABC_DEF0u64, 0x0F0F_F0F0_5555_AAAAu64);
    let witness = [a, bv, a & bv, 0xCAFE_0001u64];
    let pub_words = [(2u16, a & bv)];
    let mut os_rng = dsig_field::rng::XofRng::from_os().expect("OS /dev/urandom entropy");
    let mut proof_seed = [0u8; 32];
    os_rng.fill(&mut proof_seed);
    let pf = prove_solana_slab_with_tier(&vk_payload, &witness, &pub_words, SolanaSecurityTier::Everyday80, &proof_seed);

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([0xC1; 32], &vk_payload);

    // 1. Upload with 3,800 B Solana SIMD-0385 v1 chunks.
    let v1_chunks = pf.proof_bytes.len().div_ceil(MAX_CHUNK_V1);
    let legacy_chunks = pf.proof_bytes.len().div_ceil(MAX_CHUNK_LEGACY);
    assert!(legacy_chunks >= v1_chunks * 4);
    let (stage_v1, _, write_cus_v1) = h.upload_stage_raw(
        vk_pda,
        [0xC2; 32],
        pf.statements_root,
        1,
        TIER_EVERYDAY80,
        &pf.proof_bytes,
    );
    h.freeze_stage(vk_pda, stage_v1).unwrap();
    while h.svm.get_account(&stage_v1).unwrap().data[STAGE_PHASE] != PHASE_VERIFIED {
        h.send_with_cu(vec![ro(vk_pda), rw(stage_v1)], vec![OP_VERIFY_CRANK, 1], Some(1_400_000))
            .0
            .unwrap();
    }
    let fin_v1 = h.finalize_ephemeral_close(stage_v1).unwrap();
    assert_receipt(&fin_v1, vk_digest, pf.statements_root, 1, TIER_EVERYDAY80, pf.proof_bytes.len());

    // 2. Legacy 920 B chunks, which fit a 1,232 B packet.
    let salt_leg = [0xC3; 32];
    let stage_leg = Address::find_program_address(&[STAGE_SEED, h.writer.pubkey().as_ref(), &salt_leg], &PROGRAM).0;
    let mut init = vec![OP_INIT_STAGE];
    init.extend_from_slice(&salt_leg);
    init.extend_from_slice(&pf.statements_root);
    init.extend_from_slice(&1u16.to_le_bytes());
    init.push(TIER_EVERYDAY80);
    init.extend_from_slice(&(pf.proof_bytes.len() as u32).to_le_bytes());
    h.send_with_cu(vec![h.signer(), ro(vk_pda), rw(stage_leg), ro(SYSTEM)], init, None).0.unwrap();
    while h.svm.get_account(&stage_leg).unwrap().data.len() < STAGE_PAYLOAD_OFF + MAX_CHUNK_LEGACY {
        let mut grow = vec![OP_WRITE_STAGE];
        grow.extend_from_slice(&u32::MAX.to_le_bytes());
        h.send_with_cu(vec![h.signer(), rw(stage_leg)], grow, None).0.unwrap();
    }
    for (i, chunk) in pf.proof_bytes.chunks(MAX_CHUNK_LEGACY).enumerate() {
        let mut ix = vec![OP_WRITE_STAGE];
        ix.extend_from_slice(&((i * MAX_CHUNK_LEGACY) as u32).to_le_bytes());
        ix.extend_from_slice(chunk);
        h.svm.expire_blockhash();
        let tx = Transaction::new_signed_with_payer(
            &[Instruction { program_id: PROGRAM, accounts: vec![h.signer(), rw(stage_leg)], data: ix }],
            Some(&h.writer.pubkey()), &[&h.writer], h.svm.latest_blockhash(),
        );
        let pkt = wincode::serialize(&tx).unwrap().len();
        let res = h.svm.send_transaction(tx);
        assert!(pkt <= SOLANA_LEGACY_TX_MAX_BYTES, "legacy chunk packet {pkt} > 1232 B");
        res.unwrap();
    }
    h.freeze_stage(vk_pda, stage_leg).unwrap();
    h.close_stage(stage_leg).unwrap();

    // 3. Oversized chunk (`MAX_CHUNK_V1 + 1 = 3,801 B`) fails with InvalidInstructionData.
    let salt_bad = [0xC4; 32];
    let stage_bad = Address::find_program_address(&[STAGE_SEED, h.writer.pubkey().as_ref(), &salt_bad], &PROGRAM).0;
    let mut init_b = vec![OP_INIT_STAGE];
    init_b.extend_from_slice(&salt_bad);
    init_b.extend_from_slice(&pf.statements_root);
    init_b.extend_from_slice(&1u16.to_le_bytes());
    init_b.push(TIER_EVERYDAY80);
    init_b.extend_from_slice(&(pf.proof_bytes.len() as u32).to_le_bytes());
    h.send_with_cu(vec![h.signer(), ro(vk_pda), rw(stage_bad), ro(SYSTEM)], init_b, None).0.unwrap();
    let mut bad_chunk = vec![OP_WRITE_STAGE];
    bad_chunk.extend_from_slice(&0u32.to_le_bytes());
    bad_chunk.extend_from_slice(&vec![0xAAu8; MAX_CHUNK_V1 + 1]);
    let err = h.send_with_cu(vec![h.signer(), rw(stage_bad)], bad_chunk, None).0.unwrap_err();
    assert!(matches!(
        err.err,
        TransactionError::InstructionError(_, InstructionError::InvalidInstructionData)
    ));
    h.close_stage(stage_bad).unwrap();

    println!(
        "\n=== Solana 4KB v1 Staging Benchmark (proof={} B): legacy_920B={legacy_chunks} upload txs -> v1_3800B={v1_chunks} upload txs ({:.2}x reduction, {} total stage write+grow txs) ===",
        pf.proof_bytes.len(),
        legacy_chunks as f64 / v1_chunks as f64,
        write_cus_v1.len()
    );
}
