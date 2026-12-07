//! End-to-end `LiteSVM` (Agave 4.3.2) `SBPFv3` execution, CU measurement, and adversarial tamper
//! suite for `dsig-solana-sbf` (`SolanaKeccakSlab`: Lean `WPRG` + `ShoutRead` + `CosetZkBaseFold`).

use std::path::PathBuf;

use dsig_solana_sbf::keccak::{Digest, HostKeccak256};
use dsig_solana_sbf::pcs::TIER_EVERYDAY80;
use dsig_solana_sbf::prover::{LeanWprgBuilder, encode_vk_payload, prove_solana_slab};
use dsig_solana_sbf::slab::{
    DEFAULT_ROW_CHUNK, PROOF_HEADER_BYTES, STEP_BF_SUMCHECK, STEP_BF_WFINAL, STEP_DONE,
    STEP_FINAL_CHECK, STEP_INNER_FINAL, STEP_INNER_TREES, STEP_OUTER, STEP_PUB_AND_INNER,
    STEP_RING_SWITCH_0, STEP_RING_SWITCH_1, STEP_SHOUT_GKR, STEP_SHOUT_T, STEP_TREE0_LEAVES,
    STEP_TREE0_MERKLE, STEP_WPRG_WEIGHTS, verify_crank_step,
};
use dsig_solana_sbf::wire::*;
use dsig_solana_sbf::wprg::{LeanShiftOp, VkView};
use litesvm::{
    LiteSVM,
    types::{FailedTransactionMetadata, TransactionResult},
};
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

/// Build a compact `zkLean`-shaped word + 16-read 8-bit `ShoutRead` lookup circuit (`word_vars = 8`).
///
/// Enforces 16 chained word rounds:
/// * `s_i = acc_i +_64 key_i` (`Add64Eq`)
/// * `idx_i = s_i & 0xFF` (`WordAndRow` byte extraction)
/// * `lu_i = SBOX_TABLE[idx_i]` (`ShoutRead` into 256-entry public table!)
/// * `acc_{i+1} = (rotr64(s_i, 13) & (lu_i ^ MIX_C)) ^ (acc_i >> 3)`
fn build_zklean_word_shout_circuit() -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    const MIX_C: u64 = 0xA5A5_5A5A_1357_9BDF;
    let table: Vec<u64> = (0..256u64)
        .map(|i| {
            let x = i.wrapping_mul(0x9E37_79B9_7F4A_7C15).rotate_left(17) ^ 0xCAFE_BABE_DEAD_BEEF;
            x ^ (x >> 29)
        })
        .collect();

    let mut b = LeanWprgBuilder::new(2);
    let mut vals = vec![0x0123_4567_89AB_CDEFu64, 0xFEDC_BA98_7654_3211u64];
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

        // 3. lu = table[idx] (enforced by ShoutRead!)
        let lu = b.alloc_word();
        let lu_val = table[idx_val as usize];
        vals.push(lu_val);
        shout_pairs.push((idx as u16, lu as u16));

        // 4. cmp = (acc <u s) borrow check (`Borrow64Eq`)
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

/// Build the full `PanZk/Layerless/WprgEmit.lean` `K = 4` multi-asset conservation kernel
/// (25-word I/O layout, `honestEnv` verdict = `1`, plus 4 `ShoutRead` asset-tier lookups into a
/// 256-entry public tier table) in exact 36-byte Lean `WPRG` v1 format (`word_vars = 9`).
fn build_conservation_k4_with_shout() -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
    // 256-entry public asset fee-tier table (native asset 1 -> tier 2, asset 9 -> tier 1, etc.)
    let mut tier_table = vec![1u64; 256];
    tier_table[1] = 2;
    tier_table[9] = 5;

    let honest_env: [u64; 25] = [
        0, 0, 0, 0, 0, 0, 0, 1, 2,
        1, 7, 0, 1,
        1, 5, 1, 0,
        9, 40, 0, 1,
        9, 40, 1, 0,
    ];

    struct K4Builder {
        b: LeanWprgBuilder,
        env: [usize; 25],
        vals: Vec<u64>,
    }
    impl K4Builder {
        fn new(init: [u64; 25]) -> Self {
            Self {
                b: LeanWprgBuilder::new(25),
                env: core::array::from_fn(|i| i),
                vals: init.to_vec(),
            }
        }
        fn alloc(&mut self, v: u64) -> usize {
            let id = self.b.alloc_word();
            self.vals.push(v);
            id
        }
        fn add(&mut self, x: usize, y: usize) -> usize {
            let s = self.alloc(self.vals[x].wrapping_add(self.vals[y]));
            self.b.push_row(
                0,
                vec![(y, LeanShiftOp::Sll(1)), (s, LeanShiftOp::Sll(1))],
                0,
                vec![(x, LeanShiftOp::Sll(1)), (s, LeanShiftOp::Sll(1))],
                0,
                vec![
                    (x, LeanShiftOp::Sll(1)),
                    (y, LeanShiftOp::Sll(1)),
                    (s, LeanShiftOp::Sll(1)),
                    (x, LeanShiftOp::Id),
                    (y, LeanShiftOp::Id),
                    (s, LeanShiftOp::Id),
                ],
            );
            s
        }
        fn ltu(&mut self, x: usize, y: usize) -> usize {
            let bw = self.alloc(borrow64_word(self.vals[x], self.vals[y]));
            self.b.push_row(
                0,
                vec![(x, LeanShiftOp::Id), (y, LeanShiftOp::Id)],
                0,
                vec![(y, LeanShiftOp::Id), (bw, LeanShiftOp::Sll(1))],
                0,
                vec![(bw, LeanShiftOp::Sll(1)), (bw, LeanShiftOp::Id)],
            );
            let q = self.alloc(u64::from(self.vals[x] < self.vals[y]));
            self.b.push_row(0, vec![], 0, vec![], 0, vec![(q, LeanShiftOp::Id), (bw, LeanShiftOp::Srl(63))]);
            q
        }
        fn eq_w(&mut self, x: usize, y: usize) -> usize {
            let z = self.vals[x] ^ self.vals[y];
            let bw = self.alloc(borrow64_word(0, z));
            self.b.push_row(
                0,
                vec![(x, LeanShiftOp::Id), (y, LeanShiftOp::Id)],
                0,
                vec![(x, LeanShiftOp::Id), (y, LeanShiftOp::Id), (bw, LeanShiftOp::Sll(1))],
                0,
                vec![(bw, LeanShiftOp::Sll(1)), (bw, LeanShiftOp::Id)],
            );
            let q = self.alloc(u64::from(self.vals[x] == self.vals[y]));
            self.b.push_row(0, vec![], 0, vec![], 1, vec![(q, LeanShiftOp::Id), (bw, LeanShiftOp::Srl(63))]);
            q
        }
        fn eq_zero(&mut self, x: usize) -> usize {
            let bw = self.alloc(borrow64_word(0, self.vals[x]));
            self.b.push_row(
                0,
                vec![(x, LeanShiftOp::Id)],
                0,
                vec![(x, LeanShiftOp::Id), (bw, LeanShiftOp::Sll(1))],
                0,
                vec![(bw, LeanShiftOp::Sll(1)), (bw, LeanShiftOp::Id)],
            );
            let q = self.alloc(u64::from(self.vals[x] == 0));
            self.b.push_row(0, vec![], 0, vec![], 1, vec![(q, LeanShiftOp::Id), (bw, LeanShiftOp::Srl(63))]);
            q
        }
        fn bit_and(&mut self, x: usize, y: usize) -> usize {
            let r = self.alloc(self.vals[x] & self.vals[y]);
            self.b.push_row(0, vec![(x, LeanShiftOp::Id)], 0, vec![(y, LeanShiftOp::Id)], 0, vec![(r, LeanShiftOp::Id)]);
            r
        }
        fn bit_or(&mut self, x: usize, y: usize) -> usize {
            let r = self.alloc(self.vals[x] | self.vals[y]);
            self.b.push_row(
                u64::MAX,
                vec![(x, LeanShiftOp::Id)],
                u64::MAX,
                vec![(y, LeanShiftOp::Id)],
                u64::MAX,
                vec![(r, LeanShiftOp::Id)],
            );
            r
        }
        fn const_w(&mut self, c: u64) -> usize {
            let w = self.alloc(c);
            self.b.push_row(0, vec![], 0, vec![], c, vec![(w, LeanShiftOp::Id)]);
            w
        }
        fn mux_nz(&mut self, cond: usize, t_w: usize, e_w: usize) -> usize {
            let bw = self.alloc(borrow64_word(0, self.vals[cond]));
            self.b.push_row(
                0,
                vec![(cond, LeanShiftOp::Id)],
                0,
                vec![(cond, LeanShiftOp::Id), (bw, LeanShiftOp::Sll(1))],
                0,
                vec![(bw, LeanShiftOp::Sll(1)), (bw, LeanShiftOp::Id)],
            );
            let out_v = if self.vals[cond] != 0 { self.vals[t_w] } else { self.vals[e_w] };
            let out = self.alloc(out_v);
            self.b.push_row(
                0,
                vec![(bw, LeanShiftOp::Sar(63))],
                0,
                vec![(t_w, LeanShiftOp::Id), (e_w, LeanShiftOp::Id)],
                0,
                vec![(out, LeanShiftOp::Id), (e_w, LeanShiftOp::Id)],
            );
            out
        }
        fn add_to(&mut self, lo_slot: usize, hi_slot: usize, m_slot: usize) -> (usize, usize) {
            let lo2 = self.add(self.env[lo_slot], self.env[m_slot]);
            let carry = self.ltu(lo2, self.env[m_slot]);
            let hi2 = self.add(self.env[hi_slot], carry);
            (lo2, hi2)
        }
        fn add_leg(&mut self, i: usize) {
            let m_slot = 10 + 4 * i;
            let is_out = self.env[11 + 4 * i];
            let (d_lo, d_hi) = self.add_to(2, 3, m_slot);
            let (c_lo, c_hi) = self.add_to(0, 1, m_slot);
            let (oc0, oc1, od0, od1) = (self.env[0], self.env[1], self.env[2], self.env[3]);
            self.env[0] = self.mux_nz(is_out, oc0, c_lo);
            self.env[1] = self.mux_nz(is_out, oc1, c_hi);
            self.env[2] = self.mux_nz(is_out, d_lo, od0);
            self.env[3] = self.mux_nz(is_out, d_hi, od1);
        }
        fn close_run(&mut self, a_slot: usize) {
            let is_nat = self.eq_w(self.env[a_slot], self.env[7]);
            let (d_lo, d_hi) = self.add_to(2, 3, 8);
            let one = self.const_w(1);
            let zero = self.const_w(0);
            let (od0, od1, os) = (self.env[2], self.env[3], self.env[5]);
            self.env[2] = self.mux_nz(is_nat, d_lo, od0);
            self.env[3] = self.mux_nz(is_nat, d_hi, od1);
            self.env[5] = self.mux_nz(is_nat, one, os);
            let eq0 = self.eq_w(self.env[0], self.env[2]);
            let ok1 = self.bit_and(self.env[4], eq0);
            let eq1 = self.eq_w(self.env[1], self.env[3]);
            self.env[4] = self.bit_and(ok1, eq1);
            self.env[0] = zero;
            self.env[1] = zero;
            self.env[2] = zero;
            self.env[3] = zero;
        }
    }

    let mut kb = K4Builder::new(honest_env);
    let zero = kb.const_w(0);
    let one = kb.const_w(1);
    kb.env[0] = zero;
    kb.env[1] = zero;
    kb.env[2] = zero;
    kb.env[3] = zero;
    kb.env[4] = one;
    kb.env[5] = zero;
    for i in 0..3 {
        kb.add_leg(i);
        let same = kb.env[12 + 4 * i];
        let saved = kb.env;
        let eq_next = kb.eq_w(kb.env[9 + 4 * i], kb.env[13 + 4 * i]);
        let ok_cont = kb.bit_and(kb.env[4], eq_next);
        kb.close_run(9 + 4 * i);
        let lt_next = kb.ltu(kb.env[9 + 4 * i], kb.env[13 + 4 * i]);
        let ok_close = kb.bit_and(kb.env[4], lt_next);
        let closed = kb.env;
        kb.env[0] = kb.mux_nz(same, saved[0], closed[0]);
        kb.env[1] = kb.mux_nz(same, saved[1], closed[1]);
        kb.env[2] = kb.mux_nz(same, saved[2], closed[2]);
        kb.env[3] = kb.mux_nz(same, saved[3], closed[3]);
        kb.env[4] = kb.mux_nz(same, ok_cont, ok_close);
        kb.env[5] = kb.mux_nz(same, saved[5], closed[5]);
    }
    kb.add_leg(3);
    kb.close_run(21);
    let fee_z = kb.eq_zero(kb.env[8]);
    let seen_or = kb.bit_or(kb.env[5], fee_z);
    kb.env[4] = kb.bit_and(kb.env[4], seen_or);

    // Also bind each leg's asset_id into the 256-entry public asset-tier ShoutRead table!
    let mut shout_pairs = Vec::new();
    for i in 0..4 {
        let asset_word = 9 + 4 * i;
        let tier_word = kb.alloc(tier_table[kb.vals[asset_word] as usize]);
        shout_pairs.push((asset_word as u16, tier_word as u16));
    }

    let verdict_word = kb.env[4];
    assert_eq!(kb.vals[verdict_word], 1, "honest conservation verdict must be 1");
    kb.b.output_offset = verdict_word;
    kb.b.output_words = 1;

    let wprg = kb.b.encode();
    let (vk_payload, vk_digest) = encode_vk_payload(&wprg, &shout_pairs, &tier_table);
    let pub_words = vec![
        (7u16, honest_env[7]),
        (8u16, honest_env[8]),
        (verdict_word as u16, 1u64),
    ];
    (vk_payload, vk_digest, kb.vals, pub_words)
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
        svm.airdrop(&writer.pubkey(), 10_000_000_000).unwrap();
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
        pub_digest: Digest,
        tier: u8,
        proof: &[u8],
    ) -> (Address, u64, Vec<u64>) {
        let stage_pda = Address::find_program_address(&[STAGE_SEED, self.writer.pubkey().as_ref(), &salt], &PROGRAM).0;
        let mut init = vec![OP_INIT_STAGE];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&pub_digest);
        init.push(tier);
        init.extend_from_slice(&(proof.len() as u32).to_le_bytes());
        let (r_init, _) = self.send_with_cu(
            vec![self.signer(), ro(vk_pda), rw(stage_pda), ro(SYSTEM)],
            init,
            None,
        );
        let init_cu = r_init.unwrap().compute_units_consumed;

        let mut write_cus = Vec::new();
        // Grow stage PDA past `STAGE_PAYLOAD_OFF` (`30,888 B`) in `<= 10,240 B` steps before chunk 0.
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

    fn finalize_and_close(
        &mut self,
        stage_pda: Address,
        vk_digest: Digest,
        pub_digest: Digest,
    ) -> (Address, TransactionResult) {
        let attest_pda = Address::find_program_address(&[ATTEST_SEED, &vk_digest, &pub_digest], &PROGRAM).0;
        let res = self
            .send_with_cu(
                vec![self.signer(), rw(stage_pda), rw(attest_pda), ro(SYSTEM)],
                vec![OP_FINALIZE_AND_CLOSE],
                None,
            )
            .0;
        (attest_pda, res)
    }

    fn close_stage(&mut self, stage_pda: Address) -> TransactionResult {
        self.send_with_cu(vec![self.signer(), rw(stage_pda)], vec![OP_CLOSE_STAGE], None).0
    }
}

#[test]
fn host_prover_and_nostd_verifier_roundtrip_both_circuits() {
    for (name, (vk_payload, vk_digest, witness, pub_words)) in [
        ("zklean_word_shout_m10", build_zklean_word_shout_circuit()),
        ("conservation_k4_shout_m11", build_conservation_k4_with_shout()),
    ] {
        let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0xA1B2_C3D4);
        assert_eq!(proved.vk_digest, vk_digest);
        let vk_view = VkView::parse(&vk_payload).unwrap();

        let mut stage = vec![0u8; STAGE_PAYLOAD_OFF + proved.proof_bytes.len()];
        stage[0..8].copy_from_slice(STAGE_MAGIC);
        stage[STAGE_VK_DIGEST..STAGE_PUB_DIGEST].copy_from_slice(&proved.vk_digest);
        stage[STAGE_PUB_DIGEST..STAGE_TIER].copy_from_slice(&proved.pub_io_digest);
        stage[STAGE_TIER] = proved.security_tier;
        stage[STAGE_PHASE] = PHASE_FROZEN;
        stage[STAGE_PROOF_LEN..STAGE_WRITTEN]
            .copy_from_slice(&(proved.proof_bytes.len() as u32).to_le_bytes());
        stage[STAGE_PAYLOAD_OFF..].copy_from_slice(&proved.proof_bytes);

        let mut steps = 0usize;
        loop {
            steps += 1;
            let done = verify_crank_step(&HostKeccak256, &vk_view, &mut stage, DEFAULT_ROW_CHUNK)
                .unwrap_or_else(|e| panic!("{name} failed at crank {steps}: err={e}"));
            if done {
                break;
            }
            assert!(steps <= 24);
        }
        assert_eq!(stage[STAGE_PHASE], PHASE_VERIFIED);
        println!(
            "[host] {name}: words={}, rows={}, shout_reads={}, proof={} B ({:.1} KiB), host_substeps={steps}",
            vk_view.wprg.num_words,
            vk_view.wprg.num_and_rows,
            vk_view.shout.num_reads,
            proved.proof_bytes.len(),
            proved.proof_bytes.len() as f64 / 1024.0
        );
    }
}

#[test]
fn litesvm_sbfv3_e2e_zklean_word_and_shout_circuit_measured_cus() {
    let (vk_payload, vk_digest, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0x1111_2222);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    println!(
        "\n=== LiteSVM SBPFv3 Benchmark 1: zkLean Word + 16x ShoutRead (m=10, Everyday80 >=81b QROM / >=113b classical) ==="
    );
    println!(
        "VK payload: {} B (WPRG words={}, rows={}, terms={}, Shout reads={}, table={}) | Proof: {} B ({:.2} KiB)",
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
        "WprgVk upload: {} txs (init={} CU, write={}..{} CU, freeze={} CU)",
        vk_upload_cus.len() + 1,
        vk_upload_cus[0],
        vk_upload_cus[1..].iter().min().copied().unwrap_or(0),
        vk_upload_cus[1..].iter().max().copied().unwrap_or(0),
        vk_freeze_cu
    );

    let bal_before_stage = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (stage_pda, stage_init_cu, stage_write_cus) = h.upload_stage_raw(
        vk_pda,
        [2u8; 32],
        proved.pub_io_digest,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let stage_rent = h.svm.get_balance(&stage_pda).unwrap();
    let freeze_cu = h.freeze_stage(vk_pda, stage_pda).unwrap().compute_units_consumed;
    println!(
        "Stage upload: {} txs (init={} CU, {} write/grow txs {}..{} CU, freeze={} CU, temp rent={} lamports)",
        1 + stage_write_cus.len() + 1,
        stage_init_cu,
        stage_write_cus.len(),
        stage_write_cus.iter().min().copied().unwrap_or(0),
        stage_write_cus.iter().max().copied().unwrap_or(0),
        freeze_cu,
        stage_rent
    );

    // Run deterministic verify cranks (1 crank per major phase / tree batch, each <= 1.4M CU!).
    let mut crank_cus = Vec::new();
    let mut crank_labels = Vec::new();
    loop {
        let acc = h.svm.get_account(&stage_pda).unwrap();
        let phase = acc.data[STAGE_PHASE];
        let step = acc.data[STAGE_CRANK_STEP];
        let tree = acc.data[STAGE_TREE_CURSOR];
        if phase == PHASE_VERIFIED || step == STEP_DONE {
            break;
        }
        let (max_steps, label) = match step {
            STEP_OUTER => (1u8, "WprgOuter+ConstSum".to_string()),
            STEP_SHOUT_T => (2u8, "ShoutRead(16x256)+GKR".to_string()),
            STEP_SHOUT_GKR => (1u8, "ShoutReadGKR".to_string()),
            STEP_PUB_AND_INNER => (1u8, "PubIO+InnerSC+EqRho".to_string()),
            STEP_WPRG_WEIGHTS => (1u8, "WprgStepWeights(64rows)".to_string()),
            STEP_INNER_FINAL => (1u8, "InnerFinal(16xShout+PubIO+Blind)".to_string()),
            STEP_RING_SWITCH_0 => (1u8, "RingSwitch[0..32]".to_string()),
            STEP_RING_SWITCH_1 => (1u8, "RingSwitch[32..64]".to_string()),
            STEP_BF_SUMCHECK => (1u8, "BaseFoldSumcheck+Wfinal[0..32]".to_string()),
            STEP_BF_WFINAL => (1u8, "BaseFoldWfinal[32..64]+PoW+Dom".to_string()),
            STEP_TREE0_LEAVES => (2u8, "BaseFoldTree0(190q+Octopus)".to_string()),
            STEP_TREE0_MERKLE => (1u8, "BaseFoldTree0Merkle".to_string()),
            STEP_INNER_TREES => {
                if tree <= 2 {
                    (1u8, format!("BaseFoldInnerTree{tree}"))
                } else {
                    (4u8, format!("BaseFoldInnerTrees({tree}..end)+FinalPoly"))
                }
            }
            STEP_FINAL_CHECK => (1u8, "BaseFoldFinalPoly".to_string()),
            _ => unreachable!(),
        };
        let meta = h.crank(vk_pda, stage_pda, max_steps, DEFAULT_ROW_CHUNK as u16).unwrap();
        assert!(
            meta.compute_units_consumed <= 1_400_000,
            "crank {label} exceeded 1.4M CU: {}",
            meta.compute_units_consumed
        );
        println!("  OP_VERIFY_CRANK [{label}]: {} CU", meta.compute_units_consumed);
        crank_cus.push(meta.compute_units_consumed);
        crank_labels.push(label);
    }

    let (attest_pda, fin_res) = h.finalize_and_close(stage_pda, vk_digest, proved.pub_io_digest);
    let fin_cu = fin_res.unwrap().compute_units_consumed;
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin_cu;
    println!(
        "  OP_FINALIZE_AND_CLOSE: {} CU | TOTAL VERIFY = {} CU across {} verify txs (+1 finalize)",
        fin_cu,
        total_verify_cu,
        crank_cus.len()
    );

    // Verify permanent StatementAttestation PDA and 100% staging rent refund!
    assert!(h.svm.get_account(&stage_pda).is_none(), "stage PDA must be closed");
    let att = h.svm.get_account(&attest_pda).expect("attestation PDA must exist");
    assert_eq!(att.data.len(), ATTEST_BYTES);
    assert_eq!(&att.data[0..8], ATTEST_MAGIC);
    assert_eq!(&att.data[ATTEST_VK_DIGEST..ATTEST_PUB_DIGEST], &vk_digest);
    assert_eq!(&att.data[ATTEST_PUB_DIGEST..ATTEST_TIER], &proved.pub_io_digest);
    assert_eq!(att.data[ATTEST_TIER], TIER_EVERYDAY80);

    let attest_rent = h.svm.get_balance(&attest_pda).unwrap();
    let total_txs = (1 + stage_write_cus.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(
        bal_before_stage - bal_after,
        attest_rent + total_txs * 5_000,
        "100% of temporary staging rent ({stage_rent} lamports) must be refunded!"
    );
}

#[test]
fn litesvm_sbfv3_e2e_layerless_conservation_k4_with_shout_measured_cus() {
    let (vk_payload, vk_digest, witness, pub_words) = build_conservation_k4_with_shout();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0x3333_4444);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    println!(
        "\n=== LiteSVM SBPFv3 Benchmark 2: Lean K=4 Conservation Kernel + 4x ShoutRead (m=11, Everyday80) ==="
    );
    println!(
        "VK payload: {} B (WPRG words={}, rows={}, terms={}, Shout reads={}, table={}) | Proof: {} B ({:.2} KiB)",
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
    let (vk_pda, vk_upload_cus, vk_freeze_cu) = h.upload_vk([11u8; 32], &vk_payload);
    println!(
        "WprgVk upload: {} txs (freeze={} CU)",
        vk_upload_cus.len() + 1,
        vk_freeze_cu
    );

    let bal_before_stage = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (stage_pda, stage_init_cu, stage_write_cus) = h.upload_stage_raw(
        vk_pda,
        [12u8; 32],
        proved.pub_io_digest,
        proved.security_tier,
        &proved.proof_bytes,
    );
    let stage_rent = h.svm.get_balance(&stage_pda).unwrap();
    let freeze_cu = h.freeze_stage(vk_pda, stage_pda).unwrap().compute_units_consumed;
    println!(
        "Stage upload: {} txs (init={} CU, freeze={} CU, temp rent={} lamports)",
        1 + stage_write_cus.len() + 1,
        stage_init_cu,
        freeze_cu,
        stage_rent
    );

    let mut crank_cus = Vec::new();
    loop {
        let acc = h.svm.get_account(&stage_pda).unwrap();
        let phase = acc.data[STAGE_PHASE];
        let step = acc.data[STAGE_CRANK_STEP];
        let tree = acc.data[STAGE_TREE_CURSOR];
        let row_cur = u32::from_le_bytes(acc.data[STAGE_ROW_CURSOR..STAGE_PROOF_CURSOR].try_into().unwrap());
        if phase == PHASE_VERIFIED || step == STEP_DONE {
            break;
        }
        let (max_steps, row_chunk, label) = match step {
            STEP_OUTER => (1u8, 112u16, "WprgOuter+ConstSum".to_string()),
            STEP_SHOUT_T => (2u8, 112u16, "ShoutRead(4x256)+GKR".to_string()),
            STEP_SHOUT_GKR => (1u8, 112u16, "ShoutReadGKR".to_string()),
            STEP_PUB_AND_INNER => (1u8, 112u16, "PubIO+InnerSC+EqRho".to_string()),
            STEP_WPRG_WEIGHTS => (1u8, 112u16, format!("WprgWeights(row={row_cur}..)")),
            STEP_INNER_FINAL => (2u8, 112u16, "InnerFinal+RingSwitch[0..32]".to_string()),
            STEP_RING_SWITCH_0 => (1u8, 112u16, "RingSwitch[0..32]".to_string()),
            STEP_RING_SWITCH_1 => (1u8, 112u16, "RingSwitch[32..64]".to_string()),
            STEP_BF_SUMCHECK => (1u8, 112u16, "BaseFoldSumcheck+Wfinal[0..32]".to_string()),
            STEP_BF_WFINAL => (1u8, 112u16, "BaseFoldWfinal[32..64]+PoW+Dom".to_string()),
            STEP_TREE0_LEAVES => (2u8, 112u16, "BaseFoldTree0(190q+Octopus)".to_string()),
            STEP_TREE0_MERKLE => (1u8, 112u16, "BaseFoldTree0Merkle".to_string()),
            STEP_INNER_TREES => {
                if tree <= 2 {
                    (1u8, 112u16, format!("BaseFoldInnerTree{tree}"))
                } else {
                    (4u8, 112u16, format!("BaseFoldInnerTrees({tree}..end)+FinalPoly"))
                }
            }
            STEP_FINAL_CHECK => (1u8, 112u16, "BaseFoldFinalPoly".to_string()),
            _ => unreachable!(),
        };
        let meta = h.crank(vk_pda, stage_pda, max_steps, row_chunk).unwrap();
        assert!(meta.compute_units_consumed <= 1_400_000);
        println!("  OP_VERIFY_CRANK [{label}]: {} CU", meta.compute_units_consumed);
        crank_cus.push(meta.compute_units_consumed);
    }

    let (attest_pda, fin_res) = h.finalize_and_close(stage_pda, vk_digest, proved.pub_io_digest);
    let fin_cu = fin_res.unwrap().compute_units_consumed;
    let total_verify_cu: u64 = crank_cus.iter().sum::<u64>() + fin_cu;
    println!(
        "  OP_FINALIZE_AND_CLOSE: {} CU | TOTAL VERIFY = {} CU across {} verify txs (+1 finalize)",
        fin_cu,
        total_verify_cu,
        crank_cus.len()
    );

    assert!(h.svm.get_account(&stage_pda).is_none());
    let att = h.svm.get_account(&attest_pda).unwrap();
    assert_eq!(&att.data[0..8], ATTEST_MAGIC);
    assert_eq!(&att.data[ATTEST_VK_DIGEST..ATTEST_PUB_DIGEST], &vk_digest);
    assert_eq!(&att.data[ATTEST_PUB_DIGEST..ATTEST_TIER], &proved.pub_io_digest);
    assert_eq!(att.data[ATTEST_TIER], TIER_EVERYDAY80);

    let attest_rent = h.svm.get_balance(&attest_pda).unwrap();
    let total_txs = (1 + stage_write_cus.len() + 1 + crank_cus.len() + 1) as u64;
    let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    assert_eq!(
        bal_before_stage - bal_after,
        attest_rent + total_txs * 5_000,
        "100% of temporary staging rent ({stage_rent} lamports) must be refunded!"
    );
}

#[test]
fn litesvm_sbfv3_rejects_tampered_proof_merkle_pow_public_io_and_refunds_on_abort() {
    let (vk_payload, vk_digest, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0x5555_6666);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    let rv = vk_view.wprg.row_vars();
    let wv = vk_view.wprg.word_vars();

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([21u8; 32], &vk_payload);

    // 1. Wrong public statement digest rejected at OP_FREEZE_STAGE with ERR_PUBLIC_IO_MISMATCH,
    //    and OP_CLOSE_STAGE refunds 100% of temporary rent!
    let mut wrong_pub = proved.pub_io_digest;
    wrong_pub[0] ^= 1;
    let bal0 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    let (st1, _, w1) = h.upload_stage_raw(vk_pda, [31u8; 32], wrong_pub, TIER_EVERYDAY80, &proved.proof_bytes);
    // Premature crank on WRITING stage fails with ERR_NOT_FROZEN.
    custom(h.crank(vk_pda, st1, 1, 256).unwrap_err(), ERR_NOT_FROZEN);
    // Freeze with wrong public statement fails with ERR_PUBLIC_IO_MISMATCH.
    custom(h.freeze_stage(vk_pda, st1).unwrap_err(), ERR_PUBLIC_IO_MISMATCH);
    // Premature finalize fails with ERR_NOT_VERIFIED.
    custom(h.finalize_and_close(st1, vk_digest, wrong_pub).1.unwrap_err(), ERR_NOT_VERIFIED);
    h.close_stage(st1).unwrap();
    assert!(h.svm.get_account(&st1).is_none());
    let bal1 = h.svm.get_balance(&h.writer.pubkey()).unwrap();
    // Total txs sent since bal0: 1 init + w1.len() writes + 3 failed (still charged 5000 lamports each) + 1 close.
    let expected_fees = (1 + w1.len() + 3 + 1) as u64 * 5_000;
    assert_eq!(bal0 - bal1, expected_fees, "100% of aborted stage rent must be refunded");

    // Compute exact byte offsets inside `proved.proof_bytes` for targeted cryptographic tamper tests!
    let pub_io_len = 2 + 10 * pub_words.len();
    let outer_off = PROOF_HEADER_BYTES + pub_io_len;
    let outer_bytes = (6 + rv + 1) * 72 + 72; // outer rounds + 3 finals
    let shout_off = outer_off + outer_bytes;
    // ShoutRead: v_read (24) + log_t*48 + ek_val (24) + GKR layers (4+5+6=15 deg3 rounds*72 + 3*48)
    let shout_bytes = 24 + 8 * 48 + 24 + (4 + 5 + 6) * 72 + 3 * 48;
    let inner_off = shout_off + shout_bytes;
    let inner_bytes = (6 + wv + 1) * 48 + 24;
    let rs_off = inner_off + inner_bytes;
    let bf_off = rs_off + 64 * 24;
    // m=10: mask_claim (24) + 7 bf rounds (7*48) + 3 inner roots (3*32) + 8 final_coeffs (8*24)
    let pow_off = bf_off + 24 + 7 * 48 + 3 * 32 + 8 * 24;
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
        let salt = [40 + case_idx as u8; 32];
        let (st, _, _) = h.upload_stage_raw(vk_pda, salt, proved.pub_io_digest, TIER_EVERYDAY80, &bad);
        h.freeze_stage(vk_pda, st).unwrap();

        let mut caught = None;
        for _ in 0..22 {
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
        // Clean up and verify 100% rent refund works after rejection!
        h.close_stage(st).unwrap();
        assert!(h.svm.get_account(&st).is_none());
        println!("  [tamper PASS] {name} deterministically rejected with Custom({expect_err})");
    }
}
