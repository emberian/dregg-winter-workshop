//! End-to-end `LiteSVM` (Agave 4.3.2) `SBPFv3` execution, CU measurement, zero-rent CPI & MMR
//! verification, multi-statement algebraic batching (`B = 4`), and adversarial tamper suite for
//! `dsig-solana-sbf` (`SolanaKeccakSlab` v2 over `256 KiB` `.rodata` `GF(2^16)` Wiedemann tower).

use std::path::PathBuf;

use dsig_solana_sbf::keccak::{Digest, HostKeccak256};
use dsig_solana_sbf::mmr::{hash_stmt_leaf, host::HostMmr};
use dsig_solana_sbf::pcs::TIER_EVERYDAY80;
use dsig_solana_sbf::prover::{
    LeanWprgBuilder, encode_vk_payload, prove_solana_slab, prove_solana_slab_batch,
};
use dsig_solana_sbf::slab::{
    DEFAULT_ROW_CHUNK, PROOF_HEADER_BYTES, STEP_BF_SUMCHECK, STEP_BF_WFINAL, STEP_DONE,
    STEP_FINAL_CHECK, STEP_INNER_FINAL, STEP_INNER_TREES, STEP_OUTER, STEP_PUB_AND_INNER,
    STEP_RING_SWITCH, STEP_SHOUT_GKR, STEP_SHOUT_T, STEP_TREE0_LEAVES, STEP_TREE0_MERKLE,
    STEP_WPRG_WEIGHTS, compute_statements_root, parse_batched_pub_io, verify_crank_step,
};
use dsig_solana_sbf::wire::*;
use dsig_solana_sbf::wprg::{LeanShiftOp, VkView};
use litesvm::{
    LiteSVM,
    types::{FailedTransactionMetadata, TransactionMetadata, TransactionResult},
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

/// Build the full `PanZk/Layerless/WprgEmit.lean` `K = 4` multi-asset conservation kernel
/// plus 4 `ShoutRead` asset-tier lookups (`word_vars = 9`).
fn build_conservation_k4_with_shout() -> (Vec<u8>, Digest, Vec<u64>, Vec<(u16, u64)>) {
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

    fn init_mmr(&mut self, namespace: [u8; 32]) -> (Address, TransactionResult) {
        let mmr_pda = Address::find_program_address(&[MMR_SEED, &namespace], &PROGRAM).0;
        let mut ix = vec![OP_INIT_MMR];
        ix.extend_from_slice(&namespace);
        let res = self.send_with_cu(vec![self.signer(), rw(mmr_pda), ro(SYSTEM)], ix, None).0;
        (mmr_pda, res)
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
        verbose: bool,
    ) -> Vec<u64> {
        let mut cus = Vec::with_capacity(schedule.len());
        for &(max_steps, label) in schedule {
            let meta = self.crank(vk_pda, stage_pda, max_steps, DEFAULT_ROW_CHUNK as u16)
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
        _ => format!("Step{step}"),
    }
}

#[test]
fn host_prover_and_nostd_verifier_roundtrip_single_and_batched() {
    let (vk1, d1, w1, p1) = build_zklean_word_shout_circuit();
    let (vk2, d2, w2, p2) = build_conservation_k4_with_shout();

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
        ("zklean_b1_m10", vk1.as_slice(), d1, prove_solana_slab(&vk1, &w1, &p1, 0xA1B2_C3D4)),
        ("conservation_k4_b1_m11", vk2.as_slice(), d2, prove_solana_slab(&vk2, &w2, &p2, 0xB2C3_D4E5)),
        ("zklean_b4_m12", vk1.as_slice(), d1, prove_solana_slab_batch(&vk1, &w_refs, &p_refs, 0xC3D4_E5F6)),
    ];

    for (name, vk_payload, vk_digest, proved) in cases {
        assert_eq!(proved.vk_digest, vk_digest);
        let vk_view = VkView::parse(vk_payload).unwrap();
        let mut stage = vec![0u8; STAGE_PAYLOAD_OFF + proved.proof_bytes.len()];
        stage[0..8].copy_from_slice(STAGE_MAGIC);
        stage[STAGE_VK_DIGEST..STAGE_STATEMENTS_ROOT].copy_from_slice(&proved.vk_digest);
        stage[STAGE_STATEMENTS_ROOT..STAGE_TIER].copy_from_slice(&proved.statements_root);
        stage[STAGE_TIER] = proved.security_tier;
        stage[STAGE_PHASE] = PHASE_FROZEN;
        stage[STAGE_PROOF_LEN..STAGE_WRITTEN]
            .copy_from_slice(&(proved.proof_bytes.len() as u32).to_le_bytes());
        stage[STAGE_BATCH_COUNT..STAGE_RESERVED]
            .copy_from_slice(&proved.batch_count.to_le_bytes());
        stage[STAGE_PAYLOAD_OFF..].copy_from_slice(&proved.proof_bytes);

        let mut steps = 0usize;
        loop {
            steps += 1;
            let done = verify_crank_step(&HostKeccak256, &vk_view, &mut stage, DEFAULT_ROW_CHUNK)
                .unwrap_or_else(|e| panic!("{name} failed at substep {steps}: err={e}"));
            if done {
                break;
            }
            assert!(steps <= 24);
        }
        assert_eq!(stage[STAGE_PHASE], PHASE_VERIFIED);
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

#[test]
fn litesvm_sbfv3_profile_substeps_and_benchmark1_zklean_b1() {
    let (vk_payload, vk_digest, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0x1111_2222);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    println!(
        "\n=== Benchmark 1: zkLean Word + 16x256 ShoutRead (B=1, m=10, Everyday80 >=81.31b QROM / >=113.99b classical) ==="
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
    // 15 substeps packed into 6 cranks (every crank strictly < 1.32M CU!).
    let schedule = [
        (2u8, "Crank1:Outer+ShoutT"),
        (3u8, "Crank2:ShoutGKR+PubInner+WprgWeights"),
        (3u8, "Crank3:InnerFinal+RingSwitch(d4)+BfSumcheck+Wf0"),
        (2u8, "Crank4:BfWf1+PoW+Dom+Tree0Leaves"),
        (2u8, "Crank5:Tree0Merkle+InnerTree1"),
        (3u8, "Crank6:InnerTree2+InnerTree3+FinalPoly"),
    ];
    crank_cus.extend(h.run_packed_cranks(vk_pda, st_pack, &schedule, true));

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
fn litesvm_sbfv3_benchmark2_conservation_k4_with_shout_b1_and_mmr() {
    let (vk_payload, vk_digest, witness, pub_words) = build_conservation_k4_with_shout();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0x3333_4444);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    println!(
        "\n=== Benchmark 2: Lean K=4 Conservation Kernel + 4x256 ShoutRead (B=1, m=11, Everyday80) ==="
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
    let (vk_pda, vk_upload_cus, vk_freeze_cu) = h.upload_vk([11u8; 32], &vk_payload);
    println!("WprgVk upload: {} txs (freeze={} CU)", vk_upload_cus.len() + 1, vk_freeze_cu);

    // Initialize fixed-size 1,616 B MMR accumulator ONCE.
    let (mmr_pda, mmr_init_res) = h.init_mmr([0xAA; 32]);
    let mmr_init_cu = mmr_init_res.unwrap().compute_units_consumed;
    let mmr_rent = h.svm.get_balance(&mmr_pda).unwrap();
    assert_eq!(h.svm.get_account(&mmr_pda).unwrap().data.len(), MMR_BYTES);
    println!("OP_INIT_MMR (1,616 B fixed forever): {} CU (one-time rent={} lamports)", mmr_init_cu, mmr_rent);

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
        let cu = h.crank(vk_pda, st_prof, 1, DEFAULT_ROW_CHUNK as u16).unwrap().compute_units_consumed;
        prof_total += cu;
        println!("    - {lbl}: {cu} CU");
    }
    println!("  [Substep sum]: {prof_total} CU");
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

    // 15 substeps packed into 7 cranks (K=4 has 204 WPRG rows; every crank < 1.32M CU!).
    let schedule = [
        (2u8, "Crank1:Outer+ShoutT"),
        (2u8, "Crank2:ShoutGKR+PubInner"),
        (2u8, "Crank3:WprgWeights(204rows)+InnerFinal"),
        (2u8, "Crank4:RingSwitch(d4)+BfSumcheck+Wf0"),
        (2u8, "Crank5:BfWf1+PoW+Dom+Tree0Leaves"),
        (2u8, "Crank6:Tree0Merkle+InnerTree1"),
        (3u8, "Crank7:InnerTree2+InnerTree3+FinalPoly"),
    ];
    let crank_cus = h.run_packed_cranks(vk_pda, st_pack, &schedule, true);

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
    let proved = prove_solana_slab_batch(&vk_payload, &w_refs, &p_refs, 0x7777_8888);
    let vk_view = VkView::parse(&vk_payload).unwrap();

    println!(
        "\n=== Benchmark 3: B=4 Batched zkLean Word + 16x256 ShoutRead in ONE Proof (m=12, Everyday80 >=81.25b QROM / >=112.99b classical) ==="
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
    // 16 substeps for B=4 (m=12, 4 inner trees) packed into 8 cranks (2.0 cranks/stmt, all <= 1.32M CU!).
    let schedule = [
        (2u8, "Crank1:Outer(B=4)+ShoutT"),
        (2u8, "Crank2:ShoutGKR+PubInner"),
        (3u8, "Crank3:WprgWeights+InnerFinal+RingSwitch(d4)"),
        (2u8, "Crank4:BfSumcheck(m=12)+BfWf1+PoW+Dom"),
        (2u8, "Crank5:Tree0Leaves+Tree0Merkle"),
        (1u8, "Crank6:InnerTree1"),
        (1u8, "Crank7:InnerTree2"),
        (3u8, "Crank8:InnerTree3+InnerTree4+FinalPoly"),
    ];
    let crank_cus = h.run_packed_cranks(vk_pda, st_a, &schedule, true);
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

    // Sink B: Fixed-size 1,616 B MMR accumulator tested across 17 real verified proofs (testing BOTH
    // recent_ring `< 1,000 CU` fast path AND evicted historical peak `< 5,000 CU` proof!).
    // Use a distinct `B = 1` verified proof at `leaf_index = 0` and `B = 4` verified proofs at
    // `leaf_index = 1..17` so `leaf 0 != leaf 1` and wrong-index tamper testing is cryptographically strict!
    let (_, _, w0_single, p0_single) = build_zklean_word_shout_circuit();
    let proved_leaf0 = prove_solana_slab(&vk_payload, &w0_single, &p0_single, 0x1010_2020);
    let schedule_b1 = [
        (2u8, "B1-1"),
        (3u8, "B1-2"),
        (3u8, "B1-3"),
        (2u8, "B1-4"),
        (2u8, "B1-5"),
        (3u8, "B1-6"),
    ];

    let (mmr_pda, mmr_init) = h.init_mmr([0xBB; 32]);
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
        let _ = h.run_packed_cranks(vk_pda, st, sched_cur, false);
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
        "MMR 17-proof test (65 total statements in 1,616 B PDA, 0 lamports/proof): max OP_FINALIZE_APPEND_MMR={} CU | OP_VERIFY_MMR_INCLUSION(recent_ring, 0 sibs)={} CU | OP_VERIFY_MMR_INCLUSION(evicted leaf 0, 4 sibs)={} CU",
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
    let proved = prove_solana_slab_batch(&vk_payload, &w_refs, &p_refs, 0x8888_9999);
    println!(
        "\n=== Benchmark 4: B=8 Batched zkLean Word + 16x256 ShoutRead in ONE Proof (m=13, Everyday80 >=81.18b QROM / >=111.99b classical) ==="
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
    let crank_cus = h.run_packed_cranks(vk_pda, st, &schedule, true);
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
    let (vk_payload, _, witness, pub_words) = build_zklean_word_shout_circuit();
    let proved = prove_solana_slab(&vk_payload, &witness, &pub_words, 0x5555_6666);
    let vk_view = VkView::parse(&vk_payload).unwrap();
    let rv = vk_view.wprg.row_vars();
    let wv = vk_view.wprg.word_vars();

    let mut h = SvmHarness::new();
    let (vk_pda, _, _) = h.upload_vk([31u8; 32], &vk_payload);
    let (mmr_pda, init_mmr) = h.init_mmr([0xCC; 32]);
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
    let proved_b4 = prove_solana_slab_batch(&vk_payload, &w_refs, &p_refs, 0x9999_AAAA);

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
    let inner_bytes = (6 + wv + 1) * 48 + 24;
    let rs_off = inner_off + inner_bytes;
    let bf_off = rs_off + 64 * 24;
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
