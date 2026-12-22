// SPDX-License-Identifier: AGPL-3.0-or-later
//! On-Chain Solana `SBPFv3` (`dsig_solana_sbf.so` in `LiteSVM`) Verification & CU Benchmark for
//! Single-Source Lean `sbpf_lifted_token_settlement.wprog` (`PanZk.Zkvm.SbpfZkExec`).
//!
//! Measures exact on-chain `SBPFv3` compute units (`CU`), transaction packet counts, proof wire
//! sizes, and 100% stage-rent refund across:
//! - `SolanaSecurityTier::Everyday80` (`GF(2^192)` Wiedemann tower, `B = 1` & `B = 4` batched),
//! - `SolanaSecurityTier::Standard128` (`GF(2^320)` Wiedemann tower, 48B double-Keccak, `B = 1`),
//! - `SolanaSecurityTier::EvmJohnson128` (`Common128`'s round-by-round `2^-128` at rate `1/16`) and the
//!   settlement tiers `SettleCommon128` (`B = 1` & `B = 4`) and `SettleEveryday80` (rate `1/64`),
//! plus on-chain `SBPFv3` refusal of a 1-bit mutated proof byte.

use std::path::PathBuf;
use std::time::Instant;

use dsig_solana_sbf::keccak::Digest;
use dsig_solana_sbf::pcs::{
    SolanaSecurityTier, TIER_EVERYDAY80, TIER_EVM_JOHNSON128, TIER_SETTLE_COMMON128, TIER_SETTLE_EVERYDAY80,
    TIER_STANDARD128,
};
use dsig_solana_sbf::prover::{
    encode_vk_payload, prove_solana_slab_batch_with_tier, prove_solana_slab_with_tier,
};
use dsig_solana_sbf::slab::{
    DEFAULT_ROW_CHUNK, STEP_BF_SUMCHECK, STEP_BF_WFINAL, STEP_DONE, STEP_FINAL_CHECK,
    STEP_INNER_EQ, STEP_INNER_FINAL, STEP_INNER_TREES, STEP_OUTER, STEP_OUTER_CONST,
    STEP_OUTER_EQ, STEP_PUB_AND_INNER, STEP_RING_SWITCH, STEP_SHOUT_GKR, STEP_SHOUT_T,
    STEP_TREE0_LEAVES, STEP_TREE0_MERKLE, STEP_WEIGHT_FOLD, STEP_WPRG_WEIGHTS,
};
use dsig_solana_sbf::wire::*;
use dsig_solana_sbf::wprg::WprgView;
use litesvm::{LiteSVM, types::TransactionResult};
use sha2::{Digest as _, Sha256};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::{
    VersionedMessage,
    v1::{self as msg_v1, TransactionConfig as V1TransactionConfig},
};
use solana_signer::Signer;
use solana_transaction::versioned::VersionedTransaction;

const PROGRAM: Address = Address::new_from_array([97; 32]);
const SYSTEM: Address = Address::new_from_array([0; 32]);

const SBPF_LIFTED_SETTLEMENT_WPROG: &[u8] = include_bytes!(
    "../../../../panzk/crates/panzk-zkvm/artifacts/sbpf/sbpf_lifted_token_settlement.wprog"
);

fn rw(key: Address) -> AccountMeta {
    AccountMeta::new(key, false)
}

fn ro(key: Address) -> AccountMeta {
    AccountMeta::new_readonly(key, false)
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
        other => format!("Step{other}"),
    }
}

/// Causally solve a `SemReg`-compiled `WPRG` v1 circuit given `[wEn, wArg0, wArg1, wFuelIn]` and
/// `carries[0..12]` (`wCarry i = 7 + i`).
fn solve_lifted_settlement_wprg(
    wprg: &WprgView<'_>,
    header4: &[u64; 4],
    carries12: &[u64; 12],
) -> Option<Vec<u64>> {
    let mut w = vec![0u64; wprg.num_words];
    let mut known = vec![false; wprg.num_words];
    for (i, &v) in header4.iter().enumerate() {
        w[i] = v;
        known[i] = true;
    }
    for (i, &v) in carries12.iter().enumerate() {
        w[7 + i] = v;
        known[7 + i] = true;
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
    (known.iter().all(|&k| k) && wprg.eval_check(&w)).then_some(w)
}

fn build_settlement_instance(idx: u64) -> ([u64; 4], [u64; 12], u64, u64) {
    let gross = 50_000 + idx * 2_500;
    let fee = gross / 100; // 100 bps = 1% Token-2022 fee
    let net = gross - fee;
    let src_pre = 1_000_000 + idx * 10_000;
    let src_post = src_pre - gross;
    let dst_pre = 200_000 + idx * 1_000;
    let dst_post = dst_pre + net;
    let vault_pre = 15_000 + idx * 100;
    let vault_post = vault_pre + fee;
    let fold_lo = src_pre ^ (src_post << 1) ^ (dst_pre << 2) ^ (dst_post << 3);
    let fold_hi = vault_pre ^ (vault_post << 1) ^ (gross << 2) ^ (fee << 3);
    let header4 = [u64::MAX, fold_lo, fold_hi, 10];
    let carries12 = [
        src_pre,
        src_post,
        dst_pre,
        dst_post,
        vault_pre,
        vault_post,
        gross,
        net,
        fee,
        10_000,
        net - 1,
        1,
    ];
    (header4, carries12, fold_lo, fold_hi)
}

struct MiniSvm {
    svm: LiteSVM,
    writer: Keypair,
}

impl MiniSvm {
    fn new() -> Self {
        let mut svm = LiteSVM::new();
        let path = std::env::var_os("DSIG_SOLANA_SBF_SO")
            .map(PathBuf::from)
            .unwrap_or_else(|| {
                PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("target/deploy/dsig_solana_sbf.so")
            });
        let bytes = std::fs::read(&path)
            .unwrap_or_else(|e| panic!("failed to read {}: {e}", path.display()));
        let digest = format!("{:x}", Sha256::digest(&bytes));
        println!("# Loaded SBPFv3 verifier {} ({} B, sha256={digest})", path.display(), bytes.len());
        svm.add_program(PROGRAM, &bytes).expect("load dsig_solana_sbf.so");
        let writer = Keypair::new_from_array([41; 32]);
        svm.airdrop(&writer.pubkey(), 100_000_000_000).unwrap();
        Self { svm, writer }
    }

    fn signer(&self) -> AccountMeta {
        AccountMeta::new(self.writer.pubkey(), true)
    }

    fn send(&mut self, accounts: Vec<AccountMeta>, data: Vec<u8>, cu_limit: u32) -> TransactionResult {
        self.svm.expire_blockhash();
        let ix = Instruction { program_id: PROGRAM, accounts, data };
        let cfg = V1TransactionConfig::empty()
            .with_compute_unit_limit(cu_limit)
            .with_loaded_accounts_data_size_limit(64 * 1024 * 1024);
        let msg = msg_v1::Message::try_compile_with_config(
            &self.writer.pubkey(),
            &[ix],
            self.svm.latest_blockhash(),
            cfg,
        )
        .expect("v1 message");
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(msg), &[&self.writer]).unwrap();
        self.svm.send_transaction(tx)
    }

    fn upload_vk(&mut self, salt: [u8; 32], vk_payload: &[u8]) -> (Address, u64) {
        let vk_pda =
            Address::find_program_address(&[VK_SEED, self.writer.pubkey().as_ref(), &salt], &PROGRAM).0;
        let mut init = vec![OP_INIT_VK];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&(vk_payload.len() as u32).to_le_bytes());
        self.send(vec![self.signer(), rw(vk_pda), ro(SYSTEM)], init, 200_000).unwrap();
        for (i, chunk) in vk_payload.chunks(MAX_CHUNK_V1).enumerate() {
            let mut ix = vec![OP_WRITE_VK];
            ix.extend_from_slice(&((i * MAX_CHUNK_V1) as u32).to_le_bytes());
            ix.extend_from_slice(chunk);
            self.send(vec![self.signer(), rw(vk_pda)], ix, 200_000).unwrap();
        }
        let freeze_cu = self
            .send(vec![self.signer(), rw(vk_pda)], vec![OP_FREEZE_VK], 400_000)
            .unwrap()
            .compute_units_consumed;
        (vk_pda, freeze_cu)
    }

    fn upload_and_freeze_stage(
        &mut self,
        vk_pda: Address,
        salt: [u8; 32],
        statements_root: Digest,
        batch_count: u16,
        tier: u8,
        proof: &[u8],
    ) -> (Address, usize, u64, u64) {
        let stage_pda =
            Address::find_program_address(&[STAGE_SEED, self.writer.pubkey().as_ref(), &salt], &PROGRAM).0;
        let mut init = vec![OP_INIT_STAGE];
        init.extend_from_slice(&salt);
        init.extend_from_slice(&statements_root);
        init.extend_from_slice(&batch_count.to_le_bytes());
        init.push(tier);
        init.extend_from_slice(&(proof.len() as u32).to_le_bytes());
        let mut upload_cu = self
            .send(vec![self.signer(), ro(vk_pda), rw(stage_pda), ro(SYSTEM)], init, 200_000)
            .unwrap()
            .compute_units_consumed;
        let mut upload_txs = 1usize;

        let payload_off = stage_payload_off_for_tier(tier).unwrap();
        while self.svm.get_account(&stage_pda).unwrap().data.len() < payload_off + MAX_CHUNK_V1 {
            let mut grow = vec![OP_WRITE_STAGE];
            grow.extend_from_slice(&u32::MAX.to_le_bytes());
            upload_cu += self
                .send(vec![self.signer(), rw(stage_pda)], grow, 200_000)
                .unwrap()
                .compute_units_consumed;
            upload_txs += 1;
        }
        for (i, chunk) in proof.chunks(MAX_CHUNK_V1).enumerate() {
            let mut ix = vec![OP_WRITE_STAGE];
            ix.extend_from_slice(&((i * MAX_CHUNK_V1) as u32).to_le_bytes());
            ix.extend_from_slice(chunk);
            upload_cu += self
                .send(vec![self.signer(), rw(stage_pda)], ix, 200_000)
                .unwrap()
                .compute_units_consumed;
            upload_txs += 1;
        }
        let freeze_cu = self
            .send(vec![self.signer(), ro(vk_pda), rw(stage_pda)], vec![OP_FREEZE_STAGE], 200_000)
            .unwrap()
            .compute_units_consumed;
        (stage_pda, upload_txs, upload_cu, freeze_cu)
    }
}

fn greedy_pack_cranks(substep_cus: &[u64], ceiling: u64) -> Vec<u8> {
    let mut out = Vec::new();
    let mut acc = 0u64;
    let mut count = 0u8;
    for &cu in substep_cus {
        if count > 0 && acc + cu > ceiling {
            out.push(count);
            acc = cu;
            count = 1;
        } else {
            acc += cu;
            count += 1;
        }
    }
    if count > 0 {
        out.push(count);
    }
    out
}

#[test]
fn litesvm_sbfv3_sbpf_lifted_settlement_cu_benchmark() {
    let wprg = WprgView::parse(SBPF_LIFTED_SETTLEMENT_WPROG).expect("parse sbpf_lifted_token_settlement.wprog");
    assert_eq!(
        (wprg.num_words, wprg.output_offset, wprg.num_and_rows),
        (104, 103, 89)
    );
    let status_word = (wprg.output_offset - 2) as u16;
    let (vk_payload, vk_digest) = encode_vk_payload(SBPF_LIFTED_SETTLEMENT_WPROG, &[], &[]);

    let mut h = MiniSvm::new();
    let (vk_pda, vk_freeze_cu) = h.upload_vk([0x51; 32], &vk_payload);
    println!(
        "# WprgVk frozen: payload={} B, words={}, andRows={}, freeze_cu={vk_freeze_cu} CU",
        vk_payload.len(),
        wprg.num_words,
        wprg.num_and_rows
    );
    println!(
        "| Profile | Batch B | Host Prove (ms) | Proof Size (B) | Substep Verify Sum (CU) | Packed Cranks (<1.35M CU/tx) | Packed Verify+Finalize (CU) | Peak Crank (CU) |"
    );
    println!("|---|---:|---:|---:|---:|---:|---:|---:|");

    // Measure Everyday80 (B = 1 & B = 4 batched), Standard128 (B = 1), Common128 at rate 1/16
    // (EvmJohnson128) and the settlement tiers at rate 1/64:
    for (label, tier, tier_u8, batch_b, seed_base) in [
        ("Everyday80", SolanaSecurityTier::Everyday80, TIER_EVERYDAY80, 1usize, 0x10u8),
        ("Everyday80 (Batched B=4)", SolanaSecurityTier::Everyday80, TIER_EVERYDAY80, 4usize, 0x30u8),
        ("Standard128", SolanaSecurityTier::Standard128, TIER_STANDARD128, 1usize, 0x50u8),
        ("EvmJohnson128 (Common128, 1/16)", SolanaSecurityTier::EvmJohnson128, TIER_EVM_JOHNSON128, 1usize, 0x60u8),
        ("SettleCommon128 (1/64)", SolanaSecurityTier::SettleCommon128, TIER_SETTLE_COMMON128, 1usize, 0x70u8),
        ("SettleCommon128 (1/64, Batched B=4)", SolanaSecurityTier::SettleCommon128, TIER_SETTLE_COMMON128, 4usize, 0x90u8),
        ("SettleEveryday80 (1/64)", SolanaSecurityTier::SettleEveryday80, TIER_SETTLE_EVERYDAY80, 1usize, 0xB0u8),
    ] {
        let mut witnesses = Vec::with_capacity(batch_b);
        let mut pub_vecs = Vec::with_capacity(batch_b);
        for b_idx in 0..batch_b {
            let (hdr, carries, lo, hi) = build_settlement_instance(b_idx as u64);
            let wit = solve_lifted_settlement_wprg(&wprg, &hdr, &carries).expect("solve witness");
            assert_eq!(wit[status_word as usize], 0);
            witnesses.push(wit);
            pub_vecs.push(vec![(0u16, u64::MAX), (1u16, lo), (2u16, hi), (status_word, 0u64)]);
        }

        let tp0 = Instant::now();
        let proved = if batch_b == 1 {
            prove_solana_slab_with_tier(&vk_payload, &witnesses[0], &pub_vecs[0], tier, &[seed_base; 32])
        } else {
            let wit_refs: Vec<&[u64]> = witnesses.iter().map(Vec::as_slice).collect();
            let pub_refs: Vec<&[(u16, u64)]> = pub_vecs.iter().map(Vec::as_slice).collect();
            prove_solana_slab_batch_with_tier(&vk_payload, &wit_refs, &pub_refs, tier, &[seed_base; 32])
        };
        let host_prove_ms = tp0.elapsed().as_secs_f64() * 1e3;
        assert_eq!(proved.vk_digest, vk_digest);

        // Pass 1: 1-substep profiling on stage A:
        let (st_prof, _up_txs, _up_cu, freeze_cu) = h.upload_and_freeze_stage(
            vk_pda,
            [seed_base + 1; 32],
            proved.statements_root,
            batch_b as u16,
            tier_u8,
            &proved.proof_bytes,
        );
        let row_chunk: u16 = if tier_u8 == TIER_STANDARD128 { 16 } else { DEFAULT_ROW_CHUNK as u16 };
        let mut substep_cus = Vec::new();
        let mut substep_names = Vec::new();
        loop {
            let acc = h.svm.get_account(&st_prof).unwrap();
            if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
                break;
            }
            let lbl = step_name(acc.data[STAGE_CRANK_STEP], acc.data[STAGE_TREE_CURSOR]);
            let mut ix = vec![OP_VERIFY_CRANK, 1];
            ix.extend_from_slice(&row_chunk.to_le_bytes());
            let cu = h
                .send(vec![ro(vk_pda), rw(st_prof)], ix, 1_400_000)
                .unwrap()
                .compute_units_consumed;
            substep_names.push((lbl, cu));
            substep_cus.push(cu);
        }
        let substep_sum: u64 = substep_cus.iter().sum();
        h.send(vec![h.signer(), rw(st_prof)], vec![OP_FINALIZE_EPHEMERAL_CLOSE], 200_000)
            .unwrap();

        // Pass 2: Packed < 1.35M CU/tx schedule + OP_FINALIZE_EPHEMERAL_CLOSE (100% rent refund!):
        let bal_before = h.svm.get_balance(&h.writer.pubkey()).unwrap();
        let (st_pack, up_txs2, _up_cu2, freeze_cu2) = h.upload_and_freeze_stage(
            vk_pda,
            [seed_base + 2; 32],
            proved.statements_root,
            batch_b as u16,
            tier_u8,
            &proved.proof_bytes,
        );
        let packed_plan = greedy_pack_cranks(&substep_cus, 1_330_000);
        let mut packed_crank_cu = 0u64;
        let mut peak_crank_cu = 0u64;
        for &steps in &packed_plan {
            let mut ix = vec![OP_VERIFY_CRANK, steps];
            ix.extend_from_slice(&row_chunk.to_le_bytes());
            let cu = h
                .send(vec![ro(vk_pda), rw(st_pack)], ix, 1_400_000)
                .unwrap()
                .compute_units_consumed;
            assert!(cu <= 1_400_000);
            packed_crank_cu += cu;
            peak_crank_cu = peak_crank_cu.max(cu);
        }
        let fin_meta = h
            .send(vec![h.signer(), rw(st_pack)], vec![OP_FINALIZE_EPHEMERAL_CLOSE], 200_000)
            .unwrap();
        assert_eq!(&fin_meta.return_data.data[0..8], b"PQVERF02");
        assert!(h.svm.get_account(&st_pack).is_none(), "100% ephemeral stage rent refunded");
        let total_txs_sent = (up_txs2 + 1 + packed_plan.len() + 1) as u64;
        let bal_after = h.svm.get_balance(&h.writer.pubkey()).unwrap();
        assert_eq!(bal_before - bal_after, total_txs_sent * 5_000, "zero locked rent lamports!");

        let total_verify_and_fin = freeze_cu2 + packed_crank_cu + fin_meta.compute_units_consumed;
        println!(
            "| {label} | {batch_b} | {host_prove_ms:.2} | {} | {substep_sum} | {} | {total_verify_and_fin} | {peak_crank_cu} |",
            proved.proof_bytes.len(),
            packed_plan.len()
        );
        eprintln!("#   [{label} substep breakdown (freeze={freeze_cu} CU, finalize={} CU)]: {:?}",
            fin_meta.compute_units_consumed, substep_names);

        // A changed proof bit is refused on chain, at Everyday80 and at both settlement tiers (B = 1):
        if batch_b == 1 && matches!(tier_u8, TIER_EVERYDAY80 | TIER_SETTLE_COMMON128 | TIER_SETTLE_EVERYDAY80) {
            let mut bad_bytes = proved.proof_bytes.clone();
            let mid = bad_bytes.len() / 2;
            bad_bytes[mid] ^= 1;
            let (st_bad, _, _, _) = h.upload_and_freeze_stage(
                vk_pda,
                [seed_base + 3; 32],
                proved.statements_root,
                1,
                tier_u8,
                &bad_bytes,
            );
            let mut rejected = false;
            for _ in 0..40 {
                let acc = h.svm.get_account(&st_bad).unwrap();
                if acc.data[STAGE_PHASE] == PHASE_VERIFIED {
                    break;
                }
                let mut ix = vec![OP_VERIFY_CRANK, 1];
                ix.extend_from_slice(&row_chunk.to_le_bytes());
                if h.send(vec![ro(vk_pda), rw(st_bad)], ix, 1_400_000).is_err() {
                    rejected = true;
                    break;
                }
            }
            assert!(rejected, "on-chain SBPFv3 verifier MUST reject 1-bit tampered proof!");
        }
    }
}
