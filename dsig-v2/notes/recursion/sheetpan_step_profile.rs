//! Lane-V measurement: where a recursive sheetpan step's prove time goes. Run with
//! `DSIG_SLAB_TRACE=1` for the slab's commit / coprocessor / opening phases; the rest of a step
//! is witness synthesis (the parent's verifier trace).
//! Kept beside `dsig-v2/notes/recursion.md`, not built: copy it to
//! `dsig-v2/crates/dsig-sheetpan/examples/`.
//!

use std::time::Instant;

use dsig_sheetpan::receipt_step::digest50_from_u64;
use dsig_sheetpan::{
    BATCH_LANES, BushelReceipt, ReceiptChainParams, ReceiptChainTip, StepVk, execute_receipt_batch, prove_sheetpan_step,
    verify_sheetpan_step,
};

const PARAMS: ReceiptChainParams = ReceiptChainParams { asset_id: 0xA55E7, anchor_era: 77, nullifier_floor: [0u8; 50] };

fn make_batch(tag: u64) -> [BushelReceipt; BATCH_LANES] {
    core::array::from_fn(|l| {
        let k = (l as u64) + 1 + tag * 1000;
        let mut vk_d = digest50_from_u64(k.wrapping_mul(0x9E37_79B9_7F4A_7C15));
        vk_d[49] = (0xA0 + tag) as u8;
        let mut pre_c = digest50_from_u64(k.wrapping_mul(11) ^ (tag << 17));
        pre_c[49] = (0xB0 + tag) as u8;
        let mut post_c = digest50_from_u64(k.wrapping_mul(17).wrapping_add(0x1234_5678));
        post_c[49] = (0xC0 + tag) as u8;
        let mut nf = digest50_from_u64(k);
        nf[49] = (tag + 1) as u8;
        BushelReceipt {
            bushel_id: 2 + tag,
            vk_digest: vk_d,
            instance_id: k.wrapping_mul(5).wrapping_add(tag),
            prev_commit: pre_c,
            post_commit: post_c,
            nullifier: nf,
            asset_id: PARAMS.asset_id,
            amt_in: if l % 2 == 0 { 100 + k } else { 0 },
            amt_out: if l % 2 == 0 { 0 } else { 90 + k - 1 },
            era: PARAMS.anchor_era + (k % 5),
            step_proof_tag: k.wrapping_mul(0xD6E8_FEB8_6659_FD93),
        }
    })
}

fn tip_after(prev: &ReceiptChainTip, receipts: &[BushelReceipt; BATCH_LANES]) -> ReceiptChainTip {
    execute_receipt_batch(&PARAMS, &prev.state, receipts).expect("valid batch")[BATCH_LANES - 1].tip
}

fn main() {
    let t = Instant::now();
    let vk = StepVk::build();
    let kp = &vk.keccak_plan;
    println!(
        "vk {:.1} ms | bit_vars {} | keccak {} (t_abs {} t_refill {} n_prog {})",
        t.elapsed().as_secs_f64() * 1e3,
        vk.layout.bit_vars(),
        kp.total_used,
        kp.t_abs,
        kp.t_refill,
        kp.n_prog
    );
    let g = PARAMS.genesis_tip();
    let b0 = make_batch(0);
    let b1 = make_batch(1);
    let c0 = tip_after(&g, &b0);
    eprintln!("--- h=0");
    let t0 = Instant::now();
    let (p0, _) = prove_sheetpan_step(&vk, &g, &g, &b0, None, [0x10; 32]).expect("h0");
    println!("h=0 prove {:.1} ms", t0.elapsed().as_secs_f64() * 1e3);
    eprintln!("--- h=1");
    let t1 = Instant::now();
    let (p1, _) = prove_sheetpan_step(&vk, &g, &c0, &b1, Some(&p0), [0x11; 32]).expect("h1");
    println!("h=1 prove {:.1} ms", t1.elapsed().as_secs_f64() * 1e3);
    let tv = Instant::now();
    verify_sheetpan_step(&vk, &p1).expect("verify h1");
    println!("h=1 verify {:.1} ms, proof {} B", tv.elapsed().as_secs_f64() * 1e3, p1.to_bytes().len());
}
