//! Benchmark & Solana SBF fixture emitter for Post-Committee Shielded Dark FBA
//! (`Everyday80` `N_c = 7` default + `Standard128` `N_c = 11` reference).
//!
//! Usage:
//!   cargo run --release -p dsig-dark-coord --example emit_shielded_fba -- [--emit <out_dir>]

use dsig_dark_coord::dark_fba::{K, Order};
use dsig_dark_coord::shielded_fba::{
    LegoGroth16Crs, ShieldedCustodian, ShieldedFbaParams, SpdzFault, batch_verify_admitted_orders,
    clear_and_prove_shielded_spdz, g1_to_be_compressed, rollover_unfilled_orders,
    submit_shielded_order, verify_legogroth16,
};
use dsig_field::rng::XofRng;
use std::env;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

fn to_hex(bytes: &[u8]) -> String {
    let mut s = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        use std::fmt::Write;
        let _ = write!(&mut s, "{b:02x}");
    }
    s
}

fn deterministic_orders(n: usize, seed: u8) -> Vec<Order> {
    let mut rng = XofRng::from_seed([seed; 32]);
    (0..n)
        .map(|i| Order {
            buy: (i % 2) == 0,
            tick: (rng.next_u64() % (K as u64)) as u8,
            quantity: 1 + (rng.next_u64() % 1000) as u16,
        })
        .collect()
}

/// Deterministic batch pubkey matching `Keypair::from_seed([seed_byte; 32])` in tests.
/// Pass an explicit 32-byte pubkey via `--batch-pubkey <64-hex>` or default deterministic key.
fn run_case(
    crs: &LegoGroth16Crs,
    params: &ShieldedFbaParams,
    n: usize,
    batch_pubkey: [u8; 32],
    seed: u8,
) -> (String, usize, usize) {
    let orders = deterministic_orders(n, seed);
    let mut rng = XofRng::from_seed([seed.wrapping_add(0x50); 32]);

    let t_admit = Instant::now();
    let mut admitted = Vec::with_capacity(n);
    let mut custodians: Vec<ShieldedCustodian> = (0..params.committee_size)
        .map(ShieldedCustodian::new)
        .collect();
    for (slot, &ord) in orders.iter().enumerate() {
        let (adm, shares, _r) = submit_shielded_order(
            &crs.ck,
            &batch_pubkey,
            slot,
            ord,
            params.committee_size,
            &mut rng,
        )
        .expect("honest submit");
        for (c, sh) in custodians.iter_mut().zip(&shares) {
            c.ingest(&crs.ck, &adm, sh).expect("honest ingest");
        }
        admitted.push(adm);
    }
    let admit_gen_ms = t_admit.elapsed().as_millis();

    let t_bver = Instant::now();
    batch_verify_admitted_orders(&crs.ck, &batch_pubkey, &admitted, &mut rng)
        .expect("batch verify");
    let admit_batch_verify_ms = t_bver.elapsed().as_millis();

    let res = clear_and_prove_shielded_spdz(
        crs,
        params,
        &batch_pubkey,
        &admitted,
        &custodians,
        &mut rng,
        SpdzFault::None,
    )
    .expect("honest shielded clear");

    assert!(verify_legogroth16(
        &crs.vk,
        res.c_book,
        &res.outcome.public_inputs(res.batch_tag),
        &res.proof,
    ));

    let (unfilled, rollover_c) = rollover_unfilled_orders(&orders, &admitted, &res.outcome);
    let c_book_bytes = g1_to_be_compressed(&res.c_book);
    let rollover_bytes = g1_to_be_compressed(&rollover_c);
    let settle_ix = res.proof.to_solana_settle_ix_data(&res.outcome);

    println!(
        "tier={:?} N_c={} N={} r1cs={} domain={} beaver={} comm_kib={:.1} admit_gen_ms={} batch_ver_ms={} spdz_ms={} msm_ms={} total_clear_ms={} price={} dual={} vol={} b_dual={} a_dual={} unfilled={}/{} settle_ix={}B",
        params.tier,
        params.committee_size,
        n,
        res.metrics.r1cs_constraints,
        res.metrics.qap_domain_size,
        res.metrics.spdz_beaver_mults,
        res.metrics.online_comm_bytes_per_party as f64 / 1024.0,
        admit_gen_ms,
        admit_batch_verify_ms,
        res.metrics.spdz_witness_ms,
        res.metrics.co_groth16_msm_ms,
        res.metrics.total_clear_ms,
        res.outcome.price,
        res.outcome.dual,
        res.outcome.volume,
        res.outcome.b_at_dual,
        res.outcome.a_at_dual,
        unfilled.len(),
        n,
        settle_ix.len(),
    );

    let mut txt = String::new();
    use std::fmt::Write;
    let _ = writeln!(
        txt,
        "meta tier={:?} committee={} num_orders={} r1cs={} domain={} unfilled={}",
        params.tier,
        params.committee_size,
        n,
        res.metrics.r1cs_constraints,
        res.metrics.qap_domain_size,
        unfilled.len()
    );
    let _ = writeln!(txt, "batch_pubkey={}", to_hex(&batch_pubkey));
    let _ = writeln!(txt, "num_orders={}", n);
    let _ = writeln!(txt, "c_book={}", to_hex(&c_book_bytes));
    let _ = writeln!(txt, "admission_root={}", to_hex(&res.admission_root));
    let _ = writeln!(txt, "batch_tag={}", to_hex(&res.batch_tag_bytes));
    let _ = writeln!(txt, "price={}", res.outcome.price);
    let _ = writeln!(txt, "dual={}", res.outcome.dual);
    let _ = writeln!(txt, "volume={}", res.outcome.volume);
    let _ = writeln!(txt, "b_at_dual={}", res.outcome.b_at_dual);
    let _ = writeln!(txt, "a_at_dual={}", res.outcome.a_at_dual);
    let _ = writeln!(txt, "settle_ix={}", to_hex(&settle_ix));
    let _ = writeln!(txt, "rollover_c_book={}", to_hex(&rollover_bytes));
    let _ = writeln!(txt, "unfilled_count={}", unfilled.len());
    (txt, unfilled.len(), settle_ix.len())
}

fn parse_hex32(s: &str) -> [u8; 32] {
    assert_eq!(s.len(), 64, "expected 64-char hex pubkey");
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("valid hex");
    }
    out
}

fn main() {
    let args: Vec<String> = env::args().collect();
    let mut emit_dir: Option<PathBuf> = None;
    let mut pubkeys: Vec<[u8; 32]> = Vec::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--emit" => {
                emit_dir = Some(PathBuf::from(&args[i + 1]));
                i += 2;
            }
            "--batch-pubkey" => {
                pubkeys.push(parse_hex32(&args[i + 1]));
                i += 2;
            }
            other => panic!("unknown arg: {other}"),
        }
    }

    let t0 = Instant::now();
    let mut setup_rng = XofRng::from_seed([0x5A; 32]);
    let crs = LegoGroth16Crs::setup(&mut setup_rng);
    println!(
        "CRS setup done in {} ms (r1cs={} constraints, domain={}, vk={} B)",
        t0.elapsed().as_millis(),
        crs.r1cs.num_constraints(),
        crs.r1cs.domain().size,
        crs.vk.to_solana_account_bytes().len(),
    );

    if let Some(dir) = &emit_dir {
        fs::create_dir_all(dir).expect("create emit dir");
        fs::write(
            dir.join("shielded_vk.hex"),
            to_hex(&crs.vk.to_solana_account_bytes()),
        )
        .expect("write vk");
    }

    let default_pk = |idx: usize| -> [u8; 32] {
        pubkeys.get(idx).copied().unwrap_or([0x10 + idx as u8; 32])
    };

    let cases: &[(&str, ShieldedFbaParams, usize, u8)] = &[
        ("everyday80_n64", ShieldedFbaParams::everyday80(), 64, 1),
        ("everyday80_n256", ShieldedFbaParams::everyday80(), 256, 2),
        ("everyday80_n1024", ShieldedFbaParams::everyday80(), 1024, 3),
        ("standard128_n256", ShieldedFbaParams::standard128(), 256, 4),
    ];

    for (idx, &(name, params, n, seed)) in cases.iter().enumerate() {
        let (txt, _, _) = run_case(&crs, &params, n, default_pk(idx), seed);
        if let Some(dir) = &emit_dir {
            fs::write(dir.join(format!("shielded_{name}.txt")), txt).expect("write fixture");
        }
    }
}
