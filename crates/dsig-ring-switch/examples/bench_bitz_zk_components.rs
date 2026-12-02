//! Release benchmark: the components a zero-knowledge BitZ bridge would swap into the plain one,
//! measured one by one at the bridge's shapes, and the estimate they give.
//!
//! The estimate is `plain bridge - removed + added`:
//! * removed: the two plain grand-product GKRs and the two `BinPcs` openings (data table, mask
//!   table), with their commitments;
//! * added: the two zero-knowledge GKRs, one `zk_pcs` commitment and opening of a mask bank
//!   holding both GKRs' masks and the leaf sumcheck's mask, the zero-knowledge leaf sumcheck of
//!   `bitz_bridge::zk_leaf` (modelled by its shape: four two-table products, degree 2), and two `zk_bitpcs` commitments and openings (data table and mask table, each
//!   with a blinding variable, padded up to the smallest size for which `zk_bitpcs` has
//!   parameters).
//!
//! A second estimate replaces the three hiding openings by one: the two lifted tables and the mask
//! bank in a single `zk_pcs` oracle, every query batched into one opening.
//!
//! In the separate layout the leaf is still modelled at the shared floor, while its tables are
//! opened at 18 variables: a real separate layout has one or two more leaf rounds (a few hundred
//! bytes).
//!
//! The masked integer round and the plain leaf rounds stay in the plain total, so the estimate
//! overcounts by those rounds. The estimate is a cost model; `measured` runs the composed bridge
//! (`bitz_bridge::zk`) itself.
//!
//! `cargo run --release -p dsig-ring-switch --example bench_bitz_zk_components -- 13 16 18`

use std::time::{Duration, Instant};

use dsig_binfield::pcs::{self, BinPcsParams};
use dsig_binfield::transcript::BinTranscript;
use dsig_binfield::zk_masks::{self, MaskBank};
use dsig_binfield::zk_sumcheck::{self, Char2Mask, RoundOracle};
use dsig_binfield::{BinExt, GF2_64, poly::fold, zk_bitpcs, zk_pcs};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::product_message;
use dsig_ring_switch::bitz_bridge::{self, BitzParams};
use dsig_ring_switch::bitz_gkr::{self, ZkGkrMasks};

const T_VARS: usize = 8;
const K_VARS: usize = 3;

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

/// A sum of products of two multilinear tables (the leaf summand's shape).
struct PairSum(Vec<Vec<Vec<BinExt>>>);

impl RoundOracle for PairSum {
    fn round_evals(&mut self, degree: usize) -> Vec<BinExt> {
        let mut full = vec![BinExt::ZERO; degree + 1];
        for pair in &self.0 {
            let msg = product_message(pair, degree);
            let sum: BinExt = (0..pair[0].len()).map(|x| pair[0][x] * pair[1][x]).sum();
            full[0] += msg[0];
            full[1] += sum + msg[0];
            for (f, &m) in full[2..].iter_mut().zip(&msg[1..]) {
                *f += m;
            }
        }
        full
    }
    fn bind(&mut self, r: BinExt) {
        for pair in &mut self.0 {
            for t in pair.iter_mut() {
                *t = fold(t, r);
            }
        }
    }
}

/// `(bytes, prove, verify)`.
#[derive(Clone, Copy, Default)]
struct Cost {
    bytes: usize,
    prove: Duration,
    verify: Duration,
}

impl std::ops::Add for Cost {
    type Output = Cost;
    fn add(self, o: Cost) -> Cost {
        Cost { bytes: self.bytes + o.bytes, prove: self.prove + o.prove, verify: self.verify + o.verify }
    }
}

/// Committed bytes of a `zk_pcs` oracle of `2^vars` symbols: the message codeword and the mask
/// codeword, each `2^(vars + 1 + log_inv_rate)` symbols (the pads take the top variable).
fn zk_codeword_bytes(p: &zk_pcs::ZkPcsParams) -> usize {
    2 * dsig_binfield::BIN_EXT_BYTES << (p.vars + 1 + p.log_inv_rate)
}

fn plain_gkr(bv: usize, pv: usize, rng: &mut XofRng) -> Cost {
    let leaves: Vec<BinExt> = (0..1 << (bv + pv)).map(|_| ext(rng)).collect();
    let t0 = Instant::now();
    let (out, proof, _) = bitz_gkr::prove(leaves, None, bv, pv, b"g", &mut BinTranscript::new(b"c"));
    let prove = t0.elapsed();
    let t0 = Instant::now();
    bitz_gkr::verify(&out, bv, pv, b"g", &proof, &mut BinTranscript::new(b"c")).unwrap();
    Cost { bytes: proof.byte_len(), prove, verify: t0.elapsed() }
}

/// The masked GKR alone (its masks are opened by the shared bank).
fn zk_gkr(bv: usize, pv: usize, masks: &ZkGkrMasks, rng: &mut XofRng) -> Cost {
    let leaves: Vec<BinExt> = (0..1 << (bv + pv)).map(|_| ext(rng)).collect();
    let t0 = Instant::now();
    let (out, proof, _) = bitz_gkr::prove_zk(leaves, None, bv, pv, masks, b"g", &mut BinTranscript::new(b"c"));
    let prove = t0.elapsed();
    let t0 = Instant::now();
    let (_leaf_claim, _mask_queries) = bitz_gkr::verify_zk(&out, bv, pv, b"g", &proof, &mut BinTranscript::new(b"c")).unwrap();
    Cost { bytes: proof.byte_len(), prove, verify: t0.elapsed() }
}

/// `BinPcs` commitment and one opening of a `vars`-variable bit table; returns the cost and the
/// codeword bytes.
fn plain_pcs(vars: usize, rng: &mut XofRng) -> (Cost, usize) {
    let params = BinPcsParams::qrom_128(vars).unwrap();
    let words: Vec<u64> = (0..1 << (vars - 6)).map(|_| rng.next_u64()).collect();
    let z: Vec<BinExt> = (0..vars).map(|_| ext(rng)).collect();
    let v = dsig_binfield::poly::mle_eval_bits(&words, &z);
    let t0 = Instant::now();
    let (com, state) = pcs::commit(&params, &words);
    let proof = pcs::open(&params, &state, &[(z.clone(), v)], &mut BinTranscript::new(b"c")).unwrap();
    let prove = t0.elapsed();
    let t0 = Instant::now();
    pcs::verify(&params, &com, &[(z, v)], &proof, &mut BinTranscript::new(b"c")).unwrap();
    let cw = 8usize << (params.word_vars + params.log_inv_rate);
    (Cost { bytes: proof.to_bytes().len() + dsig_field::keccak::DIGEST_BYTES, prove, verify: t0.elapsed() }, cw)
}

/// The smallest table size at or above `vars` for which `zk_bitpcs` has parameters (its pads
/// must fit in the packed table).
fn zk_bit_vars(vars: usize) -> usize {
    (vars..64).find(|&v| zk_bitpcs::ZkBitParams::qrom_128(v).is_ok()).unwrap()
}

/// `zk_bitpcs` commitment and one opening of a `vars`-variable bit table.
fn zk_bit_pcs(vars: usize, rng: &mut XofRng) -> (Cost, usize) {
    let params = zk_bitpcs::ZkBitParams::qrom_128(vars).unwrap();
    let words: Vec<u64> = (0..params.words()).map(|_| rng.next_u64()).collect();
    let z: Vec<BinExt> = loop {
        let z: Vec<BinExt> = (0..vars).map(|_| ext(rng)).collect();
        if zk_bitpcs::blinding_spans(&z) {
            break z;
        }
    };
    let v = dsig_binfield::poly::mle_eval_bits(&words, &z);
    let mut seed = XofRng::from_seed([7; 32]);
    let t0 = Instant::now();
    let state = zk_bitpcs::commit(&params, &words, || ext(&mut seed));
    let com = state.commitment();
    let proof = zk_bitpcs::open(state, &z, v, &mut BinTranscript::new(b"c")).unwrap();
    let prove = t0.elapsed();
    let t0 = Instant::now();
    zk_bitpcs::verify(&params, &com, &z, v, &proof, &mut BinTranscript::new(b"c")).unwrap();
    let cw = zk_codeword_bytes(&params.pcs);
    (Cost { bytes: proof.byte_len() + dsig_field::keccak::DIGEST_BYTES, prove, verify: t0.elapsed() }, cw)
}

/// The leaf sumcheck of `bitz_bridge::zk_leaf`: four products of two tables over `rounds`
/// variables, degree 2.
fn leaf_sumcheck(rounds: usize, mask: &Char2Mask, rng: &mut XofRng) -> Cost {
    let pairs: Vec<Vec<Vec<BinExt>>> =
        (0..4).map(|_| (0..2).map(|_| (0..1 << rounds).map(|_| ext(rng)).collect()).collect()).collect();
    let claim: BinExt = pairs.iter().map(|p| (0..1 << rounds).map(|x| p[0][x] * p[1][x]).sum::<BinExt>()).sum();
    let degrees = vec![2; rounds];
    let t0 = Instant::now();
    let (proof, _) = zk_sumcheck::prove(claim, &mut PairSum(pairs), &degrees, mask, b"leaf", &mut BinTranscript::new(b"c"));
    let prove = t0.elapsed();
    let t0 = Instant::now();
    zk_sumcheck::verify(claim, &proof, &degrees, b"leaf", &mut BinTranscript::new(b"c")).unwrap();
    Cost { bytes: proof.byte_len() + 4 * dsig_binfield::BIN_EXT_BYTES, prove, verify: t0.elapsed() }
}

fn run(log_n: usize) {
    let mut rng = XofRng::from_seed([log_n as u8; 32]);
    let params = BitzParams::new(log_n).unwrap();
    let (l1, l2) = (params.l1_vars, params.l2_vars);
    let mvars = T_VARS + K_VARS + l2;
    let (hat, corr) = ((K_VARS + l2, l1 + 1), (K_VARS, mvars));
    let leaf_rounds = mvars.max(bitz_bridge::zk_leaf::MIN_TABLE_VARS - 1) + 1;

    // The plain bridge, as `bench_bitz_vs_whir_seam` measures it.
    let words: Vec<u64> = (0..(1usize << log_n) / 64).map(|_| rng.next_u64()).collect();
    let r_p: Vec<dsig_field::Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
    let t0 = Instant::now();
    let (v_p, op) = bitz_bridge::commit_and_open(&params, &words, &r_p, &mut rng).unwrap();
    let p_prove = t0.elapsed();
    let t0 = Instant::now();
    bitz_bridge::verify_opening(&params, &r_p, v_p, &op).unwrap();
    let plain = Cost { bytes: op.byte_len(), prove: p_prove, verify: t0.elapsed() };

    let removed = plain_gkr(hat.0, hat.1, &mut rng) + plain_gkr(corr.0, corr.1, &mut rng);
    let (data_pcs, data_cw) = plain_pcs(log_n, &mut rng);
    let (mask_pcs, mask_cw) = plain_pcs(mvars, &mut rng);
    let removed = removed + data_pcs + mask_pcs;

    let hat_masks = ZkGkrMasks::random(hat.0, hat.1, || ext(&mut rng));
    let corr_masks = ZkGkrMasks::random(corr.0, corr.1, || ext(&mut rng));
    let leaf_mask = Char2Mask::random(&vec![2; leaf_rounds], || ext(&mut rng));
    let gkrs = zk_gkr(hat.0, hat.1, &hat_masks, &mut rng) + zk_gkr(corr.0, corr.1, &corr_masks, &mut rng);
    let leaf = leaf_sumcheck(leaf_rounds, &leaf_mask, &mut rng);

    // One mask bank, opened with as many linear queries as the composed protocol needs: every
    // sumcheck mask's queries and every layer triple, as the GKR's own cost test counts them.
    let mut bank = MaskBank::new();
    let hl = hat_masks.push_into(&mut bank);
    let cl = corr_masks.push_into(&mut bank);
    let ll = bank.push_mask(&leaf_mask);
    let bank_vars = (bank.values.len().next_power_of_two().trailing_zeros() as usize).max(12);
    let bank_params = zk_pcs::ZkPcsParams::qrom_128(bank_vars).unwrap();
    let mut sparse = Vec::new();
    for (layout, masks) in [(&hl, &hat_masks), (&cl, &corr_masks)] {
        for (m, &abc) in masks.lde.iter().enumerate() {
            let (u, v) = (ext(&mut rng), ext(&mut rng));
            sparse.push(bitz_gkr::lde_query(layout, m, u, v, bitz_gkr::lde_mask_eval(abc, u, v)));
        }
        for (l, mask) in layout.sumcheck.iter().zip(&masks.sumcheck) {
            sparse.extend(mask_queries(l, mask, &mut rng));
        }
    }
    sparse.extend(mask_queries(&ll, &leaf_mask, &mut rng));
    let dense = zk_masks::dense_queries(&sparse, bank_vars).unwrap();
    let mut seed = XofRng::from_seed([9; 32]);
    let t0 = Instant::now();
    let (bcom, bstate) = zk_pcs::commit(&bank_params, &bank.message(bank_vars), || ext(&mut seed));
    let bproof = zk_pcs::open(bstate, &dense, &mut BinTranscript::new(b"c")).unwrap();
    let b_prove = t0.elapsed();
    let t0 = Instant::now();
    zk_pcs::verify(&bank_params, &bcom, &dense, &bproof, &mut BinTranscript::new(b"c")).unwrap();
    let bank_cost = Cost { bytes: bproof.byte_len() + dsig_field::keccak::DIGEST_BYTES, prove: b_prove, verify: t0.elapsed() };
    let bank_cw = zk_codeword_bytes(&bank_params);

    let (zd_vars, zm_vars) = (zk_bit_vars(log_n + 1), zk_bit_vars(mvars + 1));
    let (zk_data, zk_data_cw) = zk_bit_pcs(zd_vars, &mut rng);
    let (zk_mask, zk_mask_cw) = zk_bit_pcs(zm_vars, &mut rng);
    let added = gkrs + leaf + bank_cost + zk_data + zk_mask;

    // Merged variant: the two lifted bit tables and the mask bank in ONE zk_pcs oracle, opened
    // once with every query batched. The tables then need only the span condition
    // (`zk_leaf::MIN_TABLE_VARS` variables), not room for their own pads.
    let min_bits = bitz_bridge::zk_leaf::MIN_TABLE_VARS;
    let (md_vars, mm_vars) = ((log_n + 1).max(min_bits), (mvars + 1).max(min_bits));
    let regions = [1usize << (md_vars - 6), 1 << (mm_vars - 6), bank.values.len()];
    let mut merged_vars = regions.iter().sum::<usize>().next_power_of_two().trailing_zeros() as usize;
    while zk_pcs::ZkPcsParams::qrom_128(merged_vars).is_err() {
        merged_vars += 1;
    }
    let merged_params = zk_pcs::ZkPcsParams::qrom_128(merged_vars).unwrap();
    let mut message: Vec<BinExt> = (0..regions[0] + regions[1])
        .map(|_| BinExt::from_gf64(GF2_64(rng.next_u64())))
        .collect();
    let bank_at = message.len();
    message.extend_from_slice(&bank.values);
    message.resize(1 << merged_vars, BinExt::ZERO);
    let mut mq: Vec<zk_pcs::LinearQuery> = sparse
        .iter()
        .map(|q| {
            let mut w = vec![BinExt::ZERO; 1 << merged_vars];
            for &(slot, c) in &q.terms {
                w[bank_at + slot] += c;
            }
            (w, q.value)
        })
        .collect();
    // The two ring queries: dense weights over each table's region.
    let mut start = 0;
    for &len in &regions[..2] {
        let mut w = vec![BinExt::ZERO; 1 << merged_vars];
        for x in &mut w[start..start + len] {
            *x = ext(&mut rng);
        }
        let value = w.iter().zip(&message).map(|(&a, &b)| a * b).sum();
        mq.push((w, value));
        start += len;
    }
    let mut seed = XofRng::from_seed([11; 32]);
    let t0 = Instant::now();
    let (mcom, mstate) = zk_pcs::commit(&merged_params, &message, || ext(&mut seed));
    let mproof = zk_pcs::open(mstate, &mq, &mut BinTranscript::new(b"c")).unwrap();
    let m_prove = t0.elapsed();
    let t0 = Instant::now();
    zk_pcs::verify(&merged_params, &mcom, &mq, &mproof, &mut BinTranscript::new(b"c")).unwrap();
    // 2 x 64 revealed lanes travel next to the opening.
    let merged = Cost { bytes: mproof.byte_len() + dsig_field::keccak::DIGEST_BYTES + 2 * 64 * dsig_binfield::BIN_EXT_BYTES, prove: m_prove, verify: t0.elapsed() };
    let merged_cw = zk_codeword_bytes(&merged_params);
    let added_merged = gkrs + leaf + merged;

    let est_bytes = plain.bytes + added.bytes - removed.bytes;
    let est_prove = plain.prove + added.prove - removed.prove.min(plain.prove);
    let est_verify = plain.verify + added.verify - removed.verify.min(plain.verify);
    let kib = |b: usize| b as f64 / 1024.0;
    println!("N=2^{log_n} shapes: hat GKR {hat:?}, correction GKR {corr:?}, mask table {mvars} vars, leaf sumcheck {leaf_rounds} rounds, mask bank {} slots ({bank_vars} vars), zk_bitpcs tables {zd_vars} and {zm_vars} vars", bank.values.len());
    println!(
        "N=2^{log_n}   plain bridge: proof {:.1} KiB, prove {:.1} ms, verify {:.2} ms, codewords {:.1} KiB",
        kib(plain.bytes), ms(plain.prove), ms(plain.verify), kib(data_cw + mask_cw)
    );
    println!(
        "N=2^{log_n}   removed: GKRs + BinPcs openings {:.1} KiB, prove {:.1} ms, verify {:.2} ms",
        kib(removed.bytes), ms(removed.prove), ms(removed.verify)
    );
    for (name, c) in [("zk GKRs", gkrs), ("zk leaf sumcheck", leaf), ("mask bank opening", bank_cost), ("zk_bitpcs data", zk_data), ("zk_bitpcs masks", zk_mask)] {
        println!("N=2^{log_n}   added {name}: {:.1} KiB, prove {:.1} ms, verify {:.2} ms", kib(c.bytes), ms(c.prove), ms(c.verify));
    }
    println!(
        "N=2^{log_n}   ESTIMATE zk bridge: proof {:.1} KiB, prove {:.1} ms, verify {:.2} ms, codewords {:.1} KiB",
        kib(est_bytes), ms(est_prove), ms(est_verify), kib(zk_data_cw + zk_mask_cw + bank_cw)
    );
    println!(
        "N=2^{log_n}   added one merged zk_pcs opening (tables {md_vars} and {mm_vars} vars + bank, {merged_vars} vars, {} queries): {:.1} KiB, prove {:.1} ms, verify {:.2} ms",
        mq.len(), kib(merged.bytes), ms(merged.prove), ms(merged.verify)
    );
    println!(
        "N=2^{log_n}   ESTIMATE zk bridge, merged opening: proof {:.1} KiB, prove {:.1} ms, verify {:.2} ms, codewords {:.1} KiB",
        kib(plain.bytes + added_merged.bytes - removed.bytes),
        ms(plain.prove + added_merged.prove - removed.prove.min(plain.prove)),
        ms(plain.verify + added_merged.verify - removed.verify.min(plain.verify)),
        kib(merged_cw)
    );
}

/// The per-round queries `g_k(r_k) = e_k` that `zk_sumcheck::verify` asks of one mask, at random
/// points.
fn mask_queries(layout: &zk_masks::MaskLayout, mask: &Char2Mask, rng: &mut XofRng) -> Vec<zk_masks::SparseQuery> {
    let point: Vec<BinExt> = (0..mask.vars()).map(|_| ext(rng)).collect();
    let evals = mask
        .polys
        .iter()
        .zip(&point)
        .map(|(c, &r)| c.iter().rev().fold(BinExt::ZERO, |acc, &x| acc * r + x))
        .collect();
    zk_masks::sumcheck_queries(layout, &zk_sumcheck::MaskQueries { point, evals })
}

/// The composed zero-knowledge bridge, measured.
fn measured(log_n: usize) {
    use dsig_ring_switch::bitz_bridge::zk;
    let mut rng = XofRng::from_seed([log_n as u8 ^ 0x77; 32]);
    let params = BitzParams::new(log_n).unwrap();
    let words: Vec<u64> = (0..(1usize << log_n) / 64).map(|_| rng.next_u64()).collect();
    let r_p: Vec<dsig_field::Ext5> = (0..log_n).map(|_| rng.ext5()).collect();
    let t0 = Instant::now();
    let (v_p, proof) = zk::commit_and_open_zk(&params, &words, &r_p, &mut rng).unwrap();
    let prove = t0.elapsed();
    let mut verifies = Vec::new();
    for _ in 0..5 {
        let t0 = Instant::now();
        zk::verify_opening_zk(&params, &r_p, v_p, &proof.commitment, &proof).unwrap();
        verifies.push(t0.elapsed());
    }
    verifies.sort();
    let layout = zk::ZkLayout::new(&params).unwrap();
    println!(
        "N=2^{log_n}   MEASURED zk bridge: proof {:.1} KiB (opening {:.1} KiB), prove {:.1} ms, verify {:.2} ms (median of 5), codewords {:.1} KiB (oracle {} vars)",
        proof.byte_len() as f64 / 1024.0,
        proof.opening.byte_len() as f64 / 1024.0,
        ms(prove),
        ms(verifies[2]),
        zk_codeword_bytes(&layout.pcs) as f64 / 1024.0,
        layout.pcs.vars
    );
}

fn main() {
    let sizes: Vec<usize> = std::env::args().skip(1).map(|a| a.parse().expect("log_n")).collect();
    for log_n in if sizes.is_empty() { vec![13] } else { sizes } {
        run(log_n);
        measured(log_n);
    }
}
