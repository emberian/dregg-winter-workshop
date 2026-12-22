// SPDX-License-Identifier: AGPL-3.0-or-later
use super::host::{build_opening, build_payload, column_tree, row_tree, Outputs, Scaled};
use super::*;
use crate::receipt::{manifest_tree, sha256};
use alloc::vec::Vec;
extern crate std;

struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 11
    }
    /// Roughly normal, unit variance.
    fn normal(&mut self) -> f32 {
        let s: f32 = (0..12).map(|_| (self.next() % 65536) as f32 / 65536.0).sum();
        s - 6.0
    }
}

/// `binary32` to `BF16`, to nearest, ties to even.
fn to_bf16(v: f32) -> u16 {
    let b = v.to_bits();
    let (hi, lo) = ((b >> 16) as u16, b & 0xFFFF);
    if lo > 0x8000 || (lo == 0x8000 && hi & 1 == 1) { hi + 1 } else { hi }
}

fn from_bf16(b: u16) -> f32 {
    f32::from_bits(u32::from(b) << 16)
}

fn from_e4m3(b: u8) -> f32 {
    let (neg, m, e) = split_float(fmt::FP8_E4M3, u32::from(b)).unwrap();
    let v = m as f32 * 2f32.powi(e as i32 - 9);
    if neg { -v } else { v }
}

/// Nearest `E4M3` code by search.
fn to_e4m3(v: f32) -> u8 {
    let near = |a: &u8, b: &u8| (from_e4m3(*a) - v).abs().total_cmp(&(from_e4m3(*b) - v).abs());
    (0..=255u8).filter(|b| b & 0x7F != 0x7F).min_by(near).unwrap()
}

/// The ways a kernel may group a sum.
#[derive(Clone, Copy, Debug)]
enum Order {
    Forward,
    Backward,
    Pairwise,
    /// Interleaved lanes with fused multiply-add, then reduced.
    Lanes(usize),
}

const ORDERS: [Order; 5] =
    [Order::Forward, Order::Backward, Order::Pairwise, Order::Lanes(8), Order::Lanes(64)];

fn dot32(x: &[f32], w: &[f32], order: Order) -> f32 {
    let terms: Vec<f32> = x.iter().zip(w).map(|(a, b)| a * b).collect();
    match order {
        Order::Forward => terms.iter().fold(0.0, |s, t| s + t),
        Order::Backward => terms.iter().rev().fold(0.0, |s, t| s + t),
        Order::Pairwise => {
            let mut level = terms;
            while level.len() > 1 {
                level = level.chunks(2).map(|p| p.iter().fold(0.0, |s, t| s + t)).collect();
            }
            level[0]
        }
        Order::Lanes(n) => {
            let mut lanes = alloc::vec![0f32; n];
            for (i, (a, b)) in x.iter().zip(w).enumerate() {
                lanes[i % n] = a.mul_add(*b, lanes[i % n]);
            }
            lanes.iter().fold(0.0, |s, t| s + t)
        }
    }
}

fn bf16_bytes(v: &[f32]) -> Vec<u8> {
    v.iter().flat_map(|f| to_bf16(*f).to_le_bytes()).collect()
}

fn bf16_vec(rng: &mut Lcg, n: usize, scale: f32) -> Vec<f32> {
    (0..n).map(|_| from_bf16(to_bf16(rng.normal() * scale))).collect()
}

const ONE: u32 = 0x3F80_0000;

#[test]
fn no_summation_order_of_an_honest_bf16_kernel_is_outside() {
    let mut rng = Lcg(3);
    let mut distinct = 0;
    for k in [1usize, 7, 128, 1000, 4096] {
        let c = RoundingContract::any_order(fmt::BF16, fmt::BF16, fmt::BF16, k as u32);
        for trial in 0..24 {
            let mut x = bf16_vec(&mut rng, k, 1.0);
            let w = bf16_vec(&mut rng, k, 0.05);
            if trial % 3 == 0 && k > 1 {
                // Massive activations that nearly cancel: the output is far smaller than its terms.
                x[0] = from_bf16(to_bf16(20000.0 / w[0].abs().max(1e-3)));
                x[k - 1] = from_bf16(to_bf16(-x[0] * w[0] / if w[k - 1] == 0.0 { 1.0 } else { w[k - 1] }));
            }
            let (xb, wb) = (bf16_bytes(&x), bf16_bytes(&w));
            let outs = ORDERS.map(|o| to_bf16(dot32(&x, &w, o)));
            distinct += usize::from(outs.iter().any(|y| *y != outs[0]));
            for (o, y) in ORDERS.iter().zip(outs) {
                assert_eq!(outside_radius(&c, &xb, &wb, ONE, ONE, u32::from(y)), Some(false), "K={k} {o:?}");
            }
        }
    }
    assert!(distinct > 0, "the orders must disagree somewhere for this test to say anything");
}

#[test]
fn honest_fp8_kernels_with_scales_are_inside() {
    let mut rng = Lcg(5);
    let k = 2048;
    for x_fmt in [fmt::FP8_E4M3, fmt::BF16] {
        let c = RoundingContract::any_order(x_fmt, fmt::FP8_E4M3, fmt::BF16, k as u32);
        for trial in 0..12 {
            let sw = 0.05 / 16.0 * (1.0 + trial as f32 / 7.0) * if trial % 4 == 3 { -1.0 } else { 1.0 };
            let wc: Vec<u8> = (0..k).map(|_| to_e4m3(rng.normal() * 4.0)).collect();
            let w: Vec<f32> = wc.iter().map(|b| from_e4m3(*b)).collect();
            let (xb, x, sx) = if x_fmt == fmt::BF16 {
                let x = bf16_vec(&mut rng, k, 3.0);
                (bf16_bytes(&x), x, 1.0f32)
            } else {
                let xc: Vec<u8> = (0..k).map(|_| to_e4m3(rng.normal() * 9.0)).collect();
                let x = xc.iter().map(|b| from_e4m3(*b)).collect();
                (xc, x, 0.013)
            };
            for o in ORDERS {
                let acc = dot32(&x, &w, o);
                // Scales applied one after the other, or multiplied together first.
                for y in [acc * sx * sw, acc * (sx * sw)] {
                    let y = u32::from(to_bf16(y));
                    assert_eq!(outside_radius(&c, &xb, &wc, sx.to_bits(), sw.to_bits(), y), Some(false), "{o:?}");
                }
            }
        }
    }
}

/// The verdict against the inequality of the Lean `Contract.convicts`, evaluated in `i128` on values
/// small enough for it.
#[test]
fn the_verdict_is_the_lean_inequality() {
    let mut rng = Lcg(11);
    let (mut inside, mut outside) = (0, 0);
    for _ in 0..4000 {
        let k = 1 + (rng.next() % 6) as usize;
        let c = RoundingContract {
            x_fmt: fmt::FP16,
            w_fmt: fmt::FP16,
            y_fmt: fmt::FP16,
            store_bits: 10 + (rng.next() % 3) as u8,
            depth: 1 + (rng.next() % 4) as u16,
            floor_exp: 20 + (rng.next() % 5) as u8,
        };
        // Exponent fields 10..=16: value = ±m · 2^(e-25), a unit of 2^-15 for operands.
        let mut half = || {
            let e = 10 + rng.next() % 7;
            let bits = (rng.next() & 1) << 15 | e << 10 | (rng.next() & 1023);
            let m = ((bits & 1023) as i128 + 1024) << (e - 10);
            (bits as u16, if bits >> 15 == 1 { -m } else { m })
        };
        let x: Vec<_> = (0..k).map(|_| half()).collect();
        let w: Vec<_> = (0..k).map(|_| half()).collect();
        let bytes = |v: &[(u16, i128)]| -> Vec<u8> { v.iter().flat_map(|p| p.0.to_le_bytes()).collect() };
        // Unit 2^-30.
        let s: i128 = x.iter().zip(&w).map(|(a, b)| a.1 * b.1).sum();
        let a: i128 = x.iter().zip(&w).map(|(a, b)| (a.1 * b.1).abs()).sum();
        let exact = s as f64 / 2f64.powi(30);
        // An output a few units in the last place away from the exact sum.
        let mag = exact.abs().max(2f64.powi(-14));
        let e = (mag.log2().floor() as i32).min(15);
        let m = (mag / 2f64.powi(e - 10)) as i128 + (rng.next() % 9) as i128 - 4;
        let m = m.clamp(1024, 2047);
        let y_bits = (u32::from(exact < 0.0) << 15) | ((e + 15) as u32) << 10 | (m - 1024) as u32;
        let y = if exact < 0.0 { -1 } else { 1 } * (m << (e - 10 + 30));
        let (p, d) = (1i128 << c.store_bits, 1i128 << ACC_BITS);
        let floor = 1i128 << (30 - i32::from(c.floor_exp));
        let want = d * s.abs() + 2 * (p + 1) * (i128::from(c.depth) * a) + p * d * floor < p * d * (y - s).abs();
        assert_eq!(outside_radius(&c, &bytes(&x), &bytes(&w), ONE, ONE, y_bits), Some(want));
        if want { outside += 1 } else { inside += 1 }
    }
    assert!(inside > 400 && outside > 400, "{inside} inside, {outside} outside");
}

#[test]
fn extreme_exponents_fit_and_non_finite_values_are_classified() {
    let k = MAX_HOP_K as usize;
    let c = RoundingContract::any_order(fmt::BF16, fmt::BF16, fmt::BF16, MAX_HOP_K);
    let fill = |b: u16| -> Vec<u8> { (0..k).flat_map(|_| b.to_le_bytes()).collect() };
    let (max, tiny, inf, nan) = (0x7F7Fu16, 0x0001u16, 0x7F80u32, 0x7FC0u32);
    let (f_max, f_tiny) = (f32::MAX.to_bits(), 1u32);
    // The widest spreads of sum, output, scale and floor stay inside the accumulator.
    for (x, w, s, y, want) in [
        (max, max, f_max, 0u32, Some(true)),
        (max, max, f_max, 0x0001, Some(true)),
        (tiny, tiny, f_tiny, u32::from(max), Some(true)),
        (tiny, tiny, f_tiny, 0, Some(false)),
        (max, tiny, ONE, 0, Some(true)),
        // A sum past the format's range may overflow in an honest kernel; a small one may not.
        (max, max, ONE, inf, None),
        (0x3F80, 0x3F80, ONE, inf, Some(true)),
        (0x3F80, 0x3F80, ONE, nan, Some(true)),
        (0x3F80, 0x3F80, f_max, nan, None),
        // A non-finite operand or scale decides nothing.
        (0x7F80, 0x3F80, ONE, nan, None),
        (0x3F80, 0x7FC0, ONE, 0, None),
        (0x3F80, 0x3F80, f32::INFINITY.to_bits(), 0, None),
    ] {
        assert_eq!(outside_radius(&c, &fill(x), &fill(w), s, s, y), want, "{x:#x} {w:#x} {s:#x} {y:#x}");
    }
    // Zero operands are exact for every column: nothing to convict (the lineage has to be charged).
    assert_eq!(outside_radius(&c, &fill(0), &fill(max), ONE, ONE, 0), Some(false));
}

/// How much of a cheaper computation each contract sees, on Gaussian operands: weights cut to one mantissa
/// bit, `BF16` operands.
#[test]
fn a_tiled_contract_keeps_its_power_at_width() {
    let mut rng = Lcg(21);
    for k in [1024usize, 4096, 16384] {
        let any = RoundingContract::any_order(fmt::BF16, fmt::FP8_E4M3, fmt::BF16, k as u32);
        let tiled = RoundingContract::tiled(fmt::BF16, fmt::FP8_E4M3, fmt::BF16, k as u32, 64);
        assert!(tiled.valid_for(k as u32) && any.valid_for(k as u32));
        let (trials, mut seen) = (60, [0; 2]);
        for _ in 0..trials {
            let x = bf16_vec(&mut rng, k, 1.0);
            let w: Vec<u8> = (0..k).map(|_| to_e4m3(rng.normal() * 4.0)).collect();
            let served = |mask: u8| {
                let w: Vec<f32> = w.iter().map(|b| from_e4m3(b & mask)).collect();
                u32::from(to_bf16(dot32(&x, &w, Order::Lanes(64)) * 0.01))
            };
            let xb = bf16_bytes(&x);
            let judge = |c, y| outside_radius(c, &xb, &w, ONE, 0.01f32.to_bits(), y).unwrap();
            assert!(!judge(&tiled, served(0xFF)) && !judge(&any, served(0xFF)));
            for (n, c) in seen.iter_mut().zip([&any, &tiled]) {
                *n += usize::from(judge(c, served(0xFC)));
            }
        }
        std::println!("K = {k}: any order convicts {} of {trials}, 64 lanes {}", seen[0], seen[1]);
        assert!(seen[1] * 10 >= trials * 9, "K = {k}: {seen:?}");
    }
}

struct Instance {
    contract: RoundingContract,
    k: usize,
    n: usize,
    rows: Vec<Scaled>,
    cols: Vec<Scaled>,
}

fn instance(t: usize, k: usize, n: usize, seed: u64) -> Instance {
    let mut rng = Lcg(seed);
    let salt = |rng: &mut Lcg| sha256(&[&rng.next().to_le_bytes()]);
    let rows = (0..t)
        .map(|_| Scaled { data: bf16_bytes(&bf16_vec(&mut rng, k, 1.0)), scale: 1.0, salt: salt(&mut rng) })
        .collect();
    let cols = (0..n)
        .map(|_| Scaled {
            data: (0..k).map(|_| to_e4m3(rng.normal() * 4.0)).collect(),
            scale: 0.01 + (rng.next() % 100) as f32 / 9000.0,
            salt: salt(&mut rng),
        })
        .collect();
    let contract = RoundingContract::any_order(fmt::BF16, fmt::FP8_E4M3, fmt::BF16, k as u32);
    Instance { contract, k, n, rows, cols }
}

/// What an engine serving `cols` writes for `rows`.
fn serve(rows: &[Scaled], cols: &[Scaled], order: Order) -> Vec<Vec<u8>> {
    let x32 = |r: &Scaled| -> Vec<f32> {
        r.data.chunks(2).map(|b| from_bf16(u16::from_le_bytes([b[0], b[1]]))).collect()
    };
    let w32: Vec<Vec<f32>> = cols.iter().map(|c| c.data.iter().map(|b| from_e4m3(*b)).collect()).collect();
    rows.iter()
        .map(|r| {
            let x = x32(r);
            let ys = w32.iter().zip(cols).map(|(w, c)| dot32(&x, w, order) * c.scale);
            ys.flat_map(|y| to_bf16(y).to_le_bytes()).collect()
        })
        .collect()
}

impl Instance {
    fn commit(&self, y: &[Vec<u8>]) -> (HopStatement, Outputs) {
        let out = Outputs::commit(fmt::BF16, y, |i| sha256(&[b"y", &i.to_le_bytes()]));
        let st = HopStatement {
            contract: self.contract,
            dim_k: self.k as u32,
            dim_n: self.n as u32,
            rows: self.rows.len() as u32,
            column_root: column_tree(&self.cols).root(),
            x_in_root: row_tree(&self.rows).root(),
            y_out_root: out.tree.root(),
        };
        (st, out)
    }

    fn open(&self, out: &Outputs, t: usize, j: usize) -> Vec<u8> {
        let (xt, wt) = (row_tree(&self.rows), column_tree(&self.cols));
        build_opening(self.n as u32, t as u32, j as u32, &self.rows[t], &xt, &self.cols[j], &wt, out).unwrap()
    }
}

#[test]
fn a_tampered_cell_and_a_swapped_model_are_proven_and_honest_cells_are_not() {
    // 200 columns: the second tile is short.
    let inst = instance(3, 256, 200, 0xD5EE);
    for order in [Order::Forward, Order::Lanes(64)] {
        let (st, out) = inst.commit(&serve(&inst.rows, &inst.cols, order));
        for (t, j) in [(0, 0), (1, 127), (2, 128), (2, 199)] {
            assert_eq!(verify_hop_fault(sha256, &st, &inst.open(&out, t, j)), Err(HopError::WithinRadius));
        }
    }

    // One cell is off by a few percent.
    let mut y = serve(&inst.rows, &inst.cols, Order::Forward);
    let (t, j) = (1usize, 141usize);
    let cell = u16::from_le_bytes([y[t][2 * j], y[t][2 * j + 1]]) + 8;
    y[t][2 * j..2 * j + 2].copy_from_slice(&cell.to_le_bytes());
    let (st, out) = inst.commit(&y);
    let opening = inst.open(&out, t, j);
    let fault = HopFault { row_t: t as u32, col_j: j as u32, y_bits: u32::from(cell) };
    assert_eq!(verify_hop_fault(sha256, &st, &opening), Ok(fault));
    assert_eq!(verify_hop_fault(sha256, &st, &inst.open(&out, t, j + 1)), Err(HopError::WithinRadius));

    // Evidence altered anywhere authenticates nothing.
    let (d_x, d_w, d_y) = (tree_depth(3), tree_depth(200), tree_depth(6));
    let paths = OPENING_HEAD;
    let tile = paths + 32 * (d_x + d_w + d_y);
    let col = tile + 2 * 72;
    for (at, want) in [
        (0, HopError::InvalidYProof),
        (4, HopError::InvalidColumnProof),
        (8, HopError::InvalidXProof),
        (12, HopError::InvalidColumnProof),
        (16, HopError::InvalidXProof),
        (48, HopError::InvalidColumnProof),
        (80, HopError::InvalidYProof),
        (paths, HopError::InvalidXProof),
        (paths + 32 * d_x, HopError::InvalidColumnProof),
        (paths + 32 * (d_x + d_w), HopError::InvalidYProof),
        (tile, HopError::InvalidYProof),
        (col, HopError::InvalidColumnProof),
        (col + 256, HopError::InvalidXProof),
        (opening.len() - 1, HopError::InvalidXProof),
    ] {
        let mut altered = opening.clone();
        altered[at] ^= 1;
        assert_eq!(verify_hop_fault(sha256, &st, &altered), Err(want), "byte {at}");
    }
    assert_eq!(verify_hop_fault(sha256, &st, &opening[1..]), Err(HopError::InvalidStatement));
    assert_eq!(verify_hop_fault(sha256, &st, &opening[..opening.len() - 1]), Err(HopError::Malformed));
    let mut long = opening.clone();
    long.push(0);
    assert_eq!(verify_hop_fault(sha256, &st, &long), Err(HopError::Malformed));

    // Another model's weights: nearly every cell convicts. Weights cut to one mantissa bit: most do.
    let other = instance(3, 256, 200, 77);
    let coarse: Vec<Scaled> = inst.cols.iter().map(|c| {
        Scaled { data: c.data.iter().map(|b| b & 0xFC).collect(), ..c.clone() }
    }).collect();
    for (cols, least) in [(&other.cols, 95), (&coarse, 80)] {
        let (st, out) = inst.commit(&serve(&inst.rows, cols, Order::Forward));
        let convicted = (0..100).filter(|j| verify_hop_fault(sha256, &st, &inst.open(&out, 0, *j)).is_ok());
        let convicted = convicted.count();
        assert!(convicted >= least, "{convicted} of 100");
    }
}

#[test]
fn receipt_payload_and_registered_matrix() {
    let inst = instance(2, 128, 128, 9);
    let (st, out) = inst.commit(&serve(&inst.rows, &inst.cols, Order::Forward));
    let root = matrix_root(sha256, &inst.contract, 128, 128, &st.column_root);
    let receipt = HopReceipt {
        tab: [1; 32],
        worker: [2; 32],
        model_id: 7,
        layer_idx: 1,
        rows: 2,
        seq: 3,
        issued_slot: 100,
        fee: 5,
        contract: inst.contract,
        x_in_root: st.x_in_root,
        y_out_root: st.y_out_root,
        mldsa44_pk_hash: [6; 32],
    };
    assert_eq!(HopReceipt::decode(&receipt.encode()), Some(receipt));
    let entry = |i: u32, r: [u8; 32]| ManifestEntry { matrix_idx: i, dim_k: 128, dim_n: 128, matrix_ptq1_root: r };
    let entries = [entry(0, [8; 32]), entry(1, root), entry(2, [9; 32])];
    let (manifest, path) = manifest_tree(sha256, &entries, 1).unwrap();
    let opening = inst.open(&out, 0, 0);
    let payload = build_payload(&receipt, &[4; 32], Some((&entries[1], &path)), &st.column_root, &opening);
    let ev = HopEvidence::split(&payload, 3).unwrap();
    assert_eq!((ev.receipt, ev.opening), (receipt, &opening[..]));
    assert_eq!(ev.statement(sha256, 3, &manifest, (0, 0)), Ok(st));
    assert_eq!(ev.statement(sha256, 3, &[1; 32], (0, 0)), Err(HopError::InvalidMatrix));

    // A receipt that signs itself a wider radius, or names another matrix, is not the registered one.
    let wide = RoundingContract { store_bits: 7, ..inst.contract };
    for changed in [HopReceipt { contract: wide, ..receipt }, HopReceipt { layer_idx: 2, ..receipt }] {
        let ev = HopEvidence { receipt: changed, ..ev };
        assert_eq!(ev.statement(sha256, 3, &manifest, (0, 0)), Err(HopError::InvalidMatrix));
    }
    assert!(receipt.client_accepts(&[1; 32], &inst.contract, 90, 105, 10));
    assert!(!HopReceipt { contract: wide, ..receipt }.client_accepts(&[1; 32], &inst.contract, 90, 105, 10));
    assert!(!receipt.client_accepts(&[1; 32], &inst.contract, 101, 105, 10));

    // A model of one matrix carries no manifest.
    let single = HopReceipt { layer_idx: 0, ..receipt };
    let payload = build_payload(&single, &[4; 32], None, &st.column_root, &opening);
    let ev = HopEvidence::split(&payload, 1).unwrap();
    assert_eq!(ev.statement(sha256, 1, &root, (128, 128)), Ok(st));
    assert_eq!(HopEvidence::split(&build_payload(&single, &[0; 32], None, &st.column_root, &[]), 1), None);

    let d = |g: u8, p: u8| receipt.digest_in(sha256, &DeploymentDomain::new([p; 32], [g; 32]));
    assert!(d(1, 1) != d(2, 1) && d(1, 1) != d(1, 2));

    // Contracts too loose to detect anything are not judged.
    let c = inst.contract;
    assert!(c.valid_for(128));
    assert!(!RoundingContract { depth: 1000, ..c }.valid_for(128));
    assert!(!RoundingContract { store_bits: 3, ..c }.valid_for(128));
    assert!(!RoundingContract { floor_exp: 4, ..c }.valid_for(128));
}
