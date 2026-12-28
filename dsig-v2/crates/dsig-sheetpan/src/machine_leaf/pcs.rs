// SPDX-License-Identifier: AGPL-3.0-or-later
//! The single-claim Common128 opening after the bank reduction.
//!
//! All positions below are in the receiver's fixed transcript. The same
//! coefficients enter the last sum-check equation and all 45 path checks.
//! A field element is three GF64 scalars. Only scalar multiplication in
//! the last codeword evaluation uses a packed vector in the quintic basis.
use super::*;
use crate::lean_piece::Template;

const ROUNDS: usize = LANES + 64 * 3;
const FINAL: usize = ROUNDS + 8 * 12 + 4; // four-word inner root after round six
const TAIL: usize = FINAL + 129 * 3;
const _: () = assert!(TAIL + 7 * 6 + 1 == ABSORBED);

// 64 lanes in the high quarter of leafrows. Each lane holds one residue
// modulo 64 of the 192 Frobenius exponents and one column of the transpose.
const FIRST: usize = 192;
const WIDTH: usize = 512;
const _: () = assert!((FIRST + 64) * WIDTH == 1 << (VARS - 9));
type Query = ([usize; 12], T);

fn slots(lane: usize, col: usize) -> T {
    std::array::from_fn(|j| lane * WIDTH + col + j)
}

// Witness for the links and six butterfly rounds of MachinePcs.transpose.
// The final three words of each column are at slot 12.
fn transpose(words: &mut [u64]) {
    let base = FIRST * WIDTH * 8;
    for i in 0..64 {
        for j in 0..3 {
            words[base + i * 4096 + j] = words[message(LANES + 3 * i + j)];
        }
    }
    for (k, sh) in [32, 16, 8, 4, 2, 1].into_iter().enumerate() {
        let mask = u64::MAX / ((1u64 << sh) + 1);
        for j in 16 * k..16 * k + 3 {
            for i in 0..32 {
                let from = base + 4096 * i + j;
                let to = base + 8192 * i + j + 16;
                let (l, r) = (words[from], words[from + 32 * 4096]);
                let d = ((l >> sh) ^ r) & mask;
                words[from + 8] = d;
                words[to] = l ^ (d << sh);
                words[to + 4096] = r ^ d;
            }
        }
    }
}

// A multiplicative scan needs its incoming value before the six product
// rows can be assigned in parallel across the lanes. Fill only those inputs.
// The template checks each boundary and step, and assigns the additive scan.
fn scan_inputs(b: &mut Builder<'_>, alpha: T) {
    let alpha = BinExt192(alpha.map(|s| GF2_64(b.words[8 * s])));
    let store = |b: &mut Builder<'_>, i, col, acc: BinExt192| {
        for (s, v) in slots(FIRST + i, col).into_iter().zip(acc.0) {
            b.write(s, E::from_gf64(v));
        }
    };
    for j in 0..3 {
        let mut acc = BinExt192::ZERO;
        for i in (0..64).rev() {
            store(b, i, 13 + 12 * j, acc);
            let coef = b.words[8 * ((FIRST + i) * WIDTH + 12) + j];
            acc = acc * alpha ^ BinExt192::from_gf64(GF2_64(coef));
        }
    }
    let mut x = GF2_64(2);
    let shifts: [_; 64] = std::array::from_fn(|_| {
        let v = alpha ^ BinExt192::from_gf64(x);
        x = x.square();
        v
    });
    let (mut left, mut right) = (BinExt192::ONE, BinExt192::ONE);
    for i in 0..64 {
        store(b, i, 51, left);
        store(b, 63 - i, 60, right);
        left = left * shifts[i];
        right = right * shifts[63 - i];
    }
}

// The cubic trace-dual basis is (1,Z²,Z). The three rows are its
// conjugates. Only the basis is conjugated, never the alpha powers.
fn dual_y(b: &mut Builder<'_>, a64: T) -> [T; 3] {
    let a128 = b.mul(a64, a64);
    let one = b.const_t([1, 0, 0]);
    let y = b.const_t([0, 1, 0]);
    let z = b.const_t([0, 0, 1]);
    let yz = b.const_t([0, 1, 1]);
    [(z, y), (yz, z), (y, yz)].map(|(u, v)| {
        let x = b.mul(a64, u);
        let y = b.mul(a128, v);
        let sum = b.add(x, y);
        b.add(one, sum)
    })
}

// Like fold_challenge and sumcheck_challenge, with c1 determined by
// q(0) + q(1) = claim. The inner root and coefficients have already
// been absorbed by the Base tape before their respective challenges.
fn rounds(b: &mut Builder<'_>, mut claim: T, coins: [T; 15]) -> T {
    for (i, r) in coins.into_iter().enumerate() {
        let at = if i < 8 {
            ROUNDS + 12 * i + if i >= 6 { 4 } else { 0 }
        } else {
            TAIL + 6 * (i - 8)
        };
        let c0 = b.msg(at);
        let c2 = b.msg(at + 3);
        let c1 = b.add(claim, c2);
        let rc2 = b.mul(r, c2);
        let h = b.add(c1, rc2);
        let rh = b.mul(r, h);
        claim = b.add(c0, rh);
        if i < 8 {
            let e0 = b.msg(at + 6);
            let e1 = b.msg(at + 9);
            let beta = b.draw(BLOCKS + 1 + i, 3);
            let re1 = b.mul(r, e1);
            let e = b.add(e0, re1);
            let mix = b.mul(beta, e);
            claim = b.add(claim, mix);
        }
    }
    claim
}

// Evaluating monomial coefficients directly is the multilinear
// evaluation of their hypercube_monomial_transform. The high coefficient
// is absent here and is required in every query below.
fn low_mle(b: &mut Builder<'_>, coeff: &[T; 129], coins: [T; 15]) -> T {
    let mut v = coeff[..128].to_vec();
    for &r in &coins[8..] {
        for i in 0..v.len() / 2 {
            let p = b.mul(v[2 * i + 1], r);
            v[i] = b.add(v[2 * i], p);
        }
        v.truncate(v.len() / 2);
    }
    v[0]
}

// Registration passes slot addresses only. Each query ordinal has its own
// wires, including repeated positions. The strides and coset are fixed in Lean.
fn columns(
    b: &mut Builder<'_>,
    template: &Template,
    alpha: T,
    dual: [T; 3],
    z: [T; 15],
    coins: [T; 15],
    queries: &[Query; 45],
) -> Result<(), String> {
    let p = &b.shape.params;
    if (p.word_vars, p.log_inv_rate, p.domain_offset) != (15, 5, 1 << 20) {
        return Err("Machine PCS coset".into());
    }
    let (bits, value) = queries[0];
    for (i, &(bs, v)) in queries.iter().enumerate() {
        if bs != bits.map(|s| s + WIDTH * i) || v != value.map(|s| s + WIDTH * i) {
            return Err("Machine query stride".into());
        }
    }
    let mut params = vec![0];
    for t in [alpha].into_iter().chain(dual).chain(z).chain(coins) {
        params.extend(t.map(|s| s as u64));
    }
    params.extend(bits.map(|s| s as u64));
    params.extend(value.map(|s| s as u64));
    transpose(b.words);
    scan_inputs(b, alpha);
    template.piece(&params)?.install_local(b.layout, b.seg, b.words, b.spec)
}

fn query_evaluations(b: &mut Builder<'_>, template: &Template, coeff: &[T; 129]) -> Result<(), String> {
    let pack = b.alloc(129 * 2);
    let base = b.alloc(45 * 128 + 127);
    if base == 0 {
        return Err(format!("Machine PCS query slots past scalar capacity at {}", b.next));
    }
    let mut params = vec![1, pack as u64, base.div_ceil(128) as u64];
    params.extend(coeff.iter().flatten().map(|&s| s as u64));
    template.piece(&params)?.install_local(b.layout, b.seg, b.words, b.spec)
}

pub(super) fn install(
    b: &mut Builder<'_>,
    reduced: &mask::Reduced,
    bank: (T, T),
    queries: &[Query; 45],
) -> Result<(), String> {
    let eta = b.draw(BLOCKS, 0);
    let alpha = b.draw(BLOCKS, 3);
    let coins = std::array::from_fn(|i| b.draw(BLOCKS + 1 + i, 0));
    // UniformPlan::code_point keeps six bit coordinates (ring_rows)
    // and rotates the last six word coordinates before the other nine.
    let z = std::array::from_fn(|i| reduced.point[6 + (i + 9) % 15]);
    let a64 = (0..6).fold(alpha, |x, _| b.mul(x, x));
    let dual = dual_y(b, a64);
    let template = Template::decode(include_bytes!("../../descriptors/machine_pcs.spg"))?;
    columns(b, &template, alpha, dual, z, coins, queries)?;
    let limbs = [22, 34, 46].map(|s| slots(FIRST, s));
    let w = slots(FIRST + 63, 402);

    let mut sigma = limbs[2];
    for k in [1, 0] {
        let v = b.mul(sigma, a64);
        sigma = b.add(limbs[k], v);
    }
    let extra = b.mul(eta, bank.0);
    let start = b.add(sigma, extra);
    let last = rounds(b, start, coins);
    let coeff = std::array::from_fn(|i| b.msg(FINAL + 3 * i));
    let low = low_mle(b, &coeff, coins);
    let extra = b.mul(eta, bank.1);
    let combined = b.add(w, extra);
    let expected = b.mul(low, combined);
    b.eq(last, expected);
    query_evaluations(b, &template, &coeff)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{
        BinPcsParams, Destination,
        pcs::{RingFrobCoeffs, WordClaim, final_codeword, powers_alpha, uniform::UniformPlan},
        pcs_plan::hiding_plans,
        poly::mle_eval,
    };
    use dsig_field::rng::SplitMix64;
    use dsig_slab::Bits;

    // An isolated arithmetic differential. Supply challenges directly and
    // solve for only the last c0. The wallet gate supplies the actual proof,
    // hash paths, reduced point, bank and Fiat-Shamir draws together.
    #[test]
    fn pcs_claim_and_all_query_rows_match_native() {
        let row = hiding_plans(21, BinTarget::Common128, Destination::Chain)
            .find(|p| p.folds == [6, 2])
            .unwrap();
        let params = BinPcsParams::from_row(row)
            .unwrap()
            .with_encoding(OpeningEncoding::CanopyPaths);
        let plan = UniformPlan::from_params(params.clone(), 16).unwrap();
        let shape = machine::Shape {
            params,
            header: vec![],
            public_at: PUBLIC_AT,
            products: vec![],
            linear: vec![],
            wiring: vec![],
            public_runs: vec![],
            tiling: vec![],
            bank: vec![],
        };
        let layout = Layout::new(&[("leafrows", VARS)]).unwrap();
        let mut rng = SplitMix64::new(0x12c5);
        for at_root in [false, true] {
            let mut inputs = vec![0; layout.words()];
            for i in LANES..ABSORBED {
                inputs[message(i)] = rng.next_u64();
            }
            for block in BATCH..POW {
                for j in 0..6 {
                    inputs[draw(block, j)] = rng.next_u64();
                }
            }
            if at_root {
                for (j, v) in [2, 0, 0].into_iter().enumerate() {
                    inputs[draw(94, 3 + j)] = v;
                }
            }
            let msg = |i: usize| BinExt192(std::array::from_fn(|j| GF2_64(inputs[message(i + j)])));
            let coin = |i: usize, j: usize| BinExt192(std::array::from_fn(|k| GF2_64(inputs[draw(i, j + k)])));
            let (eta, alpha) = (coin(94, 0), coin(94, 3));
            let pows = powers_alpha(alpha);
            let z = plan.code_point(&(72..93).map(|i| coin(i, 0)).collect::<Vec<_>>());
            let r: Vec<_> = (95..110).map(|i| coin(i, 0)).collect();
            let mut sample = || BinExt192(std::array::from_fn(|_| GF2_64(rng.next_u64())));
            let wc = WordClaim {
                value: sample(),
                terms: vec![(137, sample()), (31031, sample())],
            };
            let bank = [wc.value, wc.mle(&r)];
            let mut claim = eta * bank[0];
            for (k, &p) in pows.iter().enumerate() {
                let column = (0..64).fold(0, |v, u| v | (((msg(738 + 3 * u).0[k / 64].0 >> (k % 64)) & 1) << u));
                claim ^= p.mul_gf64(GF2_64(column));
            }
            let mut off = 930;
            for (i, &x) in r.iter().enumerate() {
                if i == 6 {
                    off += 4;
                }
                if i == 8 {
                    off += 129 * 3;
                }
                claim = msg(off) ^ claim * x ^ msg(off + 3) * (x.square() ^ x);
                off += 6;
                if i < 8 {
                    claim ^= coin(95 + i, 3) * (msg(off) ^ x * msg(off + 3));
                    off += 6;
                }
            }
            assert_eq!(off, 1459);
            let coeff: Vec<_> = (0..129).map(|i| msg(1030 + 3 * i)).collect();
            let code = final_codeword(&shape.params, &coeff, &shape.params.subspaces(16));
            let mut cube = coeff[..128].to_vec();
            for i in 0..7 {
                for k in 0..128 {
                    if k & (1 << i) != 0 {
                        let a = cube[k ^ (1 << i)];
                        cube[k] ^= a;
                    }
                }
            }
            let weight = RingFrobCoeffs::new(&pows).eval(&r, &z[6..], BinExt192::ONE);
            let wanted = mle_eval(&cube, &r[8..]) * (weight ^ eta * bank[1]);
            for (j, limb) in (claim ^ wanted).0.into_iter().enumerate() {
                inputs[message(1453 + j)] ^= limb.0;
            }
            let queries: [Query; 45] = std::array::from_fn(|i| {
                // The two last queries share an index but have separate wires.
                let pos = if i >= 43 { 4095 } else { (i * 109) % 4096 };
                let base = 2048 + i * 512;
                let bits = std::array::from_fn(|j| base + 258 + j);
                let val = std::array::from_fn(|j| base + 270 + j);
                for (j, s) in bits.into_iter().enumerate() {
                    inputs[8 * s] = ((pos >> j) & 1) as u64;
                }
                for j in 0..3 {
                    inputs[8 * val[j]] = code[pos].0[j].0;
                }
                (bits, val)
            });

            // Refill every internal wire for each changed input. A stale
            // intermediate or copy constraint cannot explain the failures.
            let run = |change: Option<usize>| {
                let mut words = inputs.clone();
                if let Some(i) = change {
                    words[i] ^= 1;
                }
                let mut spec = test_spec();
                let mut b = Builder::new(&shape, &layout, SegId(0), &mut words, &mut spec);
                let point = std::array::from_fn(|i| b.draw(72 + i, 0));
                let reduced = mask::Reduced {
                    point,
                    value: b.msg(735),
                    queries: vec![],
                };
                let [value, mle] = bank.map(|v| b.const_t(v.0.map(|x| x.0)));
                let before = b.next;
                install(&mut b, &reduced, (value, mle), &queries).unwrap();
                if change.is_none() {
                    assert_eq!(b.spec.link_ranges.len(), 2);
                    assert_eq!(b.spec.word_regions[0].rows.len(), 54);
                    let counts: Vec<_> = b.spec.binext_regions.iter().map(|r| r.rows.len()).collect();
                    assert_eq!(counts, [527, 258, 129]);
                    eprintln!("Machine PCS scalar slots {}", b.next - before);
                }
                b.finish().unwrap();
                spec.validate(&layout).unwrap();
                spec.check_witness(
                    &Bits {
                        layout: &layout,
                        words: &words,
                    },
                    &[],
                )
            };
            run(None).unwrap();
            if !at_root {
                for i in [
                    message(739),
                    draw(87, 2),
                    message(938),
                    draw(101, 4),
                    message(1456),
                    message(1031),
                    message(1414),
                    8 * queries[44].0[10],
                    8 * queries[44].1[2],
                ] {
                    assert!(run(Some(i)).unwrap_err().contains("binext_region"), "word {i}");
                }
            }
        }
    }
}
