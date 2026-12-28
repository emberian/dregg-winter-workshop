// SPDX-License-Identifier: AGPL-3.0-or-later
//! The single-claim Common128 opening after the bank reduction.
//!
//! All positions below are in the receiver's fixed transcript. The same
//! coefficients enter the last sum-check equation and all 45 path checks.
//! A field element is three GF64 scalars. Only scalar multiplication in
//! the last codeword evaluation uses a packed vector in the quintic basis.
use super::*;
use crate::structured::{LaneRef, LinkRangeRule, StructWordTerm as U};
use dsig_slab::word_ops::ShiftOp;

const ROUNDS: usize = LANES + 64 * 3;
const FINAL: usize = ROUNDS + 8 * 12 + 4; // four-word inner root after round six
const TAIL: usize = FINAL + 129 * 3;
const _: () = assert!(TAIL + 7 * 6 + 1 == ABSORBED);

// 64 lanes in the high quarter of leafrows. Each lane holds one residue
// modulo 64 of the 192 Frobenius exponents and one column of the transpose.
const FIRST: usize = 192;
const WIDTH: usize = 512;
const _: () = assert!((FIRST + 64) * WIDTH == 1 << (VARS - 9));
type Triple = [Lin; 3];
type Query = ([usize; 12], T);

fn fixed(slot: usize, bits: usize) -> Lin {
    Lin::zero().with_term(RowBinExtTerm::fixed(
        (slot % (1 << bits)) as u32,
        0,
        (slot >> bits) as u32,
    ))
}

fn plus(a: &Triple, b: &Triple) -> Triple {
    std::array::from_fn(|i| a[i].xor_with(&b[i]))
}

fn one() -> Triple {
    [Lin::constant(E::ONE), Lin::zero(), Lin::zero()]
}

fn broadcast(t: T) -> Triple {
    t.map(|s| fixed(s, 9))
}

// Use the same affine evaluator as the structured receiver. This only fills
// destinations. Every destination has an equation with the same operands.
fn fill(reg: &mut RowBinExtRegion, words: &mut [u64], start: usize, count: usize, dst: u32, [a, b, c]: Triple) {
    let sv = reg.slot_vars;
    for lane in start..start + count {
        let val = |l: &Lin| RowBinExtRegion::eval_lin_words(l, words, sv, lane);
        let x = (val(&a) * val(&b)) ^ val(&c);
        RowBinExtRegion::write_slot(words, sv, lane, dst as usize, x);
    }
    reg.push_mul(start, count, a, b, c.with_same(dst));
}

struct Columns<'a> {
    words: &'a mut [u64],
    reg: RowBinExtRegion,
    next: u32,
}

impl Columns<'_> {
    fn reserve(&mut self, n: u32) -> u32 {
        let at = self.next;
        self.next += n;
        assert!(self.next <= WIDTH as u32);
        at
    }

    fn gate(&mut self, n: usize, a: Lin, b: Lin, c: Lin) -> Lin {
        let s = self.reserve(1);
        fill(&mut self.reg, self.words, FIRST, n, s, [a, b, c]);
        Lin::same(s)
    }

    // Six GF64 products in Z³ + Z + 1, keeping the sums linear.
    fn mul(&mut self, a: &Triple, b: &Triple) -> Triple {
        let [x, y, z, xy, xz, yz] = [(0usize, 0usize), (1, 1), (2, 2), (0, 1), (0, 2), (1, 2)].map(|(i, j)| {
            let sum = |v: &Triple| if i == j { v[i].clone() } else { v[i].xor_with(&v[j]) };
            self.gate(64, sum(a), sum(b), Lin::zero())
        });
        [
            x.xor_with(&y).xor_with(&z).xor_with(&yz),
            x.xor_with(&xy).xor_with(&yz),
            x.xor_with(&y).xor_with(&xz),
        ]
    }

    // Exclusive scan. The boundary is fixed even if the multiplier vanishes.
    // Return affine expressions for both the incoming and outgoing accumulator.
    fn scan(&mut self, reverse: bool, init: Triple, factor: Option<&Triple>, add: &Triple) -> (Triple, Triple) {
        let s = self.reserve(3);
        let cols = [s, s + 1, s + 2];
        let start = FIRST + if reverse { 63 } else { 0 };
        let step = if reverse { -1 } else { 1 };
        let mut acc = init
            .each_ref()
            .map(|v| RowBinExtRegion::eval_lin_words(v, self.words, 9, start));
        for k in 0..64 {
            let l = FIRST + if reverse { 63 - k } else { k };
            for j in 0..3 {
                RowBinExtRegion::write_slot(self.words, 9, l, cols[j] as usize, acc[j]);
            }
            let eval = |v: &Lin| RowBinExtRegion::eval_lin_words(v, self.words, 9, l);
            let c = add.each_ref().map(eval);
            acc = match factor {
                Some(f) => result(c, products(acc, [E::ZERO; 3], f.each_ref().map(eval))),
                None => std::array::from_fn(|j| acc[j] ^ c[j]),
            };
        }
        let input = cols.map(Lin::same);
        let p = match factor {
            Some(f) => self.mul(&input, f),
            None => input,
        };
        for j in 0..3 {
            self.reg.push_lin(start, 1, init[j].clone().with_same(cols[j]));
            self.reg.push_lin(
                FIRST + usize::from(reverse),
                63,
                p[j].xor_with(&add[j])
                    .with_term(RowBinExtTerm::shifted(cols[j], 0, step)),
            );
        }
        (cols.map(Lin::same), plus(&p, add))
    }

    // Materialize a single lane for the scalar builder.
    fn output(&mut self, lane: usize, x: Triple) -> T {
        let s = self.reserve(3);
        std::array::from_fn(|j| {
            let dst = s + j as u32;
            fill(
                &mut self.reg,
                self.words,
                lane,
                1,
                dst,
                [Lin::zero(), Lin::zero(), x[j].clone()],
            );
            lane * WIDTH + dst as usize
        })
    }

    fn conjugates(&mut self, input: Lin) -> Lin {
        let s = self.reserve(1);
        fill(
            &mut self.reg,
            self.words,
            FIRST,
            1,
            s,
            [Lin::zero(), Lin::zero(), input],
        );
        let prev = Lin::zero().with_term(RowBinExtTerm::shifted(s, 1, -1));
        fill(
            &mut self.reg,
            self.words,
            FIRST + 1,
            63,
            s,
            [Lin::zero(), Lin::zero(), prev],
        );
        Lin::same(s)
    }
}

// The bit at (u, k) in a limb of the 64 lane messages contributes X^u
// to column k. Six butterfly rounds, as in transition/wrap/sumcheck.rs.
// The two links read even and odd lanes at the exact absorption addresses.
fn transpose(b: &mut Builder<'_>) -> u32 {
    let mut reg = StructWordRegion::new(b.seg, VARS - 6 - 12, 12);
    let base = FIRST * WIDTH * 8;
    for parity in 0..2 {
        let src = message(LANES + 3 * parity);
        b.spec.link_ranges.push(LinkRangeRule {
            src_seg: b.seg,
            src_word_base: src,
            src_stride_log: 7,
            dst_seg: b.seg,
            dst_word_base: base + parity * 4096,
            dst_stride_log: 13,
            count: 32,
            word_pairs: vec![(0, 0), (8, 1), (16, 2)],
        });
        for i in 0..32 {
            for j in 0..3 {
                b.words[base + (2 * i + parity) * 4096 + j] = b.words[src + 128 * i + 8 * j];
            }
        }
    }
    for (k, sh) in [32u8, 16, 8, 4, 2, 1].into_iter().enumerate() {
        let mask = u64::MAX / ((1u64 << sh) + 1);
        let a = 16 * k as u32;
        for j in a..a + 3 {
            let right = U::shifted(j, ShiftOp::Id, 32);
            let diff = j + 8;
            let out = j + 16;
            reg.push_and(
                FIRST,
                32,
                Word::zero().with_term(U::same(j, ShiftOp::Srl(sh))).with_term(right),
                Word::from_const(mask),
                Word::same(diff),
            );
            reg.push_xor(
                FIRST,
                32,
                Word::same(j)
                    .with_term(U::same(diff, ShiftOp::Sll(sh)))
                    .with_term(U::child(out, ShiftOp::Id, -(FIRST as i32))),
            );
            reg.push_xor(
                FIRST,
                32,
                Word::same(diff)
                    .with_term(right)
                    .with_term(U::child(out, ShiftOp::Id, 1 - FIRST as i32)),
            );
            for i in 0..32 {
                let from = base + 4096 * i + j as usize;
                let to = base + 8192 * i + out as usize;
                let (l, r) = (b.words[from], b.words[from + 32 * 4096]);
                let d = ((l >> sh) ^ r) & mask;
                b.words[from + 8] = d;
                b.words[to] = l ^ (d << sh);
                b.words[to + 4096] = r ^ d;
            }
        }
    }
    b.spec.word_regions.push(reg);
    12
}

// Horner on the three 64-coefficient limbs, from highest to lowest.
fn sigma(c: &mut Columns<'_>, col: u32, alpha: T) -> [T; 3] {
    let a = broadcast(alpha);
    std::array::from_fn(|j| {
        let coef = Lin::zero().with_term(RowBinExtTerm::same_gf64(col, j as u8));
        let add = [coef, Lin::zero(), Lin::zero()];
        let (_, acc) = c.scan(true, std::array::from_fn(|_| Lin::zero()), Some(&a), &add);
        c.output(FIRST, acc)
    })
}

// RingFrobCoeffs::eval for one point of weight 1. Index the 192 terms
// by (a = i mod 64, d = i mod 3), a bijection. A lane squares the three
// base-field limbs a times. Frobenius on the Z basis has period three.
//
// The X trace-dual polynomial evaluated at alpha is the Lagrange basis
// for x = X^(2^a). Its denominator is F'(x) = x²+1 for the GF64 modulus.
// As in TransparentOpeningWeight.sVals use both exclusive products, so
// no cancellation or division by alpha+x occurs even at a conjugate.
fn weight(c: &mut Columns<'_>, alpha: T, z: [T; 15], coins: [T; 15], dual: [T; 3]) -> T {
    let x = c.conjugates(Lin::constant(E::from_gf64(GF2_64(2))));
    let inv = c.conjugates(Lin::constant(E::from_gf64(GF2_64(5).inverse())));
    let mut shift = broadcast(alpha);
    shift[0] = shift[0].xor_with(&x);
    let zero = std::array::from_fn(|_| Lin::zero());
    let (left, _) = c.scan(false, one(), Some(&shift), &zero);
    let (right, _) = c.scan(true, one(), Some(&shift), &zero);
    let s = c.mul(&left, &right).map(|v| c.gate(64, v, inv.clone(), Lin::zero()));

    let zs = z.map(|v| broadcast(v).map(|limb| c.conjugates(limb)));
    let mut total = zero.clone();
    for (d, t) in dual.into_iter().enumerate() {
        let mut p = broadcast(t);
        for ([x, y, z], r) in zs.iter().zip(coins) {
            let conj = match d {
                0 => [x.clone(), y.clone(), z.clone()],
                1 => [x.clone(), z.clone(), y.xor_with(z)],
                _ => [x.clone(), y.xor_with(z), y.clone()],
            };
            let factor = plus(&plus(&one(), &broadcast(r)), &conj);
            p = c.mul(&p, &factor);
        }
        total = plus(&total, &p);
    }
    let summand = c.mul(&s, &total);
    let (_, sum) = c.scan(false, zero, None, &summand);
    c.output(FIRST + 63, sum)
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

// For every ordinal, the checked slots from paths give the twelve bits
// of pos = q >> 2 and three limbs of its folded symbol. A common stride
// lets all ordinals share one set of rows. Derive references from the
// supplied wires, never from host query values or a sorted query list.
fn query_ports(q: &[Query; 45]) -> Result<([Lin; 12], Triple), String> {
    let (bits, value) = q[0];
    for (i, &(bs, v)) in q.iter().enumerate() {
        if bs != bits.map(|s| s + WIDTH * i) || v != value.map(|s| s + WIDTH * i) {
            return Err("Machine query stride".into());
        }
    }
    let port = |s: usize| {
        Lin::zero().with_term(RowBinExtTerm::shifted(
            (s % WIDTH) as u32,
            0,
            (s / WIDTH) as i32 - FIRST as i32,
        ))
    };
    Ok((bits.map(port), value.map(port)))
}

// Each subspace coordinate is affine in the surviving bits of pos.
// Represent triples by a + Y b + Y² c. Multiplication by the GF64
// coordinate in the quintic changes all three limbs independently.
fn query_columns(
    c: &mut Columns<'_>,
    subs: &dsig_binfield::pcs::Subspaces,
    q: &[Query; 45],
) -> Result<([u32; 8], u32), String> {
    let (bits, [a, b, d]) = query_ports(q)?;
    let coords = std::array::from_fn(|k| {
        let step = 8 + k;
        let mut x = bits[k].clone().with_const(E::from_gf64(subs.point(step, 0)));
        for (bit, &basis) in bits[k + 1..].iter().zip(subs.step_basis(step)) {
            let term = c.gate(45, bit.clone(), Lin::constant(E::from_gf64(basis)), Lin::zero());
            x = x.xor_with(&term);
        }
        let col = c.next;
        c.gate(45, Lin::zero(), Lin::zero(), x);
        col
    });
    let y = Lin::constant(E::ONE.mul_y());
    let t = c.gate(45, d, y.clone(), b);
    let value = c.next;
    c.gate(45, t, y, a);
    Ok((coords, value))
}

fn query_evaluations(b: &mut Builder<'_>, coeff: &[T; 129], coords: [u32; 8], expected: u32) -> Result<(), String> {
    // The scalar and packed uses share the same checked message triples.
    let mut pack = RowBinExtRegion::new(b.seg, 0, VARS - 9);
    pack.tail_lane_end = 0;
    let y = Lin::constant(E::ONE.mul_y());
    let mut v: Vec<_> = coeff
        .iter()
        .map(|&[a, d, e]| {
            let s = b.alloc(2) as u32;
            fill(
                &mut pack,
                b.words,
                0,
                1,
                s,
                [Lin::same(e as u32), y.clone(), Lin::same(d as u32)],
            );
            fill(
                &mut pack,
                b.words,
                0,
                1,
                s + 1,
                [Lin::same(s), y.clone(), Lin::same(a as u32)],
            );
            fixed(s as usize + 1, 7)
        })
        .collect();
    b.spec.binext_regions.push(pack);
    let high = v.pop().unwrap();

    // 127 pair reductions plus the high coefficient, in 128-slot lanes.
    // The subspace columns above have four times that stride.
    let base = b.alloc(45 * 128 + 127);
    if base == 0 {
        return Err(format!("Machine PCS query slots past scalar capacity at {}", b.next));
    }
    let start = base.div_ceil(128);
    let mut reg = RowBinExtRegion::new(b.seg, VARS - 9 - 7, 7);
    reg.tail_lane_start = start;
    reg.tail_lane_end = start + 45;
    let col = |s: u32| {
        Lin::zero().with_term(RowBinExtTerm {
            lane_ref: LaneRef::Stride4((FIRST * 4 + s as usize / 128) as i32 - 4 * start as i32),
            ..RowBinExtTerm::same(s % 128)
        })
    };
    let mut dst = 0;
    for &x in &coords[..7] {
        for i in 0..v.len() / 2 {
            fill(
                &mut reg,
                b.words,
                start,
                45,
                dst,
                [v[2 * i + 1].clone(), col(x), v[2 * i].clone()],
            );
            v[i] = Lin::same(dst);
            dst += 1;
        }
        v.truncate(v.len() / 2);
    }
    fill(
        &mut reg,
        b.words,
        start,
        45,
        dst,
        [high, col(coords[7]), v.pop().unwrap()],
    );
    reg.push_lin(start, 45, col(expected).with_same(dst));
    b.spec.binext_regions.push(reg);
    Ok(())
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
    let col = transpose(b);
    let mut reg = RowBinExtRegion::new(b.seg, VARS - 9 - 9, 9);
    reg.tail_lane_start = FIRST;
    reg.tail_lane_end = FIRST + 64;
    let mut c = Columns {
        words: b.words,
        reg,
        next: col + 1,
    };
    let limbs = sigma(&mut c, col, alpha);
    let w = weight(&mut c, alpha, z, coins, dual);
    let (coords, folded) = query_columns(&mut c, &b.shape.params.subspaces(16), queries)?;
    b.spec.binext_regions.push(c.reg);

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
    query_evaluations(b, &coeff, coords, folded)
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
