// SPDX-License-Identifier: AGPL-3.0-or-later
//! Common128 D12: WordRowsC, SealC.check, WiringC and ClaimBatchC in tape order.
//! Each query is an equation value + sum(coeff[slot] * pad[slot]) = 0.
//! No pad is read here. The bank fold and its opening must establish the queries.
//! The word-system weight and offset are the one deferred claim of this Base.
//! Every scalar limb in it is an embedded GF64. The evaluator on a Cycle line
//! uses the cubic quotient over E throughout, without projecting line points.
use super::*;
use crate::lean_piece::Template;
use dsig_slab::word_ops::ShiftOp;
use std::collections::BTreeMap;

pub(super) struct Query {
    pub(super) terms: Vec<(usize, T)>,
    pub(super) value: T,
}

pub(super) struct Reduced {
    pub(super) queries: Vec<Query>,
    pub(super) point: [T; 21],
    pub(super) value: T,
}

const START: usize = CARRY_START;
const ARGS: usize = 3 * (20 + 16 + 1 + 20);
const CARRY: usize = CARRY_END;
const _: () = assert!(CARRY == START + ARGS + 2);
type Triple = [E; 3];
const ZERO: Triple = [E::ZERO; 3];
const ONE: Triple = [E::ONE, E::ZERO, E::ZERO];

#[inline]
fn plus(x: Triple, y: Triple) -> Triple {
    std::array::from_fn(|j| x[j] ^ y[j])
}

#[inline]
fn times(x: Triple, y: Triple) -> Triple {
    result(ZERO, products(x, ZERO, y))
}

fn table(x: &[Triple]) -> Vec<Triple> {
    let mut a = Vec::with_capacity(1 << x.len());
    a.push(ONE);
    for &v in x {
        for i in 0..a.len() {
            let hi = times(a[i], v);
            a[i] = plus(a[i], hi);
            a.push(hi);
        }
    }
    a
}

// WordSystem::machine_rows expands template references into actual word
// indices, including the row placement holes and per-instance constants.
// Group by packed shift and side so each bit kernel is evaluated only once.
fn system(
    rows: &[u64],
    r: &[Triple],
    bits: &[Triple],
    words: &[Triple],
    sides: [Triple; 3],
) -> Result<(Triple, Triple), String> {
    if rows.first().copied() != Some((r.len() - 6) as u64) {
        return Err("Machine word-system row variables".into());
    }
    let rb = table(&r[..6]);
    let ri = table(&r[6..]);
    let mut it = rows[1..].iter().copied();
    let mut next = || it.next().ok_or("short Machine word system");
    let mut groups = BTreeMap::<u64, [Triple; 3]>::new();
    let mut constant = [ZERO; 3];
    for _ in 0..next()? {
        let row = *ri.get(next()? as usize).ok_or("Machine row index")?;
        for s in 0..3 {
            for _ in 0..next()? {
                let word = *words.get(next()? as usize).ok_or("Machine word index")?;
                let sum = &mut groups.entry(next()?).or_insert([ZERO; 3])[s];
                *sum = plus(*sum, times(row, word));
            }
        }
        for c in &mut constant {
            let mut mask = next()?;
            if mask != 0 {
                let mut at = ZERO;
                while mask != 0 {
                    at = plus(at, rb[mask.trailing_zeros() as usize]);
                    mask &= mask - 1;
                }
                *c = plus(*c, times(row, at));
            }
        }
    }
    if it.next().is_some() {
        return Err("trailing Machine word rows".into());
    }
    let mix = |x: [Triple; 3]| (0..3).fold(ZERO, |a, j| plus(a, times(x[j], sides[j])));
    let mut weight = ZERO;
    for (code, sums) in groups {
        let op = u32::try_from(code)
            .ok()
            .and_then(ShiftOp::unpack)
            .ok_or("Machine shift")?;
        let mut kernel = ZERO;
        for (dst, &v) in rb.iter().enumerate() {
            if let Some(src) = op.src_bit(dst) {
                kernel = plus(kernel, times(v, bits[src]));
            }
        }
        weight = plus(weight, times(kernel, mix(sums)));
    }
    Ok((weight, mix(constant)))
}

fn evaluate(shape: &machine::Shape, x: &[E]) -> Result<(Triple, Triple), String> {
    // Outer r, linear tau, gamma, inner rho. Coordinates are low-first.
    let u: [Triple; 57] = std::array::from_fn(|i| std::array::from_fn(|j| x[3 * i + j]));
    let bits = table(&u[37..43]);
    let words = table(&u[43..]);
    let g = u[36];
    let sides = [ONE, g, times(g, g)];
    let g3 = times(g, sides[2]);
    let (w, c) = system(&shape.products, &u[..20], &bits, &words, sides)?;
    let (v, d) = system(&shape.linear, &u[20..36], &bits, &words, sides)?;
    Ok((plus(w, times(g3, v)), plus(c, times(g3, d))))
}

/// Slot 0. The two weights have total degree at most 20+20+2 and
/// 16+20+5. The two offsets have degree at most 20+2 and 16+5.
/// Pack (weight[0..3], offset[0], norm) in the quintic basis. On the
/// carried point every coefficient is in GF64. The last coefficient must
/// be zero: dx²+dx dy+a dy² vanishes exactly at (0,0), since for dy != 0
/// this would give t²+t=a with Tr(a)=1. This binds both remaining offset
/// limbs. On arbitrary lines this same polynomial has degree at most 44.
pub(super) fn weight(shape: &machine::Shape, x: &[E]) -> Result<E, String> {
    let x = x.get(..ARGS + 2).ok_or("short Machine weight carry")?;
    let (w, c) = evaluate(shape, x)?;
    let dx = c[1] ^ x[ARGS];
    let dy = c[2] ^ x[ARGS + 1];
    let a = E::from_gf64(dsig_binfield::gf64::trace_one_elem());
    let norm = dx * (dx ^ dy) ^ a * (dy * dy);
    let mut z = E::ZERO;
    z.0[1] = GF2_64::ONE;
    Ok(w[0] ^ z * (w[1] ^ z * (w[2] ^ z * (c[0] ^ z * norm))))
}

// At Base supply the coordinates and advice. Each input is copied by a
// field equality. The outputs are constrained by the above deferred map,
// with canonical scalar coordinates even for the two extra limbs.
fn carry(b: &mut Builder<'_>, coords: &[T; 57]) -> Result<(T, T), String> {
    let x: [E; ARGS] = std::array::from_fn(|i| b.read(coords[i / 3][i % 3]));
    for (i, &v) in x.iter().enumerate() {
        b.write(START + i, v);
    }
    for (i, &v) in coords.iter().enumerate() {
        b.eq(v, std::array::from_fn(|j| START + 3 * i + j));
    }
    let ([u, v, w], [c, d, e]) = evaluate(b.shape, &x)?;
    b.write(CARRY - 2, d);
    b.write(CARRY - 1, e);
    let mut packed = E::ZERO;
    for (j, t) in [u, v, w, c].into_iter().enumerate() {
        packed.0[j] = t.0[0];
    }
    b.write(CARRY, packed);
    let weight = std::array::from_fn(|j| b.scalar(8 * CARRY + j));
    let offset = [
        b.scalar(8 * CARRY + 3),
        b.scalar(8 * (CARRY - 2)),
        b.scalar(8 * (CARRY - 1)),
    ];
    let zero = b.const_t([0; 3]);
    let last = b.scalar(8 * CARRY + 4);
    b.eq([CARRY - 2, CARRY - 1, last], [offset[1], offset[2], zero[0]]);
    Ok((weight, offset))
}

// A consecutive string of challenge limbs can straddle a 17-word rate block.
fn draws<const N: usize>(b: &mut Builder<'_>, start: usize) -> [T; N] {
    std::array::from_fn(|i| b.draw(start, 3 * i))
}

fn eq_points(b: &mut Builder<'_>, a: &[T], c: &[T], one: T) -> T {
    assert_eq!(a.len(), c.len());
    a.iter().zip(c).fold(one, |p, (&u, &v)| {
        let d = b.add(u, v);
        let f = b.add(d, one);
        b.mul(p, f)
    })
}

fn basis(b: &mut Builder<'_>, x: &[T], one: T) -> Vec<T> {
    let mut out = vec![one];
    for &r in x {
        for i in 0..out.len() {
            let hi = b.mul(out[i], r);
            out[i] = b.add(out[i], hi);
            out.push(hi);
        }
    }
    out
}

// Accumulate in reverse: suffix is the coefficient of this round's result.
// The returned scalar multiplies the initial claim. Each sent element has
// its own slot, so coefficient accumulation is linear in the round count.
fn rounds(b: &mut Builder<'_>, q: &mut Query, point: &[T], msg: usize, pad: usize, cubic: bool, one: T) -> T {
    let mut suffix = one;
    let deg = if cubic { 3 } else { 2 };
    let inv = b.const_t([GF2_64(6).inverse().0, 0, 0]);
    let node = b.const_t([2, 0, 0]);
    for (i, &r) in point.iter().enumerate().rev() {
        let rr = b.add(r, one);
        let next = b.mul(suffix, r);
        let mut coeff = [suffix, next, next];
        if cubic {
            // a = 2, t = r(r+1)/(a(a+1)). The four weights (claim, m0,
            // m1, m2) are r(1+t), 1+t, (r+a+1)t, (r+a)t.
            let p = b.mul(next, rr);
            let t = b.mul(p, inv);
            let ra = b.add(r, node);
            coeff[0] = b.add(suffix, t);
            coeff[2] = b.mul(t, ra);
            coeff[1] = b.add(t, coeff[2]);
            suffix = b.mul(coeff[0], r);
        } else {
            coeff[1] = b.mul(next, rr);
            suffix = next;
        }
        for (j, &k) in coeff[..deg].iter().enumerate() {
            let at = deg * i + j;
            let sent = b.msg(msg + 3 * at);
            let term = b.mul(sent, k);
            q.value = b.add(q.value, term);
            q.terms.push((pad + at, k));
        }
    }
    suffix
}

fn include(b: &mut Builder<'_>, q: &mut Query, slot: usize, v: T, k: T) {
    let term = b.mul(v, k);
    q.value = b.add(q.value, term);
    q.terms.push((slot, k));
}

fn word(b: &mut Builder<'_>, qs: &mut Vec<Query>, one: T, zero: T) -> Result<([T; 20], T), String> {
    let tau = draws::<20>(b, 0);
    let r: [T; 20] = std::array::from_fn(|i| b.draw(4 + i, 0));
    let lin = draws::<17>(b, 24);
    let g = lin[16];
    let rho: [T; 20] = std::array::from_fn(|i| b.draw(27 + i, 0));
    let coords = std::array::from_fn(|i| match i {
        0..20 => r[i],
        20..37 => lin[i - 20],
        _ => rho[i - 37],
    });
    let (weight, offset) = carry(b, &coords)?;
    let [a, d, c] = [284, 287, 290].map(|i| b.msg(i));
    let value = b.msg(413);
    let product = b.msg(416);
    let cross = b.msg(419);
    let e = b.draw(47, 0);
    let z = b.msg(422);
    let mut outer = Query {
        terms: vec![],
        value: zero,
    };
    rounds(b, &mut outer, &r, 104, 0, true, one);
    let eq = eq_points(b, &tau, &r, one);
    include(b, &mut outer, 62, c, eq);
    include(b, &mut outer, 104, product, eq);
    qs.push(outer);

    let mut inner = Query {
        terms: vec![],
        value: zero,
    };
    let initial = rounds(b, &mut inner, &rho, 293, 63, false, one);
    let k = b.mul(initial, g);
    let k2 = b.mul(k, g);
    include(b, &mut inner, 60, a, initial);
    include(b, &mut inner, 61, d, k);
    include(b, &mut inner, 62, c, k2);
    include(b, &mut inner, 103, value, weight);
    let correction = b.mul(initial, offset);
    inner.value = b.add(inner.value, correction);
    qs.push(inner);

    // Recorder::check_products, including the alpha and cross pads.
    let mut opens = Query {
        terms: vec![(105, one)],
        value: z,
    };
    include(b, &mut opens, 60, a, e);
    qs.push(opens);
    let mut ties = Query {
        terms: vec![(106, one)],
        value: cross,
    };
    include(b, &mut ties, 61, d, z);
    include(b, &mut ties, 104, product, e);
    qs.push(ties);
    Ok((rho, value))
}

// The only WiringC item is FixedWordSlice(0, 1, 37). Each of 37 lanes
// extracts 64 scalar bits with word rows. In the same lane, field rows
// evaluate those bits at the low six challenges. No table read of a
// prover-supplied bit is used without its word equation.
fn public_values(b: &mut Builder<'_>, rb: &[T]) -> Result<[T; PUBLIC], String> {
    const INPUT: usize = 13;
    const PROD: usize = 14;
    const OUT: usize = PROD + 3 * 64;
    const STRIDE: usize = 256;
    const _: () = assert!(PUBLIC == 37 && VARS == 26);
    if rb.len() != 64 {
        return Err("Machine public bit basis".into());
    }
    let aligned = b.next.next_multiple_of(STRIDE);
    b.alloc(aligned - b.next);
    let start = b.alloc(STRIDE * PUBLIC);
    if start == 0 {
        return Err("Machine public word lanes exceed capacity".into());
    }
    // MachineMask takes only the allocated lane and the basis slot addresses.
    // Builder records the tape and public copies in the scalar piece below.
    let mut params = Vec::with_capacity(1 + 3 * rb.len());
    params.push((start / STRIDE) as u64);
    params.extend(rb.iter().flatten().map(|&slot| slot as u64));
    Template::decode(include_bytes!("../../descriptors/machine_mask.spg"))?
        .piece(&params)?
        .install_constraints(b.layout, &[b.seg], b.spec)?;
    Ok(std::array::from_fn(|i| {
        let at = start + i * STRIDE;
        let public = b.public(i);
        let sent = b.scalar(message(439 + i));
        let input = b.read(public);
        b.write(at + INPUT, input);
        b.eq([at + INPUT, sent, public], [public, public, public]);
        let mut sum = ZERO;
        for (j, &k) in rb.iter().enumerate() {
            let val = input.0[0].0 >> j & 1;
            b.words[8 * (at + j / 5) + j % 5] = val;
            for l in 0..3 {
                let v = if val == 1 { b.read(k[l]) } else { E::ZERO };
                b.write(at + PROD + 3 * j + l, v);
                sum[l] ^= v;
            }
        }
        std::array::from_fn(|j| {
            b.write(at + OUT + j, sum[j]);
            at + OUT + j
        })
    }))
}

fn wiring(b: &mut Builder<'_>, qs: &mut Vec<Query>, one: T, zero: T) -> Result<([T; 20], T), String> {
    let tau = draws::<12>(b, 48);
    let point: [T; 20] = std::array::from_fn(|i| b.draw(51 + i, 0));
    let rb = basis(b, &tau[..6], one);
    let rw = basis(b, &tau[6..], one);
    let vals = public_values(b, &rb)?;
    let mut target = zero;
    for i in 0..PUBLIC {
        let term = b.mul(rw[i], vals[i]);
        target = b.add(target, term);
    }
    let share = b.msg(476);
    qs.push(Query {
        terms: vec![(107, one)],
        value: b.add(target, share),
    });

    // Restrict high word bits to zero; within that cube sum the 37 live
    // words. The six bit variables contribute an ordinary eq factor.
    let short = basis(b, &point[6..12], one);
    let mut high = eq_points(b, &tau[..6], &point[..6], one);
    for &v in &point[12..] {
        let f = b.add(one, v);
        high = b.mul(high, f);
    }
    let mut lo = zero;
    for i in 0..PUBLIC {
        let term = b.mul(rw[i], short[i]);
        lo = b.add(lo, term);
    }
    let weight = b.mul(high, lo);
    let value = b.msg(599);
    let mut q = Query {
        terms: vec![],
        value: zero,
    };
    let initial = rounds(b, &mut q, &point, 479, 108, false, one);
    include(b, &mut q, 107, share, initial);
    include(b, &mut q, 148, value, weight);
    qs.push(q);
    Ok((point, value))
}

// One segment and one block axis per piece, as in native::flat::Weights.
// Pieces with f free word bits share their first 6+f coordinates. The
// remaining coordinates select the source block and its reserved tile.
fn tiling(b: &mut Builder<'_>, claims: &[[T; 20]; 2], rho: &[T; 21], one: T, zero: T) -> Result<[T; 2], String> {
    let shape = b.shape;
    let words = &shape.tiling;
    const N: usize = 82;
    if words.len() != 10 + 7 * N || words[..10] != [1, 20, 21, 1, 82, 82, 0, 20, 0, 82] {
        return Err("Machine D12 claim view".into());
    }
    let mut out = [zero; 2];
    for free in [7, 8] {
        let bits = 6 + free;
        let selectors = basis(b, &rho[bits..], one);
        let mut sums = [zero; 2];
        let sources = claims.map(|z| basis(b, &z[bits..], one));
        for i in 0..N {
            let p = 10 + 3 * i;
            let a = 10 + 3 * N + 4 * i;
            if words[p + 1..p + 3] != [i as u64, 1] || words[a..a + 2] != [14, 0] || !matches!(words[a + 2], 7 | 8) {
                return Err("Machine D12 tiling axis".into());
            }
            if words[a + 2] as usize != free {
                continue;
            }
            let sel = *selectors.get(words[p] as usize).ok_or("Machine tile selector")?;
            for j in 0..2 {
                let src = *sources[j].get(words[a + 3] as usize).ok_or("Machine tile source")?;
                let term = b.mul(src, sel);
                sums[j] = b.add(sums[j], term);
            }
        }
        for j in 0..2 {
            let prefix = eq_points(b, &claims[j][..bits], &rho[..bits], one);
            let term = b.mul(prefix, sums[j]);
            out[j] = b.add(out[j], term);
        }
    }
    Ok(out)
}

pub(super) fn install(b: &mut Builder<'_>) -> Result<Reduced, String> {
    // Machine shape includes public placeholders. The explicit wiring binds
    // 49 little-endian words, starting with nine counts and the slice header.
    let sh = b.shape;
    if sh.public_runs != [37]
        || sh.wiring.len() != 53
        || sh.wiring[..16] != [20, 1, 0, 20, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 37]
        || sh.wiring[16..].iter().any(|&v| v != 0)
    {
        return Err("Machine D12 public wiring".into());
    }
    let zero = b.const_t([0; 3]);
    let one = b.const_t([1, 0, 0]);
    for (i, v) in [(102, 0), (103, 0), (425, 1), (426, 49 * 8), (602, 2)]
        .into_iter()
        .chain((427..439).zip(sh.wiring[4..16].iter().copied()))
    {
        let m = b.scalar(message(i));
        let k = b.const_t([v, 0, 0]);
        b.eq([m, zero[0], zero[0]], k);
    }

    let mut queries = Vec::with_capacity(7);
    let (z0, v0) = word(b, &mut queries, one, zero)?;
    let (z1, v1) = wiring(b, &mut queries, one, zero)?;
    // ClaimBatchC binds the two *public parts* a second time before gamma.
    let [w0, w1] = [603, 606].map(|i| b.msg(i));
    b.eq(v0, w0);
    b.eq(v1, w1);
    let gamma = b.draw(71, 0);
    let point = std::array::from_fn(|i| b.draw(BATCH + i, 0));
    let value = b.msg(LANES - 3);
    let [k0, k1] = tiling(b, &[z0, z1], &point, one, zero)?;
    let scaled = b.mul(gamma, k1);
    let k = b.add(k0, scaled);
    let mut batch = Query {
        terms: vec![],
        value: b.mul(value, k),
    };
    let initial = rounds(b, &mut batch, &point, 609, 149, false, one);
    let next = b.mul(initial, gamma);
    include(b, &mut batch, 103, v0, initial);
    include(b, &mut batch, 148, v1, next);
    queries.push(batch);
    for q in &mut queries {
        q.terms.sort_unstable_by_key(|(slot, _)| *slot);
    }
    Ok(Reduced { queries, point, value })
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinPcsParams, BinTranscript, Destination, pcs::uniform::UniformPlan, pcs_plan::hiding_plans};
    use dsig_field::duplex::with_duplex_tap;
    use dsig_slab::{
        Wiring, WiringPart, WiringProof,
        claim_batch::{ClaimBatchProof, ClaimView, verify_claim_batch_hidden},
        hidden::{Coprocessor, Recorder},
        word_ops::{WordAndCo, WordAndProof, WordLin, WordSystem},
    };

    // Match the production dimensions, with both kinds of row, shifts and
    // nonzero constants. Random messages are appropriate here: the native
    // hidden receivers return pending equations, not an accepted opening.
    #[test]
    fn d12_queries_match_native_and_bind_the_wires() {
        let data = Layout::new(&[("data", 20)]).unwrap();
        let params = BinPcsParams::from_row(
            hiding_plans(21, BinTarget::Common128, Destination::Chain)
                .find(|p| p.folds == [6, 2])
                .unwrap(),
        )
        .unwrap()
        .with_encoding(OpeningEncoding::CanopyPaths);
        let plan = UniformPlan::from_params(params.clone(), 16).unwrap();
        let view = data.place_with_reserved(21, &plan.reserved_blocks(), 573, 512).unwrap();
        let mut sys = WordSystem::new(1 << 14);
        let mut products = vec![14, 8193];
        let mut linear = vec![10, 513];
        for i in 0..8193 {
            let op = ShiftOp::Rotr64((i % 64) as u8);
            let a = WordLin::shifted(i, op).xor_with(&WordLin::from_const(i as u64 + 7));
            sys.push_lin(&a, &WordLin::word(3), &WordLin::word(4));
            products.extend([
                i as u64,
                1,
                i as u64,
                op.pack() as u64,
                1,
                3,
                0,
                1,
                4,
                0,
                i as u64 + 7,
                0,
                0,
            ]);
        }
        for i in 0..513 {
            let c = WordLin::word(700 + i).xor_with(&WordLin::from_const(i as u64 + 3));
            sys.push_lin(&WordLin::zero(), &WordLin::zero(), &c);
            linear.extend([i as u64, 0, 0, 1, 700 + i as u64, 0, 0, 0, i as u64 + 3]);
        }
        let co = WordAndCo::bound(&data, "data", &sys).unwrap().over::<BinExt192>();
        let mut wire = Wiring::default();
        wire.fix_word_slice(0, 1, vec![0; PUBLIC]);
        let shape = machine::Shape {
            params,
            header: vec![],
            public_at: PUBLIC_AT,
            products,
            linear,
            wiring: wire.transparent_shape(&data),
            public_runs: vec![37],
            tiling: view.shape_words(),
            bank: vec![],
        };
        let mut src = BinTranscript::new(b"Machine D12 mask controls");
        let mut sample = || src.challenge_field::<BinExt192>();
        let public: Vec<_> = (0..PUBLIC).map(|_| sample().0[0].0).collect();
        let mut wire = Wiring::default();
        wire.fix_word_slice(0, 1, public.clone());
        let wc = wire.explicit().over::<BinExt192>();
        let p = WordAndProof {
            outer: (0..20).map(|_| vec![sample(), sample(), sample()]).collect(),
            finals: [sample(), sample(), sample()],
            inner: (0..20).map(|_| [sample(), sample()]).collect(),
            seg_val: sample(),
        };
        let (ab, cross, opened) = ([sample()], [sample()], [sample()]);
        let wp = WiringProof {
            parts: vec![WiringPart {
                sum: sample(),
                rounds: (0..20).map(|_| [sample(), sample()]).collect(),
                value: sample(),
            }],
        };
        let batch = ClaimBatchProof {
            rounds: (0..21).map(|_| [sample(), sample()]).collect(),
            value: sample(),
        };
        let ((point, value, queries), tap) = with_duplex_tap(|| {
            let mut t = BinTranscript::new(b"");
            t.absorb_words(b"", &[0; HEADER - 2]);
            t.absorb_word(b"", 0);
            let mut a = Recorder::verifier(0, co.hidden_shape(&data), &ab);
            let mut claims = co.verify_in(&data, &p, &mut a, &mut t).unwrap();
            let mut qs = a.seal_verifier(&cross, &opened, &mut t).unwrap();
            t.absorb_word(b"", 1);
            let mut a = Recorder::verifier(107, wc.hidden_shape(&data), &[]);
            claims.extend(wc.verify_in(&data, &wp, &mut a, &mut t).unwrap());
            qs.extend(a.seal_verifier(&[], &[], &mut t).unwrap());
            let ((point, value), q) = verify_claim_batch_hidden(&view, &claims, 149, &batch, &mut t).unwrap();
            qs.push(q.unwrap());
            let _lambda = t.challenge_field::<BinExt192>();
            (point, value, qs)
        });
        assert_eq!((tap.absorbed.len(), tap.squeezed.len()), (LANES, BLOCKS));
        assert_eq!(queries.len(), 7);
        let layout = Layout::new(&[("leafrows", VARS)]).unwrap();
        let mut words = vec![0; layout.words()];
        for (i, &x) in tap.absorbed.iter().enumerate() {
            words[message(i)] = x;
        }
        for (i, block) in tap.squeezed.iter().enumerate() {
            for (j, &x) in block.iter().enumerate() {
                words[draw(i, j)] = x;
            }
        }
        for (i, &x) in public.iter().enumerate() {
            words[8 * (PUBLIC_SLOT + i)] = x;
        }
        let mut spec = test_spec();
        let mut b = Builder::new(&shape, &layout, SegId(0), &mut words, &mut spec);
        let start = b.next;
        let got = install(&mut b).unwrap();
        eprintln!("Machine D12 mask scalar slots {}", b.next - start);
        let read = |x: T| BinExt192(x.map(|s| b.read(s).0[0]));
        assert_eq!(got.point.map(read).as_slice(), point.as_slice());
        assert_eq!(read(got.value), value);
        assert_eq!(got.queries.len(), queries.len());
        let mut mutations = vec![
            8 * START + 1,
            8 * CARRY + 4,
            8 * (CARRY - 1) + 2,
            8 * PUBLIC_SLOT,
            message(426),
            message(439),
            message(603),
            message(608),
            draw(26, 16),
            draw(92, 2),
        ];
        for (i, (q, oracle)) in got.queries.iter().zip(&queries).enumerate() {
            assert_eq!(read(q.value), oracle.value, "query {i} value");
            let terms: Vec<_> = q
                .terms
                .iter()
                .map(|&(s, k)| (s, read(k)))
                .filter(|&(_, k)| k != BinExt192::ZERO)
                .collect();
            assert_eq!(terms, oracle.terms, "query {i} coefficients");
            mutations.extend([8 * q.value[0], 8 * q.terms[0].1[1]]);
        }
        let mut x = (START..CARRY).map(|i| b.read(i)).collect::<Vec<_>>();
        let expected = b.read(CARRY);
        assert_eq!(weight(&shape, &x).unwrap(), expected);
        for i in [0, ARGS, ARGS + 1] {
            x[i] ^= E::ONE;
            assert_ne!(weight(&shape, &x).unwrap(), expected);
            x[i] ^= E::ONE;
        }
        b.finish().unwrap();
        let accepts = |w: &[u64]| {
            spec.binext_regions.iter().all(|r| r.check_witness(w).is_ok())
                && spec.word_regions.iter().all(|r| r.check_witness(w).is_ok())
        };
        assert!(accepts(&words));

        // Exercise the emitted regions themselves on the last public lane.
        // A downstream mismatch in a scalar copy must not mask a missing row.
        let bits = &spec.word_regions[0];
        let field = &spec.binext_regions[0];
        assert_eq!((bits.rows.len(), field.rows.len()), (64, 195));
        let first = bits.rows[0].active_start;
        assert_eq!(field.tail_lane_range(), (first, first + PUBLIC));
        let last = first + PUBLIC - 1;
        let at = last * 256;
        let high_bit = 8 * (at + 12) + 3;
        words[high_bit] ^= 1;
        assert_eq!(bits.check_witness(&words), Err((last, 63)));
        words[high_bit] ^= 1;
        for (slot, limb, row) in [(205, 0, 191), (208, 4, 194), (0, 5, 195)] {
            let i = 8 * (at + slot) + limb;
            words[i] ^= 1;
            assert_eq!(field.check_witness(&words), Err((last, row)));
            words[i] ^= 1;
        }
        mutations.extend([8 * (at + 13) + 4, message(439 + PUBLIC - 1)]);
        for i in mutations {
            words[i] ^= 1;
            assert!(!accepts(&words), "unbound mask word {i}");
            words[i] ^= 1;
        }
    }
}
