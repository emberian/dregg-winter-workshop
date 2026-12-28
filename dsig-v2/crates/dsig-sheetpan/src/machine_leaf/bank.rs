// SPDX-License-Identifier: AGPL-3.0-or-later
//! D12's sparse mask equations, from `mask::install` to the two WordClaim
//! inputs of the PCS sum-check. Every field operation is on Builder wires.
//! The only host indices are fixed by the registered Machine, including the
//! code permutation of the reserved layout. No bank values are witnesses.
use super::*;
use std::collections::BTreeMap;

const SLOTS: usize = 107 + 42 + 2 * 21;
const ROW_BITS: usize = 6;
const COL_BITS: usize = 9;
const PAD: usize = 64;
const DATA_COLS: usize = (1 << COL_BITS) - PAD;
const _: () = assert!(3 * SLOTS <= 2 * DATA_COLS);
const _: () = assert!(ROW_BITS + COL_BITS <= dsig_binfield::pcs::WORD_CLAIM_INDEX_BITS as usize);

// The uniform layout followed by encode_shapes_words, after the tags and
// opening descriptor. The two runs reserve 107 and 42 pads (degree + 1).
const MASK_HEADER: [u64; 10] = [16, 6, SLOTS as u64, 2, 1, 1, 106, 1, 1, 41];

// Recorder::zero order, followed by the final claim-batch query. A repeated
// slot across equations gets the sum of its independently scaled coefficients.
fn supports() -> [Vec<usize>; 7] {
    [
        (0..60).chain([62, 104]).collect(), // outer
        (60..104).collect(),                // inner
        vec![60, 105],                      // product opening
        vec![61, 104, 106],                 // product tie
        vec![107],                          // public wiring
        (107..149).collect(),               // wiring evaluation
        [103, 148].into_iter().chain(149..SLOTS).collect(),
    ]
}

fn check(shape: &machine::Shape, queries: &[mask::Query]) -> Result<(), String> {
    // place_with_reserved fills each data row after its pad block. The low
    // six bits in code order are the row. This pins limb order, excludes
    // uniform words and bounds every index by 2^15, below the PCS bit limit.
    if shape.header.get(24..34) != Some(MASK_HEADER.as_slice())
        || shape.bank.len() != 3 * SLOTS
        || !shape
            .bank
            .iter()
            .enumerate()
            .all(|(i, &code)| code == (((PAD + i % DATA_COLS) << ROW_BITS) | (i / DATA_COLS)) as u64)
    {
        return Err("Machine D12 mask bank placement".into());
    }
    let expected = supports();
    if queries.len() != expected.len() {
        return Err("Machine D12 mask query count".into());
    }
    for (q, slots) in queries.iter().zip(expected) {
        let mut actual: Vec<_> = q.terms.iter().map(|&(slot, _)| slot).collect();
        actual.sort_unstable();
        if actual != slots {
            return Err("Machine D12 mask query slots".into());
        }
    }
    Ok(())
}

fn accumulate(b: &mut Builder<'_>, into: &mut Option<T>, term: T) {
    *into = Some(match *into {
        Some(prev) => b.add(prev, term),
        None => term,
    });
}

// All seven checks have a pad. In particular the last cubic message's
// three weights sum to one, each quadratic has a final c0 of weight one,
// and the product checks have their own pads. After folding, slot 189 has
// weight lambda^6 if lambda != 0, and otherwise the outer query survives.
// Thus native::flat::fold always has a WordClaim here. Keeping zero terms
// in this fixed circuit gives the same linear evaluation as deleting them.
fn fold(b: &mut Builder<'_>, queries: &[mask::Query]) -> Result<(T, [T; SLOTS]), String> {
    let lambda = b.draw(BLOCKS - 1, 0);
    let mut power = lambda;
    let mut value = None;
    let mut coeffs = [None; SLOTS];
    for (i, q) in queries.iter().enumerate() {
        if i > 1 {
            power = b.mul(power, lambda);
        }
        let v = if i == 0 { q.value } else { b.mul(q.value, power) };
        accumulate(b, &mut value, v);
        for &(slot, x) in &q.terms {
            let c = if i == 0 { x } else { b.mul(x, power) };
            accumulate(b, &mut coeffs[slot], c);
        }
    }
    let coeffs = coeffs.map(|c| c.expect("checked support covers all D12 slots"));
    Ok((value.ok_or("empty Machine bank")?, coeffs))
}

// eq(point, i), least significant bit first. Reuse the two children of
// each prefix via eq_lo = parent + eq_hi in characteristic two.
fn basis(b: &mut Builder<'_>, one: T, point: &[T]) -> Vec<T> {
    let mut weights = vec![one];
    for &r in point {
        for i in 0..weights.len() {
            let hi = b.mul(weights[i], r);
            weights[i] = b.add(weights[i], hi);
            weights.push(hi);
        }
    }
    weights
}

// Y^3 = Y + 1 in the child's field. Only the second scalar needs a new row.
fn mul_y(b: &mut Builder<'_>, [x, y, z]: T) -> T {
    [z, b.xor(x, z), y]
}

// The code addresses span two rows of 512 columns. Split the eq product
// into five low column bits, four high column bits with the low row bit,
// and the five remaining row bits (all fixed to zero). Reuse the low
// basis for every 32-column block, multiplying by the folded coefficient
// once per occupied part of a slot. A slot can cross a block or a row.
fn weight(b: &mut Builder<'_>, coeffs: [T; SLOTS]) -> T {
    let r: [T; 15] = std::array::from_fn(|i| b.draw(BLOCKS + 1 + i, 0));
    let one = b.const_t([1, 0, 0]);
    let low = basis(b, one, &r[6..11]);
    let high = basis(b, one, &[r[11], r[12], r[13], r[14], r[0]]);
    let mut blocks = [None; 32];
    let mut cache = BTreeMap::new();
    let shape = b.shape;
    for (slot, c) in coeffs.into_iter().enumerate() {
        let indices = &shape.bank[3 * slot..3 * slot + 3];
        let mut limb = 0;
        while limb < 3 {
            let code = indices[limb] as usize;
            let column = code >> ROW_BITS;
            let block = (column >> 5) | ((code & 1) << 4);
            let offset = column & 31;
            let n = (3 - limb).min(32 - offset);
            // sum_{l=limb..limb+n} Y^l eq_low(column_l), in limb order.
            let w = *cache.entry((offset, limb, n)).or_insert_with(|| {
                let mut w = low[offset + n - 1];
                for &x in low[offset..offset + n - 1].iter().rev() {
                    let y = mul_y(b, w);
                    w = b.add(x, y);
                }
                for _ in 0..limb {
                    w = mul_y(b, w);
                }
                w
            });
            let term = b.mul(c, w);
            accumulate(b, &mut blocks[block], term);
            limb += n;
        }
    }
    let mut total = None;
    for (part, w) in blocks.into_iter().zip(high) {
        if let Some(v) = part {
            let term = b.mul(v, w);
            accumulate(b, &mut total, term);
        }
    }
    let mut w = total.expect("nonempty D12 bank");
    for &x in &r[1..ROW_BITS] {
        let f = b.add(one, x);
        w = b.mul(w, f);
    }
    w
}

/// The PCS receiver multiplies each output by eta exactly once, in the
/// initial sum and in the terminal weight respectively.
pub(super) fn install(b: &mut Builder<'_>, queries: &[mask::Query]) -> Result<(T, T), String> {
    check(b.shape, queries)?;
    let (value, coeffs) = fold(b, queries)?;
    Ok((value, weight(b, coeffs)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{
        BinPcsParams, BinTranscript, Destination, pcs::uniform::UniformPlan, pcs_plan::hiding_plans,
        zk_masks::SparseQuery,
    };
    use dsig_slab::zk::fold_bank_queries;

    #[test]
    fn d12_fold_matches_native_word_claim() {
        let row = hiding_plans(21, BinTarget::Common128, Destination::Chain)
            .find(|p| p.folds == [6, 2])
            .unwrap();
        let params = BinPcsParams::from_row(row)
            .unwrap()
            .with_encoding(OpeningEncoding::CanopyPaths);
        let plan = UniformPlan::from_params(params.clone(), 16).unwrap();
        let reserved = Layout::new(&[("data", 20)])
            .unwrap()
            .place_with_reserved(21, &plan.reserved_blocks(), 573, 512)
            .unwrap();
        let mut shape = machine::Shape {
            params,
            header: vec![0; HEADER],
            public_at: PUBLIC_AT,
            products: vec![],
            linear: vec![],
            wiring: vec![],
            public_runs: vec![],
            tiling: vec![],
            bank: (0..573)
                .map(|i| plan.code_index(reserved.bank_word_index(i)) as u64)
                .collect(),
        };
        shape.header[24..34].copy_from_slice(&MASK_HEADER);
        assert_eq!(&shape.bank[447..450], &[32704, 4097, 4161]);

        let mut t = BinTranscript::new(b"Machine D12 bank");
        let mut queries = supports().map(|slots| SparseQuery {
            terms: slots
                .into_iter()
                .map(|s| (s, t.challenge_field::<BinExt192>()))
                .collect(),
            value: t.challenge_field::<BinExt192>(),
        });
        let lambda = t.clone().challenge_field::<BinExt192>();
        // Slot 60 cancels across inner and product checks. The native fold
        // drops all three words, while the fixed rows retain their zeros.
        queries[1].terms[0].1 = lambda;
        queries[2].terms[0].1 = BinExt192::ONE;
        let mut native = fold_bank_queries(&reserved, 191, &queries, &mut t).unwrap().unwrap();
        assert_eq!(native.terms.len(), 570);
        for (i, _) in &mut native.terms {
            *i = plan.code_index(*i);
        }
        let point = t.challenge_fields::<BinExt192>(15);
        let layout = Layout::new(&[("leafrows", VARS)]).unwrap();
        let mut words = vec![0; layout.words()];
        for (block, x) in [(93, lambda)].into_iter().chain((95..110).zip(point.iter().copied())) {
            for j in 0..3 {
                words[draw(block, j)] = x.0[j].0;
            }
        }
        let mut spec = test_spec();
        let mut b = Builder::new(&shape, &layout, SegId(0), &mut words, &mut spec);
        let mut wire = |x: BinExt192| b.const_t(x.0.map(|limb| limb.0));
        let mut rows = queries.map(|q| mask::Query {
            value: wire(q.value),
            terms: q.terms.into_iter().map(|(s, x)| (s, wire(x))).collect(),
        });
        let start = b.next;
        let (value, mle) = install(&mut b, &rows).unwrap();
        eprintln!("Machine D12 bank scalar slots {}", b.next - start);
        let read = |x: T| BinExt192(x.map(|s| b.read(s).0[0]));
        assert_eq!(read(value), native.value);
        assert_eq!(read(mle), native.mle(&point));
        b.finish().unwrap();

        // Check the emitted equations themselves, including tape links, with
        // the rest of the witness frozen. Each corruption must fail alone.
        let accepts = |w: &[u64]| {
            spec.binext_regions.iter().all(|r| r.check_witness(w).is_ok())
                && spec.word_regions.iter().all(|r| r.check_witness(w).is_ok())
        };
        assert!(accepts(&words));
        for i in [8 * value[2], 8 * mle[0], 8 * mle[1] + 1, draw(93, 1), draw(109, 2)] {
            words[i] ^= 1;
            assert!(!accepts(&words), "unconstrained bank word {i}");
            words[i] ^= 1;
        }
        shape.header[26] -= 1;
        assert!(check(&shape, &rows).is_err());
        shape.header[26] += 1;
        shape.bank.swap(447, 448);
        assert!(check(&shape, &rows).is_err());
        shape.bank.swap(447, 448);
        rows.swap(0, 1);
        assert!(check(&shape, &rows).is_err());
        rows.swap(0, 1);
        rows[6].terms.last_mut().unwrap().0 = 191;
        assert!(check(&shape, &rows).is_err());
    }
}
