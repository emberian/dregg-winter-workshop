//! Prototype, unproved, test only: a cycle leaf that holds `n` rows of the form a verified leaf's
//! recorded receivers take (`Dsig.Sheetpan.TraceRows.fgate`: `dst = a * b + c` over whole 512-bit
//! slots, `c` a sum of earlier slots and the destination), to measure what such rows cost the
//! real cycle prover and what bounds their number. Nothing of the system runs through it.
//!
//! The rows are synthetic: each reads earlier slots chosen by a fixed generator, not the slots a
//! recorded receiver names, and their inputs are not a flat proof's messages. A row's cost to the
//! prover depends on its form (one product, at most eight terms a form), which these share with
//! the recorded rows, not on which slots it reads.
//!
//! Placement: every key of a registration has one layout, so the rows get a segment of their own,
//! `leafrows`, which [`super::super::cycle_layout`] adds to the table of every key while a test has
//! set [`ROWS`]; only the leaf ([`super::leaf`]) writes it, with one `RowBinExtRegion` of one lane
//! and `2^slot_vars` slots (`outer_vars` = row variables). The Step key carries the segment idle,
//! and the common message schedule (`uniform::Shape`) gives it a rowless region at the leaf's
//! geometry. What the real leaf kind needs instead, and where: `Maps::at`, `cycle_key.rs` (kind at
//! most 3), the selectors of `cycle.rs`, and a segment or the table's free bits reserved for leaf
//! rows in `cycle_layout` (sheetpan team notes, leaves/JUDGMENT.md and KEYS-BY-CODE.md).
use crate::structured::{RowBinExtLin, RowBinExtRegion, RowBinExtTerm};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, GF2_64};
use dsig_slab::Layout;
use std::cell::Cell;

/// The segment of the rows.
pub(crate) const SEGMENT: &str = "leafrows";
/// Input slots before the first row.
const INPUTS: usize = 16;

std::thread_local! {
    /// Rows the leaf of a registration compiled on this thread holds; zero: none, no segment.
    pub(super) static ROWS: Cell<usize> = const { Cell::new(0) };
}

/// Variables of the rows' segment: `2^9` bits a slot, one slot an input or a row.
pub(crate) fn segment_vars() -> Option<usize> {
    let n = ROWS.with(Cell::get);
    (n > 0).then(|| 9 + (n + INPUTS).next_power_of_two().trailing_zeros() as usize)
}

/// The generator of the rows' slots and inputs (SplitMix64).
fn next(s: &mut u64) -> u64 {
    *s = s.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = *s;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}

/// Write the inputs and the rows into the leaf's `leafrows` segment and register their region;
/// nothing when [`ROWS`] is zero.
pub(super) fn install(layout: &Layout, words: &mut [u64], spec: &mut UnifiedStepSpec) -> Result<(), String> {
    let n = ROWS.with(Cell::get);
    if n == 0 {
        return Ok(());
    }
    let seg = layout.id(SEGMENT).ok_or("no leaf rows segment")?;
    let slot_vars = layout.segment(seg).vars - 9;
    let range = layout.word_range(seg);
    let w = &mut words[range];
    let mut s = 0x5f1e_af00_u64;
    let mut vals: Vec<BinExt> = Vec::with_capacity(INPUTS + n);
    for i in 0..INPUTS {
        let x = BinExt(core::array::from_fn(|_| GF2_64(next(&mut s))));
        RowBinExtRegion::write_slot(w, slot_vars, 0, i, x);
        vals.push(x);
    }
    let mut region = RowBinExtRegion::new(seg, 0, slot_vars);
    for r in 0..n {
        let dst = INPUTS + r;
        let mut pick = || (next(&mut s) % dst as u64) as u32;
        let (a, b) = (pick(), pick());
        let c: Vec<u32> = (0..4).map(|_| pick()).collect();
        let mut value = vals[a as usize] * vals[b as usize];
        for &t in &c {
            value ^= vals[t as usize];
        }
        RowBinExtRegion::write_slot(w, slot_vars, 0, dst, value);
        vals.push(value);
        let mut terms: Vec<RowBinExtTerm> = c.into_iter().map(RowBinExtTerm::same).collect();
        terms.push(RowBinExtTerm::same(dst as u32));
        region.push_mul(0, 1, RowBinExtLin::same(a), RowBinExtLin::same(b), RowBinExtLin { terms, constant: BinExt::ZERO });
    }
    region.validate(layout).map_err(|e| format!("leaf rows region: {e:?}"))?;
    spec.binext_regions.push(region);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{Cycle, Size};
    use super::ROWS;
    use super::super::super::work::{Ports, Program, Start};
    use dsig_slab::word_ops::WordCircuitBundle;
    use std::time::Instant;

    const MIX: &[u8] = include_bytes!("../../../descriptors/transition_mixer.wprg");
    const INITIAL: [u64; 4] = [1, 2, 3, 4];

    fn mix(s: [u64; 4], m: u64) -> [u64; 4] {
        [s[1], s[2], s[3], (s[0] ^ m) ^ (s[1] & s[2])]
    }

    /// Prototype, unproved. For each row count of `SF_LEAF_ROWS` (default 0, 24,967, 49,934 and
    /// 99,868: no rows, then one, two and four copies of the recorded multiplier receiver's row
    /// count, `IntMulCRows.receiveRows_ok`) at each size of `SF_LEAF_SIZES` (`compact`, `wide`;
    /// default both): a mixer registration whose leaf holds that many rows, its leaf proved,
    /// one Step proved on it and both verified. Prints registration, leaf and Step ms, receipt
    /// bytes and the free table bits. A count whose segment does not fit the table prints why.
    #[test]
    #[ignore = "proves several cycle registrations; a measurement"]
    fn leaf_with_recorded_shape_rows_timed() {
        let counts: Vec<usize> = std::env::var("SF_LEAF_ROWS")
            .unwrap_or_else(|_| "0,24967,49934,99868".into())
            .split(',')
            .map(|x| x.parse().expect("SF_LEAF_ROWS"))
            .collect();
        let sizes = std::env::var("SF_LEAF_SIZES").unwrap_or_else(|_| "compact,wide".into());
        let program = || {
            let bundle = WordCircuitBundle::from_lean_wprg_bytes(MIX).unwrap();
            let ports = Ports { state_in: (0..4).collect(), state_out: (4..8).collect(), public: vec![8], fixed: vec![] };
            Program::from_bundle(bundle, ports, &[]).unwrap()
        };
        for size in sizes.split(',') {
            let size = match size {
                "compact" => Size::Compact,
                "wide" => Size::Wide,
                other => panic!("SF_LEAF_SIZES: {other}"),
            };
            for &n in &counts {
                ROWS.with(|r| r.set(n));
                let t = Instant::now();
                let cycle = match Cycle::register_sized(program(), Start::Constant(INITIAL.to_vec()), size) {
                    Ok(c) => c,
                    Err(e) => {
                        println!("leaf rows {size:?} {n}: not registered: {e:?}");
                        continue;
                    }
                };
                let reg = t.elapsed().as_secs_f64() * 1e3;
                let t = Instant::now();
                let leaf = cycle.leaf([7; 32]).unwrap();
                let leaf_ms = t.elapsed().as_secs_f64() * 1e3;
                let mut trace = INITIAL.to_vec();
                trace.extend(mix(INITIAL, 3));
                trace.push(3);
                let t = Instant::now();
                let step = cycle.advance([0; 5], &leaf, &trace, [8; 32]).unwrap();
                let step_ms = t.elapsed().as_secs_f64() * 1e3;
                let t = Instant::now();
                cycle.verify([0; 5], &leaf).unwrap();
                cycle.verify([1, 0, 0, 0, 0], &step).unwrap();
                let verify_ms = t.elapsed().as_secs_f64() * 1e3;
                println!(
                    "leaf rows {size:?} {n}: registration {reg:.0} ms, leaf {leaf_ms:.0} ms ({} B), Step on it {step_ms:.0} ms ({} B), \
                     both verified {verify_ms:.0} ms; free table bits {} (DSIG_THREADS {:?})",
                    leaf.len(),
                    step.len(),
                    cycle.free_table_bits(),
                    std::env::var("DSIG_THREADS").ok(),
                );
            }
        }
        ROWS.with(|r| r.set(0));
    }
}
