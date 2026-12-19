//! A count of what the compiled wiring receiver (`Dsig.Verifier.WiringC.evalAt`) does to evaluate
//! `W~` once, on a real circuit's wiring, under three readings of its copy records:
//!
//! * (a) the receiver as landed (87aa95c13): word and subword copy records summed stretch by
//!   stretch (`WiringC.grp`, `sumRuns`): a stretch is consecutive records of one group of 64
//!   indices whose two positions each step by one 32- or 64-bit unit with one run length; each of
//!   its two sides is one product per group of 64 units it meets (`band`) and one by the run's
//!   bit weight; a record that is not in a unit falls back to two `runAt` and one `addEqMul`.
//! * (b) the slot side of every arx port copy read as one grid per coprocessor part (instance
//!   diagonal by port diagonal: two bands a part), the constraint index laid out (instance, port)
//!   with `2^pv` indices an instance; the witness side stays one record a port piece, summed
//!   stretch by stretch along the witness words only.
//! * (c) (b), with every arx family of at least `WIRING_CENSUS_FAMILY` (default 10) instances
//!   read as one descriptor on the witness side too: per port piece a broadcast (stride 0, about
//!   five products: `eqPrefixSum`), a band (stride a power of two: one product per 64 instances
//!   and one by the bit weight) or an automaton (any other stride, about 25 products per instance
//!   bit).
//!
//! Counts are one evaluation at a general point (`fuse`'s one evaluation, or the sum over today's
//! touched-block evaluations, each side priced in its own block); record visits are one pass over
//! the records (today's receiver makes one pass per touched block). Products are extension
//! products, eqs are `Ops.eq` calls (a table lookup at a block's focus, a product chain at a
//! general point). The lists other than word and subword copies are counted as records only.
//!
//! `WIRING_CENSUS_SLCL` names one or more `.slcl` files (comma separated):
//! `cargo test -p dsig-slab --test wiring_census -- --ignored --nocapture`.

use std::collections::BTreeMap;

use dsig_slab::slab_circuit::LoadedSlabCircuit;

/// The arx call blocks of an `SLCL` file as written (`Dsig.Compiler.SlabCall`'s encoding): per
/// block its params bytes and its families, each `(count, [(off, stride)])` over its input then
/// output ports.
fn call_blocks(bytes: &[u8]) -> Vec<(Vec<u8>, Vec<(usize, Vec<(usize, usize)>)>)> {
    let u32_at = |o: &mut usize| {
        let v = u32::from_le_bytes(bytes[*o..*o + 4].try_into().unwrap()) as usize;
        *o += 4;
        v
    };
    assert_eq!(&bytes[..4], b"SLCL");
    let mut o = 8;
    let n = u32_at(&mut o);
    o += n;
    let blocks = u32_at(&mut o);
    let mut out = Vec::new();
    for _ in 0..blocks {
        let t = u32_at(&mut o);
        o += t;
        let p = u32_at(&mut o);
        let params = bytes[o..o + p].to_vec();
        o += p;
        let (ins, outs, nf) = (u32_at(&mut o), u32_at(&mut o), u32_at(&mut o));
        let mut fams = Vec::new();
        for _ in 0..nf {
            let count = u32_at(&mut o);
            let ports = (0..ins + outs).map(|_| (u32_at(&mut o), u32_at(&mut o))).collect();
            if count > 0 {
                fams.push((count, ports));
            }
        }
        out.push((params, fams));
    }
    out
}

#[derive(Default, Clone, Copy)]
struct Cost {
    products: usize,
    eqs: usize,
    visits: usize,
    stretches: usize,
    fallbacks: usize,
}

impl std::ops::AddAssign for Cost {
    fn add_assign(&mut self, o: Cost) {
        self.products += o.products;
        self.eqs += o.eqs;
        self.visits += o.visits;
        self.stretches += o.stretches;
        self.fallbacks += o.fallbacks;
    }
}

/// One copy record: its two bit positions and run length.
#[derive(Clone, Copy)]
struct Rec {
    p: usize,
    q: usize,
    len: usize,
}

fn unit_ok(d: usize, p: usize, len: usize) -> bool {
    (d == 64 || d == 32) && (p & (d - 1)) + len <= d
}

/// Groups of 64 units met by `m` consecutive units from unit `x`.
fn groups(x: usize, m: usize) -> usize {
    ((x & 63) + m).div_ceil(64)
}

/// A band side of `m` records from position `p` stepping by `d`: one product and one eq per
/// group of 64 units, one product by the bit weight.
fn side(d: usize, p: usize, m: usize) -> Cost {
    let g = groups(p / d, m);
    Cost { products: g + 1, eqs: g, ..Default::default() }
}

/// A record outside the stretch path: `runAt` on each side (one `addEqMul` each, two when the
/// run crosses a word) and the index's `addEqMul`.
fn fallback(r: &Rec, sides: usize) -> Cost {
    let run = |p: usize| 1 + usize::from((p & 63) + r.len > 64);
    let n = if sides == 2 { run(r.p) + run(r.q) } else { run(r.p) } + 1;
    Cost { products: n, eqs: n, fallbacks: 1, ..Default::default() }
}

/// (a): `WiringC.sumRuns` over one list of records (both sides).
fn landed(recs: &[Rec]) -> Cost {
    let mut c = Cost::default();
    for g in recs.chunks(64) {
        c.products += 1;
        c.eqs += 1;
        let mut k = 0;
        while k < g.len() {
            let r = g[k];
            c.visits += 1;
            let more = k + 1 < g.len() && g[k + 1].len == r.len;
            let (dp, dq) = if more { (g[k + 1].p.wrapping_sub(r.p), g[k + 1].q.wrapping_sub(r.q)) } else { (64, 64) };
            if unit_ok(dp, r.p, r.len) && unit_ok(dq, r.q, r.len) {
                let mut m = if more { 2 } else { 1 };
                while k + m < g.len()
                    && g[k + m].len == r.len
                    && g[k + m].p == r.p + m * dp
                    && g[k + m].q == r.q + m * dq
                {
                    m += 1;
                }
                c.visits += m - 1;
                c.stretches += 1;
                c += side(dp, r.p, m);
                c += side(dq, r.q, m);
                k += m;
            } else {
                c += fallback(&r, 2);
                k += 1;
            }
        }
    }
    c
}

/// The witness side alone of one instance's records, laid from an index aligned to `2^pv`
/// (so a group of 64 indices never splits an instance of at most 64 records).
fn witness_side(recs: &[Rec]) -> Cost {
    let mut c = Cost::default();
    for g in recs.chunks(64) {
        let mut k = 0;
        while k < g.len() {
            let r = g[k];
            c.visits += 1;
            let more = k + 1 < g.len() && g[k + 1].len == r.len;
            let dp = if more { g[k + 1].p.wrapping_sub(r.p) } else { 64 };
            if unit_ok(dp, r.p, r.len) {
                let mut m = if more { 2 } else { 1 };
                while k + m < g.len() && g[k + m].len == r.len && g[k + m].p == r.p + m * dp {
                    m += 1;
                }
                c.visits += m - 1;
                c.stretches += 1;
                c += side(dp, r.p, m);
                k += m;
            } else {
                c += fallback(&r, 1);
                k += 1;
            }
        }
    }
    c
}

fn census(path: &str, min_family: usize) {
    let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&bytes).unwrap();
    let pub_io = vec![0u64; circuit.pub_io_words().len()];
    let plan = circuit.build_plan(&pub_io).unwrap();
    let layout = &plan.layout;
    let w = &plan.wiring;

    // Each arx segment's bit range: (offset, end, group, first instance, slot bits).
    let mut segs: Vec<(usize, usize, usize, usize, usize)> = Vec::new();
    for (g, co) in plan.arx_cos.iter().enumerate() {
        for part in &co.parts {
            let log_n = part.instances.trailing_zeros() as usize;
            for id in std::iter::once(part.seg).chain(part.seg_b) {
                let s = layout.segment(id);
                segs.push((s.offset, s.offset + (1usize << s.vars), g, part.first, s.vars - log_n));
            }
        }
    }
    segs.sort_unstable();
    let instance_of = |q: usize| -> Option<(usize, usize)> {
        let i = segs.partition_point(|s| s.0 <= q).checked_sub(1)?;
        let (off, end, g, first, sv) = segs[i];
        (q < end).then(|| (g, first + ((q - off) >> sv)))
    };

    // The call blocks grouped as `arx_groups` groups them (equal params bytes, in order of first
    // block): per group, per instance in coprocessor order, its family (block, family index).
    let blocks = call_blocks(&bytes);
    let mut group_params: Vec<&[u8]> = Vec::new();
    let mut fam_of: Vec<Vec<(usize, usize)>> = Vec::new();
    for (b, (params, fams)) in blocks.iter().enumerate() {
        let g = match group_params.iter().position(|p| *p == params.as_slice()) {
            Some(g) => g,
            None => {
                group_params.push(params);
                fam_of.push(Vec::new());
                group_params.len() - 1
            }
        };
        for (f, (count, _)) in fams.iter().enumerate() {
            fam_of[g].extend(std::iter::repeat_n((b, f), *count));
        }
    }
    assert_eq!(fam_of.len(), plan.arx_cos.len(), "one coprocessor per program");

    let lists: [(&str, Vec<Rec>); 2] = [
        ("word copies", w.word_copies.iter().map(|&(p, q)| Rec { p: p << 6, q: q << 6, len: 64 }).collect()),
        ("subword copies", w.subword_copies.iter().map(|&(p, q, len)| Rec { p, q, len: len as usize }).collect()),
    ];
    println!(
        "\n== {path}: table 2^{} bits, {} arx coprocessors ({} instances), lists: equal {}, fixed {}, word copies {}, fixed words {}, subword copies {}, subword fixed {}, strided copies {}, strided zeros {}, fixed word slices {}",
        layout.bit_vars(),
        plan.arx_cos.len(),
        plan.arx_cos.iter().map(|c| c.instances).sum::<usize>(),
        w.equal.len(),
        w.fixed.len(),
        w.word_copies.len(),
        w.fixed_words.len(),
        w.subword_copies.len(),
        w.subword_fixed.len(),
        w.strided_copies.len(),
        w.strided_zeros.len(),
        w.fixed_word_slices.len()
    );

    let (mut a, mut b, mut c) = (Cost::default(), Cost::default(), Cost::default());
    let mut arx_records = 0usize;
    let mut big_families = BTreeMap::new();
    for (name, recs) in &lists {
        let la = landed(recs);
        a += la;
        // Split the list: arx port copies by (group, instance), the rest as they are.
        let mut per_instance: BTreeMap<(usize, usize), Vec<Rec>> = BTreeMap::new();
        let mut rest = Vec::new();
        for r in recs {
            match instance_of(r.q) {
                Some(key) => per_instance.entry(key).or_default().push(*r),
                None => rest.push(*r),
            }
        }
        arx_records += recs.len() - rest.len();
        let lr = landed(&rest);
        b += lr;
        c += lr;
        let mut lb = Cost::default();
        let mut lc = Cost::default();
        // Per family: its instances' records, for (c)'s descriptor count.
        let mut fam_recs: BTreeMap<(usize, usize, usize), (usize, usize)> = BTreeMap::new();
        for (&(g, i), rs) in &per_instance {
            let ws = witness_side(rs);
            lb += ws;
            let (blk, f) = fam_of[g].get(i).copied().unwrap_or((usize::MAX, 0));
            let n = if blk == usize::MAX { 0 } else { blocks[blk].1[f].0 };
            if n >= min_family {
                let e = fam_recs.entry((g, blk, f)).or_default();
                e.0 += rs.len();
                e.1 += 1;
            } else {
                lc += ws;
            }
        }
        // (b), (c): the slot side, two bands a coprocessor part, and the groups of 64 indices.
        for co in &plan.arx_cos {
            for part in &co.parts {
                // The instance diagonal (one product per 64 instances), the port diagonal (one
                // group: a slot holds at most 64 port units) and their two eq factors.
                let bands = part.instances.div_ceil(64) + 1 + 2;
                lb.products += bands + 1;
                lb.eqs += bands;
                lc.products += bands + 1;
                lc.eqs += bands;
            }
        }
        let groups_b = (recs.len() - rest.len()).div_ceil(64);
        lb.products += groups_b;
        lb.eqs += groups_b;
        // (c): the big families as descriptors on the witness side.
        for (&(_g, blk, f), &(nrec, ninst)) in &fam_recs {
            let (n, ports) = &blocks[blk].1[f];
            let pieces = nrec / ninst.max(1) / ports.len().max(1);
            let iv = n.next_power_of_two().trailing_zeros() as usize;
            for &(_, stride) in ports {
                let per = if stride == 0 {
                    5
                } else if stride.is_power_of_two() {
                    n.div_ceil(64) + 1
                } else {
                    25 * iv
                };
                lc.products += per * pieces.max(1);
                lc.eqs += pieces.max(1);
                lc.visits += 1;
            }
            *big_families.entry(*name).or_insert(0usize) += 1;
        }
        let records_c = per_instance.values().map(Vec::len).sum::<usize>() - fam_recs.values().map(|v| v.0).sum::<usize>();
        lc.products += records_c.div_ceil(64);
        lc.eqs += records_c.div_ceil(64);
        b += lb;
        c += lc;
        println!(
            "  {name}: {} records ({} arx port copies in {} instances, {} other); (a) {} stretches, {} fallbacks",
            recs.len(),
            recs.len() - rest.len(),
            per_instance.len(),
            rest.len(),
            la.stretches,
            la.fallbacks
        );
    }
    let row = |tag: &str, x: &Cost| {
        println!(
            "  {tag}: {:>10} products {:>10} eqs {:>10} record visits ({} stretches, {} fallbacks)",
            x.products, x.eqs, x.visits, x.stretches, x.fallbacks
        )
    };
    println!("  arx port copies {arx_records}; families read as descriptors in (c) (n >= {min_family}): {big_families:?}");
    if !w.families.is_empty() {
        // (f): the plan's own CopyFamily descriptors, the rest of the lists as landed.
        let mut f = a;
        let mut ports = 0usize;
        let mut kinds = [0usize; 3];
        for fam in &w.families {
            let iv = fam.n.next_power_of_two().trailing_zeros() as usize;
            // The block's high eq, the slot side's two bands (instances, ports) and their eqs.
            f.products += 1 + fam.n.div_ceil(64) + 1 + 1;
            f.eqs += 3;
            f.visits += 1;
            for &(_, stride) in &fam.ports {
                let kind = if stride == 0 { 0 } else if stride.is_power_of_two() { 1 } else { 2 };
                kinds[kind] += 1;
                f.products += [5, fam.n.div_ceil(64) + 2, 25 * iv][kind];
                f.eqs += 1;
                f.visits += 1;
            }
            ports += fam.ports.len();
        }
        let copies: usize = w.families.iter().map(|f| f.n * f.ports.len()).sum();
        println!(
            "  plan families: {} descriptors, {ports} ports ({} broadcast, {} power-of-two stride, {} other stride), {copies} port copies",
            w.families.len(),
            kinds[0],
            kinds[1],
            kinds[2]
        );
        row("(f) the plan's CopyFamily lists  ", &f);
    }
    row("(a) landed stretches            ", &a);
    row("(b) slot side one grid per part ", &b);
    row("(c) b + witness descriptors     ", &c);
}

#[test]
#[ignore = "reads WIRING_CENSUS_SLCL"]
fn wiring_census() {
    let paths = std::env::var("WIRING_CENSUS_SLCL").expect("WIRING_CENSUS_SLCL: one or more .slcl paths, comma separated");
    let min_family = std::env::var("WIRING_CENSUS_FAMILY").ok().and_then(|s| s.parse().ok()).unwrap_or(10);
    for path in paths.split(',') {
        census(path, min_family);
    }
}
