//! Combined counter experiment only. Price a proposed public shape, then
//! check any supplied append logs against that shape and the native planner.
use super::{Result, TARGET, Trace, UniformPlan, load, report};
use panzk_zkvm::sem_vm::SemEffect;
use std::path::Path;

const BANK: usize = 32768;
const DUPLEX: usize = 16384;
// fp_entry through fp_claim_constants. Duplex, sponge, coprocessor and
// constants ceilings are assumptions, tested below against actual logs.
const PREFIX: [usize; 13] = [1, DUPLEX, 64, 2, 52, 128, 74, 2, 37, 4, 4, 74, 512];

fn parents(height: usize, samples: usize) -> usize {
    (0..height).map(|d| samples.min(1 << d)).sum()
}

struct Opening {
    bits: usize,
    start: usize,
    header_words: usize,
    folds: Vec<usize>,
    field_words: usize,
    eq_words: usize,
}

impl Opening {
    fn new(dir: &Path, trace: &mut Trace, bits: usize, start: usize, masks: usize) -> Result<Self> {
        let read = |suffix: &str| -> Result<Vec<usize>> {
            let bytes = std::fs::read(dir.join(format!("q{bits}.{suffix}")))?;
            if bytes.len() % 8 != 0 {
                return Err("partial plan word".into());
            }
            Ok(bytes
                .chunks_exact(8)
                .map(|w| u64::from_le_bytes(w.try_into().unwrap()) as usize)
                .collect())
        };
        let tx = read("txplan")?;
        let qp = read("qpplan")?;
        let p = UniformPlan::for_slab_128(bits, TARGET)
            .map_err(|e| format!("{e:?}"))?
            .params;
        let n = p.fold_schedule.len();
        let nq = p.queries;
        if tx.len() < 14
            || qp.len() != 5 + 5 * n
            || (0..n).any(|s| qp[9 + 5 * s] != p.digest_width().words())
            || qp[0] != tx[7]
            || qp[0] > 65536
            || qp[1..5] != [p.pow_bits as usize, 0, 1, n]
            || tx[8..13]
                != [
                    p.word_vars + p.log_inv_rate - p.fold_schedule[0],
                    nq,
                    0,
                    1,
                    if bits == 20 { 211 } else { 393 },
                ]
        {
            return Err(format!("unexpected q{bits} transcript or merged plan").into());
        }
        let mut at = start;
        let mut row = |suffix: &str, count: usize| -> Result<()> {
            let name = format!("pcs{start}_{suffix}");
            if trace.prog.regions().get(at).is_none_or(|r| r.name != name) {
                return Err(format!("expected {name} at {at}").into());
            }
            trace.counts[at] = count;
            at += 1;
            Ok(())
        };
        row("binpcs_transcript_entry", 1)?;
        row("binpcs_transcript", tx[12])?;
        row("binpcs_queries", nq)?;
        let mut height = p.word_vars + p.log_inv_rate;
        for (s, &k) in p.fold_schedule.iter().enumerate() {
            height -= k;
            if qp[5 + 4 * s..7 + 4 * s] != [k, height] {
                return Err("stage mismatch".into());
            }
            let climb = parents(height, nq);
            println!(
                "  q{bits} stage {s} height={height} leaves<={nq} parents<={climb} lanes={}",
                climb.next_power_of_two()
            );
            row(&format!("binpcs_leaf{s}"), nq)?;
            row(&format!("binpcs_climb{s}"), climb)?;
        }
        let vars = p.final_vars + 1;
        let r = p.log_inv_rate - 1;
        let chunks = p.word_vars.div_ceil(8);
        let keys = 1usize << p.word_vars.div_ceil(chunks);
        for (suffix, count) in [
            ("binpcs_fc_a", 1 << (r + vars.div_ceil(2))),
            ("binpcs_fc_b", 1 << (r + vars / 2)),
            ("binpcs_claims", 1),
            ("binpcs_wsum", 40),
            ("binpcs_frob", 1),
            ("binpcs_sigma", 5),
            ("binpcs_final_eval", 1 << (p.final_vars - 4)),
            ("binpcs_sumcheck_end", 1),
            ("uniform_bank_eq", keys),
            ("uniform_bank_slot", masks),
        ] {
            row(suffix, count)?;
        }
        let stmt = (qp[0] + 4 * n + 1).next_multiple_of(2);
        Ok(Self {
            bits,
            start,
            folds: p.fold_schedule,
            header_words: 2 * (stmt + 2 + 13 + 3) + (5 * (bits + 1)).next_multiple_of(2),
            field_words: 6 * (2 * (1usize << height) + 64 + 64 + 12 + 1 + 2),
            eq_words: 6 * chunks * keys,
        })
    }

    fn bank(&self) -> usize {
        self.start + 12 + 2 * self.folds.len()
    }

    // sem_vm_query_tests::{lay_out,field_advice} and fp_pcs::prepare.
    // Each later fiber reuses at least one symbol. Charging just one
    // reuse gives an upper bound increasing in both m and p.
    fn words(&self, rows: &[usize]) -> usize {
        let mut words = self.header_words;
        for (s, &k) in self.folds.iter().enumerate() {
            let at = self.start + 3 + 2 * s;
            let (m, p) = (rows[at], rows[at + 1]);
            let symbols = if s == 0 {
                1 << k
            } else {
                5 * ((1 << k) - 1) + 2
            };
            words += (m * symbols).next_multiple_of(2) + 6 * m + 8 * (m + p) + 6 * (p + 1 - m);
        }
        words
            + self.field_words
            + 12
            + self.eq_words
            + (5 * rows[self.bank()]).next_multiple_of(2)
            + 64
    }
}

// build_fixed_point_arena. Both counter groups fold two claims. Every
// duplex lane absorbs <=16 words and yields <=1 squeeze. The two final
// values (5 words each) are outside the replayed matrix duplex prefixes.
fn arena(trace: &Trace, openings: &[Opening; 2]) -> usize {
    let rows = &trace.counts;
    let d = rows[1];
    let mut words = 52 + 2 * 26 + 2 * d + (16 * d + 10) + 32 + 6 * d;
    for op in openings {
        let view = op.words(rows);
        println!("  q{} opening_words<={view}", op.bits);
        words = words.next_multiple_of(4) + 4 + view + 12 + 40 + 5 * op.bits;
    }
    words += 2 * 36 + 10 * rows[5] + 2 * (4 + 4) + 64;
    // bankSlot allocates the digest only on the final iteration.
    // Elsewhere charge even disabled branches. Each n-cell
    // allocation aligns to n cells and therefore skips at most n-1 cells.
    let mut alloc = 0;
    for (region, &calls) in trace.prog.regions().iter().zip(rows) {
        for effect in &region.effects {
            if let SemEffect::Alloc { cells, .. } = effect {
                let count = if region.name.ends_with("uniform_bank_slot") {
                    calls.min(1)
                } else {
                    calls
                };
                alloc += count * 2 * (2 * cells.len() - 1);
            }
        }
    }
    println!(
        "  initial_arena<={words} allocations<={alloc} post_arena<={}",
        words + alloc
    );
    words + alloc
}

fn check_log(trace: &mut Trace, path: &str, bank: usize, limit: usize) -> Result<()> {
    let text = std::fs::read_to_string(path)?;
    let number = |key: &str| -> Result<usize> {
        Ok(text
            .split_once(key)
            .ok_or_else(|| format!("missing {key}"))?
            .1
            .split_whitespace()
            .next()
            .ok_or("missing value")?
            .trim_end_matches(',')
            .parse()?)
    };
    let measured = number("inline PCS arena=")?;
    let counts = text
        .split_once(" activations=[")
        .and_then(|(_, s)| s.split_once(']'))
        .ok_or("missing activations")?
        .0
        .split(',')
        .map(|n| n.trim().parse())
        .collect::<std::result::Result<Vec<usize>, _>>()?;
    if counts.len() != trace.counts.len()
        || measured > trace.arena
        || !text.contains("fp children=2 host_openings=0 guest_openings=2 twist=0")
        || !text.contains("fp child recursive=true bit_vars=32 ")
        || !text.contains("fp child recursive=false bit_vars=20 ")
        || number("inline PCS parent bits=")? != 32
        || text.matches("inline PCS arena=").count() != 1
    {
        return Err(format!("{path}: expected one q32 + q20 append within Arena cap").into());
    }
    for (i, (&actual, &cap)) in counts.iter().zip(&trace.counts).enumerate() {
        if actual > cap || (actual == 0) != (cap == 0) {
            return Err(format!("{path}: row {i} has {actual}, cap {cap}").into());
        }
    }
    if number(" absorbed=")? > 16 * counts[1] + 10
        || number(" draws=")? > counts[1]
        || number("logical slots=")? != counts[bank]
    {
        return Err(format!("{path}: transcript or bank mismatch").into());
    }
    let bound = std::mem::replace(&mut trace.counts, counts);
    let max_words = std::mem::replace(&mut trace.arena, measured);
    let (layout, cop) = trace.layout()?;
    let n = dsig_slab::zk::resolve_uniform_plan(&layout, cop, TARGET, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain))
        .map_err(|e| format!("{e:?}"))?
        .0
        .params
        .bit_vars;
    if layout.committed_data_bits() / 64 != number("inline PCS data_words=")?
        || cop != number(" cop_slots=")?
        || n != 32
        || cop + 2 * n > limit
    {
        return Err(format!("{path}: native layout or mask mismatch").into());
    }
    println!(
        "  checked {path} duplex={} arena={measured} slots_in={} slots_out={}",
        trace.counts[1],
        trace.counts[bank],
        cop + 2 * n
    );
    trace.counts = bound;
    trace.arena = max_words;
    Ok(())
}

pub(super) fn run(dir: &str, logs: &[String]) -> Result<()> {
    let dir = Path::new(dir);
    let prog = load(
        dir.join("fp_with_leaf.sembook")
            .to_str()
            .ok_or("invalid path")?,
    )?;
    if prog.name() != "fixed_point_with_both_openings"
        || prog.regions().len() != 90
        || prog.regions()[89].name != "fp_batch_tail"
    {
        return Err("expected combined q20/28/31/32 counter with batch tail".into());
    }
    let mut trace = Trace {
        prog,
        counts: vec![0; 90],
        arena: 0,
    };
    trace.counts[..13].copy_from_slice(&PREFIX);
    trace.counts[89] = 32 + 20;
    let openings = [
        Opening::new(dir, &mut trace, 32, 68, BANK)?,
        Opening::new(dir, &mut trace, 20, 13, 563)?,
    ];
    let bank = openings[0].bank();
    println!("  assumed prefix ceilings {PREFIX:?}");
    let max_arena = arena(&trace, &openings);
    trace.arena = max_arena;
    if trace.arena > 1 << 20 {
        return Err("exceeded 20-bit Arena".into());
    }
    let (layout, cop) = trace.layout()?;
    let n = report("combined envelope", &layout, cop)?;
    let masks = cop + 2 * n;
    if n != 32 || !(BANK / 2 + 1..=BANK).contains(&masks) {
        return Err(format!("no same-class q32 successor: q{n} masks={masks}").into());
    }
    trace.counts[bank] = masks;
    trace.arena = arena(&trace, &openings);
    let (next, next_cop) = trace.layout()?;
    if next_cop != cop || next.descriptor_words() != layout.descriptor_words() {
        return Err("successor changed the envelope layout or slots".into());
    }
    trace.counts[bank] = BANK;
    trace.arena = max_arena;
    println!(
        "  conditional q32 successor masks={masks} spare_bank_rows={}",
        BANK - masks
    );
    for path in logs {
        check_log(&mut trace, path, bank, masks)?;
    }
    Ok(())
}
