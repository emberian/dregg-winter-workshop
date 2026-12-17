//! Profile an opening book from a measured trace: the arena size and per-region
//! activation counts that fp_pcs.rs prints (`arena=N lanes=[..]`). No witness or
//! proof is created.
//!
//!     profile_recursive_shape BOOK ARENA COUNTS LIVE BANK_CAP ARENA_CAP
//!     profile_recursive_shape Q30_BOOK - envelope - - -
//!     profile_recursive_shape --combined DIR LOG...
//!
//! COUNTS is comma-separated; `-` leaves LIVE or a cap unset.
use dsig_binfield::{
    BinTarget,
    pcs::{WORD_CLAIM_INDEX_BITS, uniform::UniformPlan},
};
use dsig_slab::{Layout, SegId, zk::resolve_uniform_plan};
#[path = "../src/fp_shape_trial.rs"]
mod fp_shape_trial;
#[path = "profile_recursive_shape/combined.rs"]
mod combined;
use panzk_zkvm::sem_vm;
use panzk_zkvm::sem_vm::{SemExecution, SemOutcome, SemVmProgram, SemVmStatement};
use std::error::Error;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const TARGET: BinTarget = BinTarget::Qrom148;

struct Trace {
    prog: SemVmProgram,
    counts: Vec<usize>,
    arena: usize,
}

impl Trace {
    fn layout(&self) -> Result<(Layout, usize)> {
        if self.prog.regions().len() != self.counts.len()
            || self.prog.regions().iter().any(|r| !r.hash_ports.is_empty())
        {
            return Err(
                "expected one activation count per region and no dynamic hash table".into(),
            );
        }
        // zk_layout reads activation counts, arena length, and hash count only.
        // Every profiled book uses aligned hashes and in-place permutations.
        let shape = SemExecution {
            statement: SemVmStatement {
                entry_region: 0,
                arg0: 0,
                arg1: 0,
                fuel_limit: 0,
                pre_root: [0; 4],
                ret0: 0,
                fuel_out: 0,
                outcome: SemOutcome::Ok,
                settled_root: [0; 4],
                args: Vec::new(),
                outs: Vec::new(),
            },
            post_root: [0; 4],
            activation_counts: self.counts.clone(),
            region_lane_inputs: vec![],
            arena_words: vec![0; self.arena],
            arena_queries: vec![],
            hash_ops: vec![],
        };
        let slots = self
            .prog
            .zk_mask_slots(&shape)
            .map_err(|e| format!("{e:?}"))?;
        let mut costs = std::collections::BTreeMap::new();
        for row in &slots {
            *costs.entry(row.family).or_insert(0usize) += row.slots;
        }
        let cop: usize = costs.values().sum();
        println!("  output masks before batch={cop} by_family={costs:?}");
        let shared: usize = slots.iter().map(|r| r.experimental_shared_slots).sum();
        let arena_saved: usize = slots
            .iter()
            .filter(|r| r.family == "arena_link")
            .map(|r| r.slots - r.experimental_shared_slots)
            .sum();
        println!(
            "  experimental pointer sharing: arena saves {arena_saved} masks, all links save {} (joint hiding open)",
            cop - shared
        );
        let layout = self.prog.zk_layout(&shape).map_err(|e| format!("{e:?}"))?;
        Ok((layout, cop))
    }

    fn breakdown(&self, layout: &Layout) {
        let mut regions = 0;
        let mut ptrs = 0;
        let mut bank = 0;
        let mut inactive = 0;
        let mut rounding = 0;
        let mut arena = 0;
        println!(
            "  region                                     calls    lanes   words/lane   committed   inactive   field_rounding  arena_ptr"
        );
        for (k, region) in self.prog.regions().iter().enumerate() {
            let calls = self.counts[k];
            if calls == 0 {
                continue;
            }
            let lanes = calls.next_power_of_two();
            let data = |s: String| {
                layout
                    .id(&s)
                    .map_or(0, |id| layout.segment_data_bits(id) / 64)
            };
            let words = data(format!("r{k}"));
            let ptr = data(format!("p{k}"));
            let width = words / lanes;
            let tight = region.field.as_ref().map_or(region.system.word_count, |f| {
                f.body_words + 5 * f.live_slots
            });
            let pad = (lanes - calls) * width;
            let excess = (width - tight) * lanes;
            println!(
                "  {:<40} {:8} {:8} {:12} {:11} {:10} {:16} {:10}",
                region.name, calls, lanes, width, words, pad, excess, ptr
            );
            if region.name.ends_with("uniform_bank_slot") {
                bank += words + ptr;
            }
            regions += words;
            inactive += pad;
            rounding += excess;
        }
        for (i, s) in layout.segments().iter().enumerate() {
            let words = layout.segment_data_bits(SegId(i)) / 64;
            if s.name.starts_with('p') {
                ptrs += words;
            }
            if s.name == "arena" {
                arena = words;
            }
        }
        let live = layout.committed_data_bits() / 64;
        println!(
            "  regions={regions} arena_pointers={ptrs} arena={arena} other={} total={live}",
            live - regions - ptrs - arena
        );
        println!(
            "  included: bank_region_and_pointers={bank} inactive_region_words={inactive} field_rounding={rounding} (overlap)"
        );
    }

    fn retile(
        &self,
        layout: &Layout,
        tight: bool,
        cap: Option<usize>,
        arena_cap: Option<usize>,
    ) -> Result<Layout> {
        if arena_cap.is_some_and(|n| n < self.arena) {
            return Err("Arena ceiling below measured words".into());
        }
        if cap.is_some_and(|n| {
            self.prog
                .regions()
                .iter()
                .zip(&self.counts)
                .any(|(r, &calls)| r.name.ends_with("uniform_bank_slot") && n < calls)
        }) {
            return Err("bank ceiling below measured slots".into());
        }
        fp_shape_trial::retile(self.prog.regions(), layout, tight, cap, arena_cap)
    }
}

fn report(label: &str, layout: &Layout, cop_slots: usize) -> Result<usize> {
    let (plan, reserved) =
        resolve_uniform_plan(layout, cop_slots, TARGET).map_err(|e| format!("{e:?}"))?;
    let n = plan.params.bit_vars;
    let live = layout.committed_data_bits() / 64;
    println!(
        "  {label}: logical={} live={live} tiled_bits={} pcs_bits={n} placed_pieces={}",
        layout.words(),
        layout.committed_vars(),
        reserved.pieces()
    );
    for b in n - 1..=n {
        let Ok(candidate) = UniformPlan::for_slab_128(b, TARGET) else {
            continue;
        };
        let total = 1usize << (b - 6);
        let pad = 1usize << candidate.pad_bits;
        let uniform = candidate.uniform_rows << candidate.row_bits();
        let usable = candidate.data_words();
        let bank = 5 * (cop_slots + 2 * b);
        let aligned = bank.next_multiple_of(pad);
        let margin = usable as i64 - live as i64 - aligned as i64;
        println!(
            "    q{b} raw={total} uniform={uniform} pads={} usable={usable} bank={bank} align={} margin={margin}",
            total - usable - uniform,
            aligned - bank
        );
    }
    // At fixed bit_vars a bank grows from the front of free space. Find
    // the exact last fitting slot count including alignment and index policy.
    let fits = |slots: usize| {
        layout
            .place_with_reserved(n, &plan.reserved_blocks(), 5 * slots, 1 << plan.row_bits())
            .is_ok_and(|r| r.bank_index_mask().count_ones() <= WORD_CLAIM_INDEX_BITS)
    };
    let mut lo = cop_slots + 2 * n;
    let mut hi = (plan.data_words() - live) / 5 + 1;
    while lo + 1 < hi {
        let mid = lo + (hi - lo) / 2;
        if fits(mid) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    println!("    q{n} max_total_slots={lo}");
    Ok(n)
}

// Reattach the VP channel of a fixed-point book. The serialized regions
// alone omit this registration; it changes the mask count, not the layout.
fn load(path: &str) -> Result<SemVmProgram> {
    let base =
        SemVmProgram::from_lean_book_bytes(&std::fs::read(path)?).map_err(|e| format!("{e:?}"))?;
    if !matches!(
        base.name(),
        "fixed_point_semvm_verifier" | "fixed_point_with_leaf_opening" | "fixed_point_with_both_openings"
            | "fixed_point_with_upgrade_opening" | "fixed_point_with_hol_pair" | "fixed_point_statement_journal"
    ) {
        return Ok(base);
    }
    panzk_zkvm::fixed_point_recursion::attach_fixed_point_channel(base)
        .map_err(|e| format!("{e:?}").into())
}

fn main() -> Result<()> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if let [mode, dir, logs @ ..] = &args[..] {
        if mode == "--combined" {
            return combined::run(dir, logs);
        }
    }
    let [path, arena, counts, live, cap, arena_cap] = &args[..] else {
        return Err("usage: BOOK ARENA COUNTS LIVE BANK_CAP ARENA_CAP (see the module doc)".into());
    };
    let envelope = counts == "envelope";
    let prog = load(path)?;
    let trace = if envelope {
        if prog.name() != "uniform_child_opening"
            || prog.regions().len() != 21
            || prog.regions()[20].name != "uniform_bank_slot"
        {
            return Err("expected standalone q30 opening book".into());
        }
        println!(
            "  fixed q30 envelope, maximum honest Arena={} cap={} slots={}",
            fp_shape_trial::arena_bound(),
            fp_shape_trial::ARENA,
            fp_shape_trial::BANK
        );
        Trace {
            prog,
            counts: fp_shape_trial::envelope(),
            arena: fp_shape_trial::arena_bound(),
        }
    } else {
        Trace {
            prog,
            counts: counts
                .split(',')
                .map(str::parse)
                .collect::<std::result::Result<_, _>>()?,
            arena: arena.parse()?,
        }
    };
    if trace.arena > (1 << 28) || trace.counts.iter().any(|&n| n > 1 << 27) {
        return Err("shape exceeds profiling limit".into());
    }
    let (layout, cop) = trace.layout()?;
    let cap = if envelope {
        Some(fp_shape_trial::BANK)
    } else {
        (cap != "-").then(|| cap.parse()).transpose()?
    };
    let arena_cap = if envelope {
        Some(fp_shape_trial::ARENA)
    } else {
        (arena_cap != "-").then(|| arena_cap.parse()).transpose()?
    };
    if live != "-" {
        let observed: usize = live.parse()?;
        if layout.committed_data_bits() / 64 == observed {
            println!("  measured total matches native layout");
        } else if trace
            .retile(&layout, true, cap, arena_cap)?
            .committed_data_bits()
            / 64
            == observed
        {
            println!("  measured total matches exact cuts and supplied caps");
        } else {
            return Err("measured total differs: check book, Arena size class and caps".into());
        }
    }
    trace.breakdown(&layout);
    let n = report("native", &layout, cop)?;
    println!(
        "  next proof shape: bit_vars={n} masks={} bank_words={}",
        cop + 2 * n,
        5 * (cop + 2 * n)
    );
    report(
        "exact static cuts",
        &trace.retile(&layout, true, None, None)?,
        cop,
    )?;
    if cap.is_some() || arena_cap.is_some() {
        for (tight, name) in [(false, "caps"), (true, "caps + exact static cuts")] {
            let n = report(name, &trace.retile(&layout, tight, cap, arena_cap)?, cop)?;
            if envelope && tight && (n != 30 || cop + 2 * n > fp_shape_trial::BANK) {
                return Err("q30 envelope fails to retain its own capacity".into());
            }
            if let Some(bound) = cap {
                println!(
                    "    next mask ceiling slack={}",
                    bound as i64 - (cop + 2 * n) as i64
                );
            }
        }
    }
    Ok(())
}
