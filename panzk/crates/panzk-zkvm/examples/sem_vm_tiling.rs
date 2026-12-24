//! Where the bits of a `sem_vm` table go (`dsig-v2/notes/tiling.md`, section 1).
//!
//! `cargo run --profile test -p panzk-zkvm --example sem_vm_tiling [tree|merkle] [sizes...]`
//! `cargo run --profile test -p panzk-zkvm --example sem_vm_tiling child [q22|static-reads|fold]...`: the book that verifies a
//! transparent proof, run on one, region by region.
//!
//! For each workload, every segment of the plain table and of the hiding layout
//! ([`SemVmProgram::zk_layout`]) split into data, padding inside an instance (the unused words of a
//! lane, unused ports, the unused rows of a sponge state, the arena's tail), padding instances
//! (lanes and sponge instances past the activation count), blinding halves, and the final power of
//! two. The plain table's axes are its layout's own ([`dsig_slab::Layout::tiled`]), and the
//! committed table is the dense table of their pieces; the hiding layout is not tiled, so its
//! axes are read from the segment names, and the size of a tiling of it is an estimate.

use dsig_binfield::{BinTarget, Destination};
use dsig_slab::{Layout, Pad, SegId};
use panzk_zkvm::sem_vm::{HashSpongeKind, SemBinPcsPolicy, SemExecution, SemOutcome, SemVmProgram};
use panzk_zkvm::solana_squared::step::{fold, step_book};
use panzk_zkvm::verifier_machine::Descriptor;
use panzk_zkvm::transparent_child::{TransparentChild, q22_leaf_child, static_reads_child};

/// What the entries of an axis past its live extent hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Past {
    /// Zeros (unused words, ports, state rows, the arena's tail).
    Zero,
    /// Copies of one padding instance (a region's `en = 0` lanes, zero-message sponge instances).
    Copy,
    /// A hiding segment's blinding half: entry `1` of a one-variable axis, uniform random.
    Blind,
}

/// One axis of a segment's index (least significant first): `vars` index bits, of which the
/// first `live` entries hold data.
#[derive(Clone, Copy, Debug)]
struct Axis {
    vars: usize,
    live: usize,
    past: Past,
}

const fn axis(vars: usize, live: usize, past: Past) -> Axis {
    Axis { vars, live, past }
}

/// The 64 bits of a word: always whole.
const BITS: Axis = axis(6, 64, Past::Zero);

#[derive(Clone, Debug)]
struct SegPlan {
    name: String,
    axes: Vec<Axis>,
    /// The segment's further parts ([`dsig_slab::Layout::tiled_parts`]: the slot block of a
    /// region with field rows), over the same variables and with the same instance axes.
    more: Vec<Vec<Axis>>,
}

/// Bits of one segment by kind.
#[derive(Clone, Copy, Debug, Default)]
struct Bits {
    data: u64,
    pad_inside: u64,
    pad_instances: u64,
    blind: u64,
}

impl Bits {
    fn add(&mut self, o: Bits) {
        self.data += o.data;
        self.pad_inside += o.pad_inside;
        self.pad_instances += o.pad_instances;
        self.blind += o.blind;
    }

    fn total(&self) -> u64 {
        self.data + self.pad_inside + self.pad_instances + self.blind
    }
}

impl SegPlan {
    fn vars(&self) -> usize {
        self.axes.iter().map(|a| a.vars).sum()
    }

    fn bits(&self) -> Bits {
        let total = 1u64 << self.vars();
        let part = |axes: &[Axis], past: Past, f: &dyn Fn(&Axis) -> u64| -> u64 { axes.iter().filter(|a| a.past == past).map(f).product() };
        let of = |past: Past, f: &dyn Fn(&Axis) -> u64| -> u64 { part(&self.axes, past, f) };
        // Data and padding live only in the entries of the blinding axes below their `live`.
        let blind_live = of(Past::Blind, &|a| a.live as u64);
        let (inst_live, inst_all) = (of(Past::Copy, &|a| a.live as u64), of(Past::Copy, &|a| 1u64 << a.vars));
        // An instance's live entries are those of every part.
        let other_live = of(Past::Zero, &|a| a.live as u64) + self.more.iter().map(|p| part(p, Past::Zero, &|a| a.live as u64)).sum::<u64>();
        let other_all = of(Past::Zero, &|a| 1u64 << a.vars);
        Bits {
            data: blind_live * inst_live * other_live,
            pad_inside: blind_live * inst_live * (other_all - other_live),
            pad_instances: blind_live * (inst_all - inst_live) * other_all,
            blind: total - blind_live * inst_all * other_all,
        }
    }
}

/// The axes of the hiding layout's segments ([`SemVmProgram::zk_layout`]): the entry, the regions
/// and the sponge (one lane per instance of the 25-word-per-round system) are the transparent
/// word coprocessors' segments, with no blinding half; the multiplier's segment has one, and the
/// links' blinding segments are all blinding.
fn zk_plans(prog: &SemVmProgram, exec: &SemExecution, layout: &Layout) -> Vec<SegPlan> {
    let lane_vars = |n: usize| n.next_power_of_two().trailing_zeros() as usize;
    layout
        .segments()
        .iter()
        .map(|s| {
            let n = s.name.as_str();
            let blind = axis(1, 1, Past::Blind);
            let axes = if let Some(k) = n.strip_prefix('r').and_then(|k| k.parse::<usize>().ok()) {
                let (r, acts) = (&prog.regions()[k], exec.activation_counts[k]);
                let wv = r.system.transparent_word_vars();
                vec![BITS, axis(wv, r.system.word_count, Past::Zero), axis(lane_vars(acts), acts, Past::Copy)]
            } else if n == "arena" {
                vec![BITS, axis(s.vars - 6, exec.arena_words.len(), Past::Zero)]
            } else if n == "keccak" {
                let words = 25 * (prog.hash_kind().rounds() + 1);
                let wv = words.next_power_of_two().trailing_zeros() as usize;
                let lh = s.vars - 6 - wv;
                vec![BITS, axis(wv, words, Past::Zero), axis(lh, exec.hash_ops.len(), Past::Copy)]
            } else if n.ends_with("_blind") {
                vec![BITS, axis(s.vars - 6, 0, Past::Blind)]
            } else if let Some((kind, k)) = n
                .strip_prefix('p')
                .map(|k| ('p', k))
                .or_else(|| n.strip_prefix('q').map(|k| ('q', k)))
                .or_else(|| n.strip_prefix('c').map(|k| ('c', k)))
                .and_then(|(kind, k)| Some((kind, k.parse::<usize>().ok()?)))
            {
                let (r, acts) = (&prog.regions()[k], exec.activation_counts[k]);
                let ports = match kind {
                    'p' => r.arena_ports.len(),
                    'q' => r.hash_ports.len(),
                    _ => r.exec_ports.len(),
                };
                let pv = ports.max(1).next_power_of_two().trailing_zeros() as usize;
                let lanes = s.vars - 6 - pv;
                vec![BITS, axis(pv, ports, Past::Zero), axis(lanes, acts, Past::Copy)]
            } else if n == "intmul" {
                vec![BITS, axis(s.vars - 7, 1 << (s.vars - 7), Past::Zero), blind]
            } else {
                vec![BITS, axis(s.vars - 6, 1 << (s.vars - 6), Past::Zero)]
            };
            let plan = SegPlan { name: s.name.clone(), axes, more: Vec::new() };
            assert_eq!(plan.vars(), s.vars, "axes of hiding segment {n}");
            plan
        })
        .collect()
}

fn mbit(b: u64) -> String {
    format!("{:.3}M", b as f64 / 1e6)
}

fn pct(a: u64, b: u64) -> String {
    format!("{:.1}%", 100.0 * a as f64 / b as f64)
}

fn log2_ceil(x: u64) -> usize {
    x.max(1).next_power_of_two().trailing_zeros() as usize
}

/// Print the bits of a layout by kind and per segment; returns the totals.
fn report_bits(title: &str, layout: &Layout, plans: &[SegPlan]) -> Bits {
    let table = 1u64 << layout.bit_vars();
    let mut sum = Bits::default();
    println!("  {title}: table 2^{} = {} bits", layout.bit_vars(), mbit(table));
    println!(
        "    {:<12} {:>9} {:>10} {:>10} {:>10} {:>10}",
        "segment", "vars", "data", "in-inst", "pad-inst", "blind"
    );
    for p in plans {
        let b = p.bits();
        sum.add(b);
        println!(
            "    {:<12} {:>9} {:>10} {:>10} {:>10} {:>10}",
            p.name,
            p.vars(),
            mbit(b.data),
            mbit(b.pad_inside),
            mbit(b.pad_instances),
            mbit(b.blind)
        );
    }
    let final_pad = table - sum.total();
    println!(
        "    total: data {} ({}), padding inside instances {} ({}), padding instances {} ({}), blinding {} ({}), between segments 0, final power of two {} ({})",
        mbit(sum.data),
        pct(sum.data, table),
        mbit(sum.pad_inside),
        pct(sum.pad_inside, table),
        mbit(sum.pad_instances),
        pct(sum.pad_instances, table),
        mbit(sum.blind),
        pct(sum.blind, table),
        mbit(final_pad),
        pct(final_pad, table)
    );
    sum
}

/// The axes of the plain table's segments, from its layout: of each part of a segment, an axis of
/// which one entry holds data ([`Pad::Only`]) counting that entry.
fn plain_plans(layout: &Layout) -> Vec<SegPlan> {
    layout
        .segments()
        .iter()
        .enumerate()
        .map(|(i, s)| {
            let mut parts = layout.parts(SegId(i)).iter().map(|part| -> Vec<Axis> {
                core::iter::once(BITS)
                    .chain(part.iter().map(|a| match a.pad {
                        Pad::Repeat => axis(a.vars, a.live, Past::Copy),
                        Pad::Zero => axis(a.vars, a.live, Past::Zero),
                        Pad::Only => axis(a.vars, 1, Past::Zero),
                    }))
                    .collect()
            });
            let plan = SegPlan { name: s.name.clone(), axes: parts.next().expect("a segment has a part"), more: parts.collect() };
            assert_eq!(plan.vars(), s.vars, "axes of segment {}", s.name);
            plan
        })
        .collect()
}

fn report(label: &str, prog: &SemVmProgram, exec: &SemExecution) {
    println!("\n=== {label} ===");
    println!(
        "activations {:?}, arena words {}, hash ops {}",
        exec.activation_counts,
        exec.arena_words.len(),
        exec.hash_ops.len()
    );
    let table = prog.assemble_plain_table(exec, false).expect("assemble");
    let plans = plain_plans(&table.layout);
    let sum = report_bits("plain", &table.layout, &plans);
    let committed = table.layout.committed_data_bits() as u64;
    println!(
        "  committed: {} pieces, {} bits (data {} + one padding instance per segment {}), table 2^{} ({} of it)",
        table.layout.pieces(),
        mbit(committed),
        mbit(sum.data),
        mbit(committed - sum.data),
        table.layout.committed_vars(),
        pct(committed, 1u64 << table.layout.committed_vars())
    );

    let zl = prog.zk_layout(exec).expect("hiding layout");
    let zplans = zk_plans(prog, exec, &zl);
    let zsum = report_bits("hiding (data half; the commitment adds the b = 1 half)", &zl, &zplans);
    // Blinding halves (one variable) become one uniform piece each; the links' own blinding
    // segments stay whole.
    let blinded = zplans.iter().filter(|p| p.axes.iter().any(|a| a.past == Past::Blind && a.vars == 1)).count() as u64;
    let link_blind: u64 = zplans.iter().filter(|p| p.name.ends_with("_blind")).map(|p| 1u64 << p.vars()).sum();
    let copies = zplans.iter().filter(|p| p.axes.iter().any(|a| a.past == Past::Copy && a.live < 1 << a.vars)).count() as u64;
    // A tiling of the hiding table: the data, one padding instance per segment with padding
    // instances, a 2^11-bit uniform piece per blinding half, and the links' blinding segments.
    let inst_bits: u64 = zplans
        .iter()
        .filter(|p| p.axes.iter().any(|a| a.past == Past::Copy && a.live < 1 << a.vars))
        .map(|p| p.axes.iter().filter(|a| a.past == Past::Zero).map(|a| a.live as u64).product::<u64>())
        .sum();
    let tiled_zk = zsum.data + inst_bits + blinded * 2048 + link_blind;
    println!(
        "  hiding tiled (estimate): data {} + {} padding instances ({}) + {} blinding pieces of 2^11 bits + link blinding {} = {} bits (2^{} padded; {} of today's data half)",
        mbit(zsum.data),
        copies,
        mbit(inst_bits),
        blinded,
        mbit(link_blind),
        mbit(tiled_zk),
        log2_ceil(tiled_zk),
        pct(tiled_zk, 1u64 << zl.bit_vars())
    );
}

fn alloc_cons(arena: &mut Vec<u64>, fst: u64, snd: u64) -> u64 {
    let ptr = (arena.len() / 2) as u64;
    arena.push(fst);
    arena.push(snd);
    ptr
}

/// A hash record: cells `p` and `p ^ 1`, so `p` is even (an odd next cell is skipped).
fn alloc_hash(arena: &mut Vec<u64>, h: [u64; 4]) -> u64 {
    if !(arena.len() / 2).is_multiple_of(2) {
        arena.extend([0, 0]);
    }
    let ptr = (arena.len() / 2) as u64;
    arena.extend_from_slice(&h);
    ptr
}

fn sample_tree(arena: &mut Vec<u64>, depth: usize, seed: u64) -> u64 {
    if depth == 0 {
        return alloc_cons(arena, 0, seed);
    }
    let lp = sample_tree(arena, depth - 1, seed.wrapping_mul(17).wrapping_add(3));
    let rp = sample_tree(arena, depth - 1, seed.wrapping_mul(31).wrapping_add(11));
    let pair = alloc_cons(arena, lp, rp);
    alloc_cons(arena, 1, pair)
}

fn merkle_path(arena: &mut Vec<u64>, depth: usize) -> (u64, u64) {
    alloc_cons(arena, 0, 0);
    let leaf_ptr = alloc_hash(arena, [0xAA01, 0xBB02, 0xCC03, 0xDD04]);
    let mut next = 0u64;
    for d in (0..depth).rev() {
        let d = d as u64;
        let sib = alloc_hash(arena, [0x1000 + d, 0x2000 + 3 * d, 0x3000 + 7 * d, 0x4000 + 11 * d]);
        let meta = alloc_cons(arena, d & 1, sib);
        next = alloc_cons(arena, meta, next);
    }
    (leaf_ptr, next)
}

/// What the verifier of the transparent proof `child` costs, region by region: the book emitted for its shape
/// (`transparent_runs.sembook` of `dir`, where there is one), and the one that reads the shape from its heap.
fn child_report(dir: &str, child: &TransparentChild<'_>) {
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm")).join(dir);
    let read = |name: &str| std::fs::read(dir.join(name)).unwrap_or_else(|e| panic!("{}: {e}", dir.join(name).display()));
    let trace = child.record().expect("the child verifies");
    let opening = child
        .opening_arena(&trace, &child.proof.opening.pcs, &read("opening.txplan"), &read("opening.qpplan"))
        .expect("the opening's arena");
    let exports = trace.exports().0;
    let run = |book: &str, (arena, arg0, arg1): (Vec<u64>, u64, u64)| {
        let prog = SemVmProgram::from_lean_book_bytes(&read(book)).expect("the child's book");
        let exec = prog.execute(0, arg0, arg1, 1 << 40, [0; 4], arena).expect("execute");
        println!("\n{} {book}: {:?}", dir.display(), exec.statement.outcome);
        println!("{:<44} {:>7} {:>7} {:>10} {:>6} {:>6} {:>6} {:>6}", "region", "lanes", "words", "bits", "reads", "calls", "perms", "field");
        for (r, n) in prog.regions().iter().zip(&exec.activation_counts) {
            let words = r.system.word_count;
            println!(
                "{:<44} {n:>7} {words:>7} {:>10} {:>6} {:>6} {:>6} {:>6}",
                r.name,
                mbit((64 * n * words) as u64),
                r.arena_ports.len(),
                r.exec_ports.len() + r.adj_ports.len(),
                r.aligned_ports.len(),
                r.field.as_ref().map_or(0, |f| f.live_slots),
            );
        }
        report(book, &prog, &exec);
    };
    if dir.join("transparent_runs.sembook").exists() {
        let (arena, descriptor) = trace.arena(&exports, &opening);
        run("transparent_runs.sembook", (arena, descriptor, 0));
    }
    if dir.join("verifier.sembook").exists() {
        let descriptor = Descriptor::from_bytes(&read("verifier.desc")).expect("the child's descriptor");
        let block = descriptor.main_block(&trace, &exports, &opening).expect("the child's main block");
        let mut arena = opening.clone();
        arena.resize(arena.len().next_multiple_of(8), 0);
        let main = arena.len() as u64 / 2;
        arena.extend(block);
        run("verifier.sembook", (arena, 0, main));
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().is_some_and(|a| a == "child") {
        for a in &args[1..] {
            match a.as_str() {
                "q22" => child_report("transparent_q22", &q22_leaf_child().expect("the q22 leaf")),
                "fold" => {
                    let c = fold::form::child().expect("the fold's child");
                    let child = TransparentChild { program: step_book(), statement: c.statement, policy: SemBinPcsPolicy::new(BinTarget::Everyday80, Destination::Chain), proof: c.proof };
                    child_report("solana_squared_fold", &child);
                }
                "static-reads" => child_report("transparent_static_reads", &static_reads_child().expect("the static-reads child")),
                other => panic!("no child {other}"),
            }
        }
        return;
    }
    let which = args.iter().find(|a| matches!(a.as_str(), "tree" | "merkle" | "both")).map_or("both", String::as_str);
    let sizes: Vec<usize> = args.iter().filter_map(|s| s.parse().ok()).collect();

    if which == "tree" || which == "both" {
        let prog = SemVmProgram::embedded_recursive_tree().expect("tree book");
        for depth in if sizes.is_empty() { vec![10, 13] } else { sizes.clone() } {
            let mut arena = Vec::new();
            let root = sample_tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
            let exec = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).expect("execute");
            report(&format!("tree {depth}"), &prog, &exec);
        }
    }
    if which == "merkle" || which == "both" {
        let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).expect("merkle book");
        for depth in if sizes.is_empty() { vec![512, 4096] } else { sizes } {
            let mut arena = Vec::new();
            let (leaf, head) = merkle_path(&mut arena, depth);
            let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).expect("execute");
            report(&format!("merkle {depth}"), &prog, &exec);
        }
    }
}
