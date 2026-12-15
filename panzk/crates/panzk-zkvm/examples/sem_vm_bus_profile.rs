//! Where does a semantic-zkVM proof spend its bits, bytes and time?
//!
//! Runs the embedded recursive-tree evaluator (exec + arena buses) and the lazy Merkle loop
//! (exec + arena + hash buses) at growing sizes and reports, per run:
//! * bits per layout segment of the logical table (the arena and hash pointer segments marked), so
//!   the cost of linking the tables is visible, and the committed table, the dense table of the
//!   segments' live pieces (`dsig_slab::Layout::tiled`);
//! * transparent proof bytes per component (`arena_link`, `hash_link`, `exec_link`, ...);
//! * total prove and verify time.
//!
//! With `DSIG_SLAB_TRACE=1` the slab prover also prints the time of every commit, coprocessor run
//! and opening, which splits the prove time by coprocessor. With `DSIG_PAR_TRACE=1` each run ends
//! with the thread pool's calls by call site (`dsig_field::par::trace_summary`) over its proof and
//! verification, so the parallel calls that claim few workers or run alone show. Each run also
//! prints the bytes the prover's large passes read and wrote (`dsig_field::traffic`, `traffic ...`),
//! which the trace lines split by phase: a count of memory traffic that does not depend on the box.
//!
//! Each run also prints a Keccak-256 digest of the proof (`digest ...`; for the hiding proof, of
//! its `Debug` rendering), so a prover-only change can be checked to leave every byte unchanged.
//!
//! With the argument `zk` anywhere, each run proves and verifies in the hiding mode
//! (`Everyday80` by default, `Standard128` with `zk qrom`) with a fixed test seed.
//! After timing, report the components and the serialized SVZ7 proof, including its trace shape
//! and framing. The EIP-7623 floor assumes a transaction containing only these proof bytes.
//! It excludes the statement, ABI and verifier execution. No transaction is submitted.
//!
//! The transparent proofs are at `BinTarget::Classical128`, or `Qrom128` with the argument `qrom`.
//! Built with `--features comparison-params`, the argument `conventional` selects
//! `BinTarget::Conventional128`, a parameter set for comparisons with systems that use the
//! conventional accounting; it is not a security target (see its docs in `dsig-binfield`), and
//! each run prints what it is worth by this crate's accounting.
//!
//! `cargo run --release -p panzk-zkvm --example sem_vm_bus_profile -- [tree|merkle] [zk] [qrom|conventional] [sizes...]`

use std::time::Instant;

use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_slab::zk::ZkPcsMode;
use panzk_zkvm::sem_vm::{HashSpongeKind, SemExecution, SemVmBinPcsProof, SemVmProgram, SemVmZkProof};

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

fn report(label: &str, prog: &SemVmProgram, exec: &SemExecution, zk_mode: Option<ZkPcsMode>, target: BinTarget) {
    println!("\n=== {label} ===");
    println!(
        "activations {:?}, arena words {}, arena queries {}, hash ops {}",
        exec.activation_counts,
        exec.arena_words.len(),
        exec.arena_queries.len(),
        exec.hash_ops.len()
    );

    for r in prog.regions() {
        println!(
            "  region {:<16} lane {:>4} words ({} used), {} rows (padded {}): {} exec ports, {} arena ports, {} hash ports",
            r.name,
            1usize << r.system.transparent_word_vars(),
            r.system.word_count,
            r.system.num_rows(),
            1usize << r.system.transparent_row_vars(),
            r.exec_ports.len(),
            r.arena_ports.len(),
            r.hash_ports.len()
        );
    }

    let table = prog.assemble_plain_table(exec, false).expect("assemble");
    let total_bits = 1u64 << table.layout.bit_vars();
    let mut segs: Vec<(String, u64)> =
        table.layout.segments().iter().map(|s| (s.name.clone(), 1u64 << s.vars)).collect();
    segs.sort_by(|a, b| b.1.cmp(&a.1));
    let used: u64 = segs.iter().map(|s| s.1).sum();
    println!(
        "table 2^{} bits ({} used by segments); committed 2^{} bits ({} pieces, {} bits)",
        table.layout.bit_vars(),
        used,
        table.layout.committed_vars(),
        table.layout.pieces(),
        table.layout.committed_data_bits()
    );
    for (name, bits) in &segs {
        let note = match name.as_str() {
            n if n == "p_entry" || (n.starts_with('p') && n[1..].parse::<usize>().is_ok()) => "  <- arena pointers",
            n if n.starts_with('q') && n[1..].parse::<usize>().is_ok() => "  <- hash pointers",
            _ => "",
        };
        println!("  seg {:<10} {:>10} bits  {:>5.1}%{}", name, bits, 100.0 * *bits as f64 / total_bits as f64, note);
    }

    dsig_field::par::trace_reset();
    if let Some(mode) = zk_mode {
        let profile = match target {
            BinTarget::Qrom128 => BinZkProfile::Standard128,
            _ => BinZkProfile::Everyday80,
        };
        zk_table_report(prog, exec, mode);
        let t0 = Instant::now();
        let traffic0 = dsig_field::traffic::snapshot();
        let proof = prog.prove_zk_with_mode_with_fixed_seed_for_testing(exec, profile, mode, [0x5a; 32]).expect("prove zk");
        let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
        let traffic = dsig_field::traffic::snapshot().since(traffic0);
        let t1 = Instant::now();
        prog.verify_zk_with_mode(&exec.statement, profile, mode, &proof).expect("verify zk");
        let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
        zk_bytes_report(&proof);
        println!("digest {}", hex(&dsig_field::keccak::keccak256(format!("{proof:?}").as_bytes())));
        println!("zk ({mode:?}, {profile:?}) prove {prove_ms:.1} ms, verify {verify_ms:.1} ms");
        println!("traffic {traffic}");
        print_par_trace();
        return;
    }
    let t0 = Instant::now();
    let traffic0 = dsig_field::traffic::snapshot();
    let proof = prog.prove_binpcs(exec, target, [0x5a; 32]).expect("prove");
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let traffic = dsig_field::traffic::snapshot().since(traffic0);
    let t1 = Instant::now();
    prog.verify_binpcs(&exec.statement, target, &proof).expect("verify");
    let params = dsig_binfield::BinPcsParams::for_target(table.layout.committed_vars(), target).expect("the slab's parameters");
    println!(
        "target {target:?}: {} queries; by this crate's accounting {:.1} RBR bits, {:.1} classical bits at 2^64 queries{}",
        params.queries,
        params.rbr_bits,
        params.classical_bits,
        if target.is_deployable() { "" } else { "  (COMPARISON ONLY, not a security target)" }
    );
    let verify_ms = t1.elapsed().as_secs_f64() * 1e3;
    bytes_report(&proof);
    println!("digest {}", hex(&dsig_field::keccak::keccak256(&proof.to_bytes())));
    println!("prove {prove_ms:.1} ms, verify {verify_ms:.1} ms");
    println!("traffic {traffic}");
    print_par_trace();
}

/// The hiding table: its segments, and how much of it is witness, blinding and padding. The word
/// rows (`entry`, `r<k>`, `keccak`) run hiding on the transparent mode's segments, which hold no
/// blinding rows; a `*_blind` segment is blinding; every other segment is witness; the rest of
/// the table is padding. The hiding table is committed whole (no tiling), and the spine doubles
/// it with a `b = 1` half that is zero past its sparse prefix.
fn zk_table_report(prog: &SemVmProgram, exec: &SemExecution, mode: ZkPcsMode) {
    let layout = prog.zk_layout_with_mode(exec, mode).expect("zk layout");
    let total = 1u64 << layout.bit_vars();
    let (mut data, mut blind) = (0u64, 0u64);
    for s in layout.segments() {
        let bits = 1u64 << s.vars;
        if s.name.ends_with("_blind") {
            blind += bits;
        } else {
            data += bits;
        }
    }
    let pct = |x: u64| 100.0 * x as f64 / total as f64;
    println!(
        "zk table 2^{} bits: witness {} ({:.1}%), blinding {} ({:.1}%), padding {} ({:.1}%)",
        layout.bit_vars(),
        data,
        pct(data),
        blind,
        pct(blind),
        total - data - blind,
        pct(total - data - blind)
    );
    let mut segs: Vec<(String, u64)> = layout.segments().iter().map(|s| (s.name.clone(), 1u64 << s.vars)).collect();
    segs.sort_by(|a, b| b.1.cmp(&a.1));
    for (name, bits) in &segs {
        println!("  zk seg {:<10} {:>10} bits  {:>5.1}%", name, bits, pct(*bits));
    }
}

fn print_par_trace() {
    if let Some(s) = dsig_field::par::trace_summary() {
        print!("{s}");
    }
}

fn hex(d: &[u8]) -> String {
    d.iter().map(|b| format!("{b:02x}")).collect()
}

fn bytes_report(p: &SemVmBinPcsProof) {
    let i = &p.inner;
    let opt = |b: Option<Vec<u8>>| b.map_or(0, |v| v.len());
    let rows: Vec<(&str, usize)> = vec![
        ("opening", p.opening.to_bytes().len()),
        ("entry", i.entry.to_bytes().len()),
        ("regions", i.regions.to_bytes().len()),
        ("arena_link", opt(i.arena_link.as_ref().map(|x| x.to_bytes()))),
        ("keccak", opt(i.keccak.as_ref().map(|x| x.to_bytes()))),
        ("hash_link", opt(i.hash_link.as_ref().map(|x| x.to_bytes()))),
        ("intmul", opt(i.intmul.as_ref().map(|x| x.to_bytes()))),
        ("exec_link", i.exec_link.to_bytes().len()),
        ("wiring", i.wiring.to_bytes().len()),
    ];
    let wire = p.to_bytes().len();
    println!("proof {wire} B:");
    for (name, b) in rows.into_iter().filter(|r| r.1 > 0) {
        println!("  {:<14} {:>8} B  {:>5.1}%", name, b, 100.0 * b as f64 / wire as f64);
    }
}

fn zk_bytes_report(p: &SemVmZkProof) {
    let rows: Vec<(&str, usize)> = vec![
        ("opening", p.opening.byte_len()),
        ("entry", p.entry.inner().byte_len() + p.entry.added_bytes()),
        ("regions", p.regions.inner().byte_len() + p.regions.added_bytes()),
        ("fields", p.fields.iter().map(|x| x.inner().byte_len() + x.added_bytes()).sum()),
        ("keccak", p.keccak.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("intmul", p.intmul.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("exec_link", p.exec_link.inner().byte_len() + p.exec_link.added_bytes()),
        ("wide_exec", p.wide_exec_links.iter().map(|x| x.inner().byte_len() + x.added_bytes()).sum()),
        ("arena_link", p.arena_link.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("hash_link", p.hash_link.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("adjacent", p.adjacent.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("perm", p.perm.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("companions", p.companions.iter().map(|x| x.inner().byte_len() + x.added_bytes()).sum()),
        ("aligned", p.aligned.as_ref().map_or(0, |x| x.inner().byte_len() + x.added_bytes())),
        ("wiring", p.wiring.inner().byte_len() + p.wiring.added_bytes()),
        ("channels", p.channels.iter().map(|x| x.inner().byte_len() + x.added_bytes()).sum()),
    ];
    let components = rows.iter().map(|(_, bytes)| *bytes).sum::<usize>();
    assert_eq!(components, p.byte_len());
    let wire = p.to_bytes();
    let total = wire.len();
    let framing = total.checked_sub(components).expect("components exceed serialized proof");
    println!("zk proof SVZ7 {total} B ({components} B components + {framing} B shape and framing)");
    for (name, b) in rows.into_iter().filter(|r| r.1 > 0) {
        println!("  {:<14} {:>8} B  {:>5.1}%", name, b, 100.0 * b as f64 / total as f64);
    }
    let zeros = wire.iter().filter(|&&b| b == 0).count();
    let tokens = zeros as u64 + 4 * (total - zeros) as u64;
    let floor = 21_000 + 10 * tokens;
    println!("EIP-7623 floor {floor} gas (raw proof only, {zeros} zero bytes, before statement, ABI and execution)");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let zk_mode = if args.iter().any(|a| a == "zk" || a == "uniform") {
        Some(ZkPcsMode::Uniform)
    } else {
        None
    };
    let target = if args.iter().any(|a| a == "qrom") {
        BinTarget::Qrom128
    } else if args.iter().any(|a| a == "conventional") {
        #[cfg(feature = "comparison-params")]
        {
            BinTarget::Conventional128
        }
        #[cfg(not(feature = "comparison-params"))]
        panic!("`conventional` needs a build with `--features comparison-params`")
    } else {
        BinTarget::Classical128
    };
    let which = args.iter().find(|a| matches!(a.as_str(), "tree" | "merkle" | "both")).map_or("both", String::as_str);
    let sizes: Vec<usize> = args.iter().filter_map(|s| s.parse().ok()).collect();

    if which == "tree" || which == "both" {
        let prog = SemVmProgram::embedded_recursive_tree().expect("tree book");
        for depth in if sizes.is_empty() { vec![4, 7, 10] } else { sizes.clone() } {
            let mut arena = Vec::new();
            let root = sample_tree(&mut arena, depth, 0x1234_5678_9ABC_DEF0);
            let exec = prog.execute(0, root, 0, 1 << 40, [1, 2, 3, 4], arena).expect("execute");
            report(&format!("tree depth {depth}"), &prog, &exec, zk_mode, target);
        }
    }
    if which == "merkle" || which == "both" {
        let prog = SemVmProgram::embedded_lazy_merkle_loop(HashSpongeKind::Keccak256).expect("merkle book");
        for depth in if sizes.is_empty() { vec![8, 64, 256] } else { sizes } {
            let mut arena = Vec::new();
            let (leaf, head) = merkle_path(&mut arena, depth);
            let exec = prog.execute(0, leaf, head, 1 << 40, [5, 6, 7, 8], arena).expect("execute");
            report(&format!("merkle depth {depth}"), &prog, &exec, zk_mode, target);
        }
    }
}
