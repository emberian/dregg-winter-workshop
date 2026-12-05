//! Which `program` definitions of a catena-models checkout reach a dsig region.
//!
//! ```text
//! cargo run --release -p dsig-catena --example corpus_coverage -- <catena-models>/src/catena
//! ```
//!
//! The second argument caps the number of definitions (files are taken whole).
//!
//! Reads every `.hex` file of the directory (the CUDA tile file is left out: the HIP dialect is
//! compiled), instantiates template placeholders via [`dsig_catena::sources::prepare_sources`],
//! loads them after the upstream core stdlib, then for each definition compiles the program
//! pruned to it with the upstream catena-lang compiler and lowers it. Prints one tally line per
//! outcome (compile error, unsupported operation with the reason, lowered), and for the lowered
//! ones the word operations the region uses.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;
use std::sync::atomic::{AtomicUsize, Ordering};

use catena_lang::codegen::GpuDialect;
use dsig_catena::sources::prepare_sources;
use dsig_catena::{CatenaError, CatenaProgram, catena_to_region, load, program_definitions};
use dsig_hypergraph::pancake_catena_weld::{Node, PCmp, Region, WOp};

/// Count the word operations of `r` and its sub-regions.
fn census(r: &Region, out: &mut BTreeMap<String, usize>) {
    for n in &r.nodes {
        let k = match n {
            Node::Const(_) => "const".to_owned(),
            Node::Word(WOp::Bin(b), ..) => format!("{b:?}"),
            Node::Word(WOp::Cmp(c), ..) => format!("{c:?}"),
            Node::Word(WOp::Div, ..) => "Div".to_owned(),
            Node::Word(WOp::Rem, ..) => "Rem".to_owned(),
            Node::Shift(s, ..) => format!("{s:?}"),
            Node::Gamma { arms, .. } => {
                for a in arms.iter() {
                    census(a, out);
                }
                "Gamma".to_owned()
            }
            Node::Theta { body, .. } => {
                census(body, out);
                "Theta".to_owned()
            }
            other => format!("{other:?}")
                .split([' ', '(', '{'])
                .next()
                .unwrap_or("?")
                .to_owned(),
        };
        *out.entry(k).or_default() += 1;
    }
}

/// The operations of the Lean region model (`Dsig.Compiler.PanCatenaWeld.BOp` + `Gamma` +
/// `Theta`): covers all unsigned/bitwise/shift/div/rem/`>=` word operations, excluding signed
/// comparisons (`Less`, `NotLess`) and `F_p` nodes (`Embed`, `Narrow`, `Box`).
fn in_lean_bop(c: &BTreeMap<String, usize>) -> bool {
    let signed_lt = format!("{:?}", PCmp::Less);
    let signed_ge = format!("{:?}", PCmp::NotLess);
    !c.contains_key(&signed_lt)
        && !c.contains_key(&signed_ge)
        && !c.contains_key("Embed")
        && !c.contains_key("Narrow")
        && !c.contains_key("Box")
}

/// Names of every `program` arrow (declared or defined).
fn program_arrows(raw: &metacat::theory::RawTheorySet) -> BTreeSet<String> {
    let key: hexpr::Operation = "program".parse().expect("theory name");
    raw.theories
        .get(&key)
        .map(|t| t.arrows.keys().map(|n| n.as_str().to_owned()).collect())
        .unwrap_or_default()
}

type Row = (String, String, BTreeMap<String, usize>, bool);

fn classify_one(prog: &CatenaProgram, def: &str) -> Row {
    match catena_to_region(prog, def) {
        Ok(r) => {
            let mut c = BTreeMap::new();
            census(&r, &mut c);
            let ok = in_lean_bop(&c);
            (def.to_owned(), "lowered".to_owned(), c, ok)
        }
        Err(CatenaError::Unsupported { op, reason }) => (
            def.to_owned(),
            format!("unsupported: {reason} ({op})"),
            BTreeMap::new(),
            false,
        ),
        Err(CatenaError::Definition(msg))
            if msg.starts_with("upstream code generation did not lower ") =>
        {
            (
                def.to_owned(),
                "upstream codegen skipped (non-public ABI)".to_owned(),
                BTreeMap::new(),
                false,
            )
        }
        Err(e) => (def.to_owned(), format!("{e}"), BTreeMap::new(), false),
    }
}

/// Compile `roots` as a batch; on failure bisect recursively so a handful of failing roots inside
/// a large file do not force O(N) individual compiles.
fn compile_bisect(raw: &metacat::theory::RawTheorySet, roots: &[String], out: &mut Vec<Row>) {
    if roots.is_empty() {
        return;
    }
    let refs: Vec<&str> = roots.iter().map(String::as_str).collect();
    match CatenaProgram::compile_raw(raw.clone(), &refs, GpuDialect::Hip) {
        Ok(prog) => {
            for def in &refs {
                out.push(classify_one(&prog, def));
            }
        }
        Err(CatenaError::Compile(_)) if roots.len() == 1 => {
            out.push((
                roots[0].clone(),
                "compile error (whole pruned program)".to_owned(),
                BTreeMap::new(),
                false,
            ));
        }
        Err(e) if roots.len() == 1 => {
            out.push((
                roots[0].clone(),
                format!("load: {e}"),
                BTreeMap::new(),
                false,
            ));
        }
        Err(_) => {
            let mid = roots.len() / 2;
            compile_bisect(raw, &roots[..mid], out);
            compile_bisect(raw, &roots[mid..], out);
        }
    }
}

fn main() {
    let dir = std::env::args()
        .nth(1)
        .expect("usage: corpus_coverage <catena-models>/src/catena [max definitions]");
    let limit: usize = std::env::args()
        .nth(2)
        .map_or(usize::MAX, |s| s.parse().expect("max definitions"));
    let mut files: Vec<_> = std::fs::read_dir(&dir)
        .expect("read directory")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| p.extension().is_some_and(|x| x == "hex"))
        .filter(|p| p.file_name().is_some_and(|n| n != "qwen35_tile_cuda.hex"))
        .collect();
    files.sort();
    let raw_texts: Vec<String> = files
        .iter()
        .map(|p| std::fs::read_to_string(p).expect("read .hex"))
        .collect();
    let texts: Vec<String> = prepare_sources(raw_texts.iter().map(String::as_str));
    println!("{} .hex files", texts.len());

    let core: Vec<&str> = catena_lang::stdlib::core_sources().collect();
    let core_arrows: BTreeSet<String> =
        program_arrows(&load(core.iter().copied()).expect("core stdlib"));
    let mut taken: Vec<&str> = core.clone();
    let mut seen = core_arrows.clone();
    let (mut unreadable, mut variants) = (Vec::new(), Vec::new());
    let mut groups: Vec<(String, BTreeSet<String>)> = Vec::new();
    for (p, t) in files.iter().zip(&texts) {
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        let mut with_core = core.clone();
        with_core.push(t);
        match load(with_core) {
            Err(e) => {
                eprintln!("[unreadable {name}] {e}");
                unreadable.push(name);
            }
            Ok(r) => {
                let own: BTreeSet<String> = program_arrows(&r)
                    .difference(&core_arrows)
                    .cloned()
                    .collect();
                if own.iter().any(|a| seen.contains(a)) {
                    variants.push(name);
                } else {
                    seen.extend(own.iter().cloned());
                    groups.push((name, own));
                    taken.push(t);
                }
            }
        }
    }
    println!(
        "{} templates metacat cannot read after prepare_sources: {unreadable:?}",
        unreadable.len()
    );
    println!(
        "{} variants colliding with an earlier file: {variants:?}",
        variants.len()
    );
    let raw = load(taken.iter().copied()).expect("metacat reads the taken files");
    println!("{} files taken", taken.len() - core.len());
    let defs = program_definitions(&raw);
    println!("{} program definitions", defs.len());

    let defined: BTreeSet<&String> = defs.iter().collect();
    let mut work: Vec<(String, Vec<String>)> = Vec::new();
    let mut total_defs = 0usize;
    for (name, group) in &groups {
        if total_defs >= limit {
            break;
        }
        let roots: Vec<String> = group
            .iter()
            .filter(|d| defined.contains(d))
            .cloned()
            .collect();
        if roots.is_empty() {
            continue;
        }
        total_defs += roots.len();
        work.push((name.clone(), roots));
    }

    let start = std::time::Instant::now();
    let next_file = AtomicUsize::new(0);
    let done_files = AtomicUsize::new(0);
    let results: Mutex<Vec<Row>> = Mutex::new(Vec::new());
    let n_threads = std::thread::available_parallelism()
        .map(|n| n.get().min(10))
        .unwrap_or(4);
    std::thread::scope(|s| {
        for _ in 0..n_threads {
            s.spawn(|| loop {
                let idx = next_file.fetch_add(1, Ordering::Relaxed);
                let Some((name, roots)) = work.get(idx) else {
                    break;
                };
                let mut local = Vec::with_capacity(roots.len());
                compile_bisect(&raw, roots, &mut local);
                let lowered = local.iter().filter(|r| r.1 == "lowered").count();
                results.lock().unwrap().extend(local);
                let d = done_files.fetch_add(1, Ordering::Relaxed) + 1;
                eprintln!(
                    "[{d}/{} {name}: {lowered}/{} lowered] {:?}",
                    work.len(),
                    roots.len(),
                    start.elapsed()
                );
            });
        }
    });

    let mut tally: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut lowered_ops: BTreeMap<String, usize> = BTreeMap::new();
    let mut lean_ok = Vec::new();
    let mut rows = results.into_inner().unwrap();
    rows.sort_by(|a, b| a.0.cmp(&b.0));
    for (def, key, c, ok) in rows {
        for (k, v) in c {
            *lowered_ops.entry(k).or_default() += v;
        }
        if ok {
            lean_ok.push(def.clone());
        }
        tally.entry(key).or_default().push(def);
    }
    eprintln!("[done, {total_defs} definitions] {:?}", start.elapsed());
    let mut sorted: Vec<(&String, &Vec<String>)> = tally.iter().collect();
    sorted.sort_by(|a, b| b.1.len().cmp(&a.1.len()).then(a.0.cmp(b.0)));
    for (k, v) in sorted {
        let sample: Vec<&str> = v.iter().take(4).map(String::as_str).collect();
        println!("{:5}  {k}   e.g. {sample:?}", v.len());
    }
    println!("operations in lowered regions: {lowered_ops:?}");
    println!(
        "{} lowered definitions use only operations of the Lean region model",
        lean_ok.len()
    );
}
