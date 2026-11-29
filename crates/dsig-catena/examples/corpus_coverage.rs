//! Which `program` definitions of a catena-models checkout reach a dsig region.
//!
//! ```text
//! cargo run --release -p dsig-catena --example corpus_coverage -- <catena-models>/src/catena
//! ```
//!
//! The second argument caps the number of definitions (files are taken whole).
//!
//! Reads every `.hex` file of the directory (the CUDA tile file is left out: the HIP dialect is
//! compiled; files metacat cannot read on their own, the templates catena-models fills in, are
//! listed and left out) after the upstream core stdlib, then for each definition compiles the program
//! pruned to it with the upstream catena-lang compiler and lowers it. Prints one tally line per
//! outcome (compile error, unsupported operation with the reason, lowered), and for the lowered
//! ones the word operations the region uses.

use std::collections::BTreeMap;

use catena_lang::codegen::GpuDialect;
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
            Node::Gamma { arms, .. } => {
                for a in arms.iter() {
                    census(a, out);
                }
                "Gamma".to_owned()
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

/// The operations of the Lean region model (`Dsig.Compiler.PanCatenaWeld.BOp`) cover a census
/// when it has no division, no remainder and no unsigned `>=` (`NotLower`).
fn in_lean_bop(c: &BTreeMap<String, usize>) -> bool {
    !c.contains_key("Div")
        && !c.contains_key("Rem")
        && !c.contains_key(&format!("{:?}", PCmp::NotLower))
}

/// Names of every `program` arrow (declared or defined).
fn program_arrows(raw: &metacat::theory::RawTheorySet) -> std::collections::BTreeSet<String> {
    let key: hexpr::Operation = "program".parse().expect("theory name");
    raw.theories
        .get(&key)
        .map(|t| t.arrows.keys().map(|n| n.as_str().to_owned()).collect())
        .unwrap_or_default()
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
    let texts: Vec<String> = files
        .iter()
        .map(|p| std::fs::read_to_string(p).expect("read .hex"))
        .collect();
    println!("{} .hex files", texts.len());
    // Files with `@name@` placeholders are templates catena-models fills in before compiling;
    // metacat cannot read them as they are. Model variants (`phonon`, `phonon-6`, ...) define
    // the same arrows; a file whose `program` arrows collide with a file already taken is left
    // out. Each file is read once (after the core stdlib), then the taken ones together.
    let core: Vec<&str> = catena_lang::stdlib::core_sources().collect();
    let core_arrows: std::collections::BTreeSet<String> =
        program_arrows(&load(core.iter().copied()).expect("core stdlib"));
    let mut taken: Vec<&str> = core.clone();
    let mut seen = core_arrows.clone();
    let (mut templates, mut variants) = (Vec::new(), Vec::new());
    // The `program` arrows each taken file adds, to compile a file's definitions together.
    let mut groups: Vec<std::collections::BTreeSet<String>> = Vec::new();
    for (p, t) in files.iter().zip(&texts) {
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        let mut with_core = core.clone();
        with_core.push(t);
        match load(with_core) {
            Err(_) => templates.push(name),
            Ok(r) => {
                let own: std::collections::BTreeSet<String> = program_arrows(&r)
                    .difference(&core_arrows)
                    .cloned()
                    .collect();
                if own.iter().any(|a| seen.contains(a)) {
                    variants.push(name);
                } else {
                    seen.extend(own.iter().cloned());
                    groups.push(own);
                    taken.push(t);
                }
            }
        }
    }
    println!(
        "{} templates metacat cannot read as they are: {templates:?}",
        templates.len()
    );
    println!(
        "{} variants colliding with an earlier file: {variants:?}",
        variants.len()
    );
    let raw = load(taken.iter().copied()).expect("metacat reads the taken files");
    println!("{} files taken", taken.len() - core.len());
    let defs = program_definitions(&raw);
    println!("{} program definitions", defs.len());

    let mut tally: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut lowered_ops: BTreeMap<String, usize> = BTreeMap::new();
    let mut lean_ok = Vec::new();
    // Classify one definition of a compiled program.
    let mut classify = |prog: &CatenaProgram, def: &str| -> String {
        match catena_to_region(prog, def) {
            Ok(r) => {
                let mut c = BTreeMap::new();
                census(&r, &mut c);
                for (k, v) in &c {
                    *lowered_ops.entry(k.clone()).or_default() += v;
                }
                if in_lean_bop(&c) {
                    lean_ok.push(def.to_owned());
                }
                "lowered".to_owned()
            }
            Err(CatenaError::Unsupported { reason, .. }) => format!("unsupported: {reason}"),
            Err(e) => format!("{e}"),
        }
    };
    // One compile per file with all its definitions as roots (the per-compile cost dominates);
    // a file whose compile fails is retried definition by definition.
    let start = std::time::Instant::now();
    let defined: std::collections::BTreeSet<&String> = defs.iter().collect();
    let mut done = 0usize;
    for (g, group) in groups.iter().enumerate() {
        if done >= limit {
            break;
        }
        let roots: Vec<&str> = group
            .iter()
            .filter(|d| defined.contains(d))
            .map(String::as_str)
            .collect();
        if roots.is_empty() {
            continue;
        }
        eprintln!(
            "[file {g}/{}, {done} definitions] {:?}",
            groups.len(),
            start.elapsed()
        );
        done += roots.len();
        match CatenaProgram::compile_raw(raw.clone(), &roots, GpuDialect::Hip) {
            Ok(prog) => {
                for def in &roots {
                    let key = classify(&prog, def);
                    tally.entry(key).or_default().push((*def).to_owned());
                }
            }
            Err(_) => {
                for def in &roots {
                    let key = match CatenaProgram::compile_raw(raw.clone(), &[def], GpuDialect::Hip)
                    {
                        Err(CatenaError::Compile(_)) => {
                            "compile error (whole pruned program)".to_owned()
                        }
                        Err(e) => format!("load: {e}"),
                        Ok(prog) => classify(&prog, def),
                    };
                    tally.entry(key).or_default().push((*def).to_owned());
                }
            }
        }
    }
    eprintln!("[done, {done} definitions] {:?}", start.elapsed());
    for (k, v) in &tally {
        let sample: Vec<&str> = v.iter().take(3).map(String::as_str).collect();
        println!("{:5}  {k}   e.g. {sample:?}", v.len());
    }
    println!("operations in lowered regions: {lowered_ops:?}");
    println!(
        "{} lowered definitions use only operations of the Lean region model: {lean_ok:?}",
        lean_ok.len()
    );
}
