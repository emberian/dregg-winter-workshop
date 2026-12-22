//! Census of two public Lean declarations. With --search, prove 1+1=2
//! under two independently checked derivations and two public envelopes.
mod math_support;
use dsig_slab::zk::resolve_uniform_plan;
use panzk_zkvm::{proof_compiler::ProofCompiler, zolean::*, zolean_export::*};
use std::collections::{BTreeMap, HashSet};
fn main() {
    let f = LeanExportFile::parse(
        &std::fs::read_to_string("panzk/benchmarks/zklean_reproducible/bench_theorems.export")
            .unwrap(),
    )
    .unwrap();
    let a = "ZkLeanBench.one_add_one";
    let e = HolographicExportEnv::from_trusted_lean_export_prefix_for_target(&f, a, &[]).unwrap();
    assert!(e.const_id(a).is_none());
    assert!(e.const_id("ZkLeanBench.u64_roundtrip").is_none());
    let mut cli = std::env::args();
    if cli.any(|x| x == "--verify") {
        let (claim, _) = policy(&e.holo, e.decl_type_hash_in_file(&f, a).unwrap());
        math_support::verify(&claim, cli.next().expect("supply receipt path").into());
        return;
    }
    let p = zklean_semvm_program();
    for t in [a, "ZkLeanBench.u64_roundtrip"] {
        let c = ZoleanDerivationCompiler::compile_poly_theorem_with_options(
            &e,
            &f,
            t,
            &[],
            None,
            false,
        )
        .unwrap();
        let (w, _) = ProofCompiler::new().compile(&e.holo, &c.witness).unwrap();
        let (x, h) = w.execute(&e.holo).unwrap();
        assert_eq!(x.statement.outcome, panzk_zkvm::sem_vm::SemOutcome::Ok);
        assert_eq!(h, e.decl_type_hash_in_file(&f, t).unwrap());
        if t == a && std::env::args().any(|arg| arg == "--search") {
            compete(&e.holo, h, &c.witness, &w);
        }
        println!(
            "{t} {:?} levels={} exprs={} facts={} hashes={} unique={} arena={} queries={} env={}",
            x.statement.outcome,
            w.levels.len(),
            w.exprs.len(),
            w.facts.len(),
            x.hash_ops.len(),
            x.hash_ops.iter().collect::<HashSet<_>>().len(),
            x.arena_words.len(),
            x.arena_queries.len(),
            e.holo.entries.len()
        );
        let mut cnt = BTreeMap::new();
        let mut env = HashSet::new();
        use ZoleanFactRule::*;
        for s in &w.facts {
            if let CiteEnv { env_idx, .. } | CiteEnvCanon { env_idx, .. } = s.rule {
                env.insert(env_idx);
            }
            let k = match s.rule {
                CiteEnv { sub, .. } | CiteEnvCanon { sub, .. } => {
                    ["CiteTyping", "CiteDelta", "CiteRecSchema"][sub as usize]
                }
                BusImportHyp { .. } => "BusImportHyp",
                CtxNil => "CtxNil",
                CtxDecl { .. } => "CtxDecl",
                MemHere { .. } => "MemHere",
                MemThere { .. } => "MemThere",
                EqStruct { sub, .. } => [
                    "Refl",
                    "Symm",
                    "Trans",
                    "TyConv",
                    "CloseEmptyCtx",
                    "AxConvUse",
                    "TyAxUse",
                    "ConvType",
                    "TyOfConv",
                ][sub as usize],
                CongSubstApp { sub, .. } => [
                    "CongApp", "refused", "SortEq", "TySort", "TyFVar", "TyLit", "TyApp",
                    "OpKeep", "OpVar", "OpCong", "HashEquiv",
                ][sub as usize],
                BindIota { sub, .. } => [
                    "Beta",
                    "ZetaLet",
                    "ZetaFVar",
                    "CongBinder",
                    "EtaLam",
                    "ProofIrrel",
                    "NatLit",
                    "TyLam",
                    "TyPi",
                    "TyLet",
                    "IStart",
                    "IStep",
                    "Iota",
                ][sub as usize],
                NatArith { is_mul, .. } => {
                    if is_mul {
                        "NatMul"
                    } else {
                        "NatAdd"
                    }
                }
            };
            *cnt.entry(k).or_insert(0) += 1;
        }
        println!("env indices={} {cnt:?}", env.len());
        let l = p.zk_layout(&x).unwrap();
        for (i, n) in x.activation_counts.iter().enumerate() {
            if *n > 0 {
                println!(
                    "{i} {} {n} {}",
                    p.regions()[i].name,
                    p.regions()[i].system.word_count
                );
            }
        }
        for s in l.segments() {
            println!(
                "{} {}",
                s.name,
                l.segment_data_bits(l.id(&s.name).unwrap()) / 64
            );
        }
        let slots = p
            .zk_mask_slots(&x)
            .unwrap()
            .iter()
            .map(|s| s.slots)
            .sum::<usize>();
        println!(
            "slots={slots} words={} live={}",
            l.words(),
            l.committed_data_bits() / 64
        );
        let (plan, _) = resolve_uniform_plan(&l, slots, dsig_binfield::BinTarget::Qrom128, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain)).unwrap();
        println!("q={} usable={}", plan.params.bit_vars, plan.data_words());
        // A full-digest dependency proxy. Partial digests and semantic uses need separate accounting.
        let hash = x
            .hash_ops
            .iter()
            .map(|&(k, v)| (v, k))
            .collect::<BTreeMap<_, _>>();
        assert_eq!(hash.len(), x.hash_ops.iter().collect::<HashSet<_>>().len());
        let mut reach = HashSet::new();
        let mut stack = vec![x.statement.settled_root];
        while let Some(d) = stack.pop() {
            if let Some(input) = hash.get(&d) {
                if reach.insert(d) {
                    for chunk in input.windows(4) {
                        stack.push(<[u64; 4]>::try_from(chunk).unwrap());
                    }
                }
            }
        }
        println!("backward={} distinct={}", reach.len(), hash.len());
        // Hypothetical capacity probes only. Keep row counts bucketed and reuse the measured mask count.
        assert_eq!(
            l.segment_data_bits(l.id("keccak").unwrap()) / 64,
            325 * x.hash_ops.len().next_power_of_two()
        );
        for hashes in [x.hash_ops.len(), reach.len(), 0] {
            for scale in [1, 2, 4, 8] {
                let mut groups = vec![
                    ("facts", 16 * scale * w.facts.len().next_power_of_two()),
                    (
                        "nodes",
                        8 * scale * (w.exprs.len() + w.levels.len()).next_power_of_two(),
                    ),
                    (
                        "edges",
                        4 * scale * x.activation_counts[13].next_power_of_two(),
                    ),
                ];
                if hashes > 0 {
                    groups.push(("sponge", 325 * hashes.next_power_of_two()));
                }
                let gs: Vec<_> = groups
                    .iter()
                    .map(|&(name, n)| {
                        (
                            name,
                            [dsig_slab::layout::Axis::zero(
                                n.next_power_of_two().ilog2() as usize,
                                n,
                            )],
                        )
                    })
                    .collect();
                let layout = dsig_slab::Layout::tiled(
                    &gs.iter().map(|(s, a)| (*s, &a[..])).collect::<Vec<_>>(),
                )
                .unwrap();
                let (sc, _) =
                    resolve_uniform_plan(&layout, slots, dsig_binfield::BinTarget::Qrom128, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain))
                        .unwrap();
                println!(
                    "scenario {hashes} x{scale} {} q{}",
                    layout.committed_data_bits() / 64,
                    sc.params.bit_vars
                );
            }
        }
        for q in 21..=33 {
            if let Ok(plan) = dsig_binfield::pcs::uniform::UniformPlan::for_slab_128(
                q,
                dsig_binfield::BinTarget::Qrom128,
            ) {
                println!(
                    "q{q} usable={} net={}",
                    plan.data_words(),
                    plan.data_words() as i64
                        - ((slots + 2 * q) * 5).next_multiple_of(1usize << plan.pad_bits) as i64
                );
            }
        }
    }
}

fn compete(
    env: &HolographicEnv,
    goal: dsig_binfield::BinDigest,
    original: &ZoleanWitness,
    optimized: &ZoleanWitness,
) {
    let (claim, classes) = policy(env, goal);
    let profile = claim.profile;
    let mut s = search::Search::new(claim);
    let mut args = std::env::args();
    let save = args
        .find(|a| a == "--save")
        .map(|_| std::path::PathBuf::from(args.next().expect("supply output path")));
    for (name, w) in [("export", original), ("compiled", optimized)] {
        println!("{name} {} facts", w.facts.len());
        for (size, b) in &classes {
            math_support::trial(&mut s, &format!("{name}/{size}"), || {
                ZoleanCert::prove_zklean_zk_oblivious(env, w, b.clone(), profile, [47; 32])
            });
        }
    }
    math_support::finish(s, save);
}

fn policy(
    env: &HolographicEnv,
    goal: dsig_binfield::BinDigest,
) -> (search::Claim, [(&'static str, ZoleanSmoothBucket); 2]) {
    let profile = dsig_binfield::BinZkProfile::Everyday80;
    let book = zklean_semvm_program();
    // One public comparison on the fixed, published theorem. The wider
    // class accommodates both public derivations, even if their costs differ.
    let class = |extra: u8| {
        let mut budget = ZoleanSmoothBucket {
            region_lane_vars: vec![
                3,
                9,
                6,
                3,
                11 + extra,
                5,
                6,
                10,
                6,
                8,
                10 + extra,
                8,
                12 + extra,
                11 + extra,
                3,
                3,
                3,
                3,
                3,
                3,
                3,
                3,
                3,
                3,
            ],
            arena_log_k: 16 + 2 * extra,
            hash_log_instances: 11 + extra,
            fuel_bucket: 0,
        };
        let mut envelope = budget.to_envelope();
        envelope.fuel_bucket = None;
        budget.fuel_bucket = envelope.resolved_fuel_bucket(book).fuel_envelope;
        budget
    };
    let classes = [("small", class(0)), ("wide", class(1))];
    (
        search::Claim {
            domain: ZoleanDomain::ZkLean,
            root: env.env_root,
            goal,
            profile,
            budgets: classes.iter().map(|x| x.1.clone()).collect(),
        },
        classes,
    )
}
