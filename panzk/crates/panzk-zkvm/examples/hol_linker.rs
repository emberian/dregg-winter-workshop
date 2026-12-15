//! Link two previously issued, closed HOL receipts through their public
//! interfaces. No parent DAG, port salt, prover seed or article is loaded.
//! Usage: hol_linker SINGLE EIGHT INDEX [--prove OUT | --verify LINK]
#[path = "repository/identity.rs"]
mod identity;
#[path = "math_support/prime.rs"]
mod prime;
use dsig_binfield::{BinDigest, BinZkProfile};
use panzk_zkvm::{
    zkhol::{Builder, Dag, check_dag},
    zolean::{
        HolTheory, ZoleanCert, ZoleanDomain, ZoleanSmoothBucket, execute_hol_semvm,
        expr_hash_to_digest48, hol_sequent_hash48, search::Claim, zkhol_semvm_program,
    },
};
use std::{fs, io::Write, time::Instant};
const SINGLE: [u32; 1] = [2026];
const EIGHT: [u32; 8] = [2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033];
const PROFILE: BinZkProfile = BinZkProfile::Everyday80;

// Each token is issued only after checking an exact, closed goal under
// PRIME_ROOT. A catalog entry or a claimed type alone cannot issue one.
struct Lemma {
    goal: BinDigest,
}
fn verify_input(bounds: &[u32], bytes: &[u8]) -> Result<Lemma, String> {
    let goal = prime::requested_goal(bounds);
    let claim = prime::prime_claim(goal, &prime::budgets(bounds.len(), true));
    claim
        .verify(bytes)
        .map_err(|e| format!("parent verification: {e:?}"))?;
    Ok(Lemma { goal })
}

struct Interface {
    builder: Builder,
    terms: Vec<u32>,
    theory: HolTheory,
    goal: BinDigest,
}
impl Interface {
    fn new(parents: &[Lemma], index: usize) -> Result<Self, String> {
        let selected = *EIGHT.get(index).ok_or("projection outside public tuple")?;
        let mut b = prime::library_builder();
        let single = prime::terms(&mut b, &SINGLE)[0];
        let terms = prime::terms(&mut b, &EIGHT);
        let bundle = b.bundle_goal(&terms)?;
        b.axiom(&[], single);
        b.axiom(&[], bundle);
        let empty = b.hlist(&[]);
        let d = Dag {
            w: b.peek(),
            axs: vec![(empty, single), (empty, bundle)],
            steps: vec![],
        };
        check_dag(&d)?;
        let theory = HolTheory::from_dag(&d);
        prime::check_signature(&theory.tables);
        if !theory
            .axiom_seq_hashes
            .iter()
            .copied()
            .map(expr_hash_to_digest48)
            .eq(parents.iter().map(|p| p.goal))
        {
            return Err("undischarged or reordered library imports".into());
        }
        let goal = prime::requested_goal(&[SINGLE[0], selected]);
        Ok(Self {
            builder: b,
            terms,
            theory,
            goal,
        })
    }

    fn claim(&self) -> Claim {
        // Public capacity for this eight-way projection and pair.
        let mut budget = ZoleanSmoothBucket {
            region_lane_vars: vec![3, 4, 4, 11, 9, 9, 8, 8, 9, 4, 4, 3],
            hash_log_instances: 11,
            arena_log_k: 16,
            fuel_bucket: 0,
        };
        let mut envelope = budget.to_envelope();
        envelope.fuel_bucket = None;
        budget.fuel_bucket = envelope
            .resolved_fuel_bucket(zkhol_semvm_program())
            .fuel_envelope;
        Claim {
            domain: ZoleanDomain::ZkHol,
            root: self.theory.theory_root,
            goal: self.goal,
            profile: PROFILE,
            budgets: vec![budget],
        }
    }

    fn derive(self, index: usize) -> Result<Dag, String> {
        let mut b = self.builder;
        let a = b.use_axiom(0);
        let tuple = b.use_axiom(1);
        let selected = b.project_bundle(tuple, &self.terms, index)?;
        let root = b.bundle(&[a, selected])?;
        let d = b.finish();
        check_dag(&d)?;
        if HolTheory::from_dag(&d).theory_root != self.theory.theory_root {
            return Err("different library for link".into());
        }
        let s = &d.steps[root as usize];
        if root as usize + 1 != d.steps.len()
            || hol_sequent_hash48(&d.w.ar, s.hyps, s.concl) != self.goal
        {
            return Err("different conclusion for link".into());
        }
        Ok(d)
    }
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args == ["--imports"] {
        for bounds in [SINGLE.as_slice(), EIGHT.as_slice()] {
            let c = prime::prime_claim(
                prime::requested_goal(bounds),
                &prime::budgets(bounds.len(), true),
            );
            let id = identity::hex(&identity::theorem(&c));
            for b in &c.budgets {
                println!("{id} {}", identity::hex(&identity::permit(&c, b)));
            }
        }
        return Ok(());
    }
    let [single, tuple, index, options @ ..] = args.as_slice() else {
        return Err("expected SINGLE EIGHT INDEX [--prove OUT | --verify LINK]".into());
    };
    let index: usize = index.parse().map_err(|_| "invalid index")?;
    let read = |p: &str| fs::read(p).map_err(|e| e.to_string());
    let a = read(single)?;
    let b = read(tuple)?;
    let t = Instant::now();
    let verified = [verify_input(&SINGLE, &a)?, verify_input(&EIGHT, &b)?];
    let parent_time = t.elapsed();
    let t = Instant::now();
    let interface = Interface::new(&verified, index)?;
    let setup = t.elapsed();
    println!(
        "parents {} B checked {:?}, public interface {:?}",
        a.len() + b.len(),
        parent_time,
        setup
    );
    let claim = interface.claim();
    if let [opt, path] = options
        && opt == "--verify"
    {
        // Independent verifier reconstructs only the admitted theory and
        // requested result. The derivation is never invoked on this path.
        let bytes = read(path)?;
        let t = Instant::now();
        claim
            .verify(&bytes)
            .map_err(|e| format!("linked theorem: {e:?}"))?;
        println!(
            "link {} B verified {:?}, complete {} B",
            bytes.len(),
            t.elapsed(),
            a.len() + b.len() + bytes.len()
        );
        return Ok(());
    }
    let t = Instant::now();
    let d = interface.derive(index)?;
    let direct = t.elapsed();
    let t = Instant::now();
    check_dag(&d)?;
    let check = t.elapsed();
    println!(
        "public link build + check {direct:?}, DAG check {check:?}, {} steps {} nodes {} memos",
        d.steps.len(),
        d.w.ar.len(),
        d.w.memo.len()
    );
    if options.is_empty() {
        return Ok(());
    }
    let theory = HolTheory::from_dag(&d);
    let target = d.steps.len() - 1;
    let (trace, goal) = execute_hol_semvm(&d, &theory, target).map_err(|e| format!("{e:?}"))?;
    assert_eq!(goal, claim.goal);
    println!(
        "link shape {:?}, arena {} hashes {}",
        trace.activation_counts,
        trace.arena_words.len(),
        trace.hash_ops.len()
    );
    let [opt, path] = options else {
        return Err("bad arguments".into());
    };
    if opt != "--prove" {
        return Err("unknown option".into());
    }
    let t = Instant::now();
    let cert = ZoleanCert::prove_zkhol_zk_oblivious(
        &d,
        &theory,
        target,
        claim.budgets[0].clone(),
        PROFILE,
        [65; 32],
    )
    .map_err(|e| format!("{e:?}"))?;
    let bytes = cert.to_bytes();
    let prove = t.elapsed();
    let t = Instant::now();
    claim
        .verify(&bytes)
        .map_err(|e| format!("link verification: {e:?}"))?;
    println!(
        "new proof {} B, produce {prove:?}, check {:?}, total {} B",
        bytes.len(),
        t.elapsed(),
        a.len() + b.len() + bytes.len()
    );
    fs::File::create_new(path)
        .and_then(|mut f| f.write_all(&bytes))
        .map_err(|e| e.to_string())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1)
    }
}
