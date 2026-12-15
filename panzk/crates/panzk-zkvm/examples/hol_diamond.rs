//! A proof DAG with one shared, published HOL theorem and three new
//! conditional certificates. See docs/notes/hol-diamond.md.
#[path = "repository/identity.rs"]
mod identity;
#[path = "hol_diamond/plan.rs"]
mod plan;
#[path = "math_support/prime.rs"]
mod prime;

use panzk_zkvm::{
    zkhol::{Builder, Dag, check_dag},
    zolean::{HolTheory, ZoleanCert, ZoleanSmoothBucket, hol_sequent_hash48, zkhol_semvm_program},
};
use plan::{Plan, Row};
use std::{fs, io::Write, path::Path, time::Instant};

const EIGHT: [u32; 8] = [2026, 2027, 2028, 2029, 2030, 2031, 2032, 2033];
const FILES: [&str; 3] = ["left.zolean", "right.zolean", "join.zolean"];

// Verifier-specified capacity, shared by the two projections.
fn budget(join: bool) -> ZoleanSmoothBucket {
    let mut b = if join {
        ZoleanSmoothBucket {
            region_lane_vars: vec![3, 4, 4, 9, 7, 7, 7, 4, 4, 4, 4, 3],
            hash_log_instances: 9,
            arena_log_k: 14,
            fuel_bucket: 0,
        }
    } else {
        ZoleanSmoothBucket {
            region_lane_vars: vec![3, 4, 4, 11, 9, 9, 8, 8, 9, 4, 4, 3],
            hash_log_instances: 11,
            arena_log_k: 16,
            fuel_bucket: 0,
        }
    };
    let mut env = b.to_envelope();
    env.fuel_bucket = None;
    b.fuel_bucket = env
        .resolved_fuel_bucket(zkhol_semvm_program())
        .fuel_envelope;
    b
}

struct Diamond {
    indices: [usize; 2],
    pair: [u32; 2],
}

impl Diamond {
    fn new(indices: [usize; 2]) -> Result<Self, String> {
        if indices[0] == indices[1] || indices.iter().any(|&i| i >= EIGHT.len()) {
            return Err("choose two distinct indices in 0..8".into());
        }
        Ok(Self {
            indices,
            pair: indices.map(|i| EIGHT[i]),
        })
    }

    fn projection_input() -> Result<(Builder, Vec<u32>), String> {
        let mut b = prime::library_builder();
        let terms = prime::terms(&mut b, &EIGHT);
        let bundle = b.bundle_goal(&terms)?;
        b.axiom(&[], bundle);
        Ok((b, terms))
    }

    fn join_input(&self) -> Builder {
        let mut b = prime::library_builder();
        for term in prime::terms(&mut b, &self.pair) {
            b.axiom(&[], term);
        }
        b
    }

    fn plan(&self) -> Result<Plan, String> {
        let base = prime::budgets(EIGHT.len(), true).remove(0).1;
        let mut rows = vec![Row::library(prime::requested_goal(&EIGHT), base)];
        for bound in self.pair {
            let (b, _) = Self::projection_input()?;
            rows.push(Row::link(
                b.finish(),
                prime::requested_goal(&[bound]),
                budget(false),
                vec![0],
            )?);
        }
        let requested = prime::requested_goal(&self.pair);
        rows.push(Row::link(
            self.join_input().finish(),
            requested,
            budget(true),
            vec![1, 2],
        )?);
        Plan::new(rows, requested)
    }

    // Only the producer executes the selector and pairing derivations.
    fn derive(&self, rank: usize) -> Result<Dag, String> {
        let b = if rank == 3 {
            let mut b = self.join_input();
            let imports = [b.use_axiom(0), b.use_axiom(1)];
            b.bundle(&imports)?;
            b
        } else {
            let (mut b, terms) = Self::projection_input()?;
            let source = b.use_axiom(0);
            b.project_bundle(source, &terms, self.indices[rank - 1])?;
            b
        };
        let d = b.finish();
        check_dag(&d)?;
        Ok(d)
    }

    fn prove(&self, row: &Row, rank: usize) -> Result<Vec<u8>, String> {
        let start = Instant::now();
        let d = self.derive(rank)?;
        let theory = HolTheory::from_dag(&d);
        let target = d.steps.last().ok_or("missing conclusion")?;
        let c = row.claim();
        if theory.theory_root != c.root
            || hol_sequent_hash48(&d.w.ar, target.hyps, target.concl) != c.goal
        {
            return Err("derivation changed the public interface".into());
        }
        let cert = ZoleanCert::prove_zkhol_zk_oblivious(
            &d,
            &theory,
            d.steps.len() - 1,
            c.budgets[0].clone(),
            c.profile,
            [rank as u8; 32],
        )
        .map_err(|e| format!("prove rank {rank}: {e:?}"))?;
        let bytes = cert.to_bytes();
        println!(
            "rank {rank} steps={} bytes={} produced={:?}",
            d.steps.len(),
            bytes.len(),
            start.elapsed()
        );
        Ok(bytes)
    }
}

// The final name is published only after a complete, synced write.
// An interrupted run can leave a private staging name but never a partial
// certificate under the final name. A racing winner is verified by Plan.
fn load_or_publish(
    path: &Path,
    make: impl FnOnce() -> Result<Vec<u8>, String>,
) -> Result<Vec<u8>, String> {
    use std::io::ErrorKind;
    use std::sync::atomic::{AtomicU64, Ordering};
    static NEXT: AtomicU64 = AtomicU64::new(0);

    match fs::read(path) {
        Ok(bytes) => return Ok(bytes),
        Err(e) if e.kind() == ErrorKind::NotFound => {}
        Err(e) => return Err(e.to_string()),
    }
    let bytes = make()?;
    let dir = path.parent().ok_or("missing output directory")?;
    let (tmp, mut f) = loop {
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let tmp = dir.join(format!(".diamond-{}-{n}.pending", std::process::id()));
        match fs::File::create_new(&tmp) {
            Ok(f) => break (tmp, f),
            Err(e) if e.kind() == ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e.to_string()),
        }
    };
    let published = (|| -> std::io::Result<()> {
        f.write_all(&bytes)?;
        f.sync_all()?;
        match fs::hard_link(&tmp, path) {
            Err(e) if e.kind() == ErrorKind::AlreadyExists => {}
            r => r?,
        }
        fs::File::open(dir)?.sync_all()
    })();
    let _ = fs::remove_file(tmp);
    published.map_err(|e| e.to_string())?;
    fs::read(path).map_err(|e| e.to_string())
}

fn run() -> Result<(), String> {
    let args: Vec<_> = std::env::args().skip(1).collect();
    let [left, right, mode, paths @ ..] = args.as_slice() else {
        return Err("expected LEFT RIGHT (--plan | --prove EIGHT DIR | --verify EIGHT DIR)".into());
    };
    let index = |s: &str| s.parse::<usize>().map_err(|_| "invalid projection");
    let diamond = Diamond::new([index(left)?, index(right)?])?;
    let plan = diamond.plan()?;
    println!("plan={}", identity::hex(&plan.digest()));
    if mode == "--plan" && paths.is_empty() {
        for (rank, row) in plan.rows().iter().enumerate() {
            let hex = |bytes: &[u8]| bytes.iter().map(|b| format!("{b:02x}")).collect::<String>();
            let c = row.claim();
            let shape = &c.budgets[0];
            println!(
                "rank={rank} imports={:?} permit={} export={} root={} goal={} profile={} lanes={} arena={} hashes={} fuel={}",
                row.sources(),
                identity::hex(&row.permit()),
                identity::hex(&row.export_id()),
                hex(&c.root),
                hex(&c.goal),
                c.profile.id(),
                hex(&shape.region_lane_vars),
                shape.arena_log_k,
                shape.hash_log_instances,
                shape.fuel_bucket
            );
        }
        return Ok(());
    }
    let [bundle, dir] = paths else {
        return Err("expected EIGHT DIR".into());
    };
    let dir = Path::new(dir);
    let producing = match mode.as_str() {
        "--prove" => true,
        "--verify" => false,
        _ => return Err("invalid mode".into()),
    };
    let start = Instant::now();
    let mut checked = 0;
    let result = plan.verify(|rank| {
        checked += 1;
        if rank == 0 {
            return fs::read(bundle).map_err(|e| e.to_string());
        }
        let path = dir.join(FILES[rank - 1]);
        if producing {
            fs::create_dir_all(dir).map_err(|e| e.to_string())?;
            load_or_publish(&path, || diamond.prove(&plan.rows()[rank], rank))
        } else {
            fs::read(path).map_err(|e| e.to_string())
        }
    })?;
    println!(
        "verified {:?} theorem={} checks={checked} bytes={} elapsed={:?}",
        diamond.pair,
        identity::hex(&result.theorem()),
        result.bytes(),
        start.elapsed()
    );
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("{e}");
        std::process::exit(1);
    }
}

#[test]
fn public_conclusions_match_all_ordered_pairs() {
    use panzk_zkvm::zolean::execute_hol_semvm;
    for left in 0..8 {
        for right in 0..8 {
            let diamond = Diamond::new([left, right]);
            if left == right {
                assert!(diamond.is_err());
                continue;
            }
            let d = diamond.unwrap();
            let plan = d.plan().unwrap();
            for rank in [1, 3] {
                if rank == 1 && right != (left + 1) % 8 {
                    continue;
                }
                let proof = d.derive(rank).unwrap();
                let theory = HolTheory::from_dag(&proof);
                let c = plan.rows()[rank].claim();
                assert_eq!(theory.theory_root, c.root);
                let (trace, goal) =
                    execute_hol_semvm(&proof, &theory, proof.steps.len() - 1).unwrap();
                assert_eq!(goal, c.goal);
                let shape = &c.budgets[0];
                assert_eq!(trace.activation_counts.len(), shape.region_lane_vars.len());
                for (&count, &bits) in trace.activation_counts.iter().zip(&shape.region_lane_vars) {
                    assert!(count <= 1 << bits);
                }
                assert!(trace.arena_words.len() <= 1 << shape.arena_log_k);
                assert!(trace.hash_ops.len() <= 1 << shape.hash_log_instances);
            }
        }
    }
}


#[test]
fn runtime_diamond_resumes_completed_ranks_without_clobbering() {
    let dir = std::env::temp_dir().join(format!("diamond-retry-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let first = dir.join(FILES[0]);
    let second = dir.join(FILES[1]);
    load_or_publish(&first, || Ok(vec![1])).unwrap();
    assert!(load_or_publish(&second, || Err("interrupted".into())).is_err());
    assert!(!second.exists());
    let partial = dir.join(".diamond-interrupted.pending");
    fs::write(&partial, [0]).unwrap();
    assert_eq!(load_or_publish(&first, || panic!("reproved rank")).unwrap(), vec![1]);
    assert_eq!(load_or_publish(&second, || Ok(vec![2])).unwrap(), vec![2]);
    assert_eq!(fs::read(&partial).unwrap(), vec![0]);
    for path in [first, second, partial] {
        fs::remove_file(path).unwrap();
    }
    fs::remove_dir(dir).unwrap();
}
