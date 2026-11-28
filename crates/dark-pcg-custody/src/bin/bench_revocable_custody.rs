// SPDX-License-Identifier: Apache-2.0 OR MIT
//! 3-OS-process revocable custody benchmark.
//!
//! The parent is the data owner; it re-executes this binary three times as custodians
//! (`--custodian <i> --dir <socket dir>`), which form their own peer-to-peer `UnixStream`
//! mesh. For each template dimension `d` the owner enrolls `E` templates into realm A,
//! authenticates a noisy probe, revokes the matching episode, re-authenticates, and
//! compares against realm B, enrolled from scratch without the target.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::Ext5;
use dark_pcg_custody::revocable_custody::{Custodian, Owner, RevocationProof};
use dark_pcg_custody::silent_pcg::{prange_log2_iterations, BATCH_DEPTH, LPN_C, LPN_T, RING_N};

const DIMS: [usize; 5] = [1024, 2048, 3072, 4096, 5120];
const EPISODES: u64 = 8;
const TARGET: u64 = 3;

fn templates(rng: &mut OsEntropy, d: usize) -> Vec<Vec<i64>> {
    (0..EPISODES)
        .map(|_| {
            let mut b = vec![0u8; d];
            rng.fill(&mut b);
            b.iter().map(|x| (*x as i64 % 255) - 127).collect()
        })
        .collect()
}

fn dot(a: &[i64], b: &[i64]) -> i64 {
    a.iter().zip(b).map(|(x, y)| x * y).sum()
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn json_scores(v: &[(u64, i64)]) -> String {
    let parts: Vec<String> = v.iter().map(|(e, s)| format!("[{e},{s}]")).collect();
    format!("[{}]", parts.join(","))
}

fn authenticate(scores: &[(u64, i64)], q: &[i64]) -> Option<u64> {
    let thr = dot(q, q) / 2;
    scores.iter().filter(|(_, s)| *s >= thr).max_by_key(|(_, s)| *s).map(|(e, _)| *e)
}

fn scenario(owner: &mut Owner, rng: &mut OsEntropy, d: usize, realm_a: u64, realm_b: u64) -> std::io::Result<String> {
    let ts = templates(rng, d);
    let mut noise = vec![0u8; d];
    rng.fill(&mut noise);
    let probe: Vec<i64> = ts[TARGET as usize].iter().zip(&noise).map(|(t, n)| t + (*n as i64 % 7) - 3).collect();
    let bytes0 = owner.bytes_moved();

    owner.setup(realm_a, d)?;
    let mut enroll_ms = Vec::new();
    for e in 0..EPISODES {
        let t = Instant::now();
        owner.enroll(realm_a, e, &ts[e as usize])?;
        enroll_ms.push(ms(t));
    }
    let t = Instant::now();
    let before = owner.query(realm_a, &probe)?.expect("MAC check");
    let query_ms = ms(t);
    let exact_before = before.iter().all(|(e, s)| *s == dot(&probe, &ts[*e as usize]));
    let auth_before = authenticate(&before, &probe);

    let t = Instant::now();
    let proof = owner.revoke(realm_a, TARGET)?;
    let revoke_ms = ms(t);
    let t = Instant::now();
    let proof_ok = proof.verify();
    let verify_us = t.elapsed().as_secs_f64() * 1e6;
    // #tooth: a proof whose aggregate fingerprint is perturbed must be rejected
    let mut bad_pi = proof.pi;
    bad_pi[1][0] = bad_pi[1][0].add(Ext5::ONE);
    let tooth_rejected = !RevocationProof { commits: proof.commits, pi: bad_pi }.verify();

    let t = Instant::now();
    let after = owner.query(realm_a, &probe)?.expect("MAC check");
    let query_after_ms = ms(t);
    let auth_after = authenticate(&after, &probe);

    owner.setup(realm_b, d)?;
    for e in (0..EPISODES).filter(|e| *e != TARGET) {
        owner.enroll(realm_b, e, &ts[e as usize])?;
    }
    let fresh = owner.query(realm_b, &probe)?.expect("MAC check");

    let (agg_a, tab_a, sh_a) = owner.audit(realm_a)?;
    let (agg_b, tab_b, sh_b) = owner.audit(realm_b)?;
    let mut expect_agg = vec![0i64; d];
    for e in (0..EPISODES).filter(|e| *e != TARGET) {
        for k in 0..d {
            expect_agg[k] += ts[e as usize][k];
        }
    }
    let expect_tab: BTreeMap<u64, Vec<i64>> = (0..EPISODES).filter(|e| *e != TARGET).map(|e| (e, ts[e as usize].clone())).collect();
    let before_minus_target: Vec<(u64, i64)> = before.iter().copied().filter(|(e, _)| *e != TARGET).collect();
    let bytes = owner.bytes_moved() - bytes0;
    let mean = enroll_ms.iter().sum::<f64>() / enroll_ms.len() as f64;
    Ok(format!(
        concat!(
            "{{\"d\":{},\"episodes\":{},\"target\":{},",
            "\"enroll_ms_mean\":{:.3},\"query_ms\":{:.3},\"query_after_revoke_ms\":{:.3},\"revoke_refresh_proof_ms\":{:.3},",
            "\"proof_bytes\":{},\"proof_verify_us\":{:.2},\"proof_ok\":{},\"proof_tooth_rejected\":{},",
            "\"scores_exact\":{},\"auth_before\":{},\"auth_after\":{},",
            "\"counterfactual\":{{\"reconstructed_aggregate_eq_fresh\":{},\"reconstructed_aggregate_eq_cleartext\":{},",
            "\"table_eq_fresh\":{},\"table_eq_cleartext\":{},\"target_absent\":{},",
            "\"scores_after_eq_fresh\":{},\"scores_after_eq_before_minus_target\":{},\"aggregate_shares_differ_from_fresh\":{}}},",
            "\"owner_link_bytes\":{},\"scores_before\":{},\"scores_after\":{}}}"
        ),
        d, EPISODES, TARGET,
        mean, query_ms, query_after_ms, revoke_ms,
        proof.wire_bytes(), verify_us, proof_ok, tooth_rejected,
        exact_before,
        auth_before.map(|e| e.to_string()).unwrap_or("null".into()),
        auth_after.map(|e| e.to_string()).unwrap_or("null".into()),
        agg_a == agg_b, agg_a == expect_agg,
        tab_a == tab_b, tab_a == expect_tab, !tab_a.contains_key(&TARGET),
        after == fresh, after == before_minus_target, sh_a != sh_b,
        bytes, json_scores(&before), json_scores(&after),
    ))
}

fn socket_dir(rng: &mut OsEntropy) -> PathBuf {
    let mut tag = [0u8; 8];
    rng.fill(&mut tag);
    let hex: String = tag.iter().map(|b| format!("{b:02x}")).collect();
    std::env::temp_dir().join(format!("dpcg-{}-{hex}", std::process::id()))
}

fn spawn_custodians(dir: &Path) -> std::io::Result<Vec<Child>> {
    let exe = std::env::current_exe()?;
    (0..3)
        .map(|i| Command::new(&exe).arg("--custodian").arg(i.to_string()).arg("--dir").arg(dir).spawn())
        .collect()
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 5 && args[1] == "--custodian" {
        let id: usize = args[2].parse().expect("custodian id");
        let dir = PathBuf::from(&args[4]);
        return Custodian::start(id, &dir)?.serve();
    }
    let out_path = args.get(1).map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/revocable_custody_pcg.json")
    });
    let mut rng = OsEntropy::open()?;
    let dir = socket_dir(&mut rng);
    std::fs::create_dir(&dir)?;
    let mut children = spawn_custodians(&dir)?;
    let mut owner = Owner::connect(&dir)?;

    let t = Instant::now();
    owner.setup(1000, 16)?;
    let setup_ms = ms(t);
    let (pcg_ok, expand_ms, verify_ms, seed_bytes) = owner.pcg_selftest(1000)?;
    let (pcg_ok2, expand_ms2, verify_ms2, seed_bytes2) = owner.pcg_selftest(1000)?;

    let mut runs = Vec::new();
    for (i, d) in DIMS.iter().enumerate() {
        let r = scenario(&mut owner, &mut rng, *d, 2 * i as u64, 2 * i as u64 + 1)?;
        eprintln!("{r}");
        runs.push(r);
    }
    owner.shutdown()?;
    for c in children.iter_mut() {
        c.wait()?;
    }
    for i in 0..3 {
        for f in [format!("peer{i}.sock"), format!("owner{i}.sock"), format!("ready{i}")] {
            let _ = std::fs::remove_file(dir.join(f));
        }
    }
    let _ = std::fs::remove_dir(&dir);

    let json = format!(
        concat!(
            "{{\n\"bench\":\"crates/dark-pcg-custody/src/bin/bench_revocable_custody.rs\",\n",
            "\"processes\":\"3 custodian OS processes + 1 owner; custodian mesh over UnixStream (peer-to-peer), owner links separate\",\n",
            "\"entropy\":\"/dev/urandom\",\"xof\":\"TurboSHAKE256 (RFC 9861)\",\"mac_field\":\"B61Ext5 = F_p61[X]/(X^5 - X - 5)\",\n",
            "\"pcg\":{{\"ring\":\"F_p61[X]/(X^{}+1)\",\"triples_per_batch\":{},\"lpn_c\":{},\"lpn_t\":{},\"noise\":\"regular\",",
            "\"ggm_batch_depth\":{},\"pairwise_seed_bytes_per_custodian\":64,\"setup_ms\":{:.3},",
            "\"selftest\":[{{\"ok\":{},\"expand_two_batches_ms\":{:.3},\"sacrifice_mac_verify_ms\":{:.3},\"punctured_key_bytes\":{}}},",
            "{{\"ok\":{},\"expand_two_batches_ms\":{:.3},\"sacrifice_mac_verify_ms\":{:.3},\"punctured_key_bytes\":{}}}],",
            "\"dual_lpn_prange_log2_iterations\":{:.1}}},\n",
            "\"runs\":[\n{}\n]\n}}\n"
        ),
        RING_N, RING_N, LPN_C, LPN_T, BATCH_DEPTH, setup_ms,
        pcg_ok, expand_ms, verify_ms, seed_bytes,
        pcg_ok2, expand_ms2, verify_ms2, seed_bytes2,
        prange_log2_iterations(),
        runs.join(",\n"),
    );
    if let Some(p) = out_path.parent() {
        std::fs::create_dir_all(p)?;
    }
    std::fs::write(&out_path, json)?;
    eprintln!("wrote {}", out_path.file_name().unwrap().to_string_lossy());
    Ok(())
}
