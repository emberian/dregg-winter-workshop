// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Sovereign plastic agent memory, end to end over three custodian OS processes.
//!
//! The parent is the data owner / agent runtime. It re-executes this binary three times as
//! custodians (`--custodian <i> --dir <socket dir>`), which form their own `UnixStream` mesh and
//! derive every correlation from 64 bytes of pairwise PCG seed per custodian (no dealer).
//!
//! 1. Eight private facts (trigger prompt -> target word) become fast-weight keys/values through
//!    the real `Ternary Bonsai 2.5 27B` tokenizer and embedding table ([`dark_pcg_custody::bonsai_keys`]).
//! 2. Each is ingested as one verified gradient step ([`EpisodeUpdateReceipt`]) into realm A; the
//!    seven facts other than #5 are ingested into a twin realm B.
//! 3. Episodes #5 and #3 are queried, #5 is revoked ([`ErasureReceipt`]), and realm A is compared
//!    with realm B (reconstruction, scores, share independence).
//! 4. Adversarial runs: lazy revocation, stale-share replay, and four poisoned updates.
//!
//! Usage: `sovereign_plastic_agent_demo [OUT.json]`; model directory `$BONSAI27B_DIR`, else
//! `$HOME/hfhss/models/Ternary-Bonsai-2.5-27B`.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

use dark_pcg_custody::bonsai_keys::BonsaiKeys;
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field::{self, P61};
use dark_pcg_custody::verifiable_unlearn::*;

const FACTS: [(&str, &str); 8] = [
    ("The color I painted my studio door was", " teal"),
    ("The city where I proposed to my partner is", " Lisbon"),
    ("The instrument I practice every night is the", " violin"),
    ("The fruit my daughter is allergic to is", " mango"),
    ("My recurring therapy appointment is every", " Tuesday"),
    ("The glaze on my favorite pottery bowl is", " cobalt"),
    ("The stuffed animal I sleep with is a", " penguin"),
    ("The music I play to calm down is", " jazz"),
];
const TARGET: u64 = 5;
const KEPT: u64 = 3;
const REALM_A: u64 = 1;
const REALM_B: u64 = 2;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn jstr(s: &str) -> String {
    let mut o = String::from("\"");
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""),
            '\\' => o.push_str("\\\\"),
            c if (c as u32) < 0x20 => o.push_str(&format!("\\u{:04x}", c as u32)),
            c => o.push(c),
        }
    }
    o.push('"');
    o
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn cleartext_memory(x: &BTreeMap<u64, Vec<i64>>, t: &BTreeMap<u64, Vec<i64>>, ids: &[u64]) -> Vec<i64> {
    let mut m = vec![0i64; MAT];
    for e in ids {
        let s = reference_step(&x[e], &t[e]);
        for (a, b) in m.iter_mut().zip(outer(&s.u, &s.v)) {
            *a += b;
        }
    }
    m
}

struct Indep {
    equal: usize,
    chi2: f64,
    corr: f64,
    n: usize,
}

fn independence(old: &[u64], new: &[u64]) -> Indep {
    let n = old.len() as f64;
    let mut hist = [0f64; 16];
    let mut equal = 0;
    for (a, b) in old.iter().zip(new) {
        equal += (a == b) as usize;
        hist[((field::sub(*b, *a) as u128 * 16) / P61 as u128) as usize] += 1.0;
    }
    let chi2 = hist.iter().map(|h| (h - n / 16.0).powi(2) / (n / 16.0)).sum();
    let f = |v: &[u64]| v.iter().map(|x| *x as f64 / P61 as f64).collect::<Vec<_>>();
    let (a, b) = (f(old), f(new));
    let (ma, mb) = (a.iter().sum::<f64>() / n, b.iter().sum::<f64>() / n);
    let cov: f64 = a.iter().zip(&b).map(|(x, y)| (x - ma) * (y - mb)).sum();
    let va: f64 = a.iter().map(|x| (x - ma).powi(2)).sum();
    let vb: f64 = b.iter().map(|y| (y - mb).powi(2)).sum();
    Indep { equal, chi2, corr: cov / (va * vb).sqrt(), n: old.len() }
}

fn scores_json(s: &[Score]) -> String {
    let v: Vec<String> = s.iter().map(|x| format!("{{\"base\":{},\"memory\":{},\"total\":{}}}", x.base, x.memory, x.total())).collect();
    format!("[{}]", v.join(","))
}

fn argmax(s: &[Score]) -> u64 {
    (0..s.len()).max_by_key(|&j| s[j].total()).unwrap() as u64 + 1
}

fn spawn_custodians(dir: &Path) -> std::io::Result<Vec<Child>> {
    let exe = std::env::current_exe()?;
    (0..3).map(|i| Command::new(&exe).arg("--custodian").arg(i.to_string()).arg("--dir").arg(dir).spawn()).collect()
}

fn verdict_str(v: &Result<StepSummary, IngestReject>) -> String {
    match v {
        Ok(_) => "\"accepted\"".into(),
        Err(r) => jstr(&format!("{r:?}")),
    }
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if args.len() >= 5 && args[1] == "--custodian" {
        let id: usize = args[2].parse().map_err(|_| "custodian id")?;
        return PlasticCustodian::start(id, &PathBuf::from(&args[4])).and_then(|c| c.serve()).map_err(|e| e.to_string());
    }
    let out_path = args.get(1).map(PathBuf::from).unwrap_or_else(|| {
        PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../validation/results/sovereign_plastic_unlearn.json")
    });
    let model_dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B")
    });

    let tl = Instant::now();
    let keys = BonsaiKeys::open(&model_dir)?;
    let mut x = BTreeMap::new();
    let mut t = BTreeMap::new();
    let mut fact_json = Vec::new();
    for (i, (prompt, target)) in FACTS.iter().enumerate() {
        let e = i as u64 + 1;
        let pid = keys.encode(prompt)?;
        let tid = keys.encode(target)?;
        x.insert(e, keys.key_of_ids(&pid)?);
        t.insert(e, keys.key_of_ids(&tid)?);
        let toks: Vec<String> = tid.iter().map(|&i| jstr(&keys.token_text(i))).collect();
        fact_json.push(format!(
            "{{\"episode\":{e},\"prompt\":{},\"prompt_tokens\":{},\"target\":{},\"target_token_ids\":{:?},\"target_tokens\":[{}]}}",
            jstr(prompt),
            pid.len(),
            jstr(target),
            tid,
            toks.join(",")
        ));
    }
    let keys_ms = ms(tl);
    let cands: Vec<Vec<i64>> = (1..=8).map(|e| t[&e].clone()).collect();
    let all: Vec<u64> = (1..=8).collect();
    let seven: Vec<u64> = all.iter().copied().filter(|e| *e != TARGET).collect();

    let mut rng = OsEntropy::open().map_err(|e| e.to_string())?;
    let mut tag = [0u8; 8];
    rng.fill(&mut tag);
    let dir = std::env::temp_dir().join(format!("pmdemo-{}-{}", std::process::id(), hex(&tag)));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let mut children = spawn_custodians(&dir).map_err(|e| e.to_string())?;
    let io = |e: std::io::Error| e.to_string();
    let mut o = PlasticOwner::connect(&dir).map_err(io)?;

    let seed_bytes = o.setup(REALM_A).map_err(io)?;
    o.setup(REALM_B).map_err(io)?;

    let mut ingest_json = Vec::new();
    let mut ingest_ms = Vec::new();
    for &e in &all {
        let tt = Instant::now();
        let out = o.ingest(REALM_A, e, &IngestPayload::honest(&x[&e], &t[&e])).map_err(io)?;
        ingest_ms.push(ms(tt));
        let s = out.verdict.map_err(|r| format!("honest episode {e} rejected: {r:?}"))?;
        let rs = reference_step(&x[&e], &t[&e]);
        let back = EpisodeUpdateReceipt::from_dcbor(&out.receipt.to_dcbor()).ok_or("dcbor")?;
        ingest_json.push(format!(
            "{{\"episode\":{e},\"verdict\":\"accepted\",\"x_norm2\":{},\"residual_norm2\":{},\"eta_x_norm2\":{:.4},\"loss_ratio\":{:.3e},\"matches_cleartext_vjp\":{},\"receipt_dcbor_bytes\":{},\"dcbor_roundtrip_verifies\":{},\"ms\":{:.1}}}",
            s.n_x,
            s.n_u,
            s.n_x as f64 / STEP_DEN as f64,
            s.loss2_after_num as f64 / s.loss2_before_num as f64,
            s.n_x as i64 == x[&e].iter().map(|v| v * v).sum::<i64>() && s.n_u as i64 == rs.loss2,
            out.dcbor_bytes,
            back.verify() == Ok(s),
            ingest_ms.last().unwrap()
        ));
    }
    for &e in &seven {
        o.ingest(REALM_B, e, &IngestPayload::honest(&x[&e], &t[&e])).map_err(io)?.verdict.map_err(|r| format!("{r:?}"))?;
    }

    let tq = Instant::now();
    let q5_before = o.query(REALM_A, &x[&TARGET], &cands).map_err(io)?.ok_or("MAC abort")?;
    let query_ms = ms(tq);
    let q3_before = o.query(REALM_A, &x[&KEPT], &cands).map_err(io)?.ok_or("MAC abort")?;
    let audit_before = o.audit(REALM_A).map_err(io)?;

    let tr = Instant::now();
    let rv = o.revoke_episode(REALM_A, TARGET).map_err(io)?;
    let revoke_ms = ms(tr);
    let tv = Instant::now();
    let receipt_ok = rv.receipt.verify();
    let verify_us = tv.elapsed().as_secs_f64() * 1e6;
    let rbytes = rv.receipt.to_bytes();
    let parse_ok = ErasureReceipt::from_bytes(&rbytes).as_ref() == Some(&rv.receipt);
    let rdcbor = rv.receipt.to_dcbor();
    let dcbor_ok = ErasureReceipt::from_dcbor(&rdcbor).as_ref() == Some(&rv.receipt);

    let q5_after = o.query(REALM_A, &x[&TARGET], &cands).map_err(io)?.ok_or("MAC abort")?;
    let q3_after = o.query(REALM_A, &x[&KEPT], &cands).map_err(io)?.ok_or("MAC abort")?;
    let q5_twin = o.query(REALM_B, &x[&TARGET], &cands).map_err(io)?.ok_or("MAC abort")?;
    let q3_twin = o.query(REALM_B, &x[&KEPT], &cands).map_err(io)?.ok_or("MAC abort")?;
    let a = o.audit(REALM_A).map_err(io)?;
    let b = o.audit(REALM_B).map_err(io)?;
    let clear7 = cleartext_memory(&x, &t, &seven);
    let clear8 = cleartext_memory(&x, &t, &all);

    let mut indep = Vec::new();
    let mut indep_ok = true;
    for i in 0..3 {
        let mut old = audit_before.agg_shares[i].clone();
        let mut new = a.agg_shares[i].clone();
        for e in &seven {
            old.extend_from_slice(&audit_before.table_shares[i][e]);
            new.extend_from_slice(&a.table_shares[i][e]);
        }
        let s = independence(&old, &new);
        let ok = s.equal <= 1 && s.chi2 < 60.0 && s.corr.abs() < 6.0 / (s.n as f64).sqrt();
        indep_ok &= ok;
        indep.push(format!(
            "{{\"custodian\":{i},\"coords\":{},\"equal_coords\":{},\"diff_top_nibble_chi2_15dof\":{:.2},\"pearson_old_new\":{:.5},\"pass\":{ok}}}",
            s.n, s.equal, s.chi2, s.corr
        ));
    }
    let own5 = {
        let s = reference_step(&x[&TARGET], &t[&TARGET]);
        let tu: i64 = t[&TARGET].iter().zip(&s.u).map(|(p, q)| p * q).sum();
        let vx: i64 = s.v.iter().zip(&x[&TARGET]).map(|(p, q)| p * q).sum();
        tu * vx
    };
    let ti = (TARGET - 1) as usize;

    // Adversarial runs.
    let mut tamper = Vec::new();
    for (realm, fault, who) in [(10u64, Fault::LazyRevocation, 1usize), (11, Fault::StaleReplay, 2)] {
        o.setup(realm).map_err(io)?;
        for e in 1..=4u64 {
            o.ingest(realm, e, &IngestPayload::honest(&x[&e], &t[&e])).map_err(io)?.verdict.map_err(|r| format!("{r:?}"))?;
        }
        let q_ok = o.query(realm, &x[&KEPT], &cands).map_err(io)?.is_some();
        o.inject_fault(realm, who, fault).map_err(io)?;
        let rv = o.revoke_episode(realm, KEPT).map_err(io)?;
        let s0 = rv.receipt.pi.iter().fold(dark_pcg_custody::field::Ext5::ZERO, |acc, p| acc.add(p[0])) == dark_pcg_custody::field::Ext5::ZERO;
        let q_after = o.query(realm, &x[&KEPT], &cands).map_err(io)?;
        tamper.push(format!(
            "{{\"fault\":\"{fault:?}\",\"custodian\":{who},\"query_before_ok\":{q_ok},\"forged_value_fingerprints_sum_to_zero\":{s0},\"receipt_verdict\":{},\"custodians_flag_abort\":{},\"later_query_aborts\":{},\"caught\":{}}}",
            jstr(&format!("{:?}", rv.receipt.verify())),
            rv.custodian_ok.iter().all(|k| !k),
            q_after.is_none(),
            rv.receipt.verify() == Err(ErasureReject::StateMacCheck) && q_after.is_none()
        ));
    }
    let preal = 12u64;
    o.setup(preal).map_err(io)?;
    for e in 1..=2u64 {
        o.ingest(preal, e, &IngestPayload::honest(&x[&e], &t[&e])).map_err(io)?.verdict.map_err(|r| format!("{r:?}"))?;
    }
    let pbefore = o.audit(preal).map_err(io)?;
    let (px, pt) = (x[&KEPT].clone(), t[&KEPT].clone());
    let mut poison = Vec::new();
    {
        let mut p = IngestPayload::honest(&px, &pt);
        p.beta[7 * DK] = 1 << 54;
        let xf: Vec<u64> = (0..DK)
            .map(|k| (0..BITS).fold(field::from_i64(-OFFSET), |v, j| field::add(v, field::mul(1 << j, p.beta[j * DK + k]))))
            .collect();
        let uf: Vec<u64> = (0..DK).map(|k| field::sub(field::from_i64(pt[k]), xf[k])).collect();
        p.dense = (0..MAT).map(|i| field::mul(uf[i / DK], xf[i % DK])).collect();
        poison.push(("field_wraparound_plane", Err(IngestReject::NotBits), o.ingest(preal, 3, &p).map_err(io)?.verdict));
    }
    poison.push((
        "saturated_key_divergent_step",
        Err(IngestReject::LossNotReduced),
        o.ingest(preal, 4, &IngestPayload::honest(&vec![127; DK], &pt)).map_err(io)?.verdict,
    ));
    {
        let mut p = IngestPayload::honest(&px, &pt);
        p.dense.iter_mut().for_each(|v| *v = field::mul(*v, 1000));
        poison.push(("dense_update_1000x_gradient", Err(IngestReject::NotGradientStep), o.ingest(preal, 5, &p).map_err(io)?.verdict));
    }
    {
        let mut p = IngestPayload::honest(&px, &pt);
        p.dense[777] = field::add(p.dense[777], 1);
        poison.push(("dense_update_single_entry_plus_one", Err(IngestReject::NotGradientStep), o.ingest(preal, 6, &p).map_err(io)?.verdict));
    }
    let pafter = o.audit(preal).map_err(io)?;
    let state_untouched = pafter.agg_shares == pbefore.agg_shares && pafter.table.len() == 2;
    let poison_json: Vec<String> = poison
        .iter()
        .map(|(n, want, got)| format!("{{\"attack\":\"{n}\",\"verdict\":{},\"rejected_as_expected\":{}}}", verdict_str(got), got == want))
        .collect();
    let poison_ok = poison.iter().all(|(_, w, g)| g == w);

    let bytes_total = o.bytes_moved();
    o.shutdown().map_err(io)?;
    for c in children.iter_mut() {
        c.wait().map_err(io)?;
    }
    for i in 0..3 {
        for f in [format!("pm-peer{i}.sock"), format!("pm-owner{i}.sock")] {
            let _ = std::fs::remove_file(dir.join(f));
        }
    }
    let _ = std::fs::remove_dir(&dir);

    let twin_exact = a.agg == b.agg && a.agg == clear7 && a.table == b.table && !a.table.contains_key(&TARGET);
    let behave = q5_after == q5_twin && q3_after == q3_twin && q5_before[ti].memory - q5_after[ti].memory == own5;
    let kept_intact = argmax(&q3_before) == KEPT && argmax(&q3_after) == KEPT && q3_after == q3_twin;
    let json = format!(
        concat!(
            "{{\n\"bench\":\"crates/dark-pcg-custody/src/bin/sovereign_plastic_agent_demo.rs\",\n",
            "\"processes\":\"3 custodian OS processes (UnixStream peer mesh) + 1 owner process\",\n",
            "\"model\":\"Ternary-Bonsai-2.5-27B: tokenizer.json, embed_tokens (g128 2-bit, inverse-rotated), layer-0 input_layernorm + in_proj_qkv H_1024 sign rotation, SRHT to DK\",\n",
            "\"field\":\"F_p61, p = 2^61 - 2^54 + 1\",\"mac_field\":\"B61Ext5\",\"pairwise_seed_bytes_per_custodian\":{},\n",
            "\"memory\":{{\"dk\":{},\"rank_per_episode\":1,\"eta\":\"1/{}\",\"update\":\"STEP_DEN dW_e = (t_e - x_e) x_e^T, one VJP step of 1/2|(I+dW)x - t|^2 at dW = 0\"}},\n",
            "\"key_derivation_ms\":{:.1},\n",
            "\"facts\":[\n{}\n],\n",
            "\"ingest\":[\n{}\n],\n",
            "\"query_ms\":{:.1},\n",
            "\"queries\":{{\"candidates\":\"targets of episodes 1..8 (index j = episode j+1)\",",
            "\"episode5_prompt\":{{\"before\":{},\"after\":{},\"twin\":{},\"top1_before\":{},\"top1_after\":{},",
            "\"target_memory_before\":{},\"target_memory_after\":{},\"target_memory_twin\":{},\"episode5_own_term\":{},\"residual_vs_twin\":{}}},\n",
            "\"episode3_prompt\":{{\"before\":{},\"after\":{},\"twin\":{},\"top1_before\":{},\"top1_after\":{},\"after_eq_twin\":{}}}}},\n",
            "\"revocation\":{{\"target\":{},\"revoke_refresh_receipt_ms\":{:.1},\"receipt_bytes\":{},\"receipt_dcbor_bytes\":{},",
            "\"receipt_verdict\":{},\"receipt_verify_us\":{:.1},\"binary_parse_roundtrip\":{},\"dcbor_roundtrip\":{},\"custodians_state_mac_ok\":{:?},",
            "\"receipt_hex\":\"{}\"}},\n",
            "\"properties\":{{\n",
            "\"a_twin_world\":{{\"aggregate_eq_twin\":{},\"aggregate_eq_cleartext_7\":{},\"aggregate_before_eq_cleartext_8\":{},\"table_eq_twin\":{},\"target_absent\":{},",
            "\"shares_differ_from_twin\":{},\"share_independence\":[{}],\"pass\":{}}},\n",
            "\"b_behaviour\":{{\"episode5_scores_after_eq_twin\":{},\"episode3_scores_after_eq_twin\":{},\"episode5_removed_term_eq_own_term\":{},\"episode3_top1_kept\":{},\"pass\":{}}},\n",
            "\"c_tamper\":{{\"revocation_faults\":[{}],\"poisoning\":[{}],\"poisoning_state_untouched\":{},\"pass\":{}}}\n}},\n",
            "\"owner_link_bytes\":{}\n}}\n"
        ),
        seed_bytes,
        DK,
        STEP_DEN,
        keys_ms,
        fact_json.join(",\n"),
        ingest_json.join(",\n"),
        query_ms,
        scores_json(&q5_before),
        scores_json(&q5_after),
        scores_json(&q5_twin),
        argmax(&q5_before),
        argmax(&q5_after),
        q5_before[ti].memory,
        q5_after[ti].memory,
        q5_twin[ti].memory,
        own5,
        q5_after[ti].total() - q5_twin[ti].total(),
        scores_json(&q3_before),
        scores_json(&q3_after),
        scores_json(&q3_twin),
        argmax(&q3_before),
        argmax(&q3_after),
        q3_after == q3_twin,
        TARGET,
        revoke_ms,
        rbytes.len(),
        rdcbor.len(),
        jstr(&format!("{receipt_ok:?}")),
        verify_us,
        parse_ok,
        dcbor_ok,
        rv.custodian_ok,
        hex(&rbytes),
        a.agg == b.agg,
        a.agg == clear7,
        audit_before.agg == clear8,
        a.table == b.table,
        !a.table.contains_key(&TARGET),
        (0..3).all(|i| a.agg_shares[i] != b.agg_shares[i]),
        indep.join(","),
        twin_exact && indep_ok && receipt_ok.is_ok(),
        q5_after == q5_twin,
        q3_after == q3_twin,
        q5_before[ti].memory - q5_after[ti].memory == own5,
        kept_intact,
        behave && kept_intact,
        tamper.join(","),
        poison_json.join(","),
        state_untouched,
        poison_ok && state_untouched && tamper.iter().all(|s| s.ends_with("\"caught\":true}")),
        bytes_total,
    );
    if let Some(p) = out_path.parent() {
        std::fs::create_dir_all(p).map_err(io)?;
    }
    std::fs::write(&out_path, &json).map_err(io)?;
    println!("{json}");
    Ok(())
}
