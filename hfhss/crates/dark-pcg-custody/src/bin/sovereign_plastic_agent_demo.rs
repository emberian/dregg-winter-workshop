// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sovereign plastic agent memory, end to end over three custodian OS processes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

use dark_pcg_custody::bonsai_keys::BonsaiKeys;
use dark_pcg_custody::entropy::OsEntropy;
use dark_pcg_custody::field;
use dark_pcg_custody::erasure_attestation::*;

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
            jstr(prompt), pid.len(), jstr(target), tid, toks.join(",")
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
            s.n_x, s.n_u, s.n_x as f64 / STEP_DEN as f64,
            s.loss2_after_num as f64 / s.loss2_before_num as f64,
            s.n_x as i64 == x[&e].iter().map(|v| v * v).sum::<i64>() && s.n_u as i64 == rs.loss2,
            out.dcbor_bytes, back.verify() == Ok(s), ingest_ms.last().unwrap()
        ));
    }
    for &e in &seven {
        o.ingest(REALM_B, e, &IngestPayload::honest(&x[&e], &t[&e])).map_err(io)?.verdict.map_err(|r| format!("{r:?}"))?;
    }

    let tq = Instant::now();
    let q5_before = o.query(REALM_A, &x[&TARGET], &cands).map_err(io)?.ok_or("MAC abort")?;
    let query_ms = ms(tq);
    let q3_before = o.query(REALM_A, &x[&KEPT], &cands).map_err(io)?.ok_or("MAC abort")?;

    let prev_commits = o.realm_state_commits(REALM_A).ok_or("missing prev commits")?;
    let custodians = o.custodian_pks();
    let tr = Instant::now();
    // The demo settles nowhere; it attests the erasure for its own program label and episode.
    let scope = ErasureScope { program: *b"hfhss/sovereign-plastic-agent/v1", job_id: TARGET };
    let rv = o.revoke_episode(REALM_A, TARGET, &scope).map_err(io)?;
    let revoke_ms = ms(tr);
    let tv = Instant::now();
    let receipt_ok = rv.receipt.verify(&scope, &custodians, &prev_commits);
    let verify_us = tv.elapsed().as_secs_f64() * 1e6;
    let rbytes = rv.receipt.to_bytes();
    let parse_ok = ErasureReceipt::from_bytes(&rbytes).as_ref() == Some(&rv.receipt);
    let rdcbor = rv.receipt.to_dcbor();
    let dcbor_ok = ErasureReceipt::from_dcbor(&rdcbor).as_ref() == Some(&rv.receipt);

    let q5_after = o.query(REALM_A, &x[&TARGET], &cands).map_err(io)?.ok_or("MAC abort")?;
    let q3_after = o.query(REALM_A, &x[&KEPT], &cands).map_err(io)?.ok_or("MAC abort")?;
    let q5_twin = o.query(REALM_B, &x[&TARGET], &cands).map_err(io)?.ok_or("MAC abort")?;
    let q3_twin = o.query(REALM_B, &x[&KEPT], &cands).map_err(io)?.ok_or("MAC abort")?;

    let own5 = {
        let s = reference_step(&x[&TARGET], &t[&TARGET]);
        let tu: i64 = t[&TARGET].iter().zip(&s.u).map(|(p, q)| p * q).sum();
        let vx: i64 = s.v.iter().zip(&x[&TARGET]).map(|(p, q)| p * q).sum();
        tu * vx
    };
    let ti = (TARGET - 1) as usize;

    let preal = 12u64;
    o.setup(preal).map_err(io)?;
    for e in 1..=2u64 {
        o.ingest(preal, e, &IngestPayload::honest(&x[&e], &t[&e])).map_err(io)?.verdict.map_err(|r| format!("{r:?}"))?;
    }
    let (px, pt) = (x[&KEPT].clone(), t[&KEPT].clone());
    let mut poison = Vec::new();
    {
        let mut p = IngestPayload::honest(&px, &pt);
        p.beta[7 * DK] = 1 << 54;
        let xf: Vec<u64> = (0..DK)
            .map(|k| (0..BITS).fold(field::from_i64(-OFFSET), |v, j| field::add(v, field::mul(1 << j, p.beta[j * DK + k]))))
            .collect();
        p.u = (0..DK).map(|k| field::sub(field::from_i64(pt[k]), xf[k])).collect();
        p.v = xf;
        poison.push(("field_wraparound_plane", Err(IngestReject::NotBits), o.ingest(preal, 3, &p).map_err(io)?.verdict));
    }
    poison.push((
        "saturated_key_divergent_step",
        Err(IngestReject::LossNotReduced),
        o.ingest(preal, 4, &IngestPayload::honest(&vec![127; DK], &pt)).map_err(io)?.verdict,
    ));
    {
        let mut p = IngestPayload::honest(&px, &pt);
        p.u.iter_mut().for_each(|v| *v = field::mul(*v, 1000));
        poison.push(("factor_1000x_gradient", Err(IngestReject::NotGradientStep), o.ingest(preal, 5, &p).map_err(io)?.verdict));
    }
    {
        let mut p = IngestPayload::honest(&px, &pt);
        p.v[77] = field::add(p.v[77], 1);
        poison.push(("factor_single_entry_plus_one", Err(IngestReject::NotGradientStep), o.ingest(preal, 6, &p).map_err(io)?.verdict));
    }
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

    let behave = q5_after == q5_twin && q3_after == q3_twin && q5_before[ti].memory - q5_after[ti].memory == own5;
    let kept_intact = argmax(&q3_before) == KEPT && argmax(&q3_after) == KEPT && q3_after == q3_twin;
    let json = format!(
        concat!(
            "{{\n\"bench\":\"crates/dark-pcg-custody/src/bin/sovereign_plastic_agent_demo.rs\",\n",
            "\"processes\":\"3 custodian OS processes (UnixStream peer mesh) + 1 owner process\",\n",
            "\"field\":\"F_p61, p = 2^61 - 2^54 + 1\",\"mac_field\":\"B61Ext5\",\"pairwise_seed_bytes_per_custodian\":{},\n",
            "\"memory\":{{\"dk\":{},\"rank_per_episode\":1,\"storage_elems_per_episode\":{},\"eta\":\"1/{}\"}},\n",
            "\"key_derivation_ms\":{:.1},\n",
            "\"facts\":[\n{}\n],\n",
            "\"ingest\":[\n{}\n],\n",
            "\"query_ms\":{:.1},\n",
            "\"queries\":{{\"episode5_prompt\":{{\"before\":{},\"after\":{},\"twin\":{},\"top1_before\":{},\"top1_after\":{},",
            "\"target_memory_before\":{},\"target_memory_after\":{},\"target_memory_twin\":{},\"episode5_own_term\":{},\"residual_vs_twin\":{}}},\n",
            "\"episode3_prompt\":{{\"before\":{},\"after\":{},\"twin\":{},\"top1_before\":{},\"top1_after\":{},\"after_eq_twin\":{}}}}},\n",
            "\"revocation\":{{\"target\":{},\"revoke_refresh_receipt_ms\":{:.1},\"receipt_bytes\":{},\"receipt_dcbor_bytes\":{},",
            "\"receipt_verdict\":{},\"receipt_verify_us\":{:.1},\"binary_parse_roundtrip\":{},\"dcbor_roundtrip\":{},\"custodians_state_mac_ok\":{:?},",
            "\"receipt_hex\":\"{}\"}},\n",
            "\"properties\":{{\"behaviour_pass\":{},\"poisoning\":[{}],\"poisoning_pass\":{},\"receipt_pass\":{}}},\n",
            "\"owner_link_bytes\":{}\n}}\n"
        ),
        seed_bytes, DK, 2 * DK, STEP_DEN, keys_ms, fact_json.join(",\n"), ingest_json.join(",\n"), query_ms,
        scores_json(&q5_before), scores_json(&q5_after), scores_json(&q5_twin), argmax(&q5_before), argmax(&q5_after),
        q5_before[ti].memory, q5_after[ti].memory, q5_twin[ti].memory, own5, q5_after[ti].total() - q5_twin[ti].total(),
        scores_json(&q3_before), scores_json(&q3_after), scores_json(&q3_twin), argmax(&q3_before), argmax(&q3_after), q3_after == q3_twin,
        TARGET, revoke_ms, rbytes.len(), rdcbor.len(), jstr(&format!("{receipt_ok:?}")), verify_us, parse_ok, dcbor_ok, rv.custodian_ok, hex(&rbytes),
        behave && kept_intact, poison_json.join(","), poison_ok, receipt_ok.is_ok(), bytes_total,
    );
    if let Some(p) = out_path.parent() {
        std::fs::create_dir_all(p).map_err(io)?;
    }
    std::fs::write(&out_path, &json).map_err(io)?;
    println!("{json}");
    Ok(())
}
