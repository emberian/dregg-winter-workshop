//! Sequential online network rounds of one GDN mixer, one SwiGLU MLP and one full-attention mixer at the toy
//! [`BonsaiConfig::tiny_test`] shapes, counted by the transport ([`dark_3pc_core::net::StageStat::rounds`]: one per
//! online `Mesh::exchange` that sends or receives), next to the opened outputs.

use super::*;
use crate::attn_rns::run_attn_mixer_traced;
use crate::layer_rns::mlp_r;
use std::collections::BTreeMap;

/// Online rounds per stage of one party over one call, and the opened output (evaluators 0 and 1).
type Measured = (BTreeMap<String, u64>, Option<Vec<i128>>);

fn stage_rounds(p: &Party) -> BTreeMap<String, u64> {
    p.net.stats.iter().map(|(k, s)| (k.clone(), s.rounds)).collect()
}

fn diff(before: &BTreeMap<String, u64>, after: &BTreeMap<String, u64>) -> BTreeMap<String, u64> {
    after.iter().filter_map(|(k, &a)| {
        let d = a - before.get(k).copied().unwrap_or(0);
        (d > 0).then(|| (k.clone(), d))
    }).collect()
}

fn measure_one(p: &mut Party, f: impl FnOnce(&mut Party) -> Aw<ZmExt2>) -> Measured {
    p.stage("round_count/idle");
    let before = stage_rounds(p);
    let y = f(p);
    p.stage("round_count/idle");
    let rounds = diff(&before, &stage_rounds(p));
    let opened = open_zm(p, &y);
    (rounds, opened)
}

const T: usize = 4;

/// `[gdn mixer, swiglu mlp, attention mixer]` on one party.
fn measure_layers(mut p: Party) -> [Measured; 3] {
    let cfg = BonsaiConfig::tiny_test();
    let d = cfg.hidden_size;
    let (plan, pr) = synth_gdn_plan_and_planr(&cfg, 0);
    let mut st = Stream::new(&[41u8; 32], "round_count/x", 0);
    let x: Vec<i128> = (0..T * d).map(|_| ((st.below(2048) as i128) - 1024) << (FX - 11)).collect();
    let x0 = Aw::<ZmExt2>::from(&p.pair_value_ext2(0, 1, &x));
    let mut h1 = Aw::<ZmExt2>::default();
    let gdn = measure_one(&mut p, |p| {
        let mut past = GdnPast::<ZmExt2>::for_config(&cfg);
        h1 = gdn_mixer_r(p, &plan, &pr, &x0, &mut past, false);
        h1.clone()
    });
    let mlp = measure_one(&mut p, |p| mlp_r(p, &pr.mlp, &h1, T, false));
    let w = synth_attn_layer(&cfg, 1);
    let attn = measure_one(&mut p, |p| {
        let mut cache = KvCache2::for_config(&cfg);
        run_attn_mixer_traced(p, &w, &x0, &mut cache, 0, None)
    });
    [gdn, mlp, attn]
}

fn total(r: &BTreeMap<String, u64>) -> u64 {
    r.values().sum()
}

/// `(layer, online rounds max over custodians, output digest)` before the spline checks shared rounds: measured by
/// this test on the sequential `spline_rns_with_flag_ext2` (one pair opening and two batch-zero checks per trial, four
/// trials, each in its own rounds).
const BEFORE: [(&str, u64, &str); 3] = [
    ("gdn", 217, "76e51ee8d39e078a88271812490aae49937cd39a8ee7767d3e4c8cf3e7175e80"),
    ("swiglu", 62, "41b28e0bf5a3bd3b2e3dd41df79c59d9b052ef136ef4ed30bbf3b082a5c1449b"),
    ("attn", 249, "d4095c4f0b664bf339b2dba3d35590e86c46ffa452290f4d594363e472cd6c63"),
];

/// The same layers with the spline's checks in three shared rounds (`Party::spline_checks_ext2`).
const AFTER: [u64; 3] = [111, 31, 103];

#[test]
fn round_count_toy_gdn_swiglu_attention() {
    let res = run_three(measure_layers);
    for (i, &(name, before, digest)) in BEFORE.iter().enumerate() {
        let per: Vec<u64> = res.iter().map(|r| total(&r[i].0)).collect();
        eprintln!("{name}: rounds per party {per:?} (before: max {before})");
        for (k, v) in &res[0][i].0 {
            eprintln!("  {k:<24} p0 {v:>4} p1 {:>4} p2 {:>4}", res[1][i].0.get(k).copied().unwrap_or(0), res[2][i].0.get(k).copied().unwrap_or(0));
        }
        let o0 = res[0][i].1.as_ref().unwrap();
        assert_eq!(o0, res[1][i].1.as_ref().unwrap(), "{name}: evaluators disagree");
        let mut h = [0u8; 32];
        let bytes: Vec<u8> = o0.iter().flat_map(|v| v.to_le_bytes()).collect();
        dark_nonlin::turboshake::turboshake128(&bytes, 0x1f, &mut h);
        let got = h.iter().map(|b| format!("{b:02x}")).collect::<String>();
        assert_eq!(got, digest, "{name}: opened output differs from the sequential-check run");
        let max = *per.iter().max().unwrap();
        assert_eq!(max, AFTER[i], "{name}: online rounds");
        assert!(max < before, "{name}: {max} rounds, not below {before}");
    }
}
