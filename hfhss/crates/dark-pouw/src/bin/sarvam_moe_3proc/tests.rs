//! Three custodians in threads over a temp-dir socket mesh (the real `Party`, real gates and checks).

use super::*;
use dark_nonlin::field61::fp61_add;
use mpc::ring::Arith;
use mpc::{fp_from_i128, fp_signed};
use std::panic::{catch_unwind, AssertUnwindSafe};

/// Run `f` as custodians 0, 1, 2; `Err` for a custodian that panicked (an abort).
fn run3<T: Send + 'static>(tag: &str, f: impl Fn(usize, &mut Party, &mut RepSeeds) -> T + Send + Sync + 'static) -> Vec<Result<T, String>> {
    let dir = std::env::temp_dir().join(format!("moe3t-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let listener = UnixListener::bind(dir.join("client.sock")).unwrap();
    let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
    let f = std::sync::Arc::new(f);
    let hs: Vec<_> = (0..3)
        .map(|id| {
            let (dir, f) = (dir.clone(), f.clone());
            std::thread::spawn(move || {
                let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 31; 32]);
                let rpair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 91; 32]);
                let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 50; 32]);
                let mut seeds = RepSeeds { id, pair: rpair, call: 0 };
                catch_unwind(AssertUnwindSafe(|| f(id, &mut p, &mut seeds))).map_err(|e| e.downcast_ref::<String>().cloned().or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string())).unwrap_or_default())
            })
        })
        .collect();
    let out = hs.into_iter().map(|h| h.join().unwrap()).collect();
    drop(client.join().unwrap());
    let _ = std::fs::remove_dir_all(&dir);
    out
}

/// Sum of the custodians' value shares (all must have succeeded).
fn open(per: &[Result<Vec<u64>, String>]) -> Vec<u64> {
    let ok: Vec<&Vec<u64>> = per.iter().map(|r| r.as_ref().expect("a custodian aborted")).collect();
    (0..ok[0].len()).map(|i| fp61_add(fp61_add(ok[0][i], ok[1][i]), ok[2][i])).collect()
}

/// Sum of the custodians' value shares in ring `R`, as integers (all must have succeeded).
fn open_r<R: MoeRing>(per: &[Result<Vec<R::E>, String>]) -> Vec<i128> {
    let ok: Vec<&Vec<R::E>> = per.iter().map(|r| r.as_ref().expect("a custodian aborted")).collect();
    (0..ok[0].len()).map(|i| R::signed(R::add(R::add(ok[0][i], ok[1][i]), ok[2][i]))).collect()
}

/// Custodian 0 holds the values, the others zero; authenticated by `auth3` in ring `R`.
fn input<R: MoeRing>(p: &mut Party, id: usize, vals: &[i64]) -> Aw<R> {
    let sh: Vec<R::E> = vals.iter().map(|&v| if id == 0 { ri::<R>(v as i128) } else { R::zero() }).collect();
    p.auth3_r(&sh)
}

#[test]
fn int_table_reads_exact_values_in_both_window_cases() {
    let f = |y: i64| y * y - 3 * y + (y >= 5) as i64 * 1000;
    let t = gates::int_table(-2048, f);
    for b in 0..4096usize {
        let y = -2048 + b as i64;
        assert_eq!(fp_signed(t.eval_bucket_fp61(b, 0)) as i64, f(y), "case 0 at {y}");
        assert_eq!(fp_signed(t.eval_bucket_fp61(b + 1, -1)) as i64, f(y), "case 1 at {y}");
    }
}

fn greater_exact_on_ties_neighbours_and_far_pairs<R: MoeRing>() {
    // a beats b iff a > b, or a == b and a wins ties
    let pairs: Vec<(i64, i64, bool)> = vec![
        (0, 0, true),
        (0, 0, false),
        (5, 4, false),
        (4, 5, true),
        (-7, -7, true),
        (300, 299, false),
        (299, 300, true),
        (1 << 17, -(1 << 17), false),
        (-(1 << 17), (1 << 17), true),
        // the edge of the domain |2 (a - b) + 1| <= 2^20 - 2^10
        (0, 523_775, true),
        (523_775, 0, false),
        (1500, 1, false),
        (1, 1500, true),
        (256, 0, false),
        (0, 256, true),
        (511, 512, true),
        (512, 511, false),
        (2000, 2001, true),
        // the middle band's edges under trunc_rns: delta = -2045, -2047, 2047, 2045
        (0, 1023, true),
        (0, 1023, false),
        (1023, 0, true),
        (1023, 0, false),
    ];
    let want: Vec<i128> = pairs.iter().map(|&(a, b, w)| (a > b || (a == b && w)) as i128).collect();
    let pp = pairs.clone();
    let per = run3(&format!("greater-{}", R::PATH), move |id, p, _| {
        let tabs = gates::CmpTables::new();
        let a = input::<R>(p, id, &pp.iter().map(|x| x.0).collect::<Vec<_>>());
        let b = input::<R>(p, id, &pp.iter().map(|x| x.1).collect::<Vec<_>>());
        let w: Vec<bool> = pp.iter().map(|x| x.2).collect();
        let r = gates::greater(p, &tabs, &a, &b, &w);
        p.flush();
        r.v
    });
    assert_eq!(open_r::<R>(&per), want);
}

#[test]
fn greater_is_exact_on_ties_neighbours_and_far_pairs() {
    greater_exact_on_ties_neighbours_and_far_pairs::<Fp61>();
}

/// The same pairs through `trunc_rns` and `spline_v2`, including the middle-band edges `|delta| = 2045, 2047` beyond the
/// bit-dealt argument's bound (`a - b = -+1023`).
#[test]
fn greater_is_exact_in_two_planes_on_ties_neighbours_and_far_pairs() {
    greater_exact_on_ties_neighbours_and_far_pairs::<Zm>();
}

fn topk_selects_the_cleartext_top_k<R: MoeRing>() {
    let (t, e, k) = (3usize, 7usize, 3usize);
    let scores: Vec<i64> = vec![
        5, 9, 9, 1, 9, 0, 2, // ties at the top: 1, 2, 4
        -3, 100, 50, 50, 7, 100, -1, // 1, 6 then 2 before 3
        0, 0, 0, 0, 0, 0, 0, // all tied: 0, 1, 2
    ];
    let mut want = vec![0i128; t * k * e];
    for r in 0..t {
        let mut order: Vec<usize> = (0..e).collect();
        order.sort_by(|&a, &b| scores[r * e + b].cmp(&scores[r * e + a]).then(a.cmp(&b)));
        for i in 0..k {
            want[(r * k + i) * e + order[i]] = 1;
        }
    }
    let sc = scores.clone();
    let per = run3(&format!("topk-{}", R::PATH), move |id, p, _| {
        let tabs = gates::CmpTables::new();
        let c = input::<R>(p, id, &sc);
        let o = gates::topk_tournament(p, &tabs, &c, t, e, k, 1000);
        p.flush();
        o.v
    });
    assert_eq!(open_r::<R>(&per), want);
}

#[test]
fn topk_tournament_selects_the_cleartext_top_k_with_ties_to_the_lower_index() {
    topk_selects_the_cleartext_top_k::<Fp61>();
}

#[test]
fn topk_tournament_in_two_planes_selects_the_cleartext_top_k_with_ties_to_the_lower_index() {
    topk_selects_the_cleartext_top_k::<Zm>();
}

const TINY: MoeShape = MoeShape { d: 32, f: 8, e: 8, k: 2, fs: 8 };

/// A deviation is in the program only with the feature. Without it the run is honest, and that it is accepted says nothing.
fn can_deviate(tamper: Option<(&'static str, usize)>) {
    assert!(tamper.is_none() || cfg!(feature = "fault-injection"), "nobody deviates here: run this test with --features fault-injection");
}

type RunOut<R> = Vec<Result<(Vec<<R as Arith>::E>, moe::AccessReport), String>>;

/// Run one strategy on synthetic weights in ring `R`; `tamper` = (class, custodian), `weak`: disable the Freivalds
/// checks.
fn run_strategy<R: MoeRing>(name: &'static str, t: usize, tamper: Option<(&'static str, usize)>, weak: bool) -> RunOut<R> {
    can_deviate(tamper);
    let tag = format!("{name}-{}-{}-{}", R::PATH, tamper.map(|x| x.0).unwrap_or("none"), weak as u8);
    run3(&tag, move |id, p, seeds| {
        let w = MoeWeights::synthetic(TINY, 3);
        let x = tiny_x(t);
        if let Some((class, who)) = tamper {
            if who == id {
                p.tamper = Some(class.into());
            }
        }
        p.checks.freivalds = !weak;
        let xa = input::<R>(p, id, &x);
        let tabs = Tables::new(&Bounds::default());
        let mut acc = strategy::<R>(name).unwrap();
        let (y, rep) = moe_forward(p, seeds, &tabs, &w, &Bounds::default(), acc.as_mut(), &xa, t);
        p.flush();
        (y.v, rep)
    })
}

fn tiny_x(t: usize) -> Vec<i64> {
    let mut st = Stream::new(&[9u8; 32], "moe/test-x", 0);
    (0..t * TINY.d).map(|_| (0.5 * gauss(&mut st) * (1u64 << FX) as f64).round() as i64).collect()
}

fn open_y<R: MoeRing>(per: &RunOut<R>) -> Vec<f64> {
    let v: Vec<Result<Vec<R::E>, String>> = per.iter().map(|r| r.as_ref().map(|x| x.0.clone()).map_err(|e| e.clone())).collect();
    open_r::<R>(&v).iter().map(|&v| v as f64 / (1u64 << FY) as f64).collect()
}

fn max_err(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(x, y)| (x - y).abs()).fold(0.0, f64::max)
}

/// `|a - b| <= c bound` elementwise; returns the worst ratio.
fn within(a: &[f64], b: &[f64], bound: &[f64], c: f64) -> f64 {
    a.iter().zip(b).zip(bound).map(|((x, y), e)| (x - y).abs() / (c * e)).fold(0.0, f64::max)
}

fn strategies_match_leaky_and_the_reference<R: MoeRing>(names: &[&'static str]) {
    let t = 3;
    let w = MoeWeights::synthetic(TINY, 3);
    let b = Bounds::default();
    let r = reference::reference(&w, &tiny_x(t), t, &Tables::new(&b), R::TRUNC_ULPS);
    let min_gap = r.gap.iter().cloned().fold(f64::INFINITY, f64::min);
    assert!(min_gap > 4.0 * r.score_err, "test input has a near-tie at the k-th selection ({min_gap} vs score error {})", r.score_err);
    let leaky = open_y::<R>(&run_strategy::<R>("leaky", t, None, false));
    let scale = r.y.iter().map(|v| v.abs()).fold(0.0, f64::max);
    assert!(scale > 0.05, "reference output too small to compare ({scale})");
    let q = within(&leaky, &r.y, &r.err, 1.0);
    assert!(q <= 1.0, "{}: leaky vs reference: {q} times the propagated bound", R::PATH);
    for &name in names {
        let y = open_y::<R>(&run_strategy::<R>(name, t, None, false));
        let q = within(&y, &leaky, &r.err, 2.0);
        assert!(q <= 1.0, "{}: {name} vs leaky: {q} times twice the propagated bound", R::PATH);
    }
}

#[test]
fn every_strategy_matches_leaky_and_the_cleartext_reference_within_the_propagated_gate_error() {
    strategies_match_leaky_and_the_reference::<Fp61>(&["dense", "dlsn", "union", "pir", "oram:3"]);
}

#[test]
fn every_two_plane_strategy_matches_leaky_and_the_cleartext_reference_within_the_propagated_gate_error() {
    strategies_match_leaky_and_the_reference::<Zm>(&["dense", "dlsn", "union"]);
}

/// `pir` and `oram` have no two-plane construction: asking for them without `--trunc-bits` is an error, not a silent
/// fall-back to `Fp61`.
#[test]
fn two_planes_refuse_pir_and_oram() {
    for name in ["pir", "oram", "oram:3"] {
        let e = strategy::<Zm>(name).err().expect("a two-plane pir/oram strategy was built");
        assert!(e.contains("--trunc-bits"), "{name}: {e}");
        assert!(strategy::<Fp61>(name).is_ok());
    }
}

#[test]
fn leaky_opens_exactly_the_reference_selection() {
    let t = 3;
    let w = MoeWeights::synthetic(TINY, 3);
    let r = reference::reference(&w, &tiny_x(t), t, &Tables::new(&Bounds::default()), Fp61::TRUNC_ULPS);
    for rep in [run_strategy::<Fp61>("leaky", t, None, false)[0].as_ref().expect("custodian 0 aborted").1.clone(), run_strategy::<Zm>("leaky", t, None, false)[0].as_ref().expect("custodian 0 aborted").1.clone()] {
        assert_eq!(rep.opened_experts, r.sel);
    }
}

/// The abort messages of the custodians that detected a deviation (not those that then lost a peer's socket).
fn aborts<T>(per: &[Result<T, String>]) -> Vec<String> {
    per.iter().filter_map(|r| r.as_ref().err().cloned()).filter(|m| !m.contains("failed to fill whole buffer") && !m.contains("Broken pipe") && !m.contains("Connection reset")).collect()
}

/// A deviation the Freivalds check of stage `check` must catch: with the checks the run aborts in that stage.
/// Without them (`weak`) it either completes with an output that differs from the honest one (an in-range forgery,
/// which nothing else would catch) or aborts in a later stage (a wrong share copy puts a uniform field element into
/// the product, which a later gate's range check rejects only after it has flowed into that gate). Either way the
/// check is what stops it first.
fn caught_first_by_freivalds<R: MoeRing>(name: &'static str, class: &'static str, who: usize, check: &str) {
    let t = 2;
    let per = run_strategy::<R>(name, t, Some((class, who)), false);
    assert!(per.iter().any(|r| r.is_err()), "{class} on custodian {who} was not rejected");
    let ab = aborts(&per);
    assert!(!ab.is_empty(), "{class}: every abort was a lost socket: {:?}", per.iter().filter_map(|r| r.as_ref().err()).collect::<Vec<_>>());
    assert!(ab.iter().all(|m| m.contains(&format!("stage {check},"))), "{class}: rejected outside the check stage {check}: {ab:?}");
    let weak = run_strategy::<R>(name, t, Some((class, who)), true);
    let wab = aborts(&weak);
    if wab.is_empty() {
        let honest = open_y::<R>(&run_strategy::<R>(name, t, None, false));
        let y = open_y::<R>(&weak);
        assert!(max_err(&y, &honest) > 1e-3, "{class}: the deviation did not change the output, so the test proves nothing");
    } else {
        assert!(wab.iter().all(|m| !m.contains(&format!("stage {check},"))), "{class}: without the Freivalds check it still aborted in {check}: {wab:?}");
    }
}

#[test]
fn rejects_tampered_one_hot_selection_copy() {
    caught_first_by_freivalds::<Fp61>("dlsn", "onehot_forward", 1, "dlsn_select_check");
    caught_first_by_freivalds::<Zm>("dlsn", "onehot_forward", 1, "dlsn_select_check");
}

#[test]
fn rejects_forged_selection_product() {
    caught_first_by_freivalds::<Fp61>("dlsn", "select_local", 2, "dlsn_select_check");
    caught_first_by_freivalds::<Zm>("dlsn", "select_local", 2, "dlsn_select_check");
}

#[test]
fn rejects_wrong_activation_copy_in_the_selection() {
    caught_first_by_freivalds::<Fp61>("dlsn", "x_forward", 0, "dlsn_select_check");
    caught_first_by_freivalds::<Zm>("dlsn", "x_forward", 0, "dlsn_select_check");
}

#[test]
fn rejects_forged_scatter_product() {
    caught_first_by_freivalds::<Fp61>("dlsn", "scatter_local", 1, "dlsn_scatter_check");
    caught_first_by_freivalds::<Zm>("dlsn", "scatter_local", 1, "dlsn_scatter_check");
}

#[test]
fn rejects_wrong_weighted_row_copy_in_the_scatter() {
    caught_first_by_freivalds::<Fp61>("dlsn", "hw_forward", 2, "dlsn_scatter_check");
    caught_first_by_freivalds::<Zm>("dlsn", "hw_forward", 2, "dlsn_scatter_check");
}

/// Table `2^n x w` with distinct rows.
fn pir_table(n: usize, w: usize) -> Vec<i32> {
    (0..(1usize << n) * w).map(|q| ((q * 7919) % 100_003) as i32 - 50_000).collect()
}

fn run_pir(n: usize, w: usize, idx: Vec<i64>, tamper: Option<(&'static str, usize)>) -> Vec<Result<Vec<u64>, String>> {
    can_deviate(tamper);
    let tag = format!("pir-{n}-{}", tamper.map(|x| x.0).unwrap_or("none"));
    run3(&tag, move |id, p, _| {
        if let Some((class, who)) = tamper {
            if who == id {
                p.tamper = Some(class.into());
            }
        }
        let table = pir_table(n, w);
        let ia = input::<Fp61>(p, id, &idx).to_au();
        let mut own = Stream::new(&[id as u8 + 1; 32], "test/pir-own", 0);
        let (y, _) = pir::pir_lookup(p, &table, n, w, &ia, 0, &mut own);
        p.flush();
        y.v
    })
}

#[test]
fn pir_lookup_returns_the_exact_rows_at_the_domain_edges() {
    let (n, w) = (6usize, 5usize);
    let idx = vec![0i64, 63, 17, 17, 1];
    let table = pir_table(n, w);
    let want: Vec<u64> = idx.iter().flat_map(|&i| table[i as usize * w..(i as usize + 1) * w].iter().map(|&v| fp_from_i128(v as i128))).collect();
    assert_eq!(open(&run_pir(n, w, idx, None)), want);
}

#[test]
fn rejects_pir_keys_at_a_shifted_point() {
    // a consistent DPF pair at r + 1: a valid unit vector, but not at the authenticated r
    let per = run_pir(6, 3, vec![5, 9], Some(("pir_key_point", 0)));
    assert!(per.iter().any(|r| r.is_err()), "keys at a shifted point were accepted");
}

#[test]
fn rejects_wrong_pir_key_share_payload() {
    // the MAC payload is (Delta_a + Delta_b + 1), not (Delta_a + Delta_b)
    let per = run_pir(6, 3, vec![5, 9], Some(("pir_key_payload", 0)));
    assert!(per.iter().any(|r| r.is_err()), "a wrong MAC payload was accepted");
}

#[test]
fn rejects_an_evaluator_shifting_its_unit_vector_share() {
    let per = run_pir(6, 3, vec![5, 9], Some(("pir_eval_share", 1)));
    assert!(per.iter().any(|r| r.is_err()), "an evaluator's shifted share was accepted");
}

#[test]
fn rejects_a_forged_product_with_a_pir_fetched_block() {
    caught_first_by_freivalds::<Fp61>("pir", "pir_gate_up_local", 1, "pir_gate_up_check");
}

#[test]
fn oram_epochs_open_distinct_positions_and_match_leaky_across_a_reshuffle() {
    // shelter 3 with k = 2: one token per epoch, so t = 3 tokens run three shuffles
    let t = 3;
    let w = MoeWeights::synthetic(TINY, 3);
    let r = reference::reference(&w, &tiny_x(t), t, &Tables::new(&Bounds::default()), Fp61::TRUNC_ULPS);
    let leaky = open_y::<Fp61>(&run_strategy::<Fp61>("leaky", t, None, false));
    let per = run_strategy::<Fp61>("oram:3", t, None, false);
    let y = open_y::<Fp61>(&per);
    let q = within(&y, &leaky, &r.err, 2.0);
    assert!(q <= 1.0, "oram vs leaky: {q} times twice the propagated bound");
    let rep = &per[0].as_ref().unwrap().1;
    for pos in &rep.opened_experts {
        assert_eq!(pos.len(), 2);
        assert!(pos[0] != pos[1] && pos.iter().all(|&j| j < TINY.e + 3));
    }
    // the openings are shuffled positions, not the experts: across the three tokens they differ from the selection
    // (an identity permutation would open exactly the expert ids)
    assert_ne!(rep.opened_experts, r.sel, "ORAM opened the routing itself");
}

#[test]
fn rejects_a_shuffle_message_off_by_one() {
    let per = run_strategy::<Fp61>("oram:3", 1, Some(("oram_shuffle_send", 0)), false);
    assert!(per.iter().any(|r| r.is_err()), "a corrupted shuffle was accepted");
}

#[test]
fn rejects_an_inconsistent_replicated_copy_of_the_shuffled_table() {
    let per = run_strategy::<Fp61>("oram:3", 1, Some(("oram_copy_forward", 2)), false);
    assert!(per.iter().any(|r| r.is_err()), "an inconsistent replicated copy was accepted");
}

#[test]
fn rejects_a_forged_product_with_a_shuffled_block() {
    caught_first_by_freivalds::<Fp61>("oram:3", "rss_local", 1, "oram_gate_up_check");
}

#[test]
fn dlsn_dense_and_pir_never_open_a_value_and_leaky_union_oram_open_once_per_token() {
    // per custodian thread, one token: leaky opens O, union its expert union, oram its access positions (distinct
    // uniform positions whatever the routing); dlsn, dense and pir open nothing the routing could reach
    for (name, want, two) in [("dlsn", 0usize, false), ("dense", 0, false), ("pir", 0, false), ("oram:3", 1, false), ("leaky", 1, false), ("union", 1, false), ("dlsn", 0, true), ("dense", 0, true), ("leaky", 1, true), ("union", 1, true)] {
        let tag = format!("opens-{name}-{two}");
        let per = run3(&tag, move |id, p, seeds| {
            fn go<R: MoeRing>(name: &str, id: usize, p: &mut Party, seeds: &mut RepSeeds) -> usize {
                let w = MoeWeights::synthetic(TINY, 3);
                let xa = input::<R>(p, id, &tiny_x(1));
                let b = Bounds::default();
                let tabs = Tables::new(&b);
                let mut acc = strategy::<R>(name).unwrap();
                moe::OPEN_ALL_CALLS.with(|c| c.set(0));
                let _ = moe_forward(p, seeds, &tabs, &w, &b, acc.as_mut(), &xa, 1);
                p.flush();
                moe::OPEN_ALL_CALLS.with(|c| c.get())
            }
            if two { go::<Zm>(name, id, p, seeds) } else { go::<Fp61>(name, id, p, seeds) }
        });
        for r in per {
            assert_eq!(r.expect("a custodian aborted"), want, "{name} (two planes: {two}): open_all calls");
        }
    }
}

#[test]
fn a_dealer_choosing_h_inside_the_range_slack_cannot_shift_the_row() {
    // h = -1 passes the range check; with the offset the rows stay exact (with z = i + V (h + 1) - r they were i + 1)
    let (n, w) = (6usize, 5usize);
    let idx = vec![5i64, 17, 0, 62];
    let table = pir_table(n, w);
    let want: Vec<u64> = idx.iter().flat_map(|&i| table[i as usize * w..(i as usize + 1) * w].iter().map(|&v| fp_from_i128(v as i128))).collect();
    let per = run_pir(n, w, idx, Some(("pir_h_negative", 0)));
    if per.iter().all(|r| r.is_ok()) {
        assert_eq!(open(&per), want, "the dealer's h moved a row");
    }
}

#[test]
fn split_field_dot_equals_the_i128_dot_at_extreme_values() {
    // largest shares (p - 1, 2^61 - 2^54) and table entries at both signs of the 2^21 bound, over runs that cross
    // the i64 fold boundary
    let p = dark_nonlin::field61::P61;
    let mut lut = [0i32; 256];
    for (b, v) in lut.iter_mut().enumerate() {
        *v = match b % 4 {
            0 => (1 << 21) - 1,
            1 => -((1 << 21) - 1),
            2 => b as i32 * 977 - 125_000,
            _ => 0,
        };
    }
    let mut st = Stream::new(&[5u8; 32], "test/split-dot", 0);
    for len in [1usize, 511, 512, 513, 4096, 10_000] {
        let codes: Vec<u8> = (0..len).map(|i| (i * 37 % 256) as u8).collect();
        let x: Vec<u64> = (0..len).map(|i| if i % 3 == 0 { p - 1 } else if i % 3 == 1 { st.fp() } else { (1u64 << 61) - (1 << 54) }).collect();
        let want: i128 = codes.iter().zip(&x).map(|(&q, &v)| lut[q as usize] as i128 * v as i128).sum();
        assert_eq!(moe::dot_q_split(&codes, &lut, &x, 22), want, "len {len}");
    }
}

// ---------------------------------------------------------------------------------------------------------------
// The comparison under the two-plane truncation (`lean/Hfhss/RnsCompare.lean`), on cleartext integers
// ---------------------------------------------------------------------------------------------------------------

use dark_nonlin::rns_trunc::{trunc_reference, PairMask, RnsTruncParams};

/// The gate's read of a one-tick table on `[-2048, 2048)` at the integer `z`: bucket `(z + 2048) mod 4096`, offset 0
/// (`RnsCompare.tabRead`).
fn tab_read(t: &dark_nonlin::vec_spline3pc::VecSplineTable, z: i64) -> i64 {
    fp_signed(t.eval_bucket_fp61((z + 2048).rem_euclid(4096) as usize, 0)) as i64
}

/// A pair mask whose remainder is `rho` (`r = 2^s q + rho`), from a word built so that `pair_mask` returns it.
fn mask_with_rho(rho: i128, q: i128, prm: &RnsTruncParams) -> PairMask {
    let (h, d) = (1i128 << (prm.shift - 1), 1i128 << prm.shift);
    let m = dark_nonlin::rns_trunc::pair_mask((rho + h + d * q) as u128, prm);
    assert_eq!(m.r, d * q + rho);
    m
}

/// `greater` on cleartext integers as the two-plane gate computes it (`RnsCompare.greaterOut`): `y` is
/// `trunc_reference(delta)` with the three masks (`trunc_rns`'s arithmetic, CRT lift included), the level-one tables
/// are read at `y - j`, the sign table at `inner delta - j2`. `j = j2 = 0` is `spline_v2` (exact reads); `{0, 1}` the
/// bit-dealt spline's one-tick shift.
fn greater_model(tabs: &gates::CmpTables, delta: i64, masks: &[PairMask; 3], j: i64, j2: i64) -> i64 {
    let prm = RnsTruncParams::deployed(gates::CMP_VB, gates::CMP_S);
    let y = trunc_reference(delta as i128, masks, &prm) as i64;
    let ge = tab_read(&tabs.level[0], y - j);
    let inner = tab_read(&tabs.level[1], y - j);
    ge + inner * tab_read(&tabs.sign[0], inner * delta - j2)
}

/// Every combination of extreme and middle remainders for the three pair masks (`rho in [-2^(s-1), 2^(s-1))`), with
/// quotients spread over the mask range.
fn extreme_masks() -> Vec<[PairMask; 3]> {
    let prm = RnsTruncParams::deployed(gates::CMP_VB, gates::CMP_S);
    let h = 1i128 << (gates::CMP_S - 1);
    let rhos = [-h, -h + 1, -1, 0, h / 2, h - 1];
    let qs = [0i128, 12_345, (1i128 << (119 - gates::CMP_S)) - 1];
    let mut out = Vec::new();
    for (i, &a) in rhos.iter().enumerate() {
        for &b in &rhos {
            for &c in &rhos {
                out.push([mask_with_rho(a, qs[i % 3], &prm), mask_with_rho(b, qs[(i + 1) % 3], &prm), mask_with_rho(c, qs[(i + 2) % 3], &prm)]);
            }
        }
    }
    out
}

/// The odd `delta` the tests sweep: every one with `|delta| < 4100` (the middle band and both decisive edges) and
/// the 2048 nearest each end of the domain `|delta| <= CMP_DELTA_MAX`.
fn sweep_deltas() -> Vec<i64> {
    let top = gates::CMP_DELTA_MAX - 1; // the largest odd value in the domain
    let mut v: Vec<i64> = (-4099..=4099).filter(|d| d % 2 != 0).collect();
    v.extend((0..2048).flat_map(|i| [top - 2 * i, -(top - 2 * i)]));
    v
}

#[test]
fn greater_is_exact_under_trunc_rns_at_every_rounding_extreme() {
    let tabs = gates::CmpTables::new();
    let masks = extreme_masks();
    let mut seen_y_minus_round = std::collections::BTreeSet::new();
    for &delta in &sweep_deltas() {
        let want = (delta > 0) as i64;
        for m in &masks {
            for (j, j2) in [(0, 0), (1, 0), (0, 1), (1, 1)] {
                assert_eq!(greater_model(&tabs, delta, m, j, j2), want, "delta {delta}, shifts ({j}, {j2}), masks {m:?}");
            }
            let prm = RnsTruncParams::deployed(gates::CMP_VB, gates::CMP_S);
            let y = trunc_reference(delta as i128, m, &prm) as i64;
            seen_y_minus_round.insert(y - (delta + 256).div_euclid(512));
        }
    }
    // the sweep reaches trunc_rns's whole error range, not only trunc_v's {0, 1} for odd delta
    assert_eq!(seen_y_minus_round.into_iter().collect::<Vec<_>>(), vec![-2, -1, 0, 1, 2]);
}

/// The bit-dealt argument (`y - round(delta / 2^9) in {0, 1}`, middle band `|delta| <= 1792`) is false for the
/// two-plane truncation: masks exist that put an odd `delta` outside both (`RnsCompare.old_error_set_fails`,
/// `old_middle_bound_fails`). With the exact reads of `spline_v2` (`j = 0`), `delta = -2045` reaches the middle band
/// when every remainder is `2^8 - 1`; the decision survives because the sign table reaches `|delta| < 2048`.
#[test]
fn old_comparison_argument_fails_under_trunc_rns() {
    let tabs = gates::CmpTables::new();
    let prm = RnsTruncParams::deployed(gates::CMP_VB, gates::CMP_S);
    let masks = extreme_masks();
    let y_of = |delta: i64, m: &[PairMask; 3]| trunc_reference(delta as i128, m, &prm) as i64;
    // y - round = -1 at delta = 1
    assert!(masks.iter().any(|m| y_of(1, m) - (1 + 256i64).div_euclid(512) == -1));
    let m = masks.iter().find(|m| y_of(-2045, m) == -2).expect("a mask set puts delta = -2045 in the middle band");
    assert_eq!(greater_model(&tabs, -2045, m, 0, 0), 0);
}

/// The margin: a sign read one tick above its input (`j2 = -1`) gives the wrong answer at `delta = -1`, and a
/// level-one read two ticks below wraps at the bottom of the domain (`RnsCompare.greater_wrong_with_upward_shift`,
/// `greater_wrong_with_two_tick_shift`). Any spline used by `greater` must read at `z` or `z - 1`.
#[test]
fn greater_rejects_reads_outside_z_and_z_minus_one() {
    let tabs = gates::CmpTables::new();
    let prm = RnsTruncParams::deployed(gates::CMP_VB, gates::CMP_S);
    let masks = extreme_masks();
    let y_of = |delta: i64, m: &[PairMask; 3]| trunc_reference(delta as i128, m, &prm) as i64;
    for m in &masks {
        assert_eq!(greater_model(&tabs, -1, m, 0, 0), 0);
        assert_eq!(greater_model(&tabs, -1, m, 0, -1), 1, "an upward sign read stays right");
    }
    let bottom = -(gates::CMP_DELTA_MAX - 1);
    let m = masks.iter().find(|m| y_of(bottom, m) == -2047).expect("a mask set reaches y = -2047");
    assert_eq!(greater_model(&tabs, bottom, m, 0, 0), 0);
    assert_eq!(greater_model(&tabs, bottom, m, 2, 0), 1, "a two-tick read stays right");
}

// ---------------------------------------------------------------------------------------------------------------
// The ring-generic replicated products at Fp61 are `rep.rs`
// ---------------------------------------------------------------------------------------------------------------

/// This custodian's bytes sent (online + offline) and rounds so far.
fn traffic(p: &Party) -> (u64, u64) {
    p.net.stats.values().fold((0, 0), |(b, r), s| (b + s.online_sent + s.offline_sent, r + s.rounds))
}

/// `replicate_r`, `local_product_r` and `ProdCheckR` at `Fp61` against `rep.rs` on the same seeds: the same replicated
/// copies, the same local products (both layouts), and the same bytes and rounds for every step; the authenticated
/// products then pass both checks.
#[test]
fn rep_r_at_fp61_is_byte_identical_to_rep() {
    let (m, k, n) = (4usize, 6usize, 3usize);
    let per = run3("rep-r", move |id, p, seeds| {
        let xv: Vec<i64> = (0..(m * k) as i64).map(|i| i * 7 - 50).collect();
        let yv: Vec<i64> = (0..(k * n) as i64).map(|i| 3 - i * 5).collect();
        let x = input::<Fp61>(p, id, &xv);
        let y = input::<Fp61>(p, id, &yv);
        let ytv: Vec<i64> = (0..n * k).map(|q| yv[(q % k) * n + q / k]).collect();
        let yt = input::<Fp61>(p, id, &ytv);
        let pair = seeds.pair;
        let mut s_old = RepSeeds { id, pair, call: 0 };
        let mut s_new = RepSeeds { id, pair, call: 0 };
        let mut steps = Vec::new();
        // replicate
        let t0 = traffic(p);
        let xr = rep::replicate(p, &mut s_old, &x.to_au(), "none", 0);
        let yr = rep::replicate(p, &mut s_old, &y.to_au(), "none", 0);
        let ytr = rep::replicate(p, &mut s_old, &yt.to_au(), "none", 0);
        let t1 = traffic(p);
        let xr2 = rep_r::replicate_r(p, &mut s_new, &x, "none", 0);
        let yr2 = rep_r::replicate_r(p, &mut s_new, &y, "none", 0);
        let ytr2 = rep_r::replicate_r(p, &mut s_new, &yt, "none", 0);
        let t2 = traffic(p);
        steps.push((t1.0 - t0.0, t1.1 - t0.1) == (t2.0 - t1.0, t2.1 - t1.1));
        steps.push((xr.own == xr2.own && xr.next == xr2.next && xr.sum == xr2.sum) && yr.sum == yr2.sum && ytr.sum == ytr2.sum);
        // local products, both layouts
        let z = rep::local_product(p, &mut s_old, &xr, &yr, rep::Layout::Rows, m, k, n, "none", 0, 0);
        let zt = rep::local_product(p, &mut s_old, &xr, &ytr, rep::Layout::Transposed, m, k, n, "none", 0, 0);
        let z2 = rep_r::local_product_r(p, &mut s_new, &xr2, &yr2, rep::Layout::Rows, m, k, n, "none", 0, 0);
        let zt2 = rep_r::local_product_r(p, &mut s_new, &xr2, &ytr2, rep::Layout::Transposed, m, k, n, "none", 0, 0);
        steps.push(z == z2 && zt == zt2);
        // authenticate and check under both
        let za = p.auth3(&z);
        let ta = traffic(p);
        let mut pc = rep::ProdCheck::new(p, "test/rep");
        let xa = x.to_au();
        let ya = y.to_au();
        pc.items.push(rep::Item { x: &xa, y: &ya, layout: rep::Layout::Rows, z: za.clone(), m, k, n });
        let c1 = pc.verify(p);
        let tb = traffic(p);
        let mut pc2 = rep_r::ProdCheckR::<Fp61>::new(p, "test/rep");
        let za2: Aw<Fp61> = za.into();
        pc2.items.push(rep_r::ItemR { x: &x, y: &y, layout: rep::Layout::Rows, z: za2, m, k, n });
        let c2 = pc2.verify(p);
        let tc = traffic(p);
        steps.push(c1 == 1 && c2 == 1 && (tb.0 - ta.0, tb.1 - ta.1) == (tc.0 - tb.0, tc.1 - tb.1));
        steps
    });
    for (i, r) in per.into_iter().enumerate() {
        assert_eq!(r.expect("a custodian aborted"), vec![true; 4], "custodian {i}: replicate traffic, copies, products, check traffic");
    }
}

/// `moe::SCORE_SLACK` covers the sigmoid table's error over both window cases (`< 2^-6` real) plus a truncation's two
/// ulps, so `route`'s domain bound holds for every score either ring produces.
#[test]
fn sigmoid_table_error_fits_the_score_slack() {
    let tabs = Tables::new(&Bounds::default());
    let sup = tabs.sigmoid[0].sup_error(moe::sigmoid);
    assert!(sup < 2f64.powi(-6), "sigmoid table error {sup}");
    assert!((sup * (1u64 << moe::FS) as f64).ceil() as i64 + 2 <= moe::SCORE_SLACK);
}
