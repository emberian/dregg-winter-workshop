//! A chain of committed SGD steps verifies, rejects every broken link or tampered message, and
//! its masked sumchecks depend on the witness only through what the masking argument allows.

use dsig_field::poly::eq_at_index;
use dsig_field::rng::{SplitMix64, XofRng};
use dsig_field::{Ext5, Fp, Transcript};
use dsig_hypergraph::chained_training::{ChainError, ChainProof, ChainStep, Example, Reveal, chain_step, prove_chain, prove_claimed_chain, verify_chain};
use dsig_hypergraph::reverse_ad_grad::LoraBonsaiBlock;
use dsig_field::libra::{RoundMask, prove_product_masked};

fn setup() -> ChainStep {
    let block = LoraBonsaiBlock { rows: 8, cols: 128, seed: 77, rank: 1, block: 64, square: true };
    let f = block.hypergraph().unwrap();
    chain_step(&f, block.n_params(), Fp::new(16).inverse()).unwrap()
}

fn sample(rng: &mut SplitMix64, n: usize) -> Vec<Fp> {
    (0..n).map(|_| Fp::new(rng.next_u64() % 1000)).collect()
}

fn examples(cs: &ChainStep, k: usize, seed: u64) -> (Vec<Fp>, Vec<Example>) {
    let mut rng = SplitMix64::new(seed);
    let w0 = sample(&mut rng, cs.n_params());
    let data = (0..k).map(|_| Example { x: sample(&mut rng, cs.step.n_data), target: sample(&mut rng, cs.step.n_out) }).collect();
    (w0, data)
}

fn prove(cs: &ChainStep, w0: &[Fp], data: &[Example], reveal: Reveal, seed: u8) -> (Vec<Vec<Fp>>, ChainProof) {
    prove_chain(cs, w0, data, reveal, &mut Transcript::new(b"chain"), &mut XofRng::from_seed([seed; 32])).unwrap()
}

fn check(cs: &ChainStep, data: &[Example], proof: &ChainProof) -> Result<(), ChainError> {
    verify_chain(cs, data, proof, &mut Transcript::new(b"chain"))
}

#[test]
fn honest_chains_verify() {
    let cs = setup();
    let (w0, data) = examples(&cs, 4, 1);
    let (params, proof) = prove(&cs, &w0, &data[..3], Reveal { initial: true, last: true }, 1);
    check(&cs, &data[..3], &proof).unwrap();
    assert_eq!(proof.last.as_ref(), Some(&params[3]));
    for (t, ex) in data[..3].iter().enumerate() {
        let out = cs.step.eval(&params[t], &ex.x, &ex.target).unwrap();
        assert_eq!(out.params_next, params[t + 1]);
        assert_eq!(out.loss, proof.losses[t]);
        assert!(out.grad_params.iter().any(|g| *g != Fp::ZERO));
    }
    let (_, hidden) = prove(&cs, &w0, &data, Reveal::default(), 2);
    assert!(hidden.initial.is_none() && hidden.last.is_none());
    check(&cs, &data, &hidden).unwrap();
    eprintln!("K = 4 chain: {} bytes, {} bilinear layers per step", hidden.size_bytes(), cs.shape.levels.len());

    // A wrong revealed endpoint is caught by the openings (it is absorbed before all of them).
    let mut bad = proof.clone();
    bad.last.as_mut().unwrap()[0] += Fp::ONE;
    assert!(matches!(check(&cs, &data[..3], &bad), Err(ChainError::Opening { .. })));
    let mut bad = proof;
    bad.initial.as_mut().unwrap()[5] -= Fp::ONE;
    assert!(matches!(check(&cs, &data[..3], &bad), Err(ChainError::Opening { .. })));
}

#[test]
fn broken_links_are_rejected() {
    let cs = setup();
    let (w0, data) = examples(&cs, 3, 3);
    let (honest, _) = prove(&cs, &w0, &data, Reveal::default(), 3);
    let eta = cs.step.eta;
    let sgd = |w: &[Fp], ex: &Example| cs.step.eval(w, &ex.x, &ex.target).unwrap().params_next;
    let mut cases: Vec<(&str, Vec<Vec<Fp>>)> = Vec::new();

    let mut perturbed = honest.clone();
    perturbed[2][7] += Fp::ONE;
    cases.push(("perturbed W_2", perturbed));

    let mut wrong_grad = honest.clone();
    wrong_grad[2][0] -= eta; // W_1 - eta (g_1 + e_0)
    wrong_grad[3] = sgd(&wrong_grad[2], &data[2]);
    cases.push(("wrong gradient, rest consistent", wrong_grad));

    let mut skipped = honest.clone();
    skipped[2] = skipped[1].clone();
    skipped[3] = sgd(&skipped[2], &data[2]);
    cases.push(("skipped update", skipped));

    let mut restart = honest.clone();
    restart[2] = sample(&mut SplitMix64::new(99), cs.n_params());
    restart[3] = sgd(&restart[2], &data[2]);
    cases.push(("unlinked re-commit of W_2", restart));

    for (name, params) in &cases {
        let proof = prove_claimed_chain(&cs, params, &data, Reveal::default(), &mut Transcript::new(b"chain"), &mut XofRng::from_seed([4; 32])).unwrap();
        let got = check(&cs, &data, &proof);
        assert!(matches!(got, Err(ChainError::Step { step: 1, .. })), "{name}: {got:?}");
    }
    // The same prover on the honest sequence is accepted.
    let proof = prove_claimed_chain(&cs, &honest, &data, Reveal::default(), &mut Transcript::new(b"chain"), &mut XofRng::from_seed([4; 32])).unwrap();
    check(&cs, &data, &proof).unwrap();
}

#[test]
fn reordered_steps_and_substituted_commitments_are_rejected() {
    let cs = setup();
    let (w0, data) = examples(&cs, 3, 5);
    let (_, proof) = prove(&cs, &w0, &data, Reveal::default(), 5);
    check(&cs, &data, &proof).unwrap();

    let mut swapped = proof.clone();
    swapped.steps.swap(0, 1);
    swapped.losses.swap(0, 1);
    assert!(check(&cs, &data, &swapped).is_err());
    let mut reordered = data.clone();
    reordered.swap(1, 2);
    assert!(check(&cs, &reordered, &proof).is_err());
    let mut swapped_openings = proof.clone();
    swapped_openings.openings.swap(1, 2);
    assert!(check(&cs, &data, &swapped_openings).is_err());

    let (w0_other, _) = examples(&cs, 3, 6);
    let (_, other) = prove(&cs, &w0_other, &data, Reveal::default(), 6);
    let mut substituted = proof.clone();
    substituted.commitments[2] = other.commitments[2];
    assert!(check(&cs, &data, &substituted).is_err());
    let mut substituted = proof.clone();
    substituted.commitments[2] = other.commitments[2];
    substituted.openings[2] = other.openings[2].clone();
    assert!(check(&cs, &data, &substituted).is_err());
    let mut substituted = proof;
    substituted.aux_commitments[1] = other.aux_commitments[1];
    assert!(check(&cs, &data, &substituted).is_err());
}

#[test]
fn tampered_masks_and_messages_are_rejected() {
    let cs = setup();
    let (w0, data) = examples(&cs, 3, 7);
    let (_, proof) = prove(&cs, &w0, &data, Reveal::default(), 7);
    check(&cs, &data, &proof).unwrap();
    let one = Ext5::ONE;
    type Tamper = Box<dyn Fn(&mut ChainProof)>;
    let tampers: Vec<(&str, Tamper)> = vec![
        ("H'", Box::new(move |p| p.steps[1].levels[0].h += one)),
        ("level round", Box::new(move |p| p.steps[1].levels[0].sumcheck.rounds[0][0] += one)),
        ("last level round", Box::new(move |p| *p.steps[1].levels.last_mut().unwrap().sumcheck.rounds.last_mut().unwrap().last_mut().unwrap() += one)),
        ("mask sum", Box::new(move |p| p.steps[1].levels[0].sumcheck.mask_sum += one)),
        ("mask eval", Box::new(move |p| p.steps[1].levels[0].sumcheck.mask_evals[2] += one)),
        ("A'(rho)", Box::new(move |p| p.steps[1].levels[0].a += one)),
        ("B'(rho)", Box::new(move |p| p.steps[2].levels[1].b += one)),
        ("input round", Box::new(move |p| p.steps[0].inputs.rounds[3][1] += one)),
        ("input mask sum", Box::new(move |p| p.steps[0].inputs.mask_sum += one)),
        ("input mask eval", Box::new(move |p| p.steps[0].inputs.mask_evals[0] += one)),
        ("table value W_t", Box::new(move |p| p.steps[0].table_values[0] += one)),
        ("table value aux", Box::new(move |p| p.steps[2].table_values[2] += one)),
        ("loss", Box::new(|p| p.losses[1] += Fp::ONE)),
    ];
    for (name, tamper) in &tampers {
        let mut bad = proof.clone();
        tamper(&mut bad);
        assert!(check(&cs, &data, &bad).is_err(), "{name} accepted");
    }
}

#[test]
fn fresh_masks_change_every_message_of_the_same_witness() {
    let cs = setup();
    let (w0, data) = examples(&cs, 3, 8);
    let (pa, a) = prove(&cs, &w0, &data, Reveal::default(), 10);
    let (pb, b) = prove(&cs, &w0, &data, Reveal::default(), 11);
    assert_eq!(pa, pb);
    assert_eq!(a.losses, b.losses);
    assert_eq!(prove(&cs, &w0, &data, Reveal::default(), 10).1, a, "the prover is deterministic in its coins");
    for (sa, sb) in a.steps.iter().zip(&b.steps) {
        for (la, lb) in sa.levels.iter().zip(&sb.levels) {
            assert!(la.h != lb.h && la.a != lb.a && la.b != lb.b);
            assert_ne!(la.sumcheck.mask_sum, lb.sumcheck.mask_sum);
            for (ra, rb) in la.sumcheck.rounds.iter().zip(&lb.sumcheck.rounds) {
                assert!(ra.iter().zip(rb).all(|(x, y)| x != y));
            }
        }
        for (ra, rb) in sa.inputs.rounds.iter().zip(&sb.inputs.rounds) {
            assert!(ra.iter().zip(rb).all(|(x, y)| x != y));
        }
        assert!(sa.table_values.iter().zip(&sb.table_values).all(|(x, y)| x != y));
    }
    assert!(a.commitments.iter().zip(&b.commitments).all(|(x, y)| x != y));
}

fn lerp_tables(tables: &[Vec<Ext5>], r: Ext5) -> Vec<Vec<Ext5>> {
    tables.iter().map(|f| f.chunks_exact(2).map(|p| p[0] + r * (p[1] - p[0])).collect()).collect()
}

/// `F_i(X) = sum_{x > i} prod_f f(r_<i, X, x)` at `X = 0..4`.
fn partial_sums(tables: &[Vec<Ext5>], point: &[Ext5], i: usize) -> [Ext5; 4] {
    let mut cur = tables.to_vec();
    for r in &point[..i] {
        cur = lerp_tables(&cur, *r);
    }
    core::array::from_fn(|x| {
        let line = lerp_tables(&cur, Ext5::from_u64(x as u64));
        (0..line[0].len()).map(|m| line.iter().map(|f| f[m]).product::<Ext5>()).sum()
    })
}

/// The Libra simulation property, exactly: for two witnesses with the same sum, the mask map
/// `G -> G + D` (with `D` solved from the witnesses) is a bijection that makes the transcripts
/// identical except the last mask value, which absorbs `(F_1(r) - F_2(r)) / rho`. So the masked
/// transcript depends on the witness only through its sum and its value at the final point.
#[test]
fn masked_sumcheck_transcript_depends_only_on_sum_and_final_value() {
    let mut rng = SplitMix64::new(21);
    let m = 4;
    let rand_tables = |rng: &mut SplitMix64| -> Vec<Vec<Ext5>> { (0..3).map(|_| (0..1 << m).map(|_| rng.ext5()).collect()).collect() };
    let total = |t: &[Vec<Ext5>]| -> Ext5 { (0..1 << m).map(|x| t.iter().map(|f| f[x]).product::<Ext5>()).sum() };
    let f1 = rand_tables(&mut rng);
    let mut f2 = rand_tables(&mut rng);
    let fix = (total(&f1) - total(&f2)) * (f2[0][0] * f2[1][0]).inverse();
    f2[2][0] += fix;
    assert_eq!(total(&f1), total(&f2));
    assert_ne!(f1, f2);

    let masks1: Vec<RoundMask> = (0..m).map(|_| RoundMask([(); 4].map(|_| rng.ext5()))).collect();
    let (p1, point, fin1) = prove_product_masked(&mut Transcript::new(b"libra"), f1.clone(), &masks1);
    let mut t = Transcript::new(b"libra");
    t.absorb_ext(b"sumcheck/libra-sum", &[p1.mask_sum]);
    let rho = t.challenge_ext();
    let inv_rho = rho.inverse();
    let two = |k: usize| Ext5::from_base(Fp::TWO.pow(k as u64));

    let mut d: Vec<[Ext5; 4]> = vec![[Ext5::ZERO; 4]; m];
    let mut suf = Ext5::ZERO;
    for i in (0..m).rev() {
        let (a, b) = (partial_sums(&f1, &point, i), partial_sums(&f2, &point, i));
        let s = if i + 1 < m { two(m - 2 - i) * suf } else { Ext5::ZERO };
        d[i] = core::array::from_fn(|x| Ext5::ZERO - ((b[x] - a[x]) * inv_rho + s) * two(m - 1 - i).inverse());
        suf += d[i][0] + d[i][1];
    }
    let masks2: Vec<RoundMask> = masks1
        .iter()
        .zip(&d)
        .map(|(g, di)| RoundMask::from_values(core::array::from_fn(|x| g.eval(Ext5::from_u64(x as u64)) + di[x])))
        .collect();
    let (p2, point2, fin2) = prove_product_masked(&mut Transcript::new(b"libra"), f2.clone(), &masks2);
    let (v1, v2) = (fin1.iter().copied().product::<Ext5>(), fin2.iter().copied().product::<Ext5>());
    assert_ne!(v1, v2, "the witnesses differ at the final point");
    assert_eq!(p1.mask_sum, p2.mask_sum);
    assert_eq!(p1.rounds, p2.rounds);
    assert_eq!(point, point2);
    assert_eq!(p1.mask_evals[..m - 1], p2.mask_evals[..m - 1]);
    assert_eq!(p2.mask_evals[m - 1], p1.mask_evals[m - 1] + (v1 - v2) * inv_rho);
}

/// Rank over `F_p` of `E` elements viewed as vectors in `F_p^5`.
fn fp_rank(vs: &[Ext5]) -> usize {
    let mut rows: Vec<[Fp; 5]> = vs.iter().map(|v| v.0).collect();
    let mut rank = 0;
    for col in 0..5 {
        let Some(piv) = (rank..rows.len()).find(|&r| rows[r][col] != Fp::ZERO) else { continue };
        rows.swap(rank, piv);
        let inv = rows[rank][col].inverse();
        for r in 0..rows.len() {
            if r != rank && rows[r][col] != Fp::ZERO {
                let f = rows[r][col] * inv;
                for c in 0..5 {
                    let sub = f * rows[rank][c];
                    rows[r][c] -= sub;
                }
            }
        }
        rank += 1;
    }
    rank
}

/// The dummy masking of `A'(rho)` and `B'(rho)` needs the `eq(rho, j)` weights of the five
/// `(0, a_k, b_k)` entries of each layer to span `E` over `F_p`, and the five `(xi^k, s_k, 1)`
/// weights to be a basis. Checked on the real layer shapes at random points.
#[test]
fn layer_dummies_span_the_extension() {
    let cs = setup();
    let mut rng = SplitMix64::new(31);
    let xi = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    assert_eq!(fp_rank(&(0..5).map(|k| xi.pow(k)).collect::<Vec<_>>()), 5);
    assert!(!cs.shape.levels.is_empty());
    for &(_, n_bil) in &cs.shape.levels {
        let vars = (n_bil + 10).next_power_of_two().trailing_zeros() as usize;
        for _ in 0..4 {
            let rho: Vec<Ext5> = (0..vars).map(|_| rng.ext5()).collect();
            let s: Vec<Ext5> = (0..5).map(|k| eq_at_index(&rho, n_bil + k)).collect();
            let ab: Vec<Ext5> = (0..5).map(|k| eq_at_index(&rho, n_bil + 5 + k)).collect();
            assert_eq!(fp_rank(&ab), 5);
            assert_eq!(fp_rank(&s), 5);
        }
    }
}

/// The pinned link (`Dsig.Hypergraph.chainLink`, `chainLink_trainingStep`) outputs the step's loss
/// and `W' - W_next`: zero on the honest next parameters, the difference on any other.
#[test]
fn pinned_link_is_the_loss_and_the_update_difference() {
    let cs = setup();
    let mut rng = SplitMix64::new(91);
    let (p, d, o) = (cs.step.n_params, cs.step.n_data, cs.step.n_out);
    let (w, x, t) = (sample(&mut rng, p), sample(&mut rng, d), sample(&mut rng, o));
    let out = cs.step.eval(&w, &x, &t).unwrap();
    let mut want = vec![out.loss];
    want.extend(vec![Fp::ZERO; p]);
    assert_eq!(cs.link.eval(&[&w[..], &out.params_next, &x, &t].concat()).unwrap(), want);
    let mut next = out.params_next.clone();
    next[3] += Fp::ONE;
    want[4] = Fp::ZERO - Fp::ONE;
    assert_eq!(cs.link.eval(&[&w[..], &next, &x, &t].concat()).unwrap(), want);
    // An unseen learning rate compiles dynamically via `dsigc chain-link` and evaluates accurately.
    let block = LoraBonsaiBlock { rows: 8, cols: 128, seed: 77, rank: 1, block: 64, square: true };
    let cs2 = chain_step(&block.hypergraph().unwrap(), block.n_params(), Fp::new(17).inverse()).unwrap();
    let out2 = cs2.step.eval(&w, &x, &t).unwrap();
    let mut want2 = vec![out2.loss];
    want2.extend(vec![Fp::ZERO; p]);
    assert_eq!(cs2.link.eval(&[&w[..], &out2.params_next, &x, &t].concat()).unwrap(), want2);
    // Invalid parameter count is refused.
    assert!(chain_step(&block.hypergraph().unwrap(), 9999, Fp::new(17).inverse()).is_err());
}
