// Include this probe at the end of verifier/setup.rs in a private scratch
// copy of dsig-lattice-pcs. See paired-matrix-factor.md for the commands.
use crate::{
    commit::commit_bits_packed,
    prover::prove_open,
    ring71::{SecurityTier, dot71_acc},
    verifier::{verify_open, verify_open_deferred},
};
use dsig_field::{rng::SplitMix64, transcript::Transcript};
use std::{hint::black_box, time::Instant};
type R = Ring71Ntt;
type C = Ring71Coeff;
type Matrix<'a> = &'a [Vec<R>];

struct Term<'a> {
    m: Matrix<'a>,
    w: &'a [R],
    v: Vec<R>,
}

// In the first stored term (last commitment) w is empty. Check every final A row independently.
fn pull<'a>(proof: &'a PendingSetup<'_>) -> Vec<Term<'a>> {
    let p = proof.params;
    let t = &proof.trace;
    let (plan, crs) = p.lab_for(proof.kind);
    let last = plan.rounds.len() - 1;
    let mut z = decode_final(&plan.rounds[last], proof.packed).unwrap();
    let mut out = vec![Term {
        m: &crs.rounds[last].a_mat,
        w: &[],
        v: z.clone(),
    }];
    for i in (0..=last).rev() {
        let rp = &plan.rounds[i];
        let m = &crs.rounds[i];
        if i != last {
            let [wa, wt, wh] = &t.weights[i];
            let mut end = 0;
            for (mat, w, width) in [
                (&m.a_mat, wa, rp.bw),
                (&m.b_t_mat, wt, rp.len_t_digits()),
                (&m.b_h_mat, wh, rp.len_h_digits()),
            ] {
                if width > 0 {
                    assert_eq!(mat.len(), w.len());
                    out.push(Term {
                        m: mat,
                        w,
                        v: z[end..end + width].to_vec(),
                    });
                    end += width;
                }
            }
            assert_eq!(end, z.len());
            z.truncate(rp.bw);
        }
        assert_eq!(z.len(), rp.bw);
        // Transpose the actual fold. c0=1. Discard the original pad.
        let cs = &t.folds[i];
        let tail = par::map_range(rp.n_in - rp.bw, 8, |k| {
            z[k % rp.bw].mul(&cs[1 + k / rp.bw]).reduce().to_ntt()
        });
        z.extend(tail);
    }
    let s = &p.shape;
    let [a, b, bv] = &t.initial;
    let mut end = 0;
    for (mat, w, width) in [
        (&p.a_ntt, a, proof.kind.limb_count() * s.n_col),
        (&p.b_ntt, b, s.len_root_witness()),
        (&p.bv_ntt, bv, s.len_gv()),
    ] {
        out.push(Term {
            m: mat,
            w,
            v: z[end..end + width].to_vec(),
        });
        end += width;
    }
    assert_eq!(end, z.len());
    out
}

// Preserve all job indices. Output[0] is the residual, then each final A row.
fn rows(jobs: &[Vec<Term<'_>>], tile: usize) -> Vec<Vec<C>> {
    let mut result = vec![vec![C::ZERO]; jobs.len()];
    for i in 0..jobs[0].len() {
        let m = jobs[0][i].m;
        let width = jobs[0][i].v.len();
        let count = jobs.len();
        for j in jobs {
            assert!(std::ptr::eq(m, j[i].m));
            assert_eq!(width, j[i].v.len());
        }
        let partial = par::map_range(m.len(), 1, |r| {
            let mut acc = vec![Ring71Acc::ZERO; count];
            for (block, slice) in m[r][..width].chunks(tile).enumerate() {
                let start = block * tile;
                for (a, j) in acc.iter_mut().zip(jobs) {
                    a.add_assign(&dot71_acc(slice, &j[i].v[start..start + slice.len()]));
                }
            }
            acc.into_iter().map(|a| a.reduce()).collect::<Vec<_>>()
        });
        for (k, j) in jobs.iter().enumerate() {
            if i == 0 {
                result[k].extend(partial.iter().map(|v| v[k]));
            } else {
                let reduced: Vec<_> = partial.iter().map(|v| v[k].to_ntt()).collect();
                result[k][0] = result[k][0].add(&dot71(j[i].w, &reduced));
            }
        }
    }
    result
}

fn combined(jobs: &[Vec<Term<'_>>], tile: usize) -> Vec<Vec<C>> {
    if tile == 0 {
        return jobs
            .iter()
            .flat_map(|j| rows(std::slice::from_ref(j), usize::MAX))
            .collect();
    }
    rows(jobs, tile)
}

fn reference<'a>(x: &PendingSetup<'a>) -> PendingSetup<'a> {
    let t = &x.trace;
    PendingSetup {
        params: x.params,
        packed: x.packed,
        kind: x.kind,
        trace: Trace {
            initial: t.initial.clone(),
            weights: t.weights.clone(),
            folds: t.folds.clone(),
            residual: t.residual,
            expected_t: t.expected_t.clone(),
        },
    }
}

fn median(mut t: Vec<u128>) -> u128 {
    t.sort_unstable();
    t[t.len() / 2]
}

// A virtual coordinate x in [lo,hi) denotes c*z[offset + x-lo].
// One scaling per row fragment avoids a normalization for each column.
struct Block {
    lo: usize,
    hi: usize,
    offset: usize,
    c: R,
}
fn segmented(proof: &PendingSetup<'_>) -> (Vec<C>, usize) {
    let p = proof.params;
    let t = &proof.trace;
    let (plan, crs) = p.lab_for(proof.kind);
    let last = plan.rounds.len() - 1;
    let z = decode_final(&plan.rounds[last], proof.packed).unwrap();
    let mut result = vec![C::ZERO];
    result.extend(commit_mat(&crs.rounds[last].a_mat, &z));
    let mut blocks = vec![Block {
        lo: 0,
        hi: z.len(),
        offset: 0,
        c: C::one().to_ntt(),
    }];
    let mut fragments = 0;
    for i in (0..=last).rev() {
        let rp = &plan.rounds[i];
        let mut unfolded = Vec::new();
        for (k, c) in t.folds[i].iter().enumerate() {
            for f in &blocks {
                if f.lo >= rp.bw {
                    break;
                }
                let lo = rp.bw * k + f.lo;
                let hi = (rp.bw * k + f.hi.min(rp.bw)).min(rp.n_in);
                if lo >= hi {
                    break;
                }
                let product = if k == 0 {
                    f.c
                } else {
                    f.c.mul(c).reduce().to_ntt()
                };
                unfolded.push(Block {
                    lo,
                    hi,
                    offset: f.offset,
                    c: product,
                });
            }
        }
        blocks = unfolded;
        let mut start = 0;
        let mut contribute = |m: Matrix<'_>, w: &[R], width: usize| {
            if width == 0 {
                return;
            }
            let end = start + width;
            let parts = blocks
                .iter()
                .filter_map(|f| {
                    let a = start.max(f.lo);
                    let b = end.min(f.hi);
                    if a >= b {
                        return None;
                    }
                    let offset = f.offset + (a - f.lo);
                    Some((a - start..b - start, &z[offset..offset + (b - a)], &f.c))
                })
                .collect::<Vec<_>>();
            assert_eq!(
                parts.iter().map(|(range, _, _)| range.len()).sum::<usize>(),
                width
            );
            fragments += parts.len() * m.len();
            let mv = par::map_range(m.len(), 1, |r| {
                let mut acc = Ring71Acc::ZERO;
                for (range, v, c) in &parts {
                    let product = dot71(&m[r][range.clone()], v);
                    acc.add_assign(&product.to_ntt().mul(c));
                }
                acc.reduce().to_ntt()
            });
            result[0] = result[0].add(&dot71(w, &mv));
            start = end;
        };
        if i == 0 {
            let [a, b, bv] = &t.initial;
            contribute(&p.a_ntt, a, p.shape.n_col * proof.kind.limb_count());
            contribute(&p.b_ntt, b, p.shape.len_root_witness());
            contribute(&p.bv_ntt, bv, p.shape.len_gv());
        } else {
            let [a, b, h] = &t.weights[i - 1];
            let prev = &plan.rounds[i - 1];
            let mat = &crs.rounds[i - 1];
            contribute(&mat.a_mat, a, prev.bw);
            contribute(&mat.b_t_mat, b, prev.len_t_digits());
            contribute(&mat.b_h_mat, h, prev.len_h_digits());
        }
        assert_eq!(start, rp.n_in);
    }
    (result, fragments)
}

pub fn run_probe() {
    for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
        for nv in [14usize, 16, 18, 20] {
            println!("logN={nv}");
            let p = OuterLab71Params::setup_norm1_for_tier(nv, tier, [42; 32]).unwrap();
            let mut rng = SplitMix64::new(500 + nv as u64);
            let fresh = || Transcript::new(b"paired-matrix-factor/v1");
            let mut originals = Vec::new();
            for _ in 0..4 {
                let point: Vec<_> = (0..nv).map(|_| rng.ext5()).collect();
                let words: Vec<_> = (0..p.shape.num_rings()).map(|_| rng.next_u64()).collect();
                let mut secret = [0; 32];
                for b in secret.chunks_exact_mut(8) {
                    b.copy_from_slice(&rng.next_u64().to_le_bytes());
                }
                let st = commit_bits_packed(&p, &words, secret);
                let (v, pf) = prove_open(&p, &st, &point, &mut fresh()).unwrap();
                originals.push((st.root, point, v, pf));
            }
            let all: Vec<_> = originals
                .iter()
                .map(|(root, point, v, pf)| {
                    let mut a = fresh();
                    let mut b = fresh();
                    verify_open(&p, root, point, *v, ColumnKind::Bit, None, pf, &mut a).unwrap();
                    let check = verify_open_deferred(
                        &p,
                        root,
                        point,
                        *v,
                        ColumnKind::Bit,
                        None,
                        pf,
                        &mut b,
                    )
                    .unwrap();
                    assert_eq!(a.challenge_bytes32(), b.challenge_bytes32());
                    reference(&check).decide().unwrap();
                    check
                })
                .collect();
            let warm: Vec<_> = all.iter().map(pull).collect();
            let want: Vec<Vec<C>> = all
                .iter()
                .map(|proof| {
                    let mut r = vec![proof.trace.residual];
                    r.extend_from_slice(&proof.trace.expected_t);
                    r
                })
                .collect();
            assert_eq!(rows(&warm, 32), want);
            println!(
                "{tier:?}: matrix_bytes={} v_payload_per_job={} shapes={:?}",
                all[0].matrix_terms() * size_of::<R>(),
                warm[0].iter().map(|t| t.v.len()).sum::<usize>() * size_of::<R>(),
                warm[0]
                    .iter()
                    .map(|t| (t.m.len(), t.v.len()))
                    .collect::<Vec<_>>()
            );
            // Independent orientation oracle for every paired contribution.
            for (k, j) in warm.iter().enumerate() {
                let mut sum = C::ZERO;
                for t in &j[1..] {
                    let direct = dot71(&project(t.m, t.w, t.v.len()), &t.v);
                    let mv: Vec<_> =
                        t.m.iter()
                            .map(|r| dot71(&r[..t.v.len()], &t.v).to_ntt())
                            .collect();
                    assert_eq!(dot71(t.w, &mv), direct);
                    sum = sum.add(&direct);
                }
                assert_eq!(sum, want[k][0]);
            }
            let a = &warm[0][1];
            let b = &warm[1][1];
            let form = |w: &[R], v: &[R]| dot71(&project(a.m, w, v.len()), v);
            let plus =
                |x: &[R], y: &[R]| x.iter().zip(y).map(|(a, b)| a.add(b)).collect::<Vec<_>>();
            let naive = form(&plus(a.w, b.w), &plus(&a.v, &b.v));
            let diagonal = form(a.w, &a.v).add(&form(b.w, &b.v));
            assert_ne!(naive, diagonal);
            assert_eq!(naive, diagonal.add(&form(a.w, &b.v)).add(&form(b.w, &a.v)));
            println!("independent projections, terminal rows, transcript and cross terms checked");
            for (i, proof) in all.iter().enumerate() {
                let (got, fragments) = segmented(proof);
                assert_eq!(got, want[i]);
                if i == 0 {
                    println!("scaled row fragments = {fragments}");
                }
            }
            let passes = |v: &PendingSetup<'_>| {
                let (got, _) = segmented(v);
                got[0] == v.trace.residual && got[1..] == v.trace.expected_t
            };
            let mut changed = reference(&all[0]);
            changed.trace.residual = changed.trace.residual.add(&C::one());
            assert!(!passes(&changed));
            let mut changed = reference(&all[0]);
            changed.trace.expected_t[0] = changed.trace.expected_t[0].add(&C::one());
            assert!(!passes(&changed));
            let mut changed = reference(&all[0]);
            changed.trace.initial[0][0] = changed.trace.initial[0][0].add(&C::one().to_ntt());
            assert!(!passes(&changed));
            println!(
                "refused changed target, residual and initial weight, {} rounds",
                all[0].trace.folds.len()
            );
            if nv != 20 {
                continue;
            }
            // Compare end-to-end verification including transcript. Consume one
            // distinct proof per job. Warm each path then rotate the execution order.
            let verify = |n: usize, mode: usize| {
                let start = Instant::now();
                for (root, point, v, pf) in &originals[..n] {
                    if mode == 0 {
                        verify_open(&p, root, point, *v, ColumnKind::Bit, None, pf, &mut fresh())
                            .unwrap();
                    } else {
                        let check = verify_open_deferred(
                            &p,
                            root,
                            point,
                            *v,
                            ColumnKind::Bit,
                            None,
                            pf,
                            &mut fresh(),
                        )
                        .unwrap();
                        if mode == 1 {
                            check.decide().unwrap();
                        } else {
                            let (results, _) = segmented(&check);
                            assert_eq!(results[0], check.trace.residual);
                            assert_eq!(results[1..], check.trace.expected_t);
                        }
                    }
                }
                start.elapsed().as_micros()
            };
            for n in [1, 2, 4] {
                let mut timings = [vec![], vec![], vec![]];
                for i in 0..10 {
                    for k in 0..3 {
                        let which = (i + k) % 3;
                        let elapsed = verify(n, which);
                        if i != 0 {
                            timings[which].push(elapsed);
                        }
                    }
                }
                println!(
                    "n={n} us full [direct, split, segmented]={:?}",
                    timings.map(median)
                );
            }
            for n in [2, 4] {
                let samples = 9;
                let mut base = vec![];
                let mut backward = vec![];
                let mut block = vec![];
                let cases = [0, 8, 32, 128, usize::MAX];
                let mut contract = vec![vec![]; cases.len()];
                let mut totals = contract.clone();
                for it in 0..=samples {
                    for phase in 0..cases.len() + 2 {
                        let mode = (it + phase) % (cases.len() + 2);
                        if mode > cases.len() {
                            let start = Instant::now();
                            for (j, proof) in all[..n].iter().enumerate() {
                                assert_eq!(segmented(proof).0, want[j]);
                            }
                            if it != 0 {
                                block.push(start.elapsed().as_micros());
                            }
                            continue;
                        }
                        if mode == cases.len() {
                            let cloned: Vec<_> = all[..n].iter().map(reference).collect();
                            let start = Instant::now();
                            for v in cloned {
                                v.decide().unwrap();
                            }
                            if it != 0 {
                                base.push(start.elapsed().as_micros());
                            }
                            continue;
                        }
                        let start = Instant::now();
                        let jobs = all[..n].iter().map(pull).collect::<Vec<_>>();
                        let split = start.elapsed().as_micros();
                        let k = Instant::now();
                        let got = combined(black_box(&jobs), cases[mode]);
                        let dt = k.elapsed().as_micros();
                        drop(jobs);
                        let total = start.elapsed().as_micros();
                        assert_eq!(got, want[..n]);
                        if it != 0 {
                            backward.push(split);
                            contract[mode].push(dt);
                            totals[mode].push(total);
                        }
                    }
                }
                println!(
                    "n={n} us setup_decide={} segmented={} pull={} contract={:?} total={:?}",
                    median(base),
                    median(block),
                    median(backward),
                    contract.into_iter().map(median).collect::<Vec<_>>(),
                    totals.into_iter().map(median).collect::<Vec<_>>()
                );
            }
        }
    }
}
