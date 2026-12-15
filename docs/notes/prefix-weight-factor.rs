//! Isolated prefix opening check. All inputs are public deterministic fixtures.
//! See prefix-weight-factor.md. Link the warm dsig_binfield rlib.
use dsig_binfield::{
    ext::{dot, fold_pair_slice, mul_add_slice, pair_dot_diff},
    pcs::{powers_alpha, WordClaim},
    pcs_prefix::{
        commit_prefix, commit_prefix_hiding, open_prefix_hiding, open_prefix_with_words,
        verify_prefix_with_words, PrefixBinPcs,
    },
    poly::{mle_eval_bits, mobius_gf64, StreamingEq, WordBitMap},
    BinExt as E, BinPcsParams, BinTarget, BinTranscript, GF2_64,
};
use std::time::Instant;
type Row = Vec<E>;
const Z: E = E::ZERO;
const I: E = E::ONE;

// Same bit map and 8-column dispatch as PhiLut.
struct Map([WordBitMap; 5]);
impl Map {
    fn new(basis: &[E; 320]) -> Self {
        Self(std::array::from_fn(|j| {
            WordBitMap::new(basis[64 * j..64 * j + 64].try_into().unwrap())
        }))
    }
    fn add(&self, x: &[E], out: &mut [E]) {
        assert_eq!(x.len(), out.len());
        assert_eq!(x.len() % 8, 0);
        for (src, dst) in x.chunks_exact(8).zip(out.chunks_exact_mut(8)) {
            for l in 0..5 {
                let w = std::array::from_fn(|i| src[i].0[l].0);
                for (a, b) in dst.iter_mut().zip(self.0[l].eval8(&w)) {
                    *a ^= b;
                }
            }
        }
    }
    // Update the images of the 320 binary basis vectors in place.
    fn step(&mut self, basis: &mut [E; 320], z: E, r: E) {
        let mut zs = [Z; 320];
        let mut seed = z;
        for limb in zs.chunks_exact_mut(64) {
            let mut v = seed;
            for x in limb {
                *x = v;
                v = v.mul_x();
            }
            seed = seed.mul_y();
        }
        for w in basis.iter_mut() {
            *w *= I ^ r;
        }
        self.add(&zs, basis);
        *self = Map::new(basis);
    }
}
fn eq(z: &[E], u: usize) -> E {
    z.iter()
        .enumerate()
        .fold(I, |v, (j, &a)| v * if u >> j & 1 == 1 { a } else { I ^ a })
}
struct Query {
    row: Vec<E>,
    col: StreamingEq,
    coef: E,
}
impl Query {
    fn fill(&self, k: usize, u: usize, out: &mut [E]) {
        let s = self.coef * eq(&self.row[k..], u);
        let lo = self.col.lo_table();
        for (b, dst) in out.chunks_exact_mut(lo.len()).enumerate() {
            mul_add_slice(s * self.col.block_scale(b), lo, dst);
        }
    }
}
struct Setup {
    rows: usize,
    cols: usize,
    qs: Vec<Query>,
    basis: [E; 320],
    words: Vec<(usize, E)>,
    scale: E,
}
impl Setup {
    fn new(f: usize, m: usize, z: &[Vec<E>], eta: E, alpha: E, words: Vec<(usize, E)>) -> Self {
        let mut scale = I;
        let qs = z
            .iter()
            .map(|p| {
                let q = Query {
                    row: p[6 + m..].to_vec(),
                    col: StreamingEq::new_monomial(&p[6..6 + m]),
                    coef: scale,
                };
                scale *= eta;
                q
            })
            .collect();
        Self {
            rows: 1 << f,
            cols: 1 << m,
            qs,
            basis: powers_alpha(alpha),
            words,
            scale,
        }
    }
    // Reweight the terms before taking the column Möbius transpose.
    fn corrections(&self, u: usize, r: &[E], w: &mut [E]) {
        let terms: Vec<_> = self
            .words
            .iter()
            .filter_map(|&(i, v)| {
                let row = i / self.cols;
                (row >> r.len() == u).then(|| (i % self.cols, v * eq(r, row)))
            })
            .collect();
        if terms.is_empty() {
            return;
        }
        let (mask, vals) = WordClaim { terms, value: Z }.dual_components(self.scale);
        let mut i = 0usize;
        for v in vals {
            w[i] ^= v;
            i = i.wrapping_sub(mask) & mask;
        }
    }
    fn leaf(&self, u: usize, phi: &Map) -> Row {
        let mut x = vec![Z; self.cols];
        let mut w = vec![Z; self.cols];
        for q in &self.qs {
            q.fill(0, u, &mut x);
        }
        phi.add(&x, &mut w);
        self.corrections(u, &[], &mut w);
        w
    }
    fn deferred(&self, u: usize, r: &[E], maps: &[([E; 320], Map)]) -> Row {
        let mut x = vec![Z; self.cols];
        let mut w = vec![Z; self.cols];
        for (q, (_, map)) in self.qs.iter().zip(maps) {
            x.fill(Z);
            q.fill(r.len(), u, &mut x);
            map.add(&x, &mut w);
        }
        self.corrections(u, r, &mut w);
        w
    }
}
#[derive(Debug, PartialEq)]
struct Outcome {
    msgs: Vec<[E; 2]>,
    coins: Vec<E>,
    p: Row,
    w: Row,
}
#[derive(Default)]
struct Size {
    peak_rows: usize,
    leaf: usize,
    late: usize,
}
fn folded(a: &[E], b: &[E], r: E) -> Row {
    let mut c = vec![Z; a.len()];
    fold_pair_slice(a, b, r, &mut c);
    c
}
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Dense,
    Late,
    Drop,
}
fn run(
    set: &Setup,
    mut data: Vec<Option<Row>>,
    mode: Mode,
    mut transcript: BinTranscript,
) -> (Outcome, Size) {
    let mut r = Vec::new();
    let mut msgs = Vec::new();
    let mut size = Size::default();
    let phi = Map::new(&set.basis);
    let mut maps = Vec::new();
    let mut compiled = 0;
    let mut wt: Vec<Option<Row>> = (0..set.rows)
        .map(|u| {
            if mode == Mode::Dense || data[u].is_some() {
                size.leaf += 1;
                Some(set.leaf(u, &phi))
            } else {
                None
            }
        })
        .collect();
    let zero = vec![Z; set.cols];
    while wt.len() > 1 {
        let pairs = wt.len() / 2;
        // Fill both children of every pair with a live child before the draw.
        let mut msg = [Z; 2];
        for j in 0..pairs {
            let i = 2 * j;
            if data[i].is_none() && data[i + 1].is_none() {
                continue;
            }
            for u in i..i + 2 {
                if wt[u].is_none() {
                    wt[u] = Some(if mode == Mode::Drop {
                        zero.clone()
                    } else if r.is_empty() {
                        size.leaf += 1;
                        set.leaf(u, &phi)
                    } else {
                        if maps.is_empty() {
                            maps = set
                                .qs
                                .iter()
                                .map(|_| (set.basis, Map::new(&set.basis)))
                                .collect();
                        }
                        for k in compiled..r.len() {
                            for (q, (basis, map)) in set.qs.iter().zip(&mut maps) {
                                map.step(basis, q.row[k], r[k]);
                            }
                        }
                        compiled = r.len();
                        size.late += 1;
                        set.deferred(u, &r, &maps)
                    });
                }
            }
            let [c0, c2] = pair_dot_diff(
                data[i].as_ref().unwrap_or(&zero),
                data[i + 1].as_ref().unwrap_or(&zero),
                wt[i].as_ref().unwrap(),
                wt[i + 1].as_ref().unwrap(),
            );
            msg[0] ^= c0;
            msg[1] ^= c2;
        }
        transcript.absorb_ext(b"binpcs/sumcheck", &msg);
        let b = transcript.challenge_ext();
        r.push(b);
        msgs.push(msg);
        let mut next_data = Vec::new();
        let mut next_wt = Vec::new();
        for j in 0..pairs {
            let i = 2 * j;
            let live = data[i].is_some() || data[i + 1].is_some();
            next_data.push(live.then(|| {
                folded(
                    data[i].as_ref().unwrap_or(&zero),
                    data[i + 1].as_ref().unwrap_or(&zero),
                    b,
                )
            }));
            next_wt.push(
                (live || mode == Mode::Dense)
                    .then(|| folded(wt[i].as_ref().unwrap(), wt[i + 1].as_ref().unwrap(), b)),
            );
        }
        size.peak_rows = size
            .peak_rows
            .max(wt.iter().chain(&next_wt).flatten().count());
        wt = next_wt;
        data = next_data;
    }
    (
        Outcome {
            msgs,
            coins: r,
            p: data.pop().unwrap().unwrap(),
            w: wt.pop().unwrap().unwrap(),
        },
        size,
    )
}
fn rng() -> BinTranscript {
    BinTranscript::new(b"prefix weight control")
}
fn points(k: usize, n: usize, t: &mut BinTranscript) -> Vec<Row> {
    (0..k)
        .map(|_| (0..n).map(|_| t.challenge_ext()).collect())
        .collect()
}
fn same(a: &Outcome, b: &Outcome) {
    assert_eq!(a.msgs, b.msgs);
    assert_eq!(a.coins, b.coins);
    assert!(a.p == b.p);
    assert!(a.w == b.w);
    assert_eq!(dot(&a.p, &a.w), dot(&b.p, &b.w));
}
fn proof_control(live: usize, target: BinTarget, hiding: bool, bits: usize) {
    let plan = if hiding {
        PrefixBinPcs::new_hiding(
            if bits == 22 {
                BinPcsParams::new(bits, 3, 6, target).unwrap()
            } else {
                BinPcsParams::for_target(bits, target).unwrap()
            },
            live,
            16,
        )
        .unwrap()
    } else {
        PrefixBinPcs::for_target(bits, live, target).unwrap()
    };
    let m = plan.row_word_vars();
    let f = bits - 6 - m;
    let rw = plan.row_words();
    let mut gen = rng();
    let raw: Vec<u64> = (0..live * rw).map(|_| gen.draw_word()).collect();
    let mut draws = Vec::new();
    let (cm, state) = if hiding {
        commit_prefix_hiding(&plan, &raw, || {
            let x = gen.draw_word();
            draws.push(x);
            x
        })
        .unwrap()
    } else {
        commit_prefix(&plan, &raw).unwrap()
    };
    let mut input = raw.chunks_exact(rw);
    let mut draws = draws.into_iter();
    let mut full = vec![0; 1 << (bits - 6)];
    let mut p = vec![None; plan.total_rows()];
    for &u in plan.active_rows() {
        let row = &mut full[u * rw..(u + 1) * rw];
        let n = if plan.uniform_row_indices().contains(&u) {
            rw
        } else {
            row.copy_from_slice(input.next().unwrap());
            if hiding {
                1 << plan.pad_bits()
            } else {
                0
            }
        };
        for v in &mut row[..n] {
            *v = draws.next().unwrap();
        }
        let mut c: Vec<_> = row.iter().copied().map(GF2_64).collect();
        mobius_gf64(&mut c);
        p[u] = Some(c.into_iter().map(E::from_gf64).collect());
    }
    assert!(draws.next().is_none() && input.next().is_none());
    let z = points(if hiding { 1 } else { 3 }, bits, &mut gen);
    let claims = z
        .iter()
        .map(|zi| (zi.clone(), mle_eval_bits(&full, zi)))
        .collect::<Vec<_>>();
    let terms: Vec<_> = [1, 1, 3, rw * 2 + 6, (1 << (bits - 6)) - 1]
        .map(|i| (i, gen.challenge_ext()))
        .to_vec();
    let wc = WordClaim {
        value: terms
            .iter()
            .fold(Z, |a, &(i, w)| a ^ w.mul_gf64(GF2_64(full[i]))),
        terms,
    };
    let words = (!hiding).then_some(&wc);
    let (mut proof, coins) = if hiding {
        open_prefix_hiding(&state, &claims, None, &mut rng()).unwrap()
    } else {
        open_prefix_with_words(&state, &claims, words, &mut rng()).unwrap()
    };
    verify_prefix_with_words(&plan, &cm, &claims, words, &proof, &mut rng()).unwrap();
    // Rebuild the deployed transcript prefix through ring switching.
    let mut t = rng();
    t.absorb_words(b"prfpcs/plan", &plan.descriptor_words());
    t.absorb_count(b"prfpcs/num_claims", claims.len());
    for (zi, y) in &claims {
        t.absorb_ext(b"prfpcs/point", zi);
        t.absorb_ext(b"prfpcs/value", &[*y]);
    }
    if let Some(wc) = words {
        let mut terms = Vec::new();
        for &(i, w) in &wc.terms {
            terms.push(i as u64);
            terms.extend(w.0.map(|a| a.0));
        }
        t.absorb_count(b"prfpcs/word_claim", wc.terms.len());
        t.absorb_words(b"prfpcs/word_terms", &terms);
        t.absorb_ext(b"prfpcs/word_value", &[wc.value]);
    }
    t.absorb_digest(b"prfpcs/root0", &cm.root);
    for lanes in &proof.lane_evals {
        t.absorb_ext(b"prfpcs/lanes", lanes);
    }
    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    assert_eq!(eta, coins.eta);
    assert_eq!(alpha, coins.ring_alpha);
    let setup = Setup::new(
        f,
        m,
        &z,
        eta,
        alpha,
        words.map_or_else(Vec::new, |w| w.terms.clone()),
    );
    let (reference, _) = run(&setup, p.clone(), Mode::Dense, t.clone());
    let (actual, counts) = run(&setup, p.clone(), Mode::Late, t.clone());
    if bits == 22 {
        assert!(counts.late > 0);
    }
    same(&reference, &actual);
    assert_eq!(actual.msgs, proof.stage0_sumcheck);
    assert_eq!(actual.coins, coins.r_row);
    let (wrong, _) = run(&setup, p, Mode::Drop, t);
    assert_ne!(wrong.msgs, proof.stage0_sumcheck);
    proof.stage0_sumcheck = wrong.msgs;
    assert!(verify_prefix_with_words(&plan, &cm, &claims, words, &proof, &mut rng()).is_err());
    println!("verified {target:?} hiding={hiding}: {live} data in {} rows, {rw} columns, {f} exact rounds; dropped weights refused",plan.total_rows());
}
fn measure(m: usize, live: usize, spacing: usize, k: usize, reps: usize) {
    assert!((1..=64).contains(&live));
    let mut t = rng();
    let rw = 1 << m;
    let z = points(k, m + 12, &mut t);
    let words = [0, 7, 9 * rw + 3, 61 * rw + 5]
        .map(|i| (i, t.challenge_ext()))
        .to_vec();
    let set = Setup::new(6, m, &z, t.challenge_ext(), t.challenge_ext(), words);
    let mut p = vec![None; 64];
    for i in 0..live {
        p[i * spacing] = Some((0..rw).map(|_| E::from_gf64(t.challenge_gf64())).collect());
    }
    if reps == 0 {
        let mode = match std::env::args().nth(2).as_deref() {
            Some("late") => Mode::Late,
            Some("dense") => Mode::Dense,
            _ => panic!("--rss dense|late LIVE"),
        };
        let start = Instant::now();
        let (o, s) = run(&set, p, mode, t);
        println!(
            "live={live}, stage_us={}, rows_B={}, final={:?}",
            start.elapsed().as_micros(),
            s.peak_rows * rw * 40,
            dot(&o.p, &o.w)
        );
        return;
    }
    let mut times = [vec![], vec![]];
    let mut sizes = [Size::default(), Size::default()];
    for pass in 0..=reps {
        let mut first = None;
        for j in [pass % 2, 1 - pass % 2] {
            let input = p.clone();
            let start = Instant::now();
            let (o, size) = run(&set, input, [Mode::Dense, Mode::Late][j], t.clone());
            if pass > 0 {
                times[j].push(start.elapsed().as_micros());
            }
            sizes[j] = size;
            if let Some(ref a) = first {
                same(a, &o);
            } else {
                first = Some(o);
            }
        }
    }
    let [d, l] = times.map(|mut v| {
        v.sort_unstable();
        v[reps / 2]
    });
    println!(
        "{rw} {live} {spacing} {k} {d} {l} {:.2} {} {} {} {}",
        d as f64 / l as f64,
        sizes[1].leaf,
        sizes[1].late,
        sizes[0].peak_rows * rw * 40,
        sizes[1].peak_rows * rw * 40
    );
}
// Cross-check by expanding the 2^k terms for edge choices of both sets
// of coordinates. This deliberately includes zero and one folds.
fn check_step() {
    let mut t = rng();
    let mut basis = powers_alpha(t.challenge_ext());
    let phi = Map::new(&basis);
    let mut map = Map::new(&basis);
    let mut v = vec![];
    let mut r = vec![];
    for (x, y) in [
        (I, Z),
        (Z, I),
        (I, I),
        (t.challenge_ext(), t.challenge_ext()),
        (Z, Z),
    ] {
        map.step(&mut basis, x, y);
        v.push(x);
        r.push(y);
        let a = t.challenge_ext();
        let mut got = [Z; 8];
        map.add(&[a; 8], &mut got);
        let mut exact = Z;
        for u in 0..1 << v.len() {
            let mut piece = [Z; 8];
            phi.add(&[a * eq(&v, u); 8], &mut piece);
            exact ^= eq(&r, u) * piece[0];
        }
        assert_eq!(got, [exact; 8]);
    }
}
fn main() {
    if std::env::args().nth(1).as_deref() == Some("--rss") {
        measure(
            16,
            std::env::args().nth(3).unwrap().parse().unwrap(),
            1,
            2,
            0,
        );
        return;
    }
    check_step();
    if std::env::args().nth(1).as_deref() == Some("--sweep") {
        println!("cols live spacing claims dense_us late_us ratio leaves deferred_rows dense_weight_B late_weight_B");
        for m in [9, 13] {
            for k in [8, 32, 64] {
                for (live, spacing) in [(1, 1), (8, 8)] {
                    measure(m, live, spacing, k, 3);
                }
            }
        }
        return;
    }
    proof_control(10, BinTarget::Classical128, true, 20);
    proof_control(1, BinTarget::Classical128, true, 22);
    for live in [1, 7] {
        proof_control(live, BinTarget::Qrom128, false, 20);
    }
    println!("cols live spacing claims dense_us late_us ratio leaves deferred_rows dense_weight_B late_weight_B");
    for m in [9, 13] {
        for (l, s) in [(1, 1), (8, 1), (8, 8), (36, 1), (45, 1), (64, 1)] {
            measure(m, l, s, 2, 3);
        }
    }
    for k in [1, 4, 8] {
        measure(13, 1, 1, k, 3);
    }
}
