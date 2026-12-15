//! Loaded by market-sparse.py in a private copy of the prefix PCS.
use super::*;
use crate::poly::mle_eval_bits;
use std::{cell::Cell, time::Instant};
thread_local! {
    pub(super) static POSITION_US: Cell<u128> = const {Cell::new(0)};
    pub(super) static RANK_US: Cell<u128> = const {Cell::new(0)};
    static SPARSE: Cell<bool> = const {Cell::new(false)};
    pub(super) static STAGE_US: Cell<u128> = const {Cell::new(0)};
    pub(super) static LATE_ROWS: Cell<usize> = const {Cell::new(0)};
}
pub(super) fn late() -> bool {
    SPARSE.get()
}

type E = BinExt;
struct Recipe {
    point: Vec<E>,
    col: StreamingEq,
    eta: E,
    basis: [E; 320],
    map: PhiLut,
}
impl Recipe {
    fn step(&mut self, k: usize, r: E) {
        // T_{k+1}(u) = (1+r) T_k(u) + T_k(z_k u).
        let mut seed = self.point[k];
        let mut next = [E::ZERO; 320];
        for block in next.chunks_exact_mut(64) {
            let mut v = seed;
            for x in block {
                *x = v;
                v = v.mul_x();
            }
            seed = seed.mul_y();
        }
        for c in &mut self.basis {
            *c *= E::ONE ^ r;
        }
        self.map.apply_xor_slice(&next, &mut self.basis);
        self.map = PhiLut::new(&self.basis);
    }
}
#[derive(Default)]
pub(super) struct Deferred {
    maps: Vec<Recipe>,
    level: usize,
    pub(super) generated: usize,
}
impl Deferred {
    pub(super) fn restore(
        &mut self,
        rows: &mut [Vec<E>],
        r: &[E],
        claims: &[(Vec<E>, E)],
        eta: &[E],
        pows: &[E; 320],
        words: Option<(&WordClaim, E)>,
        m: usize,
    ) {
        let need: Vec<usize> = rows
            .chunks_exact(2)
            .enumerate()
            .filter_map(|(j, w)| match (w[0].is_empty(), w[1].is_empty()) {
                (true, false) => Some(2 * j),
                (false, true) => Some(2 * j + 1),
                _ => None,
            })
            .collect();
        if need.is_empty() {
            return;
        }
        if self.maps.is_empty() {
            self.maps = claims
                .iter()
                .zip(eta)
                .map(|((z, _), &scale)| Recipe {
                    point: z[6 + m..].to_vec(),
                    col: StreamingEq::new_monomial(&z[6..6 + m]),
                    eta: scale,
                    basis: *pows,
                    map: PhiLut::new(pows),
                })
                .collect();
        }
        for k in self.level..r.len() {
            for recipe in &mut self.maps {
                recipe.step(k, r[k]);
            }
        }
        self.level = r.len();
        self.generated += need.len();
        let rw = 1usize << m;
        let materialized = par::map_range(need.len(), 1, |i| {
            let row = need[i];
            let mut result = vec![E::ZERO; rw];
            let mut scratch = vec![E::ZERO; rw];
            for q in &self.maps {
                let scale = q.eta * crate::poly::eq_at_index(&q.point[r.len()..], row);
                let lo = q.col.lo_table();
                scratch.fill(E::ZERO);
                for (b, chunk) in scratch.chunks_exact_mut(lo.len()).enumerate() {
                    mul_add_slice(scale * q.col.block_scale(b), lo, chunk);
                }
                q.map.apply_xor_slice(&scratch, &mut result);
            }
            if let Some((wc, s)) = words {
                let terms: Vec<_> = wc
                    .terms
                    .iter()
                    .filter_map(|&(i, v)| {
                        let u = i >> m;
                        (u >> r.len() == row).then(|| {
                            (
                                i & (rw - 1),
                                v * crate::poly::eq_at_index(r, u & ((1 << r.len()) - 1)),
                            )
                        })
                    })
                    .collect();
                if !terms.is_empty() {
                    WordClaim {
                        terms,
                        value: E::ZERO,
                    }
                    .dual(s)
                    .add_to_block(0, &mut result);
                }
            }
            result
        });
        for (i, w) in need.into_iter().zip(materialized) {
            rows[i] = w;
        }
    }
}

fn process_kib(name: &str) -> usize {
    std::fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|l| {
            l.strip_prefix(name)?
                .split_whitespace()
                .next()?
                .parse()
                .ok()
        })
        .unwrap()
}

pub fn benchmark() {
    let a: Vec<_> = std::env::args().skip(1).collect();
    assert!(
        a.len() == 6,
        "dense|late|check  m  transparent|hiding  data_rows  claims  repetitions"
    );
    let mode = &a[0];
    assert!(matches!(mode.as_str(), "dense" | "late" | "check"));
    let m: usize = a[1].parse().unwrap();
    let hiding = match a[2].as_str() {
        "hiding" => true,
        "transparent" => false,
        _ => panic!("bad layout"),
    };
    let data: usize = a[3].parse().unwrap();
    let count: usize = a[4].parse().unwrap();
    let reps: usize = a[5].parse().unwrap();
    assert!((10..=16).contains(&m) && (1..=64).contains(&count) && (1..=21).contains(&reps));
    let bits = m + 12;
    let params = BinPcsParams::new(bits, 3, 6, BinTarget::Qrom128).unwrap();
    let plan = if hiding {
        PrefixBinPcs::new_hiding(params, data, 16).unwrap()
    } else {
        PrefixBinPcs::new(params, data).unwrap()
    };
    let rw = plan.row_words();
    assert_eq!(plan.total_rows(), 64);
    let mut g = BinTranscript::new(b"market-prefix: public inputs");
    let points: Vec<_> = (0..count).map(|_| g.challenge_exts(bits)).collect();
    let raw: Vec<u64> = (0..data * rw).map(|_| g.draw_word()).collect();
    // Deterministic public fixture, including every uniform pad and mask row.
    let mut masks = BinTranscript::new(b"market-prefix: public mask control");
    let mut rewind = masks.clone();
    let start = Instant::now();
    let (cm, state) = if hiding {
        commit_prefix_hiding(&plan, &raw, || masks.draw_word()).unwrap()
    } else {
        commit_prefix(&plan, &raw).unwrap()
    };
    let commit_us = start.elapsed().as_micros();
    let start = Instant::now();
    // Construct claims row by row so the benchmark baseline never needs
    // the padded full word table on the buyer side.
    let mut claims: Vec<_> = points.into_iter().map(|z| (z, E::ZERO)).collect();
    let mut source = raw.chunks_exact(rw);
    let mut mask = 0u64;
    for &u in plan.active_rows() {
        mask |= 1 << u;
        let mut row = vec![0; rw];
        let draw = if plan.uniform_row_indices().contains(&u) {
            rw
        } else {
            row.copy_from_slice(source.next().unwrap());
            if hiding { 1 << plan.pad_bits() } else { 0 }
        };
        for v in &mut row[..draw] {
            *v = rewind.draw_word();
        }
        for (z, y) in &mut claims {
            *y ^= crate::poly::eq_at_index(&z[m + 6..], u) * mle_eval_bits(&row, &z[..m + 6]);
        }
    }
    assert_eq!(rewind.challenge_ext(), masks.challenge_ext());
    assert!(source.next().is_none());
    // Transparent control includes a duplicate and an address in the last row.
    let words = (!hiding).then(|| {
        let terms: Vec<_> = [1, 1, 3, 2 * rw + 8, 39 * rw + 11, 63 * rw + 43]
            .map(|idx| (idx, g.challenge_ext()))
            .to_vec();
        let value = terms.iter().fold(E::ZERO, |acc, &(i, w)| {
            acc ^ w.mul_gf64(GF2_64(*raw.get(i).unwrap_or(&0)))
        });
        WordClaim { terms, value }
    });
    drop(raw);
    let inputs_us = start.elapsed().as_micros();
    let rss = process_kib("VmRSS:");
    let hwm = process_kib("VmHWM:");
    let open = |late| {
        SPARSE.set(late);
        let mut t = BinTranscript::new(b"market-prefix: full opening");
        let start = Instant::now();
        let (proof, coins) = if hiding {
            open_prefix_hiding(&state, &claims, None, &mut t).unwrap()
        } else {
            open_prefix_with_words(&state, &claims, words.as_ref(), &mut t).unwrap()
        };
        let opening = start.elapsed().as_micros();
        let next = t.challenge_ext();
        let start = Instant::now();
        let mut v = BinTranscript::new(b"market-prefix: full opening");
        verify_prefix_with_words(&plan, &cm, &claims, words.as_ref(), &proof, &mut v).unwrap();
        let verify = start.elapsed().as_micros();
        assert_eq!(next, v.challenge_ext());
        (
            (proof, coins, next),
            [
                STAGE_US.get(),
                opening,
                verify,
                POSITION_US.get(),
                RANK_US.get(),
            ],
            LATE_ROWS.get(),
        )
    };
    if mode == "check" {
        let (a, _, _) = open(false);
        let (b, _, late) = open(true);
        assert!(a == b, "proof, opening coins or continuation differ");
        println!(
            "matched m={m} mask={mask:016x} claims={count} bytes={} deferred={late}",
            a.0.byte_len()
        );
        return;
    }
    let mut timings: [Vec<u128>; 5] = Default::default();
    let mut proof_bytes = 0;
    let mut late_rows = 0;
    for _ in 0..reps {
        let ((proof, _, _), times, late) = open(mode == "late");
        for (v, x) in timings.iter_mut().zip(times) {
            v.push(x);
        }
        proof_bytes = proof.byte_len();
        late_rows = late;
    }
    let [stage, opening, verify, position, rank] = timings.map(|mut v| {
        v.sort_unstable();
        v[reps / 2]
    });
    let peak = process_kib("VmHWM:");
    let active = mask.count_ones();
    let layout = &a[2];
    println!(
        "{mode} {m} {layout} {data} {active} {mask:016x} {count} {commit_us} {inputs_us} {stage} {opening} {verify} {rss} {hwm} {peak} {proof_bytes} {late_rows} {position} {rank}"
    );
}
