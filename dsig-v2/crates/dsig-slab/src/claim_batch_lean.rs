//! The claim batch's tiling weight: the Lean definition compiled to C
//! (`dsig-v2/lean/Dsig/Verifier/ClaimBatchC.lean`, linked by `build.rs`) over a
//! [`crate::lean_arena::Arena`], whose module documentation states what its operations must do.
//!
//! The words are a layout's (`Layout::shape_words`, `ReservedLayout::shape_words`,
//! `Identity::shape_words`). For words the code accepts (`cb_words_ok`),
//! `Dsig.Verifier.ClaimBatchCSound.batchWeight_eq` proves that it computes
//! `ClaimBatchSpec.Shape.batchWeight` of the layout the words decode to, `Σ_i γ^i t_i` with `t_i`
//! claim `i`'s terms (`Layout::terms`) weighed at the committed point, and
//! `batchWeight_eq_weightAt'` that this is `ClaimBatch.weightAt` of the claims' linear claims, the
//! weight `claim_batch_sound` is about. A failed evaluation has no result.
use dsig_binfield::BinExt;

use crate::lean_arena::{Arena, arena_ops};

unsafe extern "C" {
    fn cb_words_ok(cx: u64) -> u64;
    fn cb_claim_weight(cx: u64, t: u64, zb: u64) -> u64;
    fn cb_batch_weight(cx: u64, t: u64, k: u64) -> u64;
}

arena_ops!(cb_mul, cb_add, cb_is_zero, cb_zero, cb_one, cb_coord, cb_eq, cb_word, cb_push, cb_get);

/// The compiled tiling weight of one layout.
pub(crate) struct TilingWeight {
    arena: Arena,
    claim_vars: usize,
    committed_vars: usize,
}

impl TilingWeight {
    /// The evaluator for a layout's words; `None` unless the compiled code accepts them
    /// (`ClaimBatchC.wordsOk`).
    pub(crate) fn new(words: Vec<u64>) -> Option<Self> {
        let (claim_vars, committed_vars) = (*words.get(1)? as usize, *words.get(2)? as usize);
        let mut arena = Arena::for_statement(words);
        arena.reset([]);
        let cx = arena.cx();
        // SAFETY: the compiled code reaches the arena only through the operations above, each
        // given `cx`; `arena` is not otherwise used until the call returns.
        let ok = unsafe { cb_words_ok(cx) };
        (ok == 1 && !arena.failed).then_some(Self { arena, claim_vars, committed_vars })
    }

    /// Lay out `rho`, `gamma` and the claims' points as the compiled code reads them; the number
    /// of claims, `None` when a length is not the layout's.
    fn load(&mut self, rho: &[BinExt], gamma: BinExt, points: &[&[BinExt]]) -> Option<u64> {
        if rho.len() != self.committed_vars || points.iter().any(|z| z.len() != self.claim_vars) {
            return None;
        }
        self.arena.reset(rho.iter().copied().chain([gamma]).chain(points.iter().flat_map(|z| z.iter().copied())));
        Some(points.len() as u64)
    }

    /// `Σ_i γ^i t_i` over the claims at `points` (`ClaimBatchC.batchWeight`), `t_i` claim `i`'s
    /// tiling weight at the committed point `rho`.
    pub(crate) fn batch(&mut self, rho: &[BinExt], gamma: BinExt, points: &[&[BinExt]]) -> Option<BinExt> {
        let k = self.load(rho, gamma, points)?;
        let cx = self.arena.cx();
        // SAFETY: as in `new`.
        let t = unsafe { cb_batch_weight(cx, 0, k) };
        self.arena.result(t)
    }

    /// Each claim's tiling weight `t_i` at `rho` (`ClaimBatchC.claimWeight`).
    pub(crate) fn each(&mut self, rho: &[BinExt], points: &[&[BinExt]]) -> Option<Vec<BinExt>> {
        self.load(rho, BinExt::ZERO, points)?;
        let (nc, n) = (self.committed_vars as u64, self.claim_vars as u64);
        let mut out = Vec::with_capacity(points.len());
        for i in 0..points.len() as u64 {
            let cx = self.arena.cx();
            // SAFETY: as in `new`.
            let t = unsafe { cb_claim_weight(cx, i, nc + 1 + i * n) };
            out.push(self.arena.result(t)?);
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::claim_batch::{ClaimView, Identity};
    use crate::layout::{Axis, Layout, SegId};
    use dsig_binfield::GF2_64;
    use dsig_field::rng::XofRng;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// `Σ_i γ^i Σ_k term_ik.weight_at(rho)`: the weight the Rust verifier computes.
    fn terms_weight<V: ClaimView + ?Sized>(view: &V, rho: &[BinExt], gamma: BinExt, points: &[Vec<BinExt>]) -> BinExt {
        let mut pw = BinExt::ONE;
        let mut acc = BinExt::ZERO;
        for z in points {
            let t = view.terms(z).iter().fold(BinExt::ZERO, |a, term| a ^ term.weight_at(rho));
            acc ^= pw * t;
            pw *= gamma;
        }
        acc
    }

    /// Claims as the coprocessors make them: random logical points, every segment's random points
    /// lifted to the table, and sub-cubes of them at Boolean selectors.
    fn claim_points(layout: &Layout, rng: &mut XofRng) -> Vec<Vec<BinExt>> {
        let mut out: Vec<Vec<BinExt>> = (0..2).map(|_| (0..layout.bit_vars()).map(|_| rand_ext(rng)).collect()).collect();
        for s in 0..layout.segments().len() {
            let id = SegId(s);
            let vars = layout.segment(id).vars;
            out.push(layout.lift(id, &(0..vars).map(|_| rand_ext(rng)).collect::<Vec<_>>()));
            if vars > 7 {
                let sub = (rng.next_u64() as usize) % (1 << 2);
                out.push(layout.lift_sub(id, &(0..vars - 2).map(|_| rand_ext(rng)).collect::<Vec<_>>(), sub));
            }
        }
        out
    }

    fn check(name: &str, words: Vec<u64>, view: &dyn ClaimView, points: &[Vec<BinExt>], rng: &mut XofRng) {
        let mut tw = TilingWeight::new(words).unwrap_or_else(|| panic!("{name}: the compiled code accepts the words"));
        let rho: Vec<BinExt> = (0..view.committed_vars()).map(|_| rand_ext(rng)).collect();
        let gamma = rand_ext(rng);
        let refs: Vec<&[BinExt]> = points.iter().map(Vec::as_slice).collect();
        assert_eq!(tw.batch(&rho, gamma, &refs), Some(terms_weight(view, &rho, gamma, points)), "{name}: batch weight");
        let each = tw.each(&rho, &refs).expect("evaluated");
        for (z, t) in points.iter().zip(&each) {
            assert_eq!(*t, view.terms(z).iter().fold(BinExt::ZERO, |a, term| a ^ term.weight_at(&rho)), "{name}: one claim");
        }
    }

    /// The compiled weight against the Rust terms' `weight_at` sum: the identity view, an untiled
    /// layout, tiled layouts with zero and repeat padding, a segment of two parts with a slot
    /// block (`Pad::Only`), and the same layouts placed around reserved blocks with a bank.
    #[test]
    fn compiled_tiling_weight_is_the_terms_weight() {
        let mut rng = XofRng::from_seed([0xcb; 32]);
        let id = Identity(14);
        let pts: Vec<Vec<BinExt>> = (0..5).map(|_| (0..14).map(|_| rand_ext(&mut rng)).collect()).collect();
        check("identity", id.shape_words(), &id, &pts, &mut rng);

        let plain = Layout::new(&[("a", 10), ("b", 7), ("c", 13), ("d", 6)]).unwrap();
        assert!(!plain.is_tiled());
        let pts = claim_points(&plain, &mut rng);
        check("untiled", plain.shape_words(), &plain, &pts, &mut rng);

        let tiled = Layout::tiled(&[
            ("lanes", &[Axis::zero(3, 5), Axis::repeat(2, 3)]),
            ("w", &[Axis::whole(4)]),
            ("pad", &[Axis::repeat(4, 11)]),
            ("tail", &[Axis::zero(5, 21), Axis::zero(1, 1)]),
            ("word", &[]),
        ])
        .unwrap();
        assert!(tiled.is_tiled());
        let pts = claim_points(&tiled, &mut rng);
        check("tiled", tiled.shape_words(), &tiled, &pts, &mut rng);

        let body: &[Axis] = &[Axis::zero(3, 3)];
        let slots: &[Axis] = &[Axis::whole(1), Axis::zero(1, 2), Axis::only(1, 1)];
        let parts = Layout::tiled_parts(&[("lane", &[body, slots]), ("other", &[&[Axis::zero(4, 9)]])]).unwrap();
        let pts = claim_points(&parts, &mut rng);
        check("parts", parts.shape_words(), &parts, &pts, &mut rng);

        for (name, layout) in [("reserved untiled", &plain), ("reserved tiled", &tiled), ("reserved parts", &parts)] {
            let reserved = layout.place_with_reserved(layout.committed_vars().max(16) + 1, &[(0, 3), (40, 8)], 10, 4).unwrap();
            let pts = claim_points(layout, &mut rng);
            check(name, reserved.shape_words(), &reserved, &pts, &mut rng);
        }
    }

    /// Words the compiled code does not evaluate exactly are refused: a segment past the table's
    /// variables, an axis of 64 variables, and an untiled table whose committed variables are not
    /// its logical ones.
    #[test]
    fn words_out_of_bounds_are_not_evaluated() {
        let tiled = Layout::tiled(&[("lanes", &[Axis::zero(3, 5), Axis::repeat(2, 3)])]).unwrap();
        let words = tiled.shape_words();
        assert!(TilingWeight::new(words.clone()).is_some());
        let mut wide = words.clone();
        wide[6 + 1] = wide[1] + 1;
        assert!(TilingWeight::new(wide).is_none(), "segment wider than the table");
        let (segs, pieces) = (words[3] as usize, words[4] as usize);
        let mut axis = words.clone();
        axis[6 + 4 * segs + 3 * pieces] = 64;
        assert!(TilingWeight::new(axis).is_none(), "axis of 64 variables");
        assert!(TilingWeight::new(vec![0, 14, 15, 0, 0, 0]).is_none(), "untiled with other committed variables");
    }

    /// The bank step's layout (`SOLANA_STEP_DIR/solana_bank_step.slcl`) with claims as its
    /// coprocessors make them (per segment four lifted points and two sub-cubes at Boolean
    /// selectors): the compiled batch weight against the Rust terms' `weight_at` sum, fastest of
    /// five passes each (run with `DSIG_THREADS=1`), and the operations the compiled code called.
    #[test]
    #[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
    fn bank_step_tiling_weight_timed() {
        use crate::slab_circuit::LoadedSlabCircuit;
        use std::time::Instant;
        let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
        let path = dirs
            .split(':')
            .map(|d| std::path::Path::new(d).join("solana_bank_step.slcl"))
            .find(|p| p.is_file())
            .expect("a directory of SOLANA_STEP_DIR holds solana_bank_step.slcl");
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&std::fs::read(path).unwrap()).unwrap();
        let io: Vec<u64> =
            (0..circuit.pub_io_words().len() as u64).map(|i| (i + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32).collect();
        let plan = circuit.build_plan(&io).unwrap();
        let layout = &plan.layout;
        let mut rng = XofRng::from_seed([0xba; 32]);
        let mut points = Vec::new();
        for s in 0..layout.segments().len() {
            let id = SegId(s);
            let vars = layout.segment(id).vars;
            for _ in 0..4 {
                points.push(layout.lift(id, &(0..vars).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>()));
            }
            if vars > 8 {
                for sub in 0..2 {
                    points.push(layout.lift_sub(id, &(0..vars - 2).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>(), sub));
                }
            }
        }
        let rho: Vec<BinExt> = (0..layout.committed_vars()).map(|_| rand_ext(&mut rng)).collect();
        let gamma = rand_ext(&mut rng);
        let refs: Vec<&[BinExt]> = points.iter().map(Vec::as_slice).collect();
        let pieces: usize = (0..layout.segments().len()).map(|s| layout.segment_pieces(SegId(s))).sum();
        println!(
            "bank step layout: logical 2^{}, committed 2^{}, tiled {}, {} segments, {} pieces, {} claims; threads {}",
            layout.bit_vars(),
            layout.committed_vars(),
            layout.is_tiled(),
            layout.segments().len(),
            pieces,
            points.len(),
            dsig_field::par::threads(),
        );
        let fastest = |f: &mut dyn FnMut()| {
            (0..5)
                .map(|_| {
                    let t0 = Instant::now();
                    f();
                    t0.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let want = terms_weight(layout, &rho, gamma, &points);
        let mut got = BinExt::ZERO;
        let compiled = fastest(&mut || {
            let mut tw = TilingWeight::new(layout.shape_words()).expect("accepted");
            got = tw.batch(&rho, gamma, &refs).expect("evaluated");
        });
        assert_eq!(got, want);
        let rust = fastest(&mut || {
            std::hint::black_box(terms_weight(layout, &rho, gamma, &points));
        });
        let terms: usize = points.iter().map(|z| layout.terms(z).len()).sum();
        let mut tw = TilingWeight::new(layout.shape_words()).expect("accepted");
        tw.arena.counts = Default::default();
        tw.batch(&rho, gamma, &refs).expect("evaluated");
        println!(
            "tiling weight: compiled (words, check, evaluation) {compiled:.3} ms, Rust terms + weight_at {rust:.3} ms ({terms} terms); compiled operations {:?}",
            tw.arena.counts
        );
    }
}
