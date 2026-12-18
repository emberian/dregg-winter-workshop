//! Public fixtures only. Fixed verifier tape measurement, see guest-opening.md.
//! The unknowns are differences: one logical arena bit, a coprocessor bank
//! satisfying the verifier's linear constraints, the 42 batch slots and
//! uniform table words. We do not reproduce the original commitment, a
//! complete PCS proof, or honest coprocessor pads for the second witness.
//! In particular this is not a distributional or Fiat-Shamir hiding proof.
use dsig_binfield::{
    BinExt, BinZkProfile, GF2_64 as F,
    clmul::{gf64_mul_add_slice, gf64_scale_slice},
    pcs::{OpenedCounts, uniform::UniformPlan},
    poly::{eq_table, mle_eval_bits},
};
use dsig_field::duplex::{DUPLEX_RATE, DuplexTap, with_duplex_tap};
use dsig_slab::zk::{ZkSlabOpening, ZkUniformOpening};
use panzk_zkvm::sem_vm::{HashSpongeKind::Keccak256, SemOutcome, SemVmProgram, SemVmZkProof, SemHidingPolicy, SemProveOptions};

// Count actual restarts at the protocol header. The extra prover squeezes
// include coprocessor self-checks and cannot be counted as retries.
fn starts(trace: &DuplexTap, header: &[u64]) -> usize {
    let mut off = 0;
    let mut count = 0;
    for call in &trace.calls {
        let words = &trace.absorbed[off..off + call.blk_len];
        count += usize::from(call.reset && words.starts_with(header));
        off += call.blk_len;
    }
    count
}

fn tape(plan: &UniformPlan, op: &ZkUniformOpening, trace: &DuplexTap) -> (Vec<BinExt>, Vec<usize>) {
    let mut rho = Vec::new();
    let mut off = 0;
    for call in &trace.calls {
        let words = &trace.absorbed[off..off + call.blk_len];
        off += call.blk_len;
        if call.is_squeeze && rho.len() < op.batch.rounds.len() {
            let sent = op.batch.rounds[rho.len()];
            if words
                .iter()
                .copied()
                .eq(sent.into_iter().flat_map(|v| v.0.map(|x| x.0)))
            {
                rho.push(BinExt(std::array::from_fn(|i| F(call.post_state[i]))));
            }
        }
    }
    assert_eq!(rho.len(), plan.params.bit_vars);
    let lanes = &op.pcs.lane_evals[0];
    assert_eq!(
        eq_table(&rho[..6])
            .iter()
            .zip(lanes)
            .fold(BinExt::ZERO, |s, (&a, &b)| s ^ a * b),
        op.batch.value
    );
    let p = &plan.params;
    let n = (p.queries + 1).div_ceil(DUPLEX_RATE);
    let tail = &trace.calls[trace.calls.len() - n..];
    assert!(tail[0].is_squeeze && tail[0].blk_len == 1);
    assert_eq!(trace.absorbed.last(), Some(&op.pcs.pow_nonce));
    assert!(
        tail[1..]
            .iter()
            .all(|call| call.is_squeeze && call.blk_len == 0)
    );
    let mut blocks = trace.squeezed[trace.squeezed.len() - n..].iter().flatten();
    let grind = *blocks.next().unwrap();
    assert_eq!(grind & ((1 << p.pow_bits) - 1), 0);
    let bits = p.word_vars + p.log_inv_rate - plan.f0();
    let mut queries = blocks
        .take(p.queries)
        .map(|&w| w as usize & ((1 << bits) - 1))
        .collect::<Vec<_>>();
    assert_eq!(queries.len(), p.queries);
    assert_eq!(
        OpenedCounts::of_queries(p, &queries),
        OpenedCounts::of(p, &op.pcs)
    );
    queries.sort_unstable();
    queries.dedup();
    (rho, queries)
}

pub fn main() {
    let raw = include_bytes!("../../panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook");
    let book = SemVmProgram::from_lean_book_bytes(raw)
        .unwrap()
        .with_hash_kind(Keccak256);
    let root = Keccak256.hash64([0x4452475041590001, 100, 0, 0, 17, 19, 23, 29]);
    let run = |extra| {
        book.execute(
            0,
            17,
            0,
            2,
            root,
            vec![100, 0, 0, 0, 17, 19, 23, 29, extra, 0],
        )
        .unwrap()
    };
    let a = run(0);
    let b = run(1);
    assert_eq!(a.statement.outcome, SemOutcome::Ok);
    assert_eq!(a.statement, b.statement);
    assert_ne!(a.arena_words, b.arena_words);
    assert_eq!(a.arena_words.len(), b.arena_words.len());
    assert_eq!(a.arena_queries, b.arena_queries);
    assert_eq!(a.activation_counts, b.activation_counts);
    assert_eq!(a.region_lane_inputs, b.region_lane_inputs);
    assert_eq!(a.hash_ops, b.hash_ops);
    assert_eq!(a.post_root, b.post_root);
    let profile = if std::env::args().any(|s| s == "--qrom148") {
        BinZkProfile::Qrom148
    } else {
        BinZkProfile::Everyday80
    };
    let mut shape = None;
    let mut fixed = None;
    let mut first = None;
    for exec in [&a, &b] {
        let (proof, pt) = with_duplex_tap(|| book.prove(exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0; 32])).unwrap());
        let bytes = proof.to_bytes();
        let proof = SemVmZkProof::from_bytes(&bytes).unwrap();
        let mut captured = None;
        let ((batch_weight, code_point_rho), vt) = with_duplex_tap(|| {
            book.inspect_zk_opening(&a.statement, profile, &proof, |claims, sparse, pre| {
                captured = Some(observe(claims, sparse, pre));
            })
            .unwrap()
        });
        let recipe = book
            .zk_successor(&a.statement, &proof.trace_shape, profile)
            .unwrap();
        recipe.check_opening_shape(&proof).unwrap();
        if let Some(previous) = shape.replace(proof.trace_shape.clone()) {
            assert_eq!(previous, proof.trace_shape);
        }
        let plan = recipe.opening();
        let ZkSlabOpening::Uniform(op) = &proof.opening;
        eprintln!(
            "{profile:?} q{} {} bytes, {} squeezes prover {} verifier",
            plan.params.bit_vars,
            bytes.len(),
            pt.squeezed.len(),
            vt.squeezed.len()
        );
        let (rho, queries) = tape(plan, op, &vt);
        let reserved = recipe.placement();
        let layout = reserved.logical();
        let mut logical = vec![0; layout.words()];
        let mut delta = vec![0; reserved.committed_words()];
        let arena = &mut logical[layout.word_range(layout.id("arena").unwrap())];
        for (z, (&x, &y)) in arena
            .iter_mut()
            .zip(a.arena_words.iter().zip(&b.arena_words))
        {
            *z = x ^ y;
        }
        reserved
            .fill_committed_table(&logical, &vec![BinExt::ZERO; recipe.masks()], &mut delta)
            .unwrap();
        assert_eq!(delta.iter().filter(|&&x| x != 0).count(), 1);
        let header = &vt.absorbed[..4];
        assert_eq!(starts(&vt, header), 1);
        let attempts = starts(&pt, header);
        // Every byte outside the PCS suffix must have a fixed length
        // across both invocations of this registered shape.
        // The opening's bytes as a function of the plan are Lean's (`Dsig.Cost.Opening.exactBytes`).
        let overhead = bytes.len() - op.pcs.to_bytes().len();
        if let Some(prev) = fixed.replace(overhead) {
            assert_eq!(prev, overhead);
        }
        assert_eq!(proof.to_bytes(), bytes);
        assert_eq!(op.byte_len(), op.to_bytes().len());
        assert!((1..=16).contains(&attempts));
        eprintln!(
            "attempts={} siblings={} pcs={} batch={}",
            attempts,
            op.pcs
                .openings
                .iter()
                .map(|o| o.siblings.len())
                .sum::<usize>(),
            op.pcs.to_bytes().len(),
            op.batch.byte_len()
        );
        let j = delta.iter().position(|&x| x != 0).unwrap();
        let width = 1 << plan.row_bits();
        assert!(
            reserved
                .bank_ranges()
                .iter()
                .all(|range| range.end <= j / width * width
                    || range.start >= (j / width + 1) * width)
        );
        let mut damaged = proof.clone();
        let ZkSlabOpening::Uniform(opening) = &mut damaged.opening;
        opening.pcs.final_coeffs[0] ^= BinExt::ONE;
        let mut called_on_failure = false;
        let (bad, _) = with_duplex_tap(|| {
            book.inspect_zk_opening(&a.statement, profile, &damaged, |_, _, _| {
                called_on_failure = true;
            })
        });
        assert!(bad.is_err());
        assert!(!called_on_failure, "diagnostic callback authorized a failed opening");
        let (claims, sparse, gamma, pre) = captured.take().unwrap();
        let mut power = BinExt::ONE;
        let mut weight = BinExt::ZERO;
        let mut touched = Vec::new();
        for (i, (z, h)) in claims.iter().enumerate() {
            let k = reserved.terms(z);
            let dv = k.iter().fold(BinExt::ZERO, |v, t| v ^ t.eval(&delta));
            if dv != BinExt::ZERO {
                touched.push((i, h.terms.len()));
            }
            // A term's weight at `rho`, written out from its public fields: the six lane pairs at
            // `rho[..6]`, then `eq(point, rho[6..])`. The verifier takes this from the compiled Lean.
            let term_weight = |t: &dsig_slab::claim_batch::Term| {
                let lane = t.lane.iter().zip(&rho).fold(BinExt::ONE, |acc, ([a, b], &rj)| acc * (*a ^ (rj * (*a ^ *b))));
                t.coef * lane * dsig_binfield::poly::eq_eval(&t.point, &rho[t.lane.len()..])
            };
            weight ^= power * k.iter().fold(BinExt::ZERO, |v, t| v ^ term_weight(t));
            power *= gamma;
        }
        assert_eq!(touched, [(3, 1)]);
        assert_eq!(weight, batch_weight);
        assert_eq!(code_point_rho, plan.code_point(&rho));
        println!("{} claims, affected claim #3", claims.len());
        let mut batch = Batch::new(
            reserved,
            &claims,
            &sparse,
            gamma,
            pre,
            op,
            &rho,
            &delta,
            recipe.cop_slots(),
        );
        test(plan, &queries, &rho, &delta, &mut batch);
        if let Some((mut both, root)) = first.replace((queries.clone(), op.commitment.root)) {
            assert_ne!(op.commitment.root, root);
            both.extend_from_slice(&queries);
            both.sort_unstable();
            both.dedup();
            // Counterfactual reuse of the SAME correction on two real tapes.
            // A fresh proof has its own independent pad columns.
            let pads = 1 << plan.pad_bits;
            let mut m = both
                .iter()
                .map(|&o| {
                    let mut e = fiber(plan, o);
                    e.swap(pads, j % width);
                    e.truncate(pads + 1);
                    e
                })
                .collect::<Vec<_>>();
            let pivots = reduce(&mut m, pads + 1);
            assert_eq!(pivots, (0..=pads).collect::<Vec<_>>());
            println!(
                "shared correction: {} distinct fibers pad rank {} augmented rank {}",
                both.len(),
                pads,
                pivots.len()
            );
        }
    }
}

// Reduced echelon form. The last column can be a right-hand side.
fn reduce(a: &mut [Vec<F>], cols: usize) -> Vec<usize> {
    let mut pivots = vec![];
    for col in 0..cols {
        let i = pivots.len();
        if i == a.len() {
            break;
        }
        let Some(k) = (i..a.len()).find(|&k| a[k][col] != F::ZERO) else {
            continue;
        };
        a.swap(i, k);
        let inv = a[i][col].inverse();
        gf64_scale_slice(&mut a[i][col..], inv);
        let (before, tail) = a.split_at_mut(i);
        let (src, after) = tail.split_first_mut().unwrap();
        for row in before.iter_mut().chain(after) {
            let x = row[col];
            if x != F::ZERO {
                gf64_mul_add_slice(&mut row[col..], &src[col..], x);
            }
        }
        pivots.push(col);
    }
    pivots
}

// Coefficients before the low-coordinate butterfly.
fn fiber(plan: &UniformPlan, o: usize) -> Vec<F> {
    let sub = plan.params.subspaces(plan.params.word_vars);
    let mut e = vec![F::ONE];
    for j in 0..plan.row_bits() {
        let x = sub.point(plan.f0() + j, o >> j);
        let n = e.len();
        for i in 0..n {
            let v = e[i] * x;
            e.push(v);
            e[i] ^= v;
        }
    }
    e
}

fn test(plan: &UniformPlan, queries: &[usize], rho: &[BinExt], data: &[u64], batch: &mut Batch) {
    let width = 1 << plan.row_bits();
    let n = queries.len();
    let mut ker = queries.iter().map(|&o| fiber(plan, o)).collect::<Vec<_>>();
    let pivots = reduce(&mut ker, 1 << plan.pad_bits);
    assert_eq!(pivots, (0..n).collect::<Vec<_>>());
    let arena_word = data.iter().position(|&x| x != 0).unwrap();
    let (placed, kernel) = batch.correct(plan, &ker, data);
    let data = &placed[..];
    let mut t = data.iter().map(|&x| F(x)).collect::<Vec<_>>();
    assert!(
        t.iter()
            .enumerate()
            .all(|(i, &x)| !plan.is_uniform(i) || x == F::ZERO)
    );
    assert_ne!(mle_eval_bits(data, rho), BinExt::ZERO);
    // One free pad word on each data row. The following repair
    // supplies all coefficients at the pivot columns at once.
    for (r, &x) in kernel.iter().enumerate() {
        t[r * width + n] ^= F(x);
    }
    // Repair every opened fiber independently on each row.
    for row in t.chunks_exact_mut(width) {
        for j in n..width {
            let v = row[j];
            if v != F::ZERO {
                for i in 0..n {
                    row[i] ^= v * ker[i][j];
                }
            }
        }
    }
    // Dropping the second repair must leave an observable evaluation.
    assert_ne!(
        mle_eval_bits(&t.iter().map(|v| v.0).collect::<Vec<_>>(), rho),
        BinExt::ZERO
    );
    // Each individual packed lane-bit coordinate is a GF64 sum of
    // entire words. Reuse the same kernel on a wholly uniform row.
    let weights = eq_table(&rho[6..]);
    let u = t.len() - width;
    let vars = width - n;
    let mut a = vec![vec![F::ZERO; vars + 1]; 320];
    for (k, row) in a.iter_mut().enumerate() {
        for j in n..width {
            row[j - n] = F(weights[u + j].bit(k));
        }
        for i in 0..n {
            if weights[u + i].bit(k) != 0 {
                for j in n..width {
                    row[j - n] ^= ker[i][j];
                }
            }
        }
        row[vars] = t
            .iter()
            .zip(&weights)
            .filter(|&(_, w)| w.bit(k) != 0)
            .fold(F::ZERO, |s, (&x, _)| s ^ x);
    }
    let cols = reduce(&mut a, vars);
    assert_eq!(cols.len(), 320);
    for (k, j) in cols.into_iter().enumerate() {
        let x = a[k][vars];
        t[u + n + j] ^= x;
        for i in 0..n {
            t[u + i] ^= ker[i][n + j] * x;
        }
    }
    // Recompute each measured equation from the resulting single correction.
    let words = t.iter().map(|x| x.0).collect::<Vec<_>>();
    assert!(
        words
            .iter()
            .enumerate()
            .all(|(i, &x)| plan.is_uniform(i) || x == data[i])
    );
    for &o in queries {
        let e = fiber(plan, o);
        for row in t.chunks_exact(width) {
            assert_eq!(
                row.iter().zip(&e).fold(F::ZERO, |s, (&x, &y)| s ^ x * y),
                F::ZERO
            );
        }
    }
    let mut lanes = [BinExt::ZERO; 64];
    for (&word, &w) in words.iter().zip(&weights) {
        for (i, lane) in lanes.iter_mut().enumerate() {
            if word >> i & 1 != 0 {
                *lane ^= w;
            }
        }
    }
    assert_eq!(lanes, [BinExt::ZERO; 64]);
    assert_eq!(mle_eval_bits(&words, rho), BinExt::ZERO);
    batch.check(&words);
    println!(
        "fibers={} rows={} joint_rank_gf64={} arena_word={}",
        n,
        plan.rows(),
        n * plan.rows() + 320,
        arena_word
    );
}

use dsig_slab::{claim_batch::ClaimView, hidden::Hid};
type Claims = Vec<(Vec<BinExt>, Hid)>;
type Observation = (Claims, Vec<SparseQuery>, BinExt, BinTranscript);
fn observe(
    claims: &[(Vec<BinExt>, Hid)],
    sparse: &[SparseQuery],
    pre: &BinTranscript,
) -> Observation {
    let mut t = pre.clone();
    let gamma = dsig_field::duplex::without_duplex_tap(|| {
        t.absorb_count(b"dsig-slab/claim-batch/v1", claims.len());
        for (_, h) in claims {
            t.absorb_ext(b"dsig-slab/claim-batch/value", &[h.c]);
        }
        t.challenge_ext()
    });
    (claims.to_vec(), sparse.to_vec(), gamma, pre.clone())
}

use dsig_binfield::{BinTranscript, ext::pair_products_c02, poly::fold, zk_masks::SparseQuery};
use dsig_slab::{
    claim_batch::{prove_claim_batch_hidden, verify_claim_batch_hidden_with_weights},
    layout::ReservedLayout,
};

// The sparse checks and hidden table claims constrain a bank *difference*.
// This computes a solution of those public equations, not a replay of the
// honest coprocessor prover's pad choices.
fn solve_bank(
    reserved: &ReservedLayout,
    claims: &Claims,
    sparse: &[SparseQuery],
    data: &[u64],
    count: usize,
) -> Vec<BinExt> {
    let mut basis = vec![None::<Vec<BinExt>>; count];
    let mut add = |terms: &[(usize, BinExt)], rhs: BinExt| {
        let mut v = vec![BinExt::ZERO; count + 1];
        v[count] = rhs;
        for &(i, c) in terms {
            v[i] ^= c;
        }
        for i in 0..count {
            let x = v[i];
            if x == BinExt::ZERO {
                continue;
            }
            if let Some(row) = &basis[i] {
                for j in i..=count {
                    v[j] ^= x * row[j];
                }
            } else {
                let inv = x.inverse();
                for u in &mut v[i..] {
                    *u *= inv;
                }
                basis[i] = Some(v);
                return;
            }
        }
        assert_eq!(v[count], BinExt::ZERO, "incompatible coprocessor claim");
    };
    for q in sparse {
        add(&q.terms, BinExt::ZERO);
    }
    for (z, h) in claims {
        let v = reserved
            .terms(z)
            .iter()
            .fold(BinExt::ZERO, |a, t| a ^ t.eval(data));
        add(&h.terms, v);
    }
    let mut bank = vec![BinExt::ZERO; count];
    for i in (0..count).rev() {
        if let Some(row) = &basis[i] {
            bank[i] = (i + 1..count).fold(row[count], |a, j| a ^ row[j] * bank[j]);
        }
    }
    println!(
        "bank_equations={} cop_slots={count} rank={} changed_slots={}",
        sparse.len() + claims.len(),
        basis.iter().flatten().count(),
        bank.iter().filter(|&&x| x != BinExt::ZERO).count()
    );
    bank
}

struct Batch<'a> {
    reserved: &'a ReservedLayout,
    claims: &'a Claims,
    sparse: &'a [SparseQuery],
    pre: BinTranscript,
    op: &'a ZkUniformOpening,
    rho: &'a [BinExt],
    bank: Vec<BinExt>,
    pads: Vec<BinExt>,
    q: SparseQuery,
    weight: Vec<BinExt>,
}
impl<'a> Batch<'a> {
    fn new(
        reserved: &'a ReservedLayout,
        claims: &'a Claims,
        sparse: &'a [SparseQuery],
        gamma: BinExt,
        pre: BinTranscript,
        op: &'a ZkUniformOpening,
        rho: &'a [BinExt],
        data: &[u64],
        count: usize,
    ) -> Self {
        let ((r, v), q, _, k) = verify_claim_batch_hidden_with_weights(
            reserved,
            claims,
            count,
            &op.batch,
            &mut pre.clone(),
        )
        .unwrap();
        assert_eq!(r, rho);
        assert_eq!(v, op.batch.value);
        let bank = solve_bank(reserved, claims, sparse, data, count);
        // K after the six bit-in-word rounds under the actual verifier challenges.
        let mut power = BinExt::ONE;
        let mut weight = vec![BinExt::ZERO; data.len()];
        for (z, _) in claims {
            for term in reserved.terms(z) {
                let scale = term
                    .lane
                    .iter()
                    .zip(rho)
                    .fold(power * term.coef, |x, ([a, b], r)| {
                        x * (*a ^ *r * (*a ^ *b))
                    });
                let e = eq_table(&term.point);
                // A whole block of 256 words is disjoint from the
                // logical table if it holds pads or packed bank slots.
                // No input there affects the first 6+8 rounds.
                for (block, rows) in e.chunks_exact(256).enumerate() {
                    let start = 256 * block;
                    if block % 4 == 0
                        || start >= data.len() / 2
                        || reserved
                            .bank_ranges()
                            .iter()
                            .any(|r| r.start < start + 256 && r.end > start)
                    {
                        assert!(rows.iter().all(|&x| x == BinExt::ZERO));
                    }
                }
                for (w, v) in weight.iter_mut().zip(e) {
                    *w ^= scale * v;
                }
            }
            power *= gamma;
        }
        let at = weight
            .iter()
            .zip(eq_table(&rho[6..]))
            .fold(BinExt::ZERO, |a, (&w, x)| a ^ w * x);
        assert_eq!(at, k);
        Self {
            pads: vec![],
            reserved,
            claims,
            sparse,
            pre,
            op,
            rho,
            bank,
            q: q.unwrap(),
            weight,
        }
    }

    // Force the real masked sends at this fixed tape. Once the first
    // i pads have been set, the native prover reaches the correct point
    // for round i and its unpadded pair can be read directly.
    fn sends(&self, data: &[u64], rounds: usize) -> Vec<BinExt> {
        let mut pads = vec![BinExt::ZERO; 2 * self.rho.len()];
        for i in 0..rounds {
            let (proof, _, _) = prove_claim_batch_hidden(
                self.reserved,
                data,
                self.claims,
                self.bank.len(),
                &pads,
                &mut self.pre.clone(),
            )
            .unwrap();
            for j in 0..2 {
                pads[i * 2 + j] = self.op.batch.rounds[i][j] ^ proof.rounds[i][j];
            }
        }
        for (x, y) in pads.iter_mut().zip(self.op.batch.rounds.iter().flatten()) {
            *x ^= *y;
        }
        pads
    }

    fn correct(
        &mut self,
        plan: &UniformPlan,
        ker: &[Vec<F>],
        data: &[u64],
    ) -> (Vec<u64>, Vec<u64>) {
        let first = 6 + plan.pad_bits;
        let width = 1 << plan.row_bits();
        let block = 1 << plan.pad_bits;
        let active = 2 * (self.rho.len() - first);
        let free_rows = plan.rows() - plan.uniform_rows;
        assert_eq!(plan.rows() / 2, free_rows);
        assert!(ker.len() < block);
        assert_eq!(self.rho.len(), 21);
        assert_eq!(first, 14);
        assert_eq!(width, 1024);
        // The final c2 is recoverable from r*(1+r) times its value.
        let r = *self.rho.last().unwrap();
        assert_ne!(r * (r ^ BinExt::ONE), BinExt::ZERO);
        let base = self.bank.len();
        let mut pads = self.sends(data, first);
        pads.truncate(2 * first);
        let mut placed = data.to_vec();
        for (i, x) in self.bank.iter().chain(&pads).enumerate() {
            for l in 0..5 {
                placed[self.reserved.bank_word_index(5 * i + l)] ^= x.0[l].0;
            }
        }

        let mut k = self.weight.clone();
        for &x in &self.rho[6..first] {
            k = fold(&k, x);
        }
        assert!(k[k.len() / 2..].iter().all(|&x| x == BinExt::ZERO));
        let eq = eq_table(&self.rho[6..first]);
        let low = eq_table(&self.rho[..6]);
        let add_word = |v: &mut [BinExt], idx: usize, x: F| {
            let mut bits = x.0;
            while bits != 0 {
                v[idx / block] ^= low[bits.trailing_zeros() as usize] * eq[idx % block];
                bits &= bits - 1;
            }
        };
        let project = |v: &mut [BinExt], idx: usize, x: F| {
            if x == F::ZERO {
                return;
            }
            let col = idx % width;
            assert!(col >= ker.len());
            add_word(v, idx, x);
            for (i, row) in ker.iter().enumerate() {
                add_word(v, idx - col + i, x * row[col]);
            }
        };
        let mut coeffs = vec![BinExt::ZERO; 2 * self.rho.len()];
        let mut bank_rhs = BinExt::ZERO;
        for &(s, c) in &self.q.terms {
            if s < base {
                bank_rhs ^= c * self.bank[s];
            } else {
                coeffs[s - base] ^= c;
            }
        }
        for (&a, &b) in coeffs.iter().zip(&pads) {
            bank_rhs ^= a * b;
        }
        let response = |mut m: Vec<BinExt>, residual: BinExt| {
            let mut w = k.clone();
            let mut out = Vec::new();
            for &x in &self.rho[first..] {
                out.extend(pair_products_c02(&w, &m));
                m = fold(&m, x);
                w = fold(&w, x);
            }
            // A subsequent lane correction lives in the upper half and
            // affects only the last c2. The bank query enforces that last
            // equation once the evaluation is zero.
            out[active - 1] = residual;
            out
        };
        // For each late batch bit, measure its physical contribution
        // after fiber repair and its direct send on the same column.
        // A field-valued slot contributes 320 binary columns.
        let mut m = vec![BinExt::ZERO; k.len()];
        for (i, &x) in placed.iter().enumerate() {
            project(&mut m, i, F(x));
        }
        let rhs = response(m, bank_rhs);
        assert!(rhs.iter().any(|&x| x != BinExt::ZERO));
        let column = |i: usize| {
            let j = i / 320;
            let limb = (i / 64) % 5;
            let mut v = vec![BinExt::ZERO; k.len()];
            let bit = F(1 << (i % 64));
            if i >= 320 * active {
                // Pad-only directions, one kernel basis word per data
                // row. These change neither the bank nor the fibers.
                let row = (i - 320 * active) / 64;
                project(&mut v, row * width + ker.len(), bit);
                return response(v, BinExt::ZERO);
            }
            let idx = self
                .reserved
                .bank_word_index(5 * (base + 2 * first + j) + limb);
            project(&mut v, idx, bit);
            let mut unit = BinExt::ZERO;
            unit.0[limb] = bit;
            let mut out = response(v, coeffs[2 * first + j] * unit);
            if j + 1 < active {
                out[j] ^= unit;
            }
            out
        };
        let (late, kernel) = solve_bits(&rhs, free_rows, column);
        for (i, v) in late.iter().enumerate() {
            for l in 0..5 {
                placed[self
                    .reserved
                    .bank_word_index(5 * (base + 2 * first + i) + l)] ^= v.0[l].0;
            }
        }
        pads.extend(late);
        self.pads = pads;
        (placed, kernel)
    }

    fn check(&self, data: &[u64]) {
        let bank: Vec<_> = self.bank.iter().chain(&self.pads).copied().collect();
        for q in self.sparse.iter().chain([&self.q]) {
            assert_eq!(
                q.terms
                    .iter()
                    .fold(BinExt::ZERO, |a, &(s, c)| a ^ bank[s] * c),
                BinExt::ZERO
            );
        }
        // Re-evaluate the actual five-limb weighted bank at the native
        // challenge, not an independently sampled WordClaim.
        let mut transcript = self.pre.clone();
        let _ = verify_claim_batch_hidden_with_weights(
            self.reserved,
            self.claims,
            self.bank.len(),
            &self.op.batch,
            &mut transcript,
        )
        .unwrap();
        let mut queries = self.sparse.to_vec();
        queries.push(self.q.clone());
        let folded =
            dsig_slab::zk::fold_bank_queries(self.reserved, bank.len(), &queries, &mut transcript)
                .unwrap()
                .unwrap();
        assert_eq!(
            folded
                .terms
                .iter()
                .fold(BinExt::ZERO, |sum, &(i, c)| sum ^ c.mul_gf64(F(data[i]))),
            BinExt::ZERO
        );
        for (z, h) in self.claims {
            let v = self
                .reserved
                .terms(z)
                .iter()
                .fold(BinExt::ZERO, |a, t| a ^ t.eval(data));
            assert_eq!(h.eval(|s| bank[s]) ^ h.c, v);
        }
        // Native differential on the XOR table. At the original sends,
        // Q(delta) must equal the change in batch pads. The synthetic
        // argument old_send XOR pad_delta forces the original tape iff
        // that equality holds. These are not either prover's actual pads.
        let masks: Vec<_> = self
            .op
            .batch
            .rounds
            .iter()
            .flatten()
            .zip(&self.pads)
            .map(|(&a, &d)| a ^ d)
            .collect();
        let (proof, r, q) = prove_claim_batch_hidden(
            self.reserved,
            data,
            self.claims,
            self.bank.len(),
            &masks,
            &mut self.pre.clone(),
        )
        .unwrap();
        assert_eq!(proof.rounds, self.op.batch.rounds);
        assert_eq!(proof.value, BinExt::ZERO);
        assert_eq!(r, self.rho);
        assert_eq!(q.unwrap().terms, self.q.terms);
        // Counterfactual: preserve the same wire adjustment, but omit
        // the 210 physical batch words. This must change a sent pair.
        let mut unlinked = data.to_vec();
        for slot in self.bank.len()..bank.len() {
            for limb in 0..5 {
                let index = self.reserved.bank_word_index(5 * slot + limb);
                assert_eq!(unlinked[index], bank[slot].0[limb].0);
                unlinked[index] = 0;
            }
        }
        let (bad, _, _) = prove_claim_batch_hidden(
            self.reserved,
            &unlinked,
            self.claims,
            self.bank.len(),
            &masks,
            &mut self.pre.clone(),
        )
        .unwrap();
        assert_ne!(bad.rounds, self.op.batch.rounds);
        println!(
            "matched {} ClaimBatch rounds and {} bank checks",
            r.len(),
            self.sparse.len() + 1
        );
    }
}

fn solve_bits(
    rhs: &[BinExt],
    extra: usize,
    column: impl Fn(usize) -> Vec<BinExt>,
) -> (Vec<BinExt>, Vec<u64>) {
    let n = rhs.len() * 5;
    let mut basis = vec![None::<Vec<u64>>; n * 64];
    let pack = |v: &[BinExt]| {
        let mut out: Vec<_> = v.iter().flat_map(|v| v.0.map(|x| x.0)).collect();
        out.resize(n * 2 + extra, 0);
        out
    };
    let eliminate = |v: &mut [u64], basis: &[Option<Vec<u64>>]| {
        for w in 0..n {
            while v[w] != 0 {
                let pivot = w * 64 + v[w].trailing_zeros() as usize;
                let Some(row) = &basis[pivot] else {
                    return Some(pivot);
                };
                for j in w..2 * n + extra {
                    v[j] ^= row[j];
                }
            }
        }
        None
    };
    let mut residual = pack(rhs);
    let mut rank = 0;
    let mut bank_rank = 0;
    for i in 0..(n + extra) * 64 {
        if i == n * 64 {
            bank_rank = rank;
        }
        if rank == n * 64 {
            break;
        }
        let mut v = pack(&column(i));
        v[n + i / 64] = 1 << (i % 64);
        if let Some(p) = eliminate(&mut v, &basis) {
            basis[p] = Some(v);
            rank += 1;
        }
    }
    let remaining = eliminate(&mut residual, &basis);
    println!(
        "late rows={} bank_rank={bank_rank} augmented_rank={rank} residual={remaining:?}",
        n * 64
    );
    assert!(remaining.is_none());
    assert_eq!(
        rank,
        n * 64,
        "test requires full row rank after kernel augmentation"
    );
    (
        residual[n..2 * n]
            .chunks_exact(5)
            .map(|v| BinExt(std::array::from_fn(|l| F(v[l]))))
            .collect(),
        residual[2 * n..].to_vec(),
    )
}
