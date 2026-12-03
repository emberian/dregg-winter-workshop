//! Degree-eight row sumcheck for the shared 256-column StepOp relation.
//! All coordinates (columns first, then steps, then signer slots) are little-endian.
use super::*;
use crate::sponge::{poseidon2_apply_me, poseidon2_apply_mi};
use crate::trace::{
    COL_PREV_STATE, COL_ST_IN, RowPublicEval, RowWeights, TraceField, eval_row_with_weights,
};
use crate::zk_hem::v2::protocol::{eq_table, evals_to_coeffs};

impl TraceField for E {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
    fn from_base(x: F) -> Self {
        Self::from_base(x)
    }
    fn from_u64(x: u64) -> Self {
        Self::from_u64(x)
    }
    fn mul_base_f(self, x: F) -> Self {
        self.mul_base(x)
    }
    fn sbox7(self) -> Self {
        let x2 = self.square();
        x2.square() * x2 * self
    }
    fn apply_me(st: &mut [Self; 12]) {
        linear_layer(st, poseidon2_apply_me);
    }
    fn apply_mi(st: &mut [Self; 12]) {
        linear_layer(st, poseidon2_apply_mi);
    }
}

// The two Goldilocks-linear maps act independently on each power-basis coordinate.
#[inline(always)]
fn linear_layer(st: &mut [E; 12], layer: impl Fn(&mut [F; 12])) {
    for i in 0..5 {
        let mut limbs = st.map(|x| x.0[i]);
        layer(&mut limbs);
        for (x, limb) in st.iter_mut().zip(limbs) {
            x.0[i] = limb;
        }
    }
}

const SEED: usize = NUM_TRACE_COLS;
const ROOT: usize = SEED + 4;
const MU: usize = ROOT + 4;
const STEP: usize = MU + 5;
const FIRST: usize = STEP + 1;
const LAST: usize = FIRST + 1;
const EQ: usize = LAST + 1;
const NOT_LAST: usize = EQ + 1;
const SHIFT: usize = NOT_LAST + 1;
const INACTIVE: usize = SHIFT + 1;
const SELECTORS: usize = INACTIVE + 1;
const INACTIVE_PINNED_COLS: usize = 12 + (NUM_TRACE_COLS - COL_PREV_STATE);

fn pow_u64(mut base: E, mut exp: u64) -> E {
    let mut acc = E::ONE;
    while exp != 0 {
        if exp & 1 != 0 {
            acc *= base;
        }
        base = base.square();
        exp >>= 1;
    }
    acc
}

fn build_inactive_weights(gamma: E, start_exp: usize) -> [E; INACTIVE_PINNED_COLS] {
    let mut cur = pow_u64(gamma, start_exp as u64);
    core::array::from_fn(|_| {
        let w = cur;
        cur *= gamma;
        w
    })
}

fn eval(
    c: &ShardCircuit,
    r: &[E],
    gamma: E,
    weights: &RowWeights<E>,
    inactive_weights: &[E; INACTIVE_PINNED_COLS],
) -> E {
    let active_eval = eval_row_with_weights(
        &c.unique_ops,
        r.first_chunk().unwrap(),
        &RowPublicEval {
            // Individual selectors in the packed table already include the active-slot factor.
            active_signer: E::ONE,
            pk_seed: *r[SEED..].first_chunk().unwrap(),
            pk_root: *r[ROOT..].first_chunk().unwrap(),
            mu: *r[MU..].first_chunk().unwrap(),
            gated_op_sels: &r[SELECTORS..],
            step_c0: r[STEP],
            is_row_first: r[FIRST],
            is_row_last: r[LAST],
            eq_tau: r[EQ],
            eq_not_last: r[NOT_LAST],
            shift_tau: r[SHIFT],
        },
        gamma,
        Some(weights),
    );
    // Pin all 138 non-S-box columns (`COL_ST_IN[0..12]` + `COL_PREV_STATE..NUM_TRACE_COLS`)
    // to zero on inactive padding slots; Group A Poseidon2 S-box equations then uniquely pin
    // `COL_SBOX_OUT[0..118]`. Degree in X is 1 (EQ) + 1 (INACTIVE) + 1 (col) = 3 <= 8.
    let mut inactive_acc = E::ZERO;
    for (&col, &w) in r[COL_ST_IN..COL_ST_IN + 12]
        .iter()
        .chain(&r[COL_PREV_STATE..NUM_TRACE_COLS])
        .zip(inactive_weights)
    {
        inactive_acc += w * col;
    }
    active_eval + r[EQ] * r[INACTIVE] * inactive_acc
}

fn challenges(st: &mut Statement) -> (Vec<E>, E) {
    let tau = (0..st.circuit.log_rows())
        .map(|_| st.transcript.squeeze_fp5(b"TAU"))
        .collect();
    (tau, st.transcript.squeeze_fp5(b"GAMMA"))
}

fn step_round(tr: &mut Transcript, poly: &[E; 9], claim: &mut E) -> Option<E> {
    if poly[0] + poly[1] != *claim {
        return None;
    }
    tr.absorb_fp5_slice(b"ROW_VALUES", poly);
    let r = tr.squeeze_fp5(b"ROW_POINT");
    *claim = pcs::eval_poly(&evals_to_coeffs(poly), [r])[0];
    Some(r)
}

fn col_claim(tr: &mut Transcript, cols: &[E; NUM_TRACE_COLS], rx: Vec<E>) -> (Vec<E>, E) {
    tr.absorb_fp5_slice(b"COLUMNS", cols);
    let mut point: Vec<_> = (0..crate::trace::LOG_TRACE_COLS)
        .map(|_| tr.squeeze_fp5(b"COLUMN_POINT"))
        .collect();
    let value = eq_table(&point)
        .into_iter()
        .zip(cols)
        .fold(E::ZERO, |a, (w, &x)| a + w * x);
    point.extend(rx);
    (point, value)
}

/// Split `data` into `per`-sized chunks claimed dynamically by scoped workers: a worker
/// descheduled by the OS delays only the chunk it holds. Falls back to a sequential loop
/// without `std` or when one chunk covers the data.
fn par_row_chunks<T: Send>(data: &mut [T], per: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    #[cfg(feature = "std")]
    if data.len() > per && crate::parallel_workers() > 1 {
        let workers = crate::parallel_workers().min(data.len().div_ceil(per));
        let queue = std::sync::Mutex::new((0usize, data.chunks_mut(per)));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let queue = &queue;
                let f = &f;
                crate::spawn_bounded(scope, move || loop {
                    let claimed = {
                        let mut guard = match queue.lock() {
                            Ok(guard) => guard,
                            Err(poisoned) => poisoned.into_inner(),
                        };
                        guard.1.next().map(|part| {
                            let off = guard.0;
                            guard.0 += per;
                            (off, part)
                        })
                    };
                    match claimed {
                        Some((off, part)) => f(off, part),
                        None => break,
                    }
                });
            }
        });
        return;
    }
    for (k, part) in data.chunks_mut(per).enumerate() {
        f(k * per, part);
    }
}

/// Map contiguous `0..pairs` ranges claimed dynamically over the available workers and reduce
/// the `[E; 9]` results. Extension-field addition is commutative, so any partitioning sums to
/// the same total as the sequential pass.
fn par_pair_evals(pairs: usize, eval_range: impl Fn(usize, usize) -> [E; 9] + Sync) -> [E; 9] {
    #[cfg(feature = "std")]
    {
        let workers = crate::parallel_workers().min(pairs.max(1));
        if workers > 1 {
            // Claims of a few pairs each keep the straggler share of a descheduled worker
            // small relative to the whole round.
            let claim = pairs.div_ceil(workers * 8).max(1);
            let next = core::sync::atomic::AtomicUsize::new(0);
            let f = &eval_range;
            let parts = std::thread::scope(|scope| {
                let jobs: Vec<_> = (0..workers)
                    .map(|_| {
                        let next = &next;
                        crate::spawn_bounded(scope, move || {
                            let mut acc = [E::ZERO; 9];
                            loop {
                                let lo =
                                    next.fetch_add(claim, core::sync::atomic::Ordering::Relaxed);
                                if lo >= pairs {
                                    break;
                                }
                                let part = f(lo, (lo + claim).min(pairs));
                                for (t, p) in acc.iter_mut().zip(part.iter()) {
                                    *t += *p;
                                }
                            }
                            acc
                        })
                    })
                    .collect();
                jobs.into_iter().map(crate::join_worker).collect::<Vec<_>>()
            });
            let mut total = [E::ZERO; 9];
            for part in &parts {
                for (t, p) in total.iter_mut().zip(part.iter()) {
                    *t += *p;
                }
            }
            return total;
        }
    }
    eval_range(0, pairs)
}

pub(super) fn prove(
    st: &mut Statement,
    rows: Vec<[F; NUM_TRACE_COLS]>,
    out: &mut Vec<u8>,
) -> Option<(Vec<E>, E)> {
    let (tau, gamma) = challenges(st);
    let eq = eq_table(&tau);
    let c = &st.circuit;
    let weights = RowWeights::new(&c.unique_ops, gamma);
    if weights.count() + INACTIVE_PINNED_COLS > 1 << 20 {
        return None;
    }
    let inactive_weights = build_inactive_weights(gamma, weights.count());
    let width = SELECTORS + c.unique_ops.len();
    let jobs = {
        #[cfg(feature = "std")]
        {
            crate::parallel_workers()
        }
        #[cfg(not(feature = "std"))]
        {
            1usize
        }
    };
    let mut table = vec![E::ZERO; rows.len() * width];
    {
        let signers = &st.signers;
        let per = rows.len().div_ceil(jobs.min(rows.len()).max(1) * 8) * width;
        par_row_chunks(&mut table, per, |off, part| {
            for (j, (r, cols)) in part.chunks_exact_mut(width).zip(&rows[off / width..]).enumerate()
            {
                let i = off / width + j;
                let step = i % c.rows_per_signer();
                r[..NUM_TRACE_COLS].copy_from_slice(&cols.map(E::from_base));
                if let Some(s) = signers.get(i / c.rows_per_signer()) {
                    r[SEED..ROOT].copy_from_slice(&s.pk.pk_seed.map(E::from_base));
                    r[ROOT..MU].copy_from_slice(&s.pk.pk_root.map(E::from_base));
                    r[MU..STEP].copy_from_slice(&s.mu.map(E::from_base));
                    r[SELECTORS + c.step_to_uid[step]] = E::ONE;
                } else {
                    r[INACTIVE] = E::ONE;
                }
                r[STEP] = E::from_base(c.step_c0_base[step]);
                r[FIRST] = E::from_u64((step == 0) as u64);
                r[LAST] = E::from_u64((step + 1 == c.rows_per_signer()) as u64);
                r[EQ] = eq[i];
                if i + 1 < eq.len() {
                    r[NOT_LAST] = eq[i];
                }
                if i > 0 {
                    r[SHIFT] = eq[i - 1];
                }
            }
        });
    }
    let mut claim = E::ZERO;
    let mut rx = Vec::with_capacity(tau.len());
    let _rounds = crate::profile::span("hqm2_rows_rounds");
    for _ in tau {
        let pairs = table.len() / (2 * width);
        // Eval pass: workers accumulate the nine round evaluations over contiguous pair
        // ranges of the immutable table.
        let table_ref = &table;
        let values = par_pair_evals(pairs, |lo, hi| {
            let mut acc = [E::ZERO; 9];
            let mut work = vec![E::ZERO; width];
            let mut delta = vec![E::ZERO; width];
            for i in lo..hi {
                let a = &table_ref[2 * i * width..(2 * i + 1) * width];
                let b = &table_ref[(2 * i + 1) * width..(2 * i + 2) * width];
                work.copy_from_slice(a);
                for ((d, &lo), &hi) in delta.iter_mut().zip(a).zip(b) {
                    *d = hi - lo;
                }
                for v in &mut acc {
                    *v += eval(c, &work, gamma, &weights, &inactive_weights);
                    for (x, &d) in work.iter_mut().zip(&delta) {
                        *x += d;
                    }
                }
            }
            acc
        });
        write_es(out, &values);
        let r = step_round(&mut st.transcript, &values, &mut claim)?;
        rx.push(r);
        // Fold pass: pair `i` of the old table becomes block `i` of a fresh half-size table
        // (`lo + r * (hi - lo)`), so workers own disjoint output ranges.
        let mut next = vec![E::ZERO; pairs * width];
        let table_ref = &table;
        let per = pairs.div_ceil(jobs.min(pairs).max(1) * 8).max(1) * width;
        par_row_chunks(&mut next, per, |off, part| {
            for (j, slot) in part.chunks_exact_mut(width).enumerate() {
                let i = off / width + j;
                let a = &table_ref[2 * i * width..(2 * i + 1) * width];
                let b = &table_ref[(2 * i + 1) * width..(2 * i + 2) * width];
                for ((o, &lo), &hi) in slot.iter_mut().zip(a).zip(b) {
                    *o = lo + r * (hi - lo);
                }
            }
        });
        table = next;
    }
    if eval(c, &table, gamma, &weights, &inactive_weights) != claim {
        return None;
    }
    let cols = table.first_chunk()?;
    write_es(out, cols);
    Some(col_claim(&mut st.transcript, cols, rx))
}

const ROW_INTERP_WEIGHTS: [F; 9] = [
    F::from_u64_reduced(877_958_875_724_369_725),
    F::from_u64_reduced(11_423_073_063_619_626_521),
    F::from_u64_reduced(6_136_104_450_867_767_979),
    F::from_u64_reduced(6_174_535_167_679_048_363),
    F::from_u64_reduced(6_116_889_092_462_127_787),
    F::from_u64_reduced(6_174_535_167_679_048_363),
    F::from_u64_reduced(6_136_104_450_867_767_979),
    F::from_u64_reduced(11_423_073_063_619_626_521),
    F::from_u64_reduced(877_958_875_724_369_725),
];

#[inline]
fn verify_row_round_fast(bytes: &[u8; 360], claim: E, challenge: E) -> Option<E> {
    let mut round = bytes.as_slice();
    let first = read_e(&mut round)?;
    let second = read_e(&mut round)?;
    if first + second != claim {
        return None;
    }
    let f0 = challenge;
    let f1 = challenge - E::ONE;
    let mut sum = f1.mul_add(first.mul_base(ROW_INTERP_WEIGHTS[0]), f0 * second.mul_base(ROW_INTERP_WEIGHTS[1]));
    let mut product = f0 * f1;
    for (i, &weight) in ROW_INTERP_WEIGHTS.iter().enumerate().skip(2) {
        let value = read_e(&mut round)?;
        let factor = challenge - E::from_u64(i as u64);
        sum = factor.mul_add(sum, product * value.mul_base(weight));
        if i + 1 < ROW_INTERP_WEIGHTS.len() {
            product *= factor;
        }
    }
    Some(sum)
}

pub(super) fn verify(st: &mut Statement, input: &mut &[u8]) -> Option<((Vec<E>, E), E)> {
    let (tau, gamma) = challenges(st);
    let c = &st.circuit;
    let weights = RowWeights::new(&c.unique_ops, gamma);
    if weights.count() + INACTIVE_PINNED_COLS > 1 << 20 || tau.len() > 20 {
        return None;
    }
    let inactive_weights = build_inactive_weights(gamma, weights.count());
    let round_bytes = input.split_off(..360 * tau.len())?;
    let mut rx = Vec::with_capacity(tau.len());
    let mut claim = E::ZERO;
    for bytes in round_bytes.as_chunks::<360>().0 {
        st.transcript.absorb(b"ROW_VALUES", bytes);
        let r = st.transcript.squeeze_fp5(b"ROW_POINT");
        claim = verify_row_round_fast(bytes, claim, r)?;
        rx.push(r);
    }
    let cols = read_es::<NUM_TRACE_COLS>(input)?;
    let mut row = vec![E::ZERO; SELECTORS + c.unique_ops.len()];
    row[..NUM_TRACE_COLS].copy_from_slice(&cols);
    let (local, slots) = rx.split_at(c.log_local());
    let steps = eq_table(local);
    row[FIRST] = steps[0];
    row[LAST] = *steps.last()?;
    let mut active = E::ZERO;
    for (s, w) in st.signers.iter().zip(eq_table(slots)) {
        active += w;
        for (j, &v) in
            s.pk.pk_seed
                .iter()
                .chain(&s.pk.pk_root)
                .chain(&s.mu)
                .enumerate()
        {
            row[SEED + j] += w.mul_base(v);
        }
    }
    row[INACTIVE] = E::ONE - active;
    for (i, w) in steps.into_iter().enumerate() {
        row[STEP] += w.mul_base(c.step_c0_base[i]);
        row[SELECTORS + c.step_to_uid[i]] += active * w;
    }
    // Simultaneously evaluate equality and the one-step carry bus. On the Boolean cube
    // shift(t,x) is eq(t,x-1) for x>0, and zero for x=0.
    let (mut eq, mut carry, mut shift, mut last) = (E::ONE, E::ONE, E::ZERO, E::ONE);
    for (&t, &x) in tau.iter().zip(&rx) {
        let same = t * x + (E::ONE - t) * (E::ONE - x);
        shift = shift * same + carry * (E::ONE - t) * x;
        carry *= t * (E::ONE - x);
        last *= t * x;
        eq *= same;
    }
    row[EQ] = eq;
    row[NOT_LAST] = eq - last;
    row[SHIFT] = shift;
    if !qsag_whir_verified::verify_ood_pin_eq_fp5(
        eval(c, &row, gamma, &weights, &inactive_weights).to_verified(),
        claim.to_verified(),
    ) {
        return None;
    }
    Some((col_claim(&mut st.transcript, &cols, rx), claim))
}
