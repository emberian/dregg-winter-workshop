//! Constrain a child's codeword lookup: an address of `address_bits` bits
//! selects five limbs in one operation. The arena packs each tuple into
//! eight words, whereas the query table uses word five for the binary
//! address digits. The caller records the Slab run counter and lifts both
//! output claims.
//!
//! Two shapes are replayed: 13 address bits with 2^7 reads (the final
//! codeword of one child) and 14 address bits with 2^8 reads (the final
//! codewords of a Join key's two children in one arena). A product round
//! has `address_bits + 1` messages, so it is interpolated on the
//! `address_bits + 2` additive nodes x0, x1, ...: at 14 bits the sixteen
//! nodes form eight pairs (x, x+1); at 13 bits the last node x14 has no
//! partner. [`TupleLookup::record`] returns an error for any other shape,
//! and [`TupleLookup::regions`] and [`segment_vars`] panic on one.
use super::lookup::{Gates, Tape, at, execute, one, put, read};
use crate::gadgets::fill_sumcheck_deg2_lagrange;
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use dsig_binfield::BinExt as E;
use dsig_field::Field;
use dsig_slab::{SegId, SelfShoutProof};

const BITS: usize = 6;
const LIMBS: usize = 5;
const W: usize = 3;
const COL: usize = BITS + W;
/// `(address_bits, read_bits)` of every supported lookup.
const SHAPES: [(usize, usize); 2] = [(13, 7), (14, 8)];

/// Variables of the lookup segment: 19 for `(13, 7)`, 20 for `(14, 8)`.
/// The segment holds the slots of [`Shape`] and the end-check gates
/// after them, rounded up to a power of two.
///
/// # Panics
/// On a shape other than `(13, 7)` and `(14, 8)`.
pub fn segment_vars(address_bits: usize, read_bits: usize) -> usize {
    Shape::new(address_bits, read_bits)
        .expect("tuple lookup shape")
        .vars()
}

// The quadratic reductions use eight slots per lane. The product chain
// uses at most 64, so it begins at the next 64-slot boundary. The
// scalars follow its last claim lane, then the end-check gates.
const ADDRESS: usize = 0;

#[derive(Clone, Copy, Debug)]
struct Shape {
    k: usize,
    n: usize,
}

impl Shape {
    fn new(k: usize, n: usize) -> Option<Self> {
        SHAPES.contains(&(k, n)).then_some(Self { k, n })
    }
    fn q(self) -> usize {
        COL + self.n
    }
    fn linear(self) -> usize {
        ADDRESS + self.k + 1
    }
    fn prod(self) -> usize {
        (self.linear() + self.q() + 1).div_ceil(8)
    }
    fn tau_j(self) -> usize {
        (self.prod() + self.n + 1) * 64
    }
    fn tau_w(self) -> usize {
        self.tau_j() + BITS
    }
    fn tau_i(self) -> usize {
        self.tau_w() + W
    }
    fn read(self) -> usize {
        self.tau_i() + self.n
    }
    fn table(self) -> usize {
        self.read() + 1
    }
    fn eval(self) -> usize {
        self.table() + 1
    }
    fn digits(self) -> usize {
        self.eval() + 1
    }
    fn gamma(self) -> usize {
        self.digits() + self.k
    }
    fn value(self) -> usize {
        self.gamma() + 1
    }
    fn r_i(self, i: usize) -> usize {
        (self.prod() + i) * 64 + 1
    }
    fn rho(self, i: usize) -> usize {
        (self.linear() + i) * 8 + 3
    }
    fn vars(self) -> usize {
        let end = endpoints(&mut Region::new(SegId(0), 0, 6), self);
        9 + end.next_power_of_two().trailing_zeros() as usize
    }
}

fn r_k(i: usize) -> usize {
    (ADDRESS + i) * 8 + 3
}

/// The in-circuit verifier of one `SelfShoutCo::new_tuple(layout, "tuples",
/// "reads", address_bits, read_bits, 6, 5, ShoutDigitBase::Base2)` proof,
/// in segment `seg` of [`segment_vars`] variables.
#[derive(Clone, Copy, Debug)]
pub struct TupleLookup {
    pub seg: SegId,
    pub arena: SegId,
    pub queries: SegId,
    address_bits: usize,
    read_bits: usize,
}

impl TupleLookup {
    pub fn new(
        seg: SegId,
        arena: SegId,
        queries: SegId,
        address_bits: usize,
        read_bits: usize,
    ) -> Self {
        Self {
            seg,
            arena,
            queries,
            address_bits,
            read_bits,
        }
    }

    fn shape(&self) -> Shape {
        Shape::new(self.address_bits, self.read_bits).expect("tuple lookup shape")
    }

    /// Segment-relative extension slots, arena then reads. The arena point
    /// has 6 + 3 + `address_bits` coordinates, the reads point
    /// 6 + 3 + `read_bits`.
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        let s = self.shape();
        [
            ((s.tau_j()..s.tau_i()).chain((0..s.k).map(r_k)).collect(), s.table()),
            ((0..s.q()).map(|i| s.rho(i)).collect(), s.value()),
        ]
    }

    /// # Panics
    /// On a shape other than `(13, 7)` and `(14, 8)`.
    pub fn regions(&self) -> Vec<Region> {
        let s = self.shape();
        let vars = s.vars();
        let mut chains = Region::new(self.seg, vars - 12, 3);
        crate::lean_piece::deg2l_chain(&mut chains, ADDRESS, s.k).expect("Dsig.Sheetpan.Chain.deg2l at the address rounds");
        crate::lean_piece::deg2l_chain(&mut chains, s.linear(), s.q())
            .expect("Dsig.Sheetpan.Chain.deg2l at the linear rounds");
        let mut core = Region::new(self.seg, vars - 15, 6);
        core.tail_lane_end = 0; // chains already covers the whole segment
        product_chain(&mut core, s);
        endpoints(&mut core, s);
        vec![chains, core]
    }

    /// Emit the same absorb/squeeze schedule as SelfShoutCo::verify_in.
    /// Invalid arithmetic still yields an assignment for the enclosing proof.
    /// An unsupported shape or a proof of another shape is an error before
    /// anything is absorbed.
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &SelfShoutProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        let Some(s) = Shape::new(self.address_bits, self.read_bits) else {
            return Err("unsupported tuple lookup shape");
        };
        let (k, n) = (s.k, s.n);
        if words.len() != 1 << (s.vars() - 6)
            || proof.one_hot.is_some()
            || proof.prod_finals.len() != k
            || [
                (&proof.k_rounds, k, 2),
                (&proof.prod_rounds, n, k + 1),
                (&proof.lin_rounds, s.q(), 2),
            ]
            .into_iter()
            .any(|(rows, n, d)| rows.len() != n || rows.iter().any(|row| row.len() != d))
        {
            return Err("tuple lookup shape");
        }
        words.fill(0);
        rec.absorb_const_small(&[2, k as u8, n as u8, BITS as u8]);
        rec.absorb_const_words(&[LIMBS as u64, self.arena.0 as u64, self.queries.0 as u64]);
        let mut t = Tape {
            seg: self.seg,
            rec,
            dst,
            w: words,
        };
        for i in s.tau_j()..s.read() {
            t.draw(i);
        }
        t.send(s.read(), &[proof.read]);
        let rk = t.rounds(&proof.k_rounds, r_k);
        t.send(s.table(), &[proof.t_val, proof.e_val]);
        for (i, msg) in proof.prod_rounds.iter().enumerate() {
            t.send(s.r_i(i) + 1, msg);
            t.draw(s.r_i(i));
        }
        t.send(s.digits(), &proof.prod_finals);
        t.draw(s.gamma());
        let rq = t.rounds(&proof.lin_rounds, |i| s.rho(i));
        t.send(s.value(), &[proof.value]);

        fill_sumcheck_deg2_lagrange(words, ADDRESS, proof.read, &proof.k_rounds, &rk);
        put(words, s.prod() * 64, proof.e_val);
        let mut core = Region::new(self.seg, s.vars() - 15, 6);
        product_chain(&mut core, s);
        for lane in s.prod()..s.prod() + n {
            execute(&core, words, lane);
        }
        core.rows.clear();
        endpoints(&mut core, s);
        execute(&core, words, 0);
        let target = read(words, s.linear() * 8);
        fill_sumcheck_deg2_lagrange(words, s.linear(), target, &proof.lin_rounds, &rq);
        Ok(())
    }
}

// Pair interpolation on the k + 2 additive nodes of a degree k + 1 round.
// Each q[i] vanishes at a pair (x,x+1); at k = 13, q[7] vanishes only at
// x14, which has no partner x15. The product tree computes the eight
// complements in 18 multiplications. Only public, nonzero node
// differences are inverted, even if r is a node. The chain takes all 64
// slots at k = 13 and 59 at k = 14.
fn product_chain(reg: &mut Region, s: Shape) {
    let (prod, n) = (s.prod(), s.n);
    let single = s.k == 13;
    let mut next = 2 + s.k + 1;
    let mut mul = |a: L, b: L| {
        let v = L::same(next as u32);
        reg.push_mul(prod, n, a, b, v.clone());
        next += 1;
        v
    };
    let x: [E; 8] = std::array::from_fn(|i| E::domain_node((2 * i) as u64));
    let c = x.map(|v| v.square() ^ v);
    let mut q = c.map(|v| L::same(1).with_term(T::same_frob(1, 1)).with_const(v));
    if single {
        q[7] = L::same(1).with_const(x[7]);
    }
    let pairs: [L; 4] = std::array::from_fn(|i| mul(q[2 * i].clone(), q[2 * i + 1].clone()));
    let halves: [L; 2] =
        std::array::from_fn(|i| mul(pairs[2 * i].clone(), pairs[2 * i + 1].clone()));
    let rest: [L; 4] =
        std::array::from_fn(|i| mul(pairs[i ^ 1].clone(), halves[(i / 2) ^ 1].clone()));
    let y = |i: usize| match i {
        0 => L::same(2),
        1 => L::same(0).with_same(2),
        _ => L::same((i + 1) as u32),
    };
    let mut total = L::zero();
    for i in 0..8 {
        let denom = (0..8)
            .filter(|&j| j != i)
            .fold(E::ONE, |a, j| a * (c[i] ^ c[j]));
        let inv = denom.inverse();
        let line = if !single {
            // The line through both nodes of the pair, then the scale.
            let slope = y(2 * i).xor_with(&y(2 * i + 1));
            let line = y(2 * i).xor_with(&mul(slope, L::same(1).with_const(x[i])));
            mul(line, L::constant(inv))
        } else if i == 7 {
            mul(y(14), L::constant(inv))
        } else {
            // Cancel the nonexistent x15 from each endpoint denominator.
            let delta = x[i] ^ x[7];
            let lo = mul(y(2 * i), L::constant((delta ^ E::ONE) * inv));
            let hi = mul(y(2 * i + 1), L::constant(delta * inv));
            lo.xor_with(&mul(lo.xor_with(&hi), L::same(1).with_const(x[i])))
        };
        let other = mul(q[i ^ 1].clone(), rest[i / 2].clone());
        total = total.xor_with(&mul(line, other));
    }
    assert!(next <= 64);
    reg.push_mul(
        prod,
        n,
        total,
        one(),
        L::zero().with_term(T::shifted(0, 0, 1)),
    );
}

/// The end checks; returns one past the last gate slot.
fn endpoints(reg: &mut Region, s: Shape) -> usize {
    let (k, n) = (s.k, s.n);
    let mut g = Gates {
        reg,
        next: s.value() + 1,
    };
    g.check(ADDRESS * 8, at(s.read()));
    let te = g.mul(at(s.table()), at(s.eval()));
    g.check((ADDRESS + k) * 8, te);
    g.check(s.prod() * 64, at(s.eval()));
    let mut prod = g.eq(n, |i| s.tau_i() + i, |i| s.r_i(i));
    for i in 0..k {
        prod = g.mul(prod, at(s.digits() + i));
    }
    g.check((s.prod() + n) * 64, prod);

    // Binary digit m contributes gamma^(m+1) (p_m + 1 + r_k[m]).
    let digit = |i| at(s.digits() + i).xor_with(&at(r_k(i))).with_const(E::ONE);
    let mut target = digit(k - 1);
    for i in (0..k - 1).rev() {
        target = digit(i).xor_with(&g.mul(at(s.gamma()), target));
    }
    let target = at(s.read()).xor_with(&g.mul(at(s.gamma()), target));
    g.reg.push_mul(0, 1, target, one(), at(s.linear() * 8));

    // Factor the first 320 columns as bit equality times the dot product
    // over exactly five tuple coordinates. Word five is the address word.
    let rho = |i| s.rho(i);
    let row = |i| s.rho(COL + i);
    let read_row = g.eq(n, |i| s.tau_i() + i, row);
    let bit = g.eq(BITS, |i| s.tau_j() + i, rho);
    let tuple = g.table(W, |i| s.tau_w() + i);
    let word = g.table(W, |i| rho(BITS + i));
    let mut active = L::zero();
    for w in 0..LIMBS {
        active = active.xor_with(&g.mul(tuple[w].clone(), word[w].clone()));
    }
    let value = g.mul(read_row, bit);
    let value = g.mul(value, active);

    // Only columns 320..320 + k have nonzero digit weights. Upper bit
    // coordinates 4 and 5 are both zero on these columns, as k <= 16.
    let low = g.table(4, rho);
    let mut digits = low[k - 1].clone();
    for i in (0..k - 1).rev() {
        digits = low[i].xor_with(&g.mul(at(s.gamma()), digits));
    }
    digits = g.mul(at(s.gamma()), digits);
    for i in 4..BITS {
        digits = g.mul(at(rho(i)).with_const(E::ONE), digits);
    }
    digits = g.mul(word[LIMBS].clone(), digits);
    let address = g.eq(n, |i| s.r_i(i), row);
    let weight = value.xor_with(&g.mul(address, digits));
    let expected = g.mul(at(s.value()), weight);
    g.check((s.linear() + s.q()) * 8, expected);
    g.next
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::wrap::opening::empty;
    use dsig_binfield::{BinTranscript, GF2_64};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, CoProver, CoVerifier, Layout, SelfShoutCo, ShoutDigitBase};

    fn shapes() -> impl Iterator<Item = Shape> {
        SHAPES.into_iter().map(|(k, n)| Shape::new(k, n).unwrap())
    }

    /// The (13, 7) slots are those of the fixed-shape verifier this one
    /// replaced, so keys built on it keep their digests.
    #[test]
    fn tuple_lookup_slots() {
        let s = Shape::new(13, 7).unwrap();
        assert_eq!(
            [s.linear(), s.prod(), s.tau_j(), s.read(), s.value()],
            [14, 4, 768, 784, 801]
        );
        assert_eq!(endpoints(&mut Region::new(SegId(0), 0, 6), s), 910);
        assert_eq!(segment_vars(13, 7), 19);
        assert_eq!(segment_vars(14, 8), 20);
        assert!(Shape::new(14, 7).is_none() && Shape::new(15, 8).is_none());
    }

    #[test]
    fn tuple_product_round_at_every_node() {
        let mut rng = XofRng::from_seed([43; 32]);
        let mut random = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
        for s in shapes() {
            let vars = s.vars();
            let degree = s.k + 1;
            let mut reg = Region::new(SegId(0), vars - 15, 6);
            product_chain(&mut reg, s);
            for first in [0, s.n, degree] {
                let mut words = vec![0; 1 << (vars - 6)];
                let mut claim = random();
                put(&mut words, s.prod() * 64, claim);
                for i in 0..s.n {
                    let r = if first + i <= degree {
                        E::domain_node((first + i) as u64)
                    } else {
                        random()
                    };
                    let msg: Vec<E> = (0..degree).map(|_| random()).collect();
                    put(&mut words, s.r_i(i), r);
                    for (j, &x) in msg.iter().enumerate() {
                        put(&mut words, s.r_i(i) + 1 + j, x);
                    }
                    execute(&reg, &mut words, s.prod() + i);
                    claim = dsig_field::sumcheck::reduce_round(claim, &msg, degree, r).unwrap();
                    assert_eq!(read(&words, (s.prod() + i + 1) * 64), claim);
                }
                reg.check_witness(&words).unwrap();
            }
        }
    }

    #[test]
    fn tuple_lookup_matches_native() {
        for s in shapes() {
            matches_native(s);
        }
    }

    fn matches_native(s: Shape) {
        let (k, n) = (s.k, s.n);
        let label = b"tuple-lookup-test";
        let mut rng = XofRng::from_seed([47; 32]);
        let base = ShoutDigitBase::Base2;
        let child = Layout::new(&[
            ("head", 17),
            ("tuples", SelfShoutCo::tuple_arena_vars(k, BITS, LIMBS)),
            ("reads", SelfShoutCo::tuple_query_vars(k, n, BITS, LIMBS, base)),
        ])
        .unwrap();
        let co = SelfShoutCo::new_tuple(&child, "tuples", "reads", k, n, BITS, LIMBS, base).unwrap();
        let mut table = vec![0; child.words()];
        let arena: Vec<_> = (0..LIMBS << k).map(|_| rng.next_u64()).collect();
        co.fill_tuple_arena(&child, &arena, &mut table);
        let queries: Vec<_> = (0..1usize << n)
            .map(|i| {
                let addr = match i % 4 {
                    0 => 0,
                    1 => (1 << k) - 1,
                    _ => rng.next_u64() as usize & ((1 << k) - 1),
                };
                (addr, &arena[addr * LIMBS..(addr + 1) * LIMBS])
            })
            .collect();
        co.fill_tuple_queries(&child, &queries, &mut table);
        // Include nonzero auxiliary words beyond the lookup's live columns.
        let q = child.word_range(co.query_seg).start;
        for i in 0..1 << n {
            table[q + 8 * i + 6] = rng.next_u64();
        }
        let (proof, claims) = co
            .prove(
                &Bits {
                    layout: &child,
                    words: &table,
                },
                &mut rng,
                &mut BinTranscript::new(label),
            )
            .unwrap();
        let mut native = BinTranscript::new(label);
        assert_eq!(claims, co.verify(&child, &proof, &mut native).unwrap());

        let layout = Layout::new(&[("lookup", segment_vars(k, n))]).unwrap();
        let lookup = TupleLookup::new(
            layout.id("lookup").unwrap(),
            co.arena_seg,
            co.query_seg,
            k,
            n,
        );
        let mut spec = empty();
        spec.binext_regions = lookup.regions();
        spec.validate(&layout).unwrap();
        let valid = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &[],
            )
            .is_ok()
        };
        let mut rec = TranscriptRecorder::new(label);
        let mut dst = vec![];
        let mut words = vec![0; layout.words()];
        lookup
            .record(&mut rec, &mut dst, &proof, &mut words)
            .unwrap();
        assert!(valid(&words));
        assert_eq!(rec.challenge_ext().0, native.challenge_ext());
        assert_eq!(dst.len(), s.read() - s.tau_j() + k + n + 1 + s.q());
        for (j, ((coords, value), seg)) in lookup
            .boundary_slots()
            .into_iter()
            .zip([co.arena_seg, co.query_seg])
            .enumerate()
        {
            assert_eq!(coords.len(), COL + if j == 0 { k } else { n });
            let point = coords.iter().map(|&i| read(&words, i)).collect::<Vec<_>>();
            assert_eq!((child.lift(seg, &point), read(&words, value)), claims[j]);
        }
        for i in (s.tau_j()..=s.value())
            .chain((0..k).map(r_k))
            .chain((0..n).map(|i| s.r_i(i)))
            .chain((0..s.q()).map(|i| s.rho(i)))
        {
            words[i * 8] ^= 1;
            assert!(!valid(&words), "unbound slot {i}");
            words[i * 8] ^= 1;
        }

        let changes: [fn(&mut SelfShoutProof); 8] = [
            |p: &mut SelfShoutProof| p.read ^= E::ONE,
            |p: &mut SelfShoutProof| p.k_rounds.last_mut().unwrap()[1] ^= E::ONE,
            |p: &mut SelfShoutProof| p.t_val ^= E::ONE,
            |p: &mut SelfShoutProof| p.prod_rounds[0][0] ^= E::ONE,
            |p: &mut SelfShoutProof| {
                *p.prod_rounds.last_mut().unwrap().last_mut().unwrap() ^= E::ONE
            },
            |p: &mut SelfShoutProof| *p.prod_finals.last_mut().unwrap() ^= E::ONE,
            |p: &mut SelfShoutProof| p.lin_rounds.last_mut().unwrap()[0] ^= E::ONE,
            |p: &mut SelfShoutProof| p.value ^= E::ONE,
        ];
        for (c, change) in changes.into_iter().enumerate() {
            let mut changed = proof.clone();
            change(&mut changed);
            assert!(
                co.verify(&child, &changed, &mut BinTranscript::new(label))
                    .is_err(),
                "change {c}"
            );
            lookup
                .record(
                    &mut TranscriptRecorder::new(label),
                    &mut vec![],
                    &changed,
                    &mut words,
                )
                .unwrap();
            assert!(!valid(&words), "change {c}");
        }

        // Shape errors leave the shared transcript untouched.
        let mut short = proof.clone();
        short.prod_rounds.last_mut().unwrap().pop();
        let other = TupleLookup::new(lookup.seg, lookup.arena, lookup.queries, k + 1, n);
        for (l, p) in [(lookup, &short), (other, &proof)] {
            let mut rec = TranscriptRecorder::new(label);
            let mut dst = vec![];
            assert!(l.record(&mut rec, &mut dst, p, &mut words).is_err());
            assert!(dst.is_empty());
            assert_eq!(
                rec.challenge_ext().0,
                BinTranscript::new(label).challenge_ext()
            );
        }
    }
}
