//! Constrain the SFQ1 codeword lookup: a 13-bit address selects five
//! limbs in one operation. The arena packs each tuple into eight words,
//! whereas the query table uses word five for 13 binary address digits.
//! The caller records the Slab run counter and lifts both output claims.
use super::lookup::{Gates, Tape, at, execute, one, put, read};
use crate::gadgets::{emit_sumcheck_deg2_lagrange_rows, fill_sumcheck_deg2_lagrange};
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region, RowBinExtTerm as T};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use dsig_binfield::BinExt as E;
use dsig_field::Field;
use dsig_slab::{SegId, SelfShoutProof};

pub const SEGMENT_VARS: usize = 19;
const K: usize = 13;
const N: usize = 7;
const BITS: usize = 6;
const LIMBS: usize = 5;
const W: usize = 3;
const COL: usize = BITS + W;
const Q: usize = COL + N;

// The quadratic reductions use eight slots per lane. The product
// chain uses exactly 64, so begin it at the next 64-slot boundary.
const ADDRESS: usize = 0;
const LINEAR: usize = ADDRESS + K + 1;
const PROD: usize = (LINEAR + Q + 1).div_ceil(8);
const TAU_J: usize = (PROD + N + 1) * 64;
const TAU_W: usize = TAU_J + BITS;
const TAU_I: usize = TAU_W + W;
const READ: usize = TAU_I + N;
const TABLE: usize = READ + 1;
const EVAL: usize = TABLE + 1;
const DIGITS: usize = EVAL + 1;
const GAMMA: usize = DIGITS + K;
const VALUE: usize = GAMMA + 1;

fn r_k(i: usize) -> usize {
    (ADDRESS + i) * 8 + 3
}
fn r_i(i: usize) -> usize {
    (PROD + i) * 64 + 1
}
fn rho(i: usize) -> usize {
    (LINEAR + i) * 8 + 3
}

#[derive(Clone, Copy, Debug)]
pub struct TupleLookup {
    pub seg: SegId,
    pub arena: SegId,
    pub queries: SegId,
}

impl TupleLookup {
    /// Segment-relative extension slots. Ordered as arena (22), then reads (16).
    pub fn boundary_slots(&self) -> [(Vec<usize>, usize); 2] {
        [
            ((TAU_J..TAU_I).chain((0..K).map(r_k)).collect(), TABLE),
            ((0..Q).map(rho).collect(), VALUE),
        ]
    }

    pub fn regions(&self) -> Vec<Region> {
        let mut chains = Region::new(self.seg, SEGMENT_VARS - 12, 3);
        emit_sumcheck_deg2_lagrange_rows(&mut chains, ADDRESS, K);
        emit_sumcheck_deg2_lagrange_rows(&mut chains, LINEAR, Q);
        let mut core = Region::new(self.seg, SEGMENT_VARS - 15, 6);
        core.tail_lane_end = 0; // chains already covers the whole segment
        product_chain(&mut core);
        endpoints(&mut core);
        vec![chains, core]
    }

    /// Emit the same absorb/squeeze schedule as SelfShoutCo::verify_in.
    /// Invalid arithmetic still yields an assignment for the enclosing proof.
    pub fn record(
        &self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
        proof: &SelfShoutProof,
        words: &mut [u64],
    ) -> Result<(), &'static str> {
        if words.len() != 1 << (SEGMENT_VARS - 6)
            || proof.one_hot.is_some()
            || proof.prod_finals.len() != K
            || [
                (&proof.k_rounds, K, 2),
                (&proof.prod_rounds, N, K + 1),
                (&proof.lin_rounds, Q, 2),
            ]
            .into_iter()
            .any(|(rows, n, d)| rows.len() != n || rows.iter().any(|row| row.len() != d))
        {
            return Err("SFQ1 tuple lookup shape");
        }
        words.fill(0);
        rec.absorb_const_small(&[2, K as u8, N as u8, BITS as u8]);
        rec.absorb_const_words(&[LIMBS as u64, self.arena.0 as u64, self.queries.0 as u64]);
        let mut t = Tape {
            seg: self.seg,
            rec,
            dst,
            w: words,
        };
        for i in TAU_J..READ {
            t.draw(i);
        }
        t.send(READ, &[proof.read]);
        let rk = t.rounds(&proof.k_rounds, r_k);
        t.send(TABLE, &[proof.t_val, proof.e_val]);
        for (i, msg) in proof.prod_rounds.iter().enumerate() {
            t.send(r_i(i) + 1, msg);
            t.draw(r_i(i));
        }
        t.send(DIGITS, &proof.prod_finals);
        t.draw(GAMMA);
        let rq = t.rounds(&proof.lin_rounds, rho);
        t.send(VALUE, &[proof.value]);

        fill_sumcheck_deg2_lagrange(words, ADDRESS, proof.read, &proof.k_rounds, &rk);
        put(words, PROD * 64, proof.e_val);
        let mut core = Region::new(self.seg, SEGMENT_VARS - 15, 6);
        product_chain(&mut core);
        for lane in PROD..PROD + N {
            execute(&core, words, lane);
        }
        core.rows.clear();
        endpoints(&mut core);
        execute(&core, words, 0);
        let target = read(words, LINEAR * 8);
        fill_sumcheck_deg2_lagrange(words, LINEAR, target, &proof.lin_rounds, &rq);
        Ok(())
    }
}

// Pair interpolation on the 15 additive nodes. Each q[i] vanishes at a
// pair (x,x+1), except q[7] which vanishes only at x14. The product tree
// computes the eight complements in 18 multiplications. Only public,
// nonzero node differences are inverted, even if r is a node.
fn product_chain(reg: &mut Region) {
    let mut next = 2 + K + 1;
    let mut mul = |a: L, b: L| {
        let v = L::same(next as u32);
        reg.push_mul(PROD, N, a, b, v.clone());
        next += 1;
        v
    };
    let x: [E; 8] = std::array::from_fn(|i| E::domain_node((2 * i) as u64));
    let c = x.map(|v| v.square() ^ v);
    let mut q = c.map(|v| L::same(1).with_term(T::same_frob(1, 1)).with_const(v));
    q[7] = L::same(1).with_const(x[7]);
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
        let line = if i == 7 {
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
    assert_eq!(next, 64);
    reg.push_mul(
        PROD,
        N,
        total,
        one(),
        L::zero().with_term(T::shifted(0, 0, 1)),
    );
}

fn endpoints(reg: &mut Region) {
    let mut g = Gates {
        reg,
        next: VALUE + 1,
    };
    g.check(ADDRESS * 8, at(READ));
    let te = g.mul(at(TABLE), at(EVAL));
    g.check((ADDRESS + K) * 8, te);
    g.check(PROD * 64, at(EVAL));
    let mut prod = g.eq(N, |i| TAU_I + i, r_i);
    for i in 0..K {
        prod = g.mul(prod, at(DIGITS + i));
    }
    g.check((PROD + N) * 64, prod);

    // Binary digit m contributes gamma^(m+1) (p_m + 1 + r_k[m]).
    let digit = |i| at(DIGITS + i).xor_with(&at(r_k(i))).with_const(E::ONE);
    let mut target = digit(K - 1);
    for i in (0..K - 1).rev() {
        target = digit(i).xor_with(&g.mul(at(GAMMA), target));
    }
    let target = at(READ).xor_with(&g.mul(at(GAMMA), target));
    g.reg.push_mul(0, 1, target, one(), at(LINEAR * 8));

    // Factor the first 320 columns as bit equality times the dot product
    // over exactly five tuple coordinates. Word five is the address word.
    let row = |i| rho(COL + i);
    let read_row = g.eq(N, |i| TAU_I + i, row);
    let bit = g.eq(BITS, |i| TAU_J + i, rho);
    let tuple = g.table(W, |i| TAU_W + i);
    let word = g.table(W, |i| rho(BITS + i));
    let mut active = L::zero();
    for w in 0..LIMBS {
        active = active.xor_with(&g.mul(tuple[w].clone(), word[w].clone()));
    }
    let value = g.mul(read_row, bit);
    let value = g.mul(value, active);

    // Only columns 320..333 have nonzero digit weights. Upper bit
    // coordinates 4 and 5 are both zero on these thirteen columns.
    let low = g.table(4, rho);
    let mut digits = low[K - 1].clone();
    for i in (0..K - 1).rev() {
        digits = low[i].xor_with(&g.mul(at(GAMMA), digits));
    }
    digits = g.mul(at(GAMMA), digits);
    for i in 4..BITS {
        digits = g.mul(at(rho(i)).with_const(E::ONE), digits);
    }
    digits = g.mul(word[LIMBS].clone(), digits);
    let address = g.eq(N, r_i, row);
    let weight = value.xor_with(&g.mul(address, digits));
    let expected = g.mul(at(VALUE), weight);
    g.check((LINEAR + Q) * 8, expected);
    assert!(g.next <= 1 << (SEGMENT_VARS - 9));
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinTranscript, GF2_64};
    use dsig_field::rng::XofRng;
    use dsig_slab::{Bits, CoProver, CoVerifier, Layout, SelfShoutCo, ShoutDigitBase};

    #[test]
    fn degree_fourteen_at_every_node() {
        let mut reg = Region::new(SegId(0), SEGMENT_VARS - 15, 6);
        product_chain(&mut reg);
        let mut rng = XofRng::from_seed([43; 32]);
        let mut random = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
        for first in [0, 7, 14] {
            let mut words = vec![0; 1 << (SEGMENT_VARS - 6)];
            let mut claim = random();
            put(&mut words, PROD * 64, claim);
            for i in 0..N {
                let r = if first + i <= 14 {
                    E::domain_node((first + i) as u64)
                } else {
                    random()
                };
                let msg = [(); 14].map(|_| random());
                put(&mut words, r_i(i), r);
                for (j, &x) in msg.iter().enumerate() {
                    put(&mut words, r_i(i) + 1 + j, x);
                }
                execute(&reg, &mut words, PROD + i);
                claim = dsig_field::sumcheck::reduce_round(claim, &msg, 14, r).unwrap();
                assert_eq!(read(&words, (PROD + i + 1) * 64), claim);
            }
            reg.check_witness(&words).unwrap();
        }
    }

    #[test]
    fn tuple_lookup_matches_native() {
        let label = b"tuple-lookup-test";
        let mut rng = XofRng::from_seed([47; 32]);
        let child = Layout::new(&[("head", 17), ("tuples", 22), ("reads", 16)]).unwrap();
        let co = SelfShoutCo::new_tuple(
            &child,
            "tuples",
            "reads",
            K,
            N,
            BITS,
            LIMBS,
            ShoutDigitBase::Base2,
        )
        .unwrap();
        let mut table = vec![0; child.words()];
        let arena: Vec<_> = (0..LIMBS << K).map(|_| rng.next_u64()).collect();
        co.fill_tuple_arena(&child, &arena, &mut table);
        let queries: Vec<_> = (0..1 << N)
            .map(|i| {
                let addr = match i % 4 {
                    0 => 0,
                    1 => (1 << K) - 1,
                    _ => rng.next_u64() as usize & ((1 << K) - 1),
                };
                (addr, &arena[addr * LIMBS..(addr + 1) * LIMBS])
            })
            .collect();
        co.fill_tuple_queries(&child, &queries, &mut table);
        // Include nonzero auxiliary words beyond the lookup's 333 live columns.
        let q = child.word_range(co.query_seg).start;
        for i in 0..1 << N {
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
        let lookup = TupleLookup {
            seg: SegId(0),
            arena: co.arena_seg,
            queries: co.query_seg,
        };
        let mut rec = TranscriptRecorder::new(label);
        let mut dst = vec![];
        let mut words = vec![0; 1 << (SEGMENT_VARS - 6)];
        lookup
            .record(&mut rec, &mut dst, &proof, &mut words)
            .unwrap();
        let regions = lookup.regions();
        let valid = |w: &[u64]| regions.iter().all(|r| r.check_witness(w).is_ok());
        assert!(valid(&words));
        assert_eq!(rec.challenge_ext().0, native.challenge_ext());
        assert_eq!(dst.len(), READ - TAU_J + K + N + 1 + Q);
        for (j, ((coords, value), seg)) in lookup
            .boundary_slots()
            .into_iter()
            .zip([co.arena_seg, co.query_seg])
            .enumerate()
        {
            let point = coords.iter().map(|&i| read(&words, i)).collect::<Vec<_>>();
            assert_eq!((child.lift(seg, &point), read(&words, value)), claims[j]);
        }
        for i in (TAU_J..=VALUE)
            .chain((0..K).map(r_k))
            .chain((0..N).map(r_i))
            .chain((0..Q).map(rho))
        {
            words[i * 8] ^= 1;
            assert!(!valid(&words), "unbound slot {i}");
            words[i * 8] ^= 1;
        }
        let mut bad = proof;
        bad.prod_rounds[6][13] ^= E::ONE;
        lookup
            .record(
                &mut TranscriptRecorder::new(label),
                &mut vec![],
                &bad,
                &mut words,
            )
            .unwrap();
        assert!(!valid(&words));
        bad.prod_rounds[6].pop();
        assert!(
            lookup
                .record(
                    &mut TranscriptRecorder::new(label),
                    &mut vec![],
                    &bad,
                    &mut words
                )
                .is_err()
        );
    }
}
