//! Each of 64 independent permits can cover sell/process/buy or sell/buy.
//! Optional fused policy: a two-logit linear head breaks positive
//! surplus ties using five committed features. Neither logit is a wire.
//! Five participants commit their 64 prices and output pads once per epoch.
//! A separate permit per lane is essential. This does not split a shared cap.
//! Tests only. The harness creates synthetic bids and acts as the input dealer.
//! Each socket role receives two replicas, never a clear witness. The public
//! verifier pins all five commitments, the epoch and every masked terminal bit.
//! This tests the existing role prover, not escrow, delivery, or active security.
use crate::active::Checked;
use crate::circuit::{Bits, Circuit, Clear, Shares, share_word};
use crate::committee::{Physical, Role, UnixRing};
use crate::proof::{self, Lin, QuadRow, Relation, SealSpec, Tape, Wire};
use crate::{Digest, Error, seal};
use dsig_field::Fp;
use dsig_field::keccak::hash_leaf;
use dsig_field::rng::XofRng;
use std::{array, os::unix::net::UnixStream, time::Instant};

const N: usize = 5;
const LANES: usize = 64;
const WORDS: usize = 7; // four price bit planes, one pad plane, two salt words
const PER: usize = LANES * WORDS;
const DOMAIN: u64 = 0x42554e444c4502;

/// Public two-row ternary head. Contract the difference before allocating
/// gates. Encode all ten coefficients in the policy tag, including offsets
/// that cancel. Reject heads outside the demonstrated six-bit envelope.
#[derive(Clone, Copy, Default)]
struct Policy(Option<[[i8; N]; 2]>);

impl Policy {
    fn words(self) -> usize {
        if self.0.is_some() { WORDS + 4 } else { WORDS }
    }

    fn compile(self) -> Option<(u64, [i8; N])> {
        let Some([a, b]) = self.0 else {
            return Some((DOMAIN, [0; N]));
        };
        let mut tag = 0x48454144_u64;
        for w in a.into_iter().chain(b) {
            if !(-1..=1).contains(&w) {
                return None;
            }
            tag = (tag << 2) | ((w + 1) as u64);
        }
        let diff = array::from_fn(|i| b[i] - a[i]);
        if diff.iter().any(|x| !(-1..=1).contains(x))
            || [-1, 1]
                .iter()
                .any(|&sign| diff.iter().filter(|&&x| x == sign).count() > 2)
        {
            return None;
        }
        Some((tag, diff))
    }
}

const HEAD: Policy = Policy(Some([[1, 0, 0, 1, 1], [0, 1, 1, 0, 1]]));

#[derive(Clone)]
struct Choice {
    policy: Policy,
    epoch: [u64; 2],
    inputs: [Digest; N],
    masked: [u64; N],
}

// One Boolean operation advances 64 independent lanes. Each operand
// is little-endian by bit plane, and all values fit in six bits.
type Planes<W> = [W; 6];

fn invert<W: Bits>(x: W) -> W {
    x.xor(W::public(u64::MAX))
}

// a - b - borrow. Carry is the majority of a, !b and the previous carry.
fn sub<C: Circuit>(
    c: &mut C,
    a: Planes<C::W>,
    b: Planes<C::W>,
    borrow: C::W,
) -> (Planes<C::W>, C::W) {
    let mut carry = invert(borrow);
    let out = array::from_fn(|i| {
        let p = a[i].xor(invert(b[i]));
        let s = p.xor(carry);
        carry = a[i].xor(c.and(p, a[i].xor(carry)));
        s
    });
    (out, invert(carry))
}

fn mux<C: Circuit>(c: &mut C, flag: C::W, yes: Planes<C::W>, no: Planes<C::W>) -> Planes<C::W> {
    array::from_fn(|i| no[i].xor(c.and(flag, yes[i].xor(no[i]))))
}

// Prefer idle at zero. Only a strictly positive tie can delegate to
// the optional head. Public policy selection is independent of the bids.
fn evaluate<C: Circuit>(policy: Policy, c: &mut C, x: &[C::W]) -> ([C::W; N], [Planes<C::W>; 4]) {
    let zero = C::W::public(0);
    let idle = [zero, zero, zero, zero, zero, invert(zero)];
    let width = policy.words();
    // 31 + (right - left) is in 1..61. Its high bit is the strict
    // preference for right. A head tie defaults to the first route.
    let mut gap = [invert(zero); 6];
    gap[5] = zero;
    for (i, w) in policy.compile().unwrap().1.into_iter().enumerate() {
        if w == 0 {
            continue;
        }
        let mut term = [zero; 6];
        term[..4].copy_from_slice(&x[i * width + 5..i * width + 9]);
        gap = if w == 1 {
            sub(c, gap, term.map(invert), invert(zero)).0
        } else {
            sub(c, gap, term, zero).0
        }
    }
    let prefer_right = gap[5];
    let value = |i: usize, bias: bool| {
        let mut out = if bias { idle } else { [zero; 6] };
        out[..4].copy_from_slice(&x[i * width..i * width + 4]);
        out
    };
    let a = sub(c, value(2, true), value(0, false), zero).0;
    let a = sub(c, a, value(1, false), zero).0;
    let b = sub(c, value(4, true), value(3, false), zero).0;
    let b_wins = sub(c, a, b, prefer_right).1;
    let top = mux(c, b_wins, b, a);
    let trades = sub(c, idle, top, zero).1;
    let best = mux(c, trades, top, idle);
    let right = c.and(trades, b_wins);
    let left = trades.xor(right);
    let reports = array::from_fn(|i| {
        let flag = if i < 3 { left } else { right };
        flag.xor(x[i * width + 4])
    });
    let (strict_left, strict_right) = if policy.0.is_some() {
        (
            c.and(right, invert(prefer_right)),
            c.and(left, prefer_right),
        )
    } else {
        (right, zero)
    };
    // With a head, reuse the six bits previously carrying the best
    // score for the gap. The best score follows from the idle slack.
    (
        reports,
        [
            if policy.0.is_some() { gap } else { best },
            sub(c, best, idle, trades).0,
            sub(c, best, a, strict_left).0,
            sub(c, best, b, strict_right).0,
        ],
    )
}

fn base<C: Circuit>(policy: Policy, c: &mut C, x: &[C::W]) -> Vec<C::W> {
    let extra = evaluate(policy, c, x).1;
    x.iter()
        .chain(extra.iter().flatten())
        .flat_map(|word| (0..64).map(|k| word.shr(k).mask(1)))
        .collect()
}

fn bit(i: usize) -> Lin {
    Lin::wire(Wire(i as u32))
}

fn unpack(start: usize, n: usize) -> Lin {
    (0..n).fold(Lin::zero(), |acc, i| {
        acc.add(&bit(start + LANES * i).scale(Fp::new(1 << i)))
    })
}

fn zero(t: &mut Tape, a: Lin, b: Lin) {
    t.rows.push(QuadRow {
        a,
        b,
        c: Lin::zero(),
    });
}

impl Relation for Choice {
    fn width(&self) -> usize {
        N * self.policy.words()
    }
    fn statement(&self) -> Digest {
        let mut body = b"open-market/bundle-3-or-2/64/v2".to_vec();
        if self.policy.0.is_some() {
            body.extend(b"/head-v1/");
            body.extend(
                self.policy
                    .compile()
                    .expect("supported head")
                    .0
                    .to_le_bytes(),
            );
        }
        for x in self.epoch {
            body.extend(x.to_le_bytes());
        }
        for digest in self.inputs {
            body.extend(digest);
        }
        for w in self.masked {
            body.extend(w.to_le_bytes());
        }
        hash_leaf(&body)
    }
    fn fill_clear(&self, x: &[u64]) -> Result<Vec<Fp>, Error> {
        if self.policy.compile().is_none() || x.len() != self.width() {
            return Err(Error::Shape);
        }
        Ok(base(self.policy, &mut Clear, x)
            .into_iter()
            .map(Fp::new)
            .collect())
    }
    fn fill_mpc(&self, c: &mut impl Physical, x: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
        if self.policy.compile().is_none() || x.len() != self.width() {
            return Err(Error::Shape);
        }
        let bits = base(self.policy, c, x);
        seal::to_fp_vec(c, &bits)
    }
    fn build_tape(&self, t: &mut Tape) {
        let one = Lin::u64(1);
        let Some((tag, _)) = self.policy.compile() else {
            t.invalid = true;
            return;
        };
        let per = self.policy.words() * LANES;
        t.num_wires = N * per + 24 * LANES;
        t.base_ids = (0..t.num_wires as u32).collect();
        t.wire_depth = vec![0; t.num_wires];
        for i in 0..t.num_wires {
            zero(t, bit(i), bit(i).sub(&one));
        }
        for i in 0..N {
            let hdr = [tag, self.epoch[0], self.epoch[1], i as u64];
            let off = i * per;
            let bits = (off..off + per).map(bit).collect();
            t.seals.push(SealSpec {
                hdr: seal::header_limbs(hdr).map(Lin::constant).to_vec(),
                body_bits: bits,
                digest: seal::unpack_digest(&self.inputs[i])
                    .map(Lin::constant)
                    .to_vec(),
            });
        }
        for lane in 0..LANES {
            self.decision_rows(t, lane);
        }
    }
}

impl Choice {
    fn decision_rows(&self, t: &mut Tape, lane: usize) {
        let one = Lin::u64(1);
        let per = self.policy.words() * LANES;
        // All parties of each path have the same unmasked inclusion bit.
        let flags: [Lin; N] = array::from_fn(|i| {
            let pad = bit(i * per + 4 * LANES + lane);
            if (self.masked[i] >> lane) & 1 == 0 {
                pad
            } else {
                one.sub(&pad)
            }
        });
        let (left, right) = (&flags[0], &flags[3]);
        for i in [1, 2, 4] {
            zero(
                t,
                flags[i].sub(if i < 3 { left } else { right }),
                one.clone(),
            );
        }
        zero(t, left.clone(), right.clone());
        let active = left.add(right);
        let v = |i: usize| unpack(i * per + lane, 4);
        let a = Lin::u64(32).add(&v(2)).sub(&v(0)).sub(&v(1));
        let b = Lin::u64(32).add(&v(4)).sub(&v(3));
        let score = |i: usize| unpack(N * per + 6 * LANES * i + lane, 6);
        let best = if self.policy.0.is_some() {
            let mut gap = Lin::u64(31);
            for (i, w) in self.policy.compile().unwrap().1.into_iter().enumerate() {
                let v = unpack(i * per + 5 * LANES + lane, 4);
                if w == 1 {
                    gap.add_assign(&v);
                }
                if w == -1 {
                    gap = gap.sub(&v);
                }
            }
            zero(t, score(0).sub(&gap), one.clone());
            Lin::u64(32).add(&active).add(&score(1))
        } else {
            score(0)
        };
        zero(t, left.clone(), best.sub(&a));
        zero(t, right.clone(), best.sub(&b));
        zero(t, one.sub(&active), best.sub(&Lin::u64(32)));
        // Best can be reconstructed without wrap since it must equal
        // exactly one candidate and all three scores lie in 2..47.
        if self.policy.0.is_some() {
            let prefer = bit(N * per + 5 * LANES + lane);
            // The one hidden threshold bit selects both strict inequalities.
            t.rows.push(QuadRow {
                a: right.clone(),
                b: one.sub(&prefer),
                c: best.sub(&a).sub(&score(2)),
            });
            t.rows.push(QuadRow {
                a: left.clone(),
                b: prefer,
                c: best.sub(&b).sub(&score(3)),
            });
        } else {
            for (i, bound) in [Lin::u64(32).add(&active), a.add(right), b]
                .iter()
                .enumerate()
            {
                zero(t, best.sub(bound).sub(&score(i + 1)), one.clone());
            }
        }
    }
}

type Batch = [[u64; N]; LANES];

fn fixture(policy: Policy, values: &Batch, features: &Batch) -> (Choice, Vec<u64>) {
    let mut rng = XofRng::from_seed([if policy.0.is_some() { 83 } else { 82 }; 32]);
    let epoch = [21, 37];
    let mut x = Vec::new();
    let inputs = array::from_fn(|i| {
        let mut body = vec![0u64; policy.words()];
        for (lane, row) in values.iter().enumerate() {
            for (j, plane) in body[..4].iter_mut().enumerate() {
                *plane |= ((row[i] >> j) & 1) << lane;
            }
        }
        for word in &mut body[4..] {
            *word = rng.next_u64();
        }
        if policy.0.is_some() {
            for (j, plane) in body[5..9].iter_mut().enumerate() {
                *plane = features
                    .iter()
                    .enumerate()
                    .fold(0, |acc, (l, row)| acc | (((row[i] >> j) & 1) << l));
            }
        }
        x.extend(&body);
        let mut packet = vec![policy.compile().unwrap().0, epoch[0], epoch[1], i as u64];
        packet.extend(body);
        seal::hash_u64s(&packet)
    });
    (
        Choice {
            policy,
            epoch,
            inputs,
            masked: [0; N],
        },
        x,
    )
}

#[test]
fn certificate_checks_the_economic_decision() {
    for values in [
        [3, 2, 11, 1, 6],  // Three-party route wins.
        [3, 15, 11, 1, 6], // Prohibitively expensive processing.
        [3, 2, 10, 1, 6],  // Positive tie.
        [3, 2, 5, 1, 1],   // No positive surplus.
        [15, 15, 0, 15, 0],
        [0, 0, 15, 0, 15],
    ] {
        let [ask, fee, first, other, second] = values;
        let a = first as i64 - ask as i64 - fee as i64;
        let b = second as i64 - other as i64;
        let expected = if a.max(b) <= 0 {
            0
        } else if a >= b {
            0b00111
        } else {
            0b11000
        };
        let (mut rel, x) = fixture(Policy::default(), &[values; LANES], &[[0; N]; LANES]);
        for selection in 0..32 {
            rel.masked =
                array::from_fn(|i| x[i * WORDS + 4] ^ (0u64.wrapping_sub((selection >> i) & 1)));
            assert_eq!(proof::satisfied(&rel, &x), selection == expected);
        }
        rel.masked = evaluate(rel.policy, &mut Clear, &x).0;
        let witness = rel.fill_clear(&x).unwrap();
        assert!(proof::satisfied_base(&rel, witness.clone()));
        // Mutate the witness directly, retaining the correct public transcript.
        for k in [
            0,
            4,
            5,
            PER,
            PER * N,
            PER * N + 6 * LANES,
            PER * N + 12 * LANES,
            PER * N + 18 * LANES,
        ] {
            let mut wrong = witness.clone();
            wrong[k] = Fp::ONE - wrong[k];
            assert!(!proof::satisfied_base(&rel, wrong));
        }
    }
}

#[test]
fn tie_wire_is_bound_to_the_committed_features() {
    assert!(Policy(Some([[0; N], [1; N]])).compile().is_none());
    assert!(Policy(Some([[0; N], [1, 1, 1, 0, 0]])).compile().is_none());
    assert!(Policy(Some([[-1; N], [1; N]])).compile().is_none());
    let mut book = [[3, 2, 10, 1, 6]; LANES];
    book[0] = [3, 2, 5, 1, 1]; // idle, even if the classifier prefers path two
    book[3] = [3, 2, 6, 1, 2]; // 33 vs 33, right preferred
    let features: Batch = array::from_fn(|lane| match lane % 4 {
        0 => [0, 15, 15, 0, 11], // gap +30
        1 => [15, 0, 0, 15, 11], // gap -30
        2 => [1, 0, 1, 0, 15],   // exact tie
        _ => [0, 1, 0, 0, 0],    // gap +1
    });
    let (mut rel, x) = fixture(HEAD, &book, &features);
    rel.masked = evaluate(HEAD, &mut Clear, &x).0;
    let width = HEAD.words();
    for lane in 0..LANES {
        let selected = if lane == 0 {
            0
        } else if matches!(lane % 4, 0 | 3) {
            0b11000
        } else {
            0b00111
        };
        for i in 0..N {
            assert_eq!(
                ((rel.masked[i] ^ x[i * width + 4]) >> lane) & 1,
                (selected >> i) & 1
            );
        }
    }
    let honest = rel.fill_clear(&x).unwrap();
    assert!(proof::satisfied_base(&rel, honest.clone()));
    for lane in 0..5 {
        for choice in 0..32_u64 {
            let mut attempt = rel.clone();
            for i in 0..N {
                let mask = 1u64 << lane;
                let flag = (((choice >> i) & 1) << lane) ^ x[i * width + 4];
                attempt.masked[i] = (attempt.masked[i] & !mask) | (flag & mask);
            }
            assert_eq!(proof::satisfied(&attempt, &x), attempt.masked == rel.masked);
        }
    }
    let shifted = Policy(Some([[1, 0, 0, 1, 0], [0, 1, 1, 0, 0]]));
    let (mut other_head, z) = fixture(shifted, &book, &features);
    assert_eq!(z, x);
    other_head.masked = evaluate(shifted, &mut Clear, &z).0;
    assert_eq!(other_head.masked, rel.masked);
    assert_ne!(other_head.inputs, rel.inputs);
    assert!(proof::satisfied(&other_head, &z));
    let gap_high = (N * width + 5) * LANES;
    for ix in [
        5 * LANES,
        9 * LANES,
        gap_high + 1,
        gap_high + 2,
        gap_high + 63,
        gap_high + LANES + 3,
        gap_high + 7 * LANES + 3,
        gap_high + 13 * LANES + 3,
    ] {
        let mut altered = honest.clone();
        altered[ix] = Fp::ONE - altered[ix];
        assert!(!proof::satisfied_base(&rel, altered));
    }
    // A full alternate assignment (including slacks and all reports) is
    // valid for the other features. It cannot use the original input seal.
    let mut other = features;
    other[63] = features[1];
    let (mut fork, z) = fixture(HEAD, &book, &other);
    fork.masked = evaluate(HEAD, &mut Clear, &z).0;
    assert_ne!(fork.masked, rel.masked);
    assert!(proof::satisfied(&fork, &z));
    fork.inputs = rel.inputs;
    assert!(!proof::satisfied(&fork, &z));
}

#[test]
fn two_routes_one_permit() {
    round_trip(Policy::default());
}

#[test]
fn hidden_head_breaks_ties() {
    round_trip(HEAD);
}

fn round_trip(policy: Policy) {
    let mut data = XofRng::from_seed([28; 32]);
    let mut values = array::from_fn(|_| array::from_fn(|_| data.next_u64() & 15));
    values[0] = [3, 2, 11, 1, 6];
    values[1] = [3, 15, 11, 1, 6];
    let mut features: Batch = array::from_fn(|_| array::from_fn(|_| data.next_u64() & 15));
    // Identical bids for the two policies, with positive ties in half the batch.
    for (i, row) in values.iter_mut().enumerate().skip(2).step_by(2) {
        *row = [3, 2, 10, 1, 6];
        // Exercise strict, reversed and exactly tied policies.
        if i == 2 {
            features[i] = [0, 1, 0, 0, 0];
        }
        if i == 4 {
            features[i] = [1, 0, 0, 0, 0];
        }
        if i == 6 {
            features[i] = [1, 1, 1, 1, 15];
        }
    }
    let (template, clear) = fixture(policy, &values, &features);
    let mut rng = XofRng::from_seed([13; 32]);
    let input: Vec<_> = clear.iter().map(|v| share_word(*v, &mut rng)).collect();
    let started = Instant::now();
    let results = std::thread::scope(|scope| {
        let [(a, b), (c, d), (e, f)] = array::from_fn(|_| UnixStream::pair().unwrap());
        let mut jobs = vec![];
        for (i, (prev, next)) in [(f, a), (b, c), (d, e)].into_iter().enumerate() {
            let mut rel = template.clone();
            let slice: Vec<_> = input
                .iter()
                .map(|s| {
                    let mut pair = *s;
                    pair.0[(i + 2) % 3] = 0;
                    pair
                })
                .collect();
            jobs.push(scope.spawn(move || {
                let mut role = Role::new(i, UnixRing::new(i, prev, next).unwrap()).unwrap();
                let hash = |j| {
                    hash_leaf(
                        &slice
                            .iter()
                            .flat_map(|s| u64::to_le_bytes(s.0[j]))
                            .collect::<Vec<u8>>(),
                    )
                };
                role.check_replicas(&hash(i), &hash((i + 1) % 3)).unwrap();
                let mut checked = Checked::new(&mut role);
                let (masked, _) = evaluate(rel.policy, &mut checked, &slice);
                let public = checked.reveal_vec(&masked).unwrap();
                rel.masked = array::from_fn(|j| public[j]);
                let proof = proof::prove_role(&rel, &slice, &mut role).unwrap();
                let mut bytes = Vec::new();
                proof.write_to(&mut bytes).unwrap();
                (rel, bytes)
            }));
        }
        jobs.into_iter()
            .map(|j| j.join().unwrap())
            .collect::<Vec<_>>()
    });
    let (rel, bytes) = &results[0];
    for (other, packet) in &results {
        assert_eq!(other.masked, rel.masked);
        assert_eq!(packet, bytes);
    }
    let mut decisions = [0usize; 3];
    let mut flips = 0;
    for (lane, [ask, fee, first, other, second]) in values.into_iter().enumerate() {
        let a = first as i64 - ask as i64 - fee as i64;
        let b = second as i64 - other as i64;
        // Independent clear oracle computes both full signed logits.
        let prefer_right = policy.0.is_some_and(|rows| {
            let z = rows.map(|row| {
                row.into_iter()
                    .zip(features[lane])
                    .map(|(w, x)| i64::from(w) * x as i64)
                    .sum::<i64>()
            });
            z[1] > z[0]
        });
        if prefer_right && a == b && a > 0 {
            flips += 1;
        }
        let winner = if a.max(b) <= 0 {
            0
        } else if a > b || (a == b && !prefer_right) {
            1
        } else {
            2
        };
        decisions[winner] += 1;
        for i in 0..N {
            let expected = winner == if i < 3 { 1 } else { 2 };
            assert_eq!(
                ((rel.masked[i] ^ clear[i * policy.words() + 4]) >> lane) & 1,
                u64::from(expected)
            );
        }
    }
    assert_eq!(flips, if policy.0.is_some() { 16 } else { 0 });
    eprintln!("tie changes {flips}");
    eprintln!("64 independent decisions [idle,three,two] {decisions:?}");
    let produced = started.elapsed();
    let mut r = &bytes[..];
    let proof = proof::read_checked(rel, &mut r, true).unwrap().unwrap();
    assert!(r.is_empty());
    proof::verify(rel, &proof).unwrap();
    eprintln!(
        "bundle proof {} bytes, three-role {:?}, read and verify {:?}",
        bytes.len(),
        produced,
        started.elapsed() - produced
    );
    if let Some(mut rows) = policy.0 {
        rows[0][4] = 0;
        rows[1][4] = 0;
        let mut shifted = rel.clone();
        shifted.policy = Policy(Some(rows));
        assert_eq!(
            shifted.policy.compile().unwrap().1,
            policy.compile().unwrap().1
        );
        assert!(proof::verify(&shifted, &proof).is_err());
    }
    let mut wrong = rel.clone();
    wrong.masked[1] ^= 1u64 << 63;
    assert!(proof::verify(&wrong, &proof).is_err());
    let mut worse = rel.clone();
    for bit in &mut worse.masked {
        *bit ^= 1;
    }
    assert!(proof::verify(&worse, &proof).is_err());
    let mut reordered = rel.clone();
    reordered.inputs.swap(1, 3);
    assert!(proof::verify(&reordered, &proof).is_err());
}
