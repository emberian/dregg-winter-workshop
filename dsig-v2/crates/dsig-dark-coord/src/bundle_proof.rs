//! Each of 64 independent permits can cover sell/process/buy or sell/buy.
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

#[derive(Clone)]
struct Choice {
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

// Add 32 to every score, including idle. Prefer idle at zero and the
// three-leg path on positive ties. No division or signed comparison.
fn evaluate<C: Circuit>(c: &mut C, x: &[C::W]) -> ([C::W; N], [Planes<C::W>; 4]) {
    let zero = C::W::public(0);
    let idle = [zero, zero, zero, zero, zero, invert(zero)];
    let value = |i: usize, bias: bool| {
        let mut out = if bias { idle } else { [zero; 6] };
        out[..4].copy_from_slice(&x[i * WORDS..i * WORDS + 4]);
        out
    };
    let a = sub(c, value(2, true), value(0, false), zero).0;
    let a = sub(c, a, value(1, false), zero).0;
    let b = sub(c, value(4, true), value(3, false), zero).0;
    let b_wins = sub(c, a, b, zero).1;
    let top = mux(c, b_wins, b, a);
    let trades = sub(c, idle, top, zero).1;
    let best = mux(c, trades, top, idle);
    let right = c.and(trades, b_wins);
    let left = trades.xor(right);
    let reports = array::from_fn(|i| {
        let flag = if i < 3 { left } else { right };
        flag.xor(x[i * WORDS + 4])
    });
    (
        reports,
        [
            best,
            sub(c, best, idle, trades).0,
            sub(c, best, a, right).0,
            sub(c, best, b, zero).0,
        ],
    )
}

fn base<C: Circuit>(c: &mut C, x: &[C::W]) -> Vec<C::W> {
    let extra = evaluate(c, x).1;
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
        N * WORDS
    }
    fn statement(&self) -> Digest {
        let mut body = b"open-market/bundle-3-or-2/64/v2".to_vec();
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
        if x.len() != self.width() {
            return Err(Error::Shape);
        }
        Ok(base(&mut Clear, x).into_iter().map(Fp::new).collect())
    }
    fn fill_mpc(&self, c: &mut impl Physical, x: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
        if x.len() != self.width() {
            return Err(Error::Shape);
        }
        let bits = base(c, x);
        seal::to_fp_vec(c, &bits)
    }
    fn build_tape(&self, t: &mut Tape) {
        let one = Lin::u64(1);
        t.num_wires = N * PER + 24 * LANES;
        t.base_ids = (0..t.num_wires as u32).collect();
        t.wire_depth = vec![0; t.num_wires];
        for i in 0..t.num_wires {
            zero(t, bit(i), bit(i).sub(&one));
        }
        for i in 0..N {
            let hdr = [DOMAIN, self.epoch[0], self.epoch[1], i as u64];
            let off = i * PER;
            let bits = (off..off + PER).map(bit).collect();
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
        // All parties of each path have the same unmasked inclusion bit.
        let flags: [Lin; N] = array::from_fn(|i| {
            let pad = bit(i * PER + 4 * LANES + lane);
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
        let v = |i: usize| unpack(i * PER + lane, 4);
        let a = Lin::u64(32).add(&v(2)).sub(&v(0)).sub(&v(1));
        let b = Lin::u64(32).add(&v(4)).sub(&v(3));
        let score = |i: usize| unpack(N * PER + 6 * LANES * i + lane, 6);
        let best = score(0);
        zero(t, left.clone(), best.sub(&a));
        zero(t, right.clone(), best.sub(&b));
        zero(t, one.sub(&active), best.sub(&Lin::u64(32)));
        // Six-bit slack is exact. Scores in 2..47, so no modular wrap.
        for (i, bound) in [Lin::u64(32).add(&active), a.add(right), b]
            .iter()
            .enumerate()
        {
            zero(t, best.sub(bound).sub(&score(i + 1)), one.clone());
        }
    }
}

fn fixture(values: &[[u64; N]; LANES]) -> (Choice, Vec<u64>) {
    let mut rng = XofRng::from_seed([82; 32]);
    let epoch = [21, 37];
    let mut x = Vec::new();
    let inputs = array::from_fn(|i| {
        let mut body = [0u64; WORDS];
        for (lane, row) in values.iter().enumerate() {
            for (j, plane) in body[..4].iter_mut().enumerate() {
                *plane |= ((row[i] >> j) & 1) << lane;
            }
        }
        for word in &mut body[4..] {
            *word = rng.next_u64();
        }
        x.extend(body);
        let mut packet = vec![DOMAIN, epoch[0], epoch[1], i as u64];
        packet.extend(body);
        seal::hash_u64s(&packet)
    });
    (
        Choice {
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
        let (mut rel, x) = fixture(&[values; LANES]);
        for selection in 0..32 {
            rel.masked =
                array::from_fn(|i| x[i * WORDS + 4] ^ (0u64.wrapping_sub((selection >> i) & 1)));
            assert_eq!(proof::satisfied(&rel, &x), selection == expected);
        }
        rel.masked = evaluate(&mut Clear, &x).0;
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
fn two_routes_one_permit() {
    let mut data = XofRng::from_seed([28; 32]);
    let mut values = array::from_fn(|_| array::from_fn(|_| data.next_u64() & 15));
    values[0] = [3, 2, 11, 1, 6];
    values[1] = [3, 15, 11, 1, 6];
    let (template, clear) = fixture(&values);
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
                let (masked, _) = evaluate(&mut checked, &slice);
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
    for (lane, [ask, fee, first, other, second]) in values.into_iter().enumerate() {
        let a = first as i64 - ask as i64 - fee as i64;
        let b = second as i64 - other as i64;
        let winner = if a.max(b) <= 0 {
            0
        } else if a >= b {
            1
        } else {
            2
        };
        decisions[winner] += 1;
        for i in 0..N {
            let expected = winner == if i < 3 { 1 } else { 2 };
            assert_eq!(
                ((rel.masked[i] ^ clear[i * WORDS + 4]) >> lane) & 1,
                u64::from(expected)
            );
        }
    }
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
