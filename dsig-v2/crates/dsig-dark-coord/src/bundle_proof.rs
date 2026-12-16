//! One permit can cover the sell/process/buy path or the sell/buy path.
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
const WORDS: usize = 3; // value+pad, then two salt words
const PER: usize = 5 + 128;
const DOMAIN: u64 = 0x42554e444c4501;

#[derive(Clone)]
struct Choice {
    epoch: [u64; 2],
    inputs: [Digest; N],
    masked: [u8; N],
}

// Add 32 to every score, including idle. Prefer idle at zero and the
// three-leg path on positive ties. No division or signed comparison.
fn evaluate<C: Circuit>(c: &mut C, x: &[C::W]) -> ([C::W; N], [C::W; 4]) {
    let w = C::W::public;
    let v = |i: usize| x[i * WORDS].mask(15);
    let a = c.add(w(32), v(2));
    let a = c.sub(a, v(0));
    let a = c.sub(a, v(1));
    let b = c.add(w(32), v(4));
    let b = c.sub(b, v(3));
    let b_wins = c.lt(a, b);
    let top = c.select(b_wins, b, a);
    let trades = c.lt(w(32), top);
    let best = c.select(trades, top, w(32));
    let right = c.and(trades, b_wins);
    let left = trades.xor(right);
    let reports = array::from_fn(|i| {
        let flag = if i < 3 { left } else { right };
        flag.xor(x[i * WORDS].shr(4).mask(1))
    });
    let idle_floor = c.add(w(32), trades);
    let left_floor = c.add(a, right);
    (
        reports,
        [
            best,
            c.sub(best, idle_floor),
            c.sub(best, left_floor),
            c.sub(best, b),
        ],
    )
}

fn base<C: Circuit>(c: &mut C, x: &[C::W]) -> Vec<C::W> {
    let mut out = Vec::with_capacity(N * PER + 24);
    for row in x.chunks_exact(WORDS) {
        out.extend((0..5).map(|k| row[0].shr(k).mask(1)));
        for salt in &row[1..] {
            out.extend((0..64).map(|k| salt.shr(k).mask(1)));
        }
    }
    for value in evaluate(c, x).1 {
        out.extend((0..6).map(|k| value.shr(k).mask(1)));
    }
    out
}

fn bit(i: usize) -> Lin {
    Lin::wire(Wire(i as u32))
}

fn unpack(start: usize, n: usize) -> Lin {
    (0..n).fold(Lin::zero(), |acc, i| {
        acc.add(&bit(start + i).scale(Fp::new(1 << i)))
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
        let mut body = b"open-market/bundle-3-or-2/v1".to_vec();
        for x in self.epoch {
            body.extend(x.to_le_bytes());
        }
        for digest in self.inputs {
            body.extend(digest);
        }
        body.extend(self.masked);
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
        t.num_wires = N * PER + 24;
        t.base_ids = (0..t.num_wires as u32).collect();
        t.wire_depth = vec![0; t.num_wires];
        for i in 0..t.num_wires {
            zero(t, bit(i), bit(i).sub(&one));
        }
        for i in 0..N {
            let hdr = [DOMAIN, self.epoch[0], self.epoch[1], i as u64];
            let off = i * PER;
            let mut bits: Vec<_> = (off..off + 5).map(bit).collect();
            bits.resize(64, Lin::zero());
            bits.extend((off + 5..off + PER).map(bit));
            t.seals.push(SealSpec {
                hdr: seal::header_limbs(hdr).map(Lin::constant).to_vec(),
                body_bits: bits,
                digest: seal::unpack_digest(&self.inputs[i])
                    .map(Lin::constant)
                    .to_vec(),
            });
        }
        // All parties of each path have the same unmasked inclusion bit.
        let flags: [Lin; N] = array::from_fn(|i| {
            let pad = bit(i * PER + 4);
            match self.masked[i] {
                0 => pad,
                1 => one.sub(&pad),
                _ => {
                    t.invalid = true;
                    Lin::zero()
                }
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
        let v = |i: usize| unpack(i * PER, 4);
        let a = Lin::u64(32).add(&v(2)).sub(&v(0)).sub(&v(1));
        let b = Lin::u64(32).add(&v(4)).sub(&v(3));
        let score = |i: usize| unpack(N * PER + 6 * i, 6);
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

fn fixture(values: [u64; N]) -> (Choice, Vec<u64>) {
    let mut rng = XofRng::from_seed([82; 32]);
    let epoch = [21, 37];
    let mut x = Vec::new();
    let inputs = array::from_fn(|i| {
        let word = values[i] | ((rng.next_u64() & 1) << 4);
        let (a, b) = (rng.next_u64(), rng.next_u64());
        x.extend([word, a, b]);
        seal::hash_u64s(&[DOMAIN, epoch[0], epoch[1], i as u64, word, a, b])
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
        let (mut rel, x) = fixture(values);
        for selection in 0..32 {
            rel.masked = array::from_fn(|i| ((x[i * WORDS] >> 4) as u8) ^ ((selection >> i) & 1));
            assert_eq!(proof::satisfied(&rel, &x), selection == expected);
        }
        rel.masked = evaluate(&mut Clear, &x).0.map(|w| w as u8);
        let witness = rel.fill_clear(&x).unwrap();
        assert!(proof::satisfied_base(&rel, witness.clone()));
        // Mutate the witness directly, retaining the correct public transcript.
        for k in [
            0,
            4,
            5,
            PER,
            PER * N,
            PER * N + 6,
            PER * N + 12,
            PER * N + 18,
        ] {
            let mut wrong = witness.clone();
            wrong[k] = Fp::ONE - wrong[k];
            assert!(!proof::satisfied_base(&rel, wrong));
        }
    }
}

#[test]
fn two_routes_one_permit() {
    let (template, clear) = fixture([3, 2, 11, 1, 6]);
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
                rel.masked = array::from_fn(|j| u8::try_from(public[j]).unwrap());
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
    for (i, &expected) in [1, 1, 1, 0, 0].iter().enumerate() {
        assert_eq!(rel.masked[i] ^ ((clear[i * WORDS] >> 4) as u8), expected);
    }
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
    wrong.masked[1] ^= 1;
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
