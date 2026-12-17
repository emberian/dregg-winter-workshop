//! Historical memory reads as three multilinear evaluations. Run with
//! cargo run --profile test -p dsig-binfield --example time_tensor
//!
//! For each cut t, M_t(x,y) = M_0(x,y) + Σ_e [e<t] U(e,x) V(e,y).
//! U is the one-hot write address and V the old XOR new bit vector.
//! Contract each requested point with this identity, then combine the
//! claims by random powers. The three axes have degrees 3, 2 and 2.
//! Scratch holds projections of factors, never the full history tensor.
//!
//! One public BinPcs opening authenticates the three evaluations under
//! a given root. No hiding or proof of valid ordered writes is provided.
//! The packed commitment still materializes a dense event-by-address U.
use dsig_binfield::{
    ext::{BIN_EXT_BYTES, BinExt as F},
    pcs::{self, BinCommitment, BinPcsParams, BinPcsProof, BinProverState, BinTarget},
    poly::{WordBitMap, eq_at_index, eq_eval, eq_table, mle_eval, mle_eval_bits},
    robp::PrefixRobpW2,
    transcript::BinTranscript,
};
use dsig_field::{
    rng::SplitMix64,
    sumcheck::{prove_multivariate_with, reduce_round},
};

const H: usize = 6; // event bits
const A: usize = 10; // address bits
const B: usize = 6; // bit within a word

struct Proof {
    messages: Vec<Vec<F>>,
    values: [F; 3],
    opening: BinPcsProof,
}

// Four equal blocks. U uses address as its low bits, V uses bit index,
// then event, then fixed zero padding bits. Block 3 is unused.
fn claims(e: &[F], x: &[F], y: &[F], [base, u, v]: [F; 3]) -> [(Vec<F>, F); 3] {
    let z = F::ZERO;
    let o = F::ONE;
    [
        ([y, x, &[z, z]].concat(), base),
        ([x, e, &[o, z]].concat(), u),
        ([y, e, &[z; A - H], &[z, o]].concat(), v),
    ]
}

struct Read {
    cut: usize,
    x: Vec<F>,
    y: Vec<F>,
    value: F,
}

impl Read {
    fn before_cut(&self, e: &[F]) -> F {
        PrefixRobpW2::new(H, self.cut as u128).eval(e)
    }
}

struct History {
    base: Vec<u64>,
    addr: Vec<usize>,
    delta: Vec<u64>,
}

impl History {
    fn pack(&self) -> Vec<u64> {
        let block = self.base.len();
        let mut words = vec![0; 4 * block];
        words[..block].copy_from_slice(&self.base);
        for (i, &a) in self.addr.iter().enumerate() {
            words[block + (i << A) / 64 + a / 64] |= 1 << (a % 64);
        }
        words[2 * block..2 * block + self.delta.len()].copy_from_slice(&self.delta);
        words
    }

    // Fold the one-hot address and XOR-difference factors at time point e.
    fn factors(&self, e: &[F]) -> (Vec<F>, Vec<F>) {
        let mut u = vec![F::ZERO; 1 << A];
        let mut v = vec![F::ZERO; 1 << B];
        for (i, w) in eq_table(e).into_iter().enumerate() {
            u[self.addr[i]] ^= w;
            for (j, y) in v.iter_mut().enumerate() {
                if self.delta[i] >> j & 1 == 1 {
                    *y ^= w;
                }
            }
        }
        (u, v)
    }

    // Independent terminal oracle. The low bits index the bit within a word.
    fn evaluate(&self, e: &[F], x: &[F], y: &[F]) -> [F; 3] {
        let base = mle_eval_bits(&self.base, &[y, x].concat());
        let u = self.addr.iter().enumerate().fold(F::ZERO, |z, (i, &a)| {
            z ^ eq_at_index(e, i) * eq_at_index(x, a)
        });
        let v = mle_eval_bits(&self.delta, &[y, e].concat());
        [base, u, v]
    }

    fn bind<'a>(root: &BinCommitment, reads: &'a [Read]) -> (BinTranscript, Vec<(F, &'a Read)>) {
        let mut t = BinTranscript::new(b"time-tensor/public-demo/v2");
        t.absorb_digest(b"root", &root.root);
        t.absorb_count(b"count", reads.len());
        for q in reads {
            t.absorb_count(b"cut", q.cut);
            t.absorb_ext(b"x", &q.x);
            t.absorb_ext(b"y", &q.y);
            t.absorb_ext(b"value", &[q.value]);
        }
        let alpha = t.challenge_ext();
        let mut power = F::ONE;
        let batch = reads
            .iter()
            .map(|q| {
                let term = (power, q);
                power *= alpha;
                term
            })
            .collect();
        (t, batch)
    }

    fn prove(&self, params: &BinPcsParams, state: &BinProverState, reads: &[Read]) -> Proof {
        let (mut t, batch) = Self::bind(state.commitment(), reads);
        let mut messages = vec![];
        let mut send = |m: &[F]| {
            messages.push(m.to_vec());
            t.absorb_ext(b"round", m);
            t.challenge_ext()
        };

        // Sum over the two spatial axes first, leaving E entries per
        // factor. Inject the base at event zero only. Repeating it at
        // every event would cancel it in characteristic two.
        let mut tables = vec![vec![F::ZERO; 1 << H]];
        for &(weight, q) in &batch {
            tables[0][0] ^= weight * mle_eval_bits(&self.base, &[&q.y[..], &q.x].concat());
            tables.push(self.addr.iter().map(|&a| eq_at_index(&q.x, a)).collect());
            tables.push(
                self.delta
                    .iter()
                    .map(|&d| mle_eval_bits(&[d], &q.y))
                    .collect(),
            );
            tables.push(
                (0..1 << H)
                    .map(|i| if i < q.cut { weight } else { F::ZERO })
                    .collect(),
            );
        }
        let (e, _) = prove_multivariate_with(
            tables,
            3,
            |p| {
                p[1..]
                    .chunks_exact(3)
                    .fold(p[0], |z, a| z ^ a[0] * a[1] * a[2])
            },
            &mut send,
        );
        let (u, v) = self.factors(&e);
        let base_weight = eq_at_index(&e, 0);

        // For each read integrate out the word bits. Fold the remaining
        // address variable against the read's equality polynomial.
        let mut tables = vec![];
        for &(weight, q) in &batch {
            let w = q.before_cut(&e) * mle_eval(&v, &q.y);
            let map = WordBitMap::new(eq_table(&q.y).as_slice().try_into().unwrap());
            tables.push(eq_table(&q.x));
            tables.push(
                self.base
                    .iter()
                    .zip(&u)
                    .map(|(&m, &a)| weight * (base_weight * map.eval(m) ^ w * a))
                    .collect(),
            );
        }
        let (x, _) = prove_multivariate_with(
            tables,
            2,
            |p| p.chunks_exact(2).fold(F::ZERO, |z, a| z ^ a[0] * a[1]),
            &mut send,
        );

        // At x*, only two word-bit vectors and their public weights remain.
        let mut base = vec![F::ZERO; 1 << B];
        for (&m, w) in self.base.iter().zip(eq_table(&x)) {
            for (j, b) in base.iter_mut().enumerate() {
                if m >> j & 1 == 1 {
                    *b ^= w;
                }
            }
        }
        let mut w0 = vec![F::ZERO; 1 << B];
        let mut w1 = w0.clone();
        let u_star = mle_eval(&u, &x);
        for &(weight, q) in &batch {
            let a = weight * eq_eval(&q.x, &x);
            let b = a * q.before_cut(&e);
            for (j, c) in eq_table(&q.y).into_iter().enumerate() {
                w0[j] ^= a * c * base_weight;
                w1[j] ^= b * c * u_star;
            }
        }
        let (y, _) = prove_multivariate_with(
            vec![base, w0, v, w1],
            2,
            |p| p[0] * p[1] ^ p[2] * p[3],
            send,
        );
        let values = self.evaluate(&e, &x, &y);
        let opening = pcs::open(params, state, &claims(&e, &x, &y, values), &mut t).unwrap();
        Proof {
            messages,
            values,
            opening,
        }
    }

    fn verify(params: &BinPcsParams, root: &BinCommitment, reads: &[Read], proof: &Proof) -> bool {
        let messages = &proof.messages;
        let (mut t, batch) = Self::bind(root, reads);
        let mut claim = batch.iter().map(|&(weight, q)| weight * q.value).sum();
        if messages.len() != H + A + B {
            return false;
        }
        let mut point = vec![];
        for (i, m) in messages.iter().enumerate() {
            t.absorb_ext(b"round", m);
            let r = t.challenge_ext();
            let Some(next) = reduce_round(claim, m, if i < H { 3 } else { 2 }, r) else {
                return false;
            };
            claim = next;
            point.push(r);
        }
        let (e, xy) = point.split_at(H);
        let (x, y) = xy.split_at(A);
        let [base, u, v] = proof.values;
        let mut target = F::ZERO;
        for &(weight, q) in &batch {
            let w = weight * eq_eval(&q.x, x) * eq_eval(&q.y, y);
            target ^= w * (eq_at_index(e, 0) * base ^ q.before_cut(e) * u * v);
        }
        claim == target
            && pcs::verify(
                params,
                root,
                &claims(e, x, y, proof.values),
                &proof.opening,
                &mut t,
            )
            .is_ok()
    }
}

fn main() {
    let mut rng = SplitMix64::new(42);
    let mut memory = (0..1 << A).map(|_| rng.next_u64()).collect::<Vec<_>>();
    let mut log = History {
        base: memory.clone(),
        addr: vec![],
        delta: vec![],
    };
    for i in 0..1 << H {
        let a = if i < 2 {
            3
        } else {
            rng.next_u64() as usize % memory.len()
        };
        let value = rng.next_u64();
        log.addr.push(a);
        log.delta.push(memory[a] ^ value);
        memory[a] = value;
    }
    let mut t = BinTranscript::new(b"time-tensor/test-points");
    memory.clone_from(&log.base);
    let mut cursor = 0;
    let mut reads = vec![];
    for cut in [0, 1, 2, 13, 13, 31, 64] {
        while cursor < cut {
            memory[log.addr[cursor]] ^= log.delta[cursor];
            cursor += 1;
        }
        let x = t.challenge_exts(A);
        let y = t.challenge_exts(B);
        let value = mle_eval_bits(&memory, &[&y[..], &x].concat());
        reads.push(Read { cut, x, y, value });
    }
    let params = BinPcsParams::for_target(A + B + 2, BinTarget::Qrom128).unwrap();
    let (root, state) = pcs::commit(&params, &log.pack());
    let mut proof = log.prove(&params, &state, &reads);
    let verify = |reads: &[Read], proof: &Proof| History::verify(&params, &root, reads, proof);
    assert!(verify(&reads, &proof));
    let bytes = proof.messages.iter().map(Vec::len).sum::<usize>() * BIN_EXT_BYTES;
    assert_eq!(bytes, (3 * H + 2 * A + 2 * B) * BIN_EXT_BYTES);
    reads[2].cut = 1; // before the second overwrite of address 3
    assert!(!verify(&reads, &proof));
    reads[2].cut = 2;
    reads[0].value ^= F::ONE;
    assert!(!verify(&reads, &proof));
    reads[0].value ^= F::ONE;
    proof.messages[0][0] ^= F::ONE;
    assert!(!verify(&reads, &proof));
    proof.messages[0][0] ^= F::ONE;
    let mut wire = proof.opening.to_bytes();
    let pcs_bytes = wire.len();
    wire[0] ^= 1;
    if let Some(bad) = BinPcsProof::from_bytes(&wire, dsig_binfield::merkle::DigestWidth::W48) {
        proof.opening = bad;
        assert!(!verify(&reads, &proof));
    }
    println!(
        "{} reads, {} rounds, {bytes} B sumcheck + {} B values + {pcs_bytes} B Qrom128 opening = {} B excluding root and statement",
        reads.len(),
        proof.messages.len(),
        3 * BIN_EXT_BYTES,
        bytes + 3 * BIN_EXT_BYTES + pcs_bytes,
    );
}
