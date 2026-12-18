//! A private-column check in fresh Slab ZK: the provider keeps a ZODA-encoded GF(2^64) matrix and per-column
//! salts, publishes one salted digest per column, and for each job proves inside one XOR-AND circuit that the
//! hashed folded row `u = L^T W` and one sampled column satisfy `E(u)_j = L^T c_j`, revealing only the answer bit.
//! The fixture is a 4 x 4 matrix with one sampled column per job, so its soundness is deliberately tiny (3/16 per
//! fixed attempt); it measures sizes and costs, see docs/notes/syndropil/registration.md.
//!
//! `DSIG_THREADS=2 cargo run --locked --release -p panzk-xorand --example private_column`
use dsig_binfield::{
    BinTranscript, BinZkProfile, GF2_64 as F,
    wire::{Reader, Writer},
    zoda::lch_encode_gf64,
};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, pad, sha256 as hash};
use dsig_slab::{
    Layout,
    hidden::{Coprocessor, HiddenProof},
    wiring::{Wiring, WiringProof},
    zk::{ZkSlabProver, ZkSlabVerifier, ZkUniformOpening},
};
use panzk_xorand::{
    Circuit, Lin, Row, XorAndCo, XorAndHiddenProof, sha256, sha256_block_wire, sha256_inputs,
};
use std::{array::from_fn, io::Read, time::Instant};

const DOMAIN: &[u8] = b"syndropil/private-column/v1";
const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const SHA: usize = 768;
type Vector = [F; 4];
type Digest = [u8; 32];
type Book = [Digest; 16];

fn random<const N: usize>() -> [u8; N] {
    let mut v = [0; N];
    std::fs::File::open("/dev/urandom")
        .unwrap()
        .read_exact(&mut v)
        .unwrap();
    v
}
fn dot(a: Vector, b: Vector) -> F {
    a.into_iter().zip(b).fold(F::ZERO, |s, (x, y)| s + x * y)
}
fn encode(a: Vector) -> Vec<F> {
    lch_encode_gf64(&a, 2)
}
// Four 64-bit words, 16-byte salt. Index 16 denotes the folded row.
fn message(index: usize, words: Vector) -> Vec<u8> {
    let mut m = b"REGv1/".to_vec();
    m.push(index as u8);
    m.extend(random::<16>());
    for w in words {
        m.extend(w.0.to_le_bytes())
    }
    m
}
fn wire(byte: usize, bit: usize) -> usize {
    sha256_block_wire(byte / 4, 8 * (3 - byte % 4) + bit)
}

#[derive(Clone)]
struct Statement {
    book: Book,
    job: Digest,
    left: Vector,
    right: Vector,
    folded: Digest,
    answer: bool,
}
impl Statement {
    fn context(&self) -> Vec<u8> {
        let mut bytes = DOMAIN.to_vec();
        for h in self.book {
            bytes.extend(h)
        }
        bytes.extend(self.job);
        for x in self.left.into_iter().chain(self.right) {
            bytes.extend(x.0.to_le_bytes())
        }
        bytes.extend(self.folded);
        bytes.push(self.answer as u8);
        bytes
    }
    fn sample(&self) -> usize {
        BinTranscript::new(&self.context()).challenge_index(4)
    }
    fn transcript(&self, g: &Circuit) -> BinTranscript {
        let mut ctx = self.context();
        ctx.extend(g.digest());
        BinTranscript::new(&ctx)
    }
    // Compile only public linear maps. The folded row and sampled column
    // are the very same private input wires consumed by SHA-256.
    fn circuit(&self) -> Circuit {
        let j = self.sample();
        let sha = sha256();
        let mut rows = Vec::new();
        let mut outputs = Vec::new();
        let mut checks = vec![Lin::zero(); 65];
        for side in 0..2 {
            let shift = |w: u32| {
                if w < SHA as u32 {
                    w + (side * SHA) as u32
                } else {
                    w + (SHA + side * sha.rows().len()) as u32
                }
            };
            let lift = |x: &Lin| Lin {
                c: x.c,
                ws: x.ws.iter().copied().map(shift).collect(),
            };
            rows.extend(sha.rows().iter().map(|r| Row {
                out: shift(r.out),
                a: lift(&r.a),
                b: lift(&r.b),
                c: lift(&r.c),
            }));
            outputs.extend(sha.outputs().iter().map(lift));
            for i in 0..4 {
                let mut one = [F::ZERO; 4];
                one[i] = F::ONE;
                let factor = if side == 0 {
                    encode(one)[j]
                } else {
                    self.left[i]
                };
                for b in 0..64 {
                    let input = shift(wire(23 + 8 * i + b / 8, b % 8) as u32);
                    let elem = F(1 << b);
                    let prod = (factor * elem).0;
                    for k in 0..64 {
                        if (prod >> k) & 1 != 0 {
                            checks[k].ws.push(input)
                        }
                    }
                    if side == 0 && (self.right[i] * elem).0 & 1 != 0 {
                        checks[64].ws.push(input)
                    }
                }
            }
        }
        for c in checks {
            let out = (2 * SHA + rows.len()) as u32;
            rows.push(Row {
                out,
                a: Lin::zero(),
                b: Lin::zero(),
                c,
            });
            outputs.push(Lin::wire(out));
        }
        Circuit::from_rows(2 * SHA, rows, outputs).unwrap()
    }
    fn expected(&self) -> Vec<bool> {
        let mut bits = Vec::new();
        for h in [self.folded, self.book[self.sample()]] {
            for w in h.chunks_exact(4) {
                let v = u32::from_be_bytes(w.try_into().unwrap());
                bits.extend((0..32).map(|i| v >> i & 1 != 0));
            }
        }
        bits.extend([false; 64]);
        bits.push(self.answer);
        bits
    }
    fn pins(&self, g: &Circuit, layout: &Layout, co: &XorAndCo) -> Wiring {
        let mut pins = Wiring::default();
        for (side, idx) in [16, self.sample()].into_iter().enumerate() {
            let mut public = [true; SHA];
            for byte in 7..55 {
                for bit in 0..8 {
                    public[wire(byte, bit)] = false;
                }
            }
            let mut blank = [0; 55];
            blank[..6].copy_from_slice(b"REGv1/");
            blank[6] = idx as u8;
            for (i, v) in sha256_inputs(&H0, &pad(&blank)[0]).into_iter().enumerate() {
                if public[i] {
                    pins.fix(co.position(layout, side * SHA + i), v)
                }
            }
        }
        for (i, v) in self.expected().into_iter().enumerate() {
            pins.fix(co.position(layout, g.output_wire(i).unwrap()), v)
        }
        pins
    }
    fn prove(&self, g: &Circuit, w: &[bool]) -> Vec<u8> {
        assert_eq!(g.output_bits(w), self.expected());
        let layout = Layout::new(&[("link", g.segment_vars())]).unwrap();
        let co = XorAndCo::new(&layout, "link", g).unwrap();
        let wiring = self.pins(g, &layout, &co);
        let shapes = [
            co.hidden_shape(&layout).mask_shape(),
            wiring.hidden_shape(&layout).mask_shape(),
        ];
        let mut data = vec![0; layout.words()];
        co.fill(&layout, w, &mut data);
        let mut rng = XofRng::from_seed(random());
        let mut t = self.transcript(g);
        let mut p =
            ZkSlabProver::commit_uniform(layout, &data, &shapes, DOMAIN, PROFILE, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
                .unwrap();
        let gate = p.run_hidden(&co, &mut rng, &mut t).unwrap().to_bytes();
        let pins = p.run_hidden(&wiring, &mut rng, &mut t).unwrap();
        let opening = p.open_uniform(&mut t).unwrap();
        let mut writer = Writer::new();
        writer.count(gate.len());
        writer.part(&gate);
        pins.write_with(&mut writer, &pins.inner().to_bytes());
        writer.part(&opening.to_bytes());
        writer.finish()
    }
    fn verify(&self, proof: &[u8]) -> Option<()> {
        let g = self.circuit();
        let layout = Layout::new(&[("link", g.segment_vars())]).ok()?;
        let co = XorAndCo::new(&layout, "link", &g).ok()?;
        let wiring = self.pins(&g, &layout, &co);
        let shapes = [
            co.hidden_shape(&layout).mask_shape(),
            wiring.hidden_shape(&layout).mask_shape(),
        ];
        let mut r = Reader::new(proof);
        let len = r.count()?;
        let gate = XorAndHiddenProof::from_bytes(r.part(len)?)?;
        let pins = HiddenProof::read_with(&mut r, WiringProof::from_bytes)?;
        let opening = ZkUniformOpening::from_bytes(r.rest())?;
        let mut t = self.transcript(&g);
        let mut v =
            ZkSlabVerifier::new_uniform(layout, &shapes, &opening, DOMAIN, PROFILE, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t).ok()?;
        v.run_hidden(&co, &gate, &mut t).ok()?;
        v.run_hidden(&wiring, &pins, &mut t).ok()?;
        v.finish_uniform(&opening, &mut t).ok()
    }
}

fn main() {
    let start = Instant::now();
    let matrix: [Vector; 4] = from_fn(|_| from_fn(|_| F(u64::from_le_bytes(random()))));
    let encoded = matrix.map(encode);
    let columns: [Vec<u8>; 16] = from_fn(|j| message(j, from_fn(|i| encoded[i][j])));
    let book = from_fn(|j| hash(&columns[j]));
    println!(
        "setup {:?}, public book {} B",
        start.elapsed(),
        std::mem::size_of::<Book>()
    );
    for run in 0..2 {
        let left = [F(3), F(5), F(13), F(17)];
        let right = [F(19), F(23), F(29), F(41)];
        let start = Instant::now();
        let direct = dot(left, matrix.map(|r| dot(r, right)));
        let clear = start.elapsed();
        let u = from_fn(|j| dot(left, from_fn(|i| matrix[i][j])));
        let row = message(16, u);
        let s = Statement {
            book,
            job: random(),
            left,
            right,
            folded: hash(&row),
            answer: direct.0 & 1 != 0,
        };
        let j = s.sample();
        let g = s.circuit();
        let witness = |row: &[u8]| {
            let inputs = [row, columns[j].as_slice()]
                .into_iter()
                .flat_map(|m| sha256_inputs(&H0, &pad(m)[0]))
                .collect::<Vec<_>>();
            g.eval(&inputs)
        };
        let w = witness(&row);
        let mut changed = row.clone();
        for b in changed[23..].chunks_exact_mut(8) {
            b[0] ^= 1;
        }
        // A constant offset survives at every challenge, even if the
        // verifier were to accept the altered hash and answer.
        assert_ne!(&g.output_bits(&witness(&changed))[512..576], &[false; 64]);
        let built = start.elapsed();
        let begin = Instant::now();
        let proof = s.prove(&g, &w);
        let prove = begin.elapsed();
        let begin = Instant::now();
        assert!(s.verify(&proof).is_some());
        println!(
            "run {run}, sample {j}, clear {clear:?}, through build {built:?}, {} rows, {} B, prove {prove:?}, verify {:?}",
            g.rows().len(),
            proof.len(),
            begin.elapsed()
        );
        let mut bad = s.clone();
        bad.job[0] ^= 1;
        assert!(bad.verify(&proof).is_none());
        let mut bad = s.clone();
        bad.book[(j + 1) % 16][0] ^= 1;
        assert!(bad.verify(&proof).is_none());
        let mut bad = s.clone();
        bad.answer ^= true;
        assert!(bad.verify(&proof).is_none());
        assert!(s.verify(&proof[..proof.len() - 1]).is_none());
    }
}
