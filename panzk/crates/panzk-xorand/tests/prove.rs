//! The SHA-256 circuit proved on the spine, with teeth for each of the verifier's two checks.
//! Proving test: run on a build box, not on the shared Mac.

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use dsig_slab::wiring::Wiring;
use dsig_slab::{Bits, Layout, SlabOpening, SlabProver, SlabVerifier};
use panzk_xorand::{Circuit, SHA256, Skip, XorAndCo, XorAndError, XorAndProof, sha256_inputs};

const TARGET: BinTarget = BinTarget::Qrom128;
const PROTOCOL: &[u8] = b"panzk-xorand/test";

struct Setup {
    circuit: Circuit,
    layout: Layout,
}

impl Setup {
    fn new() -> Self {
        let circuit = Circuit::parse(SHA256).unwrap();
        let layout = Layout::new(&[("sha", circuit.segment_vars())]).unwrap();
        Self { circuit, layout }
    }

    fn co(&self) -> XorAndCo<'_> {
        XorAndCo::new(&self.layout, "sha", &self.circuit).unwrap()
    }

    /// `H_in = H0` and the digest `h` as constants; the block is secret.
    fn wiring(&self, h: &[u32; 8]) -> Wiring {
        let co = self.co();
        let mut w = Wiring::default();
        for (j, b) in sha256_inputs(&H0, &[0; 64]).into_iter().take(256).enumerate() {
            w.fix(co.position(&self.layout, j), b);
        }
        for j in 0..256 {
            w.fix(co.position(&self.layout, self.circuit.output_wire(j).unwrap()), (h[j / 32] >> (j % 32)) & 1 == 1);
        }
        w
    }

    fn table(&self, wires: &[bool]) -> Vec<u64> {
        let mut words = vec![0u64; self.layout.words()];
        self.co().fill(&self.layout, wires, &mut words);
        words
    }

    fn verify(&self, h: &[u32; 8], sha: &XorAndProof, wire: &dsig_slab::wiring::WiringProof, opening: &SlabOpening, skip: Skip) -> Result<(), String> {
        let mut t = BinTranscript::new(PROTOCOL);
        let mut v = SlabVerifier::new(self.layout.clone(), &opening.commitment, TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
        // `SlabVerifier::run` with `verify_skipping` in place of `CoVerifier::verify`.
        struct Skipping<'a>(XorAndCo<'a>, Skip);
        impl dsig_slab::CoVerifier for Skipping<'_> {
            type Proof = XorAndProof;
            type Error = XorAndError;
            fn verify(&self, layout: &Layout, p: &XorAndProof, t: &mut BinTranscript) -> Result<Vec<dsig_slab::Claim>, XorAndError> {
                self.0.verify_skipping(layout, p, t, self.1)
            }
        }
        v.run(&Skipping(self.co(), skip), sha, &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(&self.wiring(h), wire, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }
}

fn block(seed: u8) -> [u8; 64] {
    let mut b = [0u8; 64];
    XofRng::from_seed([seed; 32]).fill(&mut b);
    b
}

#[test]
fn honest_and_wrong_digest() {
    let s = Setup::new();
    let blk = block(1);
    let mut h = H0;
    compress(&mut h, &blk);
    let wires = s.circuit.eval(&sha256_inputs(&H0, &blk));
    let mut rng = XofRng::from_seed([2; 32]);
    let mut t = BinTranscript::new(PROTOCOL);
    let mut p = SlabProver::commit(s.layout.clone(), s.table(&wires), TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
    let sha = p.run(&s.co(), &mut rng, &mut t).unwrap();
    let wire = p.run(&s.wiring(&h), &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    s.verify(&h, &sha, &wire, &opening, Skip::None).unwrap();
    let mut wrong = h;
    wrong[5] ^= 1 << 9;
    assert!(s.verify(&wrong, &sha, &wire, &opening, Skip::None).is_err());
}

/// The prover commits the honest wires with one output bit flipped and claims the digest with
/// that bit flipped, which is not the hash of any block it knows. The wiring holds; the row that
/// defines that output wire does not. The outer zero-check rejects; without its final check the
/// whole proof, opening included, is accepted.
#[test]
fn falsifier_outer_check_rejects_broken_row() {
    let s = Setup::new();
    let blk = block(3);
    let mut h = H0;
    compress(&mut h, &blk);
    let mut wires = s.circuit.eval(&sha256_inputs(&H0, &blk));
    let j = 77;
    let o = s.circuit.output_wire(j).unwrap();
    wires[o] = !wires[o];
    let mut lie = h;
    lie[j / 32] ^= 1 << (j % 32);
    assert!(!s.circuit.sat(&wires));

    let mut rng = XofRng::from_seed([4; 32]);
    let mut t = BinTranscript::new(PROTOCOL);
    let mut p = SlabProver::commit(s.layout.clone(), s.table(&wires), TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
    let sha = p.run(&s.co(), &mut rng, &mut t).unwrap();
    let wire = p.run(&s.wiring(&lie), &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    let err = s.verify(&lie, &sha, &wire, &opening, Skip::None).unwrap_err();
    assert!(err.contains("Outer"), "{err}");
    s.verify(&lie, &sha, &wire, &opening, Skip::Outer).unwrap();
}

/// The same lie, but the prover runs the outer zero-check on row vectors in which the broken
/// row is repaired (its `c` bit flipped), so the zero-check is honest about those vectors and
/// its final check passes. They are not the vectors the table determines: the inner sumcheck
/// rejects; without its final check the whole proof is accepted.
#[test]
fn falsifier_inner_check_rejects_lying_row_vectors() {
    let s = Setup::new();
    let blk = block(5);
    let mut h = H0;
    compress(&mut h, &blk);
    let mut wires = s.circuit.eval(&sha256_inputs(&H0, &blk));
    let j = 200;
    let o = s.circuit.output_wire(j).unwrap();
    wires[o] = !wires[o];
    let mut lie = h;
    lie[j / 32] ^= 1 << (j % 32);

    let co = s.co();
    let words = s.table(&wires);
    let c = &s.circuit;
    let size = 1usize << c.row_vars();
    let (mut a, mut b, mut cc) = (vec![false; size], vec![false; size], vec![false; size]);
    let seg: Vec<bool> = (0..1usize << c.segment_vars()).map(|i| wires.get(i).copied().unwrap_or(false)).collect();
    for (k, r) in c.rows().iter().enumerate() {
        a[k] = r.a.eval(&seg);
        b[k] = r.b.eval(&seg);
        cc[k] = r.c.eval(&seg) ^ seg[r.out as usize];
        if a[k] & b[k] != cc[k] {
            cc[k] = !cc[k];
        }
    }
    let mut rng = XofRng::from_seed([6; 32]);
    let mut t = BinTranscript::new(PROTOCOL);
    let mut p = SlabProver::commit(s.layout.clone(), words.clone(), TARGET, dsig_binfield::Destination::Offchain, b"", &mut t).unwrap();
    // The lying coprocessor, run through the spine like any other.
    struct Lying<'a> {
        co: XorAndCo<'a>,
        seg: Vec<bool>,
        vectors: [Vec<bool>; 3],
    }
    impl dsig_slab::CoProver for Lying<'_> {
        type Proof = XorAndProof;
        type Error = XorAndError;
        fn prove(&self, table: &Bits<'_>, _: &mut XofRng, t: &mut BinTranscript) -> Result<(XorAndProof, Vec<dsig_slab::Claim>), XorAndError> {
            let tau = self.co.bind_prover(table.layout, t)?;
            self.co.prove_vectors(table, &self.seg, self.vectors.clone(), tau, t)
        }
    }
    let sha = p.run(&Lying { co, seg, vectors: [a, b, cc] }, &mut rng, &mut t).unwrap();
    let wire = p.run(&s.wiring(&lie), &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    let err = s.verify(&lie, &sha, &wire, &opening, Skip::None).unwrap_err();
    assert!(err.contains("Inner"), "{err}");
    s.verify(&lie, &sha, &wire, &opening, Skip::Inner).unwrap();
}
