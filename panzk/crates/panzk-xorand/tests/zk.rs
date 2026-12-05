//! The SHA-256 XOR-AND circuit in zero knowledge.
//!
//! * The zero-knowledge spine proves a compression with a public digest and a secret block, and
//!   rejects a flipped internal wire, a changed revealed value and a wrong digest.
//! * The plain coprocessor reveals which of two blocks was hashed: a verifier holding a candidate
//!   block recomputes the revealed value and matches the true block only. With the zero-knowledge
//!   coprocessor the same check matches neither. For the second block, random bits solved from
//!   the revealed points reproduce every value the first block's proof reveals, while the plain
//!   coprocessor's values for the two blocks differ.
//!
//! Proving test: run on a build box, not on the shared Mac.

use dsig_binfield::poly::{eq_table, mle_eval_bits};
use dsig_binfield::zk_sumcheck::Char2Mask;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use dsig_spine::wiring::{Wiring, WiringZk};
use dsig_spine::zk::{ZkBits, ZkCoProver, ZkCoVerifier, ZkSpineProver, ZkSpineVerifier};
use dsig_spine::{Bits, CoProver, CoVerifier, Layout};
use panzk_xorand::zk::{BLIND_VARS, XorAndZkCo, XorAndZkProof, segment_eval};
use panzk_xorand::{Circuit, SHA256, XorAndCo, sha256_inputs};

const STATEMENT: &[u8] = b"panzk-xorand/zk-test";

fn block(seed: u8) -> [u8; 64] {
    let mut b = [0u8; 64];
    XofRng::from_seed([seed; 32]).fill(&mut b);
    b
}

fn ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn set(words: &mut [u64], p: usize, b: bool) {
    words[p / 64] = (words[p / 64] & !(1 << (p % 64))) | ((b as u64) << (p % 64));
}

struct Zk {
    circuit: Circuit,
    layout: Layout,
}

impl Zk {
    fn new() -> Self {
        let circuit = Circuit::parse(SHA256).unwrap();
        let vars = XorAndZkCo::segment_vars(&circuit);
        // A second segment brings the table to the smallest size the hiding opening accepts.
        let layout = Layout::new(&[("sha", vars), ("pad", vars)]).unwrap();
        assert!(layout.bit_vars() + 1 >= 18);
        Self { circuit, layout }
    }

    fn co(&self) -> XorAndZkCo<'_> {
        XorAndZkCo::new(&self.layout, "sha", &self.circuit).unwrap()
    }

    /// `H_in = H0` and the digest as constants; the block is secret.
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

    fn data(&self, blk: &[u8; 64], seed: u8) -> Vec<u64> {
        let wires = self.circuit.eval(&sha256_inputs(&H0, blk));
        let mut words = vec![0u64; self.layout.words()];
        self.co().fill(&self.layout, &wires, &mut words, &mut XofRng::from_seed([seed; 32]));
        words
    }

    fn prove(&self, data: &[u64], h: &[u32; 8], tamper: impl Fn(&mut XorAndZkProof)) -> Result<(), String> {
        let co = self.co();
        let w = self.wiring(h);
        let wz = WiringZk(&w);
        let shapes = vec![ZkCoProver::mask_degrees(&co, &self.layout), ZkCoProver::mask_degrees(&wz, &self.layout)];
        let mut rng = XofRng::from_seed([7; 32]);
        let mut t = BinTranscript::new(STATEMENT);
        let mut p = ZkSpineProver::commit(self.layout.clone(), data, &shapes, b"sha", &mut rng, &mut t).map_err(|e| format!("{e:?}"))?;
        let mut sp = p.run(&co, &mut rng, &mut t).map_err(|e| format!("prove sha: {e:?}"))?;
        let wp = p.run(&wz, &mut rng, &mut t).map_err(|e| format!("prove wiring: {e:?}"))?;
        let opening = p.open(&mut t).map_err(|e| format!("open: {e:?}"))?;
        println!("zero-knowledge SHA-256: sha {} B, wiring {} B, opening {} B", sp.byte_len(), wp.byte_len(), opening.byte_len());
        tamper(&mut sp);
        let mut t = BinTranscript::new(STATEMENT);
        let mut v = ZkSpineVerifier::new(self.layout.clone(), &shapes, &opening, b"sha", &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(&co, &sp, &mut t).map_err(|e| format!("sha: {e:?}"))?;
        v.run(&wz, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))
    }
}

#[test]
fn zero_knowledge_sha256_verifies_and_rejects_a_flipped_wire_a_changed_value_and_a_wrong_digest() {
    let s = Zk::new();
    let blk = block(1);
    let mut h = H0;
    compress(&mut h, &blk);
    let data = s.data(&blk, 2);
    s.prove(&data, &h, |_| {}).unwrap();

    // An internal wire flipped: its row fails, and no wiring constraint reads it.
    let co = s.co();
    let wire = s.circuit.inputs() + s.circuit.rows().len() / 2;
    let mut bad = data.clone();
    let p = co.position(&s.layout, wire);
    let old = (bad[p / 64] >> (p % 64)) & 1 == 1;
    set(&mut bad, p, !old);
    let e = s.prove(&bad, &h, |_| {}).unwrap_err();
    assert!(e.starts_with("sha: Coprocessor(Outer)") || e.starts_with("finish"), "{e}");

    // A revealed row value changed after proving.
    let e = s.prove(&data, &h, |p| p.finals[0] += BinExt::ONE).unwrap_err();
    assert!(e.starts_with("sha: Coprocessor("), "{e}");

    // A digest that is not the block's.
    let mut h2 = h;
    h2[3] ^= 1;
    let e = s.prove(&data, &h2, |_| {}).unwrap_err();
    assert!(e.starts_with("wiring") || e.starts_with("finish"), "{e}");
}

/// `GF(2)`-combination of `vs` summing to `target`, if one exists.
fn solve(vs: &[BinExt], target: BinExt) -> Option<Vec<bool>> {
    let bits = |x: BinExt| -> [u64; 5] { core::array::from_fn(|i| x.0[i].0) };
    let get = |x: &[u64], p: usize| (x[p / 64] >> (p % 64)) & 1 == 1;
    let n = vs.len();
    let mut basis: Vec<([u64; 5], Vec<u64>, usize)> = Vec::new();
    for (j, &v) in vs.iter().enumerate() {
        let mut x = bits(v);
        let mut c = vec![0u64; n.div_ceil(64)];
        c[j / 64] |= 1 << (j % 64);
        for (b, bc, p) in &basis {
            if get(&x, *p) {
                x.iter_mut().zip(b).for_each(|(a, y)| *a ^= y);
                c.iter_mut().zip(bc).for_each(|(a, y)| *a ^= y);
            }
        }
        if let Some(p) = (0..320).find(|&p| get(&x, p)) {
            basis.push((x, c, p));
        }
    }
    let mut x = bits(target);
    let mut c = vec![0u64; n.div_ceil(64)];
    for (b, bc, p) in &basis {
        if get(&x, *p) {
            x.iter_mut().zip(b).for_each(|(a, y)| *a ^= y);
            c.iter_mut().zip(bc).for_each(|(a, y)| *a ^= y);
        }
    }
    (x == [0; 5]).then(|| (0..n).map(|j| get(&c, j)).collect())
}

#[test]
fn plain_mode_reveals_the_block_and_zero_knowledge_mode_hides_it() {
    let circuit = Circuit::parse(SHA256).unwrap();
    let (b1, b2) = (block(11), block(12));
    let w1 = circuit.eval(&sha256_inputs(&H0, &b1));
    let w2 = circuit.eval(&sha256_inputs(&H0, &b2));

    // Plain: the verifier's claim on the segment, checked against each candidate block.
    let plain_layout = Layout::new(&[("sha", circuit.segment_vars())]).unwrap();
    let plain = XorAndCo::new(&plain_layout, "sha", &circuit).unwrap();
    let words = |w: &[bool]| {
        let mut words = vec![0u64; plain_layout.words()];
        plain.fill(&plain_layout, w, &mut words);
        words
    };
    let (words1, words2) = (words(&w1), words(&w2));
    let (proof, _) = plain
        .prove(&Bits { layout: &plain_layout, words: &words1 }, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(STATEMENT))
        .unwrap();
    let claims = plain.verify(&plain_layout, &proof, &mut BinTranscript::new(STATEMENT)).unwrap();
    let (point, value) = &claims[0];
    assert_eq!(mle_eval_bits(&words1, point), *value, "the true block matches");
    assert_ne!(mle_eval_bits(&words2, point), *value, "the other block does not: the claim names the block");

    // Zero knowledge: the coprocessor alone, masks drawn here.
    let s = Zk::new();
    let co = s.co();
    let shape = co.shape.clone();
    let mut rng = XofRng::from_seed([3; 32]);
    let mut data1 = vec![0u64; s.layout.words()];
    co.fill(&s.layout, &w1, &mut data1, &mut rng);
    let masks: Vec<Char2Mask> = ZkCoProver::mask_degrees(&co, &s.layout).iter().map(|d| Char2Mask::random(d, || ext(&mut rng))).collect();
    let (proof, _, _) = co
        .prove_zk(&ZkBits { layout: &s.layout, words: &data1 }, &masks, &mut rng, &mut BinTranscript::new(STATEMENT))
        .unwrap();
    let (claims, _) = co.verify_zk(&s.layout, &proof, &mut BinTranscript::new(STATEMENT)).unwrap();
    let (rho, _, rho2) = co.replay_points(&s.layout, &proof, &mut BinTranscript::new(STATEMENT)).unwrap();
    let revealed = [proof.finals[0], proof.finals[1], proof.finals[2], proof.value];
    assert_eq!(claims[0].value, proof.value);

    // The segment bits: the wires, then the blinding wires and the upper half as given.
    let seg_bits = |w: &[bool], r: &[bool], upper: &[bool]| -> Vec<bool> {
        let n = 1usize << shape.vars;
        let half = n / 2;
        (0..n)
            .map(|i| {
                if i < w.len() {
                    w[i]
                } else if i >= shape.w0 && i < shape.w0 + r.len() {
                    r[i - shape.w0]
                } else if i >= half {
                    upper[i - half]
                } else {
                    false
                }
            })
            .collect()
    };
    let b = 1usize << BLIND_VARS;
    let zero_r = vec![false; 3 * b];
    let zero_upper = vec![false; 1 << (shape.vars - 1)];
    // The candidate check of the plain mode, on the data alone: neither block matches.
    for w in [&w1, &w2] {
        assert_ne!(co.revealed(&seg_bits(w, &zero_r, &zero_upper), &rho, &rho2), revealed, "a candidate's data alone does not give the revealed values");
    }

    // Random bits for the second block, solved at the revealed points, give every revealed
    // value of the first block's proof.
    let e = eq_table(&rho);
    let data2 = co.revealed(&seg_bits(&w2, &zero_r, &zero_upper), &rho, &rho2);
    let row_vectors: Vec<BinExt> = (0..b).map(|j| e[shape.r0 + j]).collect();
    let mut r = Vec::with_capacity(3 * b);
    for k in 0..3 {
        r.extend(solve(&row_vectors, revealed[k] + data2[k]).expect("the blinding rows span"));
    }
    let partial = seg_bits(&w2, &r, &zero_upper);
    let f = eq_table(&rho2);
    let half = 1usize << (shape.vars - 1);
    let upper_vectors: Vec<BinExt> = (0..1024).map(|i| f[half + i]).collect();
    let mut upper = solve(&upper_vectors, revealed[3] + segment_eval(&partial, &rho2)).expect("the upper half spans");
    upper.resize(half, false);
    let m2 = seg_bits(&w2, &r, &upper);
    assert!(circuit.sat(&m2[..circuit.wires()]), "the second block's wires satisfy every row");
    assert_eq!(co.revealed(&m2, &rho, &rho2), revealed, "the second block reveals the first block's values");

    // The plain coprocessor has no random bits: its values at the same points differ.
    let plain_values = |w: &[bool]| {
        let m: Vec<bool> = (0..1usize << shape.vars).map(|i| w.get(i).copied().unwrap_or(false)).collect();
        let size = 1usize << shape.row_vars;
        let (mut a, mut bb, mut c) = (vec![false; size], vec![false; size], vec![false; size]);
        for (k, row) in circuit.rows().iter().enumerate() {
            a[k] = row.a.eval(&m);
            bb[k] = row.b.eval(&m);
            c[k] = row.c.eval(&m) ^ m[row.out as usize];
        }
        let dot = |v: &[bool]| v.iter().zip(&e).fold(BinExt::ZERO, |s, (&x, &y)| if x { s + y } else { s });
        [dot(&a), dot(&bb), dot(&c), segment_eval(&m, &rho2)]
    };
    assert_ne!(plain_values(&w1), plain_values(&w2));
}

#[test]
fn rows_hide_refuses_points_without_rank_or_with_a_zero_selector() {
    use panzk_xorand::zk::rows_hide;
    let mut rng = XofRng::from_seed([5; 32]);
    let good: Vec<BinExt> = (0..BLIND_VARS + 3).map(|_| ext(&mut rng)).collect();
    assert!(rows_hide(&good));
    let mut zero_sel = good.clone();
    zero_sel[BLIND_VARS + 1] = BinExt::ZERO;
    assert!(!rows_hide(&zero_sel));
    let mut boolean_lo = good.clone();
    boolean_lo[..BLIND_VARS].iter_mut().for_each(|x| *x = BinExt::ONE);
    assert!(!rows_hide(&boolean_lo));
}
