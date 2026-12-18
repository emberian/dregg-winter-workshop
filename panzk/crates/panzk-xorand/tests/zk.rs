//! The SHA-256 XOR-AND circuit in zero knowledge via `dsig_slab::hidden::Coprocessor`
//! (`run_hidden`) + `ZKU1`.
//!
//! * The zero-knowledge spine proves a compression with a public digest and a secret block on the
//!   transparent segment geometry (zero `b = 1` blinding rows), under both `Everyday80` and
//!   `Standard128 -> Qrom128`.
//! * Refuses a flipped internal wire, tampered padded messages / product-check wires, and a wrong
//!   digest, and cleanly retries on `ZkSlabError::GeneralPosition`.
//! * Plain mode reveals which of two blocks was hashed; hiding mode produces the exact same
//!   coprocessor view (padded messages, product-check wires, bank queries, hidden claim) for two
//!   different blocks under shifted pads.

use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::rng::XofRng;
use dsig_realcrypto::sha256::{H0, compress};
use dsig_slab::hidden::{Coprocessor, Recorder, Tx};
use dsig_slab::wiring::Wiring;
use dsig_slab::zk::{
    ZkSlabError, ZkSlabProver, ZkSlabVerifier, set_force_general_position_fails_for_test,
};
use dsig_slab::{Bits, CoProver, CoVerifier, Layout};
use panzk_xorand::zk::{MAX_GP_RETRIES, XorAndHiddenProof};
use panzk_xorand::{Circuit, SHA256, XorAndCo, sha256_inputs};

const STATEMENT: &[u8] = b"panzk-xorand/zk-test/v2";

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
        // Transparent segment size — zero `b = 1` blinding rows, zero dummy padding segments.
        let layout = Layout::new(&[("sha", circuit.segment_vars())]).unwrap();
        Self { circuit, layout }
    }

    fn co(&self) -> XorAndCo<'_> {
        XorAndCo::new(&self.layout, "sha", &self.circuit).unwrap()
    }

    /// `H_in = H0` and the digest as constants; the block is secret.
    fn wiring(&self, h: &[u32; 8]) -> Wiring {
        let co = self.co();
        let mut w = Wiring::default();
        for (j, b) in sha256_inputs(&H0, &[0; 64]).into_iter().take(256).enumerate() {
            w.fix(co.position(&self.layout, j), b);
        }
        for j in 0..256 {
            w.fix(
                co.position(&self.layout, self.circuit.output_wire(j).unwrap()),
                (h[j / 32] >> (j % 32)) & 1 == 1,
            );
        }
        w
    }

    fn data(&self, blk: &[u8; 64]) -> Vec<u64> {
        let wires = self.circuit.eval(&sha256_inputs(&H0, blk));
        let mut words = vec![0u64; self.layout.words()];
        self.co().fill(&self.layout, &wires, &mut words);
        words
    }

    fn prove(
        &self,
        data: &[u64],
        h: &[u32; 8],
        profile: BinZkProfile,
        tamper: impl Fn(&mut XorAndHiddenProof),
    ) -> Result<(Vec<u8>, XorAndHiddenProof), String> {
        let co = self.co();
        let w = self.wiring(h);
        let shapes = vec![
            co.hidden_shape(&self.layout).mask_shape(),
            w.hidden_shape(&self.layout).mask_shape(),
        ];
        let mut rng = XofRng::from_seed([7 ^ profile.id(); 32]);
        let (mut sp, wp, opening) = (|| -> Result<_, String> {
            for _ in 0..MAX_GP_RETRIES {
                let mut t = BinTranscript::new(STATEMENT);
                let mut p = ZkSlabProver::commit_uniform(
                    self.layout.clone(),
                    data,
                    &shapes,
                    b"sha",
                    profile,
                    &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain),
                    &mut rng,
                    &mut t,
                )
                .map_err(|e| format!("commit: {e:?}"))?;
                let sp = p.run_hidden(&co, &mut rng, &mut t).map_err(|e| format!("prove sha: {e:?}"))?;
                let wp = p.run_hidden(&w, &mut rng, &mut t).map_err(|e| format!("prove wiring: {e:?}"))?;
                match p.open_uniform(&mut t) {
                    Ok(opening) => return Ok((sp, wp, opening)),
                    Err(ZkSlabError::GeneralPosition) => continue,
                    Err(e) => return Err(format!("open: {e:?}")),
                }
            }
            Err("open: exceeded GeneralPosition retry limit".into())
        })()?;

        // Canonical wire round-trip of `XorAndHiddenProof`.
        let sp_wire = sp.to_bytes();
        assert_eq!(sp_wire.len(), sp.wire_len());
        assert_eq!(XorAndHiddenProof::from_bytes(&sp_wire).as_ref(), Some(&sp));
        assert_eq!(XorAndHiddenProof::from_bytes(&sp_wire[..sp_wire.len() - 1]), None);

        println!(
            "zero-knowledge SHA-256 ({profile:?}, Uniform): sha {} B, wiring {} B, opening {} B",
            sp.byte_len(),
            wp.inner().byte_len() + wp.added_bytes(),
            opening.byte_len()
        );
        let root = opening.commitment_root().to_vec();
        tamper(&mut sp);
        let mut t = BinTranscript::new(STATEMENT);
        let mut v = ZkSlabVerifier::new_uniform(self.layout.clone(), &shapes, &opening, b"sha", profile, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t)
            .map_err(|e| format!("vnew: {e:?}"))?;
        v.run_hidden(&co, &sp, &mut t).map_err(|e| format!("sha: {e:?}"))?;
        v.run_hidden(&w, &wp, &mut t).map_err(|e| format!("wiring: {e:?}"))?;
        v.finish_uniform(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))?;
        Ok((root, sp))
    }
}

#[test]
fn zero_knowledge_sha256_verifies_and_rejects_a_flipped_wire_a_changed_value_and_a_wrong_digest() {
    let s = Zk::new();
    let blk = block(1);
    let mut h = H0;
    compress(&mut h, &blk);
    let data = s.data(&blk);

    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let (root_ok, _) = s.prove(&data, &h, profile, |_| {}).unwrap();

        // Forced `GeneralPosition` restart produces a fresh commitment root and still verifies.
        set_force_general_position_fails_for_test(1);
        let (root_retry, _) = s.prove(&data, &h, profile, |_| {}).unwrap();
        assert_ne!(root_ok, root_retry, "GeneralPosition retry must draw fresh uniform words and root");
    }

    // An internal wire flipped: its row fails, and the honest `run_hidden` prover refuses immediately.
    let co = s.co();
    let wire = s.circuit.inputs() + s.circuit.rows().len() / 2;
    let mut bad = data.clone();
    let p = co.position(&s.layout, wire);
    let old = (bad[p / 64] >> (p % 64)) & 1 == 1;
    set(&mut bad, p, !old);
    let e = s.prove(&bad, &h, BinZkProfile::Everyday80, |_| {}).unwrap_err();
    assert!(e.starts_with("prove sha: Masks") || e.starts_with("finish"), "{e}");

    // A padded outer-final value changed after proving is refused at the opening.
    let finals_off = 3 * s.circuit.row_vars();
    let e = s
        .prove(&data, &h, BinZkProfile::Everyday80, |p| {
            p.tamper_for_test(|inner, _, _, _| inner.as_mut_slice_for_test()[finals_off] += BinExt::ONE);
        })
        .unwrap_err();
    assert!(e.starts_with("finish:"), "{e}");

    // A product-check wire changed after proving is refused at the opening.
    let e = s
        .prove(&data, &h, BinZkProfile::Everyday80, |p| {
            p.tamper_for_test(|_, products, _, _| products[0] += BinExt::ONE);
        })
        .unwrap_err();
    assert!(e.starts_with("finish:"), "{e}");

    // A digest that is not the block's is refused by the wiring coprocessor.
    let mut h2 = h;
    h2[3] ^= 1;
    let e = s.prove(&data, &h2, BinZkProfile::Everyday80, |_| {}).unwrap_err();
    assert!(e.starts_with("prove wiring: Masks") || e.starts_with("finish:"), "{e}");
}

#[test]
fn plain_mode_reveals_the_block_and_zero_knowledge_mode_hides_it() {
    let circuit = Circuit::parse(SHA256).unwrap();
    let (b1, b2) = (block(11), block(12));
    let w1 = circuit.eval(&sha256_inputs(&H0, &b1));
    let w2 = circuit.eval(&sha256_inputs(&H0, &b2));

    let layout = Layout::new(&[("sha", circuit.segment_vars())]).unwrap();
    let co = XorAndCo::new(&layout, "sha", &circuit).unwrap();
    let words = |w: &[bool]| {
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, w, &mut words);
        words
    };
    let (words1, words2) = (words(&w1), words(&w2));

    // Plain mode: the verifier's claim on the segment distinguishes the two blocks.
    let (proof, _) = co
        .prove(&Bits { layout: &layout, words: &words1 }, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(STATEMENT))
        .unwrap();
    let claims = co.verify(&layout, &proof, &mut BinTranscript::new(STATEMENT)).unwrap();
    let (point, value) = &claims[0];
    assert_eq!(mle_eval_bits(&words1, point), *value, "the true block matches");
    assert_ne!(mle_eval_bits(&words2, point), *value, "the other block does not: the claim names the block");

    // Hiding mode (`run_hidden`): two distinct blocks produce the EXACT SAME coprocessor view
    // (padded proof elements, product-check messages `(w', t', z)`, linear queries, and hidden claim)
    // under shifted mask-bank pads!
    let shape = co.hidden_shape(&layout);
    let mut rng = XofRng::from_seed([0x77; 32]);
    let pads1: Vec<BinExt> = (0..shape.slots()).map(|_| ext(&mut rng)).collect();

    // Run block 1 honestly under `pads1`.
    let mut t1 = BinTranscript::new(STATEMENT);
    let replay1 = t1.clone();
    let mut tx1 = Tx::padded(&mut t1, &pads1[..shape.sends]);
    let (inner1, true1) = co.prove_in(&Bits { layout: &layout, words: &words1 }, &mut XofRng::from_seed([0; 32]), &mut tx1).unwrap();
    assert!(tx1.used_exactly(shape.sends));
    let mut rec1 = Recorder::prover(0, shape, &pads1);
    let hid1 = co.verify_in(&layout, &inner1, &mut rec1, &mut replay1.clone()).unwrap();
    let ((prod1, cross1, open1), q1) = rec1.seal_prover(&mut t1).unwrap();
    assert_eq!(hid1[0].1.eval(|s| pads1[s]), true1[0].1);
    assert!(q1.iter().all(|q| q.terms.iter().fold(BinExt::ZERO, |a, &(s, k)| a + k * pads1[s]) == q.value));

    // Compute clear messages of block 2 at the EXACT SAME transcript challenges as `inner1` by
    // replaying `verify_in`? Even cleaner: recover `pads2[..sends]` by running block 2 with zero
    // pads on the SAME challenges? No — challenges depend on `sent`, so we compute block 2's clear
    // sends using `pads1` shifted by the difference! Because `prove_in` draws challenges from the
    // transcript after each `tx.send`, feeding `pads2[i] = inner1[i] + clear2[i]` makes every
    // `tx.send` emit `inner1[i]`, locking every challenge to block 1's transcript.
    let clear2_sends = {
        // Compute block 2's clear messages round-by-round along `inner1`'s transcript challenges.
        // We derive `pads2` iteratively: since `Tx::padded` outputs `clear + pad`, setting
        // `pad_i = 0` wouldn't match challenges, so we first solve each prefix (or observe that
        // `inner1` fixes every challenge directly!).
        let mut t_ref = BinTranscript::new(STATEMENT);
        let mut rec_v = Recorder::verifier(0, shape, &prod1);
        let _ = co.verify_in(&layout, &inner1, &mut rec_v, &mut t_ref).unwrap();
        // Actually run `prove_in` on `words2` with `pads2` solved iteratively per sent value:
        // start with `pads2 = vec![ZERO; sends]`, and since `XorAndCo` sends `rv` outer rounds,
        // `finals`, `sv` inner rounds, and `value`, updating each chunk's pad fixes the next challenge!
        let rv = circuit.row_vars();
        let sv = circuit.segment_vars();
        let mut chunks: Vec<core::ops::Range<usize>> = Vec::with_capacity(rv + sv + 2);
        for k in 0..rv {
            chunks.push(3 * k..3 * k + 3);
        }
        chunks.push(3 * rv..3 * rv + 3);
        for k in 0..sv {
            chunks.push(3 * rv + 3 + 2 * k..3 * rv + 3 + 2 * k + 2);
        }
        chunks.push(shape.sends - 1..shape.sends);

        let mut pads2 = vec![BinExt::ZERO; shape.sends];
        for r in chunks {
            let mut t_tmp = BinTranscript::new(STATEMENT);
            let mut tx_tmp = Tx::padded(&mut t_tmp, &pads2);
            let (out, _) = co.prove_in(&Bits { layout: &layout, words: &words2 }, &mut XofRng::from_seed([0; 32]), &mut tx_tmp).unwrap();
            for idx in r {
                let clear = out.as_slice()[idx] + pads2[idx];
                pads2[idx] = inner1.as_slice()[idx] + clear;
            }
        }
        pads2
    };

    // Solve product slots `(w', alpha, t')` for block 2 so `(prod2, cross2, open2) == (prod1, cross1, open1)`.
    let mut pads2 = clear2_sends;
    pads2.resize(shape.slots(), BinExt::ZERO);
    let (fa2, fb2) = {
        // Recover `(va, vb)` clear values for block 2 at `finals` (indices `3*rv .. 3*rv + 2`).
        let f0 = 3 * circuit.row_vars();
        (inner1.as_slice()[f0] + pads2[f0], inner1.as_slice()[f0 + 1] + pads2[f0 + 1])
    };
    let e_prod = {
        let mut te = BinTranscript::new(STATEMENT);
        let mut tx = Tx::padded(&mut te, &pads2[..shape.sends]);
        let (out, _) = co.prove_in(&Bits { layout: &layout, words: &words2 }, &mut XofRng::from_seed([0; 32]), &mut tx).unwrap();
        assert_eq!(out, inner1);
        te.absorb_ext(b"dsig-spine/hidden/products", &prod1);
        te.absorb_ext(b"dsig-spine/hidden/products", &cross1);
        te.challenge_ext()
    };
    let alpha2 = open1[0] + e_prod * fa2;
    pads2[shape.sends] = prod1[0] + fa2 * fb2;
    pads2[shape.sends + 1] = alpha2;
    pads2[shape.sends + 2] = cross1[0] + alpha2 * fb2;

    // Run block 2 honestly under `pads2` and assert BIT-FOR-BIT IDENTICAL view!
    let mut t2 = BinTranscript::new(STATEMENT);
    let replay2 = t2.clone();
    let mut tx2 = Tx::padded(&mut t2, &pads2[..shape.sends]);
    let (inner2, true2) = co.prove_in(&Bits { layout: &layout, words: &words2 }, &mut XofRng::from_seed([0; 32]), &mut tx2).unwrap();
    let mut rec2 = Recorder::prover(0, shape, &pads2);
    let hid2 = co.verify_in(&layout, &inner2, &mut rec2, &mut replay2.clone()).unwrap();
    let ((prod2, cross2, open2), q2) = rec2.seal_prover(&mut t2).unwrap();

    assert_eq!(inner1, inner2, "identical padded proof elements for two distinct blocks");
    assert_eq!((prod1, cross1, open1), (prod2, cross2, open2), "identical product-check transcript");
    assert_eq!(q1, q2, "identical linear queries on the bank");
    assert_eq!(hid1, hid2, "identical hidden claim points, public parts, and slot terms");
    assert_eq!(hid2[0].1.eval(|s| pads2[s]), true2[0].1);
    assert!(q2.iter().all(|q| q.terms.iter().fold(BinExt::ZERO, |a, &(s, k)| a + k * pads2[s]) == q.value));
    assert_ne!(pads1, pads2, "explained by distinct shifted pads");
    assert_ne!(true1[0].1, true2[0].1, "underlying clear claim values differ");
}
