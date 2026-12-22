//! Differential KAT between the bare verifier's Rust replay ([`verify_replay`] with
//! [`Binding::Bare`], whose refusals name the check) and its Lean model
//! (`Dsig.Spine.BinPcsVerify`), with the verifier that runs ([`verify`], at `GF(2^320)` the compiled
//! `BinPcsC.verifyBoundAll`) asserted to accept exactly the cases the replay accepts: honest
//! openings at plan-table shapes (one and two stages, both targets, one and several claims, with
//! and without grinding) and, for each refusal `verify_inner` can reach, proofs, claims,
//! parameters or commitments changed to reach it. Each case records the transcript's protocol
//! label, the parameters' descriptor, the commitment root, the claims, the proof bytes and the
//! Rust verdict (`decode` when `BinPcsProof::from_bytes` refuses the bytes).
//! `lean/Dsig/Spine/BinPcsVerifyKatData.lean` holds the cases and
//! `Dsig.Spine.BinPcsVerifyKat` checks that the Lean verdict is the same on every one. The test
//! fails if that file is not what this side produces now; with `DSIG_WRITE_BINPCS_KAT=1` it
//! rewrites it.

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest};
use super::*;
use crate::poly::mle_eval_bits;
use dsig_field::rng::SplitMix64;
use std::collections::BTreeSet;
use std::fmt::Write as _;

const OUT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Spine/BinPcsVerifyKatData.lean");

type Claims = Vec<(Vec<BinExt>, BinExt)>;

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

fn rand_ext(rng: &mut SplitMix64) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

fn verdict(r: Result<(), BinPcsError>) -> String {
    match r {
        Ok(()) => "ok".into(),
        Err(BinPcsError::Size) => "size".into(),
        Err(BinPcsError::Claims) => "claims".into(),
        Err(BinPcsError::RingSwitch) => "ringswitch".into(),
        Err(BinPcsError::Sumcheck) => "sumcheck".into(),
        Err(BinPcsError::BaseFoldSumcheck) => "basefoldsumcheck".into(),
        Err(BinPcsError::FinalPoly) => "finalpoly".into(),
        Err(BinPcsError::Pow) => "pow".into(),
        Err(BinPcsError::Merkle { tree }) => format!("merkle:{tree}"),
        Err(BinPcsError::FoldConsistency { tree }) => format!("foldconsistency:{tree}"),
        Err(BinPcsError::Shape) => "shape".into(),
        Err(BinPcsError::Refused) => "refused".into(),
        Err(BinPcsError::Field) => "field".into(),
    }
}

/// An honest opening: its parameters, commitment, claims, proof and transcript label.
struct Instance {
    name: String,
    params: BinPcsParams,
    comm: BinCommitment,
    claims: Claims,
    proof: BinPcsProof,
    protocol: Vec<u8>,
}

fn random_claims(rng: &mut SplitMix64, words: &[u64], bit_vars: usize, n: usize) -> Claims {
    (0..n)
        .map(|_| {
            let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(rng)).collect();
            let v = mle_eval_bits(words, &z);
            (z, v)
        })
        .collect()
}

fn instance(name: &str, bit_vars: usize, target: BinTarget, n_claims: usize, seed: u64) -> Instance {
    let mut rng = SplitMix64::new(seed);
    let params = BinPcsParams::for_target(bit_vars, target).expect("a plan-table shape");
    let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
    let (comm, state) = commit(&params, &words);
    let claims = random_claims(&mut rng, &words, bit_vars, n_claims);
    let protocol = format!("binpcs-kat/{name}").into_bytes();
    let proof = open(&params, &state, &claims, &mut BinTranscript::new(&protocol)).expect("honest opening");
    Instance { name: name.into(), params, comm, claims, proof, protocol }
}

#[derive(Default)]
struct Kat {
    lines: Vec<String>,
    verdicts: BTreeSet<String>,
}

impl Kat {
    /// Verify `bytes` as the Rust does and record the case.
    fn case(&mut self, name: &str, protocol: &[u8], params: &BinPcsParams, root: &BinDigest, claims: &Claims, bytes: &[u8]) -> String {
        let v = match BinPcsProof::from_bytes(bytes, params.digest_width()) {
            None => "decode".to_string(),
            Some(p) => {
                let comm = BinCommitment { root: *root };
                let replay =
                    verify_replay(Binding::Bare, params, &comm, claims, None, &p, FiberWire::Full, &mut BinTranscript::new(protocol));
                let runs = verify(params, &comm, claims, &p, &mut BinTranscript::new(protocol));
                assert_eq!(runs.is_ok(), replay.is_ok(), "{name}: the verifier that runs ({runs:?}) and the replay ({replay:?})");
                verdict(replay)
            }
        };
        let cl = if claims.is_empty() {
            "-".to_string()
        } else {
            claims
                .iter()
                .map(|(z, val)| {
                    let zb: Vec<u8> = z.iter().flat_map(|e| e.to_bytes()).collect();
                    format!("{}:{}", hex(&zb), hex(&val.to_bytes()))
                })
                .collect::<Vec<_>>()
                .join(",")
        };
        let desc_bytes: Vec<u8> = params.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect();
        self.lines.push(format!("case {name} {} {} {} {cl} {} {v}", hex(protocol), hex(&desc_bytes), hex(root), hex(bytes)));
        self.verdicts.insert(v.clone());
        v
    }

    fn honest(&mut self, inst: &Instance) -> String {
        self.case(&format!("{}/honest", inst.name), &inst.protocol, &inst.params, &inst.comm.root, &inst.claims, &inst.proof.to_bytes())
    }

    fn proof(&mut self, inst: &Instance, tag: &str, f: impl FnOnce(&mut BinPcsProof)) -> String {
        let mut p = inst.proof.clone();
        f(&mut p);
        self.case(&format!("{}/{tag}", inst.name), &inst.protocol, &inst.params, &inst.comm.root, &inst.claims, &p.to_bytes())
    }

    fn bytes(&mut self, inst: &Instance, tag: &str, f: impl FnOnce(&mut Vec<u8>)) -> String {
        let mut b = inst.proof.to_bytes();
        f(&mut b);
        self.case(&format!("{}/{tag}", inst.name), &inst.protocol, &inst.params, &inst.comm.root, &inst.claims, &b)
    }

    fn claims(&mut self, inst: &Instance, tag: &str, f: impl FnOnce(&mut Claims)) -> String {
        let mut c = inst.claims.clone();
        f(&mut c);
        self.case(&format!("{}/{tag}", inst.name), &inst.protocol, &inst.params, &inst.comm.root, &c, &inst.proof.to_bytes())
    }

    /// Every refusal a change to the proof, its bytes, the claims, the parameters or the root
    /// reaches at this instance's shape.
    fn tampers(&mut self, inst: &Instance) {
        let p = &inst.params;
        let (word_vars, total_folds, stages) = (p.word_vars, p.total_folds(), p.fold_schedule.len());
        assert_eq!(self.proof(inst, "lane", |q| q.lane_evals[0][5] ^= BinExt::ONE), "ringswitch");
        assert_eq!(self.claims(inst, "value", |c| c[0].1 ^= BinExt::ONE), "ringswitch");
        assert_eq!(self.proof(inst, "sumcheck_fold", |q| q.sumcheck[0][1] ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "sumcheck_tail", |q| q.sumcheck[word_vars - 1][0] ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "fold_term", |q| q.fold_terms[total_folds - 1][1] ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "final_low", |q| q.final_coeffs[3] ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "final_high", |q| *q.final_coeffs.last_mut().unwrap() ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "base_fiber", |q| q.openings[0].base_fibers[0] ^= GF2_64(1)), "merkle:0");
        assert_eq!(self.proof(inst, "sibling_extra", |q| q.openings[0].siblings.push([0u8; BIN_DIGEST_BYTES])), "merkle:0");
        if !inst.proof.openings[0].siblings.is_empty() {
            assert_eq!(self.proof(inst, "sibling", |q| q.openings[0].siblings[0][7] ^= 1), "merkle:0");
            assert_eq!(self.proof(inst, "sibling_missing", |q| { q.openings[0].siblings.pop(); }), "merkle:0");
        }
        assert_eq!(self.proof(inst, "base_pop", |q| { q.openings[0].base_fibers.pop(); }), "shape");
        assert_eq!(self.proof(inst, "base_ext", |q| q.openings[0].ext_fibers.push(BinExt::ZERO)), "shape");
        assert_eq!(stages, 1, "the stage-1 refusals are `multi_stage`'s");
        if p.pow_bits > 0 {
            self.proof(inst, "nonce", |q| q.pow_nonce ^= 1);
        } else {
            assert_eq!(self.proof(inst, "nonce_nonzero", |q| q.pow_nonce = 1), "shape");
        }
        assert_eq!(self.proof(inst, "lanes_short", |q| { q.lane_evals.pop(); }), "shape");
        assert_eq!(self.proof(inst, "fold_terms_short", |q| { q.fold_terms.pop(); }), "shape");
        assert_eq!(self.proof(inst, "final_short", |q| { q.final_coeffs.pop(); }), "shape");
        assert_eq!(self.proof(inst, "openings_short", |q| { q.openings.pop(); }), "shape");
        assert_eq!(self.bytes(inst, "truncated", |b| { b.pop(); }), "decode");
        assert_eq!(self.bytes(inst, "trailing", |b| b.push(0)), "decode");
        assert_eq!(self.bytes(inst, "trailing_word", |b| b.extend_from_slice(&[0u8; 8])), "decode");
        assert_eq!(self.bytes(inst, "count_overflow", |b| b[0] = 0xff), "decode");
        assert_eq!(self.claims(inst, "claims_empty", |c| c.clear()), "claims");
        assert_eq!(self.claims(inst, "claims_short", |c| { c[0].0.pop(); }), "claims");
        let more = BinPcsParams { queries: p.queries + 1, ..p.clone() };
        let name = format!("{}/params_queries", inst.name);
        assert_eq!(self.case(&name, &inst.protocol, &more, &inst.comm.root, &inst.claims, &inst.proof.to_bytes()), "shape");
        let mut root = inst.comm.root;
        root[0] ^= 1;
        let name = format!("{}/root", inst.name);
        self.case(&name, &inst.protocol, p, &root, &inst.claims, &inst.proof.to_bytes());
    }

    /// The refusals only a two-stage shape reaches (an inner fiber, an inner root, an inner tree's
    /// siblings), grinding, and the round messages and lanes of a later round and claim.
    fn multi_stage(&mut self, inst: &Instance) {
        let p = &inst.params;
        assert!(p.fold_schedule.len() > 1 && p.pow_bits > 0 && inst.claims.len() > 1);
        let last = inst.claims.len() - 1;
        assert_eq!(self.proof(inst, "lane_last", |q| q.lane_evals[last][63] ^= BinExt::ONE), "ringswitch");
        assert_eq!(self.claims(inst, "value_last", |c| c[last].1 ^= BinExt::ONE), "ringswitch");
        assert_eq!(self.proof(inst, "fold_term_stage1", |q| q.fold_terms[p.total_folds() - 1][0] ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "sumcheck_tail", |q| q.sumcheck[p.word_vars - 1][1] ^= BinExt::ONE), "sumcheck");
        assert_eq!(self.proof(inst, "ext_fiber", |q| q.openings[1].ext_fibers[0] ^= BinExt::ONE), "merkle:1");
        assert_eq!(self.proof(inst, "ext_pop", |q| { q.openings[1].ext_fibers.pop(); }), "shape");
        assert_eq!(self.proof(inst, "ext_push", |q| q.openings[1].ext_fibers.push(BinExt::ZERO)), "shape");
        assert_eq!(self.proof(inst, "inner_base", |q| q.openings[1].base_fibers.push(GF2_64(0))), "shape");
        assert_eq!(self.proof(inst, "inner_root", |q| q.inner_roots[0][0] ^= 1), "sumcheck");
        assert!(!inst.proof.openings[1].siblings.is_empty());
        assert_eq!(self.proof(inst, "sibling1", |q| q.openings[1].siblings[0][BIN_DIGEST_BYTES - 1] ^= 0x80), "merkle:1");
        assert_eq!(self.proof(inst, "nonce", |q| q.pow_nonce ^= 1), "pow");
    }

    /// A committed word off the code at one stage-0 fiber (the `a_word_off_the_code...` test's
    /// construction): openings whose queries land on it are refused at the final codeword, the
    /// others accepted.
    fn off_code(&mut self) {
        let mut rng = SplitMix64::new(0x0FF_C0DE);
        let params = BinPcsParams::for_target(16, BinTarget::Classical128).unwrap();
        assert_eq!(params.fold_schedule.len(), 1);
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (_, honest) = commit(&params, &words);
        let f0 = 1usize << params.fold_schedule[0];
        let bad = 37 % (honest.code0.len() / f0);
        let mut code0 = honest.code0.clone();
        code0[bad * f0 + 1] ^= GF2_64(1);
        let tree0 = crate::merkle::tree_of_gf64_fibers(0, &code0, f0);
        let comm = BinCommitment { root: tree0.root() };
        let state = BinProverState { params: params.clone(), commitment: comm.clone(), coeffs: honest.coeffs.clone(), code0, code_parts: Vec::new(), tree0: Some(tree0), accel: None };
        let claims = random_claims(&mut rng, &words, 16, 1);
        let (mut hit, mut missed) = (false, false);
        for label in 0u32..64 {
            let protocol = format!("binpcs-kat/offcode{label}").into_bytes();
            let proof = open(&params, &state, &claims, &mut BinTranscript::new(&protocol)).unwrap();
            let lands = proof.openings[0].base_fibers.chunks_exact(f0).any(|f| f == &state.code0[bad * f0..(bad + 1) * f0]);
            if (lands && hit) || (!lands && missed) {
                continue;
            }
            let v = self.case(&format!("offcode{label}/{}", if lands { "hit" } else { "missed" }), &protocol, &params, &comm.root, &claims, &proof.to_bytes());
            assert_eq!(v, if lands { "finalpoly" } else { "ok" });
            hit |= lands;
            missed |= !lands;
            if hit && missed {
                break;
            }
        }
        assert!(hit && missed);
    }
}

fn build() -> Kat {
    let mut kat = Kat::default();
    let c13 = instance("c13", 13, BinTarget::Classical128, 1, 0xC13);
    assert_eq!(kat.honest(&c13), "ok");
    kat.tampers(&c13);
    let c17 = instance("c17", 17, BinTarget::Classical128, 3, 0xC17);
    assert_eq!(kat.honest(&c17), "ok");
    kat.multi_stage(&c17);
    let q13 = instance("q13", 13, BinTarget::Qrom128, 2, 0x013);
    assert_eq!(kat.honest(&q13), "ok");
    kat.claims(&q13, "value1", |c| c[1].1 ^= BinExt::ONE);
    let c16 = instance("c16", 16, BinTarget::Classical128, 1, 0xC16);
    assert_eq!(kat.honest(&c16), "ok");
    kat.proof(&c16, "nonce", |q| q.pow_nonce ^= 1);
    let q17 = instance("q17", 17, BinTarget::Qrom128, 1, 0x017);
    assert_eq!(kat.honest(&q17), "ok");
    kat.proof(&q17, "ext_fiber", |q| q.openings[1].ext_fibers[2] ^= BinExt::ONE);
    let q18 = instance("q18", 18, BinTarget::Qrom128, 1, 0x018);
    assert_eq!(kat.honest(&q18), "ok");
    kat.proof(&q18, "final_high", |q| *q.final_coeffs.last_mut().unwrap() ^= BinExt::ONE);
    let c22 = instance("c22", 22, BinTarget::Classical128, 2, 0xC22);
    assert_eq!(kat.honest(&c22), "ok");
    kat.proof(&c22, "ext_fiber", |q| q.openings[1].ext_fibers[0] ^= BinExt::ONE);
    kat.off_code();
    kat
}

fn render(kat: &Kat) -> String {
    let mut out = String::from(
        "/-\n# `Dsig.Spine.BinPcsVerifyKatData` — differential KAT cases for the `BinPcs` verifier\n\n\
         Written by `crates/dsig-binfield/src/pcs_verify_kat.rs` (`DSIG_WRITE_BINPCS_KAT=1`); do not edit. \
         One case per line: name, protocol label, parameter descriptor, commitment root, claims \
         (`z:v` per claim, or `-`), proof bytes, the Rust verdict.\n-/\nnamespace Dsig.Spine.BinPcsVerifyKat\n\n\
         def katLines : List String := [\n",
    );
    for (i, l) in kat.lines.iter().enumerate() {
        let sep = if i + 1 == kat.lines.len() { "" } else { "," };
        writeln!(out, "  \"{l}\"{sep}").unwrap();
    }
    out.push_str("]\n\nend Dsig.Spine.BinPcsVerifyKat\n");
    out
}

const CODEWORD_OUT: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../../lean/Dsig/Spine/OpeningCodewordKatData.lean");

/// The stage-`0` codewords [`commit`] writes for random word tables at two plan-table shapes (one
/// fold of width `2`, one of width `16`), as `Dsig.Spine.OpeningCodewordKat` reads them.
fn render_codewords() -> String {
    let mut out = String::from(
        "/-\n# `Dsig.Spine.OpeningCodewordKatData` — stage-`0` codewords `pcs::commit` writes\n\n\
         Written by `crates/dsig-binfield/src/pcs_verify_kat.rs` (`codeword0_kat_file_is_current`, \
         `DSIG_WRITE_CODEWORD_KAT=1`); do not edit. One case per line: the parameter descriptor, the \
         packed word table, the stage-`0` codeword, every word 8 little-endian bytes.\n-/\n\
         namespace Dsig.Spine.OpeningCodewordKat\n\ndef codewordLines : List String := [\n",
    );
    let shapes = [(13usize, 0xC0DE_0013u64), (16, 0xC0DE_0016)];
    for (i, &(bit_vars, seed)) in shapes.iter().enumerate() {
        let mut rng = SplitMix64::new(seed);
        let params = BinPcsParams::for_target(bit_vars, BinTarget::Classical128).expect("a plan-table shape");
        assert_eq!(params.domain_offset, 1u64 << (params.word_vars + params.log_inv_rate), "the canonical coset");
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (_, state) = commit(&params, &words);
        let desc: Vec<u8> = params.descriptor_words().into_iter().flat_map(u64::to_le_bytes).collect();
        let wb: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        let cb: Vec<u8> = state.code0.iter().flat_map(|c| c.0.to_le_bytes()).collect();
        let sep = if i + 1 == shapes.len() { "" } else { "," };
        writeln!(out, "  \"codeword {} {} {}\"{sep}", hex(&desc), hex(&wb), hex(&cb)).unwrap();
    }
    out.push_str("]\n\nend Dsig.Spine.OpeningCodewordKat\n");
    out
}

#[test]
fn codeword0_kat_file_is_current() {
    let want = render_codewords();
    if std::env::var("DSIG_WRITE_CODEWORD_KAT").is_ok() {
        std::fs::write(CODEWORD_OUT, &want).unwrap();
    }
    let have = std::fs::read_to_string(CODEWORD_OUT).expect("OpeningCodewordKatData.lean exists (DSIG_WRITE_CODEWORD_KAT=1 writes it)");
    assert!(have == want, "OpeningCodewordKatData.lean is stale: rerun with DSIG_WRITE_CODEWORD_KAT=1 and rerun the Lean check");
}

#[test]
fn binpcs_verify_kat_file_is_current() {
    let kat = build();
    // Every refusal `verify_inner` reaches is covered; `BaseFoldSumcheck`, `FoldConsistency` and
    // `Size` are not produced by it at plan-table parameters.
    for v in ["ok", "decode", "shape", "claims", "ringswitch", "sumcheck", "pow", "merkle:0", "merkle:1", "finalpoly"] {
        assert!(kat.verdicts.contains(v), "no case reaches {v}: {:?}", kat.verdicts);
    }
    let want = render(&kat);
    if std::env::var("DSIG_WRITE_BINPCS_KAT").is_ok() {
        std::fs::write(OUT, &want).unwrap();
    }
    let have = std::fs::read_to_string(OUT).expect("BinPcsVerifyKatData.lean exists (DSIG_WRITE_BINPCS_KAT=1 writes it)");
    assert!(have == want, "BinPcsVerifyKatData.lean is stale: rerun with DSIG_WRITE_BINPCS_KAT=1 and rerun the Lean check");
}
