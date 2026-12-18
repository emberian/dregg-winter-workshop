//! Batches of one hash primitive proved alone, in the shape of Flock's evaluation (Bünz, Rothblum,
//! Wang, arXiv 2607.27491, section 5): a power of two of independent BLAKE3 compressions, SHA-256
//! compressions or Keccak-f[1600] permutations on random inputs, witness generation included,
//! timed phase by phase and reported per instance and per AND.
//!
//! BLAKE3, SHA-256 and SHA-512 run on [`ArxCo`] from the Lean-emitted programs; Keccak on
//! [`KeccakCo`]. Each trial builds the table from the inputs (witness generation: the run of the
//! primitive, its advice words, the table), commits it, runs the coprocessor and opens. The best
//! of `ARX_FLOOR_TRIALS` trials after one warm-up is reported, as Flock reports the best of three.
//!
//! ```text
//! ARX_FLOOR=blake3:14,sha256:13,keccak:12   primitive:log2(instances), comma separated; turboshake:12 for
//!                                           Keccak-p[1600, 12] (TurboSHAKE's permutation) on KeccakCo;
//!                                           file=PATH.arxp:12 for any ARXP program (random inputs)
//! ARX_FLOOR_MODE=transparent|hiding         SlabProver, or ZkSlabProver at Everyday80
//! ARX_FLOOR_TARGET=everyday80|classical128|conventional128   transparent mode's opening target (default everyday80)
//! ARX_FLOOR_DEST=chain|offchain             transparent mode: the target's row for a proof that goes on a
//!                                           chain (default) or one only folded or checked off chain
//! ARX_FLOOR_RATE=1..4                       transparent mode: code rate 2^-r instead of the plan's
//! ARX_FLOOR_OPEN=direct|batch               transparent mode: the claims go straight to the opening
//!                                           (SlabProver::open_direct, the default) or through the claim batch
//! ARX_FLOOR_TRIALS=3
//! ARX_FLOOR_CHAIN=q:j,...                   (file= programs, transparent mode) the instances form one
//!                                           chain: output q of instance i is input j of instance i + 1,
//!                                           a strided copy the slab's Wiring proves after ArxCo
//! ARX_FLOOR_ONES=k                          with a chain: the first k outputs of every instance are 1
//!                                           (fixed words), e.g. a lifted region's condition registers
//! ARX_FLOOR_INIT=v,...                      with a chain: instance 0's input words (missing ones 0); an
//!                                           input no chain link feeds keeps its value in every instance
//! DSIG_THREADS=1 DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1
//! cargo test -p dsig-slab --features comparison-params --test arx_floor_bench -- --ignored --nocapture
//! ```
//!
//! `conventional128` (feature `comparison-params`) is the accounting Flock's 100-bit figure uses
//! (round-by-round bits at the Johnson radius, no query budget), at 128 bits; it is not a
//! security target of this crate and has no verifier here, so those runs are not verified.

use std::time::Instant;

use dsig_binfield::pcs::BinPcsParams;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_keccak_gkr::{State, Variant, stacked_boundary_words};
use dsig_slab::arx::{ArxCo, ArxProgram};
use dsig_slab::hidden::Coprocessor;
use dsig_slab::keccak::KeccakCo;
use dsig_slab::zk::{ZkSlabError, ZkSlabProver, ZkSlabVerifier};
use dsig_slab::{CoProver, CoVerifier, Layout, SlabProver, SlabVerifier, Wiring};

const BLAKE3: &[u8] = include_bytes!("../descriptors/blake3_compress.arxp");
const SHA256: &[u8] = include_bytes!("../descriptors/sha256_compress.arxp");
const SHA512: &[u8] = include_bytes!("../descriptors/sha512_compress.arxp");

/// Seconds of one trial's phases, the proof's bytes and the verifier's seconds (zero when the
/// target has no verifier).
#[derive(Clone, Copy, Debug, Default)]
struct Trial {
    witness: f64,
    commit: f64,
    run: f64,
    open: f64,
    /// The chain's wiring (`ARX_FLOOR_CHAIN`), after `run`.
    wiring: f64,
    verify: f64,
    /// Of `verify`: the coprocessor's receiver (`CoVerifier::verify` / `run_hidden`), and the
    /// finish (the opening, after the claim batch when there is one).
    verify_run: f64,
    verify_open: f64,
    bytes: usize,
}

impl Trial {
    fn prove(&self) -> f64 {
        self.witness + self.commit + self.run + self.wiring + self.open
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Mode {
    Transparent,
    Hiding,
}

struct Config {
    mode: Mode,
    target: BinTarget,
    dest: Destination,
    rate: Option<usize>,
    /// The claims go to the opening without the claim batch.
    direct: bool,
    trials: usize,
}

fn env(name: &str) -> Option<String> {
    std::env::var(name).ok().filter(|v| !v.is_empty())
}

fn config() -> Config {
    let mode = match env("ARX_FLOOR_MODE").as_deref() {
        None | Some("transparent") => Mode::Transparent,
        Some("hiding") => Mode::Hiding,
        Some(other) => panic!("ARX_FLOOR_MODE={other}"),
    };
    let target = match env("ARX_FLOOR_TARGET").as_deref() {
        None | Some("everyday80") => BinTarget::Everyday80,
        Some("classical128") => BinTarget::Classical128,
        #[cfg(feature = "comparison-params")]
        Some("conventional128") => BinTarget::Conventional128,
        Some(other) => panic!("ARX_FLOOR_TARGET={other} (conventional128 needs the comparison-params feature)"),
    };
    let dest = match env("ARX_FLOOR_DEST").as_deref() {
        None | Some("chain") => Destination::Chain,
        Some("offchain") => Destination::Offchain,
        Some(other) => panic!("ARX_FLOOR_DEST={other}"),
    };
    let rate = env("ARX_FLOOR_RATE").map(|v| v.parse().expect("ARX_FLOOR_RATE"));
    let trials = env("ARX_FLOOR_TRIALS").map_or(3, |v| v.parse().expect("ARX_FLOOR_TRIALS"));
    let direct = match env("ARX_FLOOR_OPEN").as_deref() {
        None | Some("direct") => true,
        Some("batch") => false,
        Some(other) => panic!("ARX_FLOOR_OPEN={other}"),
    };
    Config { mode, target, dest, rate, direct, trials }
}

/// The opening parameters of a `2^bit_vars`-bit table: the target's plan row for the destination,
/// or at `ARX_FLOOR_RATE` the same target and grinding with folds of five.
fn pcs_params(cfg: &Config, bit_vars: usize) -> BinPcsParams {
    let plan = BinPcsParams::for_destination(bit_vars, cfg.target, cfg.dest).expect("a plan row");
    match cfg.rate {
        None => plan,
        Some(rate) => BinPcsParams::new_with_pow(bit_vars, rate, 5, cfg.target, plan.pow_bits).expect("parameters at the rate"),
    }
}

/// One trial of a coprocessor proved alone on its table: `fill` builds the table from the inputs.
fn trial<C>(cfg: &Config, layout: &Layout, co: &C, wiring: Option<&Wiring>, fill: impl Fn() -> Vec<u64>) -> Trial
where
    C: CoProver + CoVerifier<Proof = <C as CoProver>::Proof> + Coprocessor<Proof = <C as CoProver>::Proof>,
    <C as CoProver>::Error: core::fmt::Debug,
    <C as CoVerifier>::Error: core::fmt::Debug,
    <C as Coprocessor>::Error: core::fmt::Debug,
{
    let mut rng = XofRng::from_seed([5; 32]);
    let mut out = Trial::default();
    let t0 = Instant::now();
    let words = fill();
    out.witness = t0.elapsed().as_secs_f64();
    match cfg.mode {
        Mode::Transparent => {
            let params = pcs_params(cfg, layout.committed_vars());
            let mut tp = BinTranscript::new(b"arx-floor");
            let t0 = Instant::now();
            let mut sp = SlabProver::commit_with_params(layout.clone(), words, params.clone(), b"s", &mut tp).expect("commits");
            out.commit = t0.elapsed().as_secs_f64();
            let t0 = Instant::now();
            let proof = sp.run(co, &mut rng, &mut tp).expect("proves");
            out.run = t0.elapsed().as_secs_f64();
            let wproof = wiring.map(|w| {
                let t0 = Instant::now();
                let p = sp.run(w, &mut rng, &mut tp).expect("the wiring proves");
                out.wiring = t0.elapsed().as_secs_f64();
                p
            });
            let t0 = Instant::now();
            let opening = if cfg.direct { sp.open_direct(&mut tp) } else { sp.open(&mut tp) }.expect("opens");
            out.open = t0.elapsed().as_secs_f64();
            out.bytes = opening.to_bytes().len();
            if cfg.target.is_deployable() {
                let t0 = Instant::now();
                let mut tv = BinTranscript::new(b"arx-floor");
                let mut sv = SlabVerifier::new_with_params(layout.clone(), &opening.commitment, params, b"s", &mut tv).expect("binds");
                let t1 = Instant::now();
                sv.run(co, &proof, &mut tv).expect("the run verifies");
                out.verify_run = t1.elapsed().as_secs_f64();
                if let (Some(w), Some(wp)) = (wiring, &wproof) {
                    sv.run(w, wp, &mut tv).expect("the wiring verifies");
                }
                let t1 = Instant::now();
                if cfg.direct { sv.finish_direct(&opening, &mut tv) } else { sv.finish(&opening, &mut tv) }.expect("the opening verifies");
                out.verify_open = t1.elapsed().as_secs_f64();
                out.verify = t0.elapsed().as_secs_f64();
            }
        }
        Mode::Hiding => {
            assert!(wiring.is_none(), "chains are measured in transparent mode");
            let shapes = vec![co.hidden_shape(layout).mask_shape()];
            for _ in 0..16 {
                let mut t = BinTranscript::new(b"arx-floor");
                let t0 = Instant::now();
                let mut zp = ZkSlabProver::commit_uniform(layout.clone(), &words, &shapes, b"s", BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
                    .expect("commits");
                out.commit = t0.elapsed().as_secs_f64();
                let t0 = Instant::now();
                let proof = zp.run_hidden(co, &mut rng, &mut t).expect("proves");
                out.run = t0.elapsed().as_secs_f64();
                let t0 = Instant::now();
                let opening = match zp.open_uniform(&mut t) {
                    Ok(o) => o,
                    Err(ZkSlabError::GeneralPosition) => continue,
                    Err(e) => panic!("{e:?}"),
                };
                out.open = t0.elapsed().as_secs_f64();
                out.bytes = opening.to_bytes().len();
                let t0 = Instant::now();
                let mut t = BinTranscript::new(b"arx-floor");
                let mut zv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, b"s", BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t).expect("binds");
                let t1 = Instant::now();
                zv.run_hidden(co, &proof, &mut t).expect("the run verifies");
                out.verify_run = t1.elapsed().as_secs_f64();
                let t1 = Instant::now();
                zv.finish_uniform(&opening, &mut t).expect("the opening verifies");
                out.verify_open = t1.elapsed().as_secs_f64();
                out.verify = t0.elapsed().as_secs_f64();
                return out;
            }
            panic!("general position retries exhausted");
        }
    }
    out
}

/// A warm-up trial, then `cfg.trials`: the trial with the least proving time.
fn best<C>(cfg: &Config, layout: &Layout, co: &C, wiring: Option<&Wiring>, fill: impl Fn() -> Vec<u64>) -> Trial
where
    C: CoProver + CoVerifier<Proof = <C as CoProver>::Proof> + Coprocessor<Proof = <C as CoProver>::Proof>,
    <C as CoProver>::Error: core::fmt::Debug,
    <C as CoVerifier>::Error: core::fmt::Debug,
    <C as Coprocessor>::Error: core::fmt::Debug,
{
    eprintln!("[floor] warm-up");
    trial(cfg, layout, co, wiring, &fill);
    (0..cfg.trials.max(1))
        .map(|k| {
            eprintln!("[floor] trial {k}");
            trial(cfg, layout, co, wiring, &fill)
        })
        .min_by(|a, b| a.prove().total_cmp(&b.prove()))
        .expect("one trial at least")
}

fn report(cfg: &Config, name: &str, log_n: usize, ands: usize, layout: &Layout, t: Trial) {
    let n = (1usize << log_n) as f64;
    let us = |s: f64| s / n * 1e6;
    let bit_vars = layout.committed_vars();
    let shape = match cfg.mode {
        Mode::Transparent => {
            let p = pcs_params(cfg, bit_vars);
            let open = if cfg.direct { "direct" } else { "claim batch" };
            format!("{:?} {:?} rate 1/{} {} queries {} pow bits, {open}", cfg.target, cfg.dest, 1usize << p.log_inv_rate, p.queries, p.pow_bits)
        }
        Mode::Hiding => "hiding Everyday80".to_string(),
    };
    println!(
        "floor {name} 2^{log_n} threads {} [{shape}] table 2^{bit_vars} bits: {:.2} us/instance ({:.0}/s, {:.3} ns/AND at {ands} ANDs) = witness {:.2} + commit {:.2} + run {:.2} + wiring {:.2} + open {:.2} us; prove {:.3} s, verify {:.1} ms (receiver {:.3} ms, finish {:.3} ms), opening {} B",
        dsig_field::par::threads(),
        us(t.prove()),
        n / t.prove(),
        t.prove() / n / ands as f64 * 1e9,
        us(t.witness),
        us(t.commit),
        us(t.run),
        us(t.wiring),
        us(t.open),
        t.prove(),
        t.verify * 1e3,
        t.verify_run * 1e3,
        t.verify_open * 1e3,
        t.bytes,
    );
}

/// A chain over the instances (`ARX_FLOOR_CHAIN`, `ARX_FLOOR_ONES`, `ARX_FLOOR_INIT`).
struct Chain {
    links: Vec<(usize, usize)>,
    ones: usize,
    init: Vec<u64>,
}

fn chain_config() -> Option<Chain> {
    let links = env("ARX_FLOOR_CHAIN")?;
    let links = links
        .split(',')
        .map(|l| {
            let (q, j) = l.split_once(':').expect("q:j");
            (q.parse().expect("output index"), j.parse().expect("input index"))
        })
        .collect();
    let ones = env("ARX_FLOOR_ONES").map_or(0, |v| v.parse().expect("ARX_FLOOR_ONES"));
    let init = env("ARX_FLOOR_INIT").map_or_else(Vec::new, |v| v.split(',').map(|x| x.parse().expect("an input word")).collect());
    Some(Chain { links, ones, init })
}

fn arx(cfg: &Config, name: &str, bytes: &[u8], log_n: usize) {
    let p = ArxProgram::from_bytes(bytes).expect("an emitted program");
    let n = 1usize << log_n;
    let segments = ArxCo::segments(&p, "arx", n);
    let named: Vec<(&str, usize)> = segments.iter().map(|(s, v)| (s.as_str(), *v)).collect();
    let layout = Layout::new(&named).expect("a layout");
    let co = ArxCo::in_layout(&p, &layout, "arx", n).expect("a coprocessor");
    let m = if p.width == 64 { u64::MAX } else { (1u64 << p.width) - 1 };
    let mut rng = dsig_field::rng::SplitMix64::new(0x666c6f6f72 ^ log_n as u64);
    let chain = chain_config();
    let (inputs, wiring) = match &chain {
        None => ((0..n).map(|_| (0..p.inputs).map(|_| rng.next_u64() & m).collect()).collect::<Vec<Vec<u64>>>(), None),
        Some(c) => {
            // One run: instance i + 1 reads instance i's linked outputs.
            let mut cur: Vec<u64> = (0..p.inputs).map(|j| c.init.get(j).copied().unwrap_or(0) & m).collect();
            let mut all = Vec::with_capacity(n);
            for _ in 0..n {
                let outs = p.outputs_of(&cur);
                assert!(outs[..c.ones].iter().all(|&v| v == 1), "a condition output is not 1 on the chain's run");
                let next = {
                    let mut x = cur.clone();
                    for &(q, j) in &c.links {
                        x[j] = outs[q];
                    }
                    x
                };
                all.push(std::mem::replace(&mut cur, next));
            }
            let pos = |i: usize, word: usize| co.word_position(&layout, i, word, 0);
            let mut w = Wiring::default();
            for &(q, j) in &c.links {
                let (src, dst) = (pos(0, co.output_word(q)), pos(1, j));
                w.equal_strided(src, pos(1, co.output_word(q)) - src, dst, dst - pos(0, j), n - 1, p.width);
            }
            for q in 0..c.ones {
                let at = pos(0, co.output_word(q));
                let stride = pos(1, co.output_word(q)) - at;
                assert!(at % 64 == 0 && stride % 64 == 0 && p.width == 64, "aligned 64-bit outputs");
                w.fix_word_slice(at, stride / 64, vec![1; n]);
            }
            (all, Some(w))
        }
    };
    let t = best(cfg, &layout, &co, wiring.as_ref(), || {
        let mut words = vec![0u64; layout.words()];
        co.fill(&layout, &inputs, &mut words);
        words
    });
    report(cfg, name, log_n, p.advice_words() * p.width, &layout, t);
}

/// `variant`: `Keccak24` (Keccak-f[1600]) or `TurboShake12` (Keccak-p[1600, 12]).
fn keccak(cfg: &Config, variant: Variant, log_n: usize) {
    let n = 1usize << log_n;
    let layout = Layout::new(&[("keccak", KeccakCo::vars(n))]).expect("a layout");
    let seg = layout.id("keccak").expect("the segment");
    let co = KeccakCo { variant, seg, instances: n };
    let (rounds, name) = match variant {
        Variant::TurboShake12 => (12, "keccak-p12"),
        _ => (24, "keccak-f"),
    };
    let mut rng = dsig_field::rng::SplitMix64::new(0x6b6563 ^ log_n as u64);
    let inputs: Vec<State> = (0..n).map(|_| core::array::from_fn(|_| rng.next_u64())).collect();
    let t = best(cfg, &layout, &co, None, || {
        let outputs: Vec<State> = dsig_field::par::map_range(n, 16, |i| {
            let mut s = inputs[i];
            dsig_field::keccak::keccak_p(&mut s, rounds);
            s
        });
        let mut words = vec![0u64; layout.words()];
        words[layout.word_range(seg)].copy_from_slice(&stacked_boundary_words(&inputs, &outputs));
        words
    });
    report(cfg, name, log_n, rounds * 1600, &layout, t);
}

#[test]
#[ignore = "benchmark; run with --ignored --nocapture and ARX_FLOOR set"]
fn arx_floor_batches() {
    let cfg = config();
    let list = env("ARX_FLOOR").unwrap_or_else(|| "blake3:6,sha256:6,keccak:6".to_string());
    for item in list.split(',') {
        let (name, log_n) = item.split_once(':').expect("primitive:log2(instances)");
        let log_n: usize = log_n.parse().expect("log2(instances)");
        match name {
            "blake3" => arx(&cfg, "blake3", BLAKE3, log_n),
            "sha256" => arx(&cfg, "sha256", SHA256, log_n),
            "sha512" => arx(&cfg, "sha512", SHA512, log_n),
            "keccak" => keccak(&cfg, Variant::Keccak24, log_n),
            "turboshake" => keccak(&cfg, Variant::TurboShake12, log_n),
            // Any `ARXP` file, e.g. a region `rv-arx` lifted from a RISC-V program.
            other if other.starts_with("file=") => {
                let path = &other["file=".len()..];
                let bytes = std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"));
                let label = std::path::Path::new(path).file_name().map_or(path, |f| f.to_str().unwrap_or(path));
                arx(&cfg, label, &bytes, log_n)
            }
            other => panic!("unknown primitive {other}"),
        }
    }
}
