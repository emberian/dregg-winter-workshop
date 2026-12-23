//! N turns of a Bushel class step as N lanes of one proof, before and after the passes.
//!
//! A class step is `artifacts/<name>_step.wprog` under `<name>_step.ports` (`panzk-class-emit`,
//! `Kit.Class.circuit` and `Kit.Class.ports`). `panzk-class-lanes-emit` (Lean
//! `PanZk.Bushel.ClassLanesEmit`, `scripts/emit-all panzk/class-lanes`) writes its three forms:
//!
//! * `slab`: `<name>_step_slab.slbc`, the step's rows with every fixed port a row and the ports
//!   (input state, published words, output state) its public words: the rows a lane proves
//!   before the passes;
//! * `elim`: `<name>_step_elim.{slbc,keep}`, after linear witness elimination (`stepElim`);
//! * `lanes`: `<name>_step_lanes.{slbc,keep,forms}`, the lane form (`stepLanes`).
//!
//! The lanes are one chain of turns from the vacant state (all zero words): lane `u` calls
//! operation `(7 u + attempt) mod 16` with context and operand words drawn from a seeded
//! generator, the next attempt when the step has no trace for one (a tag that names no
//! operation); a call the class refuses is a turn too. The harness is `lane_kit`: one
//! `SimdWordAndCo` over the lanes and, when the form has a constant-one lane word, one
//! `AdjacentLinkCo` for the chain, the published words and the ends.
//!
//! The escrow: the step 6,074 words and 5,924 rows; `slab` 5,987 rows (the 63 fixed ports as
//! rows) and 24,648 terms, a 2^13-word stride; `elim` and `lanes` 3,752 words, 3,665 rows and
//! 18,413 terms, a 2^12-word stride, its 143 port positions all lane words. The elimination
//! removes the class's fixed one word, so `elim` and `lanes` have no link enable and prove the
//! lanes' rows only; `slab` with `CLASS_LANES_LINKS=0` is the like-for-like before.
//!
//! Measured 2026-12-17 on persvati (working tree of 14:19, before the class's hash port), bench
//! mode on CPU 1 at 4.0 GHz, one thread, best of three, rows only, `slab` / `elim`: 1,024 lanes
//! 5.11 / 2.44 s; 4,096 lanes 17.76 / 9.88 s (commitment 4.60 / 2.32, rows 8.25 / 4.70, opening
//! 4.91 / 2.86), 2^31 / 2^30 committed bits, 427,176 / 382,736 B, verification 3.9 / 3.3 ms,
//! 7.8 / 4.1 GB peak, 456.9e9 / 264.4e9 user instructions (whole process). Slope 1,024 to 4,096:
//! 4,119 / 2,422 us per lane (1.70x). `slab` with its links at 4,096 lanes: 22.73 s (links
//! 0.58 s, the opening 4.2 s more). `Dsig.Cost.Circuit.proverPs circuitIr` predicts 5,644 /
//! 3,122 us per lane: commitment as measured, rows and terms 0.87 / 0.79 of it, the opening
//! 0.45 / 0.62 of it (its price per stride word falls as the stride grows).
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test class_lanes -- --nocapture
//! CLASS_LANES_CLASS=escrow CLASS_LANES_FORM=lanes CLASS_LANES=256,4096 \
//!   cargo test --locked -p panzk-zkvm --test class_lanes -- --ignored --nocapture class_lanes_cost
//! ```
mod lane_kit;

use dsig_field::rng::XofRng;
use dsig_slab::word_ops::WordCircuitBundle;
use lane_kit::{Form, Lanes, Statement, Template, lanes_cost, prove, reps, sizes, table};
use panzk_zkvm::word_ivc::cycle::{StepProgram, class_step};

fn artifact(file: &str) -> Vec<u8> {
    let path = format!("{}/artifacts/{file}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all panzk/class-steps panzk/class-lanes)"))
}

/// Class `name`'s step and how many declared inputs follow its state: the call's words, and the outputs of the class's
/// hash ports (the escrow has one), which are inputs that are not published.
fn step(name: &str) -> (StepProgram, usize) {
    let (wprog, ports) = (artifact(&format!("{name}_step.wprog")), artifact(&format!("{name}_step.ports")));
    let inputs = WordCircuitBundle::from_lean_wprg_bytes(&wprog).unwrap().input_words;
    let step = class_step(&wprog, &ports).unwrap();
    let args = inputs - step.program().state_words();
    (step, args)
}

fn template(name: &str, form: &str) -> (Template, usize) {
    let (step, args) = step(name);
    let file = |ext: &str| artifact(&format!("{name}_step_{form}.{ext}"));
    let tpl = match form {
        "slab" => Template::slbc(step, &file("slbc"), None, None),
        "elim" => Template::slbc(step, &file("slbc"), Some(&file("keep")), None),
        "lanes" => Template::slbc(step, &file("slbc"), Some(&file("keep")), Some(&file("forms"))),
        f => panic!("form {f}: slab, elim or lanes"),
    };
    (tpl, args)
}

/// `n` turns from the vacant state: the call words of lane `u` (tag, caller, principal, the
/// grant's first unit and end, era, sequence number, second signer, operands, the signed call's
/// digest), from a generator seeded by `u` and the attempt.
fn turns(tpl: &Template, args: usize, n: usize) -> Lanes {
    let vacant = vec![0; tpl.step().program().state_words()];
    Lanes::solve(tpl, vacant, n, |u, attempt, _| {
        let mut seed = [0x5e; 32];
        seed[..8].copy_from_slice(&(u as u64).to_le_bytes());
        seed[8] = attempt as u8;
        let mut rng = XofRng::from_seed(seed);
        let caller = 700 + (u as u64 % 3);
        let mut w = vec![((7 * u + attempt) % 16) as u64, caller, caller, 0, 1 << 20, 3, u as u64, 0];
        w.extend((8..args).map(|_| rng.next_u64() % 1000));
        w.truncate(args);
        w
    })
}

fn sixteen(name: &str, form: &str) {
    let (tpl, args) = template(name, form);
    eprintln!("{name} {form}: {}", tpl.describe());
    let ok = turns(&tpl, args, 16);
    let layout = tpl.layout(4);
    let words = table(&tpl, &layout, &ok);
    let cost = prove(&tpl, Form::Simd, &ok, words.clone(), None).unwrap();
    eprintln!("{name} {form} 16 lanes: {cost:?}");
    lane_kit::changed_word_fails(&tpl, &ok, |l| table(&tpl, &layout, l), Form::Simd);
    if tpl.one.is_some() && !tpl.chained.is_empty() {
        // A start state the lanes did not start in, at a linked state word.
        let mut start = ok.start.clone();
        start[tpl.chained[0]] ^= 1;
        let receiver = Statement { public: &ok.public, start: &start, end: ok.end() };
        let e = prove(&tpl, Form::Simd, &ok, words, Some(receiver)).unwrap_err();
        assert!(e.starts_with("verify links"), "start: {e}");
    }
}

/// Sixteen escrow turns prove and verify in each form; a changed word and, with links, another
/// start state do not verify.
#[test]
fn sixteen_escrow_lanes() {
    for form in ["slab", "elim", "lanes"] {
        sixteen("escrow", form);
    }
}

/// Cost per lane: `CLASS_LANES_CLASS` (`escrow`, `voice` or `cap`), `CLASS_LANES_FORM` (`slab`,
/// `elim` or `lanes`), `CLASS_LANES` (comma-separated powers of two, default `16,256,4096`),
/// `CLASS_LANES_LINKS=0` for the lanes' rows only even when the form has a constant-one word,
/// `CHECKED_LANES_REPS` (default 3; the best of them). One size per process gives that size's
/// peak RSS.
#[test]
#[ignore = "measurement"]
fn class_lanes_cost() {
    let name = std::env::var("CLASS_LANES_CLASS").unwrap_or_else(|_| "escrow".into());
    let form = std::env::var("CLASS_LANES_FORM").unwrap_or_else(|_| "lanes".into());
    let (mut tpl, args) = template(&name, &form);
    let links = std::env::var("CLASS_LANES_LINKS").as_deref() != Ok("0");
    if !links {
        tpl.one = None;
    }
    lanes_cost(&tpl, &format!("{name}/{form}{}", if links { "" } else { "/no-links" }), Form::Simd, &sizes("CLASS_LANES"), reps(), |n| turns(&tpl, args, n), |_| None);
}
