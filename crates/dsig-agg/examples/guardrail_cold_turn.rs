//! Cold and warm cost of a guardrail turn, and of loading the pinned turn descriptor.
//!
//! `guardrail_cold_turn turn` proves and verifies three turns in a fresh process; the first proof
//! runs before any other proof and before any descriptor is loaded. `guardrail_cold_turn load` times the steps of loading the turn
//! descriptor, first cold and then as a median over repeated loads.
//!
//! Run with `cargo run --release -p dsig-agg --example guardrail_cold_turn -- turn` (or `load`);
//! `DSIG_THREADS` sets the prover's worker threads.

use std::hint::black_box;
use std::time::{Duration, Instant};

use dsig_agg::guardrail_envelope::{Accumulator, AgentState, CallTerms, Policy, prove_turn, verify_turn};
use dsig_field::rng::XofRng;
use dsig_field::dcbor;
use dsig_piop::{DescriptorError, PiopDescriptor};

const TURN_CBOR: &[u8] = include_bytes!("../descriptors/guardrail_turn.dsig.cbor");
const TURN_PIN: &str = "2944558460a846d7b442315884a6f4a48f8ffd52fc865756f608ed316e0e8d26";

fn parse_pin(hex: &str) -> [u8; 32] {
    core::array::from_fn(|i| u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).expect("hex pin"))
}

fn time<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let t = Instant::now();
    let out = black_box(f());
    (out, t.elapsed())
}

fn median(f: impl Fn() -> Duration) -> Duration {
    let mut v: Vec<Duration> = (0..21).map(|_| f()).collect();
    v.sort();
    v[v.len() / 2]
}

fn turns() {
    let policy =
        Policy { alpha_fast: 26214, alpha_slow: 3277, tau_fast: 39322, tau_slow: 19661, tier_cut: 16384, spend_cap: 500 };
    let mut rng = XofRng::from_seed([7; 32]);
    let mut state = AgentState::genesis(0b1011, &mut rng);
    let mut acc = Accumulator::new();
    for i in 0..3u8 {
        let leaf = acc.append(state.commitment()).unwrap();
        let path = acc.path(leaf).unwrap();
        let root = acc.root();
        let terms = CallTerms { score_q16: 9_000, cost: 10, tool: 0 };
        let context = [b"call-".as_slice(), &[i]].concat();
        let ((proof, next), proved) =
            time(|| prove_turn(&policy, &state, &path, &root, &context, &terms, &mut rng).unwrap());
        let (ok, verified) = time(|| verify_turn(&policy, &proof, &context));
        ok.unwrap();
        println!("turn {i}: prove {:.2} ms, verify {:.2} ms", ms(proved), ms(verified));
        state = next;
    }
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

fn load() {
    let pin = parse_pin(TURN_PIN);
    let (_, cold) = time(|| PiopDescriptor::from_canonical_dcbor(TURN_CBOR, &pin).unwrap());
    // A wrong pin is refused after hashing and before anything is parsed.
    let mut wrong = pin;
    wrong[0] ^= 1;
    let pin_t = median(|| {
        let (r, t) = time(|| PiopDescriptor::from_canonical_dcbor(TURN_CBOR, &wrong));
        assert_eq!(r.unwrap_err(), DescriptorError::PinMismatch);
        t
    });
    let decode_t = median(|| time(|| dcbor::decode(black_box(TURN_CBOR)).unwrap()).1);
    let cbor = dcbor::decode(TURN_CBOR).unwrap();
    let encode_t = median(|| {
        time(|| {
            let mut again = Vec::with_capacity(TURN_CBOR.len());
            dcbor::encode(black_box(&cbor), &mut again);
            again
        })
        .1
    });
    let load_t = median(|| time(|| PiopDescriptor::from_canonical_dcbor(TURN_CBOR, &pin).unwrap()).1);
    println!(
        "turn descriptor ({} bytes): first load {:.2} ms; median pin check {:.3} ms, dcbor decode {:.3} ms, \
         re-encode {:.3} ms, full load {:.3} ms",
        TURN_CBOR.len(),
        ms(cold),
        ms(pin_t),
        ms(decode_t),
        ms(encode_t),
        ms(load_t)
    );
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("turn") => turns(),
        Some("load") => load(),
        _ => {
            eprintln!("usage: guardrail_cold_turn turn|load");
            std::process::exit(2);
        }
    }
}
