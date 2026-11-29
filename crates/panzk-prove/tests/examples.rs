//! The emitted examples prove and verify, and tampered statements and witnesses do not.

use dsig_piop::DescriptorError;
use dsig_piop::ZkVerifyError;
use panzk_prove::{COMMITTED, Columns, load, parse_columns, parse_pin, prove, public_inputs, verify, witness};

struct Example {
    name: &'static str,
    cbor: &'static [u8],
    pin: &'static str,
    wit: &'static str,
}

macro_rules! example {
    ($name:literal) => {
        Example {
            name: $name,
            cbor: include_bytes!(concat!("../artifacts/", $name, ".dsig.cbor")),
            pin: include_str!(concat!("../artifacts/", $name, ".pin")),
            wit: include_str!(concat!("../artifacts/", $name, ".wit")),
        }
    };
}

fn examples() -> Vec<Example> {
    vec![
        example!("while"),
        example!("sum_to_n"),
        example!("mem_swap"),
        example!("max_shift"),
        example!("mul"),
        example!("pan_sum"),
        example!("pan_break"),
        example!("pan_swap"),
    ]
}

fn run(e: &Example, prover: &Columns, verifier_public: &[u64]) -> Result<(), ZkVerifyError> {
    let pin = parse_pin(e.pin).expect("pin file");
    let desc = load(e.cbor, &pin).unwrap_or_else(|err| panic!("{}: {err:?}", e.name));
    let w = witness(&desc, prover).expect("columns fit the descriptor");
    let public = public_inputs(&desc, verifier_public).expect("public column fits");
    verify(&public, &prove(&w, [7; 32]))
}

fn columns(e: &Example) -> Columns {
    parse_columns(e.wit).unwrap_or_else(|err| panic!("{}: {err}", e.name))
}

#[test]
fn honest_runs_are_accepted() {
    for e in examples() {
        let c = columns(&e);
        assert!(run(&e, &c, &c.public).is_ok(), "{}", e.name);
    }
}

/// The verifier is given a different final state, or `ok = 0`, than the one the prover ran.
#[test]
fn a_tampered_public_output_is_rejected() {
    for e in examples() {
        let c = columns(&e);
        let first_output = c.gates - c.outputs;
        for row in [first_output, c.gates - 1] {
            let mut claimed = c.public.clone();
            claimed[row] ^= 1;
            assert!(run(&e, &c, &claimed).is_err(), "{} row {row}", e.name);
        }
    }
}

/// The prover itself adopts the false output, with and without changing the output wire to match.
#[test]
fn a_prover_cannot_claim_a_different_output() {
    for e in examples() {
        let c = columns(&e);
        let row = c.gates - c.outputs;
        let mut public_only = c.clone();
        public_only.public[row] ^= 1;
        assert!(run(&e, &public_only, &public_only.public).is_err(), "{}: public only", e.name);
        let mut with_wire = public_only.clone();
        with_wire.committed[0][row] ^= 1;
        assert!(run(&e, &with_wire, &with_wire.public).is_err(), "{}: public and wire", e.name);
    }
}

/// One committed value is changed and the statement is left alone.
#[test]
fn a_tampered_witness_is_rejected() {
    for e in examples() {
        let c = columns(&e);
        let row = c.inputs + (c.gates - c.inputs - c.outputs) / 2;
        for (index, name) in COMMITTED.iter().enumerate() {
            let mut tampered = c.clone();
            tampered.committed[index][row] ^= 1;
            assert!(run(&e, &tampered, &c.public).is_err(), "{}: column {name} row {row}", e.name);
        }
    }
}

#[test]
fn a_changed_descriptor_does_not_load_under_the_pin() {
    for e in examples() {
        let pin = parse_pin(e.pin).unwrap();
        let mut bytes = e.cbor.to_vec();
        *bytes.last_mut().unwrap() ^= 1;
        assert_eq!(load(&bytes, &pin).unwrap_err(), DescriptorError::PinMismatch, "{}", e.name);
    }
}
