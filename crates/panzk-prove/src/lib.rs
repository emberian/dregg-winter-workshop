//! Proving and verifying the descriptors `panzk-emit` writes.
//!
//! This crate loads a descriptor under its pin with `dsig-piop`, fills in the columns of a
//! `.wit` file, and runs `dsig-piop`'s zero-knowledge prover and verifier, in which every
//! committed column is bound by a WHIR polynomial commitment. It has no constraint authoring and no
//! Pancake semantics: what a descriptor means is the Lean theorems `compile_sound` and
//! `compile_complete`, and the witness columns come from the Lean emitter.

#![deny(warnings)]

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::{
    DescriptorError, PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof, ZkVerifyError, prove_zk,
    verify_zk,
};

/// The table every compiled descriptor has.
pub const TABLE: &str = "g";
/// Its public column.
pub const PUBLIC: &str = "pub";
/// Its committed columns, in the order of a `.wit` file.
pub const COMMITTED: [&str; 5] = ["o", "x", "y", "mx", "my"];

const PROTOCOL: &[u8] = b"panzk-prove";

/// The columns of a `.wit` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Columns {
    pub rows: usize,
    /// Rows `0 .. gates` are wires; the rest are padding.
    pub gates: usize,
    /// Rows `0 .. inputs` are the public input bits.
    pub inputs: usize,
    /// Rows `gates - outputs .. gates` are the public output bits, 64 per word: the variables, the
    /// cells, the clock, and last the word of `ok`.
    pub outputs: usize,
    pub public: Vec<u64>,
    /// One vector per name in [`COMMITTED`].
    pub committed: Vec<Vec<u64>>,
}

/// Decode a 64-digit hex pin.
pub fn parse_pin(hex: &str) -> Result<[u8; 32], String> {
    let hex = hex.trim();
    if hex.len() != 64 || !hex.is_ascii() {
        return Err("a pin is 64 hex digits".into());
    }
    let mut pin = [0u8; 32];
    for (i, byte) in pin.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|e| e.to_string())?;
    }
    Ok(pin)
}

/// Parse a `.wit` file: a `rows N gates G inputs I outputs O` line, then one line per column,
/// `name v v v ...`.
pub fn parse_columns(text: &str) -> Result<Columns, String> {
    let mut lines = text.lines();
    let count = |v: &str| v.parse::<usize>().map_err(|e| e.to_string());
    let (rows, gates, inputs, outputs) =
        match lines.next().map(|l| l.split_whitespace().collect::<Vec<_>>()).as_deref() {
            Some(["rows", n, "gates", g, "inputs", i, "outputs", o]) => (count(n)?, count(g)?, count(i)?, count(o)?),
            _ => return Err("the first line must be `rows N gates G inputs I outputs O`".into()),
        };
    if gates > rows || inputs + outputs > gates {
        return Err("inconsistent header counts".into());
    }
    let mut column = |name: &str| -> Result<Vec<u64>, String> {
        let line = lines.next().ok_or_else(|| format!("missing column {name}"))?;
        let mut fields = line.split_whitespace();
        if fields.next() != Some(name) {
            return Err(format!("expected column {name}"));
        }
        let values = fields.map(|v| v.parse::<u64>().map_err(|e| e.to_string())).collect::<Result<Vec<_>, _>>()?;
        if values.len() != rows {
            return Err(format!("column {name} has {} values, expected {rows}", values.len()));
        }
        Ok(values)
    };
    let public = column(PUBLIC)?;
    let committed = COMMITTED.iter().map(|name| column(name)).collect::<Result<Vec<_>, _>>()?;
    Ok(Columns { rows, gates, inputs, outputs, public, committed })
}

fn fps(values: &[u64]) -> Vec<Fp> {
    values.iter().map(|v| Fp::new(*v)).collect()
}

/// Load a descriptor: its bytes must hash to `pin`.
pub fn load(cbor: &[u8], pin: &[u8; 32]) -> Result<PiopDescriptor, DescriptorError> {
    PiopDescriptor::from_canonical_dcbor(cbor, pin)
}

/// The prover's assignment of the public and committed columns.
pub fn witness<'d>(desc: &'d PiopDescriptor, columns: &Columns) -> Result<Witness<'d>, WitnessError> {
    let mut w = Witness::new(desc);
    w.set(TABLE, PUBLIC, fps(&columns.public))?;
    for (name, values) in COMMITTED.iter().zip(&columns.committed) {
        w.set(TABLE, name, fps(values))?;
    }
    Ok(w)
}

/// The verifier's public column.
pub fn public_inputs<'d>(desc: &'d PiopDescriptor, public: &[u64]) -> Result<PublicInputs<'d>, WitnessError> {
    let mut p = PublicInputs::new(desc);
    p.set(TABLE, PUBLIC, fps(public))?;
    Ok(p)
}

/// Prove with `w`. The prover's randomness is expanded from `seed`.
pub fn prove(w: &Witness, seed: [u8; 32]) -> ZkPiopProof {
    let mut rng = XofRng::from_seed(seed);
    let (proof, obligations) =
        prove_zk(w, &mut rng, &mut Transcript::new(PROTOCOL)).expect("every column is assigned");
    assert!(obligations.is_empty(), "compiled descriptors have no Keccak calls");
    proof
}

/// Verify `proof` against the public column alone.
pub fn verify(public: &PublicInputs, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
    let obligations = verify_zk(public, proof, &mut Transcript::new(PROTOCOL))?;
    assert!(obligations.is_empty(), "compiled descriptors have no Keccak calls");
    Ok(())
}
