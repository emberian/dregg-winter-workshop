//! Proving and verifying the descriptors `panzk-emit` writes.
//!
//! This crate loads a descriptor under its pin with `dsig-piop`, fills in the columns of a
//! `.wit` file, and runs the prover and the verifier. It has no constraint authoring and no
//! Pancake semantics: what a descriptor means is the Lean theorems `compile_sound` and
//! `compile_complete`, and the witness columns come from the Lean emitter.

#![deny(warnings)]

use dsig_field::{Fp, Transcript};
use dsig_piop::{
    Claims, DescriptorError, IdealOracle, OracleError, PiopDescriptor, PublicInputs, VerifyError, Witness,
    WitnessError, prove, verify,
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
    /// Rows `gates - outputs .. gates` are the public output bits; the last is `ok`.
    pub outputs: usize,
    pub public: Vec<u64>,
    /// One vector per name in [`COMMITTED`].
    pub committed: Vec<Vec<u64>>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Rejected {
    Verify(VerifyError),
    Oracle(OracleError),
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

/// Prove with `w`, verify against `public`, and discharge the evaluation claims against the
/// columns the prover committed.
pub fn prove_and_verify(w: &Witness, public: &PublicInputs) -> Result<Claims, Rejected> {
    let mut oracle = IdealOracle::new();
    let (proof, _) = prove(w, &mut oracle, &mut Transcript::new(PROTOCOL)).expect("every column is assigned");
    let claims = verify(public, &proof, &mut Transcript::new(PROTOCOL)).map_err(Rejected::Verify)?;
    oracle.discharge(&claims).map_err(Rejected::Oracle)?;
    Ok(claims)
}
