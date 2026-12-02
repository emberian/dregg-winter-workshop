//! Proving and verifying the descriptors `panzk-emit` writes.
//!
//! This crate loads a descriptor under its pin with `dsig-piop`, fills in the columns of a
//! `.wit` file, and runs `dsig-piop`'s zero-knowledge prover and verifier, in which every
//! committed column is bound by a WHIR polynomial commitment. It has no constraint authoring and no
//! Pancake semantics: what a descriptor means is the Lean theorems `compile_sound` and
//! `compile_complete`, and the columns come from the Lean emitter.
//!
//! A `.wit` file carries the public and committed columns of the word-gate table and the
//! sparse multiplicities of the byte and nibble lookups. The descriptor supplies the lookup
//! values. Historical descriptors with a 65,536-row range table use [`fixed_value`] to
//! reconstruct its bit columns. Loading rejects missing columns, duplicates and invalid sparse
//! rows. In Lean, `fileWitness_eq` identifies the emitted witness with the compiler witness.
//! A `.ports` file has one line per port word,
//! `<in|out> <index> <name>` followed by the table, column and row of each of its cells, the low
//! 32-bit half first (`portsText`); the Lean theorems `statementOf_input` and
//! `statementOf_output` say the statement holds the halves of the word there.

#![deny(warnings)]

pub mod native_witness;
pub use native_witness::{NativeCircuit, NativeRun, NativeWitnessError, native_witness};

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{
    DescriptorError, PiopDescriptor, PublicInputs, Witness, WitnessError, ZkPiopProof,
    ZkVerifyError, prove_zk, verify_zk_closed,
};

const PROTOCOL: &[u8] = b"panzk-prove";

/// One column of a `.wit` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Column {
    pub table: String,
    pub column: String,
    pub values: Vec<u64>,
}

/// A committed column written sparse: the rows whose value is not `0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseColumn {
    pub table: String,
    pub column: String,
    /// `(row, value)`, rows strictly increasing, values not `0`.
    pub entries: Vec<(usize, u64)>,
}

/// The columns of a `.wit` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Columns {
    /// Rows of the gate table.
    pub rows: usize,
    /// Its first `gates` rows hold gates; the rest are padding.
    pub gates: usize,
    /// Input port words, and as many output port words.
    pub ports: usize,
    pub public: Vec<Column>,
    /// The committed columns written dense.
    pub committed: Vec<Column>,
    /// The committed columns written sparse.
    pub sparse: Vec<SparseColumn>,
}

/// The table whose columns [`FIXED_COLUMNS`] are.
pub const RANGE_TABLE: &str = "r";

/// Row count of the original word descriptor’s fixed range table.
pub const RANGE_ROWS: usize = 1 << 16;

/// The columns of [`RANGE_TABLE`] that the row index fixes (dsig's `rFixedColumns`).
pub const FIXED_COLUMNS: [&str; 17] = [
    "b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7", "b8", "b9", "b10", "b11", "b12", "b13", "b14",
    "b15", "an",
];

/// Whether `table.column` is a fixed column, which a `.wit` file may not supply.
pub fn is_fixed(table: &str, column: &str) -> bool {
    table == RANGE_TABLE && FIXED_COLUMNS.contains(&column)
}

/// The value of the fixed column `column` on row `j` (`rCell` in dsig's `WordCells`).
pub fn fixed_value(column: &str, j: usize) -> Option<u64> {
    let j = j as u64;
    match column {
        "an" => Some((j % 256) & (j / 256 % 256)),
        _ => {
            let k = column.strip_prefix('b')?.parse::<u32>().ok()?;
            (k < 16 && column == format!("b{k}")).then(|| (j >> k) & 1)
        }
    }
}

impl Columns {
    fn find<'a>(list: &'a mut [Column], table: &str, column: &str) -> Option<&'a mut Vec<u64>> {
        list.iter_mut()
            .find(|c| c.table == table && c.column == column)
            .map(|c| &mut c.values)
    }

    /// The public column `table.column`.
    pub fn public_mut(&mut self, table: &str, column: &str) -> Option<&mut Vec<u64>> {
        Self::find(&mut self.public, table, column)
    }

    /// The committed column `table.column`.
    pub fn committed_mut(&mut self, table: &str, column: &str) -> Option<&mut Vec<u64>> {
        Self::find(&mut self.committed, table, column)
    }
}

/// A cell of a table.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cell {
    pub table: String,
    pub column: String,
    pub row: usize,
}

/// A port word and the cells holding it, the low half first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Port {
    pub index: usize,
    pub name: String,
    pub cells: Vec<Cell>,
}

/// The port map of a `.ports` file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ports {
    pub inputs: Vec<Port>,
    pub outputs: Vec<Port>,
}

impl Ports {
    /// The output port called `name`.
    pub fn output(&self, name: &str) -> Option<&Port> {
        self.outputs.iter().find(|p| p.name == name)
    }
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

fn count(v: &str) -> Result<usize, String> {
    v.parse::<usize>().map_err(|e| e.to_string())
}

fn sparse_entry(field: &str) -> Result<(usize, u64), String> {
    let (row, value) = field
        .split_once(':')
        .ok_or_else(|| format!("a sparse entry is `<row>:<value>`: {field}"))?;
    Ok((
        count(row)?,
        value.parse::<u64>().map_err(|e| e.to_string())?,
    ))
}

/// Parse a `.wit` file. A file that supplies a fixed column ([`is_fixed`]), names a column twice,
/// or has sparse entries that are `0` or not in strictly increasing row order is refused.
pub fn parse_columns(text: &str) -> Result<Columns, String> {
    let mut lines = text.lines();
    let (rows, gates, ports) = match lines
        .next()
        .map(|l| l.split_whitespace().collect::<Vec<_>>())
        .as_deref()
    {
        Some(["rows", r, "gates", g, "ports", n]) => (count(r)?, count(g)?, count(n)?),
        _ => return Err("the first line must be `rows R gates G ports N`".into()),
    };
    if gates > rows || ports.checked_mul(2).is_none_or(|p| p > gates) {
        return Err("inconsistent header counts".into());
    }
    let (mut public, mut committed, mut sparse) = (Vec::new(), Vec::new(), Vec::new());
    let mut seen = std::collections::BTreeSet::new();
    for line in lines {
        let mut fields = line.split_whitespace().peekable();
        let (kind, table, column) = match (fields.next(), fields.next(), fields.next()) {
            (Some(k), Some(t), Some(c)) => (k, t.to_string(), c.to_string()),
            _ => {
                return Err(format!(
                    "a column line is `<public|committed> <table> <column> v…`: {line:.40}"
                ));
            }
        };
        if is_fixed(&table, &column) {
            return Err(format!(
                "{table}.{column} is fixed by the row index; the file may not supply it"
            ));
        }
        if !seen.insert((table.clone(), column.clone())) {
            return Err(format!("{table}.{column} has two lines"));
        }
        if kind == "committed" && fields.peek() == Some(&"sparse") {
            fields.next();
            let entries = fields.map(sparse_entry).collect::<Result<Vec<_>, _>>()?;
            if entries.iter().any(|&(_, v)| v == 0) {
                return Err(format!("{table}.{column}: a sparse entry is 0"));
            }
            if entries.windows(2).any(|w| w[0].0 >= w[1].0) {
                return Err(format!(
                    "{table}.{column}: sparse rows are not strictly increasing"
                ));
            }
            sparse.push(SparseColumn {
                table,
                column,
                entries,
            });
            continue;
        }
        let values = fields
            .map(|v| v.parse::<u64>().map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        let entry = Column {
            table,
            column,
            values,
        };
        match kind {
            "public" => public.push(entry),
            "committed" => committed.push(entry),
            _ => return Err(format!("unknown column kind {kind}")),
        }
    }
    Ok(Columns {
        rows,
        gates,
        ports,
        public,
        committed,
        sparse,
    })
}

/// Parse a `.ports` file.
pub fn parse_ports(text: &str) -> Result<Ports, String> {
    let (mut inputs, mut outputs) = (Vec::new(), Vec::new());
    for line in text.lines() {
        let fields = line.split_whitespace().collect::<Vec<_>>();
        if fields.len() < 3 || (fields.len() - 3) % 3 != 0 {
            return Err(format!(
                "a port line is `<in|out> <index> <name> (<table> <column> <row>)…`: {line}"
            ));
        }
        let cells = fields[3..]
            .chunks(3)
            .map(|c| {
                Ok(Cell {
                    table: c[0].into(),
                    column: c[1].into(),
                    row: count(c[2])?,
                })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let port = Port {
            index: count(fields[1])?,
            name: fields[2].into(),
            cells,
        };
        match fields[0] {
            "in" => inputs.push(port),
            "out" => outputs.push(port),
            d => return Err(format!("unknown port direction {d}")),
        }
    }
    Ok(Ports { inputs, outputs })
}

/// The column's values as field elements. A value `>= P` is refused rather than reduced: reduced,
/// `v + P` and `v` would be two statements with one proof.
fn fps(c: &Column) -> Result<Vec<Fp>, ColumnsError> {
    c.values
        .iter()
        .enumerate()
        .map(|(row, &v)| fp(&c.table, &c.column, row, v))
        .collect()
}

fn fp(table: &str, column: &str, row: usize, value: u64) -> Result<Fp, ColumnsError> {
    Fp::from_canonical(value).ok_or_else(|| ColumnsError::NonCanonical {
        table: table.into(),
        column: column.into(),
        row,
        value,
    })
}

/// Load a descriptor: its bytes must hash to `pin`.
pub fn load(cbor: &[u8], pin: &[u8; 32]) -> Result<PiopDescriptor, DescriptorError> {
    PiopDescriptor::from_canonical_dcbor(cbor, pin)
}

/// Why the columns of a `.wit` file do not make a witness for a descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ColumnsError {
    Witness(WitnessError),
    /// A sparse entry names a row past the end of its table.
    SparseRow {
        table: String,
        column: String,
        row: usize,
    },
    /// The descriptor's range table does not have [`RANGE_ROWS`] rows.
    RangeRows(usize),
    /// The header's `rows` is not the row count of the descriptor's gate table `w`.
    HeaderRows {
        header: usize,
        table: usize,
    },
    /// A value is not the canonical representative of a field element (it is `>= P`).
    NonCanonical {
        table: String,
        column: String,
        row: usize,
        value: u64,
    },
    /// A `(table, column)` was supplied more than once in [`Columns`] or `public`.
    DuplicateColumn {
        table: String,
        column: String,
    },
}

impl From<WitnessError> for ColumnsError {
    fn from(e: WitnessError) -> Self {
        Self::Witness(e)
    }
}

fn validate_column_target<'d>(
    desc: &'d PiopDescriptor,
    table: &str,
    column: &str,
    expected_kind: ColumnKind,
    seen: &mut std::collections::BTreeSet<(String, String)>,
) -> Result<usize, ColumnsError> {
    if is_fixed(table, column) {
        return Err(WitnessError::NotAssignable {
            table: table.into(),
            column: column.into(),
        }
        .into());
    }
    let (_, t) = desc
        .table(table)
        .ok_or_else(|| WitnessError::UnknownTable(table.into()))?;
    let (_, col) = t.column(column).ok_or_else(|| WitnessError::UnknownColumn {
        table: table.into(),
        column: column.into(),
    })?;
    if col.kind() != expected_kind {
        return Err(WitnessError::NotAssignable {
            table: table.into(),
            column: column.into(),
        }
        .into());
    }
    if !seen.insert((table.into(), column.into())) {
        return Err(ColumnsError::DuplicateColumn {
            table: table.into(),
            column: column.into(),
        });
    }
    Ok(t.rows())
}

/// The prover's assignment: every public and committed column of the file, each sparse column
/// `0` off its entries, and the fixed columns of the range table rebuilt from the row index.
pub fn witness<'d>(
    desc: &'d PiopDescriptor,
    columns: &Columns,
) -> Result<Witness<'d>, ColumnsError> {
    let gate_rows = desc
        .table("w")
        .ok_or_else(|| WitnessError::UnknownTable("w".into()))?
        .1
        .rows();
    if gate_rows != columns.rows {
        return Err(ColumnsError::HeaderRows {
            header: columns.rows,
            table: gate_rows,
        });
    }
    let mut seen = std::collections::BTreeSet::new();
    let mut w = Witness::new(desc);
    for (c, kind) in columns
        .public
        .iter()
        .map(|c| (c, ColumnKind::Public))
        .chain(columns.committed.iter().map(|c| (c, ColumnKind::Committed)))
    {
        let expected_rows = validate_column_target(desc, &c.table, &c.column, kind, &mut seen)?;
        if c.values.len() != expected_rows {
            return Err(WitnessError::WrongLength {
                table: c.table.clone(),
                column: c.column.clone(),
                expected: expected_rows,
                got: c.values.len(),
            }
            .into());
        }
        w.set(&c.table, &c.column, fps(c)?)?;
    }
    for c in &columns.sparse {
        let rows =
            validate_column_target(desc, &c.table, &c.column, ColumnKind::Committed, &mut seen)?;
        let mut values = vec![Fp::new(0); rows];
        for &(row, v) in &c.entries {
            *values.get_mut(row).ok_or_else(|| ColumnsError::SparseRow {
                table: c.table.clone(),
                column: c.column.clone(),
                row,
            })? = fp(&c.table, &c.column, row, v)?;
        }
        w.set(&c.table, &c.column, values)?;
    }
    if let Some((_, t)) = desc.table(RANGE_TABLE) && t.column("b0").is_some() {
        if t.rows() != RANGE_ROWS {
            return Err(ColumnsError::RangeRows(t.rows()));
        }
        for column in FIXED_COLUMNS {
            let values = (0..RANGE_ROWS)
                .map(|j| Fp::new(fixed_value(column, j).expect("a fixed column")))
                .collect();
            w.set(RANGE_TABLE, column, values)?;
        }
    }
    for t in desc.tables() {
        for c in t.columns() {
            if c.kind() != ColumnKind::Preprocessed && w.get(t.name(), c.name()).is_none() {
                return Err(WitnessError::Missing {
                    table: t.name().into(),
                    column: c.name().into(),
                }
                .into());
            }
        }
    }
    Ok(w)
}

/// The verifier's public columns. Every value must be canonical (`< P`), and every first-phase
/// public column of `desc` must be supplied with exact length.
pub fn public_inputs<'d>(
    desc: &'d PiopDescriptor,
    public: &[Column],
) -> Result<PublicInputs<'d>, ColumnsError> {
    let mut seen = std::collections::BTreeSet::new();
    let mut p = PublicInputs::new(desc);
    for c in public {
        let expected_rows =
            validate_column_target(desc, &c.table, &c.column, ColumnKind::Public, &mut seen)?;
        if c.values.len() != expected_rows {
            return Err(WitnessError::WrongLength {
                table: c.table.clone(),
                column: c.column.clone(),
                expected: expected_rows,
                got: c.values.len(),
            }
            .into());
        }
        p.set(&c.table, &c.column, fps(c)?)?;
    }
    for t in desc.tables() {
        for c in t.columns() {
            if c.kind() == ColumnKind::Public && !c.second_phase() && p.get(t.name(), c.name()).is_none() {
                return Err(WitnessError::Missing {
                    table: t.name().into(),
                    column: c.name().into(),
                }
                .into());
            }
        }
    }
    Ok(p)
}

/// Prove with `w`. The prover's randomness is expanded from `seed`.
pub fn prove(w: &Witness, seed: [u8; 32]) -> ZkPiopProof {
    let mut rng = XofRng::from_seed(seed);
    let (proof, obligations) =
        prove_zk(w, &mut rng, &mut Transcript::new(PROTOCOL)).expect("every column is assigned");
    assert!(
        obligations.is_empty(),
        "compiled descriptors have no Keccak calls"
    );
    proof
}

/// Verify `proof` against the public columns alone. Compiled descriptors have no Keccak calls,
/// so a proof that leaves a Keccak obligation is refused (`verify_zk_closed`).
pub fn verify(public: &PublicInputs, proof: &ZkPiopProof) -> Result<(), ZkVerifyError> {
    verify_zk_closed(public, proof, &mut Transcript::new(PROTOCOL))
}
