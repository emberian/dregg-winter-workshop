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

/// Canonical 4-byte magic prefix for binary `.wwit` witness files.
pub const WWIT_MAGIC: [u8; 4] = *b"WWIT";
/// Binary `.wwit` codec format version.
pub const WWIT_VERSION: u32 = 1;
/// Canonical 4-byte magic prefix for binary `.wports` port-map files.
pub const WPRT_MAGIC: [u8; 4] = *b"WPRT";
/// Binary `.wports` codec format version.
pub const WPRT_VERSION: u32 = 1;

const WWIT_HEADER_BYTES: usize = 44;
const WPRT_HEADER_BYTES: usize = 16;

struct BinWriter(Vec<u8>);

impl BinWriter {
    fn with_capacity(cap: usize) -> Self {
        Self(Vec::with_capacity(cap))
    }

    fn bytes(&mut self, b: &[u8]) {
        self.0.extend_from_slice(b);
    }

    fn u32(&mut self, v: usize) {
        let v32 = u32::try_from(v).expect("binary codec count fits u32");
        self.0.extend_from_slice(&v32.to_le_bytes());
    }

    fn u32_raw(&mut self, v: u32) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    fn u64(&mut self, v: u64) {
        self.0.extend_from_slice(&v.to_le_bytes());
    }

    fn usize_as_u64(&mut self, v: usize) {
        self.u64(v as u64);
    }

    fn str(&mut self, s: &str) {
        self.u32(s.len());
        self.bytes(s.as_bytes());
    }
}

struct BinReader<'a> {
    buf: &'a [u8],
    pos: usize,
}

impl<'a> BinReader<'a> {
    fn new(buf: &'a [u8]) -> Self {
        Self { buf, pos: 0 }
    }

    fn remaining(&self) -> usize {
        self.buf.len().saturating_sub(self.pos)
    }

    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self
            .pos
            .checked_add(n)
            .ok_or_else(|| "binary codec offset overflow".to_string())?;
        if end > self.buf.len() {
            return Err("unexpected end of binary input".into());
        }
        let slice = &self.buf[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    fn u32(&mut self) -> Result<u32, String> {
        let b: [u8; 4] = self.take(4)?.try_into().unwrap();
        Ok(u32::from_le_bytes(b))
    }

    fn u64(&mut self) -> Result<u64, String> {
        let b: [u8; 8] = self.take(8)?.try_into().unwrap();
        Ok(u64::from_le_bytes(b))
    }

    fn usize_u64(&mut self, what: &str) -> Result<usize, String> {
        let v = self.u64()?;
        usize::try_from(v).map_err(|_| format!("{what} overflows usize: {v}"))
    }

    fn usize_u32(&mut self, what: &str) -> Result<usize, String> {
        let v = self.u32()?;
        usize::try_from(v).map_err(|_| format!("{what} overflows usize: {v}"))
    }

    fn check_min_bytes(&self, count: usize, min_per_item: usize, what: &str) -> Result<(), String> {
        let need = count
            .checked_mul(min_per_item)
            .ok_or_else(|| format!("{what} byte length overflow"))?;
        if need > self.remaining() {
            return Err(format!("{what} count {count} exceeds remaining input bytes"));
        }
        Ok(())
    }

    fn ident(&mut self, what: &str) -> Result<String, String> {
        let len = self.usize_u32(what)?;
        if len == 0 {
            return Err(format!("{what} must not be empty"));
        }
        let raw = self.take(len)?;
        let s = std::str::from_utf8(raw).map_err(|e| format!("invalid UTF-8 in {what}: {e}"))?;
        if s.chars().any(char::is_whitespace) {
            return Err(format!("{what} must not contain whitespace: {s}"));
        }
        Ok(s.to_owned())
    }

    fn finish(self) -> Result<(), String> {
        if self.pos != self.buf.len() {
            return Err(format!(
                "trailing {} byte(s) after binary payload",
                self.buf.len() - self.pos
            ));
        }
        Ok(())
    }
}

impl Columns {
    /// Canonical little-endian binary `.wwit` serialization (`b"WWIT"` magic, version `1`),
    /// eliminating ASCII decimal integer parsing for large witness tables.
    ///
    /// Layout:
    /// * `[0..4]`: `b"WWIT"`
    /// * `[4..8]`: version `1u32` (LE)
    /// * `[8..32]`: `rows`, `gates`, `ports` (`3 x u64` LE)
    /// * `[32..44]`: `num_public`, `num_committed`, `num_sparse` (`3 x u32` LE)
    /// * `public` columns: `(table, column, num_values: u64, values: [u64; num_values])`
    /// * `committed` columns: `(table, column, num_values: u64, values: [u64; num_values])`
    /// * `sparse` columns: `(table, column, num_entries: u64, entries: [(row: u64, value: u64)])`
    pub fn to_wwit_bytes(&self) -> Vec<u8> {
        let est_dense: usize = self
            .public
            .iter()
            .chain(self.committed.iter())
            .map(|c| 16 + c.table.len() + c.column.len() + c.values.len().saturating_mul(8))
            .sum();
        let est_sparse: usize = self
            .sparse
            .iter()
            .map(|c| 16 + c.table.len() + c.column.len() + c.entries.len().saturating_mul(16))
            .sum();
        let mut w = BinWriter::with_capacity(WWIT_HEADER_BYTES + est_dense + est_sparse);
        w.bytes(&WWIT_MAGIC);
        w.u32_raw(WWIT_VERSION);
        w.usize_as_u64(self.rows);
        w.usize_as_u64(self.gates);
        w.usize_as_u64(self.ports);
        w.u32(self.public.len());
        w.u32(self.committed.len());
        w.u32(self.sparse.len());

        for col in self.public.iter().chain(self.committed.iter()) {
            w.str(&col.table);
            w.str(&col.column);
            w.usize_as_u64(col.values.len());
            for &v in &col.values {
                w.u64(v);
            }
        }
        for col in &self.sparse {
            w.str(&col.table);
            w.str(&col.column);
            w.usize_as_u64(col.entries.len());
            for &(row, val) in &col.entries {
                w.usize_as_u64(row);
                w.u64(val);
            }
        }
        w.0
    }

    /// Decode a canonical binary `.wwit` witness payload with strict overflow-safe bounds checks.
    ///
    /// Enforces every structural invariant of [`parse_columns`]: exact magic/version, consistent
    /// header counts (`gates <= rows`, `2 * ports <= gates`), no fixed columns, no duplicate
    /// `(table, column)` names, nonzero strictly increasing sparse rows, and no trailing bytes.
    pub fn from_wwit_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = BinReader::new(bytes);
        if r.remaining() < WWIT_HEADER_BYTES {
            return Err("truncated WWIT header".into());
        }
        let magic = r.take(4)?;
        if magic != WWIT_MAGIC {
            return Err("invalid WWIT magic".into());
        }
        let version = r.u32()?;
        if version != WWIT_VERSION {
            return Err(format!("unsupported WWIT version {version}"));
        }
        let rows = r.usize_u64("rows")?;
        let gates = r.usize_u64("gates")?;
        let ports = r.usize_u64("ports")?;
        if gates > rows || ports.checked_mul(2).is_none_or(|p| p > gates) {
            return Err("inconsistent header counts".into());
        }
        let num_public = r.usize_u32("num_public")?;
        let num_committed = r.usize_u32("num_committed")?;
        let num_sparse = r.usize_u32("num_sparse")?;

        // Every column record requires at least two 1-byte strings (5+5 B) + an 8-byte count = 18 B.
        let total_cols = num_public
            .checked_add(num_committed)
            .and_then(|v| v.checked_add(num_sparse))
            .ok_or_else(|| "column count overflow".to_string())?;
        r.check_min_bytes(total_cols, 18, "columns")?;

        let mut seen = std::collections::BTreeSet::new();
        let mut read_dense = |count: usize| -> Result<Vec<Column>, String> {
            let mut out = Vec::with_capacity(count);
            for _ in 0..count {
                let table = r.ident("table name")?;
                let column = r.ident("column name")?;
                if is_fixed(&table, &column) {
                    return Err(format!(
                        "{table}.{column} is fixed by the row index; the file may not supply it"
                    ));
                }
                if !seen.insert((table.clone(), column.clone())) {
                    return Err(format!("{table}.{column} has two entries"));
                }
                let n = r.usize_u64("column values length")?;
                r.check_min_bytes(n, 8, "column values")?;
                let raw = r.take(n.checked_mul(8).ok_or_else(|| "column byte length overflow".to_string())?)?;
                let mut values = Vec::with_capacity(n);
                for chunk in raw.chunks_exact(8) {
                    values.push(u64::from_le_bytes(chunk.try_into().unwrap()));
                }
                out.push(Column { table, column, values });
            }
            Ok(out)
        };

        let public = read_dense(num_public)?;
        let committed = read_dense(num_committed)?;

        let mut sparse = Vec::with_capacity(num_sparse);
        for _ in 0..num_sparse {
            let table = r.ident("sparse table name")?;
            let column = r.ident("sparse column name")?;
            if is_fixed(&table, &column) {
                return Err(format!(
                    "{table}.{column} is fixed by the row index; the file may not supply it"
                ));
            }
            if !seen.insert((table.clone(), column.clone())) {
                return Err(format!("{table}.{column} has two entries"));
            }
            let n = r.usize_u64("sparse entry count")?;
            r.check_min_bytes(n, 16, "sparse entries")?;
            let mut entries = Vec::with_capacity(n);
            let mut prev_row: Option<usize> = None;
            for _ in 0..n {
                let row = r.usize_u64("sparse row")?;
                let val = r.u64()?;
                if val == 0 {
                    return Err(format!("{table}.{column}: a sparse entry is 0"));
                }
                if let Some(prev) = prev_row && prev >= row {
                    return Err(format!(
                        "{table}.{column}: sparse rows are not strictly increasing"
                    ));
                }
                prev_row = Some(row);
                entries.push((row, val));
            }
            sparse.push(SparseColumn { table, column, entries });
        }

        r.finish()?;
        Ok(Self { rows, gates, ports, public, committed, sparse })
    }
}

impl Ports {
    /// Canonical little-endian binary `.wports` serialization (`b"WPRT"` magic, version `1`).
    ///
    /// Layout:
    /// * `[0..4]`: `b"WPRT"`
    /// * `[4..8]`: version `1u32` (LE)
    /// * `[8..12]`: `num_inputs: u32` (LE)
    /// * `[12..16]`: `num_outputs: u32` (LE)
    /// * `inputs`, then `outputs`: `(index: u64, name: str, num_cells: u32, cells: [(table, column, row: u64)])`
    pub fn to_wprt_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::with_capacity(
            WPRT_HEADER_BYTES + (self.inputs.len() + self.outputs.len()).saturating_mul(64),
        );
        w.bytes(&WPRT_MAGIC);
        w.u32_raw(WPRT_VERSION);
        w.u32(self.inputs.len());
        w.u32(self.outputs.len());
        for port in self.inputs.iter().chain(self.outputs.iter()) {
            w.usize_as_u64(port.index);
            w.str(&port.name);
            w.u32(port.cells.len());
            for cell in &port.cells {
                w.str(&cell.table);
                w.str(&cell.column);
                w.usize_as_u64(cell.row);
            }
        }
        w.0
    }

    /// Decode a canonical binary `.wports` port map with strict overflow-safe bounds checks.
    pub fn from_wprt_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut r = BinReader::new(bytes);
        if r.remaining() < WPRT_HEADER_BYTES {
            return Err("truncated WPRT header".into());
        }
        let magic = r.take(4)?;
        if magic != WPRT_MAGIC {
            return Err("invalid WPRT magic".into());
        }
        let version = r.u32()?;
        if version != WPRT_VERSION {
            return Err(format!("unsupported WPRT version {version}"));
        }
        let num_inputs = r.usize_u32("num_inputs")?;
        let num_outputs = r.usize_u32("num_outputs")?;
        // Each port takes at least 8 (index) + 5 (non-empty name) + 4 (num_cells) = 17 B.
        let total_ports = num_inputs
            .checked_add(num_outputs)
            .ok_or_else(|| "port count overflow".to_string())?;
        r.check_min_bytes(total_ports, 17, "ports")?;

        let mut read_ports = |count: usize| -> Result<Vec<Port>, String> {
            let mut out = Vec::with_capacity(count);
            for _ in 0..count {
                let index = r.usize_u64("port index")?;
                let name = r.ident("port name")?;
                let num_cells = r.usize_u32("port cell count")?;
                // Each cell takes at least 5 (table) + 5 (column) + 8 (row) = 18 B.
                r.check_min_bytes(num_cells, 18, "port cells")?;
                let mut cells = Vec::with_capacity(num_cells);
                for _ in 0..num_cells {
                    let table = r.ident("cell table")?;
                    let column = r.ident("cell column")?;
                    let row = r.usize_u64("cell row")?;
                    cells.push(Cell { table, column, row });
                }
                out.push(Port { index, name, cells });
            }
            Ok(out)
        };

        let inputs = read_ports(num_inputs)?;
        let outputs = read_ports(num_outputs)?;
        r.finish()?;
        Ok(Self { inputs, outputs })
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


#[cfg(test)]
mod binary_codec_tests {
    use super::*;

    #[test]
    fn wwit_roundtrip_and_tamper_rejection() {
        // Real compiled witness fixture roundtrip (ASCII .wit -> binary WWIT -> Columns).
        let fixture_wit = include_str!("../tests/fixtures/legacy_while.wit");
        let parsed = parse_columns(fixture_wit).expect("fixture .wit parses");
        let bin = parsed.to_wwit_bytes();
        assert_eq!(&bin[..4], &WWIT_MAGIC);
        let decoded = Columns::from_wwit_bytes(&bin).expect("binary WWIT decodes");
        assert_eq!(decoded, parsed);

        // Structured synthetic Columns with public, committed, and sparse columns.
        let synthetic = Columns {
            rows: 8,
            gates: 6,
            ports: 2,
            public: vec![Column { table: "w".into(), column: "plo".into(), values: vec![1, 2, 3, 4, 5, 6, 0, 0] }],
            committed: vec![Column {
                table: "w".into(),
                column: "o0".into(),
                values: vec![10, 20, 30, 40, 50, 60, 0, 0],
            }],
            sparse: vec![SparseColumn {
                table: "r".into(),
                column: "mo0l".into(),
                entries: vec![(0, 3), (7, 1), (255, 2)],
            }],
        };
        let sbin = synthetic.to_wwit_bytes();
        assert_eq!(Columns::from_wwit_bytes(&sbin).unwrap(), synthetic);

        // Bad magic, bad version, truncation, trailing bytes.
        let mut bad_magic = sbin.clone();
        bad_magic[0] ^= 1;
        assert!(Columns::from_wwit_bytes(&bad_magic).is_err());

        let mut bad_ver = sbin.clone();
        bad_ver[4] = 99;
        assert!(Columns::from_wwit_bytes(&bad_ver).is_err());

        assert!(Columns::from_wwit_bytes(&sbin[..sbin.len() - 1]).is_err());
        assert!(Columns::from_wwit_bytes(&sbin[..12]).is_err());

        let mut trailing = sbin.clone();
        trailing.push(0);
        assert!(Columns::from_wwit_bytes(&trailing).is_err());

        // Header invariants (`gates > rows`, `2 * ports > gates`).
        let mut bad_gates = sbin.clone();
        bad_gates[16..24].copy_from_slice(&9u64.to_le_bytes());
        assert!(Columns::from_wwit_bytes(&bad_gates).is_err());

        let mut bad_ports = sbin.clone();
        bad_ports[24..32].copy_from_slice(&4u64.to_le_bytes());
        assert!(Columns::from_wwit_bytes(&bad_ports).is_err());

        // Overflow / OOM count headers rejected prior to allocation.
        for huge in [u32::MAX, 1u32 << 28] {
            let mut oom = sbin.clone();
            oom[32..36].copy_from_slice(&huge.to_le_bytes());
            assert!(Columns::from_wwit_bytes(&oom).is_err());
        }

        // Fixed column supplied -> rejected.
        let bad_fixed = Columns {
            rows: 4,
            gates: 4,
            ports: 1,
            public: vec![],
            committed: vec![Column { table: "r".into(), column: "b0".into(), values: vec![0; 4] }],
            sparse: vec![],
        };
        assert!(Columns::from_wwit_bytes(&bad_fixed.to_wwit_bytes()).is_err());

        // Duplicate column -> rejected.
        let bad_dup = Columns {
            rows: 4,
            gates: 4,
            ports: 1,
            public: vec![
                Column { table: "w".into(), column: "plo".into(), values: vec![0; 4] },
                Column { table: "w".into(), column: "plo".into(), values: vec![0; 4] },
            ],
            committed: vec![],
            sparse: vec![],
        };
        assert!(Columns::from_wwit_bytes(&bad_dup.to_wwit_bytes()).is_err());

        // Zero sparse value and non-strictly-increasing sparse rows -> rejected.
        let bad_sparse_zero = Columns {
            rows: 4,
            gates: 4,
            ports: 1,
            public: vec![],
            committed: vec![],
            sparse: vec![SparseColumn { table: "r".into(), column: "m0".into(), entries: vec![(1, 0)] }],
        };
        assert!(Columns::from_wwit_bytes(&bad_sparse_zero.to_wwit_bytes()).is_err());

        let bad_sparse_order = Columns {
            rows: 4,
            gates: 4,
            ports: 1,
            public: vec![],
            committed: vec![],
            sparse: vec![SparseColumn {
                table: "r".into(),
                column: "m0".into(),
                entries: vec![(5, 1), (5, 2)],
            }],
        };
        assert!(Columns::from_wwit_bytes(&bad_sparse_order.to_wwit_bytes()).is_err());
    }

    #[test]
    fn wprt_roundtrip_and_tamper_rejection() {
        let text = "in 0 a w plo 0 w phi 0\nin 1 b w plo 1 w phi 1\nout 0 res w plo 4 w phi 4\n";
        let ports = parse_ports(text).unwrap();
        let bin = ports.to_wprt_bytes();
        assert_eq!(&bin[..4], &WPRT_MAGIC);
        let decoded = Ports::from_wprt_bytes(&bin).unwrap();
        assert_eq!(decoded, ports);

        // Bad magic, bad version, truncated, trailing, OOM header, invalid UTF-8.
        let mut bad_magic = bin.clone();
        bad_magic[3] ^= 0xFF;
        assert!(Ports::from_wprt_bytes(&bad_magic).is_err());

        let mut bad_ver = bin.clone();
        bad_ver[4] = 2;
        assert!(Ports::from_wprt_bytes(&bad_ver).is_err());

        assert!(Ports::from_wprt_bytes(&bin[..bin.len() - 1]).is_err());
        assert!(Ports::from_wprt_bytes(&bin[..8]).is_err());

        let mut trailing = bin.clone();
        trailing.push(0x42);
        assert!(Ports::from_wprt_bytes(&trailing).is_err());

        let mut oom = bin.clone();
        oom[8..12].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(Ports::from_wprt_bytes(&oom).is_err());

        let mut bad_utf8 = bin.clone();
        // First input port name starts at header(16) + index(8) + len(4) = byte 28 ("a").
        bad_utf8[28] = 0xFF;
        assert!(Ports::from_wprt_bytes(&bad_utf8).is_err());
    }
}
