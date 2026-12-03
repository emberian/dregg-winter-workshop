//! Satisfaction known-answer vectors for every pinned descriptor.
//!
//! For each descriptor in [`registry`] the crate that owns it fills an honest witness with its
//! own code; [`Case`]s are that witness and mutations of it, each mutation naming the
//! constraint it is meant to break. `satkat-write` renders every case as a column file;
//! `lake exe dsig-satcheck` (Lean, `lean/SatCheck.lean`) decodes the pinned bytes, evaluates
//! `checkSatBool` on each file and writes one line per case to `kat/<group>.txt`:
//!
//! ```text
//! sat DESCRIPTOR CASE 0|1 PIN WITNESS_HASH FAILS WEAK_PIN
//! ```
//!
//! `tests/sat_kat.rs` regenerates every case, checks its column file hashes to `WITNESS_HASH`
//! (so the file Lean judged is the one regenerated here), checks `PIN` against the descriptor
//! the owning crate loads, runs the Rust interpreter (prove, verify, discharge against an
//! [`IdealOracle`]) and requires its verdict to equal Lean's. For a mutated case it then drops
//! exactly the constraints Lean lists in `FAILS` from the descriptor bytes
//! (`dsig_piop::ir::canonical_dcbor_without`), loads the result under `WEAK_PIN`, the pin Lean
//! computed for the descriptor without them (so the weakened descriptor is Lean's, not
//! authored here), and requires the weakened interpreter to accept: the mutation breaks those
//! constraints and nothing else the Rust interpreter checks.
//!
//! The column files are not committed (the largest are tens of megabytes); the verdicts and
//! the witness hashes are, and the witnesses are regenerated deterministically.

use dsig_field::keccak::turboshake256;
use dsig_field::{Fp, Transcript};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{DescriptorError, IdealOracle, PiopDescriptor, Witness, prove, verify};

pub mod agg;
pub mod certs;
pub mod piop;
pub mod realcrypto;
pub mod zkstripe;

/// The `0x1F`-domain TurboSHAKE256 of a rendered column file.
pub const WITNESS_HASH_DOMAIN: u8 = 0x1F;
pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    bytes.iter().flat_map(|b| [DIGITS[(b >> 4) as usize] as char, DIGITS[(b & 15) as usize] as char]).collect()
}

pub fn unhex32(s: &str) -> Option<[u8; 32]> {
    let b = s.as_bytes();
    if b.len() != 64 {
        return None;
    }
    let nib = |c: u8| (c as char).to_digit(16).map(|d| d as u8);
    let mut out = [0u8; 32];
    for (i, o) in out.iter_mut().enumerate() {
        *o = nib(b[2 * i])? << 4 | nib(b[2 * i + 1])?;
    }
    Some(out)
}

pub fn turboshake32(data: &[u8], domain: u8) -> [u8; 32] {
    let mut out = [0u8; 32];
    turboshake256(data, domain, &mut out);
    out
}

pub struct AssignedColumn {
    pub public: bool,
    pub table: String,
    pub column: String,
    pub values: Vec<Fp>,
}

/// Every public and committed column of a descriptor: the public ones of every table in
/// descriptor order, then the committed ones, which is the order `dsig-satcheck` requires.
pub struct Cols {
    desc: &'static PiopDescriptor,
    cols: Vec<AssignedColumn>,
}

impl Cols {
    /// The columns of a complete witness; panics on a column the witness left unset.
    pub fn from_witness(w: &Witness<'static>) -> Self {
        let desc = w.descriptor();
        let mut cols = Vec::new();
        for kind in [ColumnKind::Public, ColumnKind::Committed] {
            for t in desc.tables() {
                for c in t.columns().iter().filter(|c| c.kind() == kind) {
                    let values = w
                        .get(t.name(), c.name())
                        .unwrap_or_else(|| panic!("honest witness leaves {}.{} unset", t.name(), c.name()))
                        .to_vec();
                    cols.push(AssignedColumn { public: kind == ColumnKind::Public, table: t.name().into(), column: c.name().into(), values });
                }
            }
        }
        Self { desc, cols }
    }

    pub fn descriptor(&self) -> &'static PiopDescriptor {
        self.desc
    }

    pub fn columns(&self) -> &[AssignedColumn] {
        &self.cols
    }

    pub fn column_mut(&mut self, table: &str, column: &str) -> &mut Vec<Fp> {
        &mut self
            .cols
            .iter_mut()
            .find(|c| c.table == table && c.column == column)
            .unwrap_or_else(|| panic!("no assignable column {table}.{column}"))
            .values
    }

    pub fn get(&self, table: &str, column: &str, row: usize) -> Fp {
        self.cols.iter().find(|c| c.table == table && c.column == column).unwrap_or_else(|| panic!("no column {table}.{column}")).values[row]
    }

    pub fn set(&mut self, table: &str, column: &str, row: usize, v: Fp) {
        self.column_mut(table, column)[row] = v;
    }

    /// The same columns as a witness of `desc` (which must have this descriptor's tables).
    pub fn witness_for<'d>(&self, desc: &'d PiopDescriptor) -> Witness<'d> {
        let mut w = Witness::new(desc);
        for c in &self.cols {
            w.set(&c.table, &c.column, c.values.clone()).unwrap_or_else(|e| panic!("{}.{}: {e:?}", c.table, c.column));
        }
        w
    }

    pub fn witness(&self) -> Witness<'static> {
        self.witness_for(self.desc)
    }

    /// The column file: `col pub|wit TABLE COLUMN v,v,...` per line.
    pub fn render(&self) -> String {
        let mut s = String::new();
        for c in &self.cols {
            s.push_str(if c.public { "col pub " } else { "col wit " });
            s.push_str(&c.table);
            s.push(' ');
            s.push_str(&c.column);
            s.push(' ');
            for (i, v) in c.values.iter().enumerate() {
                if i > 0 {
                    s.push(',');
                }
                s.push_str(&v.value().to_string());
            }
            s.push('\n');
        }
        s
    }
}

/// What a case is meant to do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Breaks {
    /// The honest witness: both sides accept.
    Nothing,
    /// Breaks this constraint (`gate:NAME`, `logup:NAME`, `linmem:NAME`, `before:NAME`):
    /// Lean must list it among the failing constraints.
    Constraint(&'static str),
    /// Breaks only the Keccak relation of this `keccak_gkr_calls` entry, which Lean's `Sat`
    /// does not model: Lean and the Rust descriptor check accept, the Keccak discharge refuses.
    Keccak(&'static str),
}

pub struct Case {
    pub name: &'static str,
    pub breaks: Breaks,
    pub cols: Cols,
}

impl Case {
    pub fn honest(cols: Cols) -> Self {
        Case { name: "honest", breaks: Breaks::Nothing, cols }
    }
}

/// `honest` with `f` applied, breaking `breaks`.
pub fn mutate(honest: &Cols, name: &'static str, breaks: Breaks, f: impl FnOnce(&mut Cols)) -> Case {
    let mut cols = Cols { desc: honest.desc, cols: honest.cols.iter().map(|c| AssignedColumn { public: c.public, table: c.table.clone(), column: c.column.clone(), values: c.values.clone() }).collect() };
    f(&mut cols);
    Case { name, breaks, cols }
}

pub struct Entry {
    pub name: &'static str,
    /// Workspace-relative path of the pinned `.dsig.cbor`.
    pub path: &'static str,
    pub cbor: &'static [u8],
    /// Proving it takes more than a few seconds: its test runs on a build box.
    pub heavy: bool,
    /// The descriptor as the owning crate loads it (under the owning crate's pin).
    pub descriptor: fn() -> &'static PiopDescriptor,
    pub cases: fn() -> Vec<Case>,
}

pub fn registry() -> Vec<Entry> {
    [piop::entries(), certs::entries(), realcrypto::entries(), agg::entries(), zkstripe::entries()].into_iter().flatten().collect()
}

pub fn entry(name: &str) -> Entry {
    registry().into_iter().find(|e| e.name == name).unwrap_or_else(|| panic!("no satkat entry {name}"))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Verdict {
    /// The proof verifies and every evaluation claim is discharged: the descriptor's gates and
    /// buses hold. This is the counterpart of Lean's `checkSatBool`.
    pub sat: bool,
    /// Every Keccak obligation the prover's claims carry satisfies the ideal relation.
    pub keccak: bool,
}

/// The Rust interpreter: prove against an ideal oracle, verify, discharge.
pub fn interpret(w: &Witness) -> Verdict {
    let mut oracle = IdealOracle::new();
    let protocol = b"dsig-satkat";
    let (proof, prover_claims) = prove(w, &mut oracle, &mut Transcript::new(protocol)).expect("witness complete");
    let keccak = prover_claims.keccak.iter().all(|k| oracle.keccak_relation(k).is_ok());
    let sat = match verify(&w.public_inputs(), &proof, &mut Transcript::new(protocol)) {
        Ok(claims) => oracle.discharge_with(&claims, |_, _| Ok(())).is_ok(),
        Err(_) => false,
    };
    Verdict { sat, keccak }
}

/// The weakened descriptor of a rejected case: `cbor` without the constraints Lean lists as
/// failing, loaded under the pin Lean computed for the same removal (`WEAK_PIN`). If that pin
/// does not match, the removal also drops the descriptor's Keccak calls (`keccak_calls`, as
/// `keccak:NAME`), as Lean's `weakened` does when a dropped booleanity gate leaves a call's
/// bits ungated.
pub fn weakened(cbor: &[u8], fails: &[&str], keccak_calls: &[&str], weak_pin: &[u8; 32]) -> Result<PiopDescriptor, DescriptorError> {
    let load = |drop: &[String]| {
        let drop: Vec<&str> = drop.iter().map(String::as_str).collect();
        let bytes = dsig_piop::ir::canonical_dcbor_without(cbor, &drop).unwrap_or_else(|| panic!("cannot remove {drop:?}"));
        PiopDescriptor::from_canonical_dcbor(&bytes, weak_pin)
    };
    let mut drop: Vec<String> = fails.iter().map(|f| f.to_string()).collect();
    load(&drop).or_else(|_| {
        drop.extend(keccak_calls.iter().map(|k| ["keccak:", k].concat()));
        load(&drop)
    })
}

/// One parsed line of `kat/sat.txt`.
pub struct KatLine<'a> {
    pub descriptor: &'a str,
    pub case: &'a str,
    pub sat: bool,
    pub pin: &'a str,
    pub witness_hash: &'a str,
    pub fails: Vec<&'a str>,
    /// The pin of the descriptor without `fails` (`None` on accepted cases).
    pub weak_pin: Option<[u8; 32]>,
}

pub fn parse_kat(text: &str) -> Vec<KatLine<'_>> {
    text.lines()
        .filter(|l| !l.starts_with('#') && !l.is_empty())
        .map(|l| {
            let f: Vec<&str> = l.split(' ').collect();
            assert!(f.len() == 8 && f[0] == "sat", "bad KAT line: {l}");
            let sat = match f[3] {
                "1" => true,
                "0" => false,
                v => panic!("bad verdict {v}"),
            };
            let fails = if f[6] == "-" { Vec::new() } else { f[6].split(',').collect() };
            let weak_pin = if f[7] == "-" { None } else { Some(unhex32(f[7]).unwrap_or_else(|| panic!("bad WEAK_PIN in {l}"))) };
            KatLine { descriptor: f[1], case: f[2], sat, pin: f[4], witness_hash: f[5], fails, weak_pin }
        })
        .collect()
}

/// The KAT test of one entry against the lines of `kat` (a `kat/*.txt` file).
pub fn check_entry(name: &str, kat: &str) {
    let e = entry(name);
    let desc = (e.descriptor)();
    let kat = parse_kat(kat);
    let cases = (e.cases)();
    let ours: Vec<&KatLine> = kat.iter().filter(|l| l.descriptor == name).collect();
    assert_eq!(ours.len(), cases.len(), "{name}: {} KAT lines for {} cases", ours.len(), cases.len());
    let mut constraint_falsifiers = 0;
    for c in &cases {
        let line = ours.iter().find(|l| l.case == c.name).unwrap_or_else(|| panic!("{name}/{}: no KAT line", c.name));
        let id = [name, "/", c.name].concat();
        assert_eq!(line.pin, hex(desc.pin()), "{id}: Lean decoded different descriptor bytes");
        let text = c.cols.render();
        assert_eq!(line.witness_hash, hex(&turboshake32(text.as_bytes(), WITNESS_HASH_DOMAIN)), "{id}: regenerated witness differs from the one Lean checked");
        let v = interpret(&c.cols.witness());
        assert_eq!(v.sat, line.sat, "{id}: Rust interpreter says {}, Lean checkSatBool says {}", v.sat, line.sat);
        match c.breaks {
            Breaks::Nothing => {
                assert!(line.sat && line.fails.is_empty() && line.weak_pin.is_none(), "{id}: honest witness rejected by Lean ({:?})", line.fails);
                assert!(v.keccak, "{id}: honest witness fails the Keccak relation");
            }
            Breaks::Keccak(call) => {
                assert!(desc.keccak_gkr_calls().iter().any(|k| k.name() == call), "{id}: no Keccak call {call}");
                assert!(line.sat, "{id}: Lean rejects a witness whose only defect is the Keccak relation");
                assert!(!v.keccak, "{id}: the ideal Keccak relation accepts the mutated witness");
            }
            Breaks::Constraint(want) => {
                assert!(!line.sat, "{id}: Lean accepts the mutated witness");
                assert!(line.fails.contains(&want), "{id}: Lean does not list {want} among {:?}", line.fails);
                // A Keccak call needs its input and midpoint bits gated boolean; dropping such a
                // gate drops the call too (the Rust `sat` verdict does not read it anyway).
                let keccak: Vec<&str> = desc.keccak_gkr_calls().iter().map(|k| k.name()).collect();
                let weak_pin = line.weak_pin.unwrap_or_else(|| panic!("{id}: rejected case without WEAK_PIN"));
                let weak = weakened(e.cbor, &line.fails, &keccak, &weak_pin).unwrap_or_else(|err| panic!("{id}: weakened descriptor refused: {err:?}"));
                assert!(interpret(&c.cols.witness_for(&weak)).sat, "{id}: still rejected without {:?}: Lean missed a failing constraint", line.fails);
                constraint_falsifiers += 1;
            }
        }
    }
    assert!(cases.iter().any(|c| c.breaks == Breaks::Nothing), "{name}: no honest case");
    assert!(constraint_falsifiers >= 2, "{name}: {constraint_falsifiers} constraint-breaking cases, need 2");
}

