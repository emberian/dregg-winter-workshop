//! The only constructor of the IR: pin check, deterministic CBOR (`dCBOR`) parse, schema validation.

use super::{
    Bus, BusKind, BusTerm, BeforeBound, Column, ColumnKind, EvalCheck, EvalPoly, EvalTerm, Expr, Fill,
    KECCAK_BITS_PER_INSTANCE, KeccakGkrCall, KeccakVariant, Node, PiopDescriptor, PolyGate, SecondPhase, Table,
};
use dsig_field::dcbor::{self, Cbor};
use dsig_field::Fp;
use dsig_field::keccak::turboshake256;

/// TurboSHAKE256 domain byte of a deterministic CBOR descriptor pin: `pin = TurboSHAKE256(bytes, 0x21, 32)`.
pub const DCBOR_PIN_DOMAIN: u8 = dsig_field::keccak::DOMAIN_DESCRIPTOR_DCBOR_PIN;

/// Maximum serialized `.dsig.cbor` descriptor byte length (`16 MiB`, the bound of the
/// open-hypergraph loader). It is checked before the pin, so it bounds the work spent on bytes that
/// are not yet authenticated; nothing is decoded before the pin matches. Pinned descriptors above
/// `1 MiB` exist (the P-256 ECDSA and ML-DSA-65 verification circuits, two dark-coord dispatch
/// circuits).
pub const MAX_BYTES: usize = 1 << 24;

const MAX_LOG_ROWS: usize = 24;
const MAX_TABLES: usize = 256;
const MAX_COLUMNS: usize = 4096;
const MAX_GATE_DEGREE: usize = 8;
const MAX_POW: u64 = 16;
/// Most entries of a bus tuple (Lean `maxTupleArity`). The tuple compression's error grows
/// linearly in the arity, negligible over `Ext5` at 128.
const MAX_ARITY: usize = 128;
const MAX_NAME: usize = 64;
const MAX_BUS_TERMS: usize = 64;
/// Most source terms of one LogUp pull (Lean `maxPullSources`): its source rows stay below
/// `4096 * 2^24 = 2^36 < p`, so a tuple's source count never wraps.
const MAX_PULL_SOURCES: usize = 4096;
const MAX_EVAL_TERMS: usize = 4096;
/// Most buses (Lean `maxBuses`): the term-folded fractional sum tells bus `b` apart by the entry
/// `b` of its leaves' tuples, which needs distinct bus indices in `Fp`.
const MAX_BUSES: usize = 1 << 20;
/// Largest degree of an eval check (`Dsig.Ir.evalDegreeMax`).
pub const MAX_EVAL_DEGREE: u64 = 1 << 24;

enum Value {
    Null,
    Int(u64),
    Str(String),
    Arr(Vec<Value>),
    Obj(Vec<(String, Value)>),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DescriptorError {
    /// More than [`MAX_BYTES`] bytes.
    TooLarge,
    /// `TurboSHAKE256(bytes, 0x21, 32)` differs from the pin; nothing else was read.
    PinMismatch,
    /// Malformed or non-canonical RFC 8949 §4.2 dCBOR bytes.
    NonCanonical,
    /// Well-formed dCBOR that is not a valid descriptor: `path: reason`.
    Schema(String),
}

type R<T> = Result<T, DescriptorError>;

fn digest_domain(bytes: &[u8], domain: u8) -> [u8; 32] {
    let mut d = [0u8; 32];
    turboshake256(bytes, domain, &mut d);
    d
}

#[cfg(test)]
fn digest(bytes: &[u8]) -> [u8; 32] {
    digest_domain(bytes, DCBOR_PIN_DOMAIN)
}

fn cbor_to_value(c: Cbor) -> Option<Value> {
    Some(match c {
        Cbor::Uint(n) => Value::Int(n),
        Cbor::Nint(_) => return None,
        Cbor::Bytes(b) if b.is_empty() => Value::Null,
        Cbor::Bytes(_) => return None,
        Cbor::Text(b) => Value::Str(String::from_utf8(b).ok()?),
        Cbor::Array(xs) => Value::Arr(xs.into_iter().map(cbor_to_value).collect::<Option<_>>()?),
        Cbor::Map(kvs) => {
            let mut fs: Vec<(String, Value)> = Vec::with_capacity(kvs.len());
            for (k, v) in kvs {
                let Cbor::Text(kb) = k else { return None };
                fs.push((String::from_utf8(kb).ok()?, cbor_to_value(v)?));
            }
            fs.sort_by(|a, b| a.0.cmp(&b.0));
            Value::Obj(fs)
        }
    })
}

impl PiopDescriptor {
    /// Load a RFC 8949 §4.2 Deterministic CBOR (`.dsig.cbor`) descriptor (backed by `Dcbor.lean` /
    /// `UnifiedSatAndDcbor.lean` bijection theorems): checks `TurboSHAKE256(bytes, 0x21, 32) == pin` first,
    /// verifies canonical dCBOR re-encoding, and validates the schema.
    pub fn from_canonical_dcbor(bytes: &[u8], pin: &[u8; 32]) -> Result<PiopDescriptor, DescriptorError> {
        if bytes.len() > MAX_BYTES {
            return Err(DescriptorError::TooLarge);
        }
        let d = digest_domain(bytes, DCBOR_PIN_DOMAIN);
        if d.iter().zip(pin).fold(0u8, |acc, (a, b)| acc | (a ^ b)) != 0 {
            return Err(DescriptorError::PinMismatch);
        }
        let cbor = dcbor::decode(bytes).ok_or(DescriptorError::NonCanonical)?;
        let mut again = Vec::with_capacity(bytes.len());
        dcbor::encode(&cbor, &mut again);
        if again != bytes {
            return Err(DescriptorError::NonCanonical);
        }
        let value = cbor_to_value(cbor).ok_or_else(|| DescriptorError::Schema("dcbor: invalid scalar".into()))?;
        build(&value, *pin)
    }
}

/// The canonical bytes of the descriptor `bytes` with the named constraints removed
/// (`gate:NAME`, `logup:NAME`, `linmem:NAME`, `before:NAME`, `keccak:NAME`, `eval:NAME`); `None` if `bytes`
/// is not a canonical descriptor map or a name does not match exactly one entry. This makes
/// bytes, not a descriptor: loading them takes [`PiopDescriptor::from_canonical_dcbor`] and a
/// pin. The satisfaction KAT (`dsig-satkat`) loads them under the pin Lean computed for the
/// same removal (`lean/SatCheck.lean`), so the weakened descriptor it runs is Lean's.
pub fn canonical_dcbor_without(bytes: &[u8], drop: &[&str]) -> Option<Vec<u8>> {
    let Cbor::Map(mut kvs) = dcbor::decode(bytes)? else { return None };
    for id in drop {
        let key: &[u8] = match id.split_once(':')? {
            ("gate", _) => b"poly_gates",
            ("logup", _) => b"logup_pulls",
            ("linmem", _) => b"linmem_buses",
            ("before", _) => b"before_bounds",
            ("keccak", _) => b"keccak_gkr_calls",
            ("eval", _) => b"eval_checks",
            _ => return None,
        };
        let name = id.split_once(':')?.1.as_bytes();
        let (_, Cbor::Array(items)) = kvs.iter_mut().find(|(k, _)| matches!(k, Cbor::Text(t) if t == key))? else {
            return None;
        };
        let named = |it: &Cbor| matches!(it, Cbor::Map(f) if f.iter().any(|(k, v)| matches!((k, v), (Cbor::Text(k), Cbor::Text(v)) if k == b"name" && v == name)));
        if items.iter().filter(|it| named(it)).count() != 1 {
            return None;
        }
        items.retain(|it| !named(it));
    }
    // An empty `eval_checks` array is not canonical (`Dsig.Ir.encodeDescriptor` omits the key).
    kvs.retain(|(k, v)| !(matches!(k, Cbor::Text(t) if t == b"eval_checks") && matches!(v, Cbor::Array(a) if a.is_empty())));
    let mut out = Vec::with_capacity(bytes.len());
    dcbor::encode(&Cbor::Map(kvs), &mut out);
    Some(out)
}

fn schema<T>(path: &str, msg: impl core::fmt::Display) -> R<T> {
    Err(DescriptorError::Schema(format!("{path}: {msg}")))
}

/// The values of an object with exactly the (sorted) keys `keys`.
fn fields<'v, const N: usize>(v: &'v Value, path: &str, keys: [&str; N]) -> R<[&'v Value; N]> {
    debug_assert!(keys.windows(2).all(|w| w[0] < w[1]));
    let Value::Obj(fs) = v else { return schema(path, "expected an object") };
    if fs.len() != N || fs.iter().zip(keys).any(|((k, _), e)| k != e) {
        return schema(path, format_args!("expected exactly the keys {keys:?}"));
    }
    Ok(core::array::from_fn(|i| &fs[i].1))
}

/// [`fields`] with optional keys: the values of an object whose keys are exactly `keys` and
/// some of `optional` (each list sorted), with `None` for each optional key that is absent.
fn fields_opt<'v, const N: usize, const M: usize>(
    v: &'v Value,
    path: &str,
    keys: [&str; N],
    optional: [&str; M],
) -> R<([&'v Value; N], [Option<&'v Value>; M])> {
    let Value::Obj(fs) = v else { return schema(path, "expected an object") };
    let opt = core::array::from_fn(|j| fs.iter().find(|(k, _)| k == optional[j]).map(|(_, x)| x));
    let mut want: Vec<&str> = keys.iter().copied().chain(optional.iter().copied().filter(|o| fs.iter().any(|(k, _)| k == o))).collect();
    want.sort_unstable();
    if fs.len() != want.len() || fs.iter().zip(&want).any(|((k, _), e)| k != e) {
        return schema(path, format_args!("expected exactly the keys {keys:?} and some of {optional:?}"));
    }
    let req = core::array::from_fn(|i| &fs.iter().find(|(k, _)| k == keys[i]).expect("checked above").1);
    Ok((req, opt))
}

fn array<'v>(v: &'v Value, path: &str) -> R<&'v [Value]> {
    match v {
        Value::Arr(items) => Ok(items),
        _ => schema(path, "expected an array"),
    }
}

fn int(v: &Value, path: &str) -> R<u64> {
    match v {
        Value::Int(n) => Ok(*n),
        _ => schema(path, "expected an integer"),
    }
}

fn string<'v>(v: &'v Value, path: &str) -> R<&'v str> {
    match v {
        Value::Str(s) => Ok(s),
        _ => schema(path, "expected a string"),
    }
}

fn ident(v: &Value, path: &str) -> R<String> {
    let s = string(v, path)?;
    let ok = !s.is_empty()
        && s.len() <= MAX_NAME
        && s.bytes().all(|c| c.is_ascii_lowercase() || c.is_ascii_digit() || c == b'_');
    if !ok {
        return schema(path, "names are 1..=64 bytes of [a-z0-9_]");
    }
    Ok(s.to_string())
}

fn field_elem(v: &Value, path: &str) -> R<Fp> {
    match Fp::from_canonical(int(v, path)?) {
        Some(x) => Ok(x),
        None => schema(path, "field element >= p"),
    }
}

fn unique<'a>(names: impl Iterator<Item = &'a str>, path: &str) -> R<()> {
    let mut seen: Vec<&str> = names.collect();
    seen.sort_unstable();
    match seen.windows(2).find(|w| w[0] == w[1]) {
        Some(w) => schema(path, format_args!("duplicate name {:?}", w[0])),
        None => Ok(()),
    }
}

fn build(v: &Value, pin: [u8; 32]) -> R<PiopDescriptor> {
    build_with(v, pin, true)
}

/// `unit_numerators = false` exists only so a unit test can exhibit the cancellation attack
/// the check prevents; every public path passes `true`.
fn build_with(v: &Value, pin: [u8; 32], unit_numerators: bool) -> R<PiopDescriptor> {
    // `eval_checks` and `second_phase` are present only when nonempty (`Dsig.Ir.encodeDescriptor`).
    let ([before, keccak, linmem, logup, gates, tables, version], [evals, second]) = fields_opt(
        v,
        "descriptor",
        ["before_bounds", "keccak_gkr_calls", "linmem_buses", "logup_pulls", "poly_gates", "tables", "version"],
        ["eval_checks", "second_phase"],
    )?;
    if let Some(evals) = evals {
        if array(evals, "eval_checks")?.is_empty() {
            return schema("eval_checks", "an empty list is encoded by omitting the key");
        }
    }
    if int(version, "version")? != 1 {
        return schema("version", "only version 1 is defined");
    }
    let tables = array(tables, "tables")?;
    if tables.is_empty() || tables.len() > MAX_TABLES {
        return schema("tables", format_args!("expected 1..={MAX_TABLES} tables"));
    }
    let tables = tables
        .iter()
        .enumerate()
        .map(|(i, t)| table(t, &format!("tables[{i}]")))
        .collect::<R<Vec<_>>>()?;
    unique(tables.iter().map(|t| t.name.as_str()), "tables")?;
    let mut d = PiopDescriptor {
        pin,
        tables,
        gates: Vec::new(),
        buses: Vec::new(),
        before: Vec::new(),
        keccak: Vec::new(),
        evals: Vec::new(),
        second: None,
    };

    for (i, g) in array(gates, "poly_gates")?.iter().enumerate() {
        let path = format!("poly_gates[{i}]");
        let [expr_v, name, tbl] = fields(g, &path, ["expr", "name", "table"])?;
        let name = ident(name, &format!("{path}.name"))?;
        let table = table_ref(&d, tbl, &format!("{path}.table"))?;
        let expr = Expr(expr(expr_v, &d.tables[table], &format!("{path}.expr"))?);
        let deg = expr.degree();
        if deg == 0 || deg > MAX_GATE_DEGREE {
            return schema(&path, format_args!("gate degree {deg} outside 1..={MAX_GATE_DEGREE}"));
        }
        d.gates.push(PolyGate { name, table, expr });
    }
    unique(d.gates.iter().map(|g| g.name.as_str()), "poly_gates")?;

    for (i, p) in array(logup, "logup_pulls")?.iter().enumerate() {
        let path = format!("logup_pulls[{i}]");
        // `extra_sources` is present only when non-empty (`Dsig.Ir.encodeExtraSources`).
        let has_extra = matches!(p, Value::Obj(fs) if fs.iter().any(|(k, _)| k == "extra_sources"));
        let ([mult, name, sel, src, src_tuple, tgt, tgt_tuple], extra) = if has_extra {
            let [extra, mult, name, sel, src, src_tuple, tgt, tgt_tuple] = fields(
                p,
                &path,
                ["extra_sources", "multiplicity", "name", "selector", "source", "source_tuple", "target", "target_tuple"],
            )?;
            ([mult, name, sel, src, src_tuple, tgt, tgt_tuple], array(extra, &format!("{path}.extra_sources"))?)
        } else {
            let fs = fields(
                p,
                &path,
                ["multiplicity", "name", "selector", "source", "source_tuple", "target", "target_tuple"],
            )?;
            (fs, &[][..])
        };
        if has_extra && extra.is_empty() {
            return schema(&format!("{path}.extra_sources"), "an empty list is encoded by omitting the key");
        }
        if extra.len() >= MAX_PULL_SOURCES {
            return schema(&format!("{path}.extra_sources"), format_args!("a pull has at most {MAX_PULL_SOURCES} source terms"));
        }
        let name = ident(name, &format!("{path}.name"))?;
        let src = table_ref(&d, src, &format!("{path}.source"))?;
        let tgt = table_ref(&d, tgt, &format!("{path}.target"))?;
        let selector = affine(sel, &d.tables[src], &format!("{path}.selector"))?;
        if unit_numerators {
            unit_numerator(&d, src, &selector, &format!("{path}.selector"))?;
        }
        let source = BusTerm {
            table: src,
            numerator: Expr(selector),
            tuple: tuple(src_tuple, &d.tables[src], &format!("{path}.source_tuple"))?,
        };
        let mut terms = vec![source];
        for (j, x) in extra.iter().enumerate() {
            let xp = format!("{path}.extra_sources[{j}]");
            let [sel, tbl, tup] = fields(x, &xp, ["selector", "table", "tuple"])?;
            let table = table_ref(&d, tbl, &format!("{xp}.table"))?;
            let selector = affine(sel, &d.tables[table], &format!("{xp}.selector"))?;
            if unit_numerators {
                unit_numerator(&d, table, &selector, &format!("{xp}.selector"))?;
            }
            terms.push(BusTerm { table, numerator: Expr(selector), tuple: tuple(tup, &d.tables[table], &format!("{xp}.tuple"))? });
        }
        let m = column_ref(&d.tables[tgt], mult, &format!("{path}.multiplicity"))?;
        terms.push(BusTerm {
            table: tgt,
            numerator: Expr(Node::Neg(Box::new(Node::Col(m)))),
            tuple: tuple(tgt_tuple, &d.tables[tgt], &format!("{path}.target_tuple"))?,
        });
        push_bus(&mut d, name, BusKind::Logup, terms, &path)?;
    }

    for (i, b) in array(linmem, "linmem_buses")?.iter().enumerate() {
        let path = format!("linmem_buses[{i}]");
        let [name, terms_v] = fields(b, &path, ["name", "terms"])?;
        let name = ident(name, &format!("{path}.name"))?;
        let mut terms = Vec::new();
        for (j, t) in array(terms_v, &format!("{path}.terms"))?.iter().enumerate() {
            let tp = format!("{path}.terms[{j}]");
            let [mult, op, tbl, tup] = fields(t, &tp, ["multiplicity", "op", "table", "tuple"])?;
            let table = table_ref(&d, tbl, &format!("{tp}.table"))?;
            let m = affine(mult, &d.tables[table], &format!("{tp}.multiplicity"))?;
            if unit_numerators {
                unit_numerator(&d, table, &m, &format!("{tp}.multiplicity"))?;
            }
            let numerator = match string(op, &format!("{tp}.op"))? {
                "push" => m,
                "pop" => Node::Neg(Box::new(m)),
                _ => return schema(&format!("{tp}.op"), "expected \"push\" or \"pop\""),
            };
            terms.push(BusTerm { table, numerator: Expr(numerator), tuple: tuple(tup, &d.tables[table], &format!("{tp}.tuple"))? });
        }
        push_bus(&mut d, name, BusKind::LinMem, terms, &path)?;
    }

    for (i, b) in array(before, "before_bounds")?.iter().enumerate() {
        let path = format!("before_bounds[{i}]");
        let [lower, mult, name, range, sel, tbl, upper] =
            fields(b, &path, ["lower", "multiplicity", "name", "range", "selector", "table", "upper"])?;
        let name = ident(name, &format!("{path}.name"))?;
        let table = table_ref(&d, tbl, &format!("{path}.table"))?;
        let t = &d.tables[table];
        let lower = affine(lower, t, &format!("{path}.lower"))?;
        let upper = affine(upper, t, &format!("{path}.upper"))?;
        let selector = affine(sel, t, &format!("{path}.selector"))?;
        if unit_numerators {
            unit_numerator(&d, table, &selector, &format!("{path}.selector"))?;
        }
        let (range_table, range_col) = column_pair(&d, range, &format!("{path}.range"))?;
        let rt = &d.tables[range_table];
        if !rt.columns[range_col].is_index() {
            return schema(&format!("{path}.range"), "range column must be a preprocessed index column");
        }
        let m = column_ref(rt, mult, &format!("{path}.multiplicity"))?;
        let gap = Node::Sub(Box::new(Node::Sub(Box::new(upper), Box::new(lower))), Box::new(Node::Const(Fp::ONE)));
        let terms = vec![
            BusTerm { table, numerator: Expr(selector), tuple: vec![Expr(gap)] },
            BusTerm {
                table: range_table,
                numerator: Expr(Node::Neg(Box::new(Node::Col(m)))),
                tuple: vec![Expr(Node::Col(range_col))],
            },
        ];
        let range_bits = rt.log_rows;
        push_bus(&mut d, name.clone(), BusKind::Before, terms, &path)?;
        d.before.push(BeforeBound { name, table, range_table, range_bits, bus: d.buses.len() - 1 });
    }
    unique(d.buses.iter().map(|b| b.name.as_str()), "buses")?;
    if d.buses.len() > MAX_BUSES {
        return schema("buses", format_args!("more than {MAX_BUSES} LogUp pulls, LinMem buses and Before bounds"));
    }

    for (i, k) in array(keccak, "keccak_gkr_calls")?.iter().enumerate() {
        let path = format!("keccak_gkr_calls[{i}]");
        let [input, mid, name, output, variant] = fields(k, &path, ["input", "midpoint", "name", "output", "variant"])?;
        let name = ident(name, &format!("{path}.name"))?;
        let variant = match string(variant, &format!("{path}.variant"))? {
            "turboshake12" => KeccakVariant::TurboShake12,
            "keccak24" => KeccakVariant::Keccak24,
            _ => return schema(&format!("{path}.variant"), "expected \"turboshake12\" or \"keccak24\""),
        };
        let input = bit_table(&d, input, &format!("{path}.input"))?;
        let output = bit_table(&d, output, &format!("{path}.output"))?;
        let midpoint = match mid {
            Value::Null => None,
            m => Some(bit_table(&d, m, &format!("{path}.midpoint"))?),
        };
        if variant == KeccakVariant::TurboShake12 && midpoint.is_some() {
            return schema(&format!("{path}.midpoint"), "a 12-round call has no midpoint");
        }
        for (side, (t, c)) in [("input", Some(input)), ("midpoint", midpoint)].into_iter().filter_map(|(s, x)| Some((s, x?))) {
            if !boolean(&d, t, c) {
                return schema(&format!("{path}.{side}"), "a Keccak input or midpoint column needs a booleanity gate c (c - 1) on its table");
            }
        }
        let log_rows = d.tables[input.0].log_rows;
        if [Some(output), midpoint].into_iter().flatten().any(|(t, _)| d.tables[t].log_rows != log_rows) {
            return schema(&path, "input, midpoint and output tables must have equal log_rows");
        }
        d.keccak.push(KeccakGkrCall { name, variant, input, midpoint, output, log_rows });
    }
    unique(d.keccak.iter().map(|k| k.name.as_str()), "keccak_gkr_calls")?;

    if let Some(evals) = evals {
        for (i, e) in array(evals, "eval_checks")?.iter().enumerate() {
            let path = format!("eval_checks[{i}]");
            let [name, terms_v] = fields(e, &path, ["name", "terms"])?;
            let name = ident(name, &format!("{path}.name"))?;
            let terms_v = array(terms_v, &format!("{path}.terms"))?;
            if terms_v.is_empty() || terms_v.len() > MAX_EVAL_TERMS {
                return schema(&format!("{path}.terms"), format_args!("expected 1..={MAX_EVAL_TERMS} terms"));
            }
            let mut terms = Vec::with_capacity(terms_v.len());
            let mut degree = 0u64;
            for (j, tm) in terms_v.iter().enumerate() {
                let tp = format!("{path}.terms[{j}]");
                let [coeff, factor, poly, shift] = fields(tm, &tp, ["coeff", "factor", "poly", "shift"])?;
                let coeff = field_elem(coeff, &format!("{tp}.coeff"))?;
                let shift = int(shift, &format!("{tp}.shift"))?;
                let (poly, dv) = eval_poly(&d, poly, &format!("{tp}.poly"), false)?;
                let (factor, df) = match factor {
                    Value::Null => (None, 0),
                    f => {
                        let (f, df) = eval_poly(&d, f, &format!("{tp}.factor"), true)?;
                        (Some(f), df)
                    }
                };
                let dt = shift.checked_add(df).and_then(|x| x.checked_add(dv)).filter(|&x| x <= MAX_EVAL_DEGREE);
                let Some(dt) = dt else { return schema(&tp, "degree above 2^24") };
                degree = degree.max(dt);
                terms.push(EvalTerm { coeff, shift, factor, poly });
            }
            d.evals.push(EvalCheck { name, terms, degree });
        }
        unique(d.evals.iter().map(|e| e.name.as_str()), "eval_checks")?;
    }
    if let Some(second) = second {
        second_phase(&mut d, second)?;
    }
    Ok(d)
}

/// The second phase (`Dsig.Ir.validateSecondPhase`): a named challenge and a nonempty, strictly
/// increasing list of committed or public columns, none of them a Keccak bit column.
fn second_phase(d: &mut PiopDescriptor, v: &Value) -> R<()> {
    let path = "second_phase";
    let [challenge, cols] = fields(v, path, ["challenge", "columns"])?;
    let challenge = ident(challenge, &format!("{path}.challenge"))?;
    let cols = array(cols, &format!("{path}.columns"))?;
    if cols.is_empty() {
        return schema(&format!("{path}.columns"), "an empty second phase is encoded by omitting the key");
    }
    let mut columns: Vec<(usize, usize)> = Vec::with_capacity(cols.len());
    for (i, c) in cols.iter().enumerate() {
        let cp = format!("{path}.columns[{i}]");
        let (t, col) = column_pair(d, c, &cp)?;
        if d.tables[t].columns[col].kind == ColumnKind::Preprocessed {
            return schema(&cp, "a second-phase column is committed or public");
        }
        if columns.last().is_some_and(|&last| last >= (t, col)) {
            return schema(&cp, "second-phase columns are listed once each, in table and column order");
        }
        let keccak_bit = d.keccak.iter().any(|k| [Some(k.input), k.midpoint, Some(k.output)].contains(&Some((t, col))));
        if keccak_bit {
            return schema(&cp, "a Keccak bit column cannot be a second-phase column");
        }
        columns.push((t, col));
    }
    for &(t, col) in &columns {
        d.tables[t].columns[col].second = true;
    }
    d.second = Some(SecondPhase { challenge, columns });
    Ok(())
}

/// An eval polynomial and the largest exponent its rows carry (`Dsig.Ir.validateEvalPoly`).
fn eval_poly(d: &PiopDescriptor, v: &Value, path: &str, factor: bool) -> R<(EvalPoly, u64)> {
    let [exponent, table_v, value, weight] = fields(v, path, ["exponent", "table", "value", "weight"])?;
    let table = table_ref(d, table_v, &format!("{path}.table"))?;
    let t = &d.tables[table];
    let weight = column_ref(t, weight, &format!("{path}.weight"))?;
    if preprocessed_max(t, weight).is_none() {
        return schema(&format!("{path}.weight"), "must be a preprocessed column");
    }
    let exponent = column_ref(t, exponent, &format!("{path}.exponent"))?;
    let Some(max_exp) = preprocessed_max(t, exponent) else {
        return schema(&format!("{path}.exponent"), "must be a preprocessed column");
    };
    let value = Expr(affine(value, t, &format!("{path}.value"))?);
    if factor && value.columns().iter().any(|&c| t.columns[c].kind == ColumnKind::Committed) {
        return schema(&format!("{path}.value"), "a factor reads only public and preprocessed columns");
    }
    Ok((EvalPoly { table, weight, exponent, value }, max_exp))
}

/// The largest value of a preprocessed column (`Dsig.Ir.preprocessedMax`).
fn preprocessed_max(t: &Table, c: usize) -> Option<u64> {
    match &t.columns[c].fill {
        Fill::Index => Some(t.rows() as u64 - 1),
        Fill::Values(vs) => Some(vs.iter().map(|x| x.value()).max().unwrap_or(0)),
        Fill::Witness => None,
    }
}

fn table(v: &Value, path: &str) -> R<Table> {
    let [cols, log_rows, name] = fields(v, path, ["columns", "log_rows", "name"])?;
    let name = ident(name, &format!("{path}.name"))?;
    let log_rows = int(log_rows, &format!("{path}.log_rows"))?;
    if !(1..=MAX_LOG_ROWS as u64).contains(&log_rows) {
        return schema(&format!("{path}.log_rows"), format_args!("expected 1..={MAX_LOG_ROWS}"));
    }
    let log_rows = log_rows as usize;
    let cols = array(cols, &format!("{path}.columns"))?;
    if cols.is_empty() || cols.len() > MAX_COLUMNS {
        return schema(&format!("{path}.columns"), format_args!("expected 1..={MAX_COLUMNS} columns"));
    }
    let mut columns = Vec::with_capacity(cols.len());
    for (j, c) in cols.iter().enumerate() {
        let cp = format!("{path}.columns[{j}]");
        let kind = match c {
            Value::Obj(fs) if !fs.is_empty() && fs[0].0 == "kind" => string(&fs[0].1, &format!("{cp}.kind"))?,
            _ => return schema(&cp, "expected an object with a \"kind\""),
        };
        let column = match kind {
            "committed" | "public" => {
                let [_, name] = fields(c, &cp, ["kind", "name"])?;
                let kind = if kind == "committed" { ColumnKind::Committed } else { ColumnKind::Public };
                Column { name: ident(name, &format!("{cp}.name"))?, kind, fill: Fill::Witness, second: false }
            }
            "preprocessed" => {
                let [_, name, values] = fields(c, &cp, ["kind", "name", "values"])?;
                let vp = format!("{cp}.values");
                let fill = match values {
                    Value::Str(s) if s == "index" => Fill::Index,
                    Value::Arr(items) if items.len() == 1 << log_rows => {
                        Fill::Values(items.iter().map(|x| field_elem(x, &vp)).collect::<R<_>>()?)
                    }
                    _ => return schema(&vp, "expected \"index\" or exactly 2^log_rows field elements"),
                };
                Column { name: ident(name, &format!("{cp}.name"))?, kind: ColumnKind::Preprocessed, fill, second: false }
            }
            _ => return schema(&format!("{cp}.kind"), "expected committed, public or preprocessed"),
        };
        columns.push(column);
    }
    unique(columns.iter().map(|c| c.name.as_str()), &format!("{path}.columns"))?;
    Ok(Table { name, log_rows, columns })
}

fn table_ref(d: &PiopDescriptor, v: &Value, path: &str) -> R<usize> {
    let name = string(v, path)?;
    match d.table(name) {
        Some((i, _)) => Ok(i),
        None => schema(path, format_args!("unknown table {name:?}")),
    }
}

fn column_ref(t: &Table, v: &Value, path: &str) -> R<usize> {
    let name = string(v, path)?;
    match t.column(name) {
        Some((i, _)) => Ok(i),
        None => schema(path, format_args!("table {:?} has no column {name:?}", t.name)),
    }
}

/// `{"column": c, "table": t}`.
fn column_pair(d: &PiopDescriptor, v: &Value, path: &str) -> R<(usize, usize)> {
    let [col, tbl] = fields(v, path, ["column", "table"])?;
    let t = table_ref(d, tbl, &format!("{path}.table"))?;
    Ok((t, column_ref(&d.tables[t], col, &format!("{path}.column"))?))
}

fn bit_table(d: &PiopDescriptor, v: &Value, path: &str) -> R<(usize, usize)> {
    let (t, c) = column_pair(d, v, path)?;
    if d.tables[t].columns[c].kind != ColumnKind::Committed {
        return schema(path, "a Keccak bit column must be committed");
    }
    if d.tables[t].rows() < KECCAK_BITS_PER_INSTANCE {
        return schema(path, "a Keccak bit table needs log_rows >= 11");
    }
    Ok((t, c))
}

fn push_bus(d: &mut PiopDescriptor, name: String, kind: BusKind, terms: Vec<BusTerm>, path: &str) -> R<()> {
    let Some(first) = terms.first() else { return schema(path, "a bus needs at least one term") };
    // A pull's terms are bounded by `MAX_PULL_SOURCES` when it is read; the others here.
    if kind != BusKind::Logup && terms.len() > MAX_BUS_TERMS {
        return schema(path, format_args!("a bus has at most {MAX_BUS_TERMS} terms"));
    }
    let arity = first.tuple.len();
    if terms.iter().any(|t| t.tuple.len() != arity) {
        return schema(path, "every term of a bus must have the same tuple arity");
    }
    d.buses.push(Bus { name, kind, terms });
    Ok(())
}

/// Whether column `c` of `table` is `{0, 1}`-valued on every row: a preprocessed column with
/// 0/1 values, or a committed or public column with a booleanity gate on its table.
fn boolean(d: &PiopDescriptor, table: usize, c: usize) -> bool {
    match &d.tables[table].columns[c].fill {
        Fill::Values(v) => v.iter().all(|x| x.value() <= 1),
        Fill::Index => false,
        Fill::Witness => d.gates.iter().any(|g| g.table == table && g.expr.0.booleanity_of() == Some(c)),
    }
}

/// Source-side numerators (LogUp and Before selectors, every LinMem multiplicity) must take
/// values in `{0, 1}`: the constants 0 and 1, or `c` or `1 - c` for a [`boolean`] column `c`.
/// Then each tuple's count on each side is an integer in `[0, rows]`, every bus has at most
/// `4097 * 2^24 < p` rows (a pull's 4096 source terms and its target; 64 terms elsewhere), so a count that vanishes mod `p` vanishes over the integers and no two
/// rows can cancel. Target-side LogUp multiplicities stay arbitrary: they only have to match.
fn unit_numerator(d: &PiopDescriptor, table: usize, n: &Node, path: &str) -> R<()> {
    let ok = match n {
        Node::Const(c) => *c == Fp::ZERO || *c == Fp::ONE,
        Node::Col(c) => boolean(d, table, *c),
        Node::Sub(a, b) => {
            matches!(**a, Node::Const(one) if one == Fp::ONE) && matches!(**b, Node::Col(c) if boolean(d, table, c))
        }
        _ => false,
    };
    if ok {
        Ok(())
    } else {
        schema(path, "a source-side numerator must be 0, 1, c or 1 - c for a column c with a booleanity gate c (c - 1) on its table (or 0/1 preprocessed values)")
    }
}

fn tuple(v: &Value, t: &Table, path: &str) -> R<Vec<Expr>> {
    let items = array(v, path)?;
    if items.is_empty() || items.len() > MAX_ARITY {
        return schema(path, format_args!("tuple arity must be 1..={MAX_ARITY}"));
    }
    items.iter().enumerate().map(|(k, e)| affine(e, t, &format!("{path}[{k}]")).map(Expr)).collect()
}

/// An expression of degree at most 1 (bus numerators and tuple entries).
fn affine(v: &Value, t: &Table, path: &str) -> R<Node> {
    let e = expr(v, t, path)?;
    if e.degree() > 1 {
        return schema(path, "bus numerators and tuple entries must have degree <= 1");
    }
    Ok(e)
}

fn expr(v: &Value, t: &Table, path: &str) -> R<Node> {
    let items = array(v, path)?;
    let Some((op, args)) = items.split_first() else { return schema(path, "empty expression") };
    let sub = |k: usize, e: &Value| expr(e, t, &format!("{path}[{}]", k + 1));
    Ok(match (string(op, path)?, args) {
        ("col", [name]) => Node::Col(column_ref(t, name, path)?),
        ("const", [c]) => Node::Const(field_elem(c, path)?),
        ("add", xs) if xs.len() >= 2 => Node::Add(xs.iter().enumerate().map(|(k, e)| sub(k, e)).collect::<R<_>>()?),
        ("mul", xs) if xs.len() >= 2 => Node::Mul(xs.iter().enumerate().map(|(k, e)| sub(k, e)).collect::<R<_>>()?),
        ("sub", [a, b]) => Node::Sub(Box::new(sub(0, a)?), Box::new(sub(1, b)?)),
        ("neg", [a]) => Node::Neg(Box::new(sub(0, a)?)),
        ("pow", [a, k]) => {
            let k = int(k, path)?;
            if !(2..=MAX_POW).contains(&k) {
                return schema(path, format_args!("pow exponent must be 2..={MAX_POW}"));
            }
            Node::Pow(Box::new(sub(0, a)?), k as u32)
        }
        (op, _) => return schema(path, format_args!("unknown operator or arity: {op:?}")),
    })
}

#[cfg(test)]
mod tests;
