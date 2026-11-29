//! The pinned loader of Lean-emitted hypergraphs (`lean/Dsig/Hypergraph/Encode.lean`).
//!
//! A hypergraph file is RFC 8949 §4.2 canonical CBOR. [`load_pinned_bundle`] checks
//! `TurboSHAKE256(bytes, 0x21, 32)` against the expected pin before parsing a byte, requires the
//! bytes to be the canonical re-encoding of what they decode to, reads every field of
//! [`OpenHypergraph`] exactly as `Dsig.Hypergraph.encodeHg` writes it, and accepts the result only
//! if it passes [`OpenHypergraph::validate`] and is functional and acyclic
//! ([`OpenHypergraph::stratify_parallel_layers`]) with its edges listed in a topological order
//! (every source an input or a target of an earlier edge): exactly `Hg.wf` and `Hg.ordered` of the
//! Lean side, the hypotheses of `evalWires_holds`, `evalWires_unique` and `evalWires_complete`.

use dsig_field::Fp;
use dsig_field::dcbor::{self, Cbor};
use dsig_field::keccak::turboshake256;

use super::{HgError, Op, OpenHypergraph, Sort};

/// The test-circuit bundle (`Dsig.Hypergraph.hgBundle`, written by `lake exe dsig-emit`).
pub const TEST_CIRCUITS_CBOR: &[u8] = include_bytes!("../../descriptors/test_circuits.dsig.cbor");
/// `TurboSHAKE256(TEST_CIRCUITS_CBOR, 0x21, 32)`.
pub const TEST_CIRCUITS_PIN: &str = "8c255f07d948357fde21fb1904bd10ddfb59ce1a0c8cf61f76f07f3683103ae3";

const MAX_BYTES: usize = 1 << 24;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LoadError {
    /// The bytes do not hash to the expected pin, or the pin is not 64 hex digits.
    Pin,
    /// Not canonical dCBOR, or too large.
    Cbor,
    /// The CBOR value does not have the shape `encodeHg` writes.
    Shape,
    /// The hypergraph fails a structural, functionality or acyclicity check.
    Graph(HgError),
    /// No fixture of that name in the bundle.
    Name,
    /// Edge `edge` reads a wire that no input or earlier edge drives (`Hg.ordered` fails).
    Order { edge: usize },
}

fn parse_pin(hex: &str) -> Result<[u8; 32], LoadError> {
    if hex.len() != 64 || !hex.is_ascii() {
        return Err(LoadError::Pin);
    }
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| LoadError::Pin)?;
    }
    Ok(out)
}

/// Pin check, then canonical decode.
fn pinned_cbor(bytes: &[u8], pin_hex: &str) -> Result<Cbor, LoadError> {
    let want = parse_pin(pin_hex)?;
    let mut got = [0u8; 32];
    turboshake256(bytes, 0x21, &mut got);
    if got.iter().zip(&want).fold(0u8, |acc, (a, b)| acc | (a ^ b)) != 0 {
        return Err(LoadError::Pin);
    }
    if bytes.len() > MAX_BYTES {
        return Err(LoadError::Cbor);
    }
    let item = dcbor::decode(bytes).ok_or(LoadError::Cbor)?;
    if dcbor::encode_to_vec(&item) != bytes {
        return Err(LoadError::Cbor);
    }
    Ok(item)
}

fn uint(c: &Cbor) -> Result<u64, LoadError> {
    match c {
        Cbor::Uint(n) => Ok(*n),
        _ => Err(LoadError::Shape),
    }
}

fn u32_of(c: &Cbor) -> Result<u32, LoadError> {
    u32::try_from(uint(c)?).map_err(|_| LoadError::Shape)
}

fn fp_of(c: &Cbor) -> Result<Fp, LoadError> {
    Fp::from_canonical(uint(c)?).ok_or(LoadError::Shape)
}

fn array(c: &Cbor) -> Result<&[Cbor], LoadError> {
    match c {
        Cbor::Array(xs) => Ok(xs),
        _ => Err(LoadError::Shape),
    }
}

fn u32s(c: &Cbor) -> Result<Vec<u32>, LoadError> {
    array(c)?.iter().map(u32_of).collect()
}

/// `[tag, fields..]` as `Dsig.Hypergraph.encodeOp` writes it. Dimensions are `u32`, and the
/// port counts they imply must fit a `u32` too (the Lean `Hg.wf` bound), so that
/// [`Op::arity`] cannot overflow on a loaded op.
fn op_of(c: &Cbor) -> Result<Op, LoadError> {
    let xs = array(c)?;
    let (tag, rest) = xs.split_first().ok_or(LoadError::Shape)?;
    let fits = |n: u64| n < (1 << 32);
    let op = match (uint(tag)?, rest) {
        (0, [c]) => Op::Const(fp_of(c)?),
        (1, []) => Op::Add,
        (2, [c]) => Op::Scale(fp_of(c)?),
        (3, []) => Op::Mul,
        (4, [r, c, o]) => Op::MatVec { rows: u32_of(r)?, cols: u32_of(c)?, at: u32_of(o)? },
        (5, [r, c, t]) => Op::VarMatVec {
            rows: u32_of(r)?,
            cols: u32_of(c)?,
            transpose: match uint(t)? {
                0 => false,
                1 => true,
                _ => return Err(LoadError::Shape),
            },
        },
        (6, [r, c]) => Op::Outer { rows: u32_of(r)?, cols: u32_of(c)? },
        (7, [d, a]) => Op::RankOneUpdate { d: u32_of(d)?, alpha: fp_of(a)? },
        (8, [l, o]) => Op::Lookup { len: u32_of(l)?, at: u32_of(o)? },
        _ => return Err(LoadError::Shape),
    };
    let ok = match op {
        Op::MatVec { rows, cols, .. } => fits(rows as u64 * cols as u64),
        Op::VarMatVec { rows, cols, .. } | Op::Outer { rows, cols } => {
            fits(rows as u64 * cols as u64 + rows as u64 + cols as u64)
        }
        Op::RankOneUpdate { d, .. } => fits(d as u64 * d as u64 + 2 * d as u64),
        _ => true,
    };
    if ok { Ok(op) } else { Err(LoadError::Shape) }
}

const KEYS: [&str; 10] =
    ["ops", "wires", "inputs", "params", "outputs", "s_wires", "t_wires", "version", "s_offsets", "t_offsets"];

/// One `Dsig.Hypergraph.encodeHg` map.
fn hypergraph_of(c: &Cbor) -> Result<OpenHypergraph, LoadError> {
    let Cbor::Map(kvs) = c else { return Err(LoadError::Shape) };
    if kvs.len() != KEYS.len() || kvs.iter().zip(KEYS).any(|((k, _), want)| *k != Cbor::Text(want.as_bytes().to_vec())) {
        return Err(LoadError::Shape);
    }
    let v = |i: usize| &kvs[i].1;
    if uint(v(7))? != 1 {
        return Err(LoadError::Shape);
    }
    let wires = array(v(1))?
        .iter()
        .map(|s| match uint(s)? {
            0 => Ok(Sort::Field),
            1 => Ok(Sort::Index),
            _ => Err(LoadError::Shape),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let g = OpenHypergraph {
        wires,
        ops: array(v(0))?.iter().map(op_of).collect::<Result<_, _>>()?,
        s_offsets: u32s(v(8))?,
        s_wires: u32s(v(5))?,
        t_offsets: u32s(v(9))?,
        t_wires: u32s(v(6))?,
        inputs: u32s(v(2))?,
        outputs: u32s(v(4))?,
        params: array(v(3))?.iter().map(fp_of).collect::<Result<_, _>>()?,
    };
    if g.wires.len() > u32::MAX as usize || g.ops.len() > u32::MAX as usize {
        return Err(LoadError::Shape);
    }
    g.validate().map_err(LoadError::Graph)?;
    g.stratify_parallel_layers().map_err(LoadError::Graph)?;
    // `Hg.ordered`: the edge list itself is a topological order. (Single drivers and full
    // coverage are already checked by `producers` inside the layering.)
    let mut defined = vec![false; g.wires.len()];
    for w in &g.inputs {
        defined[*w as usize] = true;
    }
    for e in 0..g.ops.len() {
        if g.sources(e).iter().any(|w| !defined[*w as usize]) {
            return Err(LoadError::Order { edge: e });
        }
        for w in g.targets(e) {
            defined[*w as usize] = true;
        }
    }
    Ok(g)
}

/// Load a pinned bundle `[[name, hypergraph], ..]` (`Dsig.Hypergraph.encodeHgBundle`).
pub fn load_pinned_bundle(bytes: &[u8], pin_hex: &str) -> Result<Vec<(String, OpenHypergraph)>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?
        .iter()
        .map(|entry| match array(entry)? {
            [Cbor::Text(name), g] => {
                Ok((String::from_utf8(name.clone()).map_err(|_| LoadError::Shape)?, hypergraph_of(g)?))
            }
            _ => Err(LoadError::Shape),
        })
        .collect()
}

/// The pinned test bundle, loaded once.
pub fn test_circuits() -> &'static [(String, OpenHypergraph)] {
    static BUNDLE: std::sync::OnceLock<Vec<(String, OpenHypergraph)>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| load_pinned_bundle(TEST_CIRCUITS_CBOR, TEST_CIRCUITS_PIN).expect("the pinned test bundle loads"))
}

/// A named circuit of the pinned test bundle.
pub fn test_circuit(name: &str) -> Result<OpenHypergraph, LoadError> {
    test_circuits().iter().find(|(n, _)| n == name).map(|(_, g)| g.clone()).ok_or(LoadError::Name)
}
