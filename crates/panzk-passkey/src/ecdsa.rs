//! The P-256 ECDSA coprocessor on the commitment spine, with the key and the digest committed.
//!
//! **Descriptor.** `Dsig.Emit.P256.p256EcdsaDescriptor`, pinned in `dsig-realcrypto`
//! ([`EcdsaCircuit`]): tables `ec` (512 rows, one affine addition each), `fin` (2 rows: the scalar
//! equations) and `key` (2 rows: the key on the curve, the abscissa canonical). Its soundness
//! theorem is `p256Ecdsa_sound` (`lean/Dsig/Emit/P256EcdsaSound.lean` in dsig-v2): a satisfying
//! assignment whose *public* columns hold the 13-bit limbs of `(qx, qy)` on every row of `ec` and
//! on row 0 of `key`, and of `e` on row 0 of `fin`, carries a signature that `ecdsaP256Verify`
//! accepts for `e` under `(qx, qy)`.
//!
//! **Deferred columns.** Every public column of the descriptor is deferred
//! ([`dsig_piop::prove_deferring`]), so none of them is a public input:
//!
//! ```text
//! ec.qx_l0 .. ec.qx_l19, ec.qy_l0 .. ec.qy_l19     rows 0 .. 512
//! fin.e_l0 .. fin.e_l19                            rows 0 .. 2
//! key.qx_l0 .. key.qx_l19, key.qy_l0 .. key.qy_l19 rows 0 .. 2
//! ```
//!
//! each 13 bit columns. These are exactly the rows [`EcdsaCircuit::public_inputs`] fills; the
//! tables have no other rows. [`EcdsaCo::wiring`] ties every one of these bits to one copy of the
//! number elsewhere in the table, so the theorem's hypotheses hold of committed values:
//!
//! * bit `b` of limb `l` is bit `13 l + b` of the number (limb `l` has weight `2^(13 l)`);
//! * for `13 l + b < 256` it equals the caller's position of that bit;
//! * for `13 l + b >= 256` (the top four bits of limb 19) it is the constant 0, so the number
//!   is below `2^256` as the theorem requires;
//! * every other row of those columns (none, for this descriptor) is the constant 0.
//!
//! The caller names the bits of the numbers; [`number_bits_of_be_bytes`] turns positions of a
//! big-endian byte string (a SHA-256 digest, a COSE coordinate) into them.
//!
//! **Widths** ([`width`]) only serve completeness: the descriptor constrains every range it
//! relies on, and every assignment the map can express is an assignment of the descriptor. Limbs
//! are 13 bits, scalar accumulators 52, the `G + Q` lookup multiplicity 9, bits and carries 1. The
//! two non-zero witnesses `nz`, `nn` of `key` (`sum_i (xc_i - m_i) wit_i = 1` over `F_p`) are field
//! elements, which need 61 bits in general and the adapter maps at most 60;
//! [`fit_inverses`] picks a solution whose entries all fit in 60 bits.
//!
//! **Not hiding.** The PIOP runs `prove_deferring`, which has no zero-knowledge mode on the spine
//! (`docs/SEMANTIC_ZKVM.md` §2.1, open, as for the SHA-256 coprocessor): the key and digest are
//! committed bits that no public input reveals, but this coprocessor's proof is not simulated.

use dsig_field::Fp;
use dsig_piop::{PublicInputs, Witness};
use dsig_realcrypto::p256_ecdsa::{N, PublicKey, U256, verify_prehash};
use dsig_realcrypto::p256_ecdsa_circuit::{Assignment, Big, Choices, EcdsaCircuit, L, Pt, W};
use dsig_spine::Layout;
use dsig_spine::piop::{PiopMap, PiopProver, PiopSpineError, PiopVerifier};
use dsig_spine::wiring::Wiring;

/// Bits of a number the wiring reads: `qx`, `qy` and `e` are all below `2^256`.
pub const NUMBER_BITS: usize = 256;

/// Widest entry the spine adapter maps ([`dsig_spine::piop::MAX_WIDTH`]).
const INVERSE_WIDTH: usize = dsig_spine::piop::MAX_WIDTH;

/// Which committed number a deferred column carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Number {
    Qx,
    Qy,
    E,
}

/// The deferred columns: `(table, column prefix, number, rows filled by the statement)`.
pub const DEFERRED: [(&str, &str, Number, usize); 5] = [
    ("ec", "qx", Number::Qx, 512),
    ("ec", "qy", Number::Qy, 512),
    ("fin", "e", Number::E, 2),
    ("key", "qx", Number::Qx, 2),
    ("key", "qy", Number::Qy, 2),
];

/// Variant A's deferred columns (`p256_ecdsa_a`): `ec` reads `Q` from row 0 of `key` by a pull,
/// so only `key` and `fin` take public columns, on their two rows.
pub const DEFERRED_A: [(&str, &str, Number, usize); 3] = [("fin", "e", Number::E, 2), ("key", "qx", Number::Qx, 2), ("key", "qy", Number::Qy, 2)];

/// Which pinned P-256 descriptor the coprocessor runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    /// `p256_ecdsa`: 13-bit limbs, `Q` public on every row of `ec`.
    Bits13,
    /// `p256_ecdsa_a` (`p256EcdsaA_sound`): byte limbs, `ec` range-checked by pulls into `rng`,
    /// products folded by the Solinas matrix, `Q` pulled from `key`.
    A,
}

impl Variant {
    pub fn circuit(self) -> &'static EcdsaCircuit {
        match self {
            Variant::Bits13 => EcdsaCircuit::get(),
            Variant::A => EcdsaCircuit::get_a(),
        }
    }

    pub fn deferred(self) -> &'static [(&'static str, &'static str, Number, usize)] {
        match self {
            Variant::Bits13 => &DEFERRED,
            Variant::A => &DEFERRED_A,
        }
    }

    /// Bits of an entry of a mapped column; 0 for a column this module does not know.
    pub fn width(self, table: &str, column: &str) -> usize {
        match self {
            Variant::Bits13 => width(table, column),
            Variant::A => width_a(table, column),
        }
    }
}

/// [`width`] for variant A: limbs are bytes (the non-zero witnesses `nz`, `nn` as in [`width`]);
/// bits and the carries of `fin` and `key` are bits, the carry digits of `ec` bytes; the scalar
/// accumulators are 32-bit; `gqm` counts 256 pulls; the range table's multiplicities and `km`
/// count at most 512.
pub fn width_a(table: &str, column: &str) -> usize {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    let lay = EcdsaCircuit::get_a().layout();
    if table == "rng" {
        return if column.starts_with("m_") { 10 } else { 0 };
    }
    if column == "km" {
        return 10;
    }
    if column == "gqm" {
        return 9;
    }
    if let Some((nm, i)) = column.rsplit_once("_l")
        && digits(i)
    {
        return match nm {
            "nz" | "nn" => INVERSE_WIDTH,
            _ => lay.w,
        };
    }
    if let Some((_, j)) = column.rsplit_once("_b")
        && digits(j)
    {
        return 1;
    }
    if let Some((head, j)) = column.rsplit_once('_')
        && digits(j)
        && let Some((_, k)) = head.rsplit_once("_c")
        && digits(k)
    {
        return if table == "ec" { lay.w } else { 1 };
    }
    for acc in ["uan", "ubn", "ua", "ub"] {
        if let Some(j) = column.strip_prefix(acc)
            && digits(j)
        {
            return lay.uw;
        }
    }
    match column {
        "fa" | "fb" | "fc" | "fd" | "fe" | "so" | "sg" | "sq" | "sgq" | "inf1" | "inf2" | "inf3" | "gqinf" => 1,
        _ => 0,
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EcdsaError {
    Map(PiopSpineError),
    /// The descriptor's tables are not the shape this module wires.
    Shape(String),
    /// FIPS 186-5 verification rejects the signature, or the key is not a point.
    Signature,
    /// The honest assignment does not satisfy the descriptor.
    NoAssignment,
    /// No solution of a non-zero witness fits 60 bits (row, witness).
    Inverse { row: usize, witness: &'static str },
}

impl From<PiopSpineError> for EcdsaError {
    fn from(e: PiopSpineError) -> Self {
        EcdsaError::Map(e)
    }
}

/// Bits of an entry of a mapped column of the descriptor, by name; 0 (which [`PiopMap::new`]
/// refuses) for a column this module does not know.
pub fn width(_table: &str, column: &str) -> usize {
    let digits = |s: &str| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit());
    if let Some((nm, i)) = column.rsplit_once("_l")
        && digits(i)
    {
        return match nm {
            "nz" | "nn" => INVERSE_WIDTH,
            _ => W,
        };
    }
    if let Some((_, j)) = column.rsplit_once("_b")
        && digits(j)
    {
        return 1;
    }
    // Carry bits `<slot>_c<k>_<j>`.
    if let Some((head, j)) = column.rsplit_once('_')
        && digits(j)
        && let Some((_, k)) = head.rsplit_once("_c")
        && digits(k)
    {
        return 1;
    }
    for acc in ["uan", "ubn", "ua", "ub"] {
        if let Some(j) = column.strip_prefix(acc)
            && digits(j)
        {
            return dsig_realcrypto::p256_ecdsa_circuit::UW;
        }
    }
    match column {
        "fa" | "fb" | "fc" | "fd" | "fe" | "so" | "sg" | "sq" | "sgq" | "inf1" | "inf2" | "inf3" | "gqinf" => 1,
        // How often the ladder pulls `G + Q` from row 0: once per scalar bit, 256.
        "gqm" => 9,
        _ => 0,
    }
}

/// Positions of the bits of a number from the positions of its big-endian bytes:
/// `byte_bits[k][j]` is the position of bit `j` (weight `2^j`) of byte `k`, byte 0 the most
/// significant. Bit `i` of the number is bit `i % 8` of byte `31 - i / 8`.
pub fn number_bits_of_be_bytes(byte_bits: &[[usize; 8]; 32]) -> [usize; NUMBER_BITS] {
    core::array::from_fn(|i| byte_bits[31 - i / 8][i % 8])
}

/// Limb `i` of `m` in base `2^w`.
fn limb(m: &Big, i: usize, w: usize) -> u64 {
    m.window(w * i, w)
}

/// Make the non-zero witnesses `nz`, `nn` of every row of `key` fit [`INVERSE_WIDTH`] bits,
/// keeping `sum_i (xc_i - m_i) wit_i = 1` (`m` = 0, `n`). A row whose witness already fits, or
/// whose sum is not 1 (a dishonest assignment), is left as it is. With two limbs `i != j` where
/// `xc` and `m` differ, `wit_j = t` and `wit_i = (1 - t d_j) / d_i` for the first `t` that
/// fits; each `t` fits with probability about one half.
pub fn fit_inverses(a: &mut Assignment) -> Result<(), EcdsaError> {
    fit_inverses_in(a, W, L)
}

/// [`fit_inverses`] for limbs of `w` bits, `l` of them.
pub fn fit_inverses_in(a: &mut Assignment, w: usize, l: usize) -> Result<(), EcdsaError> {
    let fits = |v: Fp| v.value() >> INVERSE_WIDTH == 0;
    for (witness, m) in [("nz", Big::zero()), ("nn", Big::from_u256(&N))] {
        for row in 0..a.key.rows() {
            let d: Vec<Fp> = (0..l).map(|i| a.key.get(&format!("xc_l{i}"), row) - Fp::new(limb(&m, i, w))).collect();
            let wit: Vec<Fp> = (0..l).map(|i| a.key.get(&format!("{witness}_l{i}"), row)).collect();
            let sum: Fp = d.iter().zip(&wit).map(|(d, w)| *d * *w).sum();
            if sum != Fp::ONE || wit.iter().all(|w| fits(*w)) {
                continue;
            }
            let nonzero: Vec<usize> = (0..l).filter(|&i| d[i] != Fp::ZERO).collect();
            let [i, j] = match nonzero[..] {
                [i, j, ..] => [i, j],
                _ => return Err(EcdsaError::Inverse { row, witness }),
            };
            let inv = d[i].inverse();
            let found = (1..=128u64).map(Fp::new).find_map(|t| {
                let wi = (Fp::ONE - t * d[j]) * inv;
                fits(wi).then_some((wi, t))
            });
            let (wi, wj) = found.ok_or(EcdsaError::Inverse { row, witness })?;
            for k in 0..l {
                let v = if k == i { wi } else if k == j { wj } else { Fp::ZERO };
                a.key.set(&format!("{witness}_l{k}"), row, v);
            }
        }
    }
    Ok(())
}

/// The honest assignment for a signature `(r, s)` on digest `e` under `(qx, qy)`, with its
/// non-zero witnesses fitted. Refused unless FIPS 186-5 verification accepts.
pub fn assign(qx: &U256, qy: &U256, e: &U256, r: &U256, s: &U256) -> Result<Assignment, EcdsaError> {
    assign_variant(Variant::Bits13, qx, qy, e, r, s)
}

/// [`assign`] for a variant.
pub fn assign_variant(v: Variant, qx: &U256, qy: &U256, e: &U256, r: &U256, s: &U256) -> Result<Assignment, EcdsaError> {
    let pk = PublicKey::from_affine(*qx, *qy).ok_or(EcdsaError::Signature)?;
    if !verify_prehash(&pk, &e.to_be_bytes(), &r.to_be_bytes(), &s.to_be_bytes()) {
        return Err(EcdsaError::Signature);
    }
    let c = v.circuit();
    let q = Pt::affine(*qx, *qy);
    let mut a = c.assign(&q, e, &Choices::honest(&q, e, r, s));
    if !a.closes {
        return Err(EcdsaError::NoAssignment);
    }
    fit_inverses_in(&mut a, c.layout().w, c.layout().l)?;
    if !c.violations(&a).is_empty() {
        return Err(EcdsaError::NoAssignment);
    }
    Ok(a)
}

/// The ECDSA descriptor as a coprocessor whose public columns are committed bits.
pub struct EcdsaCo {
    map: PiopMap,
    variant: Variant,
}

impl EcdsaCo {
    /// Segments are named `"{prefix}/ec"`, `"{prefix}/fin"`, `"{prefix}/key"` (and
    /// `"{prefix}/rng"` for variant A). The 13-bit variant.
    pub fn new(prefix: &str) -> Result<Self, EcdsaError> {
        Self::new_variant(prefix, Variant::Bits13)
    }

    pub fn new_variant(prefix: &str, variant: Variant) -> Result<Self, EcdsaError> {
        let desc = variant.circuit().descriptor();
        let (w, l) = (variant.circuit().layout().w, variant.circuit().layout().l);
        let _ = w;
        for &(table, _, _, rows) in variant.deferred() {
            let t = desc.table(table).map(|(_, t)| t).ok_or_else(|| EcdsaError::Shape(format!("no table {table}")))?;
            if t.rows() != rows {
                return Err(EcdsaError::Shape(format!("{table} has {} rows, the wiring is for {rows}", t.rows())));
            }
        }
        let names: Vec<(&str, String)> =
            variant.deferred().iter().flat_map(|&(t, c, _, _)| (0..l).map(move |l| (t, format!("{c}_l{l}")))).collect();
        let deferred: Vec<(&str, &str)> = names.iter().map(|(t, c)| (*t, c.as_str())).collect();
        let map = match variant {
            Variant::Bits13 => PiopMap::new(desc, prefix, &deferred, width)?,
            Variant::A => PiopMap::new(desc, prefix, &deferred, width_a)?,
        };
        // Every public column is deferred: the verifier's public inputs are empty.
        let public = desc.tables().iter().enumerate().flat_map(|(ti, t)| {
            t.columns().iter().enumerate().filter(|(_, c)| c.kind() == dsig_piop::ir::ColumnKind::Public).map(move |(ci, _)| (ti, ci))
        });
        if !public.eq(map.deferred().iter().copied()) {
            return Err(EcdsaError::Shape("a public column is not deferred".into()));
        }
        Ok(Self { map, variant })
    }

    pub fn variant(&self) -> Variant {
        self.variant
    }

    pub fn map(&self) -> &PiopMap {
        &self.map
    }

    /// `(name, vars)` of the three segments, for [`Layout::new`].
    pub fn segments(&self) -> Vec<(&str, usize)> {
        self.map.segments()
    }

    /// Write the mapped columns of `a` (including the deferred key and digest limbs) into
    /// `words`, the whole table.
    pub fn fill(&self, layout: &Layout, a: &Assignment, words: &mut [u64]) -> Result<(), EcdsaError> {
        Ok(self.map.fill(layout, &self.variant.circuit().witness(a), words)?)
    }

    /// The witness of `a` under the 13-bit variant, for [`EcdsaCo::prover`].
    pub fn witness(a: &Assignment) -> Witness<'static> {
        EcdsaCircuit::get().witness(a)
    }

    /// The witness of `a` under this coprocessor's variant.
    pub fn witness_of(&self, a: &Assignment) -> Witness<'static> {
        self.variant.circuit().witness(a)
    }

    pub fn prover<'a>(&'a self, witness: &'a Witness<'static>) -> PiopProver<'a, 'static> {
        PiopProver { map: &self.map, witness }
    }

    /// The verifier's public inputs: none, every public column is deferred (13-bit variant).
    pub fn public() -> PublicInputs<'static> {
        PublicInputs::new(EcdsaCircuit::get().descriptor())
    }

    /// The verifier's public inputs under this coprocessor's variant: none.
    pub fn public_of(&self) -> PublicInputs<'static> {
        PublicInputs::new(self.variant.circuit().descriptor())
    }

    pub fn verifier<'a>(&'a self, public: &'a PublicInputs<'static>) -> PiopVerifier<'a, 'static> {
        PiopVerifier { map: &self.map, public }
    }

    /// Table position of bit `bit` of limb `limb` of the deferred column `table.{column}` at `row`.
    pub fn position(&self, layout: &Layout, table: &str, column: &str, limb: usize, bit: usize, row: usize) -> Result<usize, EcdsaError> {
        Ok(self.map.position(layout, table, &format!("{column}_l{limb}"), bit, row)?)
    }

    /// Every table position of the deferred column `(table, column)` at `row`, as
    /// `(position, bit of the number)`, in limb-then-bit order: what [`EcdsaCo::wiring`] ties.
    pub fn deferred_bits(&self, layout: &Layout, table: &str, column: &str, row: usize) -> Result<Vec<(usize, usize)>, EcdsaError> {
        let lay = self.variant.circuit().layout();
        let (w, l_count) = (lay.w, lay.l);
        let mut out = Vec::with_capacity(w * l_count);
        for l in 0..l_count {
            for b in 0..w {
                out.push((self.position(layout, table, column, l, b, row)?, w * l + b));
            }
        }
        Ok(out)
    }

    /// Tie every deferred bit to the bits of `qx`, `qy` and `e` at the given positions (bit `i`
    /// of the number at index `i`), fix the bits at or above 256 to 0, and fix every row the
    /// statement does not fill to 0.
    pub fn wiring(
        &self,
        layout: &Layout,
        w: &mut Wiring,
        qx_bits: &[usize; NUMBER_BITS],
        qy_bits: &[usize; NUMBER_BITS],
        e_bits: &[usize; NUMBER_BITS],
    ) -> Result<(), EcdsaError> {
        let desc = self.variant.circuit().descriptor();
        for &(table, column, number, filled) in self.variant.deferred() {
            let src = match number {
                Number::Qx => qx_bits,
                Number::Qy => qy_bits,
                Number::E => e_bits,
            };
            let rows = desc.table(table).map(|(_, t)| t.rows()).ok_or_else(|| EcdsaError::Shape(format!("no table {table}")))?;
            for row in 0..rows {
                for (p, i) in self.deferred_bits(layout, table, column, row)? {
                    match src.get(i) {
                        Some(&q) if row < filled => w.equal(p, q),
                        _ => w.fix(p, false),
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn number_bits_reverse_the_bytes() {
        let byte_bits: [[usize; 8]; 32] = core::array::from_fn(|k| core::array::from_fn(|j| 8 * k + j));
        let bits = number_bits_of_be_bytes(&byte_bits);
        // The least significant bit of the number is bit 0 of the last byte.
        assert_eq!(bits[0], 8 * 31);
        assert_eq!(bits[7], 8 * 31 + 7);
        assert_eq!(bits[8], 8 * 30);
        assert_eq!(bits[255], 7);
        let x = U256::from_be_bytes(&core::array::from_fn(|k| (37 * k + 11) as u8));
        let bytes = x.to_be_bytes();
        for (i, &p) in bits.iter().enumerate() {
            assert_eq!(x.bit(i), (bytes[p / 8] >> (p % 8)) & 1 == 1, "bit {i}");
        }
    }

    #[test]
    fn widths_name_every_column() {
        let desc = EcdsaCircuit::get().descriptor();
        for t in desc.tables() {
            for c in t.columns().iter().filter(|c| c.kind() == dsig_piop::ir::ColumnKind::Committed) {
                assert_ne!(width(t.name(), c.name()), 0, "{}.{}", t.name(), c.name());
            }
        }
    }
}
