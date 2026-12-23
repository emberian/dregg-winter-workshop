//! Pinned RFC 8949 §4.2 `.dsig.cbor` loader and 3-custodian collaborative prover/verifier
//! for the Lean-emitted batch-clearing `R1csTape` (`Dsig.DarkCoord.ClearingR1csEmit`).
//!
//! Verifies `TurboSHAKE256(bytes, 0x21, 32) == expected_pin` before parsing a single byte,
//! enforces canonical RFC 8949 §4.2 deterministic CBOR re-encoding, populates [`crate::proof::Tape`]
//! with zero Rust-authored quadratic rows, and executes 3-custodian collaborative witness completion
//! (`complete_mpc`), `Spartan + Libra + dsig-whir` proving (`< 500 KiB`), and public verification.

use crate::circuit::{Bits, Circuit, Clear, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::proof::{self, Lin, MulStep, QuadRow, Relation, SealSpec, Tape};
use crate::seal;
use crate::{Digest, Error, Proof};
use dsig_field::Fp;
use dsig_field::keccak::{hash_leaf, turboshake256};
use dsig_field::rng::XofRng;
use dsig_field::dcbor::{self, Cbor as CborItem};
use std::sync::OnceLock;

/// Canonical Lean-emitted `64`-tick, `8`-order batch-clearing R1CS tape (`lake exe dsig-emit`).
pub const CLEARING_R1CS_CBOR: &[u8] = include_bytes!("../descriptors/clearing_r1cs.dsig.cbor");
/// `TurboSHAKE256(CLEARING_R1CS_CBOR, 0x21, 32)` hex pin.
pub const CLEARING_R1CS_PIN: &str = "9c1e52d41f7f9d136731539e1c92c673873c729f9b158455a397ab75ef22b522";

const MAX_TAPE_BYTES: usize = 1 << 22;

/// Canonical decode with the workspace's single dCBOR codec (the one the Lean KAT vectors pin).
fn decode_canonical_cbor(bytes: &[u8]) -> Option<CborItem> {
    let item = dcbor::decode(bytes)?;
    let mut again = Vec::with_capacity(bytes.len());
    dcbor::encode(&item, &mut again);
    (again == bytes).then_some(item)
}

fn expect_map_keys<'a, const N: usize>(
    item: &'a CborItem,
    keys: [&str; N],
) -> Option<[&'a CborItem; N]> {
    let CborItem::Map(kvs) = item else { return None };
    if kvs.len() != N {
        return None;
    }
    for ((k, _), want) in kvs.iter().zip(keys) {
        let CborItem::Text(kb) = k else { return None };
        if kb.as_slice() != want.as_bytes() {
            return None;
        }
    }
    Some(core::array::from_fn(|i| &kvs[i].1))
}

fn parse_u64(item: &CborItem) -> Option<u64> {
    match item {
        CborItem::Uint(n) => Some(*n),
        _ => None,
    }
}

fn parse_lin(item: &CborItem, num_wires: usize) -> Option<Lin> {
    let [c0_v, terms_v] = expect_map_keys(item, ["c0", "terms"])?;
    let c0 = Fp::from_canonical(parse_u64(c0_v)?)?;
    let CborItem::Array(raw_terms) = terms_v else { return None };
    // The terms exactly as emitted (no merging, zero coefficients kept): `R1csPlace` reads a
    // template's forms term by term, so the composed tape is the Lean one only on the Lean forms.
    let mut terms = Vec::with_capacity(raw_terms.len());
    for entry in raw_terms {
        let CborItem::Array(pair) = entry else { return None };
        let [idx_v, coeff_v] = pair.as_slice() else { return None };
        let idx = usize::try_from(parse_u64(idx_v)?).ok()?;
        if idx >= num_wires {
            return None;
        }
        terms.push((idx as u32, Fp::from_canonical(parse_u64(coeff_v)?)?));
    }
    Some(Lin { c0, terms })
}

/// Validated, pin-authenticated batch-clearing R1CS tape loaded from `.dsig.cbor`.
pub struct LoadedClearingTape {
    pin: [u8; 32],
    num_ticks: usize,
    num_orders: usize,
    pub(crate) tape: Tape,
}

impl LoadedClearingTape {
    pub fn pin(&self) -> &[u8; 32] {
        &self.pin
    }

    pub fn num_ticks(&self) -> usize {
        self.num_ticks
    }

    pub fn num_orders(&self) -> usize {
        self.num_orders
    }

    pub fn num_wires(&self) -> usize {
        self.tape.num_wires
    }

    pub fn num_rows(&self) -> usize {
        self.tape.rows.len()
    }

    pub fn num_muls(&self) -> usize {
        self.tape.muls.len()
    }
}

/// Parse a 64-character lowercase/uppercase hex string into a 32-byte pin.
pub fn parse_pin_hex(hex: &str) -> Result<[u8; 32], Error> {
    if hex.len() != 64 {
        return Err(Error::Encoding);
    }
    let mut out = [0u8; 32];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[2 * i..2 * i + 2], 16).map_err(|_| Error::Encoding)?;
    }
    Ok(out)
}

fn check_pin(bytes: &[u8], expected_pin: &[u8; 32]) -> Result<(), Error> {
    if bytes.len() > MAX_TAPE_BYTES {
        return Err(Error::Encoding);
    }
    let mut actual_pin = [0u8; 32];
    turboshake256(bytes, 0x21, &mut actual_pin);
    if actual_pin.iter().zip(expected_pin).fold(0u8, |acc, (a, b)| acc | (a ^ b)) != 0 {
        return Err(Error::Certificate);
    }
    Ok(())
}

fn parse_seal(item: &CborItem, num_wires: usize) -> Option<SealSpec> {
    let [hdr_v, digest_v, body_v] = expect_map_keys(item, ["hdr", "digest", "body_bits"])?;
    let CborItem::Array(raw_hdr) = hdr_v else { return None };
    let CborItem::Array(raw_body) = body_v else { return None };
    let CborItem::Array(raw_digest) = digest_v else { return None };
    let hdr = raw_hdr.iter().map(|x| parse_lin(x, num_wires)).collect::<Option<Vec<_>>>()?;
    let body_bits = raw_body.iter().map(|x| parse_lin(x, num_wires)).collect::<Option<Vec<_>>>()?;
    let digest = raw_digest.iter().map(|x| parse_lin(x, num_wires)).collect::<Option<Vec<_>>>()?;
    Some(SealSpec { hdr, body_bits, digest })
}

/// Parse the `encodeR1csTape` map (`Dsig.DarkCoord.ClearingR1csEmit`) into a [`Tape`], with its
/// two shape fields `(num_ticks, num_orders)`. Every wire index is below `num_wires`, every base
/// wire has depth `0`, every multiplication target has its recorded depth `>= 1`.
fn parse_tape(item: &CborItem) -> Result<(Tape, usize, usize), Error> {
    let (muls_v, rows_v, seals_opt, ver_v, base_v, ticks_v, wires_v, orders_v, depth_v, want_ver) =
        if let Some([m, r, v, b, t, w, o, d]) = expect_map_keys(
            item,
            ["muls", "rows", "version", "base_ids", "num_ticks", "num_wires", "num_orders", "wire_depth"],
        ) {
            (m, r, None, v, b, t, w, o, d, 1u64)
        } else if let Some([m, r, s, v, b, t, w, o, d]) = expect_map_keys(
            item,
            ["muls", "rows", "seals", "version", "base_ids", "num_ticks", "num_wires", "num_orders", "wire_depth"],
        ) {
            (m, r, Some(s), v, b, t, w, o, d, 2u64)
        } else {
            return Err(Error::Encoding);
        };
    if parse_u64(ver_v) != Some(want_ver) {
        return Err(Error::Shape);
    }
    let num_ticks = usize::try_from(parse_u64(ticks_v).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
    let num_orders = usize::try_from(parse_u64(orders_v).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
    let num_wires = usize::try_from(parse_u64(wires_v).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
    if num_wires == 0 || num_wires > (1 << 24) {
        return Err(Error::Shape);
    }
    let CborItem::Array(raw_base) = base_v else { return Err(Error::Encoding) };
    let CborItem::Array(raw_depth) = depth_v else { return Err(Error::Encoding) };
    if raw_depth.len() != num_wires {
        return Err(Error::Shape);
    }
    let mut wire_depth = Vec::with_capacity(num_wires);
    for d in raw_depth {
        let dv = u16::try_from(parse_u64(d).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
        wire_depth.push(dv);
    }
    let mut base_ids = Vec::with_capacity(raw_base.len());
    for b in raw_base {
        let id = u32::try_from(parse_u64(b).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
        if id as usize >= num_wires || wire_depth[id as usize] != 0 {
            return Err(Error::Shape);
        }
        base_ids.push(id);
    }
    let CborItem::Array(raw_muls) = muls_v else { return Err(Error::Encoding) };
    let mut muls = Vec::with_capacity(raw_muls.len());
    for m in raw_muls {
        let [a_v, b_v, dst_v, dp_v] = expect_map_keys(m, ["a", "b", "dst", "depth"]).ok_or(Error::Encoding)?;
        let dst = u32::try_from(parse_u64(dst_v).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
        let depth = u16::try_from(parse_u64(dp_v).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
        if dst as usize >= num_wires || depth == 0 || wire_depth[dst as usize] != depth {
            return Err(Error::Shape);
        }
        let a = parse_lin(a_v, num_wires).ok_or(Error::Encoding)?;
        let b = parse_lin(b_v, num_wires).ok_or(Error::Encoding)?;
        muls.push(MulStep { dst, a, b, depth });
    }
    let CborItem::Array(raw_rows) = rows_v else { return Err(Error::Encoding) };
    let mut rows = Vec::with_capacity(raw_rows.len());
    for r in raw_rows {
        let [a_v, b_v, c_v] = expect_map_keys(r, ["a", "b", "c"]).ok_or(Error::Encoding)?;
        let a = parse_lin(a_v, num_wires).ok_or(Error::Encoding)?;
        let b = parse_lin(b_v, num_wires).ok_or(Error::Encoding)?;
        let c = parse_lin(c_v, num_wires).ok_or(Error::Encoding)?;
        rows.push(QuadRow { a, b, c });
    }
    let mut seals = Vec::new();
    if let Some(seals_v) = seals_opt {
        let CborItem::Array(raw_seals) = seals_v else { return Err(Error::Encoding) };
        if raw_seals.is_empty() {
            return Err(Error::Shape);
        }
        seals.reserve(raw_seals.len());
        for s in raw_seals {
            seals.push(parse_seal(s, num_wires).ok_or(Error::Encoding)?);
        }
    }
    let tape = Tape { base_ids, num_wires, wire_depth, muls, rows, seals, invalid: false };
    Ok((tape, num_ticks, num_orders))
}

/// Verify `TurboSHAKE256(bytes, 0x21, 32) == expected_pin`, check RFC 8949 §4.2 canonical dCBOR
/// re-encoding, and materialize the proved [`LoadedClearingTape`].
pub fn load_pinned_clearing_tape(
    bytes: &[u8],
    expected_pin: &[u8; 32],
) -> Result<LoadedClearingTape, Error> {
    check_pin(bytes, expected_pin)?;
    let root = decode_canonical_cbor(bytes).ok_or(Error::Encoding)?;
    let (tape, num_ticks, num_orders) = parse_tape(&root)?;
    if num_ticks == 0 || num_ticks > 65536 || num_orders == 0 || tape.base_ids.len() != 34 + 100 * num_orders {
        return Err(Error::Shape);
    }
    Ok(LoadedClearingTape { pin: *expected_pin, num_ticks, num_orders, tape })
}

/// A pin-authenticated Lean-emitted `R1csCircuit` (`Dsig.DarkCoord.R1csCircuit`): a named template
/// whose first `num_params` wires are parameters, fixed to the statement's values by
/// [`LoadedCircuit::instantiate`].
pub(crate) struct LoadedCircuit {
    pub(crate) tape: Tape,
    pub(crate) num_params: usize,
    pub(crate) shape: [usize; 2],
}

/// Verify the pin, decode canonically, and check that the circuit has the expected name and that
/// its parameters are its first base wires and no multiplication step writes one.
pub(crate) fn load_pinned_circuit(
    bytes: &[u8],
    expected_pin: &[u8; 32],
    expected_name: &str,
) -> Result<LoadedCircuit, Error> {
    check_pin(bytes, expected_pin)?;
    let root = decode_canonical_cbor(bytes).ok_or(Error::Encoding)?;
    let [name_v, tape_v, params_v, ver_v] =
        expect_map_keys(&root, ["name", "tape", "params", "version"]).ok_or(Error::Encoding)?;
    if parse_u64(ver_v) != Some(3) {
        return Err(Error::Shape);
    }
    let CborItem::Text(name) = name_v else { return Err(Error::Encoding) };
    if name.as_slice() != expected_name.as_bytes() {
        return Err(Error::Shape);
    }
    let (tape, num_ticks, num_orders) = parse_tape(tape_v)?;
    let num_params = usize::try_from(parse_u64(params_v).ok_or(Error::Encoding)?).map_err(|_| Error::Shape)?;
    if tape.base_ids.len() < num_params
        || tape.base_ids[..num_params].iter().enumerate().any(|(i, &id)| id as usize != i)
        || tape.muls.iter().any(|m| (m.dst as usize) < num_params)
    {
        return Err(Error::Shape);
    }
    Ok(LoadedCircuit { tape, num_params, shape: [num_ticks, num_orders] })
}

/// `R1csSubst.substLin (paramMap vals)`: parameter terms fold into the constant, the other wires
/// move down by the number of parameters, in order.
fn inst_lin(l: &Lin, vals: &[Fp]) -> Lin {
    let k = vals.len() as u32;
    let mut c0 = l.c0;
    let mut terms = Vec::with_capacity(l.terms.len());
    for &(i, c) in &l.terms {
        if i < k {
            c0 += c * vals[i as usize];
        } else {
            terms.push((i - k, c));
        }
    }
    Lin { c0, terms }
}

impl LoadedCircuit {
    /// `R1csSubst.instTape vals`: the template with its parameters fixed to `vals`. A vector of
    /// the wrong length gives an invalid tape. (`load_pinned_circuit` checked that the parameters
    /// are the first base wires and that no multiplication writes one, so every `dst >= k`.)
    pub(crate) fn instantiate(&self, vals: &[Fp], t: &mut Tape) {
        let k = vals.len();
        if k != self.num_params {
            t.invalid = true;
            return;
        }
        t.base_ids = self.tape.base_ids.iter().filter(|&&i| i as usize >= k).map(|&i| i - k as u32).collect();
        t.num_wires = self.tape.num_wires - k;
        t.wire_depth = self.tape.wire_depth[k..].to_vec();
        t.muls = self
            .tape
            .muls
            .iter()
            .map(|m| MulStep { dst: m.dst - k as u32, a: inst_lin(&m.a, vals), b: inst_lin(&m.b, vals), depth: m.depth })
            .collect();
        t.rows = self
            .tape
            .rows
            .iter()
            .map(|r| QuadRow { a: inst_lin(&r.a, vals), b: inst_lin(&r.b, vals), c: inst_lin(&r.c, vals) })
            .collect();
        t.seals = self
            .tape
            .seals
            .iter()
            .map(|s| SealSpec {
                hdr: s.hdr.iter().map(|l| inst_lin(l, vals)).collect(),
                body_bits: s.body_bits.iter().map(|l| inst_lin(l, vals)).collect(),
                digest: s.digest.iter().map(|l| inst_lin(l, vals)).collect(),
            })
            .collect();
        t.invalid = self.tape.invalid;
    }
}

/// Every Lean-emitted `R1csCircuit` (`Dsig.DarkCoord.CircuitsEmit.darkCircuits`,
/// `lake exe dsig-emit`): file stem, name, shape, bytes and `TurboSHAKE256(bytes, 0x21, 32)` pin.
pub(crate) const CIRCUITS: &[(&str, &str, usize, &[u8], &str)] = &[(
    "dispatch_balance_2",
    "dark-dispatch/balance/v1",
    2,
    include_bytes!("../descriptors/dispatch_balance_2.dsig.cbor"),
    "ebbbf0d7186af2307035a273e141ddd6a9c4ff6d897845c7d7bfd01b0566fcb1",
), (
    "dispatch_local",
    "dark-dispatch/local/v1",
    1,
    include_bytes!("../descriptors/dispatch_local.dsig.cbor"),
    "09599fab33726f9d558e80ab546dd3e8d567cf190f564645df925bd4f234da60",
), (
    "fba_head",
    "dark-fba/head/v1",
    1,
    include_bytes!("../descriptors/fba_head.dsig.cbor"),
    "0deff5c3abc1ba7a512228d9b9fa2f2df2b61715113bc5593a5875ea01e9ddca",
), (
    "fba_order",
    "dark-fba/order/v1",
    1,
    include_bytes!("../descriptors/fba_order.dsig.cbor"),
    "0bc8336be95671c4570d44f7a6ea8a74130d2ac8dd1a7e13e9e877b3dc6b1dec",
), (
    "fba_tail",
    "dark-fba/tail/v1",
    1,
    include_bytes!("../descriptors/fba_tail.dsig.cbor"),
    "e8cd1ced4a3adeb0c262d7700f62f962e958a5682fcd55457d1750dc72d0181d",
)];

/// The pinned circuit `name` at `shape` (its second shape field); `None` if that shape is not
/// emitted or its bytes do not load.
pub(crate) fn pinned_circuit(name: &str, shape: usize) -> Option<&'static LoadedCircuit> {
    static LOADED: OnceLock<Vec<Option<LoadedCircuit>>> = OnceLock::new();
    let loaded = LOADED.get_or_init(|| {
        CIRCUITS
            .iter()
            .map(|(_, name, shape, bytes, pin)| {
                let c = load_pinned_circuit(bytes, &parse_pin_hex(pin).ok()?, name).ok()?;
                (c.shape[1] == *shape).then_some(c)
            })
            .collect()
    });
    let i = CIRCUITS.iter().position(|(_, n, k, _, _)| *n == name && *k == shape)?;
    loaded[i].as_ref()
}

/// A relation whose constraints are a pinned Lean circuit. It supplies the statement, the values
/// of the circuit's parameters, and the base witness in the circuit's allocation order (after the
/// parameters); the rows come only from the pinned bytes.
pub(crate) trait PinnedWitness {
    /// The circuit's name in the emitted bytes.
    const NAME: &'static str;
    /// The circuit's shape (second shape field), e.g. the number of providers.
    fn shape(&self) -> usize;
    fn statement(&self) -> Digest;
    fn width(&self) -> usize;
    /// Parameter values in the circuit's parameter order; `None` if the statement is malformed.
    fn param_values(&self) -> Option<Vec<Fp>>;
    /// The values of the base wires after the parameters, as words.
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error>;
}

/// [`Relation`] of a [`PinnedWitness`].
pub(crate) struct Pinned<'a, W>(pub &'a W);

impl<W: PinnedWitness> Relation for Pinned<'_, W> {
    /// The relation's statement, bound to the pin of the circuit it is proved against.
    fn statement(&self) -> Digest {
        let pin = CIRCUITS
            .iter()
            .find(|(_, n, k, _, _)| *n == W::NAME && *k == self.0.shape())
            .map_or("", |(_, _, _, _, pin)| pin);
        let mut data = b"dark-coord/pinned-circuit/v1".to_vec();
        data.extend_from_slice(&self.0.statement());
        data.extend_from_slice(pin.as_bytes());
        hash_leaf(&data)
    }
    fn width(&self) -> usize {
        self.0.width()
    }
    /// The pinned template with its parameters fixed to the statement's values.
    fn build_tape(&self, t: &mut Tape) {
        match (pinned_circuit(W::NAME, self.0.shape()), self.0.param_values()) {
            (Some(c), Some(v)) => c.instantiate(&v, t),
            // No emitted circuit for this shape, or a malformed statement: nothing verifies.
            _ => t.invalid = true,
        }
    }
    fn fill_clear(&self, input: &[u64]) -> Result<Vec<Fp>, Error> {
        if input.len() != self.0.width() {
            return Err(Error::Shape);
        }
        Ok(self.0.base(&mut Clear, input)?.into_iter().map(Fp::new).collect())
    }
    fn fill_mpc(&self, c: &mut impl Physical, input: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
        if input.len() != self.0.width() {
            return Err(Error::Shape);
        }
        let words = self.0.base(c, input)?;
        seal::to_fp_vec(c, &words)
    }
}

/// The pin of the pinned circuit `name` at `shape`, or `""`.
pub(crate) fn circuit_pin(name: &str, shape: usize) -> &'static str {
    CIRCUITS.iter().find(|(_, n, k, _, _)| *n == name && *k == shape).map_or("", |(_, _, _, _, pin)| pin)
}

/// `R1csPlace`: templates placed through affine images of their wires. Every operation on forms
/// is the Lean one term for term (`R1csBuilder.insertTerm` merges into the first entry of a
/// wire and keeps zero coefficients), so the composed tape is the Lean `assemble` of the same
/// placements (`fba` known answers in `dark_fba::tests`).
mod place {
    use super::*;

    fn insert_term(ts: &mut Vec<(u32, Fp)>, i: u32, c: Fp) {
        match ts.iter_mut().find(|t| t.0 == i) {
            Some(t) => t.1 += c,
            None => ts.push((i, c)),
        }
    }
    /// `linAdd`.
    fn add_into(acc: &mut Lin, y: &Lin) {
        acc.c0 += y.c0;
        for &(i, c) in &y.terms {
            insert_term(&mut acc.terms, i, c);
        }
    }
    /// `linScale` (zero coefficients kept).
    fn scale(k: Fp, x: &Lin) -> Lin {
        Lin { c0: k * x.c0, terms: x.terms.iter().map(|&(i, c)| (i, k * c)).collect() }
    }
    /// `linSub`.
    fn sub(x: &Lin, y: &Lin) -> Lin {
        let mut out = x.clone();
        add_into(&mut out, &scale(-Fp::ONE, y));
        out
    }
    /// `substLinL`, in time linear in its terms: `pos[j]` is one more than the position of target
    /// wire `j` in the form being built (the entry `insertTerm` would merge into), and is cleared
    /// before returning.
    struct Subst {
        pos: Vec<u32>,
    }
    impl Subst {
        fn run(&mut self, img: &[Lin], l: &Lin) -> Lin {
            let len = l.terms.iter().map(|&(i, _)| img.get(i as usize).map_or(0, |f| f.terms.len())).sum();
            let mut acc = Lin { c0: l.c0, terms: Vec::with_capacity(len) };
            for &(i, c) in &l.terms {
                let Some(f) = img.get(i as usize) else { continue };
                acc.c0 += c * f.c0;
                for &(j, d) in &f.terms {
                    let j_us = j as usize;
                    if j_us >= self.pos.len() {
                        self.pos.resize(j_us + 1, 0);
                    }
                    match self.pos[j_us] {
                        0 => {
                            acc.terms.push((j, c * d));
                            self.pos[j_us] = acc.terms.len() as u32;
                        }
                        k => acc.terms[k as usize - 1].1 += c * d,
                    }
                }
            }
            for &(j, _) in &acc.terms {
                self.pos[j as usize] = 0;
            }
            acc.terms.shrink_to_fit();
            acc
        }
    }
    fn is_zero_form(l: &Lin) -> bool {
        l.c0 == Fp::ZERO && l.terms.iter().all(|t| t.1 == Fp::ZERO)
    }
    /// `isTaut`.
    fn is_taut(r: &QuadRow) -> bool {
        (r.a.terms.is_empty() && is_zero_form(&sub(&scale(r.a.c0, &r.b), &r.c)))
            || (r.b.terms.is_empty() && is_zero_form(&sub(&scale(r.b.c0, &r.a), &r.c)))
    }

    /// `Placed`: rows, seals, and steps in target wires, fresh base wires, and the image of every
    /// template wire.
    pub(crate) struct Placed {
        pub img: Vec<Lin>,
        pub rows: Vec<QuadRow>,
        pub seals: Vec<SealSpec>,
        pub muls: Vec<MulStep>,
        pub base_ids: Vec<u32>,
        pub next: u32,
    }

    /// `R1csPlace.place t ⟨params, inputs, start⟩`.
    pub(crate) fn place(t: &Tape, params: &[Fp], inputs: &[Lin], start: u32) -> Placed {
        let mut mul_at = vec![None; t.num_wires];
        for (k, m) in t.muls.iter().enumerate().rev() {
            if let Some(slot) = mul_at.get_mut(m.dst as usize) {
                *slot = Some(k);
            }
        }
        let (np, ni) = (params.len(), inputs.len());
        let mut sb = Subst { pos: Vec::new() };
        let mut img: Vec<Lin> = Vec::with_capacity(t.num_wires.max(np + ni));
        let mut fresh: Vec<Option<u32>> = Vec::with_capacity(t.num_wires.max(np + ni));
        let mut next = start;
        let mut kept: Vec<Option<(Lin, Lin)>> = vec![None; t.muls.len()];
        // Every parameter and input has an image even past the template's wires (as in Lean).
        for j in 0..t.num_wires.max(np + ni) {
            let inlined = if j < np {
                Some(Lin::constant(params[j]))
            } else if j < np + ni {
                Some(inputs[j - np].clone())
            } else {
                mul_at.get(j).copied().flatten().and_then(|k| {
                    let m = &t.muls[k];
                    let (a, b) = (sb.run(&img, &m.a), sb.run(&img, &m.b));
                    if a.terms.is_empty() {
                        Some(scale(a.c0, &b))
                    } else if b.terms.is_empty() {
                        Some(scale(b.c0, &a))
                    } else {
                        // A step reading only earlier wires has these forms in the target too.
                        let earlier = |l: &Lin| l.terms.iter().all(|&(i, _)| (i as usize) < j);
                        if earlier(&m.a) && earlier(&m.b) {
                            kept[k] = Some((a, b));
                        }
                        None
                    }
                })
            };
            match inlined {
                Some(l) => {
                    img.push(l);
                    fresh.push(None);
                }
                None => {
                    img.push(Lin { c0: Fp::ZERO, terms: vec![(next, Fp::ONE)] });
                    fresh.push(Some(next));
                    next += 1;
                }
            }
        }
        let fresh_of = |i: u32| fresh.get(i as usize).copied().flatten();
        let rows = t
            .rows
            .iter()
            .map(|r| QuadRow { a: sb.run(&img, &r.a), b: sb.run(&img, &r.b), c: sb.run(&img, &r.c) })
            .filter(|r| !is_taut(r))
            .collect();
        let seals = t
            .seals
            .iter()
            .map(|s| SealSpec {
                hdr: s.hdr.iter().map(|l| sb.run(&img, l)).collect(),
                body_bits: s.body_bits.iter().map(|l| sb.run(&img, l)).collect(),
                digest: s.digest.iter().map(|l| sb.run(&img, l)).collect(),
            })
            .collect();
        let muls = t
            .muls
            .iter()
            .zip(kept)
            .filter_map(|(m, ab)| {
                let j = fresh_of(m.dst)?;
                let (a, b) = ab.unwrap_or_else(|| (sb.run(&img, &m.a), sb.run(&img, &m.b)));
                Some(MulStep { dst: j, a, b, depth: 0 })
            })
            .collect();
        let base_ids = t.base_ids.iter().filter_map(|&i| fresh_of(i)).collect();
        Placed { img, rows, seals, muls, base_ids, next }
    }

    /// `outForms`: the images of the last `k` base wires.
    pub(crate) fn out_forms(t: &Tape, p: &Placed, k: usize) -> Vec<Lin> {
        t.base_ids[t.base_ids.len() - k..].iter().map(|&i| p.img[i as usize].clone()).collect()
    }

    /// `R1csPlace.assemble` (with `depthPass`).
    pub(crate) fn assemble(parts: Vec<Placed>, num_wires: u32) -> Tape {
        let num_wires = num_wires as usize;
        let mut depth = vec![0u16; num_wires];
        let mut t = Tape::new();
        for p in parts {
            t.base_ids.extend(p.base_ids);
            t.rows.extend(p.rows);
            t.seals.extend(p.seals);
            for mut m in p.muls {
                let dl = |l: &Lin| l.terms.iter().map(|&(i, _)| depth.get(i as usize).copied().unwrap_or(0)).max().unwrap_or(0);
                m.depth = dl(&m.a).max(dl(&m.b)) + 1;
                if let Some(d) = depth.get_mut(m.dst as usize) {
                    *d = m.depth;
                }
                t.muls.push(m);
            }
        }
        t.num_wires = num_wires;
        t.wire_depth = depth;
        t
    }
}
pub(crate) use place::{assemble, out_forms, place};

#[cfg(test)]
fn enc_lin(l: &crate::proof::Lin) -> dsig_field::dcbor::Cbor {
    use dsig_field::dcbor::Cbor as C;
    let terms = l.terms.iter().map(|&(i, c)| C::Array(vec![C::Uint(u64::from(i)), C::Uint(c.value())])).collect();
    C::Map(vec![(C::Text(b"c0".to_vec()), C::Uint(l.c0.value())), (C::Text(b"terms".to_vec()), C::Array(terms))])
}
/// `Dsig.DarkCoord.encodeR1csTape`, for comparing a Rust-built tape with a Lean pin.
#[cfg(test)]
pub(crate) fn tape_pin(t: &crate::proof::Tape, num_ticks: usize, num_orders: usize) -> [u8; 32] {
    use dsig_field::dcbor::Cbor as C;
    let txt = |s: &str| C::Text(s.as_bytes().to_vec());
    let nats = |xs: Vec<u64>| C::Array(xs.into_iter().map(C::Uint).collect());
    let muls = t.muls.iter().map(|m| C::Map(vec![(txt("a"), enc_lin(&m.a)), (txt("b"), enc_lin(&m.b)),
        (txt("dst"), C::Uint(u64::from(m.dst))), (txt("depth"), C::Uint(u64::from(m.depth)))])).collect();
    let rows = t.rows.iter().map(|r| C::Map(vec![(txt("a"), enc_lin(&r.a)), (txt("b"), enc_lin(&r.b)),
        (txt("c"), enc_lin(&r.c))])).collect();
    let root = if t.seals.is_empty() {
        C::Map(vec![
            (txt("muls"), C::Array(muls)),
            (txt("rows"), C::Array(rows)),
            (txt("version"), C::Uint(1)),
            (txt("base_ids"), nats(t.base_ids.iter().map(|&i| u64::from(i)).collect())),
            (txt("num_ticks"), C::Uint(num_ticks as u64)),
            (txt("num_wires"), C::Uint(t.num_wires as u64)),
            (txt("num_orders"), C::Uint(num_orders as u64)),
            (txt("wire_depth"), nats(t.wire_depth.iter().map(|&d| u64::from(d)).collect())),
        ])
    } else {
        let seals = t
            .seals
            .iter()
            .map(|s| {
                C::Map(vec![
                    (txt("hdr"), C::Array(s.hdr.iter().map(enc_lin).collect())),
                    (txt("digest"), C::Array(s.digest.iter().map(enc_lin).collect())),
                    (txt("body_bits"), C::Array(s.body_bits.iter().map(enc_lin).collect())),
                ])
            })
            .collect();
        C::Map(vec![
            (txt("muls"), C::Array(muls)),
            (txt("rows"), C::Array(rows)),
            (txt("seals"), C::Array(seals)),
            (txt("version"), C::Uint(2)),
            (txt("base_ids"), nats(t.base_ids.iter().map(|&i| u64::from(i)).collect())),
            (txt("num_ticks"), C::Uint(num_ticks as u64)),
            (txt("num_wires"), C::Uint(t.num_wires as u64)),
            (txt("num_orders"), C::Uint(num_orders as u64)),
            (txt("wire_depth"), nats(t.wire_depth.iter().map(|&d| u64::from(d)).collect())),
        ])
    };
    let mut bytes = Vec::new();
    dsig_field::dcbor::encode(&root, &mut bytes);
    let mut pin = [0u8; 32];
    dsig_field::keccak::turboshake256(&bytes, 0x21, &mut pin);
    pin
}

/// The pinned Lean templates of the batch (`Dsig.DarkCoord.Fba`): `(name, number of parameters,
/// number of interface inputs, number of outputs)`. The parameters are a template's first wires,
/// the inputs the next ones, the outputs its last base wires.
const HEAD: (&str, usize, usize, usize) = ("dark-fba/head/v1", 0, 0, 1);
const ORDER: (&str, usize, usize, usize) = ("dark-fba/order/v1", 62, 10, 9);
const TAIL: (&str, usize, usize, usize) = ("dark-fba/tail/v1", 2, 10, 0);


/// The order parameter vectors and volume are a statement `FbaBatchSound.batchR_sound` is
/// proved for (`FbaStmt.Canon`, with `OrderStmt.params`): fewer than `2^18` orders (no 34-bit
/// running sum wraps), a 34-bit volume, and per order 62 parameters (`8` `u32` header limbs,
/// `13` digest limbs, `39` note bits, note top `< 2^25`, and shared public tick `< 2^7`).
pub(crate) fn batch_stmt_wf<V: AsRef<[Fp]>>(orders: &[V], volume: u64) -> bool {
    let tick = orders.first().and_then(|v| v.as_ref().get(ORDER.1 - 1)).copied();
    orders.len() < 1 << 18
        && volume < 1 << 34
        && orders.iter().all(|v| {
            let v = v.as_ref();
            v.len() == ORDER.1
                && v[0..8].iter().all(|h| h.value() < 1 << 32)
                && v[8..20].iter().all(|d| d.value() < 1 << 32)
                && v[20].value() < 1 << 16
                && v[21..60].iter().all(|b| b.value() <= 1)
                && v[60].value() < 1 << 25
                && v[61].value() < 1 << 7
                && Some(v[61]) == tick
        })
}

/// `Fba.batchTape`: the head, one order template per entry of `orders` (parameter vectors), and
/// the tail, placed by `R1csPlace`. `None` if a template is not pinned or the statement is not
/// one the batch soundness theorem covers ([`batch_stmt_wf`]).
pub(crate) fn batch_tape(orders: &[Vec<Fp>], volume: u64) -> Option<Tape> {
    let load = |(name, params, inputs, outputs): (&str, usize, usize, usize)| {
        let c = pinned_circuit(name, 1)?;
        let n = c.tape.base_ids.len();
        (c.num_params == params && n >= params + inputs + outputs
            && c.tape.base_ids[params..params + inputs].iter().enumerate().all(|(k, &i)| i as usize == params + k))
            .then_some(&c.tape)
    };
    let (head, order, tail_t) = (load(HEAD)?, load(ORDER)?, load(TAIL)?);
    if !batch_stmt_wf(orders, volume) {
        return None;
    }
    let mut parts = Vec::with_capacity(orders.len() + 2);
    let mut h = place(head, &[], &[], 0);
    let d = out_forms(head, &h, HEAD.3).remove(0);
    h.img = Vec::new();
    let mut next = h.next;
    parts.push(h);
    let mut prev = vec![Lin::zero(); ORDER.3];
    for v in orders {
        let mut inputs = vec![d.clone()];
        inputs.append(&mut prev);
        let mut p = place(order, v, &inputs, next);
        prev = out_forms(order, &p, ORDER.3);
        next = p.next;
        p.img = Vec::new();
        parts.push(p);
    }
    let mut inputs = vec![d];
    inputs.append(&mut prev);
    // `FbaStmt.tailParams`: the volume and the indicator `volume > 0`, derived here from it.
    let t = place(tail_t, &[Fp::new(volume), Fp::new(u64::from(volume > 0))], &inputs, next);
    let next = t.next;
    parts.push(t);
    Some(assemble(parts, next))
}

/// A batch relation whose constraints are the pinned batch templates placed for its statement.
/// It supplies the statement, the parameter vectors (one per order) and the volume, and the base
/// witness in the placed templates' allocation order; the rows come only from the pinned bytes.
pub(crate) trait PinnedBatch {
    fn statement(&self) -> Digest;
    fn width(&self) -> usize;
    /// `None` if the statement is malformed.
    fn params(&self) -> Option<(Vec<Vec<Fp>>, u64)>;
    fn base<C: Circuit>(&self, c: &mut C, x: &[C::W]) -> Result<Vec<C::W>, Error>;
}

/// [`Relation`] of a [`PinnedBatch`].
pub(crate) struct PinnedFba<'a, W>(pub &'a W);

impl<W: PinnedBatch> Relation for PinnedFba<'_, W> {
    /// The statement, bound to the pins of the three templates it is proved against.
    fn statement(&self) -> Digest {
        let mut data = b"dark-coord/pinned-batch/v1".to_vec();
        data.extend_from_slice(&self.0.statement());
        for (name, ..) in [HEAD, ORDER, TAIL] {
            data.extend_from_slice(circuit_pin(name, 1).as_bytes());
        }
        hash_leaf(&data)
    }
    fn width(&self) -> usize {
        self.0.width()
    }
    /// The pinned templates placed for this statement; a malformed statement verifies nothing.
    fn build_tape(&self, t: &mut Tape) {
        match self.0.params().and_then(|(orders, volume)| batch_tape(&orders, volume)) {
            Some(b) => *t = b,
            None => t.invalid = true,
        }
    }
    fn fill_clear(&self, input: &[u64]) -> Result<Vec<Fp>, Error> {
        if input.len() != self.0.width() {
            return Err(Error::Shape);
        }
        Ok(self.0.base(&mut Clear, input)?.into_iter().map(Fp::new).collect())
    }
    fn fill_mpc(&self, c: &mut impl Physical, input: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
        if input.len() != self.0.width() {
            return Err(Error::Shape);
        }
        let words = self.0.base(c, input)?;
        seal::to_fp_vec(c, &words)
    }
}

/// The pin of [`batch_tape`] (for the Lean known answers).
#[cfg(test)]
pub(crate) fn batch_tape_pin(orders: &[Vec<Fp>], volume: u64) -> Option<[u8; 32]> {
    batch_tape(orders, volume).map(|t| tape_pin(&t, 0, orders.len() + 2))
}

/// Plaintext order record for batch clearing (`0 <= fill <= qty < 65536`, `tick < num_ticks`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClearingOrderPlain {
    pub buy: bool,
    pub tick: u16,
    pub qty: u16,
    pub fill: u16,
}

/// Replicated 3-custodian XOR-shared order record (`[buy, tick, qty, fill]`).
#[derive(Clone, Copy)]
pub struct ClearingOrderShared {
    words: [Shares<u64>; 4],
}

/// Secret-share a [`ClearingOrderPlain`] across the 3 custodians.
pub fn share_clearing_order(order: ClearingOrderPlain, rng: &mut XofRng) -> ClearingOrderShared {
    ClearingOrderShared {
        words: [
            share_word(u64::from(order.buy), rng),
            share_word(u64::from(order.tick), rng),
            share_word(u64::from(order.qty), rng),
            share_word(u64::from(order.fill), rng),
        ],
    }
}

impl ClearingOrderShared {
    /// Extract the pair of shares `(own, next)` held by custodian `role_index` (`0..3`).
    pub fn custodian_view(&self, role_index: usize) -> [[u64; 2]; 4] {
        let j = (role_index + 1) % 3;
        self.words.map(|s| [s.0[role_index], s.0[j]])
    }

    /// Reconstruct a local `Role` witness view from custodian `role_index`'s two shares.
    pub fn from_custodian_view(role_index: usize, pairs: [[u64; 2]; 4]) -> Self {
        let j = (role_index + 1) % 3;
        Self {
            words: pairs.map(|[own, adj]| {
                let mut s = [0u64; 3];
                s[role_index] = own;
                s[j] = adj;
                Shares(s)
            }),
        }
    }
}

fn synthesize_clearing_base<C: Circuit>(
    c: &mut C,
    num_ticks: usize,
    clear_tick: u16,
    clear_volume: u64,
    input: &[C::W],
) -> Vec<C::W> {
    let num_orders = input.len() / 4;
    let mut out = Vec::with_capacity(34 + 100 * num_orders);
    let p_tick = u64::from(clear_tick);
    let p_rem = (num_ticks - 1) as u64 - p_tick;
    out.push(C::W::public(p_tick));
    out.push(C::W::public(clear_volume));
    for b in 0..16 {
        out.push(C::W::public((p_tick >> b) & 1));
    }
    for b in 0..16 {
        out.push(C::W::public((p_rem >> b) & 1));
    }
    let pub_p = C::W::public(p_tick);
    let max_tick = C::W::public((num_ticks - 1) as u64);
    let one = C::W::public(1);
    let zero = C::W::default();
    for ord in input.chunks_exact(4) {
        let (buy_w, tick_w, qty_w, fill_w) = (ord[0].mask(1), ord[1], ord[2], ord[3]);
        let lt_w = c.lt(tick_w, pub_p).mask(1);
        let gt_w = c.lt(pub_p, tick_w).mask(1);
        let eq_w = lt_w.xor(gt_w).xor(one).mask(1);
        let below = c.sub(pub_p, tick_w);
        let gap_lt = c.sub(below, one);
        let above = c.sub(tick_w, pub_p);
        let gap_gt = c.sub(above, one);
        let gap_sel = c.select(lt_w, gap_lt, zero);
        let gap_w = c.select(gt_w, gap_gt, gap_sel);
        let tick_rem_w = c.sub(max_tick, tick_w);
        let slack_w = c.sub(qty_w, fill_w);
        out.extend_from_slice(&[buy_w, lt_w, eq_w, gt_w]);
        for word in [tick_w, tick_rem_w, qty_w, fill_w, slack_w, gap_w] {
            for b in 0..16 {
                out.push(word.shr(b).mask(1));
            }
        }
    }
    out
}

struct ProvedClearingRelation<'a> {
    loaded: &'a LoadedClearingTape,
    epoch: [u64; 2],
    clear_tick: u16,
    clear_volume: u64,
}

impl Relation for ProvedClearingRelation<'_> {
    fn statement(&self) -> Digest {
        let mut data = b"dark-coord/lean-clearing-r1cs/v1".to_vec();
        data.extend_from_slice(&self.loaded.pin);
        for e in self.epoch {
            data.extend_from_slice(&e.to_le_bytes());
        }
        data.extend_from_slice(&(self.loaded.num_ticks as u64).to_le_bytes());
        data.extend_from_slice(&(self.loaded.num_orders as u64).to_le_bytes());
        data.extend_from_slice(&self.clear_tick.to_le_bytes());
        data.extend_from_slice(&self.clear_volume.to_le_bytes());
        hash_leaf(&data)
    }

    fn width(&self) -> usize {
        4 * self.loaded.num_orders
    }

    fn build_tape(&self, t: &mut Tape) {
        t.base_ids = self.loaded.tape.base_ids.clone();
        t.num_wires = self.loaded.tape.num_wires;
        t.wire_depth = self.loaded.tape.wire_depth.clone();
        t.muls = self.loaded.tape.muls.clone();
        t.rows = self.loaded.tape.rows.clone();
        t.seals = self.loaded.tape.seals.clone();
        t.invalid = self.loaded.tape.invalid;
    }

    fn fill_clear(&self, input: &[u64]) -> Result<Vec<Fp>, Error> {
        if input.len() != self.width() || usize::from(self.clear_tick) >= self.loaded.num_ticks {
            return Err(Error::Shape);
        }
        let words = synthesize_clearing_base(
            &mut Clear,
            self.loaded.num_ticks,
            self.clear_tick,
            self.clear_volume,
            input,
        );
        Ok(words.into_iter().map(Fp::new).collect())
    }

    fn fill_mpc(
        &self,
        c: &mut impl Physical,
        input: &[Shares<u64>],
    ) -> Result<Vec<Shares<Fp>>, Error> {
        if input.len() != self.width() || usize::from(self.clear_tick) >= self.loaded.num_ticks {
            return Err(Error::Shape);
        }
        let words = synthesize_clearing_base(
            c,
            self.loaded.num_ticks,
            self.clear_tick,
            self.clear_volume,
            input,
        );
        seal::to_fp_vec(c, &words)
    }

    fn public_wire_claims(&self) -> Vec<(u32, Fp)> {
        vec![
            (0, Fp::new(u64::from(self.clear_tick))),
            (1, Fp::new(self.clear_volume)),
        ]
    }
}

fn flatten_shared_orders(orders: &[ClearingOrderShared]) -> Vec<Shares<u64>> {
    let mut flat = Vec::with_capacity(4 * orders.len());
    for o in orders {
        flat.extend_from_slice(&o.words);
    }
    flat
}

/// Prove a batch clearing against a `0x21`-pinned Lean `R1csTape` via 3-custodian collaborative
/// MPC (`complete_mpc` + `Spartan` + `Libra` + `dsig-whir`).
pub fn prove_clearing_mpc(
    loaded: &LoadedClearingTape,
    epoch: [u64; 2],
    clear_tick: u16,
    clear_volume: u64,
    orders: &[ClearingOrderShared],
    rng: &mut XofRng,
) -> Result<Proof, Error> {
    if orders.len() != loaded.num_orders || usize::from(clear_tick) >= loaded.num_ticks {
        return Err(Error::Shape);
    }
    let rel = ProvedClearingRelation {
        loaded,
        epoch,
        clear_tick,
        clear_volume,
    };
    proof::prove(&rel, &flatten_shared_orders(orders), rng)
}

/// Independent custodian socket-role entry point (`Role<L>`) for the pinned Lean `R1csTape`.
pub fn prove_clearing_role<L: Channels>(
    loaded: &LoadedClearingTape,
    epoch: [u64; 2],
    clear_tick: u16,
    clear_volume: u64,
    orders: &[ClearingOrderShared],
    role: &mut Role<L>,
) -> Result<Proof, Error> {
    if orders.len() != loaded.num_orders || usize::from(clear_tick) >= loaded.num_ticks {
        return Err(Error::Shape);
    }
    let rel = ProvedClearingRelation {
        loaded,
        epoch,
        clear_tick,
        clear_volume,
    };
    proof::prove_role(&rel, &flatten_shared_orders(orders), role)
}

/// Publicly verify a collaborative clearing proof against the caller-supplied `0x21`-pinned
/// Lean `R1csTape` and public `(epoch, clear_tick, clear_volume)`.
pub fn verify_clearing_proof(
    loaded: &LoadedClearingTape,
    expected_epoch: [u64; 2],
    clear_tick: u16,
    clear_volume: u64,
    proof: &Proof,
) -> Result<(), Error> {
    if usize::from(clear_tick) >= loaded.num_ticks {
        return Err(Error::Shape);
    }
    let rel = ProvedClearingRelation {
        loaded,
        epoch: expected_epoch,
        clear_tick,
        clear_volume,
    };
    proof::verify(&rel, proof)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pinned_lean_clearing_tape_3custodian_mpc_prove_verify_and_forgery_rejection() {
        let pin = parse_pin_hex(CLEARING_R1CS_PIN).expect("valid hex pin");
        // 1. Tampered pin or non-canonical trailing byte rejected before/during decode:
        let mut bad_pin = pin;
        bad_pin[0] ^= 0x80;
        assert_eq!(
            load_pinned_clearing_tape(CLEARING_R1CS_CBOR, &bad_pin).err(),
            Some(Error::Certificate)
        );

        let loaded = load_pinned_clearing_tape(CLEARING_R1CS_CBOR, &pin).expect("Lean R1csTape loads");
        assert_eq!((loaded.num_ticks(), loaded.num_orders()), (64, 8));
        assert_eq!(loaded.num_wires(), 34 + 104 * 8);
        assert_eq!(loaded.num_muls(), 4 * 8);

        // 2. Honest crossed 8-order book cleared at `p* = 12, volume = 15`:
        //    Demand(12) = 7 + 10 = 17 and Supply(12) = 6 + 9 = 15. The marginal seller at 12 is
        //    filled 9/9, the marginal buyer 8/10, so buy fill = 7 + 8 = sell fill = 6 + 9 = 15.
        let plain_orders = [
            ClearingOrderPlain { buy: true, tick: 20, qty: 7, fill: 7 },
            ClearingOrderPlain { buy: true, tick: 12, qty: 10, fill: 8 },
            ClearingOrderPlain { buy: true, tick: 5, qty: 9, fill: 0 },
            ClearingOrderPlain { buy: true, tick: 0, qty: 0, fill: 0 },
            ClearingOrderPlain { buy: false, tick: 4, qty: 6, fill: 6 },
            ClearingOrderPlain { buy: false, tick: 12, qty: 9, fill: 9 },
            ClearingOrderPlain { buy: false, tick: 30, qty: 11, fill: 0 },
            ClearingOrderPlain { buy: false, tick: 40, qty: 3, fill: 0 },
        ];
        let mut rng = XofRng::from_seed([0x42; 32]);
        let shared: Vec<_> = plain_orders
            .iter()
            .map(|&o| share_clearing_order(o, &mut rng))
            .collect();
        let epoch = [2026, 11];
        let proof = prove_clearing_mpc(&loaded, epoch, 12, 15, &shared, &mut rng)
            .expect("3-custodian collaborative Spartan + WHIR proof succeeds");
        assert!(
            proof.payload_bytes() < 500 * 1024,
            "proof exceeds 500 KiB budget: {} B",
            proof.payload_bytes()
        );
        verify_clearing_proof(&loaded, epoch, 12, 15, &proof).expect("public verifier accepts");

        // 3. Statement & public-wire binding falsifiers: wrong tick, wrong volume, wrong epoch, or bit-flip fails.
        assert!(verify_clearing_proof(&loaded, epoch, 13, 15, &proof).is_err());
        assert!(verify_clearing_proof(&loaded, epoch, 12, 14, &proof).is_err());
        assert!(verify_clearing_proof(&loaded, [2026, 12], 12, 15, &proof).is_err());
        let mut damaged = proof.clone();
        damaged.damage();
        assert!(verify_clearing_proof(&loaded, epoch, 12, 15, &damaged).is_err());
        let mut with_nonces = proof.clone();
        with_nonces.with_pow_nonces();
        assert!(verify_clearing_proof(&loaded, epoch, 12, 15, &with_nonces).is_err(), "WHIR nonces this verifier never checks");

        // 4. R1CS soundness falsifiers via `complete_mpc` / `prove_clearing_mpc`:
        //    (a) Leaving mutually crossable marginal orders unfilled (`vol = 13 < min(17, 15)`) is rejected.
        let mut underfilled = plain_orders;
        underfilled[1].fill = 6;
        underfilled[5].fill = 7;
        let bad_shared_1: Vec<_> = underfilled.iter().map(|&o| share_clearing_order(o, &mut rng)).collect();
        assert_eq!(
            prove_clearing_mpc(&loaded, epoch, 12, 13, &bad_shared_1, &mut rng).err(),
            Some(Error::Certificate)
        );
        //    (b) Filling an out-of-the-money buy (`tick = 5 < 12`) is rejected.
        let mut oom_filled = plain_orders;
        oom_filled[1].fill = 7;
        oom_filled[2].fill = 1;
        let bad_shared_2: Vec<_> = oom_filled.iter().map(|&o| share_clearing_order(o, &mut rng)).collect();
        assert_eq!(
            prove_clearing_mpc(&loaded, epoch, 12, 15, &bad_shared_2, &mut rng).err(),
            Some(Error::Certificate)
        );
    }

    #[test]
    fn emitted_circuits_are_pinned_and_seal_matches_lean() {
        let kat = include_str!("../tests/kat/dark_circuits.kat.txt");
        // Every emitted circuit loads; a flipped pin, a flipped byte or another name does not.
        for &(stem, name, shape, bytes, pin) in CIRCUITS {
            let c = pinned_circuit(name, shape).expect("emitted circuit loads");
            assert_eq!(c.shape[1], shape);
            let good = parse_pin_hex(pin).unwrap();
            let mut bad = good;
            bad[3] ^= 1;
            assert_eq!(load_pinned_circuit(bytes, &bad, name).err(), Some(Error::Certificate));
            let mut flipped = bytes.to_vec();
            flipped[bytes.len() / 2] ^= 1;
            assert!(load_pinned_circuit(&flipped, &good, name).is_err());
            assert_eq!(load_pinned_circuit(bytes, &good, "dark-dispatch/other").err(), Some(Error::Shape));
            let want = format!("pin {stem} {} {pin}", bytes.len());
            assert!(kat.lines().any(|l| l == want), "{want}");
        }
        assert!(pinned_circuit("dark-dispatch/balance/v1", 3).is_none());
        // The Lean sponge (`sealWordsNat`) is `seal::hash_u64s` on the emitted samples.
        let csv = |s: &str| -> Vec<u64> {
            if s.is_empty() { Vec::new() } else { s.split(',').map(|x| x.parse().unwrap()).collect() }
        };
        let mut seals = 0;
        for l in kat.lines().filter_map(|l| l.strip_prefix("seal ")) {
            let f: Vec<&str> = l.split(' ').collect();
            let mut words = csv(f[0]);
            words.extend(csv(f[1]));
            let limbs = seal::unpack_digest(&seal::hash_u64s(&words));
            assert_eq!(limbs.map(|x| x.value()).to_vec(), csv(f[2]), "{l}");
            seals += 1;
        }
        assert!(seals >= 4);
    }

    const CLEARING_KAT: &str = include_str!("../tests/kat/clearing_r1cs.kat.txt");

    fn kat_csv(s: &str) -> Vec<Fp> {
        s.split(',').map(|x| Fp::from_canonical(x.parse().unwrap()).unwrap()).collect()
    }

    /// Every `r1cs` record was computed by Lean (`buildClearingBaseWitness`,
    /// `completeR1csWitness`, `evalR1csTape`); the Rust base synthesis, witness completion and
    /// row check must reproduce it wire for wire.
    #[test]
    fn lean_clearing_kat_matches_rust_base_synthesis_completion_and_row_check() {
        let mut lines = CLEARING_KAT.lines().filter(|l| !l.starts_with('#'));
        let pin_line: Vec<&str> = lines.next().unwrap().split(' ').collect();
        assert_eq!(pin_line[..2], ["pin", "clearing_r1cs"]);
        assert_eq!(pin_line[2].parse::<usize>().unwrap(), CLEARING_R1CS_CBOR.len());
        assert_eq!(pin_line[3], CLEARING_R1CS_PIN);
        let loaded = load_pinned_clearing_tape(CLEARING_R1CS_CBOR, &parse_pin_hex(CLEARING_R1CS_PIN).unwrap()).unwrap();
        let tape = &loaded.tape;

        let (mut accepted, mut rejected) = (0, 0);
        while let Some(head) = lines.next() {
            let f: Vec<&str> = head.split(' ').collect();
            assert_eq!(f[0], "r1cs");
            let (case, lean_sat) = (f[1], f[2] == "1");
            assert_eq!(f[3].parse::<usize>().unwrap(), loaded.num_ticks());
            let (clear_tick, clear_volume): (u16, u64) = (f[4].parse().unwrap(), f[5].parse().unwrap());
            let input: Vec<u64> = f[6].split(';').flat_map(|o| o.split(':').map(|x| x.parse().unwrap())).collect();
            let lean_base = kat_csv(lines.next().unwrap().strip_prefix("base ").unwrap());
            let lean_wires = kat_csv(lines.next().unwrap().strip_prefix("wires ").unwrap());
            assert_eq!(lines.next(), Some("end"));

            let rel = ProvedClearingRelation { loaded: &loaded, epoch: [0, 0], clear_tick, clear_volume };
            let base = rel.fill_clear(&input).unwrap();
            assert_eq!(base, lean_base, "{case}: base witness");

            let mut w = vec![Fp::ZERO; tape.num_wires];
            for (&id, v) in tape.base_ids.iter().zip(&base) {
                w[id as usize] = *v;
            }
            for step in &tape.muls {
                w[step.dst as usize] = step.a.eval_fp(&w) * step.b.eval_fp(&w);
            }
            assert_eq!(w, lean_wires, "{case}: completed wires");

            let rows_hold = tape.rows.iter().all(|r| r.a.eval_fp(&w) * r.b.eval_fp(&w) == r.c.eval_fp(&w));
            assert_eq!(rows_hold, lean_sat, "{case}: Lean evalR1csTape = {lean_sat}");
            assert_eq!(tape.complete_clear(base).is_ok(), lean_sat, "{case}: complete_clear");
            if lean_sat {
                accepted += 1;
            } else {
                rejected += 1;
            }
        }
        assert!(accepted >= 3 && rejected >= 5, "{accepted} accepted, {rejected} rejected");
    }

    /// A prover whose statement and public claims name one clearing tick while its witness holds
    /// another. The book has no order between ticks 5 and 19, so the R1CS holds at both ticks:
    /// only the opening of wire 0 distinguishes them.
    struct TickLiar<'a> {
        stated: ProvedClearingRelation<'a>,
        witnessed: ProvedClearingRelation<'a>,
    }

    impl Relation for TickLiar<'_> {
        fn statement(&self) -> Digest {
            self.stated.statement()
        }
        fn width(&self) -> usize {
            self.stated.width()
        }
        fn build_tape(&self, t: &mut Tape) {
            self.stated.build_tape(t);
        }
        fn fill_clear(&self, input: &[u64]) -> Result<Vec<Fp>, Error> {
            self.witnessed.fill_clear(input)
        }
        fn fill_mpc(&self, c: &mut impl Physical, input: &[Shares<u64>]) -> Result<Vec<Shares<Fp>>, Error> {
            self.witnessed.fill_mpc(c, input)
        }
        fn public_wire_claims(&self) -> Vec<(u32, Fp)> {
            self.stated.public_wire_claims()
        }
    }

    #[test]
    fn public_clearing_tick_is_bound_to_the_committed_witness() {
        let loaded = load_pinned_clearing_tape(CLEARING_R1CS_CBOR, &parse_pin_hex(CLEARING_R1CS_PIN).unwrap()).unwrap();
        let mut input = vec![0u64; 4 * loaded.num_orders()];
        input[..4].copy_from_slice(&[1, 20, 7, 7]);
        input[4..8].copy_from_slice(&[0, 4, 7, 7]);
        let rel = |clear_tick| ProvedClearingRelation { loaded: &loaded, epoch: [1, 2], clear_tick, clear_volume: 7 };
        let mut rng = XofRng::from_seed([7; 32]);

        // Both ticks are honest clearings of this book.
        for tick in [12, 13] {
            let proof = proof::prove_local(&rel(tick), &input, &mut rng).expect("honest proof");
            verify_clearing_proof(&loaded, [1, 2], tick, 7, &proof).expect("honest proof verifies");
        }
        // Stating 12 over a witness that holds 13 must not verify as a clearing at 12.
        let liar = TickLiar { stated: rel(12), witnessed: rel(13) };
        let forged = proof::prove_local(&liar, &input, &mut rng).expect("the R1CS holds at tick 13");
        assert!(verify_clearing_proof(&loaded, [1, 2], 12, 7, &forged).is_err());
    }
}
