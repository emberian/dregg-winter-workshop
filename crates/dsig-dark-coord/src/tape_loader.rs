//! Pinned RFC 8949 §4.2 `.dsig.cbor` loader and 3-custodian collaborative prover/verifier
//! for the Lean-emitted batch-clearing `R1csTape` (`Dsig.DarkCoord.ClearingR1csEmit`).
//!
//! Verifies `TurboSHAKE256(bytes, 0x21, 32) == expected_pin` before parsing a single byte,
//! enforces canonical RFC 8949 §4.2 deterministic CBOR re-encoding, populates [`crate::proof::Tape`]
//! with zero Rust-authored quadratic rows, and executes 3-custodian collaborative witness completion
//! (`complete_mpc`), `Spartan + Libra + dsig-whir` proving (`< 500 KiB`), and public verification.

use crate::circuit::{Bits, Circuit, Clear, Shares, share_word};
use crate::committee::{Channels, Physical, Role};
use crate::poseidon2;
use crate::proof::{self, Lin, MulStep, QuadRow, Relation, Tape};
use crate::{Digest, Error, Proof};
use dsig_field::Fp;
use dsig_field::keccak::{hash_leaf, turboshake256};
use dsig_field::rng::XofRng;
use dsig_piop::dcbor::{self, Cbor as CborItem};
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
    let mut out = Lin::constant(c0);
    for entry in raw_terms {
        let CborItem::Array(pair) = entry else { return None };
        let [idx_v, coeff_v] = pair.as_slice() else { return None };
        let idx = usize::try_from(parse_u64(idx_v)?).ok()?;
        if idx >= num_wires {
            return None;
        }
        let coeff = Fp::from_canonical(parse_u64(coeff_v)?)?;
        out.add_assign(&Lin { c0: Fp::ZERO, terms: vec![(idx as u32, coeff)] });
    }
    Some(out)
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

/// Parse the `encodeR1csTape` map (`Dsig.DarkCoord.ClearingR1csEmit`) into a [`Tape`], with its
/// two shape fields `(num_ticks, num_orders)`. Every wire index is below `num_wires`, every base
/// wire has depth `0`, every multiplication target has its recorded depth `>= 1`.
fn parse_tape(item: &CborItem) -> Result<(Tape, usize, usize), Error> {
    let [muls_v, rows_v, ver_v, base_v, ticks_v, wires_v, orders_v, depth_v] = expect_map_keys(
        item,
        [
            "muls",
            "rows",
            "version",
            "base_ids",
            "num_ticks",
            "num_wires",
            "num_orders",
            "wire_depth",
        ],
    )
    .ok_or(Error::Encoding)?;
    if parse_u64(ver_v) != Some(1) {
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
    let tape = Tape { base_ids, num_wires, wire_depth, muls, rows, invalid: false };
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
    "cf59c02aa59b747a2c4169cf9a8540c7429c2bb0b867806a7f9d4992e4441dc7",
), (
    "dispatch_local",
    "dark-dispatch/local/v1",
    1,
    include_bytes!("../descriptors/dispatch_local.dsig.cbor"),
    "12e167ac901629ca47427532cbc8d3587206351495215debec0d7c3c915b8694",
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
        Ok(poseidon2::to_fp_vec(c, &words))
    }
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
        Ok(poseidon2::to_fp_vec(c, &words))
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

        // 3. Statement & public-wire binding teeth: wrong tick, wrong volume, wrong epoch, or bit-flip fails!
        assert!(verify_clearing_proof(&loaded, epoch, 13, 15, &proof).is_err());
        assert!(verify_clearing_proof(&loaded, epoch, 12, 14, &proof).is_err());
        assert!(verify_clearing_proof(&loaded, [2026, 12], 12, 15, &proof).is_err());
        let mut damaged = proof.clone();
        damaged.damage();
        assert!(verify_clearing_proof(&loaded, epoch, 12, 15, &damaged).is_err());

        // 4. R1CS soundness teeth via `complete_mpc` / `prove_clearing_mpc`:
        //    (a) Leaving mutually crossable marginal orders unfilled (`vol = 13 < min(17, 15)`) is rejected!
        let mut underfilled = plain_orders;
        underfilled[1].fill = 6;
        underfilled[5].fill = 7;
        let bad_shared_1: Vec<_> = underfilled.iter().map(|&o| share_clearing_order(o, &mut rng)).collect();
        assert_eq!(
            prove_clearing_mpc(&loaded, epoch, 12, 13, &bad_shared_1, &mut rng).err(),
            Some(Error::Certificate)
        );
        //    (b) Filling an out-of-the-money buy (`tick = 5 < 12`) is rejected!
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
        // The Lean sponge (`sealWordsNat`) is `poseidon2::hash_u64s` on the emitted samples.
        let csv = |s: &str| -> Vec<u64> {
            if s.is_empty() { Vec::new() } else { s.split(',').map(|x| x.parse().unwrap()).collect() }
        };
        let mut seals = 0;
        for l in kat.lines().filter_map(|l| l.strip_prefix("seal ")) {
            let f: Vec<&str> = l.split(' ').collect();
            let mut words = csv(f[0]);
            words.extend(csv(f[1]));
            let limbs = poseidon2::unpack_digest(&poseidon2::hash_u64s(&words)).unwrap();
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
        // `poseidon2_*` records belong to `poseidon2::tests`.
        let mut lines = CLEARING_KAT.lines().filter(|l| !l.starts_with('#') && !l.starts_with("poseidon2_"));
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
