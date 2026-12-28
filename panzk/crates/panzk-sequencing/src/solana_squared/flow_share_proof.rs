// SPDX-License-Identifier: AGPL-3.0-or-later
//! A seat's share of a batch's sum, checked against a key of that seat's that everybody has (Lean `PanZk.Zkvm.AccountableLiveness.Rule`: `publicShareKey`, `validShare`).
//!
//! A [`FlowBatchShare`] is `d = <S, U> + pad`: the seat's share `S` of the epoch's key, the `U` of the batch's sum, and the seat's share of the noise that hides `<S, U>`. Its signature says whose
//! it is, and nothing of whether it is that: any numbers can be signed. Here a seat shows that its `d` is that, without showing `S` or the pad.
//!
//! * **The key** ([`FlowShareKeys`]). For each slot of a window, whoever deals the epoch's key writes rows of 256 numbers for each seat: those of `S`, one for each polynomial of the key, and the pad of that slot. A row is the
//!   values of a polynomial at the 256th roots of one, and that polynomial has [`OPENED`] more coefficients, drawn at random. Two more rows are polynomials drawn at random whose values at those
//!   roots sum to nothing. All of them are written out at [`PLACES`] other places, a salted leaf a place, and the root over the leaves is the slot's. The root over a seat's slots is its key.
//! * **A share of slot `k`** is made with that slot's pad ([`FlowSeatSecret::partial_decrypt_in_slot`]), turned as the batch's digest says. A slot's pad is good for one batch.
//! * **The proof** ([`FlowSeatSecret::prove_share`], [`verify_flow_share`]). That `d` is the share says, of the rows, 512 sums of products with numbers that everybody computes from `U`. Two
//!   combinations of them, drawn from the statement, are shown: for each the polynomial `q = sum of row * line + blind`, whose values at the roots sum to what `d` says they do. Then the rows are
//!   opened at [`OPENED`] places drawn from `q`, and `q` is that sum there.
//!
//! **What it shows.** The rows under a key are polynomials of their degree, and `q` has [`SHOWN`] coefficients. For a `d` that is not the share, `q` is not the rows' sum, unless the combination
//! hides the difference: one chance in the prime for each of the two. Two polynomials that differ agree at fewer places than they have coefficients, so each place opened finds the difference
//! but for [`SHOWN`] in [`PLACES`] times: `2^-130` for all of them. **What it hides.** A row opened at [`OPENED`] places off the roots shows as many numbers drawn at random, and `q` is the
//! blind but for its sum, which `d` gives. A slot's rows are opened once.
//!
//! Whoever deals the key is trusted for the rows as for the shares themselves: that they are the seat's share and pads, on polynomials of that degree. A key that came by a hand-over without a
//! dealer has no such rows yet, and its shares count for nothing in an audit ([`super::accountable_liveness::Answered::flow`]).

use dsig_field::keccak::TurboShake256;
use zeroize::Zeroize;

use super::flow_curve::{
    CrtPoly, FLOW_DEGREE, FLOW_RANK, FlowBatchAggregate, FlowBatchShare, FlowError, FlowKeyDeal, FlowSeatSecret, Q0, Q1, add_mod, crt_intt256, crt_ntt256, crt_ntt_dot,
    ShoupFactor, csub64, make_factor, mul_shoup_lazy, mul_shoup,
    derive_seat_pubkey_and_sign, flow_share_signing_message, i128_to_crt, inv_mod_prime, mul_mod, neg_mod, pow_mod, sample_hint_flood_poly, shake256_xof, sub_mod,
};
use super::flow_handover::{galois_automorphism_ntt, galois_automorphism_rq, galois_inv_512, venue_galois_exp};

pub type Hash = [u8; 32];

const PRIMES: [u64; 2] = [Q0, Q1];
/// The numbers of a row.
const ROW: usize = FLOW_DEGREE;
/// Combinations of the share's equations that a proof shows.
const CHALLENGES: usize = 2;
/// The rows of a slot: the key's, the pad, and a blind for each combination.
const SECRET_ROWS: usize = FLOW_RANK + 1;
const ROWS: usize = SECRET_ROWS + CHALLENGES;
/// Places at which a proof opens the rows, and the coefficients a row has besides its numbers.
pub const OPENED: usize = 72;
/// Coefficients of what a proof shows of the rows for one combination.
pub const SHOWN: usize = 2 * ROW + OPENED;
/// Places at which the rows are written out.
pub const PLACES: usize = 2048;
const DEPTH: usize = PLACES.trailing_zeros() as usize;
/// Slots of a window, at the most.
pub const MOST_SLOTS: u32 = super::flow_curve::FLOW_MAX_HINT_SLOTS;
/// What the noise of a slot is drawn with, apart from what a batch's own noise is.
const PAD_TAG: u32 = 0x5348_4B31;

// (SHOWN / PLACES)^OPENED is below 2^-128: SHOWN / PLACES < 2/7, and log2(2/7) * 72 < -130.
const _: () = assert!(SHOWN * 7 < PLACES * 2 && OPENED >= 72 && PLACES.is_power_of_two() && SHOWN <= PLACES);

/// The lowest number that is no square mod `q`.
const fn no_square(q: u64) -> u64 {
    let mut x = 2;
    while pow_mod(x, (q - 1) / 2, q) != q - 1 {
        x += 1;
    }
    x
}

/// A root of one of the order `order`, a power of two.
const fn root(q: u64, order: u64) -> u64 {
    assert!((q - 1) % order == 0);
    pow_mod(no_square(q), (q - 1) / order, q)
}

/// The rows' numbers are their values at the powers of this.
#[cfg(test)]
const ROW_ROOT: [u64; 2] = [root(Q0, ROW as u64), root(Q1, ROW as u64)];
/// Place `j` is `SHIFT * PLACE_ROOT^j`, which is no power of [`ROW_ROOT`]: the order of [`SHIFT`] does not divide [`PLACES`].
const PLACE_ROOT: [u64; 2] = [root(Q0, PLACES as u64), root(Q1, PLACES as u64)];
const SHIFT: [u64; 2] = [no_square(Q0), no_square(Q1)];
const _: () = assert!(pow_mod(SHIFT[0], PLACES as u64, Q0) != 1 && pow_mod(SHIFT[1], PLACES as u64, Q1) != 1);

/// `floor(2^122 / q)` for each prime.
const BARRETT: [u64; 2] = [((1u128 << 122) / Q0 as u128) as u64, ((1u128 << 122) / Q1 as u128) as u64];

/// `a * b` mod the prime `p`, of numbers below it. The quotient is estimated from the product's high bits, two short of it at the most.
#[inline(always)]
fn mul(a: u64, b: u64, p: usize) -> u64 {
    let (q, x) = (PRIMES[p], a as u128 * b as u128);
    let quotient = (((x >> 60) * BARRETT[p] as u128) >> 62) as u64;
    let r = (x as u64).wrapping_sub(quotient.wrapping_mul(q));
    let r = if r >= q { r - q } else { r };
    if r >= q { r - q } else { r }
}

// Each shorter transform uses a prefix of the same table: the root of
// order n is PLACE_ROOT^(PLACES/n), including the old ROW_ROOT at n=256.
// Stage h reads the h consecutive factors at [h, 2h).
struct Tables {
    forward: Vec<ShoupFactor>,
    inverse: Vec<ShoupFactor>,
    shift: Vec<ShoupFactor>,
    unshift: Vec<ShoupFactor>,
    scale: Vec<ShoupFactor>,
}

fn tables(p: usize) -> &'static Tables {
    use std::sync::OnceLock;
    static CACHE: [OnceLock<Tables>; 2] = [OnceLock::new(), OnceLock::new()];
    CACHE[p].get_or_init(|| {
        let q = PRIMES[p];
        let powers = |w, n| {
            let mut x = 1;
            (0..n).map(|_| {
                let f = make_factor(x, q);
                x = mul(x, w, p);
                f
            }).collect::<Vec<_>>()
        };
        let stages = |w| {
            let mut factors = Vec::with_capacity(PLACES);
            factors.push(make_factor(1, q));
            for k in 0..DEPTH {
                let h = 1 << k;
                factors.extend(powers(pow_mod(w, (PLACES / (2 * h)) as u64, q), h));
            }
            factors
        };
        Tables {
            forward: stages(PLACE_ROOT[p]),
            inverse: stages(inv_mod_prime(PLACE_ROOT[p], q)),
            shift: powers(SHIFT[p], SHOWN),
            unshift: powers(inv_mod_prime(SHIFT[p], q), PLACES),
            scale: (0..=DEPTH).map(|k| make_factor(inv_mod_prime(1 << k, q), q)).collect(),
        }
    })
}

fn transform(a: &mut [u64], p: usize, inverse: bool) {
    let (n, q, t) = (a.len(), PRIMES[p], tables(p));
    debug_assert!(n.is_power_of_two() && (2..=PLACES).contains(&n));
    let bits = n.trailing_zeros();
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS - bits);
        if i < j {
            a.swap(i, j);
        }
    }
    let factors = if inverse { &t.inverse } else { &t.forward };
    let two_q = 2 * q;
    for k in 0..bits {
        let h = 1 << k;
        let twiddles = &factors[h..2 * h];
        for block in a.chunks_exact_mut(2 * h) {
            let (low, high) = block.split_at_mut(h);
            for ((x, y), &w) in low.iter_mut().zip(high).zip(twiddles) {
                // After reduction, u and v are below 2q. Outputs stay below 4q.
                let u = csub64(*x, two_q);
                let v = mul_shoup_lazy(w, *y, q);
                *x = u + v;
                *y = u + two_q - v;
            }
        }
    }
    if inverse {
        let scale = t.scale[bits as usize];
        a.iter_mut().for_each(|x| *x = mul_shoup(scale, *x, q));
    } else {
        a.iter_mut().for_each(|x| *x = csub64(csub64(*x, two_q), q));
    }
}

/// Evaluate on the shifted domain of size a.len(), in natural order.
fn at_places(coefficients: &[u64], p: usize, a: &mut [u64]) {
    assert!(coefficients.len() <= SHOWN);
    let (head, tail) = a.split_at_mut(coefficients.len());
    for ((x, c), &f) in head.iter_mut().zip(coefficients).zip(&tables(p).shift) {
        *x = mul_shoup(f, *c, PRIMES[p]);
    }
    tail.fill(0);
    transform(a, p, false);
}

fn from_places(a: &mut [u64], p: usize) {
    transform(a, p, true);
    for (x, &f) in a.iter_mut().zip(&tables(p).unshift) {
        *x = mul_shoup(f, *x, PRIMES[p]);
    }
}

fn place(j: usize, p: usize) -> u64 {
    mul_mod(SHIFT[p], pow_mod(PLACE_ROOT[p], j as u64, PRIMES[p]), PRIMES[p])
}

fn value_at(coefficients: &[u64], x: u64, p: usize) -> u64 {
    coefficients.iter().rev().fold(0, |acc, c| add_mod(mul(acc, x, p), *c, PRIMES[p]))
}

/// Numbers drawn from what is absorbed.
struct Draw {
    xof: TurboShake256,
    buf: [u8; 136],
    at: usize,
}

impl Draw {
    fn of(parts: &[&[u8]]) -> Self {
        let mut xof = TurboShake256::new(0x1F);
        for p in parts {
            xof.absorb(p);
        }
        Draw { xof, buf: [0; 136], at: 136 }
    }

    fn word(&mut self) -> u64 {
        if self.at == self.buf.len() {
            self.xof.squeeze(&mut self.buf);
            self.at = 0;
        }
        let w = u64::from_le_bytes(self.buf[self.at..self.at + 8].try_into().expect("8 bytes"));
        self.at += 8;
        w
    }

    /// One below `q`, every one as likely.
    fn below(&mut self, q: u64) -> u64 {
        loop {
            let w = self.word() & ((1 << 61) - 1);
            if w < q {
                return w;
            }
        }
    }
}

fn hash(parts: &[&[u8]]) -> Hash {
    let mut xof = TurboShake256::new(0x1F);
    for p in parts {
        xof.absorb(p);
    }
    let mut out = [0; 32];
    xof.squeeze(&mut out);
    out
}

/// What a leaf's hash begins with, before its salt and its numbers.
const LEAF: &[u8; 7] = b"ssq/fsl";

fn leaf(salt: &[u8; 16], row: &[[u64; 2]; ROWS]) -> Hash {
    let mut numbers = [0u8; ROWS * 16];
    for (b, x) in numbers.chunks_exact_mut(8).zip(row.as_flattened()) {
        b.copy_from_slice(&x.to_le_bytes());
    }
    hash(&[LEAF, salt, &numbers])
}

/// The tree over `leaves`, a power of two of them: the root is at 1, and leaf `i` at `leaves.len() + i`.
fn tree(leaves: Vec<Hash>) -> Vec<Hash> {
    let n = leaves.len();
    let mut nodes = Vec::with_capacity(2 * n);
    nodes.resize(n, [0; 32]);
    nodes.extend(leaves);
    for i in (1..n).rev() {
        nodes[i] = hash(&[b"ssq/flow-share/node/v1", &nodes[2 * i], &nodes[2 * i + 1]]);
    }
    nodes
}

fn way(nodes: &[Hash], i: usize) -> Vec<Hash> {
    let mut at = nodes.len() / 2 + i;
    let mut out = Vec::with_capacity((nodes.len() / 2).trailing_zeros() as usize);
    while at > 1 {
        out.push(nodes[at ^ 1]);
        at /= 2;
    }
    out
}

fn root_of(leaf: Hash, mut i: usize, way: &[Hash]) -> Hash {
    way.iter().fold(leaf, |at, beside| {
        let (l, r) = if i & 1 == 0 { (&at, beside) } else { (beside, &at) };
        i /= 2;
        hash(&[b"ssq/flow-share/node/v1", l, r])
    })
}

/// One slot of a seat, written out: its rows at every place, the salts of the leaves, and the tree over them.
struct Slot {
    rows: Vec<[[u64; 2]; ROWS]>,
    salts: Vec<[u8; 16]>,
    nodes: Vec<Hash>,
}

impl Drop for Slot {
    fn drop(&mut self) {
        self.rows.as_flattened_mut().as_flattened_mut().zeroize();
        self.salts.as_flattened_mut().zeroize();
    }
}

impl Slot {
    /// The rows of the numbers `of` in the slot `number`, with what `seed` draws.
    fn write(seed: &[u8; 32], seat: u16, number: u64, of: &[CrtPoly; SECRET_ROWS]) -> Self {
        let (seat, number) = (seat.to_le_bytes(), number.to_le_bytes());
        let mut draw = Draw::of(&[b"ssq/flow-share/rows/v1", seed, &seat, &number]);
        let mut rows = vec![[[0u64; 2]; ROWS]; PLACES];
        let mut evaluations = [0u64; PLACES];
        for (p, &q) in PRIMES.iter().enumerate() {
            for r in 0..ROWS {
                let mut poly = [0u64; SHOWN];
                if let Some(numbers) = of.get(r) {
                    for (c, x) in poly.iter_mut().zip(numbers) {
                        *c = x[p];
                    }
                    transform(&mut poly[..ROW], p, true);
                    // Times `x^256 - 1`, which is nothing at the roots.
                    for j in 0..OPENED {
                        let more = draw.below(q);
                        poly[j] = sub_mod(poly[j], more, q);
                        poly[ROW + j] = more;
                    }
                } else {
                    poly.iter_mut().for_each(|c| *c = draw.below(q));
                    // The values at the roots sum to the coefficients of `x^0`, `x^256` and `x^512`, 256 times.
                    poly[0] = neg_mod(add_mod(poly[ROW], poly[2 * ROW], q), q);
                }
                at_places(&poly, p, &mut evaluations);
                for (row, &x) in rows.iter_mut().zip(&evaluations) {
                    row[r][p] = x;
                }
                poly.zeroize();
            }
        }
        evaluations.zeroize();
        let mut salts = vec![[0u8; 16]; PLACES];
        shake256_xof(&[b"ssq/flow-share/salts/v1", seed, &seat, &number], salts.as_flattened_mut());
        let nodes = tree(salts.iter().zip(&rows).map(|(s, r)| leaf(s, r)).collect());
        Slot { rows, salts, nodes }
    }
}

/// The seats' keys by which their shares are checked, for the batches of a window.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowShareKeys {
    /// The first batch of the window, and how many it has.
    pub first: u64,
    pub slots: u32,
    /// By seat.
    pub keys: Vec<Hash>,
}

impl FlowShareKeys {
    /// The clearing leg's epoch reference (Lean `Pool5FlowClear.epochRef`).
    /// Bind the complete public key and ordered verification roots independently
    /// of which seats answered. The caller validates the deal and its range and
    /// authenticates this reference against the pre-rotation state.
    pub fn epoch_ref(&self, epoch: u64, flow: &super::flow_curve::FlowEpochKey) -> Hash {
        let digest = dsig_field::keccak::digest50_framed(
            b"solana-squared.flow-epoch/v1",
            &[&epoch.to_le_bytes(), &flow.to_bytes(), &self.to_bytes()],
        );
        digest[..32].try_into().expect("32-byte Flow reference")
    }

    /// The keys of the seats of `deal`, for the `slots` batches from `first` on. A seat makes its own again from its secret ([`FlowSeatSecret::share_prover`]).
    pub fn deal(deal: &FlowKeyDeal, first: u64, slots: u32) -> Result<Self, FlowError> {
        let made = std::thread::scope(|s| {
            let work: Vec<_> = deal.seat_secrets.iter().map(|seat| s.spawn(move || seat.share_prover(first, slots).map(|p| p.key()))).collect();
            work.into_iter().map(|w| w.join().unwrap_or(Err(FlowError::InvalidParameters))).collect::<Result<Vec<_>, _>>()
        })?;
        Ok(FlowShareKeys { first, slots, keys: made })
    }

    fn slot(&self, log_seq: u64) -> Option<usize> {
        log_seq.checked_sub(self.first).filter(|k| *k < u64::from(self.slots)).map(|k| k as usize)
    }

    /// Whether a share of batch `log_seq` can be checked by these.
    pub fn covers(&self, log_seq: u64) -> bool {
        self.slot(log_seq).is_some()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(24 + 32 * self.keys.len());
        out.extend_from_slice(b"FLOWSHK1");
        out.extend_from_slice(&self.first.to_le_bytes());
        out.extend_from_slice(&self.slots.to_le_bytes());
        out.extend_from_slice(&(self.keys.len() as u32).to_le_bytes());
        out.extend_from_slice(self.keys.as_flattened());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        let b = bytes.strip_prefix(b"FLOWSHK1").ok_or(FlowError::MalformedWireBytes)?;
        let (head, keys) = b.split_first_chunk::<16>().ok_or(FlowError::MalformedWireBytes)?;
        let first = u64::from_le_bytes(head[..8].try_into().expect("8 bytes"));
        let [slots, n] = [8, 12].map(|at| u32::from_le_bytes(head[at..at + 4].try_into().expect("4 bytes")));
        let (keys, rest) = keys.as_chunks::<32>();
        if !rest.is_empty() || keys.len() != n as usize || n == 0 || n > 2048 || !(1..=MOST_SLOTS).contains(&slots) || first.checked_add(u64::from(slots)).is_none() {
            return Err(FlowError::MalformedWireBytes);
        }
        Ok(FlowShareKeys { first, slots, keys: keys.to_vec() })
    }
}

/// What a seat proves its shares with: the roots of its slots, and what their rows are drawn with.
pub struct FlowShareProver {
    seat: u16,
    first: u64,
    seed: [u8; 32],
    /// The tree over the slots' roots.
    nodes: Vec<Hash>,
    slots: u32,
}

impl Drop for FlowShareProver {
    fn drop(&mut self) {
        self.seed.zeroize();
    }
}

impl FlowShareProver {
    /// The seat's key.
    pub fn key(&self) -> Hash {
        self.nodes[1]
    }

    /// Whether this is the seat's key in `keys`, for the same window.
    pub fn is_of(&self, keys: &FlowShareKeys) -> bool {
        (keys.first, keys.slots) == (self.first, self.slots) && keys.keys.get(usize::from(self.seat)) == Some(&self.key())
    }

    pub fn covers(&self, log_seq: u64) -> bool {
        log_seq.checked_sub(self.first).is_some_and(|k| k < u64::from(self.slots))
    }
}

/// The rows at one place.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Opened {
    salt: [u8; 16],
    row: [[u64; 2]; ROWS],
    way: [Hash; DEPTH],
}

/// That a share is its seat's share of the batch, by the seat's key ([`verify_flow_share`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowShareProof {
    /// The root of the slot's rows, and the way from it to the seat's key.
    slot: Hash,
    way: Vec<Hash>,
    /// For each combination and prime: the rows times their lines, and the blind.
    shown: [[Vec<u64>; 2]; CHALLENGES],
    /// The rows at the places that `shown` draws.
    opened: Vec<Opened>,
}

impl FlowShareProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(41 + 32 * self.way.len() + CHALLENGES * 2 * SHOWN * 8 + OPENED * (16 + ROWS * 16 + DEPTH * 32));
        out.extend_from_slice(b"FLOWSHP1");
        out.extend_from_slice(&self.slot);
        out.push(self.way.len() as u8);
        out.extend_from_slice(self.way.as_flattened());
        for x in self.shown.as_flattened().iter().flatten() {
            out.extend_from_slice(&x.to_le_bytes());
        }
        for o in &self.opened {
            out.extend_from_slice(&o.salt);
            for x in o.row.as_flattened() {
                out.extend_from_slice(&x.to_le_bytes());
            }
            out.extend_from_slice(o.way.as_flattened());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, FlowError> {
        fn take<const N: usize>(b: &mut &[u8]) -> Result<[u8; N], FlowError> {
            let (x, rest) = b.split_first_chunk::<N>().ok_or(FlowError::MalformedWireBytes)?;
            *b = rest;
            Ok(*x)
        }
        fn number(b: &mut &[u8], q: u64) -> Result<u64, FlowError> {
            Some(u64::from_le_bytes(take(b)?)).filter(|x| *x < q).ok_or(FlowError::NonCanonicalResidue)
        }
        let mut b = bytes.strip_prefix(b"FLOWSHP1").ok_or(FlowError::MalformedWireBytes)?;
        let slot = take(&mut b)?;
        let [steps] = take(&mut b)?;
        if u32::from(steps) > MOST_SLOTS.trailing_zeros() {
            return Err(FlowError::MalformedWireBytes);
        }
        let way = (0..steps).map(|_| take(&mut b)).collect::<Result<_, _>>()?;
        let mut shown: [[Vec<u64>; 2]; CHALLENGES] = Default::default();
        for (of, q) in shown.iter_mut().flat_map(|c| c.iter_mut().zip(PRIMES)) {
            *of = (0..SHOWN).map(|_| number(&mut b, q)).collect::<Result<_, _>>()?;
        }
        let mut opened = Vec::with_capacity(OPENED);
        for _ in 0..OPENED {
            let (salt, mut row, mut way) = (take(&mut b)?, [[0; 2]; ROWS], [[0; 32]; DEPTH]);
            for x in &mut row {
                *x = [number(&mut b, Q0)?, number(&mut b, Q1)?];
            }
            for h in &mut way {
                *h = take(&mut b)?;
            }
            opened.push(Opened { salt, row, way });
        }
        if b.is_empty() { Ok(FlowShareProof { slot, way, shown, opened }) } else { Err(FlowError::MalformedWireBytes) }
    }
}

/// What the batch's digest does to a pad: the number at `i` of the turned pad is the pad's at the place returned, with its sign changed where that says so.
fn turned(digest: &[u8; 32], i: usize) -> (usize, bool) {
    ((i + usize::from(digest[0])) % ROW, (digest[i / 8] >> (i % 8)) & 1 == 1)
}

/// What a proof is of: whose share, of which batch, under which roots. Of the sum it names what a share is made of, its venue and its `U`, and no more: two sums with the same share have
/// the same proof, and a slot's rows are opened at the same places for both.
fn statement_for_venue(key: &Hash, slot: &Hash, digest: &Hash, share: &FlowBatchShare, galois_exp: u16) -> Hash {
    let numbers = share.d_share.as_flattened().iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    if galois_exp == 1 {
        hash(&[b"ssq/flow-share/statement/v1", key, slot, &share.seat.to_le_bytes(), &share.log_seq.to_le_bytes(), digest, &numbers])
    } else {
        hash(&[
            b"ssq/flow-share/statement-venue/v1",
            key,
            slot,
            &share.seat.to_le_bytes(),
            &share.log_seq.to_le_bytes(),
            &galois_exp.to_le_bytes(),
            digest,
            &numbers,
        ])
    }
}

/// For each combination and prime: the line that each row is multiplied by, as a polynomial, and what the products sum to at the roots if the share is the rows'.
struct Lines {
    lines: [[Vec<[u64; ROW]>; 2]; CHALLENGES],
    sums: [[u64; 2]; CHALLENGES],
}

impl Lines {
    /// Same linear combination for a Galois-derived venue `σ_k`: since `σ_k` is an isometric ring
    /// automorphism (`σ_k^T = σ_{k^{-1}}`), `w^T (σ_k(<s_i, σ_{k^{-1}}(U)>) + turned(pad))` equals
    /// `(σ_{k^{-1}}(w))^T <s_i, σ_{k^{-1}}(U)> + w^T turned(pad)`, proving all 128 Galois venues
    /// directly against the single base `FlowShareKeys` commitment (`galois_exp == 1` is identical).
    fn of_venue(statement: &Hash, digest: &Hash, u_hat: &[CrtPoly], share: &FlowBatchShare, galois_exp: u16) -> Self {
        // The points that the transform evaluates at, in its order: those of the polynomial `x`.
        let mut x = [[0u64; 2]; ROW];
        x[1] = [1, 1];
        let points = crt_ntt256(&x);
        let k_inv = if galois_exp == 1 { 1 } else { galois_inv_512(galois_exp) };
        let u_eff: Vec<CrtPoly> = if galois_exp == 1 {
            u_hat.to_vec()
        } else {
            u_hat.iter().map(|u| galois_automorphism_ntt(u, k_inv).expect("odd galois_exp")).collect()
        };
        let mut draw = Draw::of(&[b"ssq/flow-share/combination/v1", statement]);
        let mut lines: [[Vec<[u64; ROW]>; 2]; CHALLENGES] = Default::default();
        let mut sums = [[0u64; 2]; CHALLENGES];
        for (of, at) in lines.iter_mut().zip(&mut sums) {
            // A number for each coefficient of the share, mod each prime.
            let mut weights = [[0u64; 2]; ROW];
            for w in weights.iter_mut() {
                *w = [draw.below(Q0), draw.below(Q1)];
            }
            let dot_weights = if galois_exp == 1 {
                weights
            } else {
                galois_automorphism_rq(&weights, k_inv).expect("odd galois_exp")
            };
            // The same combination of the transform's 256 outputs: `sum_i w_i x_i = sum_c g_c X_c` with `g_c = -t_c / 256 * W(t_c)`, `W` the weights read backwards and `t_c` the points.
            let mut backwards = dot_weights;
            backwards.reverse();
            let back = crt_ntt256(&backwards);
            for (p, &q) in PRIMES.iter().enumerate() {
                let scale = tables(p).scale[ROW.trailing_zeros() as usize];
                let g: [u64; ROW] = std::array::from_fn(|c| mul(mul_shoup(scale, neg_mod(points[c][p], q), q), back[c][p], p));
                of[p].reserve_exact(SECRET_ROWS);
                for u in &u_eff {
                    let mut line: [u64; ROW] = std::array::from_fn(|c| mul(g[c], u[c][p], p));
                    transform(&mut line, p, true);
                    of[p].push(line);
                }
                // The pad's number at j is in the share at i, turned.
                let mut pad = [0; ROW];
                for (i, w) in weights.iter().enumerate() {
                    let (j, minus) = turned(digest, i);
                    pad[j] = if minus { neg_mod(w[p], q) } else { w[p] };
                }
                transform(&mut pad, p, true);
                of[p].push(pad);
                at[p] = share.d_share.iter().zip(&weights).fold(0, |acc, (d, w)| add_mod(acc, mul_mod(d[p], w[p], q), q));
            }
        }
        Lines { lines, sums }
    }
}

/// The places that a proof opens, drawn from what it shows.
fn places(statement: &Hash, shown: &[[Vec<u64>; 2]; CHALLENGES]) -> Vec<usize> {
    let bytes = shown.as_flattened().iter().flatten().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    let mut draw = Draw::of(&[b"ssq/flow-share/places/v1", statement, &bytes]);
    (0..OPENED).map(|_| draw.word() as usize % PLACES).collect()
}

fn canonical(p: &CrtPoly) -> bool {
    p.iter().all(|c| c[0] < Q0 && c[1] < Q1)
}

impl FlowSeatSecret {
    fn share_seed(&self) -> [u8; 32] {
        hash(&[b"ssq/flow-share/seed/v1", &self.local_flood_seed, &self.signing_secret])
    }

    /// The seat's share of the noise of the slot `log_seq`, before a batch turns it.
    fn slot_pad(&self, log_seq: u64) -> Result<CrtPoly, FlowError> {
        if self.prss_terms.is_empty() {
            let slab = self.hint_slab.as_ref().ok_or(FlowError::HintUnavailable)?;
            let at = log_seq.checked_sub(slab.first_log_seq).and_then(|n| usize::try_from(n).ok()).ok_or(FlowError::HintUnavailable)?;
            return slab.hint_evals.get(at).copied().ok_or(FlowError::HintUnavailable);
        }
        let mut pad = [[0u64; 2]; ROW];
        for term in &self.prss_terms {
            let flood = sample_hint_flood_poly(&term.seed, &[0; 32], log_seq, &[0; 32], PAD_TAG);
            for (x, f) in pad.iter_mut().zip(flood) {
                let f = i128_to_crt(f);
                *x = [add_mod(x[0], mul_mod(f[0], term.z_at_seat[0], Q0), Q0), add_mod(x[1], mul_mod(f[1], term.z_at_seat[1], Q1), Q1)];
            }
        }
        Ok(pad)
    }

    fn slot_rows(&self, log_seq: u64) -> Result<[CrtPoly; SECRET_ROWS], FlowError> {
        let pad = self.slot_pad(log_seq)?;
        Ok(std::array::from_fn(|r| self.s_shamir_ntt.get(r).copied().unwrap_or(pad)))
    }

    /// What this seat proves its shares of the batches `first..first + slots` with. It writes every slot out once, to have their roots.
    pub fn share_prover(&self, first: u64, slots: u32) -> Result<FlowShareProver, FlowError> {
        if !(1..=MOST_SLOTS).contains(&slots) || first.checked_add(u64::from(slots)).is_none() {
            return Err(FlowError::InvalidParameters);
        }
        let seed = self.share_seed();
        let mut roots = vec![[0; 32]; (slots as usize).next_power_of_two()];
        for (k, root) in roots.iter_mut().take(slots as usize).enumerate() {
            let mut rows = self.slot_rows(first + k as u64)?;
            *root = Slot::write(&seed, self.seat, first + k as u64, &rows).nodes[1];
            rows.as_flattened_mut().as_flattened_mut().zeroize();
        }
        Ok(FlowShareProver { seat: self.seat, first, seed, nodes: tree(roots), slots })
    }

    /// The share that `sum` and the slot's pad make.
    fn slot_share(&self, dot: CrtPoly, digest: &Hash, pad: &CrtPoly) -> CrtPoly {
        let mut d = crt_intt256(&dot);
        for (i, x) in d.iter_mut().enumerate() {
            let (j, minus) = turned(digest, i);
            let [a, b] = if minus { [neg_mod(pad[j][0], Q0), neg_mod(pad[j][1], Q1)] } else { pad[j] };
            *x = [add_mod(x[0], a, Q0), add_mod(x[1], b, Q1)];
        }
        d
    }

    /// This seat's share of `sum`, the batch `log_seq`, with that slot's pad: the share that [`Self::prove_share`] proves. The slot is good for this one batch, whatever its venue.
    pub fn partial_decrypt_in_slot(&self, prover: &FlowShareProver, sum: &FlowBatchAggregate, log_seq: u64) -> Result<FlowBatchShare, FlowError> {
        self.partial_decrypt_in_slot_for_venue(prover, sum, log_seq, 1)
    }

    /// Slot-proved partial decryption for the Galois-derived venue key `σ_{venue_galois_exp(sum.venue_id)}`
    /// using the seat's single base `FlowShareProver` (zero extra `FlowShareKeys` per venue).
    pub fn partial_decrypt_in_slot_venue(&self, prover: &FlowShareProver, sum: &FlowBatchAggregate, log_seq: u64) -> Result<FlowBatchShare, FlowError> {
        self.partial_decrypt_in_slot_for_venue(prover, sum, log_seq, venue_galois_exp(&sum.venue_id))
    }

    /// Slot-proved partial decryption for an explicit odd cyclotomic exponent `galois_exp`.
    pub fn partial_decrypt_in_slot_for_venue(
        &self, prover: &FlowShareProver, sum: &FlowBatchAggregate, log_seq: u64, galois_exp: u16,
    ) -> Result<FlowBatchShare, FlowError> {
        if (galois_exp & 1) == 0 {
            return Err(FlowError::InvalidParameters);
        }
        if prover.seat != self.seat || !prover.covers(log_seq) {
            return Err(FlowError::HintUnavailable);
        }
        let digest = self.reserve(sum, log_seq, &[], true)?;
        let dot = if galois_exp == 1 {
            crt_ntt_dot(|r| crt_ntt256(&sum.u_sum[r]), &self.s_shamir_ntt)
        } else {
            let k_inv = galois_inv_512(galois_exp);
            let inner = crt_ntt_dot(
                |r| galois_automorphism_ntt(&crt_ntt256(&sum.u_sum[r]), k_inv).expect("odd galois_exp"),
                &self.s_shamir_ntt,
            );
            galois_automorphism_ntt(&inner, galois_exp)?
        };
        let mut pad = self.slot_pad(log_seq)?;
        let d_share = self.slot_share(dot, &digest, &pad);
        pad.as_flattened_mut().zeroize();
        let (_, signature) = derive_seat_pubkey_and_sign(&self.signing_secret, Some(&flow_share_signing_message(&sum.venue_id, log_seq, self.seat, &d_share)));
        Ok(FlowBatchShare { seat: self.seat, log_seq, venue_id: sum.venue_id, d_share, signature })
    }

    /// The proof that `share` is this seat's of `sum`, by its key. It is made of `share` and the slot alone, so a seat that asks again has the same one.
    pub fn prove_share(&self, prover: &FlowShareProver, sum: &FlowBatchAggregate, share: &FlowBatchShare) -> Result<FlowShareProof, FlowError> {
        self.prove_share_for_venue(prover, sum, share, 1)
    }

    /// Prove a share decrypted under `σ_{venue_galois_exp(sum.venue_id)}` against the single base `FlowShareProver`.
    pub fn prove_share_venue(&self, prover: &FlowShareProver, sum: &FlowBatchAggregate, share: &FlowBatchShare) -> Result<FlowShareProof, FlowError> {
        self.prove_share_for_venue(prover, sum, share, venue_galois_exp(&sum.venue_id))
    }

    /// Prove a share decrypted under an explicit odd Galois exponent `galois_exp` against the single base `FlowShareProver`.
    pub fn prove_share_for_venue(
        &self, prover: &FlowShareProver, sum: &FlowBatchAggregate, share: &FlowBatchShare, galois_exp: u16,
    ) -> Result<FlowShareProof, FlowError> {
        if (galois_exp & 1) == 0
            || prover.seat != self.seat || share.seat != self.seat || share.venue_id != sum.venue_id || !canonical(&share.d_share) || sum.u_sum.iter().any(|u| !canonical(u))
        {
            return Err(FlowError::InvalidParameters);
        }
        let at = share.log_seq.checked_sub(prover.first).filter(|k| *k < u64::from(prover.slots)).ok_or(FlowError::HintUnavailable)? as usize;
        // A proof of anything else than the slot's one share would open its rows a second time: of another sum, which the seat's book of what it gave refuses, or of other numbers.
        let digest = self.reserve(sum, share.log_seq, &[], true)?;
        let u_hat: Vec<_> = sum.u_sum.iter().map(crt_ntt256).collect();
        let dot = if galois_exp == 1 {
            crt_ntt_dot(|r| &u_hat[r], &self.s_shamir_ntt)
        } else {
            let k_inv = galois_inv_512(galois_exp);
            let inner = crt_ntt_dot(
                |r| galois_automorphism_ntt(&u_hat[r], k_inv).expect("odd galois_exp"),
                &self.s_shamir_ntt,
            );
            galois_automorphism_ntt(&inner, galois_exp)?
        };
        let mut rows = self.slot_rows(share.log_seq)?;
        if self.slot_share(dot, &digest, &rows[FLOW_RANK]) != share.d_share {
            rows.as_flattened_mut().as_flattened_mut().zeroize();
            return Err(FlowError::ConflictingRelease);
        }
        let slot = Slot::write(&prover.seed, self.seat, share.log_seq, &rows);
        rows.as_flattened_mut().as_flattened_mut().zeroize();
        let root = slot.nodes[1];
        if prover.nodes[prover.nodes.len() / 2 + at] != root {
            return Err(FlowError::InvalidParameters);
        }
        let statement = statement_for_venue(&prover.key(), &root, &digest, share, galois_exp);
        let lines = Lines::of_venue(&statement, &digest, &u_hat, share, galois_exp);
        let mut shown: [[Vec<u64>; 2]; CHALLENGES] = Default::default();
        // Only the interpolation uses the even places. A product has at most
        // (ROW + OPENED) + ROW - 1 coefficients and the blind has SHOWN.
        // The even places are a full shifted domain of order PLACES / 2.
        // Commitments and openings still use all PLACES.
        const N: usize = PLACES / 2;
        const _: () = assert!(SHOWN <= N && 2 * ROW + OPENED - 1 <= N);
        let mut evaluations = [0; N];
        for (c, of) in lines.lines.iter().enumerate() {
            for (p, &q) in PRIMES.iter().enumerate() {
                let mut total: Vec<u64> = slot.rows.iter().step_by(2).map(|row| row[SECRET_ROWS + c][p]).collect();
                for (r, line) in of[p].iter().enumerate() {
                    at_places(line, p, &mut evaluations);
                    for ((acc, row), &l) in total.iter_mut().zip(slot.rows.iter().step_by(2)).zip(&evaluations) {
                        *acc = add_mod(*acc, mul(row[r][p], l, p), q);
                    }
                }
                from_places(&mut total, p);
                let mut poly = total;
                debug_assert!(poly[SHOWN..].iter().all(|x| *x == 0));
                poly.truncate(SHOWN);
                shown[c][p] = poly;
            }
        }
        let opened = places(&statement, &shown).into_iter().map(|j| Opened { salt: slot.salts[j], row: slot.rows[j], way: std::array::from_fn(|h| slot.nodes[((PLACES + j) >> h) ^ 1]) });
        Ok(FlowShareProof { slot: root, way: way(&prover.nodes, at), shown, opened: opened.collect() })
    }
}

/// Whether `proof` shows that `share` is its seat's share of `sum`, by that seat's key in `keys`. The share's signature is not looked at here.
pub fn verify_flow_share(keys: &FlowShareKeys, sum: &FlowBatchAggregate, share: &FlowBatchShare, proof: &FlowShareProof) -> bool {
    verify_flow_share_for_venue(keys, sum, share, 1, proof)
}

/// Verify a Galois-derived venue share proof for `σ_{venue_galois_exp(sum.venue_id)}` against the single base `FlowShareKeys`.
pub fn verify_flow_share_venue(keys: &FlowShareKeys, sum: &FlowBatchAggregate, share: &FlowBatchShare, proof: &FlowShareProof) -> bool {
    verify_flow_share_for_venue(keys, sum, share, venue_galois_exp(&sum.venue_id), proof)
}

/// Verify a Galois-derived venue share proof at an explicit odd exponent `galois_exp` against the single base `FlowShareKeys`.
pub fn verify_flow_share_for_venue(
    keys: &FlowShareKeys, sum: &FlowBatchAggregate, share: &FlowBatchShare, galois_exp: u16, proof: &FlowShareProof,
) -> bool {
    if (galois_exp & 1) == 0 {
        return false;
    }
    let (Some(key), Some(at)) = (keys.keys.get(usize::from(share.seat)), keys.slot(share.log_seq)) else { return false };
    let steps = (keys.slots as usize).next_power_of_two().trailing_zeros() as usize;
    let shaped = proof.way.len() == steps && proof.opened.len() == OPENED && proof.shown.as_flattened().iter().zip(PRIMES.iter().cycle()).all(|(s, q)| s.len() == SHOWN && s.iter().all(|x| x < q));
    if !shaped || share.venue_id != sum.venue_id || !canonical(&share.d_share) || sum.u_sum.iter().any(|u| !canonical(u)) || root_of(proof.slot, at, &proof.way) != *key {
        return false;
    }
    let digest = sum.batch_u_digest();
    let u_hat: Vec<_> = sum.u_sum.iter().map(crt_ntt256).collect();
    let statement = statement_for_venue(key, &proof.slot, &digest, share, galois_exp);
    let lines = Lines::of_venue(&statement, &digest, &u_hat, share, galois_exp);
    for (c, shown) in proof.shown.iter().enumerate() {
        for (p, &q) in PRIMES.iter().enumerate() {
            let at_roots = mul_mod(ROW as u64, add_mod(add_mod(shown[p][0], shown[p][ROW], q), shown[p][2 * ROW], q), q);
            if at_roots != lines.sums[c][p] {
                return false;
            }
        }
    }
    places(&statement, &proof.shown).into_iter().zip(&proof.opened).all(|(j, o)| {
        root_of(leaf(&o.salt, &o.row), j, &o.way) == proof.slot
            && (0..2).all(|p| {
                let (q, x) = (PRIMES[p], place(j, p));
                // All lines at this opening share the same powers. At most
                // 64 products below 2^122 fit in each u128 subtotal.
                const _: () = assert!(ROW % 64 == 0);
                let mut powers = [1u64; ROW];
                for i in 1..ROW {
                    powers[i] = mul(powers[i - 1], x, p);
                }
                let evaluate = |line: &[u64; ROW]| {
                    let mut sum = 0;
                    for (a, b) in line.chunks_exact(64).zip(powers.chunks_exact(64)) {
                        let part = a.iter().zip(b).fold(0u128, |acc, (&x, &y)| acc + x as u128 * y as u128);
                        sum = add_mod(sum, (part % q as u128) as u64, q);
                    }
                    sum
                };
                (0..CHALLENGES).all(|c| {
                    let rows = lines.lines[c][p].iter().zip(&o.row).fold(o.row[SECRET_ROWS + c][p], |acc, (line, row)| add_mod(acc, mul(row[p], evaluate(line), p), q));
                    value_at(&proof.shown[c][p], x, p) == rows
                })
            })
    })
}

#[cfg(test)]
mod tests {
    use super::super::flow_curve::{FLOW_DEGREE, FlowOrderSpec, FlowSide, FlowStepSchedule, reconstruct_excess_demand};
    use super::*;

    fn sum_of(venue: Hash, salt: u64) -> FlowBatchAggregate {
        let mut draw = Draw::of(&[b"a sum", &salt.to_le_bytes()]);
        let mut poly = || std::array::from_fn(|_| [draw.below(Q0), draw.below(Q1)]);
        FlowBatchAggregate { venue_id: venue, order_count: 2, u_sum: std::array::from_fn(|_| poly()), w_sum: [[0; 2]; FLOW_DEGREE] }
    }

    #[test]
    fn proof_wire_matches_the_full_domain_prover() {
        let deal = FlowKeyDeal::deal_seeded([7; 32], 4, 3, 0, 0).unwrap();
        let seat = &deal.seat_secrets[2];
        let prover = seat.share_prover(8, 3).unwrap();
        let sum = FlowBatchAggregate {
            venue_id: [5; 32],
            order_count: 2,
            u_sum: std::array::from_fn(|i| {
                std::array::from_fn(|j| {
                    let x = (i * FLOW_DEGREE + j + 1) as u64;
                    [Q0 - 1 - x * 813_173_941_007, x * 179_789_078_993]
                })
            }),
            w_sum: [[0; 2]; FLOW_DEGREE],
        };
        let share = seat.partial_decrypt_in_slot(&prover, &sum, 9).unwrap();
        let wire = seat.prove_share(&prover, &sum, &share).unwrap().to_bytes();
        assert_eq!(wire.len(), 77_545);
        assert_eq!(blake3::hash(&wire).to_hex().as_str(), "76900313f935eef4033d635ec3579c4996f4dafa1ad782de18c72fe1ac6fc6ea");
    }

    #[test]
    fn the_transforms_are_each_others() {
        for (p, &q) in PRIMES.iter().enumerate() {
            assert_eq!(pow_mod(ROW_ROOT[p], ROW as u64 / 2, q), q - 1);
            let mut pairs = Draw::of(&[b"two numbers"]);
            for (a, b) in [(0, 0), (q - 1, q - 1), (q - 1, 1), (q - 1, q - 2), (q / 2, q / 2 + 1)].into_iter().chain((0..10_000).map(|_| (pairs.below(q), pairs.below(q)))) {
                assert_eq!(mul(a, b, p), mul_mod(a, b, q), "{a} * {b}");
            }
            assert_eq!(pow_mod(PLACE_ROOT[p], PLACES as u64 / 2, q), q - 1);
            let mut draw = Draw::of(&[b"a polynomial"]);
            let poly: Vec<u64> = (0..SHOWN).map(|_| draw.below(q)).collect();
            let mut at = [0; PLACES];
            at_places(&poly, p, &mut at);
            for j in [0, 1, 77, PLACES - 1] {
                assert_eq!(at[j], value_at(&poly, place(j, p), p));
            }
            let mut even = [0; PLACES / 2];
            at_places(&poly, p, &mut even);
            assert!(even.iter().eq(at.iter().step_by(2)));
            from_places(&mut even, p);
            assert_eq!(&even[..SHOWN], &poly);
            assert!(even[SHOWN..].iter().all(|&x| x == 0));
            let mut back = at;
            from_places(&mut back, p);
            assert_eq!((&back[..SHOWN], back[SHOWN..].iter().all(|x| *x == 0)), (&poly[..], true));
            // The numbers of a row are its polynomial's values at the roots.
            let mut c = poly[..ROW].to_vec();
            transform(&mut c, p, true);
            for k in [0u64, 3, 255] {
                assert_eq!(value_at(&c, pow_mod(ROW_ROOT[p], k, q), p), poly[k as usize]);
            }
        }
    }

    /// The lines say of the rows what the share's own arithmetic says.
    #[test]
    fn the_lines_are_the_shares_equations() {
        let deal = FlowKeyDeal::deal_seeded([3; 32], 4, 3, 0, 0).unwrap();
        let (seat, sum) = (&deal.seat_secrets[1], sum_of([5; 32], 1));
        let prover = seat.share_prover(6, 2).unwrap();
        let share = seat.partial_decrypt_in_slot(&prover, &sum, 7).unwrap();
        let u_hat: Vec<_> = sum.u_sum.iter().map(crt_ntt256).collect();
        let lines = Lines::of_venue(&[9; 32], &sum.batch_u_digest(), &u_hat, &share, 1);
        let rows = seat.slot_rows(7).unwrap();
        for (c, of) in lines.lines.iter().enumerate() {
            for (p, &q) in PRIMES.iter().enumerate() {
                let mut all = 0;
                for (line, row) in of[p].iter().zip(&rows) {
                    let mut l = *line;
                    transform(&mut l, p, false);
                    all = row.iter().zip(l).fold(all, |acc, (x, l)| add_mod(acc, mul_mod(x[p], l, q), q));
                }
                assert_eq!(all, lines.sums[c][p]);
            }
        }
        // And of another share they say something else.
        let mut other = share.clone();
        other.d_share[200][1] ^= 1;
        assert_ne!(Lines::of_venue(&[9; 32], &sum.batch_u_digest(), &u_hat, &other, 1).sums, lines.sums);
    }

    #[test]
    fn epoch_ref_binds_both_headers_in_order() {
        let deal = FlowKeyDeal::deal_seeded([7; 32], 4, 3, 0, 0).unwrap();
        let keys = FlowShareKeys::deal(&deal, 8, 3).unwrap();
        let flow = deal.epoch_key;
        let epoch = 0x0807_0605_0403_0201_u64;
        let got = keys.epoch_ref(epoch, &flow);

        // Independently frame the label and each of the three strings as the leg reads them.
        let mut bytes = Vec::new();
        for part in [b"solana-squared.flow-epoch/v1".as_slice(), &[1,2,3,4,5,6,7,8], &flow.to_bytes(), &keys.to_bytes()] {
            bytes.extend_from_slice(&(part.len() as u64).to_le_bytes());
            bytes.extend_from_slice(part);
        }
        let mut expected = [0; 32];
        dsig_field::keccak::turboshake256(&bytes, 0x1f, &mut expected);
        assert_eq!(got, expected);
        assert_ne!(got, keys.epoch_ref(epoch + 1, &flow));
        let mut different = flow.clone();
        different.matrix_seed[0] ^= 1;
        assert_ne!(got, keys.epoch_ref(epoch, &different));
        let mut moved = keys.clone();
        moved.first += 1;
        assert_ne!(got, moved.epoch_ref(epoch, &flow));
        let mut swapped = keys;
        swapped.keys.swap(0, 1);
        assert_ne!(got, swapped.epoch_ref(epoch, &flow));
    }

    #[test]
    fn a_share_is_proved_by_its_seats_key_alone() {
        let deal = FlowKeyDeal::deal_seeded([7; 32], 4, 3, 0, 0).unwrap();
        let keys = FlowShareKeys::deal(&deal, 8, 3).unwrap();
        assert_eq!(FlowShareKeys::from_bytes(&keys.to_bytes()), Ok(keys.clone()));
        let provers: Vec<_> = deal.seat_secrets.iter().map(|s| s.share_prover(8, 3).unwrap()).collect();
        assert!(provers.iter().all(|p| p.is_of(&keys)));
        let sum = sum_of([5; 32], 2);
        let share = deal.seat_secrets[2].partial_decrypt_in_slot(&provers[2], &sum, 9).unwrap();
        let proof = deal.seat_secrets[2].prove_share(&provers[2], &sum, &share).unwrap();
        assert!(verify_flow_share(&keys, &sum, &share, &proof));
        assert_eq!(FlowShareProof::from_bytes(&proof.to_bytes()), Ok(proof.clone()));
        assert_eq!(deal.seat_secrets[2].prove_share(&provers[2], &sum, &share), Ok(proof.clone()));

        // Numbers that the seat signs in place of its share: of them it makes no proof, and the proof of its share is none of them.
        let signed = |mut s: FlowBatchShare| {
            let message = flow_share_signing_message(&s.venue_id, s.log_seq, s.seat, &s.d_share);
            s.signature = derive_seat_pubkey_and_sign(&deal.seat_secrets[usize::from(s.seat)].signing_secret, Some(&message)).1;
            s
        };
        let mut garbage = share.clone();
        garbage.d_share.iter_mut().for_each(|c| *c = [c[0] / 2 + 11, c[1] / 3 + 5]);
        let garbage = signed(garbage);
        assert!(!verify_flow_share(&keys, &sum, &garbage, &proof));
        assert_eq!(deal.seat_secrets[2].prove_share(&provers[2], &sum, &garbage), Err(FlowError::ConflictingRelease));
        let mut one_off = share.clone();
        one_off.d_share[0][0] = add_mod(one_off.d_share[0][0], 1, Q0);
        assert!(!verify_flow_share(&keys, &sum, &signed(one_off), &proof));
        // Of another batch, of another sum, under another seat's name, by another window.
        let mut later = share.clone();
        later.log_seq = 10;
        assert!(!verify_flow_share(&keys, &sum, &later, &proof));
        assert!(!verify_flow_share(&keys, &sum_of([5; 32], 3), &share, &proof));
        // The orders' other half is not in a share, and a sum that differs there has the same proof.
        let mut same_u = sum.clone();
        same_u.w_sum[3] = [1, 2];
        assert!(verify_flow_share(&keys, &same_u, &share, &proof));
        let mut posed = share.clone();
        posed.seat = 1;
        assert!(!verify_flow_share(&keys, &sum, &posed, &proof));
        assert!(!verify_flow_share(&FlowShareKeys { first: 9, ..keys.clone() }, &sum, &share, &proof));
        // A proof that was changed anywhere.
        let bytes = proof.to_bytes();
        for at in [39, 41 + 32 * 2 + 8 * 5, 41 + 32 * 2 + 8 * (SHOWN + 1), bytes.len() - 40, bytes.len() - 32 * DEPTH - 8, bytes.len() - 32 * DEPTH - ROWS * 16 - 2] {
            let mut bent = bytes.clone();
            bent[at] ^= 1;
            assert!(FlowShareProof::from_bytes(&bent).is_ok_and(|p| !verify_flow_share(&keys, &sum, &share, &p)), "byte {at}");
        }
        // A slot is good for one batch.
        assert_eq!(deal.seat_secrets[2].partial_decrypt_in_slot(&provers[2], &sum_of([5; 32], 4), 9).map(|_| ()), Err(FlowError::ConflictingRelease));
        assert_eq!(deal.seat_secrets[2].partial_decrypt_in_slot(&provers[2], &sum, 11).map(|_| ()), Err(FlowError::HintUnavailable));
    }

    /// Shares made with the slots' pads open a sum as the others do.
    #[test]
    fn shares_of_a_slot_open_the_sum() {
        let deal = FlowKeyDeal::deal_seeded([8; 32], 4, 3, 0, 0).unwrap();
        let (venue, buy, sell) = ([4; 32], FlowOrderSpec { side: FlowSide::Buy, lot_qty: 9, limit_tick: 70 }, FlowOrderSpec { side: FlowSide::Sell, lot_qty: 6, limit_tick: 40 });
        let orders = [buy, sell].map(|o| FlowStepSchedule::from_limit_order(o).unwrap());
        // The sum of two orders that hide nothing: `u = 0` and `w` the orders' steps, which any shares of the key open.
        let mut w_sum = [[0u64; 2]; FLOW_DEGREE];
        for o in &orders {
            w_sum = super::super::flow_curve::crt_poly_add(&w_sum, &o.scaled_crt_poly());
        }
        let mut sum = sum_of(venue, 5);
        sum.w_sum = w_sum;
        sum.u_sum = [[[0; 2]; FLOW_DEGREE]; FLOW_RANK];
        let shares: Vec<_> = deal.seat_secrets.iter().map(|s| s.partial_decrypt_in_slot(&s.share_prover(3, 1).unwrap(), &sum, 3).unwrap()).collect();
        let demand = reconstruct_excess_demand(&deal.epoch_key, &sum, 3, &shares).unwrap();
        assert_eq!((demand.buy_demand_by_tick[70], demand.buy_demand_by_tick[71], demand.sell_supply_by_tick[39], demand.sell_supply_by_tick[40]), (9, 0, 0, 6));
        assert!(reconstruct_excess_demand(&deal.epoch_key, &sum, 3, &shares[1..]).is_ok());
    }
}
