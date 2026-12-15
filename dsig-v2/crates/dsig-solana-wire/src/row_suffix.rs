//! Suffix of the experimental DRGF1 transcript, after five row variables
//! remain. The verifier must obtain the prior chain and initial scalar from
//! replaying the statement, root and earlier proof. Neither is a proof hint.
//!
//! Hash inputs always use the original polynomial basis. Arithmetic uses
//! Solana's existing Wiedemann tower, whose u64 encoding is different.

use super::{DRAWS, HEIGHT};
use crate::field::{Ext5, GF2_64, PreMulGf64, SlabExt};
use crate::keccak::Keccak256Oracle;
use crate::transcript::sort_distinct_queries;

// gf64_to_wiedemann64(GF2_64(1 << i)) from dsig-binfield/src/tower.rs.
// The regression checks each power and the defining polynomial at X.
#[rustfmt::skip]
const X_POWERS: [u64; 64] = [
    0x0000000000000001, 0x5b65d4f60d630d1a, 0x65a2ed2e35de6562, 0x25d0b75dcd420392,
    0x565f56367a7eab3a, 0x08412cc7a8e2edc4, 0x2185c8cc09639e01, 0xaa33f1afcf630668,
    0x53b7dbdea5accb72, 0x1b3e39e97a563c52, 0x936ff8706ce9a6ff, 0x1b03a13f762c8012,
    0x471c885cf03ce2e0, 0xbf92bca5f8a2c951, 0xd91feaa929361108, 0xec9b364c79637c00,
    0x9b3d015e8137b3e9, 0x62ad7ffcf6883f67, 0xe3c2b6d40ca626de, 0xe74451f31e385871,
    0xd14062018857f993, 0xcf71a6ceeb9025a7, 0x8a663bd45e461aa4, 0x6e78c5f82a377127,
    0x7882d94af0dd2ba8, 0x6c05244fafb5b46b, 0xbafd76ad144af876, 0x51ab84bd9a92478b,
    0xb5306fbb60975055, 0x634a242741f130e8, 0xf2a0aff31fa11b6f, 0xa6efc052f350a25a,
    0xbda3d9717dc49949, 0x375574138fca4bee, 0x05dd7a86efb14b6e, 0x401d28e18cd69670,
    0x1e9a31335fd3f240, 0xeba85943733c9455, 0xd2cdcca390f7970d, 0xb66f809960a64b91,
    0x0ba4dbcb051e6fa2, 0xbbd960508e33cc68, 0xb134819f0bdc59cf, 0x57b93bc20ace91e4,
    0xe19f9de5514b179c, 0x1a00be8d20e29587, 0xccfb3d66b36a976a, 0x174109125f21ea0f,
    0x07a0cc42d9d572f5, 0xf17408e8dd2972fb, 0x71dad9568e7f5ef5, 0x8b991b5fd417e29e,
    0x2de8f02d14394ca7, 0x609ce8082978e385, 0x3d728e6e8f0f700b, 0x42a88bacfa6bab96,
    0x319871ed4d5b5396, 0xc2d0bcaa0805bee9, 0x1ccb0c96877c68aa, 0x550643e5eddf4232,
    0x86fcf1a7fde31ef7, 0x3435b0622369d0d8, 0x8511ab4966fe7857, 0x8fcfb97d99e6a363,
];

// Invert the GF(2)-linear basis change once at compile time.
const fn inverse_basis(mut basis: [u64; 64]) -> [u64; 64] {
    let mut inv = [0; 64];
    let mut i = 0;
    while i < 64 {
        inv[i] = 1 << i;
        i += 1;
    }
    let mut i = 0;
    while i < 64 {
        let mut pivot = i;
        while (basis[pivot] >> i) & 1 == 0 {
            pivot += 1;
        }
        basis.swap(i, pivot);
        inv.swap(i, pivot);
        let mut j = 0;
        while j < 64 {
            if j != i && (basis[j] >> i) & 1 != 0 {
                basis[j] ^= basis[i];
                inv[j] ^= inv[i];
            }
            j += 1;
        }
        i += 1;
    }
    inv
}

const fn byte_table(basis: [u64; 64]) -> [u8; TABLE_BYTES] {
    let mut table = [0; TABLE_BYTES];
    let mut j = 0;
    while j < 8 {
        let mut row = [0u64; 256];
        let mut v = 1usize;
        while v < 256 {
            row[v] = row[v & (v - 1)] ^ basis[8 * j + v.trailing_zeros() as usize];
            let bytes = row[v].to_le_bytes();
            let mut i = 0;
            while i < 8 {
                table[(256 * j + v) * 8 + i] = bytes[i];
                i += 1;
            }
            v += 1;
        }
        j += 1;
    }
    table
}

static TO_TOWER: [u8; TABLE_BYTES] = byte_table(X_POWERS);
static TO_WIRE: [u8; TABLE_BYTES] = byte_table(inverse_basis(X_POWERS));

/// Map one polynomial-basis u64 into the Solana tower.
pub fn tower_word(word: u64) -> u64 {
    mult8(word, &TO_TOWER)
}

/// Recover the wire u64 after decoding a missing symbol.
pub fn wire_word(word: u64) -> u64 {
    mult8(word, &TO_WIRE)
}

/// The four lowest subspace coordinates repeat 1,140, 570, 285 and 140
/// times respectively at each position. Each is a binary-linear map, like the
/// wire conversion above. Generate its 2 KiB nibble table by tower
/// doubling. Multiplying by X_i adds 2^i to a basis index whose bit i
/// is clear. Every row must have its zero slot pre-initialized.
#[inline(never)]
fn prepare_table(t: &mut [[u64; 16]; 16], x: u64) {
    use crate::field::{mul_x0_u64, mul_x1_u64, mul_x2_u64, mul_x3_u64, mul_x4_u64, mul_x5_u64};
    t[0][1] = x;
    macro_rules! double {
        ($n:literal,$f:ident) => {
            for i in 0..$n {
                t[$n + i][1] = $f(t[i][1]);
            }
        };
    }
    double!(1, mul_x2_u64);
    double!(2, mul_x3_u64);
    double!(4, mul_x4_u64);
    double!(8, mul_x5_u64);
    for row in t {
        let a = row[1];
        let b = mul_x0_u64(a);
        let c = mul_x1_u64(a);
        let d = mul_x0_u64(c);
        row[2] = b;
        row[3] = a ^ b;
        for i in 0..4 {
            row[i + 4] = row[i] ^ c;
            row[i + 8] = row[i] ^ d;
            row[i + 12] = row[i] ^ c ^ d;
        }
    }
}

// Expand the four most reused 4-bit maps into 8-bit maps.
// Each table is overwritten completely before use. The layout permits
// unaligned account slices and never requires a 16 KiB stack object.
const TABLE_BYTES: usize = 8 * 256 * 8;
#[inline(never)]
fn table8(out: &mut [u8; TABLE_BYTES], x: u64) {
    let mut table = [[0u64; 16]; 16];
    prepare_table(&mut table, x);
    for (b, row) in out.as_chunks_mut::<2048>().0.iter_mut().enumerate() {
        let lo = &table[2 * b];
        let hi = &table[2 * b + 1];
        for (r, &h) in row.as_chunks_mut::<128>().0.iter_mut().zip(hi) {
            for (word, &l) in r.as_chunks_mut::<8>().0.iter_mut().zip(lo) {
                word.copy_from_slice(&(h ^ l).to_le_bytes());
            }
        }
    }
}

#[inline(never)]
fn mult8(w: u64, t: &[u8; TABLE_BYTES]) -> u64 {
    let mut sum = 0;
    for (r, byte) in t.as_chunks::<2048>().0.iter().zip(w.to_le_bytes()) {
        sum ^= u64::from_le_bytes(r.as_chunks::<8>().0[byte as usize]);
    }
    sum
}

// The first fold always multiplies an original odd coefficient. Load
// each byte directly from Y instead of extracting it from a packed u64.
#[inline(never)]
fn bytes8(w: &[u8; 8], table: &[u8; TABLE_BYTES]) -> u64 {
    let mut sum = 0;
    for (r, &v) in table.as_chunks::<2048>().0.iter().zip(w) {
        sum ^= u64::from_le_bytes(r.as_chunks::<8>().0[v as usize]);
    }
    sum
}
/// Lift each coefficient separately. Both bases use Y^5 + Y^2 + 1.
pub fn tower_element(wire: &[u8; 40]) -> Ext5 {
    Ext5(Ext5::from_bytes(wire).0.map(tower_word))
}

/// Project one expanded column into the local tower. Compare the result
/// against an independent evaluation of Y before accepting the opening.
pub fn contract(weights: &[Ext5; 32], column: &super::Column) -> Ext5 {
    let mut sum = Ext5::ZERO;
    for (weight, word) in weights.iter().zip(column.as_chunks::<8>().0) {
        sum ^= weight.mul_gf64(GF2_64(tower_word(u64::from_le_bytes(*word))));
    }
    sum
}

/// Split the projection, sumcheck pairs and previous 64-byte chain to
/// absorb account-backed slices without a contiguous 18 KiB buffer.
fn draw(h: &impl Keccak256Oracle, frame: &mut [u8; 72], a: &[u8], b: &[u8]) {
    frame[0] = 4;
    let low = h.keccak256_slices(&[frame, a, b]);
    frame[0] = 5;
    let high = h.keccak256_slices(&[frame, a, b]);
    frame[8..40].copy_from_slice(&low);
    frame[40..72].copy_from_slice(&high);
}

/// Sampled indices and five extension challenges (in tower coordinates).
pub struct Draws<'a> {
    projection: &'a [u8; 456 * 40],
    pub point: [Ext5; 5],
    pub terminal_scalar: Ext5,
    positions: [u32; DRAWS],
    count: usize,
}

impl Draws<'_> {
    pub fn positions(&self) -> &[u32] {
        &self.positions[..self.count]
    }

    /// Check Y against verifier-derived weights in the original 512-slot
    /// layout. The 56 omitted slots at 72..128 have coefficient zero.
    /// Reuse caller-owned scratch (18,240 bytes) to avoid converting Y
    /// again at every point. Keep this buffer off the SBF stack.
    pub fn check_scalar<'a>(
        &self,
        scratch: &'a mut [Ext5; 456],
        mut weight: impl FnMut(usize) -> Ext5,
    ) -> Option<Projection<'a>> {
        let mut sum = Ext5::ZERO;
        for (j, coeff) in self.projection.as_chunks::<40>().0.iter().enumerate() {
            let slot = if j < 72 { j } else { j + 56 };
            scratch[j] = tower_element(coeff);
            sum ^= scratch[j] * weight(slot);
        }
        (self.terminal_scalar == sum).then(|| Projection::new(scratch))
    }

    /// Fill caller-owned scratch, so the 1,280-byte result can reside off-stack.
    pub fn row_weights(&self, out: &mut [Ext5; 32]) {
        out[0] = Ext5::ONE;
        for (i, &r) in self.point.iter().enumerate() {
            let width = 1 << i;
            for j in 0..width {
                let x = out[j] * r;
                out[j] ^= x;
                out[width + j] = x;
            }
        }
    }
}

/// The host pins this choice independently of the opening. Both wire experiments
/// use the same 18-bit grind and 48-byte digests, including Everyday80.
#[derive(Clone, Copy, Debug)]
pub enum Schedule {
    Everyday80,
    Standard128,
}

/// Replay the 5 row rounds, absorb Y and nonce, enforce the grind and
/// deduplicate the scheduled draws. The chain starts with two words consumed.
pub fn sample<'a>(
    h: &impl Keccak256Oracle,
    schedule: Schedule,
    prior_chain: &[u8; 64],
    mut claim: Ext5,
    rounds: &[[u8; 80]; 5],
    projection: &'a [u8; 456 * 40],
    nonce: &[u8; 8],
) -> Option<Draws<'a>> {
    let mut frame = [0; 72];
    frame[..8].copy_from_slice(b"\x04\x00\x02DRGF1");
    frame[8..].copy_from_slice(prior_chain);
    let mut point = [Ext5::ZERO; 5];
    for (x, pair) in point.iter_mut().zip(rounds) {
        draw(h, &mut frame, pair, &[]);
        *x = tower_element(frame[8..48].try_into().unwrap());
        let [lo, hi] = pair.as_chunks::<40>().0 else {
            unreachable!()
        };
        let c2 = tower_element(hi);
        claim = tower_element(lo) ^ (*x * (claim ^ c2 ^ (*x * c2)));
        frame[2] = 5;
    }
    draw(h, &mut frame, projection, nonce);
    const MASK: u32 = (1 << HEIGHT) - 1;
    let word =
        |b: &[u8; 72], at: usize| u32::from_le_bytes(b[at..at + 4].try_into().unwrap()) & MASK;
    if word(&frame, 8) != 0 {
        return None;
    }
    let mut positions = [0u32; DRAWS];
    let n = match schedule {
        Schedule::Everyday80 => 42,
        Schedule::Standard128 => DRAWS,
    };
    for (i, pos) in positions[..n].iter_mut().enumerate() {
        let offset = (i + 1) % 8;
        if offset == 0 {
            frame[2] = 8;
            draw(h, &mut frame, &[], &[]);
        }
        *pos = word(&frame, 8 + offset * 8);
    }
    let count = sort_distinct_queries(&mut positions[..n], 1 << HEIGHT);
    Some(Draws {
        projection,
        terminal_scalar: claim,
        point,
        positions,
        count,
    })
}

// Multiply modulo X^64+X^4+X^3+X+1 in the original wire basis.
const fn pmul(mut x: u64, mut y: u64) -> u64 {
    let mut z = 0;
    while y != 0 {
        if y & 1 != 0 {
            z ^= x;
        }
        x = (x << 1) ^ ((x >> 63) * 0x1b);
        y >>= 1;
    }
    z
}
// Subspaces::coset(23, 14). Each normalization x ↦ (x²+x)/b is
// binary-linear. Transform the fixed coset shift (bit 23) and all
// 18 possible address bits (5..23) once, rather than rebuilding
// inverses for every opening and walking 13 recurrences per query.
// Earlier basis elements have already been killed at each step.
const fn coset() -> [[u64; 9]; 19] {
    let mut images = [[0; 9]; 19];
    let mut x = [0u64; 24];
    let mut j = 0;
    while j < 24 {
        x[j] = 1 << j;
        j += 1;
    }
    let mut i = 0;
    while i < 13 {
        let b = x[i + 1];
        let b = pmul(b, b) ^ b;
        // Inversion via b^(2^64 - 2).
        assert!(b != 0);
        let mut inv = b;
        let mut k = 1;
        while k < 63 {
            inv = pmul(pmul(inv, inv), b);
            k += 1;
        }
        inv = pmul(inv, inv);
        j = i + 1;
        while j < 24 {
            x[j] = pmul(pmul(x[j], x[j]) ^ x[j], inv);
            if i >= 4 {
                let mut y = x[j];
                let mut z = 0;
                while y != 0 {
                    z ^= X_POWERS[y.trailing_zeros() as usize];
                    y &= y - 1;
                }
                images[j - 5][i - 4] = z;
            }
            j += 1;
        }
        i += 1;
    }
    images
}
static COSET: [[u64; 9]; 19] = coset();

/// Checked coefficients, converted once into tower coordinates.
pub struct Projection<'a> {
    coeffs: &'a [Ext5; 456],
}

impl<'a> Projection<'a> {
    fn new(coeffs: &'a [Ext5; 456]) -> Self {
        Self { coeffs }
    }

    /// Evaluate the projection directly, with no quotient or supplied claims.
    /// The first five dimensions are already folded into the 32-row selector.
    pub fn at(&self, position: u32) -> Option<Ext5> {
        let point = Self::coordinates(position)?;
        Some(Self::evaluate(
            &point,
            |i| self.coeffs[i],
            |i| self.coeffs[i + 1].mul_gf64(point[0]),
            |a| a.mul_gf64(point[1]),
            |a| a.mul_gf64(point[2]),
            |a| a.mul_gf64(point[3]),
        ))
    }

    fn coordinates(position: u32) -> Option<[GF2_64; 9]> {
        if position >= 1 << HEIGHT {
            return None;
        }
        let mut out = COSET[18];
        for i in 0..HEIGHT {
            if position >> i & 1 != 0 {
                for j in 0..9 {
                    out[j] ^= COSET[i][j];
                }
            }
        }
        Some(out.map(GF2_64))
    }

    #[inline(never)]
    fn at_staged(position: u32, coefficients: &[u8], tables: &mut [u8]) -> Option<Ext5> {
        let point = Self::coordinates(position)?;
        let [low, mid, top, fourth] = tables.as_chunks_mut::<TABLE_BYTES>().0 else {
            return None;
        };
        table8(low, point[0].0);
        table8(mid, point[1].0);
        table8(top, point[2].0);
        table8(fourth, point[3].0);
        Some(Self::evaluate(
            &point,
            |i| Ext5::read_le(coefficients, i * 40),
            |i| {
                Ext5(
                    coefficients.as_chunks::<40>().0[i + 1]
                        .as_chunks::<8>()
                        .0
                        .first_chunk::<5>()
                        .unwrap()
                        .map(|w| bytes8(&w, low)),
                )
            },
            |a| Ext5(a.0.map(|limb| mult8(limb, mid))),
            |a| Ext5(a.0.map(|limb| mult8(limb, top))),
            |a| Ext5(a.0.map(|limb| mult8(limb, fourth))),
        ))
    }

    #[inline(never)]
    fn evaluate(
        point: &[GF2_64; 9],
        coeff: impl Fn(usize) -> Ext5,
        low: impl Fn(usize) -> Ext5,
        mid: impl Fn(Ext5) -> Ext5,
        top: impl Fn(Ext5) -> Ext5,
        fourth: impl Fn(Ext5) -> Ext5,
    ) -> Ext5 {
        // Every trailing one closes a completed pair of equal-sized
        // subtrees. 456 leaves leave blocks of sizes 256, 128, 64, 8.
        let pre = core::array::from_fn::<_, 5, _>(|j| PreMulGf64::new(point[j + 4]));
        let multiply = |v: Ext5, j: usize| Ext5(v.0.map(|limb| pre[j - 4].mul_u64(limb)));
        let mut left = [Ext5::ZERO; 9];
        let pair = |i| coeff(i) ^ low(i);
        let four = |i| pair(i) ^ mid(pair(i + 2));
        for i in 0..57usize {
            let mut value = four(8 * i) ^ top(four(8 * i + 4));
            let merges = i.trailing_ones() as usize;
            if merges > 0 {
                value = left[3] ^ fourth(value);
            }
            for j in 4..merges + 3 {
                value = left[j] ^ multiply(value, j);
            }
            left[merges + 3] = value;
        }
        let mut tail = left[3];
        for j in 6..=8 {
            tail = left[j] ^ multiply(tail, j);
        }
        tail
    }
}

/// First five independent columns of the row selector. Store only the 5×5
/// row operations, rather than reducing a full 5×37 augmented matrix.
struct Decoder {
    pivots: [usize; 5],
    inverse: [[GF2_64; 5]; 5],
}

impl Decoder {
    fn apply(&self, x: Ext5) -> [GF2_64; 5] {
        self.inverse.map(|row| {
            row.iter()
                .zip(x.0)
                .fold(GF2_64::ZERO, |sum, (&a, b)| sum ^ a * GF2_64(b))
        })
    }

    fn new(weights: &[Ext5; 32]) -> Option<Self> {
        let mut d = Self {
            pivots: [0; 5],
            inverse: [[GF2_64::ZERO; 5]; 5],
        };
        for i in 0..5 {
            d.inverse[i][i] = GF2_64::ONE;
        }
        let mut rank = 0;
        for (i, &w) in weights.iter().enumerate() {
            let mut image = d.apply(w);
            let Some(p) = (rank..5).find(|&j| image[j] != GF2_64::ZERO) else {
                continue;
            };
            image.swap(rank, p);
            d.inverse.swap(rank, p);
            let scale = image[rank].inverse();
            let lead = d.inverse[rank].map(|x| x * scale);
            d.inverse[rank] = lead;
            for (j, row) in d.inverse.iter_mut().enumerate() {
                if j != rank && image[j] != GF2_64::ZERO {
                    for (x, y) in row.iter_mut().zip(lead) {
                        *x ^= image[j] * y;
                    }
                }
            }
            d.pivots[rank] = i;
            rank += 1;
            if rank == 5 {
                return Some(d);
            }
        }
        None
    }

    fn recover(&self, weights: &[Ext5; 32], mut target: Ext5, sent: &[u8; 216]) -> super::Column {
        let mut output = [0; 256];
        let mut omitted = 0;
        for (i, &weight) in weights.iter().enumerate() {
            if self.pivots.get(omitted) == Some(&i) {
                omitted += 1;
                continue;
            }
            let word = sent.as_chunks::<8>().0[i - omitted];
            output[8 * i..8 * i + 8].copy_from_slice(&word);
            target ^= weight.mul_gf64(GF2_64(tower_word(u64::from_le_bytes(word))));
        }
        for (i, x) in self.pivots.into_iter().zip(self.apply(target)) {
            output[8 * i..8 * i + 8].copy_from_slice(&wire_word(x.0).to_le_bytes());
        }
        output
    }
}

/// Caller-pinned boundary of the row sumcheck. The chain, root, scalar and
/// weight evaluator must come from the verifier's earlier claim reductions.
pub struct Boundary {
    pub schedule: Schedule,
    pub root: crate::keccak::Digest48,
    pub prior_chain: [u8; 64],
    pub scalar: Ext5,
}

/// Check a raw BinPcs suffix starting with the count of five sumcheck pairs
/// and ending after the zero canopy count. No expanded columns or quotient
/// hints. Supply the two scratch arrays in caller storage, off the SBF stack.
/// This portable reference does not schedule individual Solana cranks.
pub fn verify_compressed(
    h: &impl Keccak256Oracle,
    boundary: &Boundary,
    bytes: &[u8],
    coeffs: &mut [Ext5; 456],
    weights: &mut [Ext5; 32],
    mut weight: impl FnMut(&[Ext5; 5], usize) -> Ext5,
) -> Option<()> {
    let raw = parse(bytes)?;
    let draws = raw.sample(h, boundary)?;
    let packed = raw.packed;
    let siblings = raw.siblings;
    let projection = draws.check_scalar(coeffs, |i| weight(&draws.point, i))?;
    draws.row_weights(weights);
    let decoder = Decoder::new(weights)?;
    super::verify(
        h,
        &boundary.root,
        draws.positions(),
        siblings,
        |i, position| Some(decoder.recover(weights, projection.at(position)?, &packed[i])),
    )
    .then_some(())
}

struct Raw<'a> {
    rounds: &'a [[u8; 80]; 5],
    y: &'a [u8; 456 * 40],
    nonce: &'a [u8; 8],
    packed: &'a [[u8; 216]],
    siblings: &'a [[u8; 48]],
}

impl<'a> Raw<'a> {
    fn sample(&self, h: &impl Keccak256Oracle, boundary: &Boundary) -> Option<Draws<'a>> {
        let draws = sample(
            h,
            boundary.schedule,
            &boundary.prior_chain,
            boundary.scalar,
            self.rounds,
            self.y,
            self.nonce,
        )?;
        (self.packed.len() == draws.count).then_some(draws)
    }
}

fn parse(mut bytes: &[u8]) -> Option<Raw<'_>> {
    fn take<'a, const N: usize>(input: &mut &'a [u8]) -> Option<&'a [u8; N]> {
        let (value, rest) = input.split_first_chunk()?;
        *input = rest;
        Some(value)
    }
    fn count(input: &mut &[u8]) -> Option<usize> {
        usize::try_from(u64::from_le_bytes(*take(input)?)).ok()
    }
    if count(&mut bytes)? != 5 {
        return None;
    }
    let rounds = take::<400>(&mut bytes)?
        .as_chunks::<80>()
        .0
        .try_into()
        .ok()?;
    if count(&mut bytes)? != 0 || count(&mut bytes)? != 0 || count(&mut bytes)? != 456 {
        return None;
    }
    let y = take(&mut bytes)?;
    if count(&mut bytes)? != 1 {
        return None;
    }
    let words = count(&mut bytes)?;
    if words == 0 || words > DRAWS * 27 || words % 27 != 0 {
        return None;
    }
    let (packed, mut bytes) = bytes.split_at_checked(words * 8)?;
    let packed = packed.as_chunks::<216>().0;
    if count(&mut bytes)? != 0 {
        return None;
    }
    let n = count(&mut bytes)?;
    let (siblings, mut bytes) = bytes.split_at_checked(n.checked_mul(48)?)?;
    let nonce = take(&mut bytes)?;
    if count(&mut bytes)? != 0 || !bytes.is_empty() {
        return None;
    }

    Some(Raw {
        rounds,
        y,
        nonce,
        packed,
        siblings: siblings.as_chunks::<48>().0,
    })
}

// A stage stores the converted projection once. There are no per-query
// columns in the continuation, just one pending digest per level.
const POINT: usize = 8;
const CLAIM: usize = POINT + 5 * 40;
const Y: usize = CLAIM + 40;
const WEIGHTS: usize = Y + 456 * 40;
const POSITIONS: usize = WEIGHTS + 32 * 40;
const INVERSE: usize = POSITIONS + 4 * DRAWS;
const TREE: usize = INVERSE + 25 * 8;
/// 21,096 persistent bytes plus 65,536 temporary bytes for the four
/// multiplication tables, reusing earlier verification scratch.
pub const SCRATCH_BYTES: usize = TREE + super::FRONTIER_BYTES + 4 * TABLE_BYTES;
const PER_CRANK: usize = 5;

/// Read after a successful suffix crank. The terminal check consumes both
/// this point and the projection with the same original 56-slot omission.
pub fn point(scratch: &[u8]) -> [Ext5; 5] {
    core::array::from_fn(|i| Ext5::read_le(scratch, POINT + 40 * i))
}

/// Thirty-two little-endian tower elements derived from the row challenges.
pub fn weights(scratch: &[u8]) -> &[u8] {
    &scratch[WEIGHTS..POSITIONS]
}

pub fn terminal_scalar(scratch: &[u8]) -> Ext5 {
    Ext5::read_le(scratch, CLAIM)
}

/// Little-endian tower coordinates. The first 72 entries are columns 0..72
/// and the remainder are 128..512.
pub fn projection(scratch: &[u8]) -> &[u8] {
    &scratch[Y..WEIGHTS]
}

#[inline(never)]
fn initialize(
    h: &impl Keccak256Oracle,
    boundary: &Boundary,
    raw: &Raw<'_>,
    s: &mut [u8],
) -> Option<()> {
    let draws = raw.sample(h, boundary)?;
    super::init_frontier(&mut s[TREE..], draws.positions(), raw.siblings.len())?;
    for (i, pos) in draws.positions().iter().enumerate() {
        let off = POSITIONS + 4 * i;
        s[off..off + 4].copy_from_slice(&pos.to_le_bytes());
    }
    for (i, &x) in draws.point.iter().enumerate() {
        x.write_le(s, POINT + 40 * i);
    }
    draws.terminal_scalar.write_le(s, CLAIM);
    for (i, word) in raw.y.as_chunks::<40>().0.iter().enumerate() {
        tower_element(word).write_le(s, Y + 40 * i);
    }
    let mut weights = [Ext5::ZERO; 32];
    draws.row_weights(&mut weights);
    for (i, &w) in weights.iter().enumerate() {
        w.write_le(s, WEIGHTS + 40 * i);
    }
    let decoder = Decoder::new(&weights)?;
    s[3..8].copy_from_slice(&decoder.pivots.map(|i| i as u8));
    for (slot, x) in s[INVERSE..TREE]
        .chunks_exact_mut(8)
        .zip(decoder.inverse.iter().flatten())
    {
        slot.copy_from_slice(&x.to_bytes());
    }
    s[0] = 1;
    s[1] = 0;
    s[2] = draws.count as u8;
    Some(())
}

#[inline(never)]
fn advance(
    h: &impl Keccak256Oracle,
    boundary: &Boundary,
    raw: &Raw<'_>,
    s: &mut [u8],
) -> Option<bool> {
    let (s, frontier) = s.split_at_mut(TREE);
    let (frontier, tables) = frontier.split_at_mut(super::FRONTIER_BYTES);
    let first = usize::from(s[1]);
    let count = usize::from(s[2]);
    if first >= count || count != raw.packed.len() {
        return None;
    }
    let read = |off: usize| GF2_64::from_bytes(s[off..off + 8].try_into().unwrap());
    let decoder = Decoder {
        pivots: core::array::from_fn(|i| s[3 + i] as usize),
        inverse: core::array::from_fn(|i| {
            core::array::from_fn(|j| read(INVERSE + 8 * (5 * i + j)))
        }),
    };

    let weights = core::array::from_fn(|i| Ext5::read_le(s, WEIGHTS + 40 * i));
    let position = |i: usize| {
        let off = POSITIONS + 4 * i;
        u32::from_le_bytes(s[off..off + 4].try_into().unwrap())
    };
    // The first call also pays for the transcript and basis conversion.
    let batch = if first == 0 { 3 } else { PER_CRANK };
    let end = (first + batch).min(count);
    for i in first..end {
        let pos = position(i);
        let value = Projection::at_staged(pos, projection(s), tables)?;
        let column = decoder.recover(&weights, value, &raw.packed[i]);
        let next = (i + 1 < count).then(|| position(i + 1));
        super::push_column(h, frontier, raw.siblings, pos, next, &column)?;
    }
    s[1] = end as u8;
    if end == count {
        if frontier[super::LEFT..super::LEFT + 48] != boundary.root {
            return None;
        }
        s[0] = 2;
        return Some(true);
    }
    Some(false)
}

/// One bounded step. Start with zeroed program-owned scratch and freeze
/// boundary and bytes across all steps. Any failure must abort the stage
/// or roll back the step. Success authenticates reconstructed leaves and
/// passes the nonce check. The caller must still check the terminal scalar
/// against independently derived weights using the same point and Y.
pub fn crank(
    h: &impl Keccak256Oracle,
    boundary: &Boundary,
    bytes: &[u8],
    scratch: &mut [u8],
) -> Option<bool> {
    let s = scratch.get_mut(..SCRATCH_BYTES)?;
    let raw = parse(bytes)?;
    match s[0] {
        0 => {
            initialize(h, boundary, &raw, s)?;
            advance(h, boundary, &raw, s)
        }
        1 => advance(h, boundary, &raw, s),
        _ => None,
    }
}

#[test]
fn projected_coordinates_match_subspace_recurrence() {
    // Both sides are affine functions of the address. The affine
    // offset and all basis vectors determine every sampled point.
    let mut scales = [GF2_64::ZERO; 13];
    for j in 0..13 {
        let mut x = GF2_64(X_POWERS[j + 1]);
        for &scale in &scales[..j] {
            x = (x.square() ^ x) * scale;
        }
        scales[j] = (x.square() ^ x).inverse();
    }
    for index in [0, (1 << HEIGHT) - 1]
        .into_iter()
        .chain((0..HEIGHT).map(|i| 1 << i))
    {
        let mut x = GF2_64(tower_word((1 << 23) | (u64::from(index) << 5)));
        let point = Projection::coordinates(index).unwrap();
        for (k, &scale) in scales.iter().enumerate() {
            x = (x.square() ^ x) * scale;
            if k >= 4 {
                assert_eq!(point[k - 4], x);
            }
        }
    }
    assert!(Projection::coordinates(1 << HEIGHT).is_none());
}
