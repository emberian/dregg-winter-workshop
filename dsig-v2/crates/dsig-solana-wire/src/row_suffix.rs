//! Suffix of the experimental DRGF1 transcript, after five row variables
//! remain. The verifier must obtain the prior chain and initial scalar from
//! replaying the statement, root and earlier proof. Neither is a proof hint.
//!
//! Hash inputs always use the original polynomial basis. Arithmetic uses
//! Solana's existing Wiedemann tower, whose u64 encoding is different.

use super::{DRAWS, HEIGHT};
use crate::field::{Ext5, GF2_64};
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

const fn nibble_table(basis: [u64; 64]) -> [[u64; 16]; 16] {
    let mut table = [[0; 16]; 16];
    let mut j = 0;
    while j < 16 {
        let mut v = 1usize;
        while v < 16 {
            table[j][v] = table[j][v & (v - 1)] ^ basis[4 * j + v.trailing_zeros() as usize];
            v += 1;
        }
        j += 1;
    }
    table
}

static TO_TOWER: [[u64; 16]; 16] = nibble_table(X_POWERS);
static TO_WIRE: [[u64; 16]; 16] = nibble_table(inverse_basis(X_POWERS));

/// Map one polynomial-basis u64 into the Solana tower.
pub fn tower_word(word: u64) -> u64 {
    convert(word, &TO_TOWER)
}

/// Recover the wire u64 after decoding a missing symbol.
pub fn wire_word(word: u64) -> u64 {
    convert(word, &TO_WIRE)
}

fn convert(word: u64, table: &[[u64; 16]; 16]) -> u64 {
    let mut result = 0;
    for (i, row) in table.iter().enumerate() {
        result ^= row[((word >> (4 * i)) & 15) as usize];
    }
    result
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

/// Checked coefficients and normalized novel-basis subspace scales.
pub struct Projection<'a> {
    coeffs: &'a [Ext5; 456],
    scales: [GF2_64; 13],
}

impl<'a> Projection<'a> {
    fn new(coeffs: &'a [Ext5; 456]) -> Self {
        // Subspaces::coset(23, 14) in the equivalent tower coordinates.
        // Each step maps x to (x²+x)/b where b is the transformed next
        // basis element. Compute its inverse just once per projection.
        let mut scales = [GF2_64::ZERO; 13];
        for j in 0..13 {
            let mut x = GF2_64(X_POWERS[j + 1]);
            for &scale in &scales[..j] {
                x = (x.square() ^ x) * scale;
            }
            scales[j] = (x.square() ^ x).inverse();
        }
        Self { coeffs, scales }
    }

    /// Evaluate the projection directly, with no quotient or supplied claims.
    /// The first five dimensions are already folded into the 32-row selector.
    pub fn at(&self, position: u32) -> Option<Ext5> {
        if position >= (1 << HEIGHT) {
            return None;
        }
        let mut x = GF2_64(tower_word((1 << 23) | (u64::from(position) << 5)));
        for &scale in &self.scales[..5] {
            x = (x.square() ^ x) * scale;
        }
        let mut point = [x; 9];
        for j in 1..9 {
            x = (x.square() ^ x) * self.scales[j + 4];
            point[j] = x;
        }

        // Every trailing one closes a completed pair of equal-sized
        // subtrees. 456 leaves leave blocks of sizes 256, 128, 64, 8.
        let mut left = [Ext5::ZERO; 9];
        for (i, &coeff) in self.coeffs.iter().enumerate() {
            let mut value = coeff;
            let merges = i.trailing_ones() as usize;
            for j in 0..merges {
                value = left[j] ^ value.mul_gf64(point[j]);
            }
            left[merges] = value;
        }
        let mut tail = left[3];
        for j in 6..=8 {
            tail = left[j] ^ tail.mul_gf64(point[j]);
        }
        Some(tail)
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
    mut bytes: &[u8],
    coeffs: &mut [Ext5; 456],
    weights: &mut [Ext5; 32],
    mut weight: impl FnMut(&[Ext5; 5], usize) -> Ext5,
) -> Option<()> {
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
    let draws = sample(
        h,
        boundary.schedule,
        &boundary.prior_chain,
        boundary.scalar,
        rounds,
        y,
        nonce,
    )?;
    if packed.len() != draws.positions().len() {
        return None;
    }
    let projection = draws.check_scalar(coeffs, |i| weight(&draws.point, i))?;
    draws.row_weights(weights);
    let decoder = Decoder::new(weights)?;
    super::verify(
        h,
        &boundary.root,
        draws.positions(),
        siblings.as_chunks::<48>().0,
        |i, position| Some(decoder.recover(weights, projection.at(position)?, &packed[i])),
    )
    .then_some(())
}
