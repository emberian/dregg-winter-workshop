//! Parameters, column names, the initial memory and the error type.

use dsig_binfield::poly::mle_eval_gf64;
use dsig_binfield::wire::{COUNT_BYTES, Reader, Writer};
use dsig_binfield::merkle::DigestWidth;
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinExt, BinTranscript, ChallengeField, GF2_64};

/// Largest supported one-hot digit width (a digit column has `2^width` bits per cycle).
pub const MAX_DIGIT_BITS: usize = 12;

/// Lane variables of a word column: a word is `2^6` bits.
pub const LANE_VARS: usize = 6;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TwistError {
    /// The parameters are outside the supported range.
    Params(&'static str),
    /// A witness, an initial memory or a proof does not have the shape the parameters fix.
    Shape,
    /// A trace names a cell outside the memory.
    Address,
    /// A round of the address-and-cycle sum-check, or its final evaluation, is inconsistent.
    MainSumcheck,
    /// A round of the cycle sum-check, or its final evaluation, is inconsistent.
    CycleSumcheck,
    /// The lane reduction is inconsistent.
    LaneSumcheck,
    /// The zero-knowledge prover refuses: the blinding functionals of the increment column do
    /// not span, or a blinding coordinate is zero (`notes/twist.md` 8.3, [`crate::zk`]). This
    /// costs completeness, never hiding.
    BlindingSpan,
}

/// `K = 2^log_k` cells, `T = 2^log_t` cycles, and the split of an address into digits
/// (`digits[i]` bits each, low digit first, summing to `log_k`).
///
/// With `shared`, a cycle is one access: it reads cell `ra` and writes `rv + inc` back to the
/// same cell (a load has `inc = 0`). The write address is the read address and the written
/// value is virtual, so identity (W) is identity (R) and drops out; the committed columns are
/// the read digits and the increments ([`TwistParams::columns`]), and the read value and the
/// binary address bits are claims for the consumer's own columns
/// ([`TwistParams::external_columns`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TwistParams {
    pub log_k: usize,
    pub log_t: usize,
    pub digits: Vec<usize>,
    pub shared: bool,
    /// With [`TwistParams::shared`]: a cycle is a port of `2^port_vars` consecutive words from one
    /// base address (at most the low digit's radix); `0` is one word.
    pub port_vars: usize,
    /// Whether the digits are tied to binary address bits of the consumer's ([`ColumnId::RaBit`]). Without
    /// ([`TwistParams::without_links`], one address per cycle only) the consumer ties its own address
    /// to the digits from the claims on their indicators at `r_6` ([`ColumnId::Entry`]).
    pub links: bool,
}

/// A committed bit column of the Twist argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum ColumnId {
    /// Digit `i` of the read address: `log_t` variables (the address bit) for a one-bit digit,
    /// `digits[i] + log_t` variables (one-hot, digit value in the low variables) otherwise.
    Ra(usize),
    /// Digit `i` of the write address, same layout as [`ColumnId::Ra`].
    Wa(usize),
    /// Read values, `6 + log_t` variables, bit `u` of the word in the low six (with ports, `6 +
    /// port_vars + log_t`: word `l` of cycle `j` is word `j 2^port_vars + l`).
    Rv,
    /// Written values, same layout as [`ColumnId::Rv`].
    Wv,
    /// Increments `wv_j + (value of cell wa_j before cycle j)`, same layout as [`ColumnId::Rv`].
    Inc,
    /// Bit `b` of the read address, `log_t` variables. Present only for bits of one-hot digits:
    /// the argument ties each one-hot column to these bits, so the binary address is the one
    /// the rest of a system constrains. (For a one-bit digit, [`ColumnId::Ra`] is the bit.)
    /// Committed unless [`TwistParams::shared`]; there its claims are external.
    RaBit(usize),
    /// Bit `b` of the write address, as [`ColumnId::RaBit`].
    WaBit(usize),
    /// The row table of a one-address trace ([`TwistParams::shared`]), its only committed
    /// column: [`TwistParams::row_vars`] row variables then `log_t` cycle variables. Row `j`
    /// holds the increments' bits (word `l` at `64 l..64 l + 64`), then each digit's stored columns from
    /// [`TwistParams::row_offset`]: indicators `1..2^w` of a one-hot digit (value 0 implicit),
    /// the bit of a one-bit digit; the rest of the row is zero.
    Row,
    /// Entry `e` of the row table, `log_t` variables: one of its columns by itself. Without
    /// [`TwistParams::links`] the argument returns its claims on the digits' stored columns, whose
    /// values the verifier has already received and the claim on [`ColumnId::Row`] covers.
    Entry(usize),
}

/// The claim `column~(point) = value` on the multilinear extension of a committed bit column,
/// variables in the order of [`ColumnId`]. In the zero-knowledge variant ([`crate::zk`]) the claim
/// is on the blinded column, whatever the [`ColumnId`]: the point has one more coordinate, last,
/// for the blinding variable `b`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnClaim<E = BinExt> {
    pub column: ColumnId,
    pub point: Vec<E>,
    pub value: E,
}

impl TwistParams {
    /// `d` digits of as equal a width as possible (`d = log_k` gives one-bit digits, which need
    /// no one-hot columns at all).
    pub fn new(log_k: usize, log_t: usize, d: usize) -> Result<Self, TwistError> {
        if d == 0 || d > log_k {
            return Err(TwistError::Params("digit count must be in 1..=log_k"));
        }
        let (base, extra) = (log_k / d, log_k % d);
        let digits = (0..d).map(|i| base + usize::from(i < extra)).collect();
        Self::with_digits(log_k, log_t, digits)
    }

    pub fn with_digits(log_k: usize, log_t: usize, digits: Vec<usize>) -> Result<Self, TwistError> {
        if !(1..=30).contains(&log_k) || !(1..=30).contains(&log_t) {
            return Err(TwistError::Params("log_k and log_t must be in 1..=30"));
        }
        if digits.iter().sum::<usize>() != log_k {
            return Err(TwistError::Params("digit widths must sum to log_k"));
        }
        if digits.iter().any(|&c| c == 0 || c > MAX_DIGIT_BITS) {
            return Err(TwistError::Params("digit width out of range"));
        }
        Ok(Self { log_k, log_t, digits, shared: false, port_vars: 0, links: true })
    }

    /// The same shape with one address per cycle ([`TwistParams::shared`]).
    pub fn with_shared_address(self) -> Self {
        Self { shared: true, ..self }
    }

    /// The same shared shape with ports of `2^port_vars` words.
    pub fn with_ports(self, port_vars: usize) -> Self {
        Self { shared: true, port_vars, ..self }
    }

    /// The same shape with one address per cycle and no binary address bits ([`TwistParams::links`]).
    pub fn without_links(self) -> Self {
        Self { shared: true, links: false, ..self }
    }

    /// Words a cycle reads and writes: `2^port_vars`.
    pub fn port_words(&self) -> usize {
        1 << self.port_vars
    }

    /// The checks of [`TwistParams::with_digits`], for parameters built field by field.
    pub fn check(&self) -> Result<(), TwistError> {
        Self::with_digits(self.log_k, self.log_t, self.digits.clone())?;
        if !self.links && !self.shared {
            return Err(TwistError::Params("digits without links need one address per cycle"));
        }
        if self.port_vars > 0 && (!self.shared || self.port_vars > self.digits[0]) {
            return Err(TwistError::Params("ports need one address per cycle and at most the low digit's radix of words"));
        }
        Ok(())
    }

    /// Refuse [`TwistParams::shared`] in the two-address arguments (plain, hiding, continuation);
    /// one address per cycle is [`crate::prove_shared_with_channel`] and
    /// [`crate::verify_shared_with_algebra`] in every mode, whole executions and segments.
    pub(crate) fn require_separate(&self) -> Result<(), TwistError> {
        if self.shared {
            return Err(TwistError::Params(
                "one address per cycle is proved by prove_shared_with_channel / verify_shared_with_algebra (transparent, hiding, segments)",
            ));
        }
        Ok(())
    }

    pub fn d(&self) -> usize {
        self.digits.len()
    }

    /// Index of the lowest address bit of digit `i`.
    pub fn digit_offset(&self, i: usize) -> usize {
        self.digits[..i].iter().sum()
    }

    /// Whether digit `i` is one-hot encoded (more than one bit).
    pub fn is_wide(&self, i: usize) -> bool {
        self.digits[i] > 1
    }

    /// The one-hot columns, in the order every per-column proof vector uses: wide read digits,
    /// then wide write digits (none with [`TwistParams::shared`]).
    pub fn wide_columns(&self) -> Vec<ColumnId> {
        let wide = |i: &usize| self.is_wide(*i);
        let writes = if self.shared { 0 } else { self.d() };
        (0..self.d())
            .filter(wide)
            .map(ColumnId::Ra)
            .chain((0..writes).filter(wide).map(ColumnId::Wa))
            .collect()
    }


    /// Address bits that lie in a one-hot digit, low first; none without [`TwistParams::links`].
    pub fn wide_bits(&self) -> Vec<usize> {
        if !self.links {
            return Vec::new();
        }
        (0..self.d()).filter(|&i| self.is_wide(i)).flat_map(|i| self.digit_offset(i)..self.digit_offset(i) + self.digits[i]).collect()
    }

    /// The binary address bit columns tied to one-hot columns: read bits, then write bits
    /// (none with [`TwistParams::shared`]).
    pub fn bit_columns(&self) -> Vec<ColumnId> {
        let bits = self.wide_bits();
        let writes = if self.shared { &[][..] } else { &bits[..] };
        bits.iter().map(|&b| ColumnId::RaBit(b)).chain(writes.iter().map(|&b| ColumnId::WaBit(b))).collect()
    }

    /// The committed columns.
    pub fn columns(&self) -> Vec<ColumnId> {
        if self.shared {
            return vec![ColumnId::Row];
        }
        (0..self.d())
            .map(ColumnId::Ra)
            .chain((0..self.d()).map(ColumnId::Wa))
            .chain([ColumnId::Rv, ColumnId::Wv, ColumnId::Inc])
            .chain(self.bit_columns())
            .collect()
    }

    /// The columns the argument leaves claims on but does not commit: with
    /// [`TwistParams::shared`], the read value and the bits of one-hot read digits. Their
    /// claims are the consumer's to discharge against its own columns.
    pub fn external_columns(&self) -> Vec<ColumnId> {
        if !self.shared {
            return Vec::new();
        }
        [ColumnId::Rv].into_iter().chain(self.bit_columns()).collect()
    }

    pub fn is_committed(&self, column: ColumnId) -> bool {
        self.columns().contains(&column)
    }

    /// Stored columns of digit `i` in a one-address row: `2^w - 1` indicators, or one bit.
    pub fn row_stride(&self, i: usize) -> usize {
        if self.is_wide(i) { (1 << self.digits[i]) - 1 } else { 1 }
    }

    /// Position of digit `i`'s first stored column in a one-address row.
    pub fn row_offset(&self, i: usize) -> usize {
        64 * self.port_words() + (0..i).map(|i| self.row_stride(i)).sum::<usize>()
    }

    /// Used entries of a one-address row: the increment and the digits' stored columns.
    pub fn row_used(&self) -> usize {
        self.row_offset(self.d())
    }

    /// Row variables of [`ColumnId::Row`]: the used entries rounded up to a power of two.
    pub fn row_vars(&self) -> usize {
        self.row_used().next_power_of_two().trailing_zeros() as usize
    }


    /// Number of variables of a column.
    pub fn column_vars(&self, column: ColumnId) -> usize {
        match column {
            ColumnId::Ra(i) | ColumnId::Wa(i) => {
                if self.is_wide(i) {
                    self.digits[i] + self.log_t
                } else {
                    self.log_t
                }
            }
            // A port's words are `j 2^port_vars + l`.
            ColumnId::Rv | ColumnId::Wv | ColumnId::Inc => LANE_VARS + self.port_vars + self.log_t,
            ColumnId::RaBit(_) | ColumnId::WaBit(_) | ColumnId::Entry(_) => self.log_t,
            ColumnId::Row => self.row_vars() + self.log_t,
        }
    }

    /// Bits per cycle the committed columns store: with [`TwistParams::shared`], the used
    /// entries of a row (the row pads them to a power of two with zeros).
    pub fn bits_per_cycle(&self) -> usize {
        if self.shared {
            return self.row_used();
        }
        self.columns().iter().map(|&c| 1usize << (self.column_vars(c) - self.log_t)).sum()
    }

    /// Degree of an address round of the first sum-check.
    pub fn address_round_degree(&self) -> usize {
        if self.wide_columns().is_empty() { 2 } else { 3 }
    }

    /// Degree of a cycle round of the first sum-check.
    pub fn cycle_round_degree(&self) -> usize {
        self.d() + 2
    }

    /// Degree of a round of the second sum-check.
    pub fn second_round_degree(&self) -> usize {
        if self.wide_columns().is_empty() { self.d() + 2 } else { (self.d() + 2).max(3) }
    }

    /// Canonical encoding bound into the transcript.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = if self.shared { b"dsig-twist/v1/shared".to_vec() } else { b"dsig-twist/v1".to_vec() };
        if self.shared {
            out.extend_from_slice(&(self.port_vars as u64).to_le_bytes());
            if !self.links {
                out.extend_from_slice(b"/unlinked");
            }
        }
        for v in [self.log_k, self.log_t, self.d()].into_iter().chain(self.digits.iter().copied()) {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out
    }

    pub(crate) fn digit_of(&self, i: usize, address: u32) -> usize {
        (address as usize >> self.digit_offset(i)) & ((1 << self.digits[i]) - 1)
    }
}

/// The memory before cycle 0: public (`Zero` or `Image`), or committed via a hiding `umem` root
/// (`Committed`, verified in `O(log K)` via a returned [`BoundaryClaim`] instead of `O(K)` cleartext).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Init {
    /// Every cell is zero.
    Zero,
    /// An explicit image of `K` words.
    Image(Vec<u64>),
    /// A hiding commitment root to the initial memory snapshot `(M_init(u, k), B_init(u, k))`.
    Committed(UmemRoot),
}

/// Hiding commitment root of a `umem` memory snapshot (`6 + log_k + 1` bit variables:
/// 6 lane bits, `log_k` address bits, and 1 top blinding bit).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum UmemRoot {
    /// 32-byte digest (`Everyday80` profile).
    D32([u8; 32]),
    /// 48-byte digest of the binary system's trees ([`BinDigest`]: `Standard128` / `QROM-128`
    /// profile, including `ZkBitPcs` and `ZkBaseFold`).
    D48(BinDigest),
}

const _: () = assert!(BIN_DIGEST_BYTES <= u8::MAX as usize);

impl UmemRoot {
    /// The wire tag of [`UmemRoot::D32`]: its digest's width in bytes.
    pub const TAG_D32: u8 = 32;
    /// The wire tag of [`UmemRoot::D48`]: its digest's width in bytes, [`BIN_DIGEST_BYTES`].
    pub const TAG_D48: u8 = BIN_DIGEST_BYTES as u8;

    #[inline]
    pub const fn tag(self) -> u8 {
        match self {
            Self::D32(_) => Self::TAG_D32,
            Self::D48(_) => Self::TAG_D48,
        }
    }

    /// The width of the digest a wire tag announces, `None` for an unknown tag (including legacy `50`).
    #[inline]
    pub const fn digest_len(tag: u8) -> Option<usize> {
        match tag {
            Self::TAG_D32 => Some(32),
            Self::TAG_D48 => Some(BIN_DIGEST_BYTES),
            _ => None,
        }
    }

    /// The root of a commitment whose digests have `width`: `D32` at 32 bytes, `D48` at 48; `None`
    /// at a width no tier gives a memory commitment.
    pub fn of_digest(width: DigestWidth, digest: &BinDigest) -> Option<Self> {
        match width {
            DigestWidth::W32 => Some(Self::D32(digest[..32].try_into().expect("32 bytes"))),
            DigestWidth::W48 => Some(Self::D48(*digest)),
            DigestWidth::W40 => None,
        }
    }

    /// The commitment digest the root names, zero-padded to [`BIN_DIGEST_BYTES`], if its width
    /// is `width`.
    pub fn digest_at(&self, width: DigestWidth) -> Option<BinDigest> {
        match (self, width) {
            (Self::D32(d), DigestWidth::W32) => {
                let mut out = [0u8; BIN_DIGEST_BYTES];
                out[..32].copy_from_slice(d);
                Some(out)
            }
            (Self::D48(d), DigestWidth::W48) => Some(*d),
            _ => None,
        }
    }

    /// Absorb the wire tag as one word under `tag_label`, then the digest (four words for `D32`,
    /// six words for `D48`) under `root_label`.
    pub fn absorb(self, t: &mut BinTranscript, tag_label: &[u8], root_label: &[u8]) {
        t.absorb_small(tag_label, &[self.tag()]);
        match self {
            Self::D32(d) => t.absorb_digest32(root_label, &d),
            Self::D48(d) => t.absorb_digest(root_label, &d),
        }
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Self::D32(b) => b.as_slice(),
            Self::D48(b) => b.as_slice(),
        }
    }

    pub fn write_to(&self, w: &mut Writer) {
        w.flag(self.tag());
        match self {
            Self::D32(d) => w.part(d),
            Self::D48(d) => w.digest(d),
        }
    }

    pub fn read_from(r: &mut Reader<'_>) -> Option<Self> {
        match r.flag()? {
            Self::TAG_D32 => Some(Self::D32(r.part(32)?.try_into().ok()?)),
            Self::TAG_D48 => Some(Self::D48(r.digest()?)),
            _ => None,
        }
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(COUNT_BYTES + self.as_bytes().len());
        self.write_to(&mut w);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let root = Self::read_from(&mut r)?;
        r.finish()?;
        Some(root)
    }
}

/// Committed `(init_root, final_root)` boundary roots of a zero-knowledge `umem` Twist continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct UmemBoundary {
    pub init_root: UmemRoot,
    pub final_root: UmemRoot,
}

impl UmemBoundary {
    pub fn absorb(&self, t: &mut BinTranscript) {
        self.init_root.absorb(t, b"twist/umem-boundary/init-tag", b"twist/umem-boundary/init-root");
        self.final_root.absorb(t, b"twist/umem-boundary/final-tag", b"twist/umem-boundary/final-root");
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::with_capacity(2 * COUNT_BYTES + self.init_root.as_bytes().len() + self.final_root.as_bytes().len());
        self.init_root.write_to(&mut w);
        self.final_root.write_to(&mut w);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let init_root = UmemRoot::read_from(&mut r)?;
        let final_root = UmemRoot::read_from(&mut r)?;
        r.finish()?;
        Some(Self { init_root, final_root })
    }
}

/// A multilinear evaluation claim `M'~(point) = value` on a committed blinded memory table
/// (`6 + log_k + 1` variables: `[lane[0..6], r_addr[0..log_k], beta*]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundaryClaim<E = BinExt> {
    pub point: Vec<E>,
    pub value: E,
}

/// Boundary evaluation claims emitted by zero-knowledge continuation Twist:
/// `init` is `Some` iff `Init::Committed` was used, and `final_mem` always binds `final_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemBoundaryClaims<E = BinExt> {
    pub init: Option<BoundaryClaim<E>>,
    pub final_mem: BoundaryClaim<E>,
}

impl Init {
    pub(crate) fn check(&self, params: &TwistParams) -> Result<(), TwistError> {
        match self {
            Init::Image(words) if words.len() != 1 << params.log_k => Err(TwistError::Shape),
            _ => Ok(()),
        }
    }

    /// Reject [`Init::Committed`] for protocols that require a cleartext initial memory image.
    pub(crate) fn require_public(&self, params: &TwistParams) -> Result<(), TwistError> {
        self.check(params)?;
        if matches!(self, Init::Committed(_)) {
            return Err(TwistError::Params("committed init requires prove_zk_continuation / verify_zk_continuation"));
        }
        Ok(())
    }

    pub fn is_committed(&self) -> bool {
        matches!(self, Init::Committed(_))
    }

    pub fn cell(&self, k: usize) -> u64 {
        match self {
            Init::Zero => 0,
            Init::Image(words) => words[k],
            Init::Committed(_) => panic!("Init::Committed has no cleartext cells; supply ZkBoundaryWitness"),
        }
    }

    /// The multilinear extension of the memory image at an address point (`O(K)` for an image).
    pub fn eval(&self, r_addr: &[BinExt]) -> BinExt {
        self.eval_in(r_addr)
    }

    /// [`Init::eval`] over any challenge field.
    pub fn eval_in<E: ChallengeField>(&self, r_addr: &[E]) -> E {
        match self {
            Init::Zero => E::ZERO,
            Init::Image(words) => {
                let cells: Vec<GF2_64> = words.iter().map(|&w| GF2_64(w)).collect();
                mle_eval_gf64(&cells, r_addr)
            }
            Init::Committed(_) => panic!("Init::Committed cannot be evaluated in cleartext; use verify_zk_continuation"),
        }
    }

    pub(crate) fn absorb(&self, t: &mut BinTranscript) {
        match self {
            Init::Zero => t.absorb_header(b"twist/init", b"zero"),
            Init::Image(words) => t.absorb_words(b"twist/init-image", words),
            Init::Committed(root) => root.absorb(t, b"twist/init-committed", b"twist/init-root"),
        }
    }
}
