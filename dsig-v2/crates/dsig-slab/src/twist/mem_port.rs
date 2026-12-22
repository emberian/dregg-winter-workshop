//! A run's memory accesses proved on the words where they already are ([`MemPortCo`]): the
//! one-address Twist ([`dsig_twist::shared`]) with one word committed per access.
//!
//! An access is three words of a host segment: its key (the address of an aligned 64-bit cell), the
//! word it reads and the word it writes (a load writes back the word it read: the same position).
//! Access `j` is cycle `j`; the cycles past the last access read the last access's cell again, which
//! holds the word it wrote, so they name words of the host too. The memory is the `2^log_k` cells of
//! a [`PageMap`], a page table: the low digits of Twist's index are a cell of a page, the top digit
//! is the page. Its initial words are public.
//!
//! Twist's row of a cycle is its increment, here `read ^ written` of the host's words and committed
//! nowhere, then its index's one-hot digits, the word of the `digits` segment. Twist runs without
//! links to index bits ([`TwistParams::without_links`]) and its claims become:
//!
//! 1. `Rv~(lane, r')`: the gather `sum_j eq(r', j) read_j~(lane)`;
//! 2. the keys: every bit of the address of an index is a sum of its digits' indicators (a digit of
//!    the cell's number gives its own bits, the page's digit the bits of its page's address, whatever
//!    the table), and the prover has sent the indicators at `r_6` with Twist's row, so with `z` drawn
//!    last, `sum_j eq(r_6, j) key_j~(z) = sum_(digit c, value v) full_c(v) address_c(v)~(z)`;
//! 3. `Row~((b, s), r_6) = (1 + s) Inc~(b, r_6) + s Digits~(b, r_6)`: the prover sends the digits'
//!    value, one point claim, and the rest is the gather of `read_j + written_j` at `b` weighted by
//!    `(1 + s) eq(r_6, j)`, where a load's two terms cancel.
//!
//! The three gathers are one batch ([`prove_lane_gathers_in`]), so the host has one claim.
//!
//! Lean: `Dsig.Piop.Twist.Shared.MemPort` (`claims`, `memPort_sound`), the page table and its check
//! `RvLift.Arx.PageMap`, the whole `RvLift.Arx.portValid_of_accepted`.

use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::poly::{eq_table, mle_eval};
use dsig_field::rng::XofRng;
use dsig_twist::{ColumnId, Init, SharedProof, TwistError, TwistParams, TwistWitness};

use super::{AlgebraBridge, HeaderBridge, TxBridge};
use crate::hidden::{Algebra, Coprocessor, HiddenShape, Plain, PublicHeader, Tx, Val};
use crate::layout::{Layout, SegId};
use crate::pointer_link::{BIT_VARS, ClaimBatchProof, Gather, PointerLinkCo, SegClaims, prove_lane_gathers_in};
use crate::slab::{Bits, Claim, CoProver, CoVerifier};

const LABEL: &[u8] = b"dsig-spine/mem-port/v1";
const LABEL_DIGITS: &[u8] = b"dsig-spine/mem-port/digits";

/// A page table (Lean `RvLift.Arx.PageMap`): pages of `2^low` cells, `2^high` of them, each at a
/// multiple of its size and no two alike. Index `k` is cell `k mod 2^low` of page `k / 2^low`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PageMap {
    low: usize,
    high: usize,
    pages: Vec<u64>,
}

impl PageMap {
    /// The table of the fewest cells, then the largest pages, holding every key, among those whose
    /// pages `free(first byte, bytes)` lets the memory hold and whose digits fit one word; filled up
    /// with free pages from address 0. `None` when no page size serves: a key's page has a byte the
    /// memory may not hold.
    pub fn covering(keys: impl IntoIterator<Item = u64>, free: impl Fn(u64, u64) -> bool) -> Option<Self> {
        let cells: std::collections::BTreeSet<u64> = keys.into_iter().map(|k| k >> 3).collect();
        if cells.is_empty() {
            return None;
        }
        (2..=16usize)
            .rev()
            .filter_map(|low| {
                let size = 8u64 << low;
                let mut pages: Vec<u64> = cells.iter().map(|&c| (c >> low) * size).collect();
                pages.dedup();
                let high = (pages.len().next_power_of_two().trailing_zeros() as usize).max(2);
                (digits_of(low, high).is_some() && pages.iter().all(|&p| free(p, size))).then_some((low, high, pages))
            })
            .min_by_key(|(low, high, _)| low + high)
            .and_then(|(low, high, mut pages)| {
                let size = 8u64 << low;
                let held: std::collections::BTreeSet<u64> = pages.iter().copied().collect();
                pages.extend((0..u64::MAX / size).map(|i| i * size).filter(|p| !held.contains(p) && free(*p, size)).take((1 << high) - held.len()));
                let m = Self { low, high, pages };
                m.ok(&free).then_some(m)
            })
    }

    /// `log_k`.
    pub fn index_bits(&self) -> usize {
        self.low + self.high
    }

    pub fn address(&self, index: usize) -> u64 {
        self.pages[index >> self.low] ^ (8 * (index & ((1 << self.low) - 1)) as u64)
    }

    /// Every address, by index.
    pub fn addresses(&self) -> impl Iterator<Item = u64> + '_ {
        (0..1 << self.index_bits()).map(|k| self.address(k))
    }

    /// The page number of each page, by its first cell.
    fn page_numbers(&self) -> std::collections::HashMap<u64, usize> {
        self.pages.iter().enumerate().map(|(p, &a)| (a, p)).collect()
    }

    /// The receiver's check (Lean `PageMap.ok`): all `2^high` pages, aligned, distinct, and holding no
    /// byte the memory may not (`free(first byte, bytes)`).
    pub fn ok(&self, free: impl Fn(u64, u64) -> bool) -> bool {
        let size = 8u64 << self.low;
        self.shape_ok() && self.pages.iter().all(|&p| free(p, size))
    }

    fn shape_ok(&self) -> bool {
        digits_of(self.low, self.high).is_some()
            && self.pages.len() == 1 << self.high
            && self.pages.iter().all(|p| p % (8 << self.low) == 0)
            && self.page_numbers().len() == self.pages.len()
    }

    /// The table as the prover sends it: `low`, `high`, then the pages.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.low);
        w.count(self.high);
        for p in &self.pages {
            w.part(&p.to_le_bytes());
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`], refusing a table with a page misplaced or repeated. Whether
    /// the memory may hold its pages is the caller's check ([`Self::ok`]).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let (low, high) = (r.count()?, r.count()?);
        digits_of(low, high)?;
        let pages = (0..1usize << high).map(|_| Some(u64::from_le_bytes(r.part(8)?.try_into().ok()?))).collect::<Option<Vec<_>>>()?;
        r.finish()?;
        let m = Self { low, high, pages };
        m.shape_ok().then_some(m)
    }
}

/// The bytes a memory starts with and which of them it may write, from a call's parameters (Lean
/// `RvLift.Arx.memParams`): per segment its address, size and flags, then its file bytes, zeros after
/// them up to its size and outside every segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemImage {
    segments: Vec<ImageSegment>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ImageSegment {
    at: u64,
    len: u64,
    writable: bool,
    data: Vec<u8>,
}

impl MemImage {
    /// `PF_W` of an ELF segment's flags.
    const WRITABLE: u32 = 2;

    pub fn from_params(mut bytes: &[u8]) -> Option<Self> {
        let mut segments = Vec::new();
        while !bytes.is_empty() {
            let (head, rest) = bytes.split_at_checked(28)?;
            let word = |i: usize| u64::from_le_bytes(head[i..i + 8].try_into().expect("eight bytes"));
            let flags = u32::from_le_bytes(head[16..20].try_into().expect("four bytes"));
            let (data, rest) = rest.split_at_checked(usize::try_from(word(20)).ok()?)?;
            segments.push(ImageSegment { at: word(0), len: word(8), writable: flags & Self::WRITABLE != 0, data: data.to_vec() });
            bytes = rest;
        }
        Some(Self { segments })
    }

    /// Lean `Elf.imageByte`: the first segment holding the byte gives it.
    fn byte(&self, a: u64) -> u8 {
        let s = self.segments.iter().find(|s| a.checked_sub(s.at).is_some_and(|o| o < s.len));
        s.and_then(|s| s.data.get((a - s.at) as usize).copied()).unwrap_or(0)
    }

    /// Lean `Elf.cell`.
    pub fn cell(&self, a: u64) -> u64 {
        u64::from_le_bytes(core::array::from_fn(|i| self.byte(a.wrapping_add(i as u64))))
    }

    /// Lean `Elf.pageFree`: none of the `len` bytes from `a` is in a segment that is not writable.
    pub fn free(&self, a: u64, len: u64) -> bool {
        let end = |at: u64, len: u64| u128::from(at) + u128::from(len);
        self.segments.iter().all(|s| s.writable || end(a, len) <= u128::from(s.at) || end(s.at, s.len) <= u128::from(a))
    }
}

/// An access: the host's words holding its key, the word read and the word written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemAccess {
    pub key: usize,
    pub read: usize,
    pub written: usize,
}

/// Twist's digits, low first: the fewest for the `low` bits of a cell's number, as even as possible,
/// then the page's of `high` bits; each of at least two bits, their stored indicators in one word.
fn digits_of(low: usize, high: usize) -> Option<Vec<usize>> {
    if !(2..=6).contains(&high) || !(2..=24).contains(&low) {
        return None;
    }
    (1..=low / 2).find_map(|d| {
        let digits: Vec<usize> = (0..d).map(|i| low / d + usize::from(i < low % d)).chain([high]).collect();
        (digits.iter().map(|&w| (1usize << w) - 1).sum::<usize>() <= 64).then_some(digits)
    })
}

/// Twist's parameters on the table `map` for `2^log_t` cycles.
fn port_params(map: &PageMap, log_t: usize) -> Result<TwistParams, TwistError> {
    let widths = digits_of(map.low, map.high).ok_or(TwistError::Params("the index's digits fit one word"))?;
    Ok(TwistParams::with_digits(map.index_bits(), log_t, widths)?.without_links())
}

/// Cycles' variables for `accesses` accesses.
fn cycle_vars(accesses: usize) -> usize {
    (accesses.max(2).next_power_of_two().trailing_zeros()) as usize
}

/// Variables of the `digits` segment for `accesses` accesses: one word a cycle.
pub fn digits_vars(accesses: usize) -> usize {
    BIT_VARS + cycle_vars(accesses)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemPortCo {
    params: TwistParams,
    map: PageMap,
    init: Init,
    host: SegId,
    digits: SegId,
    accesses: Vec<MemAccess>,
}

/// A memory port's proof with the page table and the cycle count that fix its shape, so a receiver
/// decodes it before it has the port: the table is the prover's choice, checked by the caller
/// ([`PageMap::ok`]) and absorbed with the statement. In a hiding proof it is public: it says which
/// pages the run's accesses are in.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemPortProof {
    pub(crate) map: PageMap,
    pub(crate) log_t: usize,
    pub(crate) twist: SharedProof,
    /// `Digits~(b, r_6)`.
    pub(crate) digits: BinExt,
    pub(crate) batch: ClaimBatchProof,
}

impl MemPortProof {
    pub fn map(&self) -> &PageMap {
        &self.map
    }

    pub fn byte_len(&self) -> usize {
        self.to_bytes().len()
    }

    /// Field elements of the proof.
    pub fn field_count(&self) -> usize {
        self.twist.field_count() + 2 + self.batch.rounds.iter().map(Vec::len).sum::<usize>()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        let (map, twist) = (self.map.to_bytes(), self.twist.to_bytes());
        w.count(map.len());
        w.part(&map);
        w.count(self.log_t);
        w.count(twist.len());
        w.part(&twist);
        w.ext(self.digits);
        w.rounds(&self.batch.rounds);
        w.ext(self.batch.value);
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let len = r.count()?;
        let map = PageMap::from_bytes(r.part(len)?)?;
        let log_t = r.count()?;
        let params = port_params(&map, log_t).ok()?;
        let len = r.count()?;
        let twist = SharedProof::from_bytes(&params, r.part(len)?)?;
        let digits = r.ext()?;
        let batch = ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? };
        r.finish()?;
        Some(Self { map, log_t, twist, digits, batch })
    }
}

/// Twist's claims by column: `Row` as `(point, value)`, `Rv` as `(point, value)`, the digits' stored
/// indicators at `r_6`.
type TwistClaims<V> = ((Vec<BinExt>, V), (Vec<BinExt>, V), Vec<V>);

impl MemPortCo {
    /// The accesses of `host` on the memory `map` places, `cell` its initial word at an address. The
    /// caller has checked that the memory may hold every page of the map ([`PageMap::ok`]).
    pub fn new(layout: &Layout, host: SegId, digits: SegId, map: PageMap, cell: impl Fn(u64) -> u64, accesses: Vec<MemAccess>) -> Result<Self, TwistError> {
        if accesses.is_empty() {
            return Err(TwistError::Params("a memory port has accesses"));
        }
        let params = port_params(&map, cycle_vars(accesses.len()))?;
        let image: Vec<u64> = map.addresses().map(cell).collect();
        let segs = layout.segments();
        let words = segs.get(host.0).map_or(0, |s| 1usize << s.vars.saturating_sub(BIT_VARS));
        if params.row_vars() != BIT_VARS + 1
            || segs.get(digits.0).map(|s| s.vars) != Some(digits_vars(accesses.len()))
            || accesses.iter().any(|a| a.key.max(a.read).max(a.written) >= words)
        {
            return Err(TwistError::Shape);
        }
        Ok(Self { params, map, init: Init::Image(image), host, digits, accesses })
    }

    pub fn params(&self) -> &TwistParams {
        &self.params
    }

    /// The word of the `digits` segment for index `k`: digit `i`'s value `v >= 1` sets one bit.
    fn digit_word(&self, k: usize) -> u64 {
        let p = &self.params;
        (0..p.d()).fold(0, |w, i| match (k >> p.digit_offset(i)) & ((1 << p.digits[i]) - 1) {
            0 => w,
            v => w | 1 << (p.row_offset(i) - 64 + v - 1),
        })
    }

    /// The access cycle `j` names: past the last one, a read of the last one's cell.
    fn access(&self, j: usize) -> MemAccess {
        match self.accesses.get(j) {
            Some(&a) => a,
            None => {
                let a = self.accesses[self.accesses.len() - 1];
                MemAccess { key: a.key, read: a.written, written: a.written }
            }
        }
    }

    /// The trace the host's words hold. [`TwistError::Address`] when a key is not an address of the
    /// map.
    fn witness(&self, host: &[u64]) -> Result<TwistWitness, TwistError> {
        let n = 1usize << self.params.log_t;
        let numbers = self.map.page_numbers();
        let in_page = (8u64 << self.map.low) - 1;
        let index = |key: u64| -> Option<u32> {
            let p = *numbers.get(&(key & !in_page))?;
            (key % 8 == 0).then_some(((p << self.map.low) | ((key & in_page) >> 3) as usize) as u32)
        };
        let mut w = TwistWitness { ra: Vec::with_capacity(n), wa: Vec::new(), rv: Vec::with_capacity(n), wv: Vec::with_capacity(n), inc: Vec::with_capacity(n) };
        for j in 0..n {
            let a = self.access(j);
            w.ra.push(index(host[a.key]).ok_or(TwistError::Address)?);
            w.rv.push(host[a.read]);
            w.wv.push(host[a.written]);
            w.inc.push(host[a.read] ^ host[a.written]);
        }
        w.wa.clone_from(&w.ra);
        Ok(w)
    }

    /// Write the `digits` segment of `words` (the whole table) from the host's keys.
    pub fn fill(&self, layout: &Layout, words: &mut [u64]) -> Result<(), TwistError> {
        let w = self.witness(&words[layout.word_range(self.host)])?;
        for (d, &k) in words[layout.word_range(self.digits)].iter_mut().zip(&w.ra) {
            *d = self.digit_word(k as usize);
        }
        Ok(())
    }

    fn bind_header(&self, h: &mut PublicHeader<'_>) -> Result<(), TwistError> {
        h.absorb_header(LABEL, &self.map.to_bytes());
        let at = [self.host.0 as u64, self.digits.0 as u64].into_iter().chain(self.accesses.iter().flat_map(|a| [a.key, a.read, a.written].map(|x| x as u64)));
        h.absorb_words(LABEL, &at.collect::<Vec<_>>());
        dsig_twist::bind_shared_header(&self.params, &self.init, None, &mut HeaderBridge(h))
    }

    fn split<V>(&self, claims: Vec<(ColumnId, Vec<BinExt>, V)>) -> Result<TwistClaims<V>, TwistError> {
        let (mut row, mut rv, mut digits) = (None, None, Vec::new());
        for (column, point, value) in claims {
            match column {
                ColumnId::Row => row = Some((point, value)),
                ColumnId::Rv => rv = Some((point, value)),
                ColumnId::Entry(e) if e == self.params.row_offset(0) + digits.len() => digits.push(value),
                _ => return Err(TwistError::Shape),
            }
        }
        match (row, rv) {
            (Some(row), Some(rv)) if digits.len() == self.params.row_used() - self.params.row_offset(0) => Ok((row, rv, digits)),
            _ => Err(TwistError::Shape),
        }
    }

    /// `word_j` weighted by `scale eq(at, j)` for every cycle, the cycles past the last access on the
    /// words of one access.
    fn terms(&self, at: &[BinExt], scale: BinExt, words: impl Fn(MemAccess) -> [Option<usize>; 2]) -> Vec<(BinExt, usize)> {
        let eq = eq_table(at);
        let n = self.accesses.len();
        let rest = eq[n.min(eq.len())..].iter().fold(BinExt::ZERO, |a, &e| a ^ e);
        let weights = eq[..n].iter().copied().chain(core::iter::once(rest));
        let mut out = Vec::with_capacity(2 * n + 2);
        for (j, e) in weights.enumerate() {
            out.extend(words(self.access(j)).into_iter().flatten().map(|w| (scale * e, w)));
        }
        out
    }

    /// The bits of an index's address that digit `i` of value `v` gives (Lean `RvLift.Arx.pageTabs`).
    fn digit_address(&self, i: usize, v: usize) -> u64 {
        if i + 1 == self.params.d() { self.map.pages[v] } else { (v as u64) << (3 + self.params.digit_offset(i)) }
    }

    /// The gathers on the host of Twist's claims and the digits' value `value` ([module docs](self)).
    fn host_claims<V: Val>(&self, layout: &Layout, (row, rv, digits): &TwistClaims<V>, value: V, z: &[BinExt]) -> SegClaims<V, Gather> {
        let vars = layout.segment(self.host).vars;
        let (lane, r_prime) = rv.0.split_at(BIT_VARS);
        let (b, rest) = row.0.split_at(BIT_VARS);
        let (s, r6) = (rest[0], &rest[1..]);
        let eq_z = eq_table(z);
        let at_z = |word: u64| (0..64).fold(BinExt::ZERO, |a, u| if (word >> u) & 1 == 1 { a ^ eq_z[u] } else { a });
        // `full_c(0) = 1 + sum of the stored`, so value 0's address is a constant and part of every other's weight.
        let mut stored = digits.iter();
        let mut key = V::from(BinExt::ZERO);
        for i in 0..self.params.d() {
            let zero = at_z(self.digit_address(i, 0));
            key = key + V::from(zero);
            for v in 1..=self.params.row_stride(i) {
                key = key + stored.next().expect("one value per stored indicator").clone() * (zero ^ at_z(self.digit_address(i, v)));
            }
        }
        let claims = vec![
            (Gather { low: lane.to_vec(), terms: self.terms(r_prime, BinExt::ONE, |a| [Some(a.read), None]) }, rv.1.clone()),
            (Gather { low: z.to_vec(), terms: self.terms(r6, BinExt::ONE, |a| [Some(a.key), None]) }, key),
            (
                Gather {
                    low: b.to_vec(),
                    terms: self.terms(r6, BinExt::ONE ^ s, |a| if a.read == a.written { [None; 2] } else { [Some(a.read), Some(a.written)] }),
                },
                row.1.clone() + value * s,
            ),
        ];
        SegClaims { seg: self.host, vars, lo: vars, shared: Vec::new(), claims }
    }

    /// The point of the digits' claim: the row point's six bits, then `r_6`.
    fn digits_point(row: &[BinExt]) -> Vec<BinExt> {
        [&row[..BIT_VARS], &row[BIT_VARS + 1..]].concat()
    }
}

impl Coprocessor for MemPortCo {
    type Proof = MemPortProof;
    type Error = TwistError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        HiddenShape {
            sends: dsig_twist::shared_hidden_sends(&self.params, None) + 1 + 2 * layout.segment(self.host).vars + 1,
            products: dsig_twist::shared_hidden_products(&self.params),
        }
    }

    fn prove_in(&self, table: &Bits<'_>, _rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(MemPortProof, Vec<Claim>), TwistError> {
        tx.bind_public_header(|h| self.bind_header(h))?;
        let w = self.witness(table.segment(self.host))?;
        let (twist, claims, _) = dsig_twist::prove_shared_with_channel(&self.params, &self.init, &w, None, &mut TxBridge(tx))?;
        let claims = self.split(claims.into_iter().map(|c| (c.column, c.point, c.value)).collect())?;
        let point = Self::digits_point(&claims.0.0);
        let eq_b = eq_table(&point[..BIT_VARS]);
        let words: Vec<BinExt> = table
            .segment(self.digits)
            .iter()
            .map(|&w| (0..64).fold(BinExt::ZERO, |a, u| if (w >> u) & 1 == 1 { a ^ eq_b[u] } else { a }))
            .collect();
        let value = mle_eval(&words, &point[BIT_VARS..]);
        let digits = tx.send(LABEL_DIGITS, &[value])[0];
        let z = tx.draw_challenges(BIT_VARS);
        let g = self.host_claims(table.layout, &claims, value, &z);
        let (batch, claim) = prove_lane_gathers_in(table, &g, tx);
        Ok((MemPortProof { map: self.map.clone(), log_t: self.params.log_t, twist, digits, batch }, vec![claim, (table.layout.lift(self.digits, &point), value)]))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &MemPortProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, TwistError> {
        if proof.map != self.map || proof.log_t != self.params.log_t {
            return Err(TwistError::Shape);
        }
        self.bind_header(&mut PublicHeader::new(t))?;
        let claims = dsig_twist::verify_shared_with_algebra(&self.params, &self.init, None, &proof.twist, &mut AlgebraBridge(a), t)?;
        let claims = self.split(claims)?;
        let point = Self::digits_point(&claims.0.0);
        let value = a.recv(t, LABEL_DIGITS, &[proof.digits]).remove(0);
        let z: Vec<BinExt> = t.challenge_fields(BIT_VARS);
        let g = self.host_claims(layout, &claims, value.clone(), &z);
        let claim = PointerLinkCo::verify_batch_in(a, layout, &g, &proof.batch, t).map_err(|_| TwistError::LaneSumcheck)?;
        Ok(vec![claim, (layout.lift(self.digits, &point), value)])
    }
}

impl CoProver for MemPortCo {
    type Proof = MemPortProof;
    type Error = TwistError;

    fn prove(&self, table: &Bits<'_>, rng: &mut XofRng, t: &mut BinTranscript) -> Result<(MemPortProof, Vec<Claim>), TwistError> {
        self.prove_in(table, rng, &mut Tx::plain(t))
    }
}

impl CoVerifier for MemPortCo {
    type Proof = MemPortProof;
    type Error = TwistError;

    fn verify(&self, layout: &Layout, proof: &MemPortProof, t: &mut BinTranscript) -> Result<Vec<Claim>, TwistError> {
        self.verify_in(layout, proof, &mut Plain, t)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use dsig_binfield::{BinTarget, Destination};

    const DATA: u64 = 0x21_0000;
    const STACK: u64 = 0x7fff_f000;

    /// A run of `n` accesses to two ranges of 16 cells (a third are stores), its words scattered
    /// over a host of 256 words, and the coprocessor; `change` edits the host's words after the
    /// honest run.
    fn setup(n: usize, change: impl Fn(&mut [u64], &[MemAccess])) -> (Layout, Vec<u64>, MemPortCo) {
        let layout = Layout::new(&[("words", 14), ("digits", digits_vars(n))]).unwrap();
        let (host, digits) = (layout.id("words").unwrap(), layout.id("digits").unwrap());
        let mut cells = std::collections::HashMap::new();
        let first = |a: u64| if a < STACK { a.wrapping_mul(0x9E37_79B9_7F4A_7C15) } else { 0 };
        let mut host_words = vec![0u64; 256];
        let mut accesses = Vec::new();
        for j in 0..n {
            let key = [DATA, STACK][j % 2] + 8 * ((7 * j as u64 + 3) % 16);
            // 84 places of three words, one an access (5 and 84 are coprime).
            let at = 3 * ((5 * j) % 84);
            let a = MemAccess { key: at, read: at + 1, written: if j % 3 == 1 { at + 2 } else { at + 1 } };
            let cell = cells.entry(key).or_insert_with(|| first(key));
            (host_words[a.key], host_words[a.read]) = (key, *cell);
            if a.written != a.read {
                *cell = (j as u64 + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93);
                host_words[a.written] = *cell;
            }
            accesses.push(a);
        }
        let map = PageMap::covering((0..16).flat_map(|i| [DATA + 8 * i, STACK + 8 * i]), |_, _| true).unwrap();
        assert_eq!((map.low, map.high), (3, 2));
        let co = MemPortCo::new(&layout, host, digits, map, first, accesses.clone()).unwrap();
        change(&mut host_words, &accesses);
        let mut words = vec![0u64; layout.words()];
        words[layout.word_range(host)].copy_from_slice(&host_words);
        co.fill(&layout, &mut words).unwrap();
        (layout, words, co)
    }

    fn run(n: usize, change: impl Fn(&mut [u64], &[MemAccess])) -> Result<(), String> {
        let (layout, words, co) = setup(n, change);
        let mut t = BinTranscript::new(b"mem-port");
        let mut p = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        let proof = p.run(&co, &mut XofRng::from_seed([5; 32]), &mut t).map_err(|e| format!("prove {e:?}"))?;
        let proof = MemPortProof::from_bytes(&proof.to_bytes()).expect("the encoding decodes");
        assert_eq!(proof.field_count(), co.hidden_shape(&layout).sends);
        let opening = p.open(&mut t).map_err(|e| format!("{e:?}"))?;
        let mut t = BinTranscript::new(b"mem-port");
        let mut v = SlabVerifier::new(layout, &opening.commitment, BinTarget::Everyday80, Destination::Offchain, b"", &mut t).map_err(|e| format!("{e:?}"))?;
        v.run(&co, &proof, &mut t).map_err(|e| format!("verify {e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("open {e:?}"))
    }

    #[test]
    fn a_run_on_two_ranges_is_accepted() {
        for n in [1, 2, 13, 16, 34] {
            run(n, |_, _| ()).unwrap_or_else(|e| panic!("{n} accesses: {e}"));
        }
    }

    /// Words that are not the run of a memory: a load of another word, a store whose word is not the
    /// one the next load of its cell reads (access 17), and an access whose key is another cell's.
    #[test]
    fn words_that_are_no_memory_run_are_not_accepted() {
        assert!(run(34, |w, a| w[a[6].read] ^= 1 << 40).is_err(), "a read");
        assert!(run(34, |w, a| w[a[1].written] ^= 1).is_err(), "a written word");
        assert!(run(34, |w, a| w[a[8].key] ^= 8).is_err(), "a key");
    }

    /// The shape of the `framebuffer` guest: read-only bytes up to `0x200b19`, a picture on the pages
    /// from `0x201000`, a few stack slots. With the picture at `0x200b20`, where it shares a page with
    /// them, there is a table only of pages small enough to part the two, and here none fits.
    #[test]
    fn a_table_holds_the_keys_and_no_read_only_byte() {
        let free = |at: u64, len: u64| at + len <= 0x20_0000 || 0x20_0b19 <= at;
        let stack = [0x7fef_fff0u64, 0x7fef_fff8];
        let m = PageMap::covering((0..4096).map(|i| 0x20_1000 + 8 * i).chain(stack), free).unwrap();
        assert!(m.ok(free) && m.index_bits() == 13, "{} {}", m.low, m.high);
        assert_eq!(PageMap::from_bytes(&m.to_bytes()), Some(m.clone()));
        let addresses: std::collections::HashSet<u64> = m.addresses().collect();
        assert_eq!(addresses.len(), 1 << 13);
        assert!(stack.iter().all(|k| addresses.contains(k)));
        assert!(PageMap::covering((0..4096).map(|i| 0x20_0b20 + 8 * i).chain(stack), free).is_none());
        let mut twice = m;
        twice.pages[1] = twice.pages[0];
        assert!(!twice.ok(free));
    }
}
