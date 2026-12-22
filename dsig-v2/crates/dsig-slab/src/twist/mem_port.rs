//! A run's memory accesses proved on the words where they already are ([`MemPortCo`]): the
//! one-address Twist ([`dsig_twist::shared`]) with one word committed per access.
//!
//! An access is three words of a host segment: its key (the address of an aligned 64-bit cell), the
//! word it reads and the word it writes (a load writes back the word it read: the same position).
//! Access `j` is cycle `j`; the cycles past the last access read the last access's cell again, which
//! holds the word it wrote, so they name words of the host too. The memory is the `2^log_k` cells of
//! a [`KeyMap`], an affine map over `GF(2)` from Twist's index to an address (one aligned range is the
//! vectors `8 2^t`; one more vector joins a second range), and its initial words are public.
//!
//! Twist's row of a cycle is its increment, here `read ^ written` of the host's words and committed
//! nowhere, then its index's one-hot digits, the word of the `digits` segment. Twist's claims become:
//!
//! 1. `Rv~(lane, r')`: the gather `sum_j eq(r', j) read_j~(lane)`;
//! 2. the index bits `v_t` at `r'`: with `z` drawn after them, `sum_j eq(r', j) key_j~(z) = base~(z) +
//!    sum_t v_t dir_t~(z)`, which at a drawn `z` is the 64 equations "bit `u` of every key is bit `u`
//!    of its index's address" at `r'` (a pivot bit of the map is an index bit, plus a constant);
//! 3. `Row~((b, s), r_6) = (1 + s) Inc~(b, r_6) + s Digits~(b, r_6)`: the prover sends the digits'
//!    value, one point claim, and the rest is the gather of `read_j + written_j` at `b` weighted by
//!    `(1 + s) eq(r_6, j)`, where a load's two terms cancel.
//!
//! The three gathers are one batch ([`prove_lane_gathers_in`]), so the host has one claim.
//!
//! Lean: the instance is `Dsig.Piop.Twist.Shared.SInst` with those virtual columns
//! (`twist_shared_reads_field`), the map `RvLift.Arx.KeyMap` (`portValid_of_reads`).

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

/// The affine map of a memory's indices to addresses: index `k` at `base ^ xor_t k_t dirs[t]`
/// (Lean `RvLift.Arx.KeyMap`). Bit `pivots[t]` is in `dirs[t]` and in no other vector, so the map is
/// injective and an address's index is read off it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeyMap {
    base: u64,
    dirs: Vec<u64>,
    pivots: Vec<u32>,
}

impl KeyMap {
    /// The least map holding `keys` (at least one): the affine span of them, its vectors reduced
    /// (each pivot in one vector), lowest pivot first. A span of one point gets the vector `8`, and
    /// one of dimension 1 a second vector, since Twist's digits have at least two bits.
    pub fn spanning(keys: impl IntoIterator<Item = u64>) -> Option<Self> {
        let mut keys = keys.into_iter();
        let base = keys.next()?;
        let mut m = Self { base, dirs: Vec::new(), pivots: Vec::new() };
        for k in keys {
            m.insert(k ^ base);
        }
        for bit in 3..64 {
            if m.dirs.len() >= 2 {
                break;
            }
            m.insert(1 << bit);
        }
        let mut order: Vec<usize> = (0..m.dirs.len()).collect();
        order.sort_unstable_by_key(|&i| m.pivots[i]);
        m.dirs = order.iter().map(|&i| m.dirs[i]).collect();
        m.pivots = order.iter().map(|&i| m.pivots[i]).collect();
        m.base = m.pivots.iter().zip(&m.dirs).fold(m.base, |b, (&p, &d)| if (base >> p) & 1 == 1 { b ^ d } else { b });
        Some(m)
    }

    fn insert(&mut self, v: u64) {
        let v = self.dirs.iter().zip(&self.pivots).fold(v, |v, (&d, &p)| if (v >> p) & 1 == 1 { v ^ d } else { v });
        if v != 0 {
            let p = v.trailing_zeros();
            for d in &mut self.dirs {
                if (*d >> p) & 1 == 1 {
                    *d ^= v;
                }
            }
            self.dirs.push(v);
            self.pivots.push(p);
        }
    }

    /// `log_k`.
    pub fn index_bits(&self) -> usize {
        self.dirs.len()
    }

    pub fn address(&self, index: usize) -> u64 {
        self.dirs.iter().enumerate().fold(self.base, |a, (t, &d)| if (index >> t) & 1 == 1 { a ^ d } else { a })
    }

    /// Every address, by index.
    pub fn addresses(&self) -> Vec<u64> {
        let mut out = vec![self.base];
        for &d in &self.dirs {
            out.extend_from_within(..);
            let half = out.len() / 2;
            out[half..].iter_mut().for_each(|a| *a ^= d);
        }
        out
    }

    /// The index at `address`, if the map has it.
    pub fn index(&self, address: u64) -> Option<usize> {
        let off = address ^ self.base;
        let k = self.pivots.iter().enumerate().fold(0usize, |k, (t, &p)| k | (((off >> p) & 1) as usize) << t);
        (self.address(k) == address).then_some(k)
    }

    /// Whether each pivot is a bit of its own vector only.
    fn ok(&self) -> bool {
        self.dirs.len() == self.pivots.len()
            && (2..=30).contains(&self.dirs.len())
            && self.pivots.iter().enumerate().all(|(t, &p)| p < 64 && self.dirs.iter().enumerate().all(|(s, &d)| ((d >> p) & 1 == 1) == (s == t)))
    }

    /// The map as the prover sends it: the count, the base, then each vector with its pivot.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.dirs.len());
        w.part(&self.base.to_le_bytes());
        for (&d, &p) in self.dirs.iter().zip(&self.pivots) {
            w.part(&d.to_le_bytes());
            w.flag(p as u8);
        }
        w.finish()
    }

    /// The inverse of [`Self::to_bytes`], refusing a vector with no pivot of its own. Whether the
    /// memory may hold the map's addresses is the caller's check.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let n = r.count()?;
        let word = |r: &mut Reader<'_>| Some(u64::from_le_bytes(r.part(8)?.try_into().ok()?));
        let mut m = Self { base: word(&mut r)?, dirs: Vec::new(), pivots: Vec::new() };
        for _ in 0..n {
            m.dirs.push(word(&mut r)?);
            m.pivots.push(u32::from(r.flag()?));
        }
        r.finish()?;
        m.ok().then_some(m)
    }
}

/// An access: the host's words holding its key, the word read and the word written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MemAccess {
    pub key: usize,
    pub read: usize,
    pub written: usize,
}

/// The fewest digits of an index of `log_k` bits, as even as possible, whose stored indicators fit
/// one word, each digit of at least two bits.
fn digits_of(log_k: usize) -> Option<Vec<usize>> {
    (1..=log_k / 2).find_map(|d| {
        let digits: Vec<usize> = (0..d).map(|i| log_k / d + usize::from(i < log_k % d)).collect();
        (digits.iter().map(|&w| (1usize << w) - 1).sum::<usize>() <= 64).then_some(digits)
    })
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
    map: KeyMap,
    init: Init,
    host: SegId,
    digits: SegId,
    accesses: Vec<MemAccess>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemPortProof {
    pub(crate) twist: SharedProof,
    /// `Digits~(b, r_6)`.
    pub(crate) digits: BinExt,
    pub(crate) batch: ClaimBatchProof,
}

impl MemPortProof {
    /// Field elements of the proof.
    pub fn field_count(&self) -> usize {
        self.twist.field_count() + 2 + self.batch.rounds.iter().map(Vec::len).sum::<usize>()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        let twist = self.twist.to_bytes();
        w.count(twist.len());
        w.part(&twist);
        w.ext(self.digits);
        w.rounds(&self.batch.rounds);
        w.ext(self.batch.value);
        w.finish()
    }

    /// A proof of the coprocessor `co`, whose parameters fix its shape.
    pub fn from_bytes(co: &MemPortCo, bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let len = r.count()?;
        let twist = SharedProof::from_bytes(&co.params, r.part(len)?)?;
        let digits = r.ext()?;
        let batch = ClaimBatchProof { rounds: r.rounds()?, value: r.ext()? };
        r.finish()?;
        Some(Self { twist, digits, batch })
    }
}

/// Twist's claims by column: `Row` as `(point, value)`, `Rv` as `(point, value)`, the index bits.
type TwistClaims<V> = ((Vec<BinExt>, V), (Vec<BinExt>, V), Vec<V>);

impl MemPortCo {
    /// The accesses of `host` on the memory `map` places, `image` its initial words by index. The
    /// caller has checked that the memory may hold every address of the map.
    pub fn new(layout: &Layout, host: SegId, digits: SegId, map: KeyMap, image: Vec<u64>, accesses: Vec<MemAccess>) -> Result<Self, TwistError> {
        if !map.ok() || accesses.is_empty() {
            return Err(TwistError::Params("a memory port has accesses and a map with a pivot for each vector"));
        }
        let widths = digits_of(map.index_bits()).ok_or(TwistError::Params("the index's digits fit one word"))?;
        let params = TwistParams::with_digits(map.index_bits(), cycle_vars(accesses.len()), widths)?.with_shared_address();
        let segs = layout.segments();
        let words = segs.get(host.0).map_or(0, |s| 1usize << s.vars.saturating_sub(BIT_VARS));
        if params.row_vars() != BIT_VARS + 1
            || segs.get(digits.0).map(|s| s.vars) != Some(digits_vars(accesses.len()))
            || image.len() != 1 << params.log_k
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
        let mut w = TwistWitness { ra: Vec::with_capacity(n), wa: Vec::new(), rv: Vec::with_capacity(n), wv: Vec::with_capacity(n), inc: Vec::with_capacity(n) };
        for j in 0..n {
            let a = self.access(j);
            w.ra.push(self.map.index(host[a.key]).ok_or(TwistError::Address)? as u32);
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
        let (mut row, mut rv, mut bits) = (None, None, Vec::new());
        for (column, point, value) in claims {
            match column {
                ColumnId::Row => row = Some((point, value)),
                ColumnId::Rv => rv = Some((point, value)),
                ColumnId::RaBit(b) if b == bits.len() => bits.push(value),
                _ => return Err(TwistError::Shape),
            }
        }
        match (row, rv) {
            (Some(row), Some(rv)) if bits.len() == self.params.log_k => Ok((row, rv, bits)),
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

    /// The gathers on the host of Twist's claims and the digits' value `digits` ([module docs](self)).
    fn host_claims<V: Val>(&self, layout: &Layout, (row, rv, bits): &TwistClaims<V>, digits: V, z: &[BinExt]) -> SegClaims<V, Gather> {
        let vars = layout.segment(self.host).vars;
        let (lane, r_prime) = rv.0.split_at(BIT_VARS);
        let (b, rest) = row.0.split_at(BIT_VARS);
        let (s, r6) = (rest[0], &rest[1..]);
        let eq_z = eq_table(z);
        let at_z = |word: u64| (0..64).fold(BinExt::ZERO, |a, u| if (word >> u) & 1 == 1 { a ^ eq_z[u] } else { a });
        let key = bits.iter().zip(&self.map.dirs).fold(V::from(at_z(self.map.base)), |a, (v, &d)| a + v.clone() * at_z(d));
        let claims = vec![
            (Gather { low: lane.to_vec(), terms: self.terms(r_prime, BinExt::ONE, |a| [Some(a.read), None]) }, rv.1.clone()),
            (Gather { low: z.to_vec(), terms: self.terms(r_prime, BinExt::ONE, |a| [Some(a.key), None]) }, key),
            (
                Gather {
                    low: b.to_vec(),
                    terms: self.terms(r6, BinExt::ONE ^ s, |a| if a.read == a.written { [None; 2] } else { [Some(a.read), Some(a.written)] }),
                },
                row.1.clone() + digits * s,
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
        Ok((MemPortProof { twist, digits, batch }, vec![claim, (table.layout.lift(self.digits, &point), value)]))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &MemPortProof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, TwistError> {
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
            let at = 3 * ((5 * j) % 85);
            let a = MemAccess { key: at, read: at + 1, written: if j % 3 == 1 { at + 2 } else { at + 1 } };
            let cell = cells.entry(key).or_insert_with(|| first(key));
            (host_words[a.key], host_words[a.read]) = (key, *cell);
            if a.written != a.read {
                *cell = (j as u64 + 1).wrapping_mul(0xD6E8_FEB8_6659_FD93);
                host_words[a.written] = *cell;
            }
            accesses.push(a);
        }
        let map = KeyMap::spanning((0..16).flat_map(|i| [DATA + 8 * i, STACK + 8 * i])).unwrap();
        assert_eq!(map.index_bits(), 5);
        let image = map.addresses().into_iter().map(first).collect();
        let co = MemPortCo::new(&layout, host, digits, map, image, accesses.clone()).unwrap();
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
        let proof = MemPortProof::from_bytes(&co, &proof.to_bytes()).expect("the encoding decodes");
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

    #[test]
    fn the_map_spans_its_keys_and_reads_indices_back() {
        let keys = [DATA + 24, DATA + 64, STACK, STACK + 8, DATA + 24];
        let m = KeyMap::spanning(keys).unwrap();
        assert!(m.ok());
        for k in keys {
            assert_eq!(m.address(m.index(k).unwrap()), k);
        }
        assert_eq!(KeyMap::from_bytes(&m.to_bytes()), Some(m.clone()));
        for (i, a) in m.addresses().into_iter().enumerate() {
            assert_eq!((m.address(i), m.index(a)), (a, Some(i)));
        }
        assert_eq!(m.index(DATA + 1), None);
        assert!((2..=27).all(|k| digits_of(k).is_some()));
    }
}
