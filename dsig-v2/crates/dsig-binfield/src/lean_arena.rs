//! One evaluation of the compiled `BinPcs` opening verifier, `Dsig.Verifier.BinPcsC`
//! (dsig-v2/lean/Dsig/Verifier/BinPcsC.lean, compiled and linked by `build.rs`): the state its
//! operations `bp_*` act on, reached through the address every call carries as its first
//! argument, so the compiled code keeps no global state.
//!
//! The Lean proofs (`Dsig.Verifier.BinPcsCCoins`) are about the instance whose operations are
//! `Dsig.Spine.BinPcsVerify`'s (`Dsig.Verifier.BinPcsCModel.instModel`). What the operations here
//! must do for a theorem there to describe a run here:
//!
//! * handles name `GF(2^320)` values that never change: `zero`, `one`, and every value an
//!   operation makes (`pext`, `draw_ext`); a handle that names no value fails the evaluation;
//! * `word(i)`: word `i` of the statement (the parameters' `descriptor_words`), zero past them;
//! * `pext(k, i)`, `pword(k, i)`: the proof's values and words by kind, zero past what it holds
//!   (`BinPcsCModel.pextM`, `pwordM`), read in the proof's bytes at the places the compiled parser
//!   gives ([`crate::lean_bytes`]): the proof is `BinPcsVerify.decodeProof` of those bytes
//!   (`BinPcsBytesCSound.parse_iff`, `parse_reads`), and bytes it does not decode fail the
//!   evaluation;
//! * the token is `len + 2^32 lenW` of the two scratch lists, which only grow: `push(t, h)` and
//!   `push_w(t, w)` append when `t` is the current token, `get(t, i)` and `get_w(t, i)` read an
//!   entry below the token's length, and a transcript operation takes the current token and
//!   returns it; anything else fails the evaluation, as does a list reaching `2^32` entries;
//!   `xor_bits(t, b, j, n, acc)` is `acc` xor the words `b + i` for the set bits `i < n` of `j`
//!   (`n <= 64`), each read as `get_w(t, b + i)` reads it; over scratch entries read as `get(t, _)` reads them,
//!   `pack(t, b, k)` is the word whose bit `u` is bit `k` of entry `b + u`'s value (`u < 64`),
//!   `prod(t, o, z, n, p)` the handle of `p (o_0 + z_0) ⋯ (o_(n-1) + z_(n-1))` (entries `o + j`,
//!   `z + j`), `dot(t, p, w, n, acc)` that of `acc + Σ_(u < n) e_(p + u) w_(w + u)` (entries times
//!   words, `mul_gf64`), and, when `t` is the current token, returning the new one:
//!   `sq_run(t, z, n)` pushes the squares of entries `z .. z + n`, `halve(t, s, x, n)` the entries
//!   `e_(s + 2i) + e_(s + 2i + 1) x` (`i < n`), `fc_layer(t, s, w, hb, n)` the pairs of a layer of
//!   `final_codeword` (`BinPcsCModel.fcLayerM`), `bfly(t, b, h, n)` the entries of `butterfly h`
//!   (`BinPcsCModel.bflyM`), and `sq_w(t, w, n)` pushes on the word list the squares in `GF(2^64)`
//!   of words `w .. w + n`;
//! * `align`, `absorb_word`, `absorb_ext`, `draw_ext`, `draw_word` are `BinTranscript`'s;
//!   `drawn` is the last word `draw_word` drew;
//! * `assert_zero(t, h)` fails the evaluation unless `h`'s value is zero;
//! * `claim(0, _)` is the number of claims, `claim(1, i)` the number of coordinates of claim
//!   `i`'s point, zero past them (`BinPcsCModel.claimM`); `cpt(i, j)` and `cval(i)` are claim
//!   `i`'s coordinate `j` and value as handles, zero past them;
//! * `mul`, `add`, `mul_g` (`BinExt::mul_gf64` by a word), `of_g` (`BinExt::from_gf64`), `mul_y`,
//!   `sq` (`BinExt::square`), `fold_pair(lo, hi, x, y, a, b)` (`pcs::fold_pair` at the words `x`,
//!   `y`) make the handle of the value they compute; `bit(h, k)` is bit `k` of `h`'s value
//!   (`BinExt::bit`, zero from `k = 320`); `gmul` is `GF2_64`'s product of two words, `ginv`
//!   its inverse of a word (zero at zero);
//! * digests are handles into the digest list, which only grows: `leaf_gf(t, tree, idx, i, n)`
//!   pushes `hash_field_leaf(tree, idx)` of opening `tree`'s base symbols `i .. i + n`,
//!   `leaf_ext(t, tree, idx, b, n)` that of the values of the scratch entries `b .. b + n`,
//!   `node(t, tree, lvl, idx, a, b)` `hash_node(tree, lvl, idx)` of the digests `a` and `b`,
//!   `iroot(t, i)` inner root `i`, `sib(t, s, j)` sibling `j` of opening `s`, all in the suite
//!   statement word 7 names (`BinPcsCModel.suiteW`; a leaf takes the symbols or entries there are, and
//!   a root or sibling past what the proof holds, or a handle that names no digest, fails the
//!   evaluation); `len_d` is the list's length, `assert_dig_eq(t, a, b)`
//!   fails the evaluation unless the two digests are equal; `dig_word(t, h, i)` is word `i`
//!   (little-endian) of digest `h`, zero past its bytes; `pword(3 | 4 | 5, s)` is opening `s`'s
//!   number of siblings, base symbols, extension symbols.
//!
//! A failed evaluation has no result.
//!
//! [`verify_opening`] is the verifier of every opening at `GF(2^320)` in the merged encoding with
//! full fibers, bare ([`crate::pcs::verify`], `verify_with_words`) or inside a proof
//! ([`crate::pcs::verify_bound`], `verify_bound_with_words`), reached through
//! [`crate::ChallengeField::verify_opening`]. On a statement that is a descriptor, the binding
//! word and the word claim's section ([`statement_words`]) and a proof whose bytes
//! `decodeProof` reads (any other is refused), the compiled entry decides as (Lean, at `BinPcsCModel.instModel`):
//!
//! * inside a proof, no word claim: `BinPcsVerify.verifyBound` (`BinPcsCWords.verifyBoundAll_model`);
//! * inside a proof, with a word claim: `BinPcsCWcVerify.verifyBoundWords`
//!   (`BinPcsCWcVerify.verifyBoundAll_words_model`);
//! * bare, no word claim: `BinPcsVerify.verify` (`BinPcsCBare.verifyBoundAll_bare_model`);
//! * bare, with a word claim: `BinPcsCWcVerify.verifyWords`
//!   (`BinPcsCBare.verifyBoundAll_bare_words_model`).
//!
//! The other exports are the entry's phases, which the tests run one at a time.

use crate::lean_bytes::OpeningBytes;
use crate::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleHash, DigestWidth, MerkleKind};
use crate::pcs::{BinCommitment, BinPcsError, BinPcsParams, Binding, FiberWire, OpeningEncoding, WordClaim};
use crate::{BinExt, BinPcsProof, BinTranscript, GF2_64};

unsafe extern "C" {
    fn bp_verify_bound(cx: u64, t: u64, rh: u64) -> u64;
}

#[cfg(test)]
unsafe extern "C" {
    fn bp_words_ok(cx: u64) -> u64;
    fn bp_coins(cx: u64, t: u64, rh: u64) -> u64;
    fn bp_algebra(cx: u64, t: u64, rh: u64) -> u64;
    fn bp_tw_table(cx: u64, t: u64) -> u64;
    fn bp_twiddle(cx: u64, t: u64, tb: u64, step: u64, j: u64) -> u64;
    fn bp_point(cx: u64, t: u64, tb: u64, step: u64, idx: u64) -> u64;
    fn bp_msort(cx: u64, t: u64, src: u64, n: u64) -> u64;
    fn bp_dedup_last(cx: u64, t: u64, n: u64) -> u64;
    fn bp_query_stages(cx: u64, t: u64, c0: u64, tb: u64, qb: u64, nq: u64, rh: u64) -> u64;
}

const ZERO_H: u64 = 0;
const ONE_H: u64 = 1;
const LOW: u64 = 0xffff_ffff;

/// The place `i` names in a list: past every list when it does not fit an address (`wasm32`'s are 32
/// bits), so a word the compiled code computes never names the entry its low bits do.
fn at(i: u64) -> usize {
    usize::try_from(i).unwrap_or(usize::MAX)
}

/// Addressed field-leaf hash matching `BinPcsVerify.hashLeaf` / `leafAddr` on every `u64`
/// `(tree, idx)` without panicking across the `extern "C"` boundary (`(tree << 56) | idx` for
/// TurboSHAKE, full big-endian `(tree, 0, idx)` header for Keccak).
fn hash_field_leaf<F: dsig_field::Field>(suite: BinMerkleHash, tree: u64, idx: u64, vals: &[F]) -> BinDigest {
    match suite.kind {
        MerkleKind::TurboShake => {
            let mut sponge = dsig_field::keccak::Sponge::new(12);
            for v in vals {
                v.absorb_bytes(&mut sponge);
            }
            sponge.absorb_u64((tree << 56) | idx);
            let mut out = [0u8; BIN_DIGEST_BYTES];
            sponge.finalize_into(dsig_field::keccak::DOMAIN_LEAF, &mut out[..suite.width.bytes()]);
            out
        }
        MerkleKind::Keccak => suite.hash_field_leaf(tree, idx, vals),
    }
}

// Opening verification can grow this table past a million 40-byte values.
// Doubling it then needs a contiguous 80 MiB allocation, even in a warm
// worker with plenty of freed space in smaller pieces. Wasm linear memory
// never shrinks. Store the same append-only sequence in 160 KiB pages.
#[cfg(any(target_arch = "wasm32", test))]
#[derive(Default)]
struct ValuePages {
    pages: Vec<Vec<BinExt>>,
    len: usize,
}

#[cfg(any(target_arch = "wasm32", test))]
impl ValuePages {
    const PAGE: usize = 4096;

    fn push(&mut self, value: BinExt) {
        let page = self.len / Self::PAGE;
        if page == self.pages.len() {
            self.pages.push(Vec::with_capacity(Self::PAGE));
        }
        self.pages[page].push(value);
        self.len += 1;
    }

    fn len(&self) -> usize {
        self.len
    }

    fn get(&self, i: usize) -> Option<&BinExt> {
        self.pages.get(i / Self::PAGE)?.get(i % Self::PAGE)
    }
}

#[cfg(target_arch = "wasm32")]
type Values = ValuePages;
#[cfg(not(target_arch = "wasm32"))]
type Values = Vec<BinExt>;

/// The state of one evaluation.
pub(crate) struct Arena<'a> {
    vals: Values,
    scratch: Vec<u64>,
    scratch_w: Vec<u64>,
    // Temporary kernel inputs, separate from the compiled program's handle stacks.
    ext_buf: Vec<BinExt>,
    base_buf: Vec<GF2_64>,
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    /// The proof, by its bytes; `None` when they are not an opening's, which fails the evaluation.
    proof: Option<OpeningBytes>,
    t: &'a mut BinTranscript,
    digs: Vec<BinDigest>,
    last: u64,
    failed: bool,
    /// The tests' operation counts. Products in `GF(2^320)` (`mul`), by a `GF(2^64)` word (`mul_g`), and in `GF(2^64)` (`gmul`).
    #[cfg(test)]
    pub(crate) products: [u64; 3],
    /// Squares in `GF(2^320)` (`sq`).
    #[cfg(test)]
    pub(crate) squares: u64,
    /// Folds of a pair (`fold_pair`).
    #[cfg(test)]
    pub(crate) fold_pairs: u64,
    /// Inverses in `GF(2^64)` (`ginv`).
    #[cfg(test)]
    pub(crate) inverses: u64,
    /// Leaf and node hashes (`leaf_gf`, `leaf_ext`, `node`).
    #[cfg(test)]
    pub(crate) hashes: u64,
}

impl<'a> Arena<'a> {
    /// An evaluation of the statement `words` and `claims` on `proof`, drawing from `t`.
    pub(crate) fn new(
        words: &'a [u64],
        claims: &'a [(Vec<BinExt>, BinExt)],
        proof: &'a BinPcsProof,
        t: &'a mut BinTranscript,
    ) -> Self {
        let proof = OpeningBytes::of(proof);
        let failed = proof.is_none();
        let mut vals = Values::default();
        vals.push(BinExt::ZERO);
        vals.push(BinExt::ONE);
        Self {
            vals,
            scratch: Vec::new(),
            scratch_w: Vec::new(),
            ext_buf: Vec::new(),
            base_buf: Vec::new(),
            words,
            claims,
            proof,
            t,
            digs: Vec::new(),
            last: 0,
            failed,
            #[cfg(test)]
            products: [0; 3],
            #[cfg(test)]
            squares: 0,
            #[cfg(test)]
            fold_pairs: 0,
            #[cfg(test)]
            inverses: 0,
            #[cfg(test)]
            hashes: 0,
        }
    }

    #[cfg(test)]
    pub(crate) fn failed(&self) -> bool {
        self.failed
    }

    /// The scratch list's values (`None` once a handle names no value).
    #[cfg(test)]
    pub(crate) fn scratch_values(&self) -> Option<Vec<BinExt>> {
        self.scratch.iter().map(|&h| self.vals.get(at(h)).copied()).collect()
    }

    #[cfg(test)]
    pub(crate) fn scratch_words(&self) -> &[u64] {
        &self.scratch_w
    }

    /// Put a digest the statement names (a commitment root) on the digest list; its handle.
    pub(crate) fn push_digest(&mut self, d: BinDigest) -> u64 {
        self.digs.push(d);
        (self.digs.len() - 1) as u64
    }

    fn token(&self) -> u64 {
        self.scratch.len() as u64 | (self.scratch_w.len() as u64) << 32
    }

    fn make(&mut self, v: BinExt) -> u64 {
        if v == BinExt::ZERO {
            return ZERO_H;
        }
        self.vals.push(v);
        (self.vals.len() - 1) as u64
    }

    fn value(&mut self, h: u64) -> BinExt {
        match self.vals.get(at(h)) {
            Some(&v) => v,
            None => {
                self.failed = true;
                BinExt::ZERO
            }
        }
    }

    /// A transcript operation's token: the current one, else the evaluation fails.
    fn current(&mut self, t: u64) -> bool {
        let ok = t == self.token();
        self.failed |= !ok;
        ok
    }

    fn pext(&mut self, k: u64, i: u64) -> u64 {
        let v = self.proof.as_ref().map_or(BinExt::ZERO, |p| p.pext(k, i));
        self.make(v)
    }

    fn pword(&self, k: u64, i: u64) -> u64 {
        self.proof.as_ref().map_or(0, |p| p.pword(k, i))
    }

    fn push(&mut self, t: u64, h: u64) -> u64 {
        if t != self.token() || at(h) >= self.vals.len() || self.scratch.len() as u64 >= LOW {
            self.failed = true;
            return self.token();
        }
        self.scratch.push(h);
        self.token()
    }

    fn get(&mut self, t: u64, i: u64) -> u64 {
        if i >= t & LOW || (t & LOW) as usize > self.scratch.len() {
            self.failed = true;
            return ZERO_H;
        }
        self.scratch[i as usize]
    }

    fn push_w(&mut self, t: u64, w: u64) -> u64 {
        if t != self.token() || self.scratch_w.len() as u64 >= LOW {
            self.failed = true;
            return self.token();
        }
        self.scratch_w.push(w);
        self.token()
    }

    fn get_w(&mut self, t: u64, i: u64) -> u64 {
        if i >= t >> 32 || (t >> 32) as usize > self.scratch_w.len() {
            self.failed = true;
            return 0;
        }
        self.scratch_w[i as usize]
    }

    fn align(&mut self, t: u64) -> u64 {
        if self.current(t) {
            self.t.align();
        }
        t
    }

    fn absorb_word(&mut self, t: u64, w: u64) -> u64 {
        if self.current(t) {
            self.t.absorb_word(b"binpcs/lean", w);
        }
        t
    }

    fn absorb_ext(&mut self, t: u64, h: u64) -> u64 {
        let v = self.value(h);
        if self.current(t) {
            self.t.absorb_ext(b"binpcs/lean", &[v]);
        }
        t
    }

    fn draw_ext(&mut self, t: u64) -> u64 {
        if !self.current(t) {
            return t;
        }
        let v = self.t.challenge_ext();
        let h = self.make(v);
        self.push(t, h)
    }

    fn draw_word(&mut self, t: u64) -> u64 {
        if self.current(t) {
            self.last = self.t.draw_word();
        }
        t
    }

    fn assert_zero(&mut self, t: u64, h: u64) -> u64 {
        if self.value(h) != BinExt::ZERO {
            self.failed = true;
        }
        t
    }

    fn mul(&mut self, a: u64, b: u64) -> u64 {
        #[cfg(test)]
        { self.products[0] += 1; }
        let v = self.value(a) * self.value(b);
        self.make(v)
    }

    fn add(&mut self, a: u64, b: u64) -> u64 {
        let v = self.value(a) + self.value(b);
        self.make(v)
    }

    fn mul_g(&mut self, a: u64, g: u64) -> u64 {
        #[cfg(test)]
        { self.products[1] += 1; }
        let v = self.value(a).mul_gf64(GF2_64(g));
        self.make(v)
    }

    fn sq(&mut self, a: u64) -> u64 {
        #[cfg(test)]
        { self.squares += 1; }
        let v = self.value(a).square();
        self.make(v)
    }

    fn fold_pair(&mut self, lo: u64, hi: u64, x: u64, y: u64, a: u64, b: u64) -> u64 {
        #[cfg(test)]
        { self.fold_pairs += 1; }
        let v = crate::pcs::fold_pair(self.value(lo), self.value(hi), GF2_64(x), GF2_64(y), self.value(a), self.value(b));
        self.make(v)
    }

    /// The value of scratch entry `i` as `get(t, i)` reads it.
    fn entry(&mut self, t: u64, i: u64) -> BinExt {
        let h = self.get(t, i);
        self.value(h)
    }

    fn pack(&mut self, t: u64, b: u64, k: u64) -> u64 {
        let mut w = 0u64;
        for u in 0..64u64 {
            let v = self.entry(t, b.wrapping_add(u));
            if k < 320 {
                w |= v.bit(k as usize) << u;
            }
        }
        w
    }

    fn prod(&mut self, t: u64, o: u64, z: u64, n: u64, p: u64) -> u64 {
        let mut acc = self.value(p);
        for j in 0..n {
            let x = self.entry(t, o.wrapping_add(j)) + self.entry(t, z.wrapping_add(j));
            acc *= x;
            #[cfg(test)]
            { self.products[0] += 1; }
            if self.failed {
                break;
            }
        }
        self.make(acc)
    }

    fn dot(&mut self, t: u64, p: u64, w: u64, n: u64, acc: u64) -> u64 {
        self.ext_buf.clear();
        self.base_buf.clear();
        let cap = n.min(1 << 16) as usize;
        self.ext_buf.reserve(cap);
        self.base_buf.reserve(cap);
        for u in 0..n {
            let e = self.entry(t, p.wrapping_add(u));
            let word = self.get_w(t, w.wrapping_add(u));
            self.ext_buf.push(e);
            self.base_buf.push(GF2_64(word));
            if self.failed {
                return ZERO_H;
            }
        }
        #[cfg(test)]
        { self.products[1] += n; }
        let v = self.value(acc) + crate::ext::dot_gf64(&self.ext_buf, &self.base_buf);
        self.make(v)
    }

    fn sq_run(&mut self, t: u64, z: u64, n: u64) -> u64 {
        if !self.current(t) {
            return self.token();
        }
        let t0 = t;
        let mut t = t;
        for j in 0..n {
            let v = self.entry(t0, z.wrapping_add(j)).square();
            let h = self.make(v);
            t = self.push(t, h);
            #[cfg(test)]
            { self.squares += 1; }
            if self.failed {
                break;
            }
        }
        t
    }

    fn halve(&mut self, t: u64, src: u64, x: u64, n: u64) -> u64 {
        if !self.current(t) {
            return self.token();
        }
        let (t0, mut t) = (t, t);
        for i in 0..n {
            let lo = self.entry(t0, src.wrapping_add(2 * i));
            let hi = self.entry(t0, src.wrapping_add(2 * i + 1));
            let h = self.make(lo + hi.mul_gf64(GF2_64(x)));
            t = self.push(t, h);
            #[cfg(test)]
            { self.products[1] += 1; }
            if self.failed {
                break;
            }
        }
        t
    }

    fn fc_layer(&mut self, t: u64, src: u64, twb: u64, hb: u64, n: u64) -> u64 {
        if !self.current(t) {
            return self.token();
        }
        let (t0, mut t) = (t, t);
        let half = 1u64.wrapping_shl(hb as u32);
        for u in 0..n {
            let j = u & half.wrapping_sub(1);
            let base = src.wrapping_add(u.wrapping_shr(hb as u32).wrapping_shl(hb.wrapping_add(1) as u32));
            let o = self.entry(t0, base.wrapping_add(half).wrapping_add(j));
            let tw = GF2_64(self.get_w(t0, twb.wrapping_add(j)));
            let lo = self.entry(t0, base.wrapping_add(j)) + o.mul_gf64(tw);
            let (a, b) = (self.make(lo), self.make(lo + o));
            t = self.push(t, a);
            t = self.push(t, b);
            #[cfg(test)]
            { self.products[1] += 1; }
            if self.failed {
                break;
            }
        }
        t
    }

    fn sq_w(&mut self, t: u64, wb: u64, n: u64) -> u64 {
        if !self.current(t) {
            return self.token();
        }
        let (t0, mut t) = (t, t);
        for u in 0..n {
            let x = GF2_64(self.get_w(t0, wb.wrapping_add(u)));
            t = self.push_w(t, (x * x).0);
            #[cfg(test)]
            { self.products[2] += 1; }
            if self.failed {
                break;
            }
        }
        t
    }

    fn bfly(&mut self, t: u64, b: u64, half: u64, n: u64) -> u64 {
        if !self.current(t) {
            return self.token();
        }
        let (t0, mut t) = (t, t);
        let m = 2u64.wrapping_mul(half);
        for i in 0..n {
            let x = self.get(t0, b.wrapping_add(i));
            let r = if m == 0 { i } else { i % m };
            let h = if r < half {
                x
            } else {
                let v = self.value(x) + self.entry(t0, b.wrapping_add(i).wrapping_sub(half));
                self.make(v)
            };
            t = self.push(t, h);
            if self.failed {
                break;
            }
        }
        t
    }

    fn xor_bits(&mut self, t: u64, b: u64, j: u64, n: u64, acc: u64) -> u64 {
        if n > 64 {
            self.failed = true;
            return 0;
        }
        let len = (t >> 32).min(self.scratch_w.len() as u64);
        let mut rest = if n < 64 { j & ((1u64 << n) - 1) } else { j };
        let mut acc = acc;
        while rest != 0 {
            let i = u64::from(rest.trailing_zeros());
            match b.checked_add(i).filter(|&k| k < len) {
                Some(k) => acc ^= self.scratch_w[k as usize],
                None => {
                    self.failed = true;
                    return 0;
                }
            }
            rest &= rest - 1;
        }
        acc
    }

    fn mul_y(&mut self, a: u64) -> u64 {
        let v = self.value(a).mul_y();
        self.make(v)
    }

    fn bit(&mut self, a: u64, k: u64) -> u64 {
        let v = self.value(a);
        if k < 320 { v.bit(k as usize) } else { 0 }
    }

    fn cpt(&mut self, i: u64, j: u64) -> u64 {
        let v = self.claims.get(at(i)).and_then(|(z, _)| z.get(at(j)).copied());
        self.make(v.unwrap_or(BinExt::ZERO))
    }

    fn cval(&mut self, i: u64) -> u64 {
        let v = self.claims.get(at(i)).map(|(_, v)| *v);
        self.make(v.unwrap_or(BinExt::ZERO))
    }

    /// The Merkle suite statement word 7 names: bit 1 Keccak, the width's code from bit 2
    /// (`BinPcsCModel.suiteW`).
    fn suite(&self) -> BinMerkleHash {
        let w = self.words.get(7).copied().unwrap_or(0);
        let width = match w >> 2 {
            1 => DigestWidth::W32,
            2 => DigestWidth::W40,
            _ => DigestWidth::W48,
        };
        if (w >> 1) & 1 == 1 { BinMerkleHash::keccak(width) } else { BinMerkleHash::turboshake(width) }
    }

    fn push_dig(&mut self, t: u64, d: Option<BinDigest>) -> u64 {
        match d {
            Some(d) if self.current(t) => self.digs.push(d),
            _ => self.failed = true,
        }
        t
    }

    fn dig(&mut self, h: u64) -> Option<BinDigest> {
        let d = self.digs.get(at(h)).copied();
        self.failed |= d.is_none();
        d
    }

    fn leaf_gf(&mut self, t: u64, tree: u64, idx: u64, i: u64, n: u64) -> u64 {
        let base = self.proof.as_ref().map_or_else(Vec::new, |p| p.base(tree, i, n));
        #[cfg(test)]
        { self.hashes += 1; }
        let d = hash_field_leaf(self.suite(), tree, idx, &base);
        self.push_dig(t, Some(d))
    }

    fn leaf_ext(&mut self, t: u64, tree: u64, idx: u64, b: u64, n: u64) -> u64 {
        let len = (t & LOW) as usize;
        let lo = at(b).min(len);
        let hi = lo.saturating_add(at(n)).min(len);
        self.ext_buf.clear();
        if self.scratch.get(lo..hi).is_some() {
            self.ext_buf.reserve(hi - lo);
            for i in lo..hi {
                let v = self.value(self.scratch[i]);
                self.ext_buf.push(v);
            }
        }
        #[cfg(test)]
        { self.hashes += 1; }
        let d = hash_field_leaf(self.suite(), tree, idx, &self.ext_buf);
        self.push_dig(t, Some(d))
    }

    fn node(&mut self, t: u64, tree: u64, lvl: u64, idx: u64, a: u64, b: u64) -> u64 {
        let d = match (self.dig(a), self.dig(b), u32::try_from(lvl)) {
            (Some(l), Some(r), Ok(lvl)) => {
                #[cfg(test)]
                { self.hashes += 1; }
                Some(self.suite().hash_node(tree, lvl, idx, &l, &r))
            }
            _ => None,
        };
        self.push_dig(t, d)
    }

    fn iroot(&mut self, t: u64, i: u64) -> u64 {
        let d = self.proof.as_ref().and_then(|p| p.root(i));
        self.push_dig(t, d)
    }

    fn sib(&mut self, t: u64, s: u64, j: u64) -> u64 {
        let d = self.proof.as_ref().and_then(|p| p.sibling(s, j));
        self.push_dig(t, d)
    }

    /// Word `i` (little-endian) of digest `h`, zero past its bytes (`BinPcsCModel`: `leNat` of
    /// bytes `8 i .. 8 i + 8`).
    fn dig_word(&mut self, h: u64, i: u64) -> u64 {
        let Some(d) = self.dig(h) else { return 0 };
        let lo = at(i).saturating_mul(8).min(d.len());
        let hi = lo.saturating_add(8).min(d.len());
        let mut w = [0u8; 8];
        w[..hi - lo].copy_from_slice(&d[lo..hi]);
        u64::from_le_bytes(w)
    }

    fn assert_dig_eq(&mut self, t: u64, a: u64, b: u64) -> u64 {
        match (self.dig(a), self.dig(b)) {
            (Some(x), Some(y)) if x == y => {}
            _ => self.failed = true,
        }
        t
    }

    /// Run `f` with the address the compiled code passes back to every operation.
    fn call(&mut self, f: impl FnOnce(u64) -> u64) -> u64 {
        let cx = self as *mut Self as usize as u64;
        f(cx)
    }
}

/// The arena an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`Arena::call`] passed for the duration of its call into the compiled
/// code, and nothing else borrows the arena meanwhile.
unsafe fn arena<'b>(cx: u64) -> &'b mut Arena<'b> {
    unsafe { &mut *(cx as usize as *mut Arena<'b>) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_zero(_cx: u64) -> u64 {
    ZERO_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_one(_cx: u64) -> u64 {
    ONE_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_word(cx: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    a.words.get(at(i)).copied().unwrap_or(0)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_pext(cx: u64, k: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.pext(k, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_pword(cx: u64, k: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.pword(k, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_push(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.push(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_get(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.get(t, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_push_w(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { arena(cx) }.push_w(t, w)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_get_w(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.get_w(t, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_align(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.align(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_absorb_word(cx: u64, t: u64, w: u64) -> u64 {
    unsafe { arena(cx) }.absorb_word(t, w)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_absorb_ext(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.absorb_ext(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_draw_ext(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.draw_ext(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_draw_word(cx: u64, t: u64) -> u64 {
    unsafe { arena(cx) }.draw_word(t)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_drawn(cx: u64, _t: u64) -> u64 {
    unsafe { arena(cx) }.last
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_claim(cx: u64, k: u64, i: u64) -> u64 {
    let a = unsafe { arena(cx) };
    match k {
        0 => a.claims.len() as u64,
        1 => a.claims.get(at(i)).map_or(0, |(z, _)| z.len() as u64),
        _ => 0,
    }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_assert_zero(cx: u64, t: u64, h: u64) -> u64 {
    unsafe { arena(cx) }.assert_zero(t, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.mul(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.add(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_mul_g(cx: u64, a: u64, g: u64) -> u64 {
    unsafe { arena(cx) }.mul_g(a, g)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_of_g(cx: u64, g: u64) -> u64 {
    unsafe { arena(cx) }.make(BinExt::from_gf64(GF2_64(g)))
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_mul_y(cx: u64, a: u64) -> u64 {
    unsafe { arena(cx) }.mul_y(a)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_sq(cx: u64, a: u64) -> u64 {
    unsafe { arena(cx) }.sq(a)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_fold_pair(cx: u64, lo: u64, hi: u64, x: u64, y: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.fold_pair(lo, hi, x, y, a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_xor_bits(cx: u64, t: u64, b: u64, j: u64, n: u64, acc: u64) -> u64 {
    unsafe { arena(cx) }.xor_bits(t, b, j, n, acc)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_pack(cx: u64, t: u64, b: u64, k: u64) -> u64 {
    unsafe { arena(cx) }.pack(t, b, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_prod(cx: u64, t: u64, o: u64, z: u64, n: u64, p: u64) -> u64 {
    unsafe { arena(cx) }.prod(t, o, z, n, p)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_sq_run(cx: u64, t: u64, z: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.sq_run(t, z, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_dot(cx: u64, t: u64, p: u64, w: u64, n: u64, acc: u64) -> u64 {
    unsafe { arena(cx) }.dot(t, p, w, n, acc)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_halve(cx: u64, t: u64, src: u64, x: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.halve(t, src, x, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_fc_layer(cx: u64, t: u64, src: u64, twb: u64, hb: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.fc_layer(t, src, twb, hb, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_sq_w(cx: u64, t: u64, wb: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.sq_w(t, wb, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_bfly(cx: u64, t: u64, b: u64, half: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.bfly(t, b, half, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_bit(cx: u64, a: u64, k: u64) -> u64 {
    unsafe { arena(cx) }.bit(a, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_gmul(_cx: u64, a: u64, b: u64) -> u64 {
    #[cfg(test)]
    {
        unsafe { arena(_cx) }.products[2] += 1;
    }
    (GF2_64(a) * GF2_64(b)).0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_ginv(_cx: u64, a: u64) -> u64 {
    #[cfg(test)]
    {
        unsafe { arena(_cx) }.inverses += 1;
    }
    GF2_64(a).inverse().0
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_cpt(cx: u64, i: u64, j: u64) -> u64 {
    unsafe { arena(cx) }.cpt(i, j)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_cval(cx: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.cval(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_leaf_gf(cx: u64, t: u64, tree: u64, idx: u64, i: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.leaf_gf(t, tree, idx, i, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_leaf_ext(cx: u64, t: u64, tree: u64, idx: u64, b: u64, n: u64) -> u64 {
    unsafe { arena(cx) }.leaf_ext(t, tree, idx, b, n)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_node(cx: u64, t: u64, tree: u64, lvl: u64, idx: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.node(t, tree, lvl, idx, a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_iroot(cx: u64, t: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.iroot(t, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_sib(cx: u64, t: u64, s: u64, j: u64) -> u64 {
    unsafe { arena(cx) }.sib(t, s, j)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_len_d(cx: u64, _t: u64) -> u64 {
    unsafe { arena(cx) }.digs.len() as u64
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_assert_dig_eq(cx: u64, t: u64, a: u64, b: u64) -> u64 {
    unsafe { arena(cx) }.assert_dig_eq(t, a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn bp_dig_word(cx: u64, _t: u64, h: u64, i: u64) -> u64 {
    unsafe { arena(cx) }.dig_word(h, i)
}

#[cfg(test)]
/// Whether the compiled code takes the statement `words` (`BinPcsC.wordsOk`).
pub(crate) fn words_ok(words: &[u64], proof: &BinPcsProof) -> bool {
    let mut t = BinTranscript::new(b"dsig-binfield/binpcs-lean/words");
    let mut a = Arena::new(words, &[], proof, &mut t);
    // SAFETY: the compiled code reaches the arena only through the operations above, each given
    // `cx`; the arena is not otherwise used until the call returns.
    let ok = a.call(|cx| unsafe { bp_words_ok(cx) });
    ok == 1 && !a.failed
}

#[cfg(test)]
/// Run the compiled replay of an opening inside a proof (`BinPcsC.coinsChecked`, the export
/// `bp_coins`: the binding, which at binding word `0` aligns, then `coinsAfter`) on `proof` at the
/// statement `words`, drawing from `t`. The arena after it:
/// on its scratch list `eta`, `alpha` and every round's pair (a tail round's as `(r, 0)`), on its
/// word list the grinding word and the drawn stage-0 fiber indices.
pub(crate) fn coins_bound<'a>(
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    proof: &'a BinPcsProof,
    t: &'a mut BinTranscript,
) -> Arena<'a> {
    let mut a = Arena::new(words, claims, proof, t);
    // SAFETY: as in `words_ok`.
    let tk = a.call(|cx| unsafe { bp_coins(cx, 0, 0) });
    if tk != a.token() {
        a.failed = true;
    }
    a
}

#[cfg(test)]
/// Run the compiled checks of an opening inside a proof before its query phase
/// (`BinPcsC.algebraChecked`, the export `bp_algebra`): the code's own checks of the statement,
/// the claims and the proof's lengths, the binding (at binding word `0` an align), the
/// transcript's coins, the column checks, the sum-check's last claim and the grinding checks. The
/// arena after it; a refusal is `failed()`.
pub(crate) fn algebra<'a>(
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    proof: &'a BinPcsProof,
    t: &'a mut BinTranscript,
) -> Arena<'a> {
    let mut a = Arena::new(words, claims, proof, t);
    // SAFETY: as in `words_ok`.
    let tk = a.call(|cx| unsafe { bp_algebra(cx, 0, 0) });
    if tk != a.token() {
        a.failed = true;
    }
    a
}

/// Run the compiled verifier of an opening (`BinPcsC.verifyBoundAll`, the export
/// `bp_verify_bound`) on `proof` for `claims` against the commitment root `root` at the statement
/// `words`, drawing from `t`: the checks before the query phase, the twiddle table, the drawn
/// indices sorted, the query phase. The arena after it; a refusal is `failed()`.
pub(crate) fn compiled_verify_bound<'a>(
    words: &'a [u64],
    claims: &'a [(Vec<BinExt>, BinExt)],
    proof: &'a BinPcsProof,
    root: BinDigest,
    t: &'a mut BinTranscript,
) -> Arena<'a> {
    let mut a = Arena::new(words, claims, proof, t);
    let rh = a.push_digest(root);
    // SAFETY: as in `words_ok`.
    let tk = a.call(|cx| unsafe { bp_verify_bound(cx, 0, rh) });
    if tk != a.token() {
        a.failed = true;
    }
    a
}

/// The verifier of an opening at `GF(2^320)` under `binding` (bare, or inside a proof that bound a
/// [`crate::pcs::BoundStatement`] before it), at the parameters `params`, with an optional claim `words` on the
/// committed words, in the fiber encoding `wire` ([`crate::pcs::verify`], `verify_with_words`,
/// [`crate::pcs::verify_bound`], `verify_bound_with_words`).
///
/// The statement's checks are the receiver's own: the parameters are the canonical ones
/// ([`crate::pcs::BinPcsParams::canonical`], which fixes the domain's offset at `2^d0`, the one
/// `BinPcsVerify.twBases` lays out) and, inside a proof, the bound statement names them and
/// `commitment`'s root, else [`BinPcsError::Shape`]. The proof's digests hold the parameters'
/// width, as those of a proof `decodeProof` reads do, else [`BinPcsError::Shape`]. Then the
/// compiled entry (`BinPcsC.verifyBoundAll`, the export `bp_verify_bound`) decides at the statement
/// [`statement_words`], the commitment's root the digest it compares the opening against and, for
/// a bare opening, the root it absorbs; a refusal is [`BinPcsError::Refused`].
///
/// The compiled entry does not cover the canopy-path encoding (descriptor word 7, bit 0) or the
/// reduced fiber encoding yet: such a statement is checked by the Rust replay
/// ([`crate::pcs::verify_replay`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_opening(
    binding: Binding<'_>,
    params: &BinPcsParams,
    commitment: &BinCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    proof: &BinPcsProof,
    wire: FiberWire,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    if params.encoding == OpeningEncoding::CanopyPaths || wire == FiberWire::Reduced {
        return crate::pcs::verify_replay(binding, params, commitment, claims, words, proof, wire, t);
    }
    if *params != params.canonical()? {
        return Err(BinPcsError::Shape);
    }
    if let Binding::InProof(bound) = binding
        && (bound.params() != params || *bound.root() != commitment.root)
    {
        return Err(BinPcsError::Shape);
    }
    if proof.digest_width != params.digest_width() || !proof.digests_hold_width() {
        return Err(BinPcsError::Shape);
    }
    // The witnesses [`crate::pcs::with_keccak_merkle_witness`] collects are the multiproofs the
    // Rust replay root-checks: when it is collecting, the replay runs on the opening the compiled
    // entry accepted, from the transcript as it was before the entry drew. The replay is also what
    // records a `verification_trace`.
    let recorder = (cfg!(feature = "verification-trace")
        || params.uses_keccak_merkle() && crate::pcs::keccak_merkle_witness_active())
    .then(|| t.clone());
    let statement = statement_words(params, binding, words);
    if compiled_verify_bound(&statement, claims, proof, commitment.root, t).failed {
        return Err(BinPcsError::Refused);
    }
    if let Some(mut before) = recorder {
        crate::pcs::verify_replay(binding, params, commitment, claims, words, proof, wire, &mut before)?;
    }
    Ok(())
}

/// The compiled entry's statement: the parameters' descriptor words, the binding word
/// (`BinPcsC.bindW`: `1` bare, `0` inside a proof), then, when there is a word claim, its section
/// (`BinPcsC.wcBase`): `1 + n` for `n` terms, per term its index and its weight's five limbs, then
/// the value's five limbs.
pub(crate) fn statement_words(params: &BinPcsParams, binding: Binding<'_>, words: Option<&WordClaim>) -> Vec<u64> {
    let mut out = params.descriptor_words();
    out.push(u64::from(matches!(binding, Binding::Bare)));
    if let Some(wc) = words {
        out.reserve(6 + 6 * wc.terms.len());
        out.push(1 + wc.terms.len() as u64);
        for (i, w) in &wc.terms {
            out.push(*i as u64);
            out.extend(w.0.iter().map(|c| c.0));
        }
        out.extend(wc.value.0.iter().map(|c| c.0));
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcs::{BoundStatement, commit, open_bound_with_coins, verify_bound, verify_replay};
    use crate::poly::mle_eval_bits;
    use crate::{BinTarget, Destination};
    use dsig_field::rng::SplitMix64;

    /// The Rust replay of an opening inside a proof without a word claim, full fibers.
    fn replay(
        bound: &BoundStatement,
        commitment: &crate::pcs::BinCommitment,
        claims: &[(Vec<BinExt>, BinExt)],
        proof: &BinPcsProof,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        verify_replay(Binding::InProof(bound), bound.params(), commitment, claims, None, proof, FiberWire::Full, t)
    }

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn paged_handles_keep_their_values_across_boundaries() {
        let mut vals = ValuePages::default();
        let value = |i| BinExt::from_gf64(GF2_64(i as u64));
        for i in 0..2 * ValuePages::PAGE + 3 {
            assert_eq!(vals.len(), i);
            assert_eq!(vals.get(i), None);
            vals.push(value(i));
        }
        for i in 0..vals.len() {
            assert_eq!(vals.get(i), Some(&value(i)));
        }
        assert_eq!(vals.get(vals.len()), None);
        assert_eq!(vals.get(usize::MAX), None);
    }

    /// Each operation, called as the compiled code calls it but outside its terms, fails the
    /// evaluation or reads the zero `BinPcsCModel` reads there; none panics, which across
    /// `extern "C"` would abort the process.
    #[test]
    fn operations_outside_their_terms_fail_the_evaluation() {
        const M: u64 = u64::MAX;
        const HI: u64 = 1 << 32;
        let (params, _, claims, mut proof, start) = honest_case(14, BinTarget::Qrom128, Destination::Offchain, 1, 31);
        let root: BinDigest = core::array::from_fn(|i| i as u8 + 1);
        (proof.inner_roots, proof.digest_width) = (vec![root], DigestWidth::W48);
        let desc = params.descriptor_words();
        // `f` on an evaluation whose lists hold `[1, 0]` and `[5, 6]` and one digest.
        let run = |f: &dyn Fn(u64, u64) -> u64| {
            let mut t = start.clone();
            let mut a = Arena::new(&desc, &claims, &proof, &mut t);
            a.push_digest(root);
            let tk = [ONE_H, ZERO_H].into_iter().fold(0, |tk, h| a.push(tk, h));
            let tk = [5, 6].into_iter().fold(tk, |tk, w| a.push_w(tk, w));
            assert!(!a.failed && tk == 2 + 2 * HI);
            let v = a.call(|cx| f(cx, tk));
            (v, a.failed)
        };
        let word = |i: usize| u64::from_le_bytes(root[8 * i..8 * i + 8].try_into().unwrap());
        for i in 0..8u64 {
            let want = if i < 6 { word(i as usize) } else { 0 };
            assert_eq!(run(&|cx, _| unsafe { bp_pword(cx, 2, i) }), (want, false), "word {i} of inner root 0");
            assert_eq!(run(&|cx, t| unsafe { bp_dig_word(cx, t, 0, i) }), (want, false), "word {i} of the digest");
        }
        let zero: [(&str, &dyn Fn(u64, u64) -> u64); 9] = [
            ("word", &|cx, _| unsafe { bp_word(cx, M) }),
            ("pword", &|cx, _| (0..8).filter(|&k| k != 1).fold(0, |acc, k| acc | unsafe { bp_pword(cx, k, M) | bp_pword(cx, 2, 8) })),
            ("pext", &|cx, _| (0..8).fold(0, |acc, k| acc | unsafe { bp_pext(cx, k, M) | bp_pext(cx, M, 0) })),
            ("claim", &|cx, _| unsafe { bp_claim(cx, 1, M) | bp_claim(cx, M, 0) }),
            ("cpt", &|cx, _| unsafe { bp_cpt(cx, M, 0) | bp_cpt(cx, 0, M) }),
            ("cval", &|cx, _| unsafe { bp_cval(cx, M) }),
            ("dig_word", &|cx, t| unsafe { bp_dig_word(cx, t, 0, M) | bp_dig_word(cx, t, 0, 1 << 61) }),
            ("bit", &|cx, _| unsafe { bp_bit(cx, ONE_H, 320) | bp_bit(cx, ONE_H, M) }),
            ("ginv", &|cx, _| unsafe { bp_ginv(cx, 0) }),
        ];
        for (what, f) in zero {
            assert_eq!(run(f), (0, false), "{what}");
        }
        assert_eq!(run(&|cx, t| unsafe { bp_xor_bits(cx, t, 0, 3, 64, 1) }), (1 ^ 5 ^ 6, false));
        // A leaf takes the symbols and entries there are.
        assert!(!run(&|cx, t| unsafe { bp_leaf_ext(cx, bp_leaf_gf(cx, t, M, 0, M, M), 1, 0, 1, M) }).1);
        let fails: [(&str, &dyn Fn(u64, u64) -> u64); 28] = [
            ("xor_bits of 65 bits", &|cx, t| unsafe { bp_xor_bits(cx, t, 0, 1, 65, 0) }),
            ("xor_bits past the list", &|cx, t| unsafe { bp_xor_bits(cx, t, 0, 4, 3, 0) }),
            ("xor_bits from 2^64 - 1", &|cx, t| unsafe { bp_xor_bits(cx, t, M, 2, 2, 0) }),
            ("push through a stale token", &|cx, t| unsafe { bp_push(cx, t - 1, ONE_H) }),
            ("push of no value", &|cx, t| unsafe { bp_push(cx, t, M) }),
            ("get at the token", &|cx, t| unsafe { bp_get(cx, t, 2) }),
            ("get through a token past the list", &|cx, t| unsafe { bp_get(cx, t + 1, 0) }),
            ("push_w through a stale token", &|cx, t| unsafe { bp_push_w(cx, t - HI, 1) }),
            ("get_w at the token", &|cx, t| unsafe { bp_get_w(cx, t, 2) }),
            ("get_w through a token past the list", &|cx, t| unsafe { bp_get_w(cx, t + HI, 0) }),
            ("align through a stale token", &|cx, t| unsafe { bp_align(cx, t - 1) }),
            ("draw_ext through a stale token", &|cx, t| unsafe { bp_draw_ext(cx, t - 1) }),
            ("mul of no value", &|cx, _| unsafe { bp_mul(cx, M, ONE_H) }),
            ("assert_zero of one", &|cx, t| unsafe { bp_assert_zero(cx, t, ONE_H) }),
            ("pack past the list", &|cx, t| unsafe { bp_pack(cx, t, 0, 0) }),
            ("prod of 2^64 - 1 factors", &|cx, t| unsafe { bp_prod(cx, t, 0, 0, M, ONE_H) }),
            ("dot of 2^64 - 1 terms", &|cx, t| unsafe { bp_dot(cx, t, 0, 0, M, ZERO_H) }),
            ("sq_run of 2^64 - 1 entries", &|cx, t| unsafe { bp_sq_run(cx, t, 0, M) }),
            ("halve of 2^64 - 1 pairs", &|cx, t| unsafe { bp_halve(cx, t, 0, 3, M) }),
            ("fc_layer at half 2^64", &|cx, t| unsafe { bp_fc_layer(cx, t, 0, 0, 64, M) }),
            ("sq_w of 2^64 - 1 words", &|cx, t| unsafe { bp_sq_w(cx, t, 0, M) }),
            ("bfly at half 0", &|cx, t| unsafe { bp_bfly(cx, t, 0, 0, M) }),
            ("bfly at half 2^63", &|cx, t| unsafe { bp_bfly(cx, t, 0, 1 << 63, M) }),
            ("node at level 2^32", &|cx, t| unsafe { bp_node(cx, t, 0, HI, 0, 0, 0) }),
            ("node of no digest", &|cx, t| unsafe { bp_node(cx, t, 0, 0, 0, 0, M) }),
            ("no inner root", &|cx, t| unsafe { bp_iroot(cx, t, M) }),
            ("no sibling", &|cx, t| unsafe { bp_sib(cx, t, 0, M) }),
            ("equality with no digest", &|cx, t| unsafe { bp_assert_dig_eq(cx, t, 0, 1) }),
        ];
        for (what, f) in fails {
            assert!(run(f).1, "{what}");
        }
    }

    /// The compiled replay draws what the prover drew and leaves the transcript where the Rust
    /// verifier leaves it, on openings at plan-table shapes (one and two stages, one and several
    /// claims, with and without grinding).
    #[test]
    fn compiled_coins_bound_match_the_rust_replay() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 1u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 2),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 3),
            (18, BinTarget::Everyday80, Destination::Offchain, 2, 5),
            (20, BinTarget::Common128, Destination::Chain, 1, 4),
            (20, BinTarget::Common128, Destination::Offchain, 1, 6),
        ] {
            let mut rng = SplitMix64::new(seed);
            let params = BinPcsParams::for_destination(n, target, dest).expect("a plan-table shape");
            let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
                .map(|_| {
                    let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
                    let v = mle_eval_bits(&words, &z);
                    (z, v)
                })
                .collect();
            let bound = BoundStatement::new(&params, &comm);
            let start = BinTranscript::new(b"binpcs-lean/coins");
            let (proof, coins) =
                open_bound_with_coins(&bound, &state, &claims, None, &mut start.clone()).expect("honest opening");

            let desc = params.descriptor_words();
            assert!(words_ok(&desc, &proof), "n = {n} {target:?}: the code takes the descriptor");
            let mut tl = start.clone();
            let a = coins_bound(&desc, &claims, &proof, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?}");
            let s = a.scratch_values().expect("handles");
            let total_folds = params.word_vars - params.final_vars;
            assert_eq!(s.len(), 2 + 2 * params.word_vars);
            assert_eq!((s[0], s[1]), (coins.eta, coins.ring_alpha));
            let folds: Vec<(BinExt, BinExt)> = (0..total_folds).map(|j| (s[2 + 2 * j], s[3 + 2 * j])).collect();
            assert_eq!(folds, coins.folds);
            assert!((total_folds..params.word_vars).all(|j| s[3 + 2 * j] == BinExt::ZERO));
            let ws = a.scratch_words();
            assert_eq!(ws.len(), 1 + params.queries);
            if params.pow_bits > 0 {
                assert_eq!(ws[0] & ((1u64 << params.pow_bits) - 1), 0, "the grinding word passes");
            }
            let mut q: Vec<usize> = ws[1..].iter().map(|&x| x as usize).collect();
            q.sort_unstable();
            q.dedup();
            assert_eq!(q, coins.queries);
            drop(a);

            let mut tr = start.clone();
            assert_eq!(replay(&bound, &comm, &claims, &proof, &mut tr), Ok(()));
            assert_eq!(tl.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the Rust's does");
            assert_eq!((tl.pending_len(), tl.squeeze_pos()), (tr.pending_len(), tr.squeeze_pos()));
        }
    }

    /// An honest opening at a plan-table shape: its parameters, bound statement, commitment,
    /// claims, proof and the transcript before it.
    /// The compiled sort of the `q` words from `src` (`BinPcsC.msortGo`, then `dedupGo` of its
    /// last `q` words, as `verifyBoundC` runs them): the first word of the result and the token.
    fn sort_queries(a: &mut Arena<'_>, t: u64, src: u64, q: u64) -> (u64, u64) {
        // SAFETY: as in `words_ok`.
        let ts = a.call(|cx| unsafe { bp_msort(cx, t, src, q) });
        // SAFETY: as in `words_ok`.
        (ts >> 32, a.call(|cx| unsafe { bp_dedup_last(cx, ts, q) }))
    }

    fn honest_case(
        n: usize,
        target: BinTarget,
        dest: Destination,
        k: usize,
        seed: u64,
    ) -> (BinPcsParams, crate::pcs::BinCommitment, Vec<(Vec<BinExt>, BinExt)>, BinPcsProof, BinTranscript) {
        let mut rng = SplitMix64::new(seed);
        let params = BinPcsParams::for_destination(n, target, dest).expect("a plan-table shape");
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (comm, state) = commit(&params, &words);
        let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
            .map(|_| {
                let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        let bound = BoundStatement::new(&params, &comm);
        let start = BinTranscript::new(b"binpcs-lean/algebra");
        let (proof, _) =
            open_bound_with_coins(&bound, &state, &claims, None, &mut start.clone()).expect("honest opening");
        (params, comm, claims, proof, start)
    }

    /// Verifying a single-stage opening of full fibers records its trace, with the fold
    /// challenges the compiled verifier drew.
    #[cfg(feature = "verification-trace")]
    #[test]
    fn a_compiled_verification_is_traced() {
        let (params, comm, claims, proof, start) = honest_case(14, BinTarget::Qrom128, Destination::Offchain, 1, 21);
        assert_eq!(params.fold_schedule.len(), 1);
        let bound = BoundStatement::new(&params, &comm);
        assert_eq!(verify_bound(&bound, &comm, &claims, &proof, &mut start.clone()), Ok(()));
        let trace = crate::pcs::verification_trace::take().expect("a trace");
        let desc = params.descriptor_words();
        let mut t = start.clone();
        let a = coins_bound(&desc, &claims, &proof, &mut t);
        let s = a.scratch_values().expect("handles");
        let folds: Vec<(BinExt, BinExt)> =
            (0..params.word_vars - params.final_vars).map(|j| (s[2 + 2 * j], s[3 + 2 * j])).collect();
        assert_eq!(trace.folds, folds);
        assert_eq!(trace.base_fibers, proof.openings[0].base_fibers);
        assert!(crate::pcs::verification_trace::take().is_none());
    }

    /// The compiled checks before the query phase (the coins, the column checks, the sum-check's
    /// last claim, grinding) take every honest opening and leave the transcript where the Rust
    /// verifier's does, and refuse every opening with a changed lane, claim value, sum-check
    /// message, fold term or final coefficient, which the Rust verifier refuses too.
    #[test]
    fn compiled_algebra_agrees_with_the_rust_verifier() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 11u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 12),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 13),
            (20, BinTarget::Common128, Destination::Offchain, 1, 14),
        ] {
            let (params, comm, claims, proof, start) = honest_case(n, target, dest, k, seed);
            let bound = BoundStatement::new(&params, &comm);
            let desc = params.descriptor_words();
            let mut tl = start.clone();
            let a = algebra(&desc, &claims, &proof, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?}: the compiled checks take an honest opening");
            let products = a.products;
            drop(a);
            let mut tr = start.clone();
            assert_eq!(replay(&bound, &comm, &claims, &proof, &mut tr), Ok(()));
            assert_eq!(tl.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the Rust's does");
            assert!(products[0] > 0 && products[1] > 0 && products[2] > 0);

            let one = BinExt::ONE;
            let mut cases: Vec<(&str, Vec<(Vec<BinExt>, BinExt)>, BinPcsProof)> = Vec::new();
            let mut p = proof.clone();
            p.lane_evals[k - 1][5] += one;
            cases.push(("lane", claims.clone(), p));
            let mut c = claims.clone();
            c[0].1 += one;
            cases.push(("claim value", c, proof.clone()));
            let mut p = proof.clone();
            p.sumcheck[params.word_vars - 1][0] += one;
            cases.push(("last sum-check message", claims.clone(), p));
            let mut p = proof.clone();
            p.fold_terms[0][1] += one;
            cases.push(("fold term", claims.clone(), p));
            let mut p = proof.clone();
            p.final_coeffs[0] += one;
            cases.push(("final coefficient", claims.clone(), p));
            for (what, c, p) in &cases {
                let mut tr = start.clone();
                assert!(replay(&bound, &comm, c, p, &mut tr).is_err(), "n = {n} {target:?} {what}");
                let mut tl = start.clone();
                assert!(algebra(&desc, c, p, &mut tl).failed(), "n = {n} {target:?}: a changed {what} is refused");
            }
        }
    }

    /// The compiled twiddle table (`BinPcsC.twTable`) with `twiddleC` and `pointC` read from it is
    /// `Subspaces::coset(d0, word_vars + 1)` at every step, and the compiled sort of the drawn
    /// stage-0 fiber indices (`BinPcsC.msortGo`, `dedupGo`) is `sort_unstable` then `dedup`, on the coins of
    /// openings at plan-table shapes and on a list with repeats.
    #[test]
    fn compiled_twiddles_and_query_sort_match_the_rust() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 21u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 22),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 23),
            (20, BinTarget::Common128, Destination::Offchain, 1, 24),
        ] {
            let (params, _comm, claims, proof, start) = honest_case(n, target, dest, k, seed);
            let desc = params.descriptor_words();
            let mut tl = start.clone();
            let mut a = coins_bound(&desc, &claims, &proof, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?}");
            let t0 = a.token();
            let tb = t0 >> 32;
            // SAFETY: as in `words_ok`.
            let t1 = a.call(|cx| unsafe { bp_tw_table(cx, t0) });
            assert!(!a.failed() && t1 == a.token(), "n = {n} {target:?}: the table is pushed");
            let d0 = params.word_vars + params.log_inv_rate;
            let steps = params.word_vars + 1;
            assert_eq!((t1 >> 32) - tb, (steps * (d0 + 1)) as u64);
            let sub = crate::pcs::Subspaces::coset(d0, steps);
            let mut rng = SplitMix64::new(seed);
            for step in 0..steps {
                let width = d0.saturating_sub(step + 1);
                for r in 0..24u64 {
                    let j = if r < 4 { r } else { rng.next_u64() } & ((1u64 << width) - 1);
                    // SAFETY: as in `words_ok`.
                    let got = a.call(|cx| unsafe { bp_twiddle(cx, t1, tb, step as u64, j) });
                    assert_eq!(got, sub.twiddle(step, j as usize).0, "n = {n} step {step} j {j}");
                    let idx = (j << 1) | (r & 1);
                    // SAFETY: as in `words_ok`.
                    let got = a.call(|cx| unsafe { bp_point(cx, t1, tb, step as u64, idx) });
                    assert_eq!(got, sub.point(step, idx as usize).0, "n = {n} step {step} idx {idx}");
                }
            }
            assert_eq!(a.inverses, steps as u64);
            let q = params.queries as u64;
            let (qb, t2) = sort_queries(&mut a, t1, 1, q);
            assert!(!a.failed() && t2 == a.token());
            let mut want = a.scratch_words()[1..1 + q as usize].to_vec();
            want.sort_unstable();
            assert_eq!(a.scratch_words()[qb as usize - want.len()..qb as usize], want[..], "n = {n} {target:?}: sorted");
            want.dedup();
            assert_eq!(a.scratch_words()[qb as usize..], want[..], "n = {n} {target:?}: the sorted queries");
        }
        // A list with repeats, the largest word the code takes and zero.
        let params = BinPcsParams::for_target(14, BinTarget::Qrom128).expect("a plan-table shape");
        let desc = params.descriptor_words();
        let (_, _, _, proof, start) = honest_case(14, BinTarget::Qrom128, Destination::Offchain, 1, 25);
        let mut t = start.clone();
        let mut a = Arena::new(&desc, &[], &proof, &mut t);
        let list = [7u64, 3, 7, 0, u64::MAX - 1, 3, 12, 0, 7];
        a.scratch_w.extend_from_slice(&list);
        let t0 = a.token();
        let (qb, t1) = sort_queries(&mut a, t0, 0, list.len() as u64);
        assert!(!a.failed() && t1 == a.token());
        assert_eq!(a.scratch_words()[qb as usize..], [0, 3, 7, 12, u64::MAX - 1]);
        // Every length to 40, in an order with runs and repeats, and the words the code reads
        // ending exactly at the list's end.
        for len in 0..40u64 {
            let start = a.scratch_words().len() as u64;
            let words: Vec<u64> = (0..len).map(|i| (i * 7919 + len) % 13 + (i % 3) * (u64::MAX / 4)).collect();
            a.scratch_w.extend_from_slice(&words);
            let t0 = a.token();
            let (qb, t1) = sort_queries(&mut a, t0, start, len);
            assert!(!a.failed() && t1 == a.token());
            let mut want = words.clone();
            want.sort_unstable();
            want.dedup();
            assert_eq!(a.scratch_words()[qb as usize..], want[..], "length {len}");
        }
    }

    /// One evaluation of the compiled query phase on `proof` against the commitment root `root`:
    /// the checks before the query phase (for the coins), the twiddle table, the drawn indices
    /// sorted by the compiled sort, then `BinPcsC.queryStages` (every stage's fibers rebuilt, its
    /// Merkle opening checked, its fibers folded, the final codeword at the last stage's
    /// positions). Whether it was refused, the hashes it asked for, and the last stage's fiber
    /// indices with their folds.
    fn query_run(
        params: &BinPcsParams,
        claims: &[(Vec<BinExt>, BinExt)],
        proof: &BinPcsProof,
        root: BinDigest,
        start: &BinTranscript,
    ) -> (bool, u64, Vec<(usize, BinExt)>) {
        let desc = params.descriptor_words();
        let mut tl = start.clone();
        let mut a = algebra(&desc, claims, proof, &mut tl);
        assert!(!a.failed(), "the checks before the query phase take the proof");
        let t0 = a.token();
        // SAFETY: as in `words_ok`.
        let tt = a.call(|cx| unsafe { bp_tw_table(cx, t0) });
        let (qb, t1) = sort_queries(&mut a, tt, 1, params.queries as u64);
        let tb = t0 >> 32;
        let nq = (t1 >> 32) - qb;
        let rh = a.push_digest(root);
        // SAFETY: as in `words_ok`.
        let t2 = a.call(|cx| unsafe { bp_query_stages(cx, t1, 0, tb, qb, nq, rh) });
        let refused = a.failed() || t2 != a.token();
        let w = a.scratch_words();
        let last = if refused {
            Vec::new()
        } else {
            let [pq, np, pfi] = [w[w.len() - 3], w[w.len() - 2], w[w.len() - 1]].map(|x| x as usize);
            let s = a.scratch_values().expect("handles");
            (0..np).map(|i| (w[pq + i] as usize, s[w[pfi + i] as usize])).collect()
        };
        (refused, a.hashes, last)
    }

    /// The compiled query phase takes the openings of honest proofs at plan-table shapes (one and
    /// several stages, TurboSHAKE and Keccak trees, 32- and 48-byte digests), the final codeword's
    /// check included, folds the last stage's fibers to the values `OpenedFibers::rebuild` folds
    /// them to, and asks for no more
    /// hashes than the leaves and the nodes the openings climb; a changed sibling (of stage 0 and
    /// of a later stage), a changed base symbol, a changed extension symbol of a later stage, a
    /// changed commitment root and an opening with a symbol missing are each refused by it and by
    /// the Rust replay (`verify_replay`).
    #[test]
    fn compiled_query_stages_agree_with_the_rust_verifier() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 31u64),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 32),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 33),
            (20, BinTarget::Common128, Destination::Offchain, 1, 34),
        ] {
            let (params, comm, claims, proof, start) = honest_case(n, target, dest, k, seed);
            let bound = BoundStatement::new(&params, &comm);
            assert_eq!(replay(&bound, &comm, &claims, &proof, &mut start.clone()), Ok(()));
            let (refused, hashes, last) = query_run(&params, &claims, &proof, comm.root, &start);
            assert!(!refused, "n = {n} {target:?}: the compiled query phase takes an honest opening");
            let leaves_and_nodes: usize = proof.openings.len() * params.queries * (params.word_vars + params.log_inv_rate);
            assert!(hashes > 0 && hashes as usize <= leaves_and_nodes, "n = {n} {target:?}: {hashes} hashes");
            let mut tl = start.clone();
            let desc = params.descriptor_words();
            let a = algebra(&desc, &claims, &proof, &mut tl);
            let s = a.scratch_values().expect("handles");
            let folds: Vec<(BinExt, BinExt)> = (0..params.total_folds()).map(|j| (s[2 + 2 * j], s[3 + 2 * j])).collect();
            let mut queries: Vec<usize> = a.scratch_words()[1..1 + params.queries].iter().map(|&x| x as usize).collect();
            queries.sort_unstable();
            queries.dedup();
            let subs = params.subspaces(params.word_vars + 1);
            let fibers = crate::pcs::OpenedFibers::rebuild(&params, &proof, queries, &folds, &subs).expect("the shape holds");
            assert_eq!(last, fibers.last_folds, "n = {n} {target:?}: the last stage's folds");

            let n_stages = params.fold_schedule.len();
            let mut cases: Vec<(&str, BinPcsProof, BinDigest)> = Vec::new();
            assert!(!proof.openings[0].siblings.is_empty(), "n = {n} {target:?}: stage 0 sends siblings");
            let mut p = proof.clone();
            p.openings[0].siblings[0][0] ^= 1;
            cases.push(("stage-0 sibling", p, comm.root));
            let mut p = proof.clone();
            p.openings[0].base_fibers[0].0 ^= 1;
            cases.push(("base symbol", p, comm.root));
            let mut root = comm.root;
            root[0] ^= 1;
            cases.push(("commitment root", proof.clone(), root));
            if n_stages > 1 {
                if !proof.openings[1].siblings.is_empty() {
                    let mut p = proof.clone();
                    p.openings[1].siblings[0][0] ^= 1;
                    cases.push(("stage-1 sibling", p, comm.root));
                }
                if !proof.openings[1].ext_fibers.is_empty() {
                    let mut p = proof.clone();
                    p.openings[1].ext_fibers[0] = p.openings[1].ext_fibers[0] ^ BinExt::ONE;
                    cases.push(("stage-1 extension symbol", p, comm.root));
                    let mut p = proof.clone();
                    p.openings[1].ext_fibers.pop();
                    cases.push(("stage-1 symbol missing", p, comm.root));
                }
            }
            for (what, p, root) in &cases {
                let c = crate::pcs::BinCommitment { root: *root };
                assert!(replay(&bound, &c, &claims, p, &mut start.clone()).is_err(), "n = {n} {target:?} {what}");
                let (refused, _, _) = query_run(&params, &claims, p, *root, &start);
                assert!(refused, "n = {n} {target:?}: a changed {what} is refused");
            }
        }
    }

    /// The number of the last stage's distinct positions in the honest run of `proof` (the
    /// positions the final codeword's check reads), from the compiled coins and
    /// `OpenedFibers::rebuild`.
    fn last_positions(params: &BinPcsParams, claims: &[(Vec<BinExt>, BinExt)], proof: &BinPcsProof, start: &BinTranscript) -> usize {
        let desc = params.descriptor_words();
        let mut tl = start.clone();
        let a = algebra(&desc, claims, proof, &mut tl);
        let s = a.scratch_values().expect("handles");
        let folds: Vec<(BinExt, BinExt)> = (0..params.total_folds()).map(|j| (s[2 + 2 * j], s[3 + 2 * j])).collect();
        let mut queries: Vec<usize> = a.scratch_words()[1..1 + params.queries].iter().map(|&x| x as usize).collect();
        queries.sort_unstable();
        queries.dedup();
        let subs = params.subspaces(params.word_vars + 1);
        crate::pcs::OpenedFibers::rebuild(params, proof, queries, &folds, &subs).expect("the shape holds").last_folds.len()
    }

    /// The verifier of an opening inside a proof at `GF(2^320)`, `pcs::verify_bound` (the compiled
    /// entry `BinPcsC.verifyBoundC`), decides as the Rust replay (`verify_replay`) does:
    /// at plan-table shapes (one and several stages and claims, chain and off-chain rows, with and
    /// without grinding, the final codeword's check in the point form and whole, both reached) it
    /// takes the honest opening and leaves the transcript where the Rust verifier leaves it, and on
    /// an opening with one value changed (a lane, a claim value, a sum-check message, a fold term,
    /// a low and the high final coefficient, the grinding nonce, a stage-0 sibling, a base symbol,
    /// the commitment root, a later stage's sibling and extension symbol, a later stage's symbol
    /// missing) it refuses exactly when the replay does, which for every change but the nonce's is
    /// always, with `BinPcsError::Refused`.
    #[test]
    fn verify_bound_decides_as_the_rust_replay() {
        let mut forms = [false; 2];
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 51u64),
            (14, BinTarget::Everyday80, Destination::Offchain, 1, 57),
            (16, BinTarget::Classical128, Destination::Offchain, 3, 52),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 53),
            (18, BinTarget::Everyday80, Destination::Offchain, 2, 54),
            (20, BinTarget::Common128, Destination::Chain, 1, 55),
            (20, BinTarget::Common128, Destination::Offchain, 1, 56),
        ] {
            let (params, comm, claims, proof, start) = honest_case(n, target, dest, k, seed);
            let bound = BoundStatement::new(&params, &comm);
            let desc = params.descriptor_words();
            let mut tr = start.clone();
            assert_eq!(replay(&bound, &comm, &claims, &proof, &mut tr), Ok(()));
            let mut tv = start.clone();
            assert_eq!(verify_bound(&bound, &comm, &claims, &proof, &mut tv), Ok(()));
            assert_eq!(tv.state(), tr.state(), "n = {n} {target:?}: verify_bound ends where the replay does");
            let mut tl = start.clone();
            let a = compiled_verify_bound(&desc, &claims, &proof, comm.root, &mut tl);
            assert!(!a.failed(), "n = {n} {target:?} {dest:?}: the compiled verifier takes an honest opening");
            let np = last_positions(&params, &claims, &proof, &start);
            forms[usize::from(np > (params.final_vars + 1) << (params.log_inv_rate - 1))] = true;
            assert!(a.hashes > 0 && a.products.iter().all(|&p| p > 0));
            drop(a);
            assert_eq!(tl.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the Rust's does");
            assert_eq!((tl.pending_len(), tl.squeeze_pos()), (tr.pending_len(), tr.squeeze_pos()));

            let one = BinExt::ONE;
            let mut cases: Vec<(&str, Vec<(Vec<BinExt>, BinExt)>, BinPcsProof, BinDigest, bool)> = Vec::new();
            let mut p = proof.clone();
            p.lane_evals[k - 1][5] += one;
            cases.push(("lane", claims.clone(), p, comm.root, true));
            let mut c = claims.clone();
            c[0].1 += one;
            cases.push(("claim value", c, proof.clone(), comm.root, true));
            let mut p = proof.clone();
            p.sumcheck[params.word_vars - 1][0] += one;
            cases.push(("last sum-check message", claims.clone(), p, comm.root, true));
            let mut p = proof.clone();
            p.fold_terms[0][1] += one;
            cases.push(("fold term", claims.clone(), p, comm.root, true));
            let mut p = proof.clone();
            p.final_coeffs[0] += one;
            cases.push(("final coefficient", claims.clone(), p, comm.root, true));
            let mut p = proof.clone();
            p.final_coeffs[1 << params.final_vars] += one;
            cases.push(("high final coefficient", claims.clone(), p, comm.root, true));
            let mut p = proof.clone();
            p.pow_nonce ^= 1;
            cases.push(("grinding nonce", claims.clone(), p, comm.root, false));
            if !proof.openings[0].siblings.is_empty() {
                let mut p = proof.clone();
                p.openings[0].siblings[0][0] ^= 1;
                cases.push(("stage-0 sibling", claims.clone(), p, comm.root, true));
            }
            let mut p = proof.clone();
            p.openings[0].base_fibers[0].0 ^= 1;
            cases.push(("base symbol", claims.clone(), p, comm.root, true));
            let mut root = comm.root;
            root[0] ^= 1;
            cases.push(("commitment root", claims.clone(), proof.clone(), root, true));
            if params.fold_schedule.len() > 1 {
                if !proof.openings[1].siblings.is_empty() {
                    let mut p = proof.clone();
                    p.openings[1].siblings[0][0] ^= 1;
                    cases.push(("stage-1 sibling", claims.clone(), p, comm.root, true));
                }
                if !proof.openings[1].ext_fibers.is_empty() {
                    let mut p = proof.clone();
                    p.openings[1].ext_fibers[0] = p.openings[1].ext_fibers[0] ^ BinExt::ONE;
                    cases.push(("stage-1 extension symbol", claims.clone(), p, comm.root, true));
                    let mut p = proof.clone();
                    p.openings[1].ext_fibers.pop();
                    cases.push(("stage-1 symbol missing", claims.clone(), p, comm.root, true));
                }
            }
            for (what, c, p, root, always) in &cases {
                let cm = crate::pcs::BinCommitment { root: *root };
                let bound = BoundStatement::new(&params, &cm);
                let rust = replay(&bound, &cm, c, p, &mut start.clone());
                assert!(!always || rust.is_err(), "n = {n} {target:?} {what}");
                let mut tl = start.clone();
                let refused = compiled_verify_bound(&desc, c, p, *root, &mut tl).failed();
                assert_eq!(refused, rust.is_err(), "n = {n} {target:?} {dest:?}: a changed {what}");
                let verdict = verify_bound(&bound, &cm, c, p, &mut start.clone());
                assert_eq!(verdict, if refused { Err(BinPcsError::Refused) } else { Ok(()) }, "n = {n} {target:?}: a changed {what}");
            }
        }
        assert_eq!(forms, [true, true], "the shapes reach the point form and the whole codeword");
    }

    /// With a claim on the committed words (`verify_bound_with_words`, full fibers, the hiding
    /// opening's form), the compiled entry (`BinPcsC.verifyBoundWC`) decides as the Rust replay
    /// does: at plan-table shapes it takes the honest opening (a repeated index, and a claim with
    /// no terms, included) and leaves the transcript where the replay leaves it; and on each
    /// changed statement or proof it gives the replay's verdict (the compiled entry alone, and
    /// `verify_bound_with_words` with `BinPcsError::Refused` for a refusal): a changed value, a
    /// changed weight, an index changed to another committed word, an index past the committed
    /// words, a term dropped (with the value kept, and with the value of the terms left), the
    /// sum-check's last message changed, the claim dropped from the statement of an opening that
    /// carries it, and a claim added to the statement of an opening made without one. Each of the
    /// nine is a refusal of the replay, so the agreement is never two acceptances.
    #[test]
    fn verify_bound_with_words_decides_as_the_rust_replay() {
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 61u64),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 62),
            (20, BinTarget::Common128, Destination::Offchain, 1, 63),
        ] {
            let mut rng = SplitMix64::new(seed);
            let params = BinPcsParams::for_destination(n, target, dest).expect("a plan-table shape");
            let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
                .map(|_| {
                    let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
                    let v = mle_eval_bits(&words, &z);
                    (z, v)
                })
                .collect();
            let mask = (1usize << params.word_vars) - 1;
            let mut terms: Vec<(usize, BinExt)> = (0..7).map(|i| ((i * 37 + 3) & mask, rand_ext(&mut rng))).collect();
            terms.push((terms[2].0, rand_ext(&mut rng)));
            let value_of = |terms: &[(usize, BinExt)]| terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc + w.mul_gf64(GF2_64(words[i])));
            let start = BinTranscript::new(b"binpcs-lean/words");
            let bound = BoundStatement::new(&params, &comm);
            for wc in [WordClaim { value: value_of(&terms), terms: terms.clone() }, WordClaim { terms: Vec::new(), value: BinExt::ZERO }] {
                let (proof, _) = open_bound_with_coins(&bound, &state, &claims, Some(&wc), &mut start.clone()).expect("honest opening");
                let mut tr = start.clone();
                assert_eq!(verify_replay(Binding::InProof(&bound), &params, &comm, &claims, Some(&wc), &proof, FiberWire::Full, &mut tr), Ok(()));
                let mut tv = start.clone();
                let got = crate::pcs::verify_bound_with_words(&bound, &comm, &claims, Some(&wc), &proof, FiberWire::Full, &mut tv);
                assert_eq!(got, Ok(()), "n = {n} {target:?}: {} terms", wc.terms.len());
                assert_eq!(tv.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the replay's does");
                let mut tl = start.clone();
                assert!(!compiled_verify_bound(&statement_words(&params, Binding::InProof(&bound), Some(&wc)), &claims, &proof, comm.root, &mut tl).failed());
                if wc.terms.is_empty() {
                    continue;
                }
                let mut cases: Vec<(&str, Option<WordClaim>, BinPcsProof)> = Vec::new();
                let with = |c: WordClaim| (Some(c), proof.clone());
                let (c, p) = with(WordClaim { value: wc.value + BinExt::ONE, ..wc.clone() });
                cases.push(("value", c, p));
                let mut c = wc.clone();
                c.terms[1].1 += BinExt::ONE;
                let (c, p) = with(c);
                cases.push(("weight", c, p));
                let mut c = wc.clone();
                c.terms[0].0 ^= 1;
                let (c, p) = with(c);
                cases.push(("index", c, p));
                let mut c = wc.clone();
                c.terms[3].0 = 1 << params.word_vars;
                let (c, p) = with(c);
                cases.push(("index past the words", c, p));
                let mut c = wc.clone();
                c.terms.remove(4);
                let (c, p) = with(c);
                cases.push(("term dropped", c, p));
                let mut c = wc.clone();
                c.terms.remove(4);
                c.value = value_of(&c.terms);
                let (c, p) = with(c);
                cases.push(("term dropped with the value of the rest", c, p));
                let mut p = proof.clone();
                p.sumcheck[params.word_vars - 1][0] += BinExt::ONE;
                cases.push(("last sum-check message", Some(wc.clone()), p));
                cases.push(("claim dropped from the statement", None, proof.clone()));
                let (bare, _) = open_bound_with_coins(&bound, &state, &claims, None, &mut start.clone()).expect("honest opening");
                cases.push(("claim added to the statement", Some(wc.clone()), bare));
                for (what, c, p) in &cases {
                    let rust = verify_replay(Binding::InProof(&bound), &params, &comm, &claims, c.as_ref(), p, FiberWire::Full, &mut start.clone());
                    assert!(rust.is_err(), "n = {n} {target:?}: the Rust replay takes a changed {what}");
                    let sw = statement_words(&params, Binding::InProof(&bound), c.as_ref());
                    let mut tl = start.clone();
                    let refused = compiled_verify_bound(&sw, &claims, p, comm.root, &mut tl).failed();
                    assert_eq!(refused, rust.is_err(), "n = {n} {target:?}: the compiled entry on a changed {what} ({rust:?})");
                    let got = crate::pcs::verify_bound_with_words(&bound, &comm, &claims, c.as_ref(), p, FiberWire::Full, &mut start.clone());
                    assert_eq!(got, if rust.is_err() { Err(BinPcsError::Refused) } else { Ok(()) }, "n = {n} {target:?}: a changed {what}");
                }
            }
        }
    }

    /// A bare opening (`pcs::verify`, `pcs::verify_with_words`, full fibers) runs the compiled
    /// entry with the bare binding (`BinPcsC.bindBare`), which decides as the Rust replay
    /// (`verify_replay` with `Binding::Bare`) does: at plan-table shapes it takes the honest
    /// opening, with and without a word claim, and leaves the transcript where the replay leaves
    /// it; and each changed statement or proof is a refusal of the replay, of the compiled entry
    /// alone and of `pcs::verify` / `verify_with_words` (`BinPcsError::Refused`, or for other
    /// parameters any refusal of the receiver's own checks): a changed root, a
    /// changed claim point, a changed claim value, the other destination's parameters for the same
    /// size and target, and with a word claim the nine changes of
    /// `verify_bound_with_words_decides_as_the_rust_replay`.
    #[test]
    fn verify_bare_decides_as_the_rust_replay() {
        use crate::pcs::{open, open_with_words, verify, verify_with_words};
        for (n, target, dest, k, seed) in [
            (14usize, BinTarget::Qrom128, Destination::Offchain, 1usize, 71u64),
            (18, BinTarget::Everyday80, Destination::Chain, 2, 72),
            (20, BinTarget::Common128, Destination::Offchain, 1, 73),
        ] {
            let mut rng = SplitMix64::new(seed);
            let params = BinPcsParams::for_destination(n, target, dest).expect("a plan-table shape");
            let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
            let (comm, state) = commit(&params, &words);
            let claims: Vec<(Vec<BinExt>, BinExt)> = (0..k)
                .map(|_| {
                    let z: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
                    let v = mle_eval_bits(&words, &z);
                    (z, v)
                })
                .collect();
            let mask = (1usize << params.word_vars) - 1;
            let mut terms: Vec<(usize, BinExt)> = (0..7).map(|i| ((i * 41 + 5) & mask, rand_ext(&mut rng))).collect();
            terms.push((terms[2].0, rand_ext(&mut rng)));
            let value_of = |terms: &[(usize, BinExt)]| terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc + w.mul_gf64(GF2_64(words[i])));
            let wc = WordClaim { value: value_of(&terms), terms };
            let start = BinTranscript::new(b"binpcs-lean/bare");
            let plain = open(&params, &state, &claims, &mut start.clone()).expect("honest opening");
            let with_wc = open_with_words(&params, &state, &claims, &wc, &mut start.clone()).expect("honest opening");

            // The honest openings: accepted, the transcript where the replay leaves it.
            for (c, p) in [(None, &plain), (Some(&wc), &with_wc)] {
                let mut tr = start.clone();
                assert_eq!(verify_replay(Binding::Bare, &params, &comm, &claims, c, p, FiberWire::Full, &mut tr), Ok(()));
                let mut tv = start.clone();
                let got = match c {
                    Some(w) => verify_with_words(&params, &comm, &claims, w, p, &mut tv),
                    None => verify(&params, &comm, &claims, p, &mut tv),
                };
                assert_eq!(got, Ok(()), "n = {n} {target:?}: word claim {}", c.is_some());
                assert_eq!(tv.state(), tr.state(), "n = {n} {target:?}: the transcript ends where the replay's does");
                let mut tl = start.clone();
                assert!(!compiled_verify_bound(&statement_words(&params, Binding::Bare, c), &claims, p, comm.root, &mut tl).failed());
            }

            // Changed statements and proofs: (what, parameters, root, claims, word claim, proof).
            type Case = (&'static str, BinPcsParams, BinDigest, Vec<(Vec<BinExt>, BinExt)>, Option<WordClaim>, BinPcsProof);
            let mut cases: Vec<Case> = Vec::new();
            for (c, p) in [(None, &plain), (Some(wc.clone()), &with_wc)] {
                let mut root = comm.root;
                root[3] ^= 1;
                cases.push(("root", params.clone(), root, claims.clone(), c.clone(), p.clone()));
                let mut cl = claims.clone();
                cl[0].0[n - 1] += BinExt::ONE;
                cases.push(("claim point", params.clone(), comm.root, cl, c.clone(), p.clone()));
                let mut cl = claims.clone();
                cl[k - 1].1 += BinExt::ONE;
                cases.push(("claim value", params.clone(), comm.root, cl, c.clone(), p.clone()));
                let other = if dest == Destination::Chain { Destination::Offchain } else { Destination::Chain };
                if let Ok(q) = BinPcsParams::for_destination(n, target, other)
                    && q.descriptor_words() != params.descriptor_words()
                {
                    cases.push(("other destination's parameters", q, comm.root, claims.clone(), c.clone(), p.clone()));
                }
            }
            let with = |c: WordClaim| (Some(c), with_wc.clone());
            let mut wcases: Vec<(&str, Option<WordClaim>, BinPcsProof)> = Vec::new();
            let (c, p) = with(WordClaim { value: wc.value + BinExt::ONE, ..wc.clone() });
            wcases.push(("word claim value", c, p));
            let mut c = wc.clone();
            c.terms[1].1 += BinExt::ONE;
            let (c, p) = with(c);
            wcases.push(("weight", c, p));
            let mut c = wc.clone();
            c.terms[0].0 ^= 1;
            let (c, p) = with(c);
            wcases.push(("index", c, p));
            let mut c = wc.clone();
            c.terms[3].0 = 1 << params.word_vars;
            let (c, p) = with(c);
            wcases.push(("index past the words", c, p));
            let mut c = wc.clone();
            c.terms.remove(4);
            let (c, p) = with(c);
            wcases.push(("term dropped", c, p));
            let mut c = wc.clone();
            c.terms.remove(4);
            c.value = value_of(&c.terms);
            let (c, p) = with(c);
            wcases.push(("term dropped with the value of the rest", c, p));
            let mut p = with_wc.clone();
            p.sumcheck[params.word_vars - 1][0] += BinExt::ONE;
            wcases.push(("last sum-check message", Some(wc.clone()), p));
            wcases.push(("claim dropped from the statement", None, with_wc.clone()));
            wcases.push(("claim added to the statement", Some(wc.clone()), plain.clone()));
            for (what, c, p) in wcases {
                cases.push((what, params.clone(), comm.root, claims.clone(), c, p));
            }
            for (what, q, root, cl, c, p) in &cases {
                let cm = BinCommitment { root: *root };
                let rust = verify_replay(Binding::Bare, q, &cm, cl, c.as_ref(), p, FiberWire::Full, &mut start.clone());
                assert!(rust.is_err(), "n = {n} {target:?}: the Rust replay takes a changed {what}");
                let mut tl = start.clone();
                assert!(
                    compiled_verify_bound(&statement_words(q, Binding::Bare, c.as_ref()), cl, p, *root, &mut tl).failed(),
                    "n = {n} {target:?}: the compiled entry takes a changed {what} ({rust:?})"
                );
                let got = match c {
                    Some(w) => verify_with_words(q, &cm, cl, w, p, &mut start.clone()),
                    None => verify(q, &cm, cl, p, &mut start.clone()),
                };
                // Other parameters may fail the receiver's own checks before the compiled entry
                // (`BinPcsError::Shape`: the proof's digests at another width); every other change
                // is refused by the compiled entry.
                if q.descriptor_words() == params.descriptor_words() {
                    assert_eq!(got, Err(BinPcsError::Refused), "n = {n} {target:?}: a changed {what}");
                } else {
                    assert!(got.is_err(), "n = {n} {target:?}: a changed {what}");
                }
            }
        }
    }

    /// The compiled opening's phases timed beside the Rust replay (ignored; a measurement). For each
    /// shape of `$OPENING_SHAPES` (`n:target:dest:claims`, comma separated; default the
    /// `Everyday80` chain rows at `2^18` bits with two claims and the off-chain rows at `2^27` bits,
    /// the bank step's table, with one) it times, best of `$OPENING_RUNS` (default 5): the Rust
    /// replay `verify_replay` whole (its phases under `DSIG_PCS_TRACE=1`: the part before the query phase,
    /// the folds of the opened fibers, the Merkle openings, the final polynomial); the compiled
    /// checks before the query phase (`algebra`); the compiled twiddle table and query sort; the
    /// compiled query phase (`queryStages`: every stage's fibers rebuilt, its Merkle opening
    /// checked, its fibers folded, the final codeword at the last stage's positions); and, for
    /// comparison, the Rust final codeword (`final_codeword`, the whole transform) read at those
    /// positions; then the compiled verifier whole, the one entry (`verifyBoundC`), and
    /// `pcs::verify_bound`, which runs it with the statement's checks. Prints each with
    /// the compiled code's counts (`GF(2^320)` products, products by a word, `GF(2^64)` products,
    /// inverses, hashes).
    #[test]
    #[ignore = "timing; run with --ignored --nocapture (DSIG_PCS_TRACE=1 for the Rust phases)"]
    fn compiled_opening_phases_timed() {
        use std::time::Instant;
        let shapes = std::env::var("OPENING_SHAPES").unwrap_or_else(|_| "18:everyday80:chain:2,27:everyday80:offchain:1".into());
        let runs: usize = std::env::var("OPENING_RUNS").map_or(5, |v| v.parse().expect("OPENING_RUNS"));
        for (i, shape) in shapes.split(',').enumerate() {
            let f: Vec<&str> = shape.split(':').collect();
            let n: usize = f[0].parse().expect("n");
            let target = match f[1] {
                "everyday80" => BinTarget::Everyday80,
                "classical128" => BinTarget::Classical128,
                "common128" => BinTarget::Common128,
                "qrom128" => BinTarget::Qrom128,
                other => panic!("target {other}"),
            };
            let dest = if f[2] == "chain" { Destination::Chain } else { Destination::Offchain };
            let k: usize = f[3].parse().expect("claims");
            let (params, comm, claims, proof, start) = honest_case(n, target, dest, k, 40 + i as u64);
            let bound = BoundStatement::new(&params, &comm);
            let desc = params.descriptor_words();
            let ms = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
            // Rust whole, compiled algebra, compiled twiddles + sort, compiled query stages, Rust final
            // codeword, compiled whole, `pcs::verify_bound`.
            let mut best = [f64::INFINITY; 7];
            let mut counts = ([0u64; 3], 0u64, [0u64; 3], 0u64);
            let mut whole = ([0u64; 3], 0u64, 0u64, 0u64, 0u64);
            for r in 0..runs {
                eprintln!("[opening 2^{n} {target:?} {dest:?} run {r}]");
                let t = Instant::now();
                assert_eq!(replay(&bound, &comm, &claims, &proof, &mut start.clone()), Ok(()));
                best[0] = best[0].min(ms(t));

                let mut tl = start.clone();
                let t = Instant::now();
                let mut a = algebra(&desc, &claims, &proof, &mut tl);
                best[1] = best[1].min(ms(t));
                assert!(!a.failed());
                let alg = (a.products, a.inverses);

                let t0 = a.token();
                let t = Instant::now();
                // SAFETY: as in `words_ok`.
                let tt = a.call(|cx| unsafe { bp_tw_table(cx, t0) });
                let (qb, t1) = sort_queries(&mut a, tt, 1, params.queries as u64);
                best[2] = best[2].min(ms(t));
                assert!(!a.failed() && t1 == a.token());
                let tb = t0 >> 32;
                let nq = (t1 >> 32) - qb;

                let rh = a.push_digest(comm.root);
                let before = (a.products, a.hashes);
                let t = Instant::now();
                // SAFETY: as in `words_ok`.
                let t2 = a.call(|cx| unsafe { bp_query_stages(cx, t1, 0, tb, qb, nq, rh) });
                best[3] = best[3].min(ms(t));
                assert!(!a.failed() && t2 == a.token(), "the compiled query phase takes an honest opening");
                let w = a.scratch_words();
                let [pq, np] = [w[w.len() - 3], w[w.len() - 2]].map(|x| x as usize);
                let positions: Vec<usize> = w[pq..pq + np].iter().map(|&x| x as usize).collect();

                let subs = params.subspaces(params.word_vars + 1);
                let t = Instant::now();
                let code = crate::pcs::final_codeword(&params, &proof.final_coeffs, &subs);
                let at: Vec<BinExt> = positions.iter().map(|&p| code[p]).collect();
                best[4] = best[4].min(ms(t));
                assert_eq!(at.len(), np);
                let q = a.products;
                counts = (alg.0, alg.1, [q[0] - before.0[0], q[1] - before.0[1], q[2] - before.0[2]], a.hashes - before.1);
                drop(a);

                let mut tl = start.clone();
                let t = Instant::now();
                let a = compiled_verify_bound(&desc, &claims, &proof, comm.root, &mut tl);
                best[5] = best[5].min(ms(t));
                assert!(!a.failed(), "the compiled verifier takes an honest opening");
                whole = (a.products, a.squares, a.fold_pairs, a.inverses, a.hashes);
                drop(a);

                let t = Instant::now();
                assert_eq!(verify_bound(&bound, &comm, &claims, &proof, &mut start.clone()), Ok(()));
                best[6] = best[6].min(ms(t));
            }
            println!(
                "opening 2^{n} {target:?} {dest:?} {k} claims (word_vars {}, rate 1/{}, folds {:?}, {} queries, pow {}): \
                 Rust replay {:.3} ms; compiled before the query phase {:.3} ms ({:?} products, {} inverses); \
                 compiled twiddle table + query sort {:.3} ms; compiled query phase {:.3} ms ({:?} products, {} hashes); \
                 Rust final_codeword at the last positions {:.3} ms; compiled verifier whole {:.3} ms \
                 ({:?} products, {} squares, {} fold_pairs, {} inverses, {} hashes); pcs::verify_bound {:.3} ms",
                params.word_vars,
                1usize << params.log_inv_rate,
                params.fold_schedule,
                params.queries,
                params.pow_bits,
                best[0],
                best[1],
                counts.0,
                counts.1,
                best[2],
                best[3],
                counts.2,
                counts.3,
                best[4],
                best[5],
                whole.0,
                whole.1,
                whole.2,
                whole.3,
                whole.4,
                best[6],
            );
        }
    }

    /// A descriptor word the code does not take refuses the evaluation before it draws anything.
    #[test]
    fn compiled_coins_bound_refuse_a_descriptor_out_of_range() {
        let params = BinPcsParams::for_target(14, BinTarget::Qrom128).expect("a plan-table shape");
        let proof = BinPcsProof {
            lane_evals: Vec::new(),
            sumcheck: Vec::new(),
            fold_terms: Vec::new(),
            inner_roots: Vec::new(),
            final_coeffs: Vec::new(),
            openings: Vec::new(),
            pow_nonce: 0,
            canopies: Vec::new(),
            digest_width: params.digest_width(),
        };
        let mut desc = params.descriptor_words();
        desc[1] = 71;
        assert!(!words_ok(&desc, &proof));
        let start = BinTranscript::new(b"binpcs-lean/coins");
        let mut t = start.clone();
        assert!(coins_bound(&desc, &[], &proof, &mut t).failed());
        assert_eq!(t.state(), start.state());
    }
}
