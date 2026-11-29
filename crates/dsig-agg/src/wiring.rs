//! Sponge wiring over a committed `Keccak-f[1600]` boundary table.
//!
//! A batched `Keccak-GKR` proves that a committed `Input || Output` bit table holds `2^m` pairs
//! `(s, Keccak-f(s))`. It says nothing about how the permutations are connected. This module
//! proves the connections: a verification is described as a list of Keccak-256 calls
//! ([`Call`]), each call's message a sequence of public bytes, copies of an earlier call's
//! truncated 16-byte digest, and free witness bytes ([`Seg`]); optionally the call's digest must
//! equal a public value. [`prove`] and [`verify`] then show that the committed table satisfies
//! every resulting linear equation over `GF(2)`. The relation is the Lean-proved
//! `wots_merkle_wiring` descriptor loaded by [`wots_merkle_descriptor`]; both sides absorb its pin
//! before the call-graph statement. This module is its layout-specialized backend, avoiding a
//! second generic-PIOP commitment to the derived `block` and `prev` columns:
//!
//! * block 0 of a call: the input state is the padded message block with a zero capacity;
//! * block `b >= 1`: the input state is the previous block's output state XOR the padded block
//!   (the sponge chaining);
//! * a [`Seg::Digest`] byte equals the corresponding output byte (bytes `0..16`) of the last
//!   permutation of the call it names;
//! * a call with `expect` has its truncated digest (output bytes `0..16`) equal to `expect`.
//!
//! Free bytes are left unconstrained. Every constrained table bit `x` (an "anchor") has exactly
//! one equation `e_x = T[x] + c_x + sum_{y in S_x} T[y] = 0`, and the verifier checks
//! `sum_x eq(s, x) e_x = 0` at a random `s in GF(2^320)^n`: a violated equation leaves a nonzero
//! multilinear polynomial `e~`, which vanishes at `s` with probability at most `n / 2^320`.
//!
//! # The weighted sum
//!
//! `sum_x eq(s, x) e_x = <W, T> + sum_x eq(s, x) c_x` with `W` the weight that every anchor puts
//! on itself and on its sources. Writing a table index as `(lo, hi)` (`lo`: 11 row bits of a
//! state, `hi`: instance and side), the anchors of a state are whole lanes with a byte mask, and
//! digest copies are whole lanes, so `W` is a short sum of tensor products
//! `W = sum_g X_g(hi) Y_g(lo)`, one term ("family") per lane class with its byte mask plus one
//! per digest lane:
//!
//! * lane family `(L, m)`: `Y(lo) = eq(s_lo, lo)` on the bytes of mask `m` in lane `L`, and
//!   `X(hi)` puts `eq(s_hi, (in, p))` on every permutation `p` anchoring lane `L` with mask `m`,
//!   and the same weight on `(out, p - 1)` when `p` continues a sponge;
//! * digest lane `l in {0, 1}`: `Y(64 l + i) = eq(s_lo[0..6], i)`, and `X(out, q)` collects
//!   `eq(s_hi, (in, p)) eq(s_lo[6..11], L)` for every copy of lane `l` of `q`'s output into lane
//!   `L` of `p`, plus `eq(s_hi, (out, q)) eq(s_lo[6..11], l)` if `q`'s digest is expected.
//!
//! Lane families with identical `X` are merged. The proof is a sumcheck over `hi` of
//! `sum_g X_g U_g` (`U_g(hi) = <Y_g, T(hi, .)>`), the `G` values `U_g~(r_hi)` batched by a
//! challenge `gamma`, and a sumcheck over `lo` of `(sum_g gamma^g Y_g) T~(r_hi, .)`, ending in
//! one claim `T~(r_lo, r_hi)` that the caller adds to the table's `BinPcs` opening. The verifier
//! evaluates `X_g~` in time linear in the number of permutations and `Y_g~` in `O(2^11)`.

use std::collections::HashMap;
use std::sync::OnceLock;

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::keccak::{RATE, permutations};
use dsig_field::par;
use dsig_piop::PiopDescriptor;

/// Bytes of a truncated digest (`n`).
pub const DIGEST_BYTES: usize = 16;
/// Row variables of a state in the boundary table (`2^11` bit slots).
pub const ROW_VARS: usize = 11;
const STATE_BYTES: usize = 200;
const LANES: usize = 25;
const WORDS_PER_STATE: usize = 32;
const PROTOCOL: &[u8] = b"dsig-agg/wiring/v2";
const WOTS_MERKLE_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/wots_merkle_wiring.dsig.cbor");
const WOTS_MERKLE_PIN: &str = "ca5a5e1ab4c7806fcba466fc33d40e7da8c22b24d9c44f437bcb06afd5803008";

/// The pinned Lean relation implemented by the layout-specialized GF(2) sumcheck below.
pub fn wots_merkle_descriptor() -> &'static PiopDescriptor {
    static DESCRIPTOR: OnceLock<PiopDescriptor> = OnceLock::new();
    DESCRIPTOR.get_or_init(|| {
        let pin = core::array::from_fn(|i| {
            u8::from_str_radix(&WOTS_MERKLE_PIN[2 * i..2 * i + 2], 16).expect("WOTS Merkle descriptor pin")
        });
        PiopDescriptor::from_canonical_dcbor(WOTS_MERKLE_CBOR, &pin).expect("pinned WOTS Merkle descriptor")
    })
}

/// One segment of a call's message.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Seg {
    /// Public bytes.
    Const(Vec<u8>),
    /// The 16-byte truncated digest of an earlier call (by index).
    Digest(usize),
    /// `len` unconstrained witness bytes.
    Free(usize),
}

/// One Keccak-256 call: its message segments and, optionally, the digest it must produce.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub data: Vec<Seg>,
    pub expect: Option<[u8; DIGEST_BYTES]>,
}

impl Call {
    pub fn len(&self) -> usize {
        self.data
            .iter()
            .map(|s| match s {
                Seg::Const(b) => b.len(),
                Seg::Digest(_) => DIGEST_BYTES,
                Seg::Free(n) => *n,
            })
            .sum()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Permutations the call costs (rate 136, at least one padding byte).
    pub fn permutations(&self) -> usize {
        permutations(self.len())
    }

    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&(self.data.len() as u64).to_le_bytes());
        for s in &self.data {
            match s {
                Seg::Const(b) => {
                    out.push(0);
                    out.extend_from_slice(&(b.len() as u64).to_le_bytes());
                    out.extend_from_slice(b);
                }
                Seg::Digest(c) => {
                    out.push(1);
                    out.extend_from_slice(&(*c as u64).to_le_bytes());
                }
                Seg::Free(n) => {
                    out.push(2);
                    out.extend_from_slice(&(*n as u64).to_le_bytes());
                }
            }
        }
        match &self.expect {
            Some(d) => {
                out.push(1);
                out.extend_from_slice(d);
            }
            None => out.push(0),
        }
    }
}

/// Total permutations of a call list.
pub fn total_permutations(calls: &[Call]) -> usize {
    calls.iter().map(Call::permutations).sum()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WiringError {
    /// A [`Seg::Digest`] names a call that is not earlier in the list.
    ForwardDigest { call: usize },
    /// A digest copy does not occupy two whole, 8-byte-aligned lanes of its block.
    Unaligned { call: usize },
    /// The calls need more permutations than the table has instances.
    TooManyPermutations { needed: usize, instances: usize },
    /// The table length does not match the instance count.
    TableShape,
    ProofShape,
    /// A sumcheck or final consistency check failed.
    Rejected(&'static str),
}

/// The wiring sumcheck transcript.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringProof {
    /// `(c0, c2)` of each `hi` round polynomial `c0 + c1 X + c2 X^2` (`c1` is implied by the claim).
    pub hi_rounds: Vec<[BinExt; 2]>,
    /// `U_g~(r_hi)` for every family `g`, in family order.
    pub family_evals: Vec<BinExt>,
    /// `(c0, c2)` of each `lo` round polynomial.
    pub lo_rounds: Vec<[BinExt; 2]>,
    /// `T~(r_lo, r_hi)`.
    pub table_eval: BinExt,
}

impl WiringProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * (2 * self.hi_rounds.len() + self.family_evals.len() + 2 * self.lo_rounds.len() + 1)
    }
}

// ------------------------------------------------------------------------------------------------
// Layout: calls -> permutations -> anchors
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Src {
    Const(u8),
    /// Byte `byte` of the digest of the call whose last permutation is `perm`.
    Copy { perm: u32, byte: u8 },
    Free,
}

/// What one permutation's input state must be.
struct PermInfo {
    perm: u32,
    /// Continues a sponge (its input is the previous permutation's output XOR the block).
    chain: bool,
    /// Anchored-byte mask of each lane (bit `k` = byte `k` of the lane).
    masks: [u8; LANES],
    /// Constant of each state byte (zero where not anchored or copied).
    consts: [u8; STATE_BYTES],
    /// `(dest lane, src perm, src lane)` digest copies.
    copies: Vec<(u8, u32, u8)>,
    /// Expected truncated digest of this permutation's output.
    expect: Option<[u8; DIGEST_BYTES]>,
}

fn message_bytes(call_idx: usize, call: &Call, last_perm: &[u32]) -> Result<Vec<Src>, WiringError> {
    let n = call.len();
    let padded = (n / RATE + 1) * RATE;
    let mut msg = Vec::with_capacity(padded);
    for s in &call.data {
        match s {
            Seg::Const(b) => msg.extend(b.iter().map(|&v| Src::Const(v))),
            Seg::Digest(c) => {
                let &perm = last_perm.get(*c).ok_or(WiringError::ForwardDigest { call: call_idx })?;
                msg.extend((0..DIGEST_BYTES as u8).map(|byte| Src::Copy { perm, byte }));
            }
            Seg::Free(len) => msg.extend(std::iter::repeat_n(Src::Free, *len)),
        }
    }
    msg.resize(padded, Src::Const(0));
    let xor = |s: &mut Src, v: u8| {
        if let Src::Const(c) = s {
            *c ^= v;
        }
    };
    xor(&mut msg[n], 0x01);
    xor(&mut msg[padded - 1], 0x80);
    Ok(msg)
}

/// Visit every permutation of `calls` in order (block by block).
fn for_each_perm(calls: &[Call], mut f: impl FnMut(&PermInfo)) -> Result<usize, WiringError> {
    let mut last_perm: Vec<u32> = Vec::with_capacity(calls.len());
    let mut next = 0u32;
    for (ci, call) in calls.iter().enumerate() {
        let msg = message_bytes(ci, call, &last_perm)?;
        let blocks = msg.len() / RATE;
        for b in 0..blocks {
            let block = &msg[RATE * b..RATE * (b + 1)];
            let mut info = PermInfo {
                perm: next + b as u32,
                chain: b > 0,
                masks: [0; LANES],
                consts: [0; STATE_BYTES],
                copies: Vec::new(),
                expect: if b + 1 == blocks { call.expect } else { None },
            };
            for lane in 0..LANES {
                let mut mask = 0u8;
                let mut copy: Option<(u32, u8)> = None;
                let mut copied = 0u8;
                for k in 0..8 {
                    let c = 8 * lane + k;
                    let src = if c < RATE { block[c] } else { Src::Const(0) };
                    match src {
                        Src::Const(v) => {
                            mask |= 1 << k;
                            info.consts[c] = v;
                        }
                        Src::Copy { perm, byte } => {
                            mask |= 1 << k;
                            copied |= 1 << k;
                            let src_lane = byte / 8;
                            if byte % 8 != k as u8 || copy.is_some_and(|x| x != (perm, src_lane)) {
                                return Err(WiringError::Unaligned { call: ci });
                            }
                            copy = Some((perm, src_lane));
                        }
                        Src::Free => {}
                    }
                }
                if let Some((perm, src_lane)) = copy {
                    if copied != 0xFF {
                        return Err(WiringError::Unaligned { call: ci });
                    }
                    info.copies.push((lane as u8, perm, src_lane));
                }
                info.masks[lane] = mask;
            }
            f(&info);
        }
        next += blocks as u32;
        last_perm.push(next - 1);
    }
    Ok(next as usize)
}

/// A lane family: the `(lane, byte mask)` pairs sharing one `X`, and `X`'s members
/// `(perm, chain)` (weight `eq(s_hi, (in, perm))` on `(in, perm)`, and on `(out, perm - 1)` if
/// `chain`).
struct LaneFamily {
    lanes: Vec<(u8, u8)>,
    members: Vec<(u32, bool)>,
}

/// The `X` terms of digest lane `l`: copies `(dest perm, dest lane, src perm)` and expected
/// digests `perm`.
#[derive(Default)]
struct DigestFamily {
    copies: Vec<(u32, u8, u32)>,
    expects: Vec<u32>,
}

struct Layout {
    lane_families: Vec<LaneFamily>,
    digest: [DigestFamily; 2],
}

impl Layout {
    fn families(&self) -> usize {
        self.lane_families.len() + 2
    }
}

/// Families of `calls` (and, with `s`, the constant term `sum_x eq(s, x) c_x`).
fn analyze(calls: &[Call], instances: usize, consts: Option<(&[[BinExt; 256]], &[BinExt])>) -> Result<(Layout, BinExt), WiringError> {
    // Members by `(lane, byte mask)`, at `lane * 256 + mask`.
    let mut by_key: Vec<Vec<(u32, bool)>> = vec![Vec::new(); LANES * 256];
    let mut digest: [DigestFamily; 2] = Default::default();
    let mut constant = BinExt::ZERO;
    let mut overflow = false;
    let total = for_each_perm(calls, |info| {
        if info.perm as usize >= instances {
            overflow = true;
            return;
        }
        for (lane, &m) in info.masks.iter().enumerate() {
            if m != 0 {
                by_key[lane * 256 + m as usize].push((info.perm, info.chain));
            }
        }
        for &(dl, sp, sl) in &info.copies {
            digest[sl as usize].copies.push((info.perm, dl, sp));
        }
        if info.expect.is_some() {
            for d in &mut digest {
                d.expects.push(info.perm);
            }
        }
        if let Some((byte_lut, eq_hi)) = consts {
            let mut acc = BinExt::ZERO;
            for (c, &v) in info.consts.iter().enumerate() {
                if v != 0 {
                    acc ^= byte_lut[c][v as usize];
                }
            }
            let mut out_acc = BinExt::ZERO;
            if let Some(e) = &info.expect {
                for (c, &v) in e.iter().enumerate() {
                    out_acc ^= byte_lut[c][v as usize];
                }
            }
            constant ^= (eq_hi[info.perm as usize] * acc) ^ (eq_hi[instances + info.perm as usize] * out_acc);
        }
    })?;
    if overflow || total > instances {
        return Err(WiringError::TooManyPermutations { needed: total, instances });
    }
    // Merge lane keys with identical members; order families by their smallest key.
    let keys = by_key.into_iter().enumerate().filter(|(_, members)| !members.is_empty()).map(|(k, members)| (((k / 256) as u8, (k % 256) as u8), members));
    // Candidates by a cheap fingerprint (length and ends), then by comparing the member lists:
    // hashing the lists themselves costs more than the rest of the layout.
    let mut index: HashMap<(usize, (u32, bool), (u32, bool)), Vec<usize>> = HashMap::new();
    let mut lane_families: Vec<LaneFamily> = Vec::new();
    for (key, members) in keys {
        let candidates = index.entry((members.len(), members[0], members[members.len() - 1])).or_default();
        match candidates.iter().find(|&&f| lane_families[f].members == members) {
            Some(&f) => lane_families[f].lanes.push(key),
            None => {
                candidates.push(lane_families.len());
                lane_families.push(LaneFamily { lanes: vec![key], members });
            }
        }
    }
    Ok((Layout { lane_families, digest }, constant))
}

// ------------------------------------------------------------------------------------------------
// Shared challenge tables
// ------------------------------------------------------------------------------------------------

struct Tables {
    /// `eq(s_lo, .)` over the 2^11 rows.
    eq_lo: Vec<BinExt>,
    /// `eq(s_lo[0..6], .)`.
    eq_lo6: Vec<BinExt>,
    /// `eq(s_lo[6..11], .)` over the 32 lanes.
    eq_lane: Vec<BinExt>,
    /// `eq(s_hi, .)` over `(instance, side)`.
    eq_hi: Vec<BinExt>,
    /// `byte_lut[c][v] = sum of eq(s_lo, 8c + q) over the set bits q of v` (state bytes).
    byte_lut: Vec<[BinExt; 256]>,
    /// The same over the 8 bytes of one lane with `eq_lo6`.
    lane_lut: Vec<[BinExt; 256]>,
}

fn subset_lut(weights: &[BinExt]) -> [BinExt; 256] {
    let mut t = [BinExt::ZERO; 256];
    for m in 1usize..256 {
        let b = m.trailing_zeros() as usize;
        t[m] = t[m & (m - 1)] ^ weights[b];
    }
    t
}

impl Tables {
    fn new(s: &[BinExt]) -> Self {
        let eq_lo = eq_table(&s[..ROW_VARS]);
        let eq_lo6 = eq_table(&s[..6]);
        let eq_lane = eq_table(&s[6..ROW_VARS]);
        let eq_hi = eq_table(&s[ROW_VARS..]);
        let byte_lut = (0..STATE_BYTES).map(|c| subset_lut(&eq_lo[8 * c..8 * c + 8])).collect();
        let lane_lut = (0..8).map(|b| subset_lut(&eq_lo6[8 * b..8 * b + 8])).collect();
        Self { eq_lo, eq_lo6, eq_lane, eq_hi, byte_lut, lane_lut }
    }
}

fn bind_statement(t: &mut BinTranscript, calls: &[Call], instances: usize) -> Vec<BinExt> {
    let descriptor = wots_merkle_descriptor();
    t.absorb(b"wiring/lean-descriptor", descriptor.pin());
    let mut bytes = Vec::with_capacity(16 + 64 * calls.len());
    bytes.extend_from_slice(&(instances as u64).to_le_bytes());
    bytes.extend_from_slice(&(calls.len() as u64).to_le_bytes());
    calls.iter().for_each(|c| c.encode(&mut bytes));
    t.absorb(PROTOCOL, &dsig_field::keccak::hash_leaf(&bytes));
    t.challenge_exts(ROW_VARS + instances.trailing_zeros() as usize + 1)
}

/// `X_g(hi)` for every family, as a dense hi-major table (`x[hi * G + g]`).
fn dense_x(layout: &Layout, tab: &Tables, instances: usize) -> Vec<BinExt> {
    let g_count = layout.families();
    let mut x = vec![BinExt::ZERO; 2 * instances * g_count];
    for (g, fam) in layout.lane_families.iter().enumerate() {
        for &(p, chain) in &fam.members {
            let w = tab.eq_hi[p as usize];
            x[p as usize * g_count + g] ^= w;
            if chain {
                x[(instances + p as usize - 1) * g_count + g] ^= w;
            }
        }
    }
    let base = layout.lane_families.len();
    for (l, fam) in layout.digest.iter().enumerate() {
        let g = base + l;
        for &(dp, dl, sp) in &fam.copies {
            x[(instances + sp as usize) * g_count + g] ^= tab.eq_hi[dp as usize] * tab.eq_lane[dl as usize];
        }
        for &p in &fam.expects {
            let hi = instances + p as usize;
            x[hi * g_count + g] ^= tab.eq_hi[hi] * tab.eq_lane[l];
        }
    }
    x
}

/// `X_g~(r_hi)` for every family, from the members alone.
fn eval_x(layout: &Layout, tab: &Tables, eq_r: &[BinExt], instances: usize) -> Vec<BinExt> {
    let mut out: Vec<BinExt> = layout
        .lane_families
        .iter()
        .map(|fam| {
            fam.members.iter().fold(BinExt::ZERO, |acc, &(p, chain)| {
                let p = p as usize;
                let mut r = eq_r[p];
                if chain {
                    r ^= eq_r[instances + p - 1];
                }
                acc ^ (tab.eq_hi[p] * r)
            })
        })
        .collect();
    for (l, fam) in layout.digest.iter().enumerate() {
        let mut acc = BinExt::ZERO;
        for &(dp, dl, sp) in &fam.copies {
            acc ^= tab.eq_hi[dp as usize] * tab.eq_lane[dl as usize] * eq_r[instances + sp as usize];
        }
        for &p in &fam.expects {
            let hi = instances + p as usize;
            acc ^= tab.eq_hi[hi] * tab.eq_lane[l] * eq_r[hi];
        }
        out.push(acc);
    }
    out
}

/// `Y_g(lo)` for every family, family-major (`y[g * 2048 + lo]`).
fn dense_y(layout: &Layout, tab: &Tables) -> Vec<Vec<BinExt>> {
    let rows = 1 << ROW_VARS;
    let mut out: Vec<Vec<BinExt>> = layout
        .lane_families
        .iter()
        .map(|fam| {
            let mut y = vec![BinExt::ZERO; rows];
            for &(lane, m) in &fam.lanes {
                for k in 0..8 {
                    if (m >> k) & 1 == 1 {
                        let c = 8 * lane as usize + k;
                        y[8 * c..8 * c + 8].copy_from_slice(&tab.eq_lo[8 * c..8 * c + 8]);
                    }
                }
            }
            y
        })
        .collect();
    for l in 0..2 {
        let mut y = vec![BinExt::ZERO; rows];
        y[64 * l..64 * l + 64].copy_from_slice(&tab.eq_lo6);
        out.push(y);
    }
    out
}

/// `Y_g~(r_lo)` for every family.
fn eval_y(layout: &Layout, tab: &Tables, r_lo: &[BinExt]) -> Vec<BinExt> {
    let eq_r = eq_table(r_lo);
    let byte_sums: Vec<BinExt> =
        (0..STATE_BYTES).map(|c| (0..8).fold(BinExt::ZERO, |a, q| a ^ (tab.eq_lo[8 * c + q] * eq_r[8 * c + q]))).collect();
    let mut out: Vec<BinExt> = layout
        .lane_families
        .iter()
        .map(|fam| {
            fam.lanes.iter().fold(BinExt::ZERO, |acc, &(lane, m)| {
                (0..8).filter(|k| (m >> k) & 1 == 1).fold(acc, |a, k| a ^ byte_sums[8 * lane as usize + k])
            })
        })
        .collect();
    for l in 0..2 {
        out.push((0..64).fold(BinExt::ZERO, |a, i| a ^ (tab.eq_lo6[i] * eq_r[64 * l + i])));
    }
    out
}

#[inline]
fn state_byte(words: &[u64], hi: usize, c: usize) -> usize {
    ((words[hi * WORDS_PER_STATE + c / 8] >> (8 * (c % 8))) & 0xFF) as usize
}

/// `U_g(hi) = <Y_g, T(hi, .)>` for every family, hi-major.
fn dense_u(layout: &Layout, tab: &Tables, words: &[u64], rows_hi: usize) -> Vec<BinExt> {
    let g_count = layout.families();
    let lanes = layout.lane_families.len();
    let mut u = vec![BinExt::ZERO; rows_hi * g_count];
    for_each_rows_mut(&mut u, g_count, 256, |first, part| {
        for (k, row) in part.chunks_exact_mut(g_count).enumerate() {
            let hi = first + k;
            for (g, fam) in layout.lane_families.iter().enumerate() {
                let mut acc = BinExt::ZERO;
                for &(lane, m) in &fam.lanes {
                    for b in 0..8 {
                        if (m >> b) & 1 == 1 {
                            let c = 8 * lane as usize + b;
                            acc ^= tab.byte_lut[c][state_byte(words, hi, c)];
                        }
                    }
                }
                row[g] = acc;
            }
            for l in 0..2 {
                row[lanes + l] =
                    (0..8).fold(BinExt::ZERO, |a, b| a ^ tab.lane_lut[b][state_byte(words, hi, 8 * l + b)]);
            }
        }
    });
    u
}

/// Run `f(first_row, rows)` over contiguous whole rows (`width` entries each) of `data` in
/// parallel; at least `min_rows` rows per worker.
fn for_each_rows_mut<T: Send>(data: &mut [T], width: usize, min_rows: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    let rows = data.len() / width;
    let workers = par::threads().min(rows.div_ceil(min_rows.max(1))).max(1);
    if workers == 1 {
        f(0, data);
        return;
    }
    let per = rows.div_ceil(workers);
    std::thread::scope(|s| {
        for (k, part) in data.chunks_mut(per * width).enumerate() {
            let f = &f;
            s.spawn(move || f(k * per, part));
        }
    });
}

/// `T~(hi = r_hi, lo)` for every row `lo`.
fn table_at_hi(words: &[u64], eq_r: &[BinExt]) -> Vec<BinExt> {
    let rows_hi = eq_r.len();
    par::fold_range(
        rows_hi,
        64,
        || vec![BinExt::ZERO; 1 << ROW_VARS],
        |mut acc, hi| {
            let w = eq_r[hi];
            for (j, &word) in words[hi * WORDS_PER_STATE..(hi + 1) * WORDS_PER_STATE].iter().enumerate() {
                let mut bits = word;
                while bits != 0 {
                    let b = bits.trailing_zeros() as usize;
                    acc[64 * j + b] ^= w;
                    bits &= bits - 1;
                }
            }
            acc
        },
        |mut a, b| {
            a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
            a
        },
    )
}

/// Next round claim `p(r)` of `p(X) = c0 + c1 X + c2 X^2` with `p(0) + p(1) = claim`.
#[inline]
fn round_next(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    let c1 = claim ^ c2;
    c0 ^ (r * (c1 ^ (r * c2)))
}

// ------------------------------------------------------------------------------------------------
// Prover / verifier
// ------------------------------------------------------------------------------------------------

/// Prove that the committed boundary table `words` (the `stacked_boundary_words` layout of
/// `instances` states) satisfies the wiring of `calls`. Runs on the transcript right after the
/// table's GKR; returns the claim `(point, T~(point))` to add to the table's `BinPcs` opening.
pub fn prove(
    calls: &[Call],
    words: &[u64],
    instances: usize,
    t: &mut BinTranscript,
) -> Result<(WiringProof, (Vec<BinExt>, BinExt)), WiringError> {
    if !instances.is_power_of_two() || words.len() != 2 * instances * WORDS_PER_STATE {
        return Err(WiringError::TableShape);
    }
    let s = bind_statement(t, calls, instances);
    let tab = Tables::new(&s);
    let (layout, constant) = analyze(calls, instances, Some((&tab.byte_lut, &tab.eq_hi)))?;
    let g_count = layout.families();
    let rows_hi = 2 * instances;
    let n_hi = rows_hi.trailing_zeros() as usize;

    let mut x = dense_x(&layout, &tab, instances);
    let mut u = dense_u(&layout, &tab, words, rows_hi);
    let mut claim = constant;
    let mut hi_rounds = Vec::with_capacity(n_hi);
    let mut r_hi = Vec::with_capacity(n_hi);
    for _ in 0..n_hi {
        let half = x.len() / (2 * g_count);
        let (c0, c2) = par::fold_range(
            half,
            256,
            || (BinExt::ZERO, BinExt::ZERO),
            |(mut c0, mut c2), h| {
                let (a, b) = (2 * h * g_count, (2 * h + 1) * g_count);
                for g in 0..g_count {
                    let (x0, x1, u0, u1) = (x[a + g], x[b + g], u[a + g], u[b + g]);
                    c0 ^= x0 * u0;
                    c2 ^= (x0 ^ x1) * (u0 ^ u1);
                }
                (c0, c2)
            },
            |p, q| (p.0 ^ q.0, p.1 ^ q.1),
        );
        t.absorb_ext(b"wiring/hi-round", &[c0, c2]);
        let r = t.challenge_ext();
        claim = round_next(claim, [c0, c2], r);
        hi_rounds.push([c0, c2]);
        r_hi.push(r);
        x = fold_rows(&x, g_count, r);
        u = fold_rows(&u, g_count, r);
    }
    let family_evals = u;
    debug_assert_eq!(family_evals.len(), g_count);
    t.absorb_ext(b"wiring/family-evals", &family_evals);
    let gamma = t.challenge_ext();

    let ys = dense_y(&layout, &tab);
    let mut weight = vec![BinExt::ZERO; 1 << ROW_VARS];
    let mut claim2 = BinExt::ZERO;
    let mut gp = BinExt::ONE;
    for (y, &ev) in ys.iter().zip(&family_evals) {
        weight.iter_mut().zip(y).for_each(|(w, &v)| *w ^= gp * v);
        claim2 ^= gp * ev;
        gp *= gamma;
    }
    let mut tr = table_at_hi(words, &eq_table(&r_hi));
    let mut lo_rounds = Vec::with_capacity(ROW_VARS);
    let mut r_lo = Vec::with_capacity(ROW_VARS);
    for _ in 0..ROW_VARS {
        let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
        for (w, v) in weight.chunks_exact(2).zip(tr.chunks_exact(2)) {
            c0 ^= w[0] * v[0];
            c2 ^= (w[0] ^ w[1]) * (v[0] ^ v[1]);
        }
        t.absorb_ext(b"wiring/lo-round", &[c0, c2]);
        let r = t.challenge_ext();
        claim2 = round_next(claim2, [c0, c2], r);
        lo_rounds.push([c0, c2]);
        r_lo.push(r);
        weight = dsig_binfield::poly::fold(&weight, r);
        tr = dsig_binfield::poly::fold(&tr, r);
    }
    let table_eval = tr[0];
    debug_assert_eq!(weight[0] * table_eval, claim2);
    t.absorb_ext(b"wiring/table-eval", &[table_eval]);
    let point: Vec<BinExt> = r_lo.into_iter().chain(r_hi).collect();
    Ok((WiringProof { hi_rounds, family_evals, lo_rounds, table_eval }, (point, table_eval)))
}

fn fold_rows(v: &[BinExt], width: usize, r: BinExt) -> Vec<BinExt> {
    let half = v.len() / (2 * width);
    let mut out = vec![BinExt::ZERO; half * width];
    par::for_each_chunk_mut(&mut out, 256 * width, |off, part| {
        for (k, o) in part.iter_mut().enumerate() {
            let idx = off + k;
            let (h, g) = (idx / width, idx % width);
            let (a, b) = (v[2 * h * width + g], v[(2 * h + 1) * width + g]);
            *o = a ^ (r * (a ^ b));
        }
    });
    out
}

/// Verify the wiring of `calls` over a committed table of `instances` states, replaying
/// [`prove`] on the same transcript. Returns the claim `(point, value)` the table's `BinPcs`
/// opening must prove.
pub fn verify(
    calls: &[Call],
    instances: usize,
    proof: &WiringProof,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), WiringError> {
    if !instances.is_power_of_two() {
        return Err(WiringError::TableShape);
    }
    let s = bind_statement(t, calls, instances);
    let tab = Tables::new(&s);
    let (layout, constant) = analyze(calls, instances, Some((&tab.byte_lut, &tab.eq_hi)))?;
    let n_hi = (2 * instances).trailing_zeros() as usize;
    if proof.hi_rounds.len() != n_hi || proof.family_evals.len() != layout.families() || proof.lo_rounds.len() != ROW_VARS {
        return Err(WiringError::ProofShape);
    }
    let mut claim = constant;
    let mut r_hi = Vec::with_capacity(n_hi);
    for &rp in &proof.hi_rounds {
        t.absorb_ext(b"wiring/hi-round", &rp);
        let r = t.challenge_ext();
        claim = round_next(claim, rp, r);
        r_hi.push(r);
    }
    let eq_r = eq_table(&r_hi);
    let xs = eval_x(&layout, &tab, &eq_r, instances);
    let combined = xs.iter().zip(&proof.family_evals).fold(BinExt::ZERO, |a, (&x, &u)| a ^ (x * u));
    if combined != claim {
        return Err(WiringError::Rejected("hi sumcheck final"));
    }
    t.absorb_ext(b"wiring/family-evals", &proof.family_evals);
    let gamma = t.challenge_ext();
    let mut claim2 = BinExt::ZERO;
    let mut gp = BinExt::ONE;
    let mut gammas = Vec::with_capacity(layout.families());
    for &ev in &proof.family_evals {
        claim2 ^= gp * ev;
        gammas.push(gp);
        gp *= gamma;
    }
    let mut r_lo = Vec::with_capacity(ROW_VARS);
    for &rp in &proof.lo_rounds {
        t.absorb_ext(b"wiring/lo-round", &rp);
        let r = t.challenge_ext();
        claim2 = round_next(claim2, rp, r);
        r_lo.push(r);
    }
    let ys = eval_y(&layout, &tab, &r_lo);
    let weight = ys.iter().zip(&gammas).fold(BinExt::ZERO, |a, (&y, &g)| a ^ (y * g));
    if weight * proof.table_eval != claim2 {
        return Err(WiringError::Rejected("lo sumcheck final"));
    }
    t.absorb_ext(b"wiring/table-eval", &[proof.table_eval]);
    Ok((r_lo.into_iter().chain(r_hi).collect(), proof.table_eval))
}

/// Direct check of the wiring equations on an explicit table (reference for tests and the
/// prover's own sanity check): `Ok` iff every anchored bit satisfies its equation.
pub fn check_direct(calls: &[Call], words: &[u64], instances: usize) -> Result<(), WiringError> {
    if words.len() != 2 * instances * WORDS_PER_STATE {
        return Err(WiringError::TableShape);
    }
    let byte = |hi: usize, c: usize| state_byte(words, hi, c) as u8;
    let mut bad = false;
    let total = for_each_perm(calls, |info| {
        let p = info.perm as usize;
        if p >= instances {
            bad = true;
            return;
        }
        let mut expected = info.consts;
        if info.chain {
            for (c, e) in expected.iter_mut().enumerate() {
                *e ^= byte(instances + p - 1, c);
            }
        }
        for &(dl, sp, sl) in &info.copies {
            for k in 0..8 {
                expected[8 * dl as usize + k] ^= byte(instances + sp as usize, 8 * sl as usize + k);
            }
        }
        for (lane, &m) in info.masks.iter().enumerate() {
            for k in 0..8 {
                let c = 8 * lane + k;
                if (m >> k) & 1 == 1 && byte(p, c) != expected[c] {
                    bad = true;
                }
            }
        }
        if let Some(e) = &info.expect
            && (0..DIGEST_BYTES).any(|c| byte(instances + p, c) != e[c])
        {
            bad = true;
        }
    })?;
    if total > instances {
        return Err(WiringError::TooManyPermutations { needed: total, instances });
    }
    if bad { Err(WiringError::Rejected("direct")) } else { Ok(()) }
}

// ------------------------------------------------------------------------------------------------
// XMSS verification as a call graph
// ------------------------------------------------------------------------------------------------

pub mod xmss_calls {
    //! The [`crate::xmss`] verification of one signature as [`Call`]s, in the order
    //! [`crate::xmss::verify_traced`] performs its permutations.

    use super::{Call, Seg};
    use crate::sphincs::hash::{Adrs, TREE, WOTS_ENC, WOTS_HASH, WOTS_PK};
    use crate::sphincs::wots::{OtsKey, codeword};
    use crate::sphincs::{CHAIN_LEN, Digest, Message, V};
    use crate::xmss::{XMSS_HEIGHT, XMSS_LEAVES, XMSS_MSG, XmssPublicKey, XmssSignature};

    /// The public data a verifier needs to lay out one XMSS verification: the leaf index and the
    /// WOTS+C encoding digest (whose base-4 digits fix every chain's start position). Both are
    /// bound by the wiring: the leaf through every address, the digest as the expected output of
    /// the encoding call.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct XmssHint {
        pub leaf: u32,
        pub encoding: Digest,
    }

    impl XmssHint {
        pub const BYTES: usize = 4 + 16;

        /// The hint of an honest signature (`None` if the signature is malformed).
        pub fn of(pk: &XmssPublicKey, m: &Message, sig: &XmssSignature) -> Option<Self> {
            if sig.leaf as usize >= XMSS_LEAVES {
                return None;
            }
            let key = OtsKey { layer: 0, tree: pk.tree, leaf: sig.leaf };
            let d = crate::sphincs::hash::th(&pk.pk_seed, &Adrs::new(0, pk.tree).with_type(XMSS_MSG).with_key_pair(sig.leaf), m, &mut ());
            let mut h = crate::sphincs::hash::hasher(&pk.pk_seed, &key.adrs(WOTS_ENC), &mut ());
            h.update(&d, &mut ()).update(&sig.counter.to_be_bytes(), &mut ());
            let encoding = crate::sphincs::hash::truncate(h.finalize(&mut ()));
            codeword(&encoding)?;
            Some(Self { leaf: sig.leaf, encoding })
        }

        pub fn to_bytes(&self) -> [u8; Self::BYTES] {
            let mut out = [0; Self::BYTES];
            out[..4].copy_from_slice(&self.leaf.to_le_bytes());
            out[4..].copy_from_slice(&self.encoding);
            out
        }
    }

    fn prefix(pk_seed: &Digest, adrs: &Adrs) -> Seg {
        let mut b = pk_seed.to_vec();
        b.extend_from_slice(adrs.as_bytes());
        Seg::Const(b)
    }

    /// Append the calls of one verification of `(pk, m)` laid out by `hint` (the digests named
    /// are offset by `calls.len()` at entry). `None` if the hint cannot describe a valid
    /// verification (leaf out of range, or the encoding is not a WOTS+C codeword).
    pub fn append(calls: &mut Vec<Call>, pk: &XmssPublicKey, m: &Message, hint: &XmssHint) -> Option<()> {
        if hint.leaf as usize >= XMSS_LEAVES {
            return None;
        }
        let x = codeword(&hint.encoding)?;
        let seed = &pk.pk_seed;
        let key = OtsKey { layer: 0, tree: pk.tree, leaf: hint.leaf };
        let base = calls.len();
        let msg_adrs = Adrs::new(0, pk.tree).with_type(XMSS_MSG).with_key_pair(hint.leaf);
        calls.push(Call { data: vec![prefix(seed, &msg_adrs), Seg::Const(m.to_vec())], expect: None });
        calls.push(Call { data: vec![prefix(seed, &key.adrs(WOTS_ENC)), Seg::Digest(base), Seg::Free(4)], expect: Some(hint.encoding) });
        let mut ends = Vec::with_capacity(V);
        for (i, &xi) in x.iter().enumerate() {
            let adrs = key.adrs(WOTS_HASH).with_chain(i as u32);
            let mut prev: Option<usize> = None;
            for from in xi as usize..CHAIN_LEN - 1 {
                let cur = match prev {
                    Some(c) => Seg::Digest(c),
                    None => Seg::Free(16),
                };
                calls.push(Call { data: vec![prefix(seed, &adrs.with_hash(from as u32)), cur], expect: None });
                prev = Some(calls.len() - 1);
            }
            ends.push(prev);
        }
        let mut leaf_data = vec![prefix(seed, &key.adrs(WOTS_PK))];
        leaf_data.extend(ends.iter().map(|e| e.map_or(Seg::Free(16), Seg::Digest)));
        calls.push(Call { data: leaf_data, expect: None });
        let mut cur = calls.len() - 1;
        for z in 0..XMSS_HEIGHT {
            let e = hint.leaf as usize;
            let adrs = Adrs::new(0, pk.tree)
                .with_type(TREE)
                .with_tree_height(z as u32 + 1)
                .with_tree_index((e >> (z + 1)) as u32);
            let children = if (e >> z) & 1 == 0 { [Seg::Digest(cur), Seg::Free(16)] } else { [Seg::Free(16), Seg::Digest(cur)] };
            let mut data = vec![prefix(seed, &adrs)];
            data.extend(children);
            let expect = (z + 1 == XMSS_HEIGHT).then_some(pk.root);
            calls.push(Call { data, expect });
            cur = calls.len() - 1;
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::xmss_calls::{XmssHint, append};
    use super::*;
    use crate::xmss::{XMSS_VERIFY_PERMUTATIONS, XmssKey, verify_traced};
    use dsig_field::keccak::{State, keccak_f};
    use dsig_keccak_gkr::stacked_boundary_words;

    fn table(states: &[State], instances: usize) -> Vec<u64> {
        let mut inputs = states.to_vec();
        inputs.resize(instances, [0; 25]);
        let outputs: Vec<State> = inputs
            .iter()
            .map(|s| {
                let mut o = *s;
                keccak_f(&mut o);
                o
            })
            .collect();
        stacked_boundary_words(&inputs, &outputs)
    }

    fn fixture() -> (Vec<Call>, Vec<State>) {
        let key = XmssKey::generate(&[3u8; 32], 5);
        let pk = key.public_key();
        let m = [9u8; 32];
        let sig = key.sign(77, &m);
        let mut trace = Vec::new();
        assert!(verify_traced(&pk, &m, &sig, &mut trace));
        let hint = XmssHint::of(&pk, &m, &sig).unwrap();
        let mut calls = Vec::new();
        append(&mut calls, &pk, &m, &hint).unwrap();
        assert_eq!(total_permutations(&calls), XMSS_VERIFY_PERMUTATIONS);
        (calls, trace)
    }

    fn roundtrip(calls: &[Call], words: &[u64], instances: usize) -> Result<(), WiringError> {
        let mut tp = BinTranscript::new(b"wiring-test");
        let (proof, claim) = prove(calls, words, instances, &mut tp)?;
        let mut tv = BinTranscript::new(b"wiring-test");
        let vclaim = verify(calls, instances, &proof, &mut tv)?;
        assert_eq!(claim, vclaim);
        let bits = 2 * instances * 2048;
        assert_eq!(words.len() * 64, bits);
        if dsig_binfield::poly::mle_eval_bits(words, &claim.0) != claim.1 {
            return Err(WiringError::Rejected("table claim"));
        }
        Ok(())
    }

    #[test]
    fn honest_xmss_wiring_verifies() {
        let (calls, trace) = fixture();
        let words = table(&trace, 128);
        check_direct(&calls, &words, 128).unwrap();
        roundtrip(&calls, &words, 128).unwrap();
    }

    #[test]
    fn tooth_swapped_chain_steps_are_rejected() {
        let (calls, mut trace) = fixture();
        // Permutations 2.. are chain steps; swap two of them: every state is still a valid
        // Keccak-f input, only the wiring breaks.
        trace.swap(2, 3);
        let words = table(&trace, 128);
        assert!(check_direct(&calls, &words, 128).is_err());
        // The honest prover's sumcheck is internally consistent; the table claim exposes the lie.
        assert!(roundtrip(&calls, &words, 128).is_err());
    }
}
