//! Sponge wiring over a committed `Keccak-f[1600]` boundary table.
//!
//! A batched `Keccak-GKR` proves that a committed `Input || Output` bit table holds `2^m` pairs
//! `(s, Keccak-f(s))`. It says nothing about how the permutations are connected. This module
//! proves the connections: a verification is described as a list of Keccak-256 calls
//! ([`Call`]), each call's message a sequence of public bytes, copies of an earlier call's
//! digest truncated to whole lanes (8, 16, 24 or 32 bytes), and free witness bytes ([`Seg`]);
//! optionally the call's digest, truncated the same way, must equal a public value. [`prove`] and [`verify`] then show that the committed table satisfies
//! every resulting linear equation over `GF(2)`. The relation is the Lean-proved
//! `wots_merkle_wiring` descriptor loaded by [`wots_merkle_descriptor`]; both sides absorb its pin
//! before the call-graph statement. The call list only fills the descriptor's public columns
//! (`public_columns`); the equations are read off the descriptor's gates and buses by
//! `relation`, which eliminates its `block` and `prev` columns instead of committing to them.
//! For the pinned descriptor they come out as:
//!
//! * block 0 of a call: the input state is the padded message block with a zero capacity;
//! * block `b >= 1`: the input state is the previous block's output state XOR the padded block
//!   (the sponge chaining);
//! * a [`Seg::Digest`] byte equals the corresponding output byte (bytes `0..32`) of the last
//!   permutation of the call it names;
//! * a call with `expect` has its truncated digest (output bytes `0..expect.len()`) equal to
//!   `expect`.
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
//! * digest lane `l in {0, 1, 2, 3}` (as many as the statement reads): `Y(64 l + i) = eq(s_lo[0..6], i)`, and `X(out, q)` collects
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
use dsig_binfield::ext::dot;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::keccak::{RATE, State, keccak_f, permutations};
use dsig_field::{Fp, par};
use dsig_piop::ir::ColumnKind;
use dsig_piop::{PiopDescriptor, Witness};

mod hi;
mod relation;
pub(crate) mod zk;
#[cfg(test)]
mod derive_kat;
use relation::{KIN_COPY, KIN_IS_CONST, KIN_SPONGE, KOUT_DIGEST, KOUT_IS_ROOT, KOUT_NEXT, NO_BITS, PermInfo, Relation, Run, Runs, WiringPub};

/// Output bytes a digest copy or an expected digest may read (Lean `digestBytes`): a whole
/// Keccak-256 digest. Copies and expectations are its first 8, 16, 24 or 32 bytes.
pub const DIGEST_BYTES: usize = 32;
/// Row variables of a state in the boundary table (`2^11` bit slots).
pub const ROW_VARS: usize = 11;
const STATE_BYTES: usize = 200;
const LANES: usize = 25;
const WORDS_PER_STATE: usize = 32;
const PROTOCOL: &[u8] = b"dsig-agg/wiring/v2";
/// The pinned descriptor bytes.
pub const WOTS_MERKLE_CBOR: &[u8] = include_bytes!("../../dsig-piop/descriptors/wots_merkle_wiring.dsig.cbor");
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
    /// `Digest(call, bytes)`: the first `bytes` bytes of the digest of an earlier call (whole
    /// lanes: a multiple of 8, at most [`DIGEST_BYTES`]).
    Digest(usize, usize),
    /// `len` unconstrained witness bytes.
    Free(usize),
}

/// One Keccak-256 call: its message segments and, optionally, the first bytes its digest must
/// have (whole lanes: a multiple of 8, at most [`DIGEST_BYTES`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Call {
    pub data: Vec<Seg>,
    pub expect: Option<Vec<u8>>,
}

impl Call {
    pub fn len(&self) -> usize {
        self.data
            .iter()
            .map(|s| match s {
                Seg::Const(b) => b.len(),
                Seg::Digest(_, n) | Seg::Free(n) => *n,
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
                Seg::Digest(c, n) => {
                    out.push(1);
                    out.extend_from_slice(&(*c as u64).to_le_bytes());
                    out.extend_from_slice(&(*n as u64).to_le_bytes());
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
                out.extend_from_slice(&(d.len() as u64).to_le_bytes());
                out.extend_from_slice(d);
            }
            None => out.push(0),
        }
    }
}

/// The bytes a call list is bound by: each call's encoding in order (`Solana.QAx.encodeCalls`).
pub fn encode_calls(calls: &[Call]) -> Vec<u8> {
    let mut out = Vec::new();
    calls.iter().for_each(|c| c.encode(&mut out));
    out
}

/// Total permutations of a call list.
pub fn total_permutations(calls: &[Call]) -> usize {
    calls.iter().map(Call::permutations).sum()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WiringError {
    /// A [`Seg::Digest`] names a call that is not earlier in the list.
    ForwardDigest { call: usize },
    /// A digest copy does not occupy whole, 8-byte-aligned lanes of its block.
    Unaligned { call: usize },
    /// A digest copy or expected digest that is not 8, 16, 24 or 32 bytes.
    DigestWidth { call: usize },
    /// The calls need more permutations than the table has instances.
    TooManyPermutations { needed: usize, instances: usize },
    /// The table length does not match the instance count.
    TableShape,
    ProofShape,
    /// A sumcheck or final consistency check failed.
    Rejected(&'static str),
    /// A call's digest is copied more than once (the descriptor's copy-source flag is a bit).
    DigestReused { call: usize },
    /// The statement's pushes and pops of a descriptor bus do not match one to one.
    Matching(&'static str),
    /// The descriptor has a shape the wiring sumcheck cannot prove exactly.
    Descriptor(String),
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
// Statement: calls -> the descriptor's public columns
// ------------------------------------------------------------------------------------------------

/// One piece of a padded message: public bytes, a digest copy (`perm`: the source call's last
/// permutation; `len` bytes), or free bytes.
#[derive(Clone, Copy)]
enum Piece<'a> {
    Const(&'a [u8]),
    Copy(u32, usize),
    Free(usize),
    /// The first `n` bytes of the call's padding.
    Pad(usize),
}

impl Piece<'_> {
    fn len(&self) -> usize {
        match self {
            Piece::Const(b) => b.len(),
            Piece::Copy(_, n) | Piece::Free(n) | Piece::Pad(n) => *n,
        }
    }
}

/// Append bytes `start .. start + len` of the current permutation's runs (from index `first`),
/// extending the last run when it continues it.
#[allow(clippy::too_many_arguments)]
fn emit(runs: &mut Runs, pool: &mut Vec<u8>, first: usize, start: usize, len: usize, flags: u8, link: u32, link_byte: u8, data: Option<&[u8]>) {
    if flags == 0 || len == 0 {
        return;
    }
    let copy = flags >> KIN_COPY & 1 == 1;
    let n = runs.runs.len();
    let extend = n > first && {
        let last = &runs.runs[n - 1];
        last.start as usize + last.len as usize == start
            && last.flags == flags
            && last.link == link
            && (!copy || last.link_byte as usize + last.len as usize == link_byte as usize)
            && (last.bits == NO_BITS) == data.is_none()
            && (last.bits == NO_BITS || last.bits as usize + last.len as usize == pool.len())
    };
    if extend {
        runs.runs[n - 1].len += len as u8;
    } else {
        let bits = if data.is_some() { pool.len() as u32 } else { NO_BITS };
        runs.runs.push(Run { start: start as u8, len: len as u8, flags, link_byte, link, bits });
    }
    if let Some(d) = data {
        pool.extend_from_slice(d);
    }
}

/// Fill the public columns of `wots_merkle_wiring` for `calls`: input byte `c` of a block is a
/// constant (the message, padding and zero capacity), a copy of digest byte `byte` of an earlier
/// call, or free, and continuation blocks are marked `sponge`; the first bytes of a call's last
/// permutation's output are a copy source as far as a later call copies the digest and expected
/// as far as the call's `expect` reaches, and every non-final block's output is marked `next`. The equations these
/// columns select are the descriptor's ([`relation`]).
fn public_columns(calls: &[Call], instances: usize) -> Result<WiringPub, WiringError> {
    public_columns_with_pad(calls, instances, 0x01)
}

fn public_columns_with_pad(calls: &[Call], instances: usize, pad_byte: u8) -> Result<WiringPub, WiringError> {
    let lanes_ok = |n: usize| n % 8 == 0 && (8..=DIGEST_BYTES).contains(&n);
    // Copies of each call's digest, and the bytes copied.
    let mut copies = vec![(0u32, 0usize); calls.len()];
    // The first permutation of each call, and the last one's.
    let mut firsts: Vec<usize> = Vec::with_capacity(calls.len() + 1);
    let mut last_perm: Vec<u32> = Vec::with_capacity(calls.len());
    firsts.push(0);
    for (ci, call) in calls.iter().enumerate() {
        let next = firsts[ci] + call.permutations();
        firsts.push(next);
        last_perm.push(next as u32 - 1);
        if call.expect.as_ref().is_some_and(|e| !lanes_ok(e.len())) {
            return Err(WiringError::DigestWidth { call: ci });
        }
        for s in &call.data {
            if let Seg::Digest(c, n) = s {
                if *c >= ci {
                    return Err(WiringError::ForwardDigest { call: ci });
                }
                if !lanes_ok(*n) {
                    return Err(WiringError::DigestWidth { call: ci });
                }
                copies[*c] = (copies[*c].0 + 1, *n);
            }
        }
    }
    // The descriptor's `digest` push multiplicity is a bit: a digest is copied at most once.
    if let Some(call) = copies.iter().position(|&(n, _)| n > 1) {
        return Err(WiringError::DigestReused { call });
    }
    let total = firsts[calls.len()];
    if total > instances {
        return Err(WiringError::TooManyPermutations { needed: total, instances });
    }
    // The columns of contiguous ranges of calls, in parallel, concatenated in order.
    let chunk = calls.len().div_ceil(4 * par::threads()).max(1024);
    let parts = par::map_range(calls.len().div_ceil(chunk), 1, |k| -> Result<WiringPub, WiringError> {
        let range = k * chunk..((k + 1) * chunk).min(calls.len());
        let perms = firsts[range.end] - firsts[range.start];
        let mut columns = WiringPub { perms, kin: Runs::default(), kout: Runs::default(), bits: Vec::with_capacity(160 * perms) };
        columns.kin.runs.reserve(6 * perms);
        columns.kout.runs.reserve(2 * perms);
        columns.kin.first.reserve(perms);
        columns.kout.first.reserve(perms);
        let mut pieces: Vec<Piece> = Vec::new();
        let mut next = firsts[range.start];
        const ZERO: [u8; STATE_BYTES - RATE] = [0; STATE_BYTES - RATE];
        for (ci, call) in calls[range.clone()].iter().enumerate().map(|(i, c)| (range.start + i, c)) {
            let n = call.len();
            let padded = (n / RATE + 1) * RATE;
            let blocks = padded / RATE;
            // `pad10*1`: always public bytes after the message.
            let mut pad = [0u8; RATE];
            let pad_len = padded - n;
            pad[0] ^= pad_byte;
            pad[pad_len - 1] ^= 0x80;
            pieces.clear();
            for seg in &call.data {
                pieces.push(match seg {
                    Seg::Const(b) => Piece::Const(b),
                    Seg::Digest(c, n) => Piece::Copy(*last_perm.get(*c).filter(|_| *c < ci).ok_or(WiringError::ForwardDigest { call: ci })?, *n),
                    Seg::Free(len) => Piece::Free(*len),
                });
            }
            pieces.push(Piece::Pad(pad_len));
            let mut walk = pieces.iter().copied().peekable();
            let mut off = 0usize; // into the current piece
            for b in 0..blocks {
                let p = next + b;
                let sponge = if b > 0 { 1 << KIN_SPONGE } else { 0 };
                let kin = &mut columns.kin;
                kin.first.push(kin.runs.len() as u32);
                let first = kin.runs.len();
                let mut c = 0usize;
                while c < RATE {
                    let piece = *walk.peek().expect("pieces cover the padded message");
                    let take = (piece.len() - off).min(RATE - c);
                    match piece {
                        Piece::Const(bytes) => emit(kin, &mut columns.bits, first, c, take, sponge | 1 << KIN_IS_CONST, 0, 0, Some(&bytes[off..off + take])),
                        Piece::Copy(perm, _) => emit(kin, &mut columns.bits, first, c, take, sponge | 1 << KIN_COPY, perm, off as u8, None),
                        Piece::Free(_) => emit(kin, &mut columns.bits, first, c, take, sponge, 0, 0, None),
                        Piece::Pad(_) => emit(kin, &mut columns.bits, first, c, take, sponge | 1 << KIN_IS_CONST, 0, 0, Some(&pad[off..off + take])),
                    }
                    c += take;
                    off += take;
                    if off == piece.len() {
                        walk.next();
                        off = 0;
                    }
                }
                emit(kin, &mut columns.bits, first, RATE, STATE_BYTES - RATE, sponge | 1 << KIN_IS_CONST, 0, 0, Some(&ZERO));
                // The layout copies whole lanes of a digest into whole lanes.
                if kin.runs[first..].iter().any(|r| r.flags >> KIN_COPY & 1 == 1 && (r.start % 8 != 0 || r.len % 8 != 0 || r.link_byte % 8 != 0)) {
                    return Err(WiringError::Unaligned { call: ci });
                }
                let kout = &mut columns.kout;
                kout.first.push(kout.runs.len() as u32);
                if b + 1 < blocks {
                    kout.runs.push(Run { start: 0, len: STATE_BYTES as u8, flags: 1 << KOUT_NEXT, link_byte: 0, link: (p + 1) as u32, bits: NO_BITS });
                } else {
                    // Bytes `0..copied` are a copy source, bytes `0..expected` expected: one run per
                    // stretch with the same flags.
                    let copied = if copies[ci].0 == 1 { copies[ci].1 } else { 0 };
                    let expected = call.expect.as_ref().map_or(0, Vec::len);
                    let (lo, hi) = (copied.min(expected), copied.max(expected));
                    for (start, end) in [(0, lo), (lo, hi)] {
                        if start == end {
                            continue;
                        }
                        let mut flags = 0;
                        if start < copied {
                            flags |= 1 << KOUT_DIGEST;
                        }
                        let mut bits = NO_BITS;
                        if let Some(e) = call.expect.as_ref().filter(|_| start < expected) {
                            flags |= 1 << KOUT_IS_ROOT;
                            bits = columns.bits.len() as u32;
                            columns.bits.extend_from_slice(&e[start..end]);
                        }
                        kout.runs.push(Run { start: start as u8, len: (end - start) as u8, flags, link_byte: 0, link: 0, bits });
                    }
                }
            }
            next += blocks;
        }
        Ok(columns)
    });
    let mut columns = WiringPub { perms: total, kin: Runs::default(), kout: Runs::default(), bits: Vec::new() };
    let parts = parts.into_iter().collect::<Result<Vec<_>, _>>()?;
    columns.bits.reserve_exact(parts.iter().map(|p| p.bits.len()).sum());
    for (side, runs) in [(0, &mut columns.kin), (1, &mut columns.kout)] {
        fn side_of(p: &WiringPub, side: usize) -> &Runs {
            if side == 0 { &p.kin } else { &p.kout }
        }
        runs.runs.reserve_exact(parts.iter().map(|p| side_of(p, side).runs.len()).sum());
        runs.first.reserve_exact(total + 1);
        let mut bits_base = 0u32;
        for p in &parts {
            let (base, part) = (runs.runs.len() as u32, side_of(p, side));
            runs.first.extend(part.first.iter().map(|&f| f + base));
            runs.runs.extend(part.runs.iter().map(|r| Run { bits: if r.bits == NO_BITS { NO_BITS } else { r.bits + bits_base }, ..*r }));
            bits_base += p.bits.len() as u32;
        }
        runs.first.push(runs.runs.len() as u32);
    }
    for p in &parts {
        columns.bits.extend_from_slice(&p.bits);
    }
    Ok(columns)
}

/// Public column `col` of table `side` (`0` input, `1` output) at row `r` (`2048 p + 8 c + k`).
fn public_value(columns: &WiringPub, side: usize, col: &str, r: usize) -> Option<u64> {
    let (p, c, k) = (r / 2048, (r % 2048) / 8, r % 8);
    let b = if c < STATE_BYTES && p < columns.perms { columns.byte(side, p, c) } else { relation::PubByte::default() };
    let flag = |f: u8| u64::from(b.flags >> f & 1);
    Some(match (side, col) {
        (0, "is_const") => flag(KIN_IS_CONST),
        (0, "const") | (1, "root") => u64::from(b.bits >> k & 1),
        (0, "copy") => flag(KIN_COPY),
        (0, "copy_src") | (1, "next_id") => u64::from(b.link),
        (0, "copy_slot") => 8 * u64::from(b.link_byte) + k as u64,
        (0, "sponge") => flag(KIN_SPONGE),
        (_, "id") => p as u64,
        (_, "slot") => (r % 2048) as u64,
        (1, "digest") => flag(KOUT_DIGEST),
        (1, "next") => flag(KOUT_NEXT),
        (1, "is_root") => flag(KOUT_IS_ROOT),
        _ => return None,
    })
}

/// The public columns `calls` fill, row by row, in a witness of [`wots_merkle_descriptor`] whose
/// committed columns are left unset. The wiring proof never builds them (it reads the run
/// encoding); they are for evaluating the descriptor itself on a statement.
pub fn public_witness(calls: &[Call], instances: usize) -> Result<Witness<'static>, WiringError> {
    let columns = public_columns(calls, instances)?;
    let d = wots_merkle_descriptor();
    let mut w = Witness::new(d);
    for (side, name) in ["kin", "kout"].into_iter().enumerate() {
        let (_, t) = d.table(name).ok_or(WiringError::TableShape)?;
        if t.rows() != instances << ROW_VARS {
            return Err(WiringError::TableShape);
        }
        for c in t.columns().iter().filter(|c| c.kind() == ColumnKind::Public) {
            let values = (0..t.rows())
                .map(|r| public_value(&columns, side, c.name(), r).map(Fp::new))
                .collect::<Option<Vec<Fp>>>()
                .ok_or_else(|| WiringError::Descriptor("a public column the run encoding does not fill".into()))?;
            w.set(name, c.name(), values).map_err(|_| WiringError::TableShape)?;
        }
    }
    Ok(w)
}

/// Every column of [`wots_merkle_descriptor`] on the statement `calls` over the permutation
/// inputs `inputs` (padded with zero states to `instances`): the public columns of
/// [`public_witness`], `bit` the inputs and their `Keccak-f` outputs, and the auxiliaries the
/// descriptor's buses and gates define: `prev` the previous output bit on continuation rows,
/// `block` the constant, the copied digest bit, or the input bit's own share (`bit` xor `prev`).
/// Nothing is checked: a table that does not meet `calls` gives an assignment the descriptor
/// rejects.
pub fn descriptor_witness(calls: &[Call], inputs: &[State], instances: usize) -> Result<Witness<'static>, WiringError> {
    if inputs.len() > instances {
        return Err(WiringError::TooManyPermutations { needed: inputs.len(), instances });
    }
    let mut w = public_witness(calls, instances)?;
    let mut ins = inputs.to_vec();
    ins.resize(instances, [0; LANES]);
    let outs: Vec<State> = ins
        .iter()
        .map(|s| {
            let mut o = *s;
            keccak_f(&mut o);
            o
        })
        .collect();
    let width = 1 << ROW_VARS;
    let rows = instances * width;
    let bit = |st: &[State], r: usize| {
        let x = r % width;
        if x < 64 * LANES { st[r / width][x / 64] >> (x % 64) & 1 } else { 0 }
    };
    let col = |c: &str| -> Result<Vec<u64>, WiringError> {
        Ok(w.get("kin", c).ok_or(WiringError::TableShape)?.iter().map(|v| v.value()).collect())
    };
    let (is_const, konst, copy, copy_src, copy_slot, sponge) =
        (col("is_const")?, col("const")?, col("copy")?, col("copy_src")?, col("copy_slot")?, col("sponge")?);
    let kin_bit: Vec<u64> = (0..rows).map(|r| bit(&ins, r)).collect();
    let kout_bit: Vec<u64> = (0..rows).map(|r| bit(&outs, r)).collect();
    let prev: Vec<u64> = (0..rows).map(|r| if sponge[r] == 1 { kout_bit[r - width] } else { 0 }).collect();
    let block: Vec<u64> = (0..rows)
        .map(|r| {
            if is_const[r] == 1 {
                konst[r]
            } else if copy[r] == 1 {
                kout_bit[copy_src[r] as usize * width + copy_slot[r] as usize]
            } else {
                kin_bit[r] ^ prev[r]
            }
        })
        .collect();
    let fp = |v: Vec<u64>| v.into_iter().map(Fp::new).collect::<Vec<_>>();
    for (t, c, v) in [("kin", "bit", kin_bit), ("kin", "block", block), ("kin", "prev", prev), ("kout", "bit", kout_bit)] {
        w.set(t, c, fp(v)).map_err(|_| WiringError::TableShape)?;
    }
    Ok(w)
}

/// The wiring relation of the pinned descriptor.
fn wots_merkle_relation() -> &'static Relation {
    static RELATION: OnceLock<Relation> = OnceLock::new();
    RELATION.get_or_init(|| Relation::from_descriptor(wots_merkle_descriptor()).expect("the pinned descriptor is a wiring relation"))
}

/// A lane family: the `(lane, byte mask)` keys anchored by exactly the same permutations, which
/// share one `X` (weight `eq(s_hi, (in, p))` on `(in, p)` for every member `p`, and on
/// `(out, p - 1)` too when `p` continues a sponge).
struct LaneFamily {
    lanes: Vec<(u8, u8)>,
}

/// The `X` terms of digest lane `l`: copies `(dest perm, dest lane, src perm)` and expected
/// digests `perm`.
#[derive(Default)]
struct DigestFamily {
    copies: Vec<(u32, u8, u32)>,
    expects: Vec<u32>,
}

/// Permutations by template: the anchored-byte masks of every lane and the chain bit. A key
/// `(lane, mask)` is anchored by the permutations of the templates whose mask at `lane` is
/// `mask`, so a lane family is a set of templates, and a permutation's families are its
/// template's.
struct Templates {
    /// The template of each permutation of the statement, in order.
    of: Vec<u32>,
    chain: Vec<bool>,
    /// The lane families of template `t`, ascending: `fams[first[t]..first[t + 1]]`.
    first: Vec<u32>,
    fams: Vec<u32>,
}

impl Templates {
    #[inline]
    fn families(&self, t: u32) -> &[u32] {
        &self.fams[self.first[t as usize] as usize..self.first[t as usize + 1] as usize]
    }

    /// The lane families of permutation `p` and its chain bit.
    #[inline]
    fn of_perm(&self, p: usize) -> (&[u32], bool) {
        let t = self.of[p];
        (self.families(t), self.chain[t as usize])
    }

    fn count(&self) -> usize {
        self.chain.len()
    }
}

struct Layout {
    lane_families: Vec<LaneFamily>,
    templates: Templates,
    /// One family per digest lane the statement reads, from lane 0 to the highest.
    digest: Vec<DigestFamily>,
}

impl Layout {
    fn families(&self) -> usize {
        self.lane_families.len() + self.digest.len()
    }

    fn perms(&self) -> usize {
        self.templates.of.len()
    }
}

/// `sum_c lut(c, v_c)` for the nibble tables `nib[2c + h][v] = byte weight of nibble h of v`.
#[inline]
fn nibble_at(nib: &[[BinExt; 16]], c: usize, v: u8) -> BinExt {
    nib[2 * c][(v & 15) as usize] ^ nib[2 * c + 1][(v >> 4) as usize]
}

fn analyze(rel: &Relation, calls: &[Call], instances: usize, consts: Option<(&[[BinExt; 16]], &[BinExt])>) -> Result<(Layout, BinExt), WiringError> {
    analyze_with_pad(rel, calls, instances, 0x01, consts)
}

/// Families of `calls` (and, with the nibble tables and `eq(s_hi, .)`, the constant term
/// `sum_x eq(s, x) c_x`).
fn analyze_with_pad(
    rel: &Relation,
    calls: &[Call],
    instances: usize,
    pad_byte: u8,
    consts: Option<(&[[BinExt; 16]], &[BinExt])>,
) -> Result<(Layout, BinExt), WiringError> {
    let st = crate::stages::Stages::start();
    let columns = public_columns_with_pad(calls, instances, pad_byte)?;
    st.mark("a.columns");
    let mut index: HashMap<([u8; LANES], bool), u32> = HashMap::new();
    let mut masks: Vec<[u8; LANES]> = Vec::new();
    let mut chain: Vec<bool> = Vec::new();
    let mut of: Vec<u32> = Vec::with_capacity(columns.perms);
    let mut digest: Vec<DigestFamily> = Vec::new();
    let mut constant = BinExt::ZERO;
    let mut overflow = false;
    // The constant term of a permutation, on the worker that derived its equations.
    let constant_of = |info: &PermInfo| -> BinExt {
        let Some((nib, eq_hi)) = consts else { return BinExt::ZERO };
        if info.perm as usize >= instances {
            return BinExt::ZERO;
        }
        let mut acc = BinExt::ZERO;
        for (c, &v) in info.consts.iter().enumerate() {
            if v != 0 {
                acc ^= nibble_at(nib, c, v);
            }
        }
        let mut out_acc = BinExt::ZERO;
        if let Some(e) = &info.expect {
            for (c, &v) in e[..8 * info.expect_lanes as usize].iter().enumerate() {
                out_acc ^= nibble_at(nib, c, v);
            }
        }
        (eq_hi[info.perm as usize] * acc) ^ (eq_hi[instances + info.perm as usize] * out_acc)
    };
    let total = rel.for_each_perm_mapped(&columns, constant_of, |info, c| {
        if info.perm as usize >= instances {
            overflow = true;
            return;
        }
        let t = *index.entry((info.masks, info.chain)).or_insert_with(|| {
            masks.push(info.masks);
            chain.push(info.chain);
            (chain.len() - 1) as u32
        });
        of.push(t);
        let lanes = info.copies.iter().map(|&(_, _, sl)| sl as usize + 1).chain([info.expect_lanes as usize]).max().unwrap_or(0);
        if digest.len() < lanes {
            digest.resize_with(lanes, DigestFamily::default);
        }
        for &(dl, sp, sl) in &info.copies {
            digest[sl as usize].copies.push((info.perm, dl, sp));
        }
        if info.expect.is_some() {
            for d in &mut digest[..info.expect_lanes as usize] {
                d.expects.push(info.perm);
            }
        }
        constant ^= c;
    })?;
    st.mark("a.derive");
    if overflow || total > instances {
        return Err(WiringError::TooManyPermutations { needed: total, instances });
    }
    // Two keys anchored by the same permutations are anchored by the same templates (each
    // permutation has one template, each template a permutation): one family per distinct set of
    // templates, in the order of its smallest key, its keys ascending.
    let mut key_templates: Vec<Vec<u32>> = vec![Vec::new(); LANES * 256];
    for (t, m) in masks.iter().enumerate() {
        for (lane, &mask) in m.iter().enumerate() {
            if mask != 0 {
                key_templates[lane * 256 + mask as usize].push(t as u32);
            }
        }
    }
    let mut family_of: HashMap<Vec<u32>, usize> = HashMap::new();
    let mut lane_families: Vec<LaneFamily> = Vec::new();
    let mut fams_of: Vec<Vec<u32>> = vec![Vec::new(); chain.len()];
    for (k, ts) in key_templates.into_iter().enumerate() {
        if ts.is_empty() {
            continue;
        }
        let key = ((k / 256) as u8, (k % 256) as u8);
        let f = match family_of.get(&ts) {
            Some(&f) => f,
            None => {
                let f = lane_families.len();
                lane_families.push(LaneFamily { lanes: Vec::new() });
                for &t in &ts {
                    fams_of[t as usize].push(f as u32);
                }
                family_of.insert(ts, f);
                f
            }
        };
        lane_families[f].lanes.push(key);
    }
    let mut first = Vec::with_capacity(fams_of.len() + 1);
    first.push(0u32);
    let mut fams = Vec::new();
    for f in fams_of {
        fams.extend(f);
        first.push(fams.len() as u32);
    }
    st.mark("a.families");
    Ok((Layout { lane_families, templates: Templates { of, chain, first, fams }, digest }, constant))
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
    /// `nibble_lut[2c + h][v]`: the sum of `eq(s_lo, 8c + 4h + q)` over the set bits `q` of
    /// `v < 16`, so a state byte `v` at `c` weighs `nibble_lut[2c][v & 15] + nibble_lut[2c + 1][v >> 4]`
    /// (tables that stay in cache).
    nibble_lut: Vec<[BinExt; 16]>,
}

fn subset_lut<const N: usize>(weights: &[BinExt]) -> [BinExt; N] {
    let mut t = [BinExt::ZERO; N];
    for m in 1usize..N {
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
        let nibble_lut = (0..2 * STATE_BYTES).map(|h| subset_lut(&eq_lo[4 * h..4 * h + 4])).collect();
        Self { eq_lo, eq_lo6, eq_lane, eq_hi, nibble_lut }
    }
}

fn bind_statement(t: &mut BinTranscript, rel: &Relation, calls: &[Call], instances: usize) -> Vec<BinExt> {
    bind_statement_with_pad(t, rel, calls, instances, 0x01)
}

fn bind_statement_with_pad(t: &mut BinTranscript, rel: &Relation, calls: &[Call], instances: usize, pad_byte: u8) -> Vec<BinExt> {
    t.absorb_digest32(b"wiring/lean-descriptor", rel.pin());
    if pad_byte != 0x01 {
        t.absorb_small(b"wiring/pad-byte", &[pad_byte]);
    }
    let mut bytes = Vec::with_capacity(16 + 64 * calls.len());
    bytes.extend_from_slice(&(instances as u64).to_le_bytes());
    bytes.extend_from_slice(&(calls.len() as u64).to_le_bytes());
    calls.iter().for_each(|c| c.encode(&mut bytes));
    t.absorb_app_digest(PROTOCOL, &dsig_field::keccak::hash_leaf(&bytes));
    t.challenge_exts(ROW_VARS + instances.trailing_zeros() as usize + 1)
}

/// Visit the high-coordinate coefficients of one family. Multiple edges can contribute
/// to the same position in the digest families.
fn visit_x(layout: &Layout, tab: &Tables, instances: usize, g: usize, mut add: impl FnMut(usize, BinExt)) {
    if g < layout.lane_families.len() {
        for p in 0..layout.perms() {
            let (fams, chain) = layout.templates.of_perm(p);
            if fams.binary_search(&(g as u32)).is_ok() {
                add(p, tab.eq_hi[p]);
                if chain {
                    add(instances + p - 1, tab.eq_hi[p]);
                }
            }
        }
    } else {
        let l = g - layout.lane_families.len();
        let fam = &layout.digest[l];
        for &(dp, dl, sp) in &fam.copies {
            add(instances + sp as usize, tab.eq_hi[dp as usize] * tab.eq_lane[dl as usize]);
        }
        for &p in &fam.expects {
            let hi = instances + p as usize;
            add(hi, tab.eq_hi[hi] * tab.eq_lane[l]);
        }
    }
}

/// `X_g(hi)` for every family as a hi-major table.
#[cfg(test)]
fn dense_x(layout: &Layout, tab: &Tables, instances: usize) -> Vec<BinExt> {
    let families = layout.families();
    let mut x = vec![BinExt::ZERO; 2 * instances * families];
    for g in 0..families {
        visit_x(layout, tab, instances, g, |hi, coefficient| x[hi * families + g] ^= coefficient);
    }
    x
}

/// `X_g~(r_hi)` for every family. A member `p` of a lane family contributes
/// `eq_hi[p] (eq_r[p] + [chain] eq_r[instances + p - 1])`, which depends on `p` alone: summed per
/// template, then per family over its templates. A digest copy into lane `dl` contributes
/// `eq_lane[dl] eq_hi[dp] eq_r[instances + sp]`: summed per destination lane, then weighed.
fn eval_x(layout: &Layout, tab: &Tables, eq_r: &[BinExt], instances: usize) -> Vec<BinExt> {
    let tm = &layout.templates;
    let xor = |mut a: Vec<BinExt>, b: Vec<BinExt>| {
        a.iter_mut().zip(b).for_each(|(x, y)| *x ^= y);
        a
    };
    let per_template = par::fold_range(
        layout.perms(),
        4096,
        || vec![BinExt::ZERO; tm.count()],
        |mut acc, p| {
            let t = tm.of[p] as usize;
            let w = if tm.chain[t] { eq_r[p] ^ eq_r[instances + p - 1] } else { eq_r[p] };
            acc[t] ^= tab.eq_hi[p] * w;
            acc
        },
        xor,
    );
    let mut out = vec![BinExt::ZERO; layout.lane_families.len()];
    for (t, &v) in per_template.iter().enumerate() {
        for &g in tm.families(t as u32) {
            out[g as usize] ^= v;
        }
    }
    for (l, fam) in layout.digest.iter().enumerate() {
        let by_lane = par::fold_range(
            fam.copies.len(),
            4096,
            || vec![BinExt::ZERO; LANES],
            |mut acc, i| {
                let (dp, dl, sp) = fam.copies[i];
                acc[dl as usize] ^= tab.eq_hi[dp as usize] * eq_r[instances + sp as usize];
                acc
            },
            xor,
        );
        let expects = par::fold_range(
            fam.expects.len(),
            4096,
            || BinExt::ZERO,
            |acc, i| {
                let hi = instances + fam.expects[i] as usize;
                acc ^ (tab.eq_hi[hi] * eq_r[hi])
            },
            |a, b| a ^ b,
        );
        out.push(by_lane.iter().zip(&tab.eq_lane).fold(tab.eq_lane[l] * expects, |a, (&v, &e)| a ^ (e * v)));
    }
    out
}

/// `sum_g gammas[g] Y_g` without forming the `Y_g`: a lane family's `Y_g` is `eq_lo` on the
/// bytes of its lanes (the union of its lane masks), a digest family's is `eq_lo6` on its lane.
fn y_weight(layout: &Layout, tab: &Tables, gammas: &[BinExt]) -> Vec<BinExt> {
    let mut coef = [BinExt::ZERO; STATE_BYTES];
    for (fam, &gp) in layout.lane_families.iter().zip(gammas) {
        let mut masks = [0u8; LANES];
        for &(lane, m) in &fam.lanes {
            masks[lane as usize] |= m;
        }
        for (lane, &m) in masks.iter().enumerate() {
            for k in 0..8 {
                if (m >> k) & 1 == 1 {
                    coef[8 * lane + k] ^= gp;
                }
            }
        }
    }
    let mut weight = vec![BinExt::ZERO; 1 << ROW_VARS];
    for (c, &k) in coef.iter().enumerate() {
        if k != BinExt::ZERO {
            for q in 8 * c..8 * c + 8 {
                weight[q] = k * tab.eq_lo[q];
            }
        }
    }
    let lanes = layout.lane_families.len();
    for (l, &k) in gammas[lanes..].iter().enumerate() {
        for (i, &e) in tab.eq_lo6.iter().enumerate() {
            weight[64 * l + i] ^= k * e;
        }
    }
    weight
}
/// Low-coordinate weight table for each family.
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
    for l in 0..layout.digest.len() {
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
    for l in 0..layout.digest.len() {
        out.push((0..64).fold(BinExt::ZERO, |a, i| a ^ (tab.eq_lo6[i] * eq_r[64 * l + i])));
    }
    out
}

#[inline]
fn state_byte(words: &[u64], hi: usize, c: usize) -> usize {
    ((words[hi * WORDS_PER_STATE + c / 8] >> (8 * (c % 8))) & 0xFF) as usize
}

/// The 8x8 bit matrix whose row `k` is byte `k` of `x`, transposed: bit `i` of byte `k` goes to
/// bit `k` of byte `i`.
#[inline]
fn transpose8(mut x: u64) -> u64 {
    let mut t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA;
    x ^= t ^ (t << 7);
    t = (x ^ (x >> 14)) & 0x0000_CCCC_0000_CCCC;
    x ^= t ^ (t << 14);
    t = (x ^ (x >> 28)) & 0x0000_0000_F0F0_F0F0;
    x ^ t ^ (t << 28)
}

/// `sum_{hi in rows} w(hi) T(hi, lo)` for every row `lo`. Eight table rows at a time: the subset
/// sums of their eight weights, and for each `lo` the byte of their eight bits picks one.
fn weighted_rows(words: &[u64], rows: std::ops::Range<usize>, w: &(impl Fn(usize) -> BinExt + Sync)) -> Vec<BinExt> {
    let groups = rows.len().div_ceil(8);
    par::fold_range(
        groups,
        16,
        || vec![BinExt::ZERO; 1 << ROW_VARS],
        |mut acc, k| {
            let base = rows.start + 8 * k;
            let n = (rows.end - base).min(8);
            let ws: [BinExt; 8] = core::array::from_fn(|i| if i < n { w(base + i) } else { BinExt::ZERO });
            if ws.iter().all(|&x| x == BinExt::ZERO) {
                return acc;
            }
            let sums: [BinExt; 256] = subset_lut(&ws);
            for j in 0..WORDS_PER_STATE {
                let x: [u64; 8] = core::array::from_fn(|i| if i < n { words[(base + i) * WORDS_PER_STATE + j] } else { 0 });
                if x.iter().all(|&v| v == 0) {
                    continue;
                }
                for b in 0..8 {
                    let m = x.iter().enumerate().fold(0u64, |m, (i, &v)| m | ((v >> (8 * b)) & 0xFF) << (8 * i));
                    if m == 0 {
                        continue;
                    }
                    let m = transpose8(m);
                    for i in 0..8 {
                        let v = (m >> (8 * i)) as u8;
                        if v != 0 {
                            acc[64 * j + 8 * b + i] ^= sums[v as usize];
                        }
                    }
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

/// `sum_hi weights[hi] T(hi, lo)` for every row `lo` (`T~(hi = r_hi, lo)` for `eq(r_hi, .)`).
fn table_at_hi(words: &[u64], weights: &[BinExt]) -> Vec<BinExt> {
    weighted_rows(words, 0..weights.len(), &|hi| weights[hi])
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
    prove_with_pad(wots_merkle_relation(), calls, words, instances, 0x01, t)
}

/// [`prove`] for `TurboSHAKE256` sponge calls (`Keccak-p[1600, 12]`) at domain byte `domain`
/// (`0x1F` for plain TurboSHAKE256, `0x51` for qAx).
pub fn prove_turboshake(
    calls: &[Call],
    words: &[u64],
    instances: usize,
    domain: u8,
    t: &mut BinTranscript,
) -> Result<(WiringProof, (Vec<BinExt>, BinExt)), WiringError> {
    prove_with_pad(wots_merkle_relation(), calls, words, instances, domain, t)
}

#[cfg(test)]
fn prove_with(
    rel: &Relation,
    calls: &[Call],
    words: &[u64],
    instances: usize,
    t: &mut BinTranscript,
) -> Result<(WiringProof, (Vec<BinExt>, BinExt)), WiringError> {
    prove_with_pad(rel, calls, words, instances, 0x01, t)
}

fn prove_with_pad(
    rel: &Relation,
    calls: &[Call],
    words: &[u64],
    instances: usize,
    pad_byte: u8,
    t: &mut BinTranscript,
) -> Result<(WiringProof, (Vec<BinExt>, BinExt)), WiringError> {
    if !instances.is_power_of_two() || words.len() != 2 * instances * WORDS_PER_STATE {
        return Err(WiringError::TableShape);
    }
    let st = crate::stages::Stages::start();
    let s = bind_statement_with_pad(t, rel, calls, instances, pad_byte);
    st.mark("w.bind");
    let tab = Tables::new(&s);
    st.mark("w.tables");
    let (layout, constant) = analyze_with_pad(rel, calls, instances, pad_byte, Some((&tab.nibble_lut, &tab.eq_hi)))?;
    st.mark("w.analyze");
    let hp = hi::HiProver::new(&layout, &tab, words, instances);
    let (hi_rounds, r_hi, family_evals, mut tr) = hp.rounds(t, &st);
    #[cfg(debug_assertions)]
    {
        let claim = hi_rounds.iter().zip(&r_hi).fold(constant, |c, (&rp, &r)| round_next(c, rp, r));
        let xs = eval_x(&layout, &tab, &eq_table(&r_hi), instances);
        debug_assert_eq!(dot(&xs, &family_evals), claim, "the hi rounds end at sum_g X_g~ U_g~");
    }
    #[cfg(not(debug_assertions))]
    let _ = constant;
    t.absorb_ext(b"wiring/family-evals", &family_evals);
    let gamma = t.challenge_ext();

    let mut gammas = Vec::with_capacity(family_evals.len());
    let mut claim2 = BinExt::ZERO;
    let mut gp = BinExt::ONE;
    for &ev in &family_evals {
        claim2 ^= gp * ev;
        gammas.push(gp);
        gp *= gamma;
    }
    let mut weight = y_weight(&layout, &tab, &gammas);
    st.mark("w.y_weight");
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
    st.mark(&format!("w.lo_rounds g={}", layout.families()));
    debug_assert_eq!(weight[0] * table_eval, claim2);
    t.absorb_ext(b"wiring/table-eval", &[table_eval]);
    let point: Vec<BinExt> = r_lo.into_iter().chain(r_hi).collect();
    Ok((WiringProof { hi_rounds, family_evals, lo_rounds, table_eval }, (point, table_eval)))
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
    verify_with_pad(wots_merkle_relation(), calls, instances, proof, 0x01, t)
}

/// [`verify`] for `TurboSHAKE256` sponge calls (`Keccak-p[1600, 12]`) at domain byte `domain`.
pub fn verify_turboshake(
    calls: &[Call],
    instances: usize,
    proof: &WiringProof,
    domain: u8,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), WiringError> {
    verify_with_pad(wots_merkle_relation(), calls, instances, proof, domain, t)
}

#[cfg(test)]
fn verify_with(
    rel: &Relation,
    calls: &[Call],
    instances: usize,
    proof: &WiringProof,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), WiringError> {
    verify_with_pad(rel, calls, instances, proof, 0x01, t)
}

fn verify_with_pad(
    rel: &Relation,
    calls: &[Call],
    instances: usize,
    proof: &WiringProof,
    pad_byte: u8,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), WiringError> {
    if !instances.is_power_of_two() {
        return Err(WiringError::TableShape);
    }
    let st = crate::stages::Stages::start();
    let s = bind_statement_with_pad(t, rel, calls, instances, pad_byte);
    st.mark("vw.bind");
    let tab = Tables::new(&s);
    st.mark("vw.tables");
    let (layout, constant) = analyze_with_pad(rel, calls, instances, pad_byte, Some((&tab.nibble_lut, &tab.eq_hi)))?;
    st.mark("vw.analyze");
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
    st.mark("vw.eq_r");
    let xs = eval_x(&layout, &tab, &eq_r, instances);
    st.mark("vw.eval_x");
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
    check_direct_with(wots_merkle_relation(), calls, words, instances)
}

fn check_direct_with(rel: &Relation, calls: &[Call], words: &[u64], instances: usize) -> Result<(), WiringError> {
    if words.len() != 2 * instances * WORDS_PER_STATE {
        return Err(WiringError::TableShape);
    }
    let columns = public_columns(calls, instances)?;
    let byte = |hi: usize, c: usize| state_byte(words, hi, c) as u8;
    let mut bad = false;
    let total = rel.for_each_perm(&columns, |info| {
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
            && (0..8 * info.expect_lanes as usize).any(|c| byte(instances + p, c) != e[c])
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
        calls.push(Call { data: vec![prefix(seed, &key.adrs(WOTS_ENC)), Seg::Digest(base, 16), Seg::Free(4)], expect: Some(hint.encoding.to_vec()) });
        let mut ends = Vec::with_capacity(V);
        for (i, &xi) in x.iter().enumerate() {
            let adrs = key.adrs(WOTS_HASH).with_chain(i as u32);
            let mut prev: Option<usize> = None;
            for from in xi as usize..CHAIN_LEN - 1 {
                let cur = match prev {
                    Some(c) => Seg::Digest(c, 16),
                    None => Seg::Free(16),
                };
                calls.push(Call { data: vec![prefix(seed, &adrs.with_hash(from as u32)), cur], expect: None });
                prev = Some(calls.len() - 1);
            }
            ends.push(prev);
        }
        let mut leaf_data = vec![prefix(seed, &key.adrs(WOTS_PK))];
        leaf_data.extend(ends.iter().map(|e| e.map_or(Seg::Free(16), |c| Seg::Digest(c, 16))));
        calls.push(Call { data: leaf_data, expect: None });
        let mut cur = calls.len() - 1;
        for z in 0..XMSS_HEIGHT {
            let e = hint.leaf as usize;
            let adrs = Adrs::new(0, pk.tree)
                .with_type(TREE)
                .with_tree_height(z as u32 + 1)
                .with_tree_index((e >> (z + 1)) as u32);
            let children = if (e >> z) & 1 == 0 { [Seg::Digest(cur, 16), Seg::Free(16)] } else { [Seg::Free(16), Seg::Digest(cur, 16)] };
            let mut data = vec![prefix(seed, &adrs)];
            data.extend(children);
            let expect = (z + 1 == XMSS_HEIGHT).then(|| pk.root.to_vec());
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

    /// `sigs` copies of the fixture's XMSS verification, digests renumbered.
    pub(super) fn many_xmss_calls(sigs: usize) -> Vec<Call> {
        let (one, _) = fixture();
        let mut calls = Vec::new();
        for _ in 0..sigs {
            let base = calls.len();
            calls.extend(one.iter().map(|c| Call {
                data: c.data.iter().map(|s| match s {
                    Seg::Digest(d, n) => Seg::Digest(d + base, *n),
                    s => s.clone(),
                }).collect(),
                expect: c.expect.clone(),
            }));
        }
        calls
    }

    /// `y_weight` is `sum_g gamma^g Y_g` over the formed `Y_g`, on the 32-signature layout.
    #[test]
    fn y_weight_is_the_gamma_sum_of_the_y_families() {
        let calls = many_xmss_calls(32);
        let instances = total_permutations(&calls).next_power_of_two();
        let s: Vec<BinExt> = (0..ROW_VARS + instances.trailing_zeros() as usize + 1).map(|i| BinExt::basis(3 * i + 2) + BinExt::ONE).collect();
        let tab = Tables::new(&s);
        let (layout, _) = analyze(wots_merkle_relation(), &calls, instances, None).unwrap();
        let gammas: Vec<BinExt> = (0..layout.families()).map(|g| BinExt::basis(g + 5) + BinExt::Y).collect();
        let mut want = vec![BinExt::ZERO; 1 << ROW_VARS];
        for (y, &g) in dense_y(&layout, &tab).iter().zip(&gammas) {
            want.iter_mut().zip(y).for_each(|(w, &v)| *w ^= g * v);
        }
        assert_eq!(y_weight(&layout, &tab, &gammas), want);
        assert!(layout.lane_families.iter().any(|f| f.lanes.len() > 1));
    }

    /// `eval_x` at `r` is the multilinear extension of `dense_x` at `r`, on the 32-signature layout.
    #[test]
    fn eval_x_is_dense_x_at_the_point() {
        let calls = many_xmss_calls(32);
        let instances = total_permutations(&calls).next_power_of_two();
        let n_hi = instances.trailing_zeros() as usize + 1;
        let s: Vec<BinExt> = (0..ROW_VARS + n_hi).map(|i| BinExt::basis(3 * i + 2) + BinExt::ONE).collect();
        let tab = Tables::new(&s);
        let (layout, _) = analyze(wots_merkle_relation(), &calls, instances, None).unwrap();
        let r: Vec<BinExt> = (0..n_hi).map(|i| BinExt::basis(2 * i + 7) + BinExt::Y).collect();
        let eq_r = eq_table(&r);
        let x = dense_x(&layout, &tab, instances);
        let g_count = layout.families();
        let want: Vec<BinExt> = (0..g_count).map(|g| (0..2 * instances).fold(BinExt::ZERO, |a, hi| a ^ (eq_r[hi] * x[hi * g_count + g]))).collect();
        assert_eq!(eval_x(&layout, &tab, &eq_r, instances), want);
        assert!(layout.templates.chain.iter().any(|&c| c));
    }

    /// The hi rounds of a plain dense sumcheck: `X` from `visit_x`, `U_g(hi) = <Y_g, T(hi, .)>`
    /// from the formed `Y_g` and the table's bits, both folded round by round.
    fn dense_hi_rounds(layout: &Layout, tab: &Tables, words: &[u64], instances: usize, t: &mut BinTranscript) -> (Vec<[BinExt; 2]>, Vec<BinExt>, Vec<BinExt>) {
        let g = layout.families();
        let mut x = dense_x(layout, tab, instances);
        let ys = dense_y(layout, tab);
        let by_lo: Vec<Vec<(usize, BinExt)>> =
            (0..1 << ROW_VARS).map(|lo| ys.iter().enumerate().filter(|(_, y)| y[lo] != BinExt::ZERO).map(|(f, y)| (f, y[lo])).collect()).collect();
        let mut u = vec![BinExt::ZERO; 2 * instances * g];
        for hi in 0..2 * instances {
            for (lo, ws) in by_lo.iter().enumerate() {
                if words[hi * WORDS_PER_STATE + lo / 64] >> (lo % 64) & 1 == 1 {
                    for &(f, y) in ws {
                        u[hi * g + f] ^= y;
                    }
                }
            }
        }
        let fold = |v: &[BinExt], r: BinExt| -> Vec<BinExt> {
            v.chunks_exact(2 * g).flat_map(|p| (0..g).map(move |f| p[f] ^ (r * (p[f] ^ p[g + f])))).collect()
        };
        let (mut rounds, mut rs) = (Vec::new(), Vec::new());
        while x.len() > g {
            let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
            for (xp, up) in x.chunks_exact(2 * g).zip(u.chunks_exact(2 * g)) {
                for f in 0..g {
                    c0 ^= xp[f] * up[f];
                    c2 ^= (xp[f] ^ xp[g + f]) * (up[f] ^ up[g + f]);
                }
            }
            t.absorb_ext(b"wiring/hi-round", &[c0, c2]);
            let r = t.challenge_ext();
            rounds.push([c0, c2]);
            rs.push(r);
            x = fold(&x, r);
            u = fold(&u, r);
        }
        (rounds, rs, u)
    }

    /// The hi rounds formed from the table and folded from the stored level are the dense
    /// sumcheck's, round for round: on the 128-instance fixture (a tail of zero inputs and
    /// `Keccak-f(0)` outputs), on 16 signatures with chained permutations, with the rows past the
    /// permutations all distinct (no repeated tail), and on tables of 4 and 8 instances (fewer
    /// levels than the stored one).
    #[test]
    fn hi_rounds_are_the_dense_sumcheck() {
        let (one, trace1) = fixture();
        let sigs = 16;
        let many = many_xmss_calls(sigs);
        let many_trace: Vec<State> = (0..sigs).flat_map(|_| trace1.iter().copied()).collect();
        let small = vec![
            Call { data: vec![Seg::Const(vec![1; 40])], expect: None },
            Call { data: vec![Seg::Const(vec![2; 40]), Seg::Digest(0, 24)], expect: None },
            Call { data: vec![Seg::Const(vec![3; 8]), Seg::Digest(1, 32), Seg::Const(vec![4; 100])], expect: Some(vec![5; 32]) },
        ];
        let (small_states, _) = sponge_trace(&small[..2]);
        let small_states: Vec<State> = small_states.into_iter().chain([[7u64; 25]]).collect();
        let mut cases = vec![
            (one.clone(), table(&trace1, 128), 128),
            (many.clone(), table(&many_trace, total_permutations(&many).next_power_of_two()), total_permutations(&many).next_power_of_two()),
            (small.clone(), table(&small_states, 4), 4),
            (small, table(&small_states, 8), 8),
        ];
        // Distinct rows past the permutations, on both sides.
        let mut distinct = table(&trace1, 128);
        for (i, w) in distinct.iter_mut().enumerate() {
            if (i / WORDS_PER_STATE) % 128 >= trace1.len() {
                *w ^= (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            }
        }
        cases.push((one, distinct, 128));
        for (calls, words, instances) in cases {
            let rel = wots_merkle_relation();
            let mut t = BinTranscript::new(b"wiring-hi");
            let s = bind_statement(&mut t, rel, &calls, instances);
            let tab = Tables::new(&s);
            let (layout, _) = analyze(rel, &calls, instances, Some((&tab.nibble_lut, &tab.eq_hi))).unwrap();
            let mut tw = t.clone();
            let want = dense_hi_rounds(&layout, &tab, &words, instances, &mut t);
            let (rounds, r, evals, tr) = hi::HiProver::new(&layout, &tab, &words, instances).rounds(&mut tw, &crate::stages::Stages::start());
            assert_eq!((rounds, r.clone(), evals), want, "instances {instances}");
            assert_eq!(tr, table_at_hi(&words, &eq_table(&r)), "instances {instances}");
        }
    }

    /// `transpose8` moves bit `i` of byte `k` to bit `k` of byte `i`, and `weighted_rows` over a
    /// range that is not a multiple of eight is the bit-by-bit sum.
    #[test]
    fn weighted_rows_is_the_bitwise_sum() {
        for (k, i) in (0..8).flat_map(|k| (0..8).map(move |i| (k, i))) {
            assert_eq!(transpose8(1 << (8 * k + i)), 1 << (8 * i + k));
        }
        let (_, trace) = fixture();
        let words = table(&trace, 128);
        let w = |hi: usize| BinExt::basis(hi % 300) + BinExt::Y * BinExt::basis(hi % 7);
        let rows = 3..203;
        let mut want = vec![BinExt::ZERO; 1 << ROW_VARS];
        for hi in rows.clone() {
            for (lo, x) in want.iter_mut().enumerate() {
                if words[hi * WORDS_PER_STATE + lo / 64] >> (lo % 64) & 1 == 1 {
                    *x ^= w(hi);
                }
            }
        }
        assert_eq!(weighted_rows(&words, rows, &w), want);
    }

    #[test]
    fn nibble_tables_weigh_each_byte() {
        let s: Vec<BinExt> = (0..ROW_VARS + 8).map(|i| BinExt::basis(3 * i + 1) + BinExt::ONE).collect();
        let tab = Tables::new(&s);
        for c in 0..STATE_BYTES {
            for v in 0..256usize {
                let want = (0..8).filter(|q| v >> q & 1 == 1).fold(BinExt::ZERO, |a, q| a ^ tab.eq_lo[8 * c + q]);
                assert_eq!(nibble_at(&tab.nibble_lut, c, v as u8), want);
            }
        }
    }

    fn roundtrip(calls: &[Call], words: &[u64], instances: usize) -> Result<(), WiringError> {
        roundtrip_with(wots_merkle_relation(), calls, words, instances)
    }

    fn roundtrip_with(rel: &Relation, calls: &[Call], words: &[u64], instances: usize) -> Result<(), WiringError> {
        let mut tp = BinTranscript::new(b"wiring-test");
        let (proof, claim) = prove_with(rel, calls, words, instances, &mut tp)?;
        let mut tv = BinTranscript::new(b"wiring-test");
        let vclaim = verify_with(rel, calls, instances, &proof, &mut tv)?;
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

    /// A Lean-emitted mutant of the pinned descriptor (`wotsMerkleWiringMutants`), loaded by pin.
    fn mutant(bytes: &[u8], pin_hex: &str) -> Result<Relation, WiringError> {
        let pin = core::array::from_fn(|i| u8::from_str_radix(&pin_hex[2 * i..2 * i + 2], 16).unwrap());
        Relation::from_descriptor(&PiopDescriptor::from_canonical_dcbor(bytes, &pin).expect("mutant loads by pin"))
    }

    const NO_DIGEST_COPY: &[u8] = include_bytes!("../tests/descriptors/wots_merkle_wiring_no_digest_copy.dsig.cbor");
    const NO_DIGEST_COPY_PIN: &str = "ba03f91f552eba0b3392cdb205335b3e5618428df3935253036148399fe7e553";
    const NO_SPONGE_COPY: &[u8] = include_bytes!("../tests/descriptors/wots_merkle_wiring_no_sponge_copy.dsig.cbor");
    const NO_SPONGE_COPY_PIN: &str = "f8322d241072eaae3f080f2d204d1013c286244f3dca6e04eba3812fbd139a09";
    const NO_ROOT_BIT: &[u8] = include_bytes!("../tests/descriptors/wots_merkle_wiring_no_root_bit.dsig.cbor");
    const NO_ROOT_BIT_PIN: &str = "734fffaa92a05056199d17adabe27bf3aa243ca6838aaa9ed555b3d6cf8f2015";
    const NO_SPONGE_XOR: &[u8] = include_bytes!("../tests/descriptors/wots_merkle_wiring_no_sponge_xor.dsig.cbor");
    const NO_SPONGE_XOR_PIN: &str = "42f595045e3ca6062ef73a9366d8ce2a3d75e71928d2c67d6e8a46abd05d4495";
    const NO_BLOCK_BOOL: &[u8] = include_bytes!("../tests/descriptors/wots_merkle_wiring_no_block_bool.dsig.cbor");
    const NO_BLOCK_BOOL_PIN: &str = "4eb457ae9a6eee9a2e9bc0625aac986e4a1f64750aee068aabdb801b8be185ad";

    #[test]
    fn a_forged_digest_copy_needs_the_digest_copy_bus() {
        let (calls, mut trace) = fixture();
        let columns = public_columns(&calls, 128).unwrap();
        // The first chain step that copies a digest (permutations 0 and 1 are the message and
        // encoding hashes): change one bit of its copied lane and recompute its permutation.
        let copied = |p: usize, c: usize| columns.byte(0, p, c).flags >> KIN_COPY & 1 == 1;
        let p = (2..columns.perms).find(|&p| (0..STATE_BYTES).any(|c| copied(p, c))).unwrap();
        let c = (0..STATE_BYTES).position(|c| copied(p, c)).unwrap();
        trace[p][c / 8] ^= 1 << (8 * (c % 8));
        let words = table(&trace, 128);
        assert!(check_direct(&calls, &words, 128).is_err());
        assert!(roundtrip(&calls, &words, 128).is_err());
        let weak = mutant(NO_DIGEST_COPY, NO_DIGEST_COPY_PIN).unwrap();
        check_direct_with(&weak, &calls, &words, 128).unwrap();
        roundtrip_with(&weak, &calls, &words, 128).unwrap();
    }

    #[test]
    fn a_forged_root_needs_the_root_bit_gate() {
        let (mut calls, trace) = fixture();
        let words = table(&trace, 128);
        let last = calls.last_mut().unwrap();
        last.expect.as_mut().unwrap()[0] ^= 1;
        assert!(check_direct(&calls, &words, 128).is_err());
        assert!(roundtrip(&calls, &words, 128).is_err());
        let weak = mutant(NO_ROOT_BIT, NO_ROOT_BIT_PIN).unwrap();
        check_direct_with(&weak, &calls, &words, 128).unwrap();
        roundtrip_with(&weak, &calls, &words, 128).unwrap();
    }

    /// A continuation block that another continuation block follows, overwritten: its own
    /// input no longer continues the sponge, and the next block's input, left honest, no longer
    /// continues it either.
    fn forged_continuation() -> (Vec<Call>, Vec<u64>) {
        let (calls, mut trace) = fixture();
        let columns = public_columns(&calls, 128).unwrap();
        let sponge = |p: usize| columns.byte(0, p, 0).flags >> KIN_SPONGE & 1 == 1;
        let p = (0..columns.perms - 1).find(|&p| sponge(p) && sponge(p + 1)).unwrap();
        trace[p] = [0x5a5a_5a5a_5a5a_5a5a; 25];
        let words = table(&trace, 128);
        (calls, words)
    }

    #[test]
    fn a_dropped_sponge_xor_gate_frees_continuation_blocks() {
        let (calls, words) = forged_continuation();
        assert!(check_direct(&calls, &words, 128).is_err());
        assert!(roundtrip(&calls, &words, 128).is_err());
        let weak = mutant(NO_SPONGE_XOR, NO_SPONGE_XOR_PIN).unwrap();
        check_direct_with(&weak, &calls, &words, 128).unwrap();
        roundtrip_with(&weak, &calls, &words, 128).unwrap();
    }

    #[test]
    fn a_dropped_sponge_copy_bus_unlinks_continuation_blocks() {
        // Without `sponge_copy` nothing binds `prev`, so the eliminated continuation rows lose
        // their link to the previous output and become free.
        let (calls, words) = forged_continuation();
        assert!(check_direct(&calls, &words, 128).is_err());
        let weak = mutant(NO_SPONGE_COPY, NO_SPONGE_COPY_PIN).unwrap();
        check_direct_with(&weak, &calls, &words, 128).unwrap();
        roundtrip_with(&weak, &calls, &words, 128).unwrap();
    }

    #[test]
    fn descriptor_shapes_the_layout_cannot_prove_are_refused() {
        // Without a booleanity gate the row enumeration over {0, 1} would not be the relation.
        assert!(matches!(mutant(NO_BLOCK_BOOL, NO_BLOCK_BOOL_PIN), Err(WiringError::Descriptor(_))));
        // The pinned relation loads.
        Relation::from_descriptor(wots_merkle_descriptor()).unwrap();
    }

    /// The descriptor's own gates and buses, evaluated over `Fp` on every row of the assignment
    /// the encoding, the honest table and the honest auxiliaries define.
    /// The statement and the equations the derivation hands the sumcheck meet the model of
    /// `lean/Dsig/Emit/WotsMerkleWiringStmt.lean`: `DigestCover`, `SpongeCover` and, per
    /// permutation, every clause of `PermInfoOf`. These are the hypotheses of `wiringStmt_sound`
    /// other than `PermInfoHolds`, which is what the sumcheck and `check_direct` decide.
    #[test]
    fn derived_equations_meet_the_lean_statement_model() {
        use std::collections::HashSet;
        let calls = many_xmss_calls(3);
        let instances = total_permutations(&calls).next_power_of_two();
        let columns = public_columns(&calls, instances).unwrap();
        let perms = columns.perms;
        let byte = |side: usize, p: usize, c: usize| columns.byte(side, p, c);
        let flag = |b: relation::PubByte, f: u8| (b.flags >> f) & 1 == 1;
        // DigestCover: copy bytes name `(link, link_byte)`, in range, digest-active, distinct, onto.
        let mut named = HashSet::new();
        for p in 0..perms {
            for c in 0..STATE_BYTES {
                let b = byte(0, p, c);
                if flag(b, KIN_COPY) {
                    let (q, d) = (b.link as usize, b.link_byte as usize);
                    assert!(q < perms && d < STATE_BYTES);
                    assert!(flag(byte(1, q, d), KOUT_DIGEST));
                    assert!(named.insert((q, d)), "DigestPtrInj");
                }
            }
        }
        let digests = (0..perms).flat_map(|q| (0..STATE_BYTES).map(move |d| (q, d))).filter(|&(q, d)| flag(byte(1, q, d), KOUT_DIGEST)).count();
        assert_eq!(named.len(), digests, "DigestPtrOnto");
        assert!(digests > 0);
        // SpongeCover: next bytes name `(link, c)`, in range, continuation-active, distinct, onto.
        let mut sponge_src = HashMap::new();
        for p in 0..perms {
            for c in 0..STATE_BYTES {
                let b = byte(1, p, c);
                if flag(b, KOUT_NEXT) {
                    let t = b.link as usize;
                    assert!(t < perms && flag(byte(0, t, c), KIN_SPONGE));
                    assert!(sponge_src.insert((t, c), p).is_none(), "SpongeCover injectivity");
                }
            }
        }
        let sponges = (0..perms).flat_map(|t| (0..STATE_BYTES).map(move |c| (t, c))).filter(|&(t, c)| flag(byte(0, t, c), KIN_SPONGE)).count();
        assert_eq!(sponge_src.len(), sponges, "SpongeCover onto");
        assert!(sponges > 0);
        // PermInfoOf, clause by clause.
        let (mut checked, mut chained, mut copying, mut expecting) = (0, 0, 0, 0);
        wots_merkle_relation()
            .for_each_perm(&columns, |info| {
                // Permutations arrive in order, each once: `infos p` for every `p < perms`.
                let p = info.perm as usize;
                assert_eq!(p, checked);
                let anchored = |c: usize| flag(byte(0, p, c), KIN_IS_CONST) || flag(byte(0, p, c), KIN_COPY);
                let chain_src = |(q, sc): (usize, usize), c: usize| p > 0 && q == p - 1 && sc == c;
                let srcs = |c: usize| {
                    let b = byte(0, p, c);
                    let mut v = Vec::new();
                    if flag(b, KIN_COPY) {
                        v.push((b.link as usize, b.link_byte as usize));
                    }
                    if flag(b, KIN_SPONGE) {
                        v.push((sponge_src[&(p, c)], c));
                    }
                    v
                };
                let copies: Vec<(usize, usize, usize)> = info.copies.iter().map(|&(dl, q, l)| (dl as usize, q as usize, l as usize)).collect();
                for c in 0..STATE_BYTES {
                    let b = byte(0, p, c);
                    assert!(!(flag(b, KIN_IS_CONST) && flag(b, KIN_COPY)));
                    assert_eq!((info.masks[c / 8] >> (c % 8)) & 1 == 1, anchored(c));
                    if !anchored(c) {
                        continue;
                    }
                    assert_eq!(info.consts[c], if flag(b, KIN_IS_CONST) { b.bits } else { 0 });
                    let s = srcs(c);
                    assert_eq!(info.chain, s.iter().filter(|&&q| chain_src(q, c)).count() % 2 == 1);
                    match s.iter().copied().filter(|&q| !chain_src(q, c)).collect::<Vec<_>>().as_slice() {
                        [] => assert!(copies.iter().all(|e| e.0 != c / 8)),
                        &[(q, sc)] => assert!(sc < DIGEST_BYTES && sc % 8 == c % 8 && copies.contains(&(c / 8, q, sc / 8))),
                        _ => panic!("two copies into one byte"),
                    }
                }
                if (0..STATE_BYTES).all(|c| !anchored(c)) {
                    assert!(!info.chain);
                }
                let lanes: HashSet<usize> = copies.iter().map(|e| e.0).collect();
                assert_eq!(lanes.len(), copies.len());
                for &(dl, q, l) in &copies {
                    assert!(dl < LANES);
                    for k in 0..8 {
                        let c = 8 * dl + k;
                        assert!(anchored(c));
                        assert_eq!(srcs(c).into_iter().filter(|&x| !chain_src(x, c)).collect::<Vec<_>>(), vec![(q, 8 * l + k)]);
                    }
                }
                let root = |c: usize| flag(byte(1, p, c), KOUT_IS_ROOT);
                assert!((0..STATE_BYTES).all(|c| !root(c) || c < DIGEST_BYTES));
                match &info.expect {
                    None => assert!((0..STATE_BYTES).all(|c| !root(c))),
                    Some(e) => {
                        let n = 8 * info.expect_lanes as usize;
                        assert!(n <= DIGEST_BYTES && (0..DIGEST_BYTES).all(|c| root(c) == (c < n)));
                        assert!((0..n).all(|c| e[c] == byte(1, p, c).bits));
                    }
                }
                checked += 1;
                chained += usize::from(info.chain);
                copying += usize::from(!info.copies.is_empty());
                expecting += usize::from(info.expect.is_some());
            })
            .unwrap();
        assert_eq!(checked, perms);
        assert!(chained > 0 && copying > 0 && expecting > 0, "{chained} {copying} {expecting}");
    }

    /// A statement from per-permutation runs (no bit-column bytes).
    fn runs_statement(perms: usize, kin: &[Vec<Run>], kout: &[Vec<Run>]) -> WiringPub {
        let runs = |side: &[Vec<Run>]| {
            let mut out = Runs::default();
            out.first.push(0);
            for p in 0..perms {
                out.runs.extend(side.get(p).into_iter().flatten().copied());
                out.first.push(out.runs.len() as u32);
            }
            out
        };
        WiringPub { perms, kin: runs(kin), kout: runs(kout), bits: Vec::new() }
    }

    fn run(start: u8, len: u8, flags: u8, link: u32) -> Run {
        Run { start, len, flags, link_byte: 0, link, bits: NO_BITS }
    }

    /// Two input lanes
    /// naming the one copied output lane fail the pointer cover (`DigestPtrInj`); one lane
    /// passes. Likewise two `next` states naming one continuation.
    #[test]
    fn duplicate_pointers_are_matching_errors() {
        let rel = wots_merkle_relation();
        let copy = 1 << KIN_COPY;
        let digest = vec![vec![run(0, 8, 1 << KOUT_DIGEST, 0)]];
        let one = runs_statement(1, &[vec![run(0, 8, copy, 0)]], &digest);
        assert!(rel.for_each_perm(&one, |_| ()).is_ok());
        let two = runs_statement(1, &[vec![run(0, 8, copy, 0), run(8, 8, copy, 0)]], &digest);
        assert!(matches!(rel.for_each_perm(&two, |_| ()), Err(WiringError::Matching("two pops with one key"))));

        let sponge = vec![Vec::new(), Vec::new(), vec![run(0, 8, 1 << KIN_SPONGE, 0)]];
        let next = |p: u32| run(0, 8, 1 << KOUT_NEXT, p);
        let once = runs_statement(3, &sponge, &[Vec::new(), vec![next(2)]]);
        assert!(rel.for_each_perm(&once, |_| ()).is_ok());
        let twice = runs_statement(3, &sponge, &[vec![next(2)], vec![next(2)]]);
        assert!(matches!(rel.for_each_perm(&twice, |_| ()), Err(WiringError::Matching("two pushes with one key"))));
    }

    /// `PermInfoOf` classifies sources, not permutations: a continuation from an older
    /// permutation is a lane copy, and two previous-permutation sources of one byte cancel (the
    /// chain bit is their parity).
    #[test]
    fn sources_are_classified_by_pointer_and_parity() {
        let rel = wots_merkle_relation();
        let infos = |w: &WiringPub| {
            let mut v = Vec::new();
            rel.for_each_perm(w, |i| v.push(i.clone())).unwrap();
            v
        };
        // Input lane 1 of permutation 2 continues permutation 0's output: a copy of lane 1 of
        // permutation 0, read through the `next` pointer (the input run's unused `link` is 1).
        let older = runs_statement(
            3,
            &[Vec::new(), Vec::new(), vec![run(8, 8, 1 << KIN_IS_CONST | 1 << KIN_SPONGE, 1)]],
            &[vec![run(8, 8, 1 << KOUT_NEXT, 2)]],
        );
        let i = &infos(&older)[2];
        assert!(!i.chain);
        assert_eq!(i.copies, vec![(1, 0, 1)]);
        assert_eq!(i.masks[1], 0xFF);
        // Input lane 0 of permutation 1 copies and continues permutation 0's lane 0.
        let both = run(0, 8, 1 << KIN_COPY | 1 << KIN_SPONGE, 0);
        let twice = runs_statement(2, &[Vec::new(), vec![both]], &[vec![run(0, 8, 1 << KOUT_DIGEST | 1 << KOUT_NEXT, 1)]]);
        let i = &infos(&twice)[1];
        assert!(!i.chain);
        assert!(i.copies.is_empty());
        assert_eq!(i.masks[0], 0xFF);
        // One previous-permutation source: the chain bit.
        let once = runs_statement(2, &[Vec::new(), vec![run(0, 8, 1 << KIN_COPY, 0)]], &[vec![run(0, 8, 1 << KOUT_DIGEST, 0)]]);
        assert!(infos(&once)[1].chain);
        // Two sources that do not cancel: lane 1 of permutation 2 copies permutation 1's lane 1
        // (the chain bit) and continues permutation 0 (a lane copy).
        let mut mixed = run(8, 8, 1 << KIN_COPY | 1 << KIN_SPONGE, 1);
        mixed.link_byte = 8;
        let mixed = runs_statement(
            3,
            &[Vec::new(), Vec::new(), vec![mixed]],
            &[vec![run(8, 8, 1 << KOUT_NEXT, 2)], vec![run(8, 8, 1 << KOUT_DIGEST, 0)]],
        );
        let i = &infos(&mixed)[2];
        assert!(i.chain);
        assert_eq!(i.copies, vec![(1, 0, 1)]);
        assert_eq!(i.masks[1], 0xFF);
    }

    /// The Keccak input states of `calls` (constant and digest segments only) and their digests.
    fn sponge_trace(calls: &[Call]) -> (Vec<State>, Vec<[u8; DIGEST_BYTES]>) {
        let mut states = Vec::new();
        let mut digests: Vec<[u8; DIGEST_BYTES]> = Vec::new();
        for call in calls {
            let mut msg = Vec::new();
            for seg in &call.data {
                match seg {
                    Seg::Const(b) => msg.extend_from_slice(b),
                    Seg::Digest(c, n) => msg.extend_from_slice(&digests[*c][..*n]),
                    Seg::Free(_) => panic!("free bytes have no value"),
                }
            }
            let padded = (msg.len() / RATE + 1) * RATE;
            let pad_at = msg.len();
            msg.resize(padded, 0);
            msg[pad_at] ^= 0x01;
            msg[padded - 1] ^= 0x80;
            let mut st: State = [0; 25];
            for block in msg.chunks_exact(RATE) {
                for (i, b) in block.iter().enumerate() {
                    st[i / 8] ^= u64::from(*b) << (8 * (i % 8));
                }
                states.push(st);
                keccak_f(&mut st);
            }
            let bytes: Vec<u8> = st.iter().flat_map(|w| w.to_le_bytes()).collect();
            digests.push(bytes[..DIGEST_BYTES].try_into().expect("32 bytes"));
        }
        (states, digests)
    }

    /// A call whose message starts with the previous call's digest copies permutation `p - 1`
    /// on bytes `0..16` only: the derivation writes those as lane copies, and the statement
    /// proves and verifies; a forged copied byte is rejected.
    #[test]
    fn a_message_starting_with_the_previous_digest_proves() {
        let mut calls = vec![
            Call { data: vec![Seg::Const(b"abc".to_vec())], expect: None },
            Call { data: vec![Seg::Digest(0, 16), Seg::Const(vec![7; 20])], expect: None },
            Call { data: vec![Seg::Digest(1, 16), Seg::Const(vec![9; 150])], expect: None },
        ];
        let (states, digests) = sponge_trace(&calls);
        calls[2].expect = Some(digests[2][..16].to_vec());
        let instances = total_permutations(&calls).next_power_of_two();
        let words = table(&states, instances);
        check_direct(&calls, &words, instances).unwrap();
        roundtrip(&calls, &words, instances).unwrap();
        // Permutation 1's input byte 3 is a copied digest byte: flip one of its bits.
        let mut forged = states.clone();
        forged[1][0] ^= 1 << 24;
        let words = table(&forged, instances);
        assert!(check_direct(&calls, &words, instances).is_err());
        assert!(roundtrip(&calls, &words, instances).is_err());
    }

    /// Copies of three and four lanes and expected digests of three and four lanes (qAx's
    /// 24-byte values and roots and its 32-byte message digest): the statement proves; a changed
    /// bit in a copy's third lane, or an expected byte changed in the fourth lane, is rejected.
    #[test]
    fn three_and_four_lane_digests_prove() {
        let mut calls = vec![
            Call { data: vec![Seg::Const(vec![1; 40])], expect: None },
            Call { data: vec![Seg::Const(vec![2; 40]), Seg::Digest(0, 24)], expect: None },
            Call { data: vec![Seg::Const(vec![3; 8]), Seg::Digest(1, 32), Seg::Const(vec![4; 100])], expect: None },
        ];
        let (states, digests) = sponge_trace(&calls);
        calls[1].expect = Some(digests[1][..24].to_vec());
        calls[2].expect = Some(digests[2].to_vec());
        let instances = total_permutations(&calls).next_power_of_two();
        assert_eq!(instances, 4);
        let words = table(&states, instances);
        check_direct(&calls, &words, instances).unwrap();
        roundtrip(&calls, &words, instances).unwrap();
        // Byte 56 of permutation 1's input is byte 16 of call 0's copied digest (lane 7, from lane 2).
        let mut changed = states.clone();
        changed[1][7] ^= 1;
        let words = table(&changed, instances);
        assert!(check_direct(&calls, &words, instances).is_err());
        assert!(roundtrip(&calls, &words, instances).is_err());
        let words = table(&states, instances);
        calls[2].expect.as_mut().unwrap()[28] ^= 1;
        assert!(check_direct(&calls, &words, instances).is_err());
        assert!(roundtrip(&calls, &words, instances).is_err());
        // Widths that are not whole lanes are refused.
        calls[2].expect.as_mut().unwrap().truncate(20);
        assert_eq!(check_direct(&calls, &words, instances), Err(WiringError::DigestWidth { call: 2 }));
    }

    #[test]
    fn honest_assignment_satisfies_every_descriptor_gate_and_bus() {
        use dsig_field::Fp;
        use dsig_piop::ir::ColumnKind;
        let (calls, trace) = fixture();
        let instances = 128;
        let words = table(&trace, instances);
        let d = wots_merkle_descriptor();
        let rows = instances * 2048;
        let tbit = |hi: usize, r: usize| (words[hi * WORDS_PER_STATE + r / 64] >> (r % 64)) & 1;
        let side_of = |name: &str| usize::from(name == "kout");
        let pw = public_witness(&calls, instances).unwrap();
        let public = |side: usize, col: &str, r: usize| pw.get(["kin", "kout"][side], col).unwrap()[r].value();
        // Honest auxiliaries: `prev` is the previous output on continuation rows, `block` the
        // constant, the copied digest bit, or what makes the row's input bit come out.
        let prev = |r: usize| if public(0, "sponge", r) == 1 { tbit(instances + r / 2048 - 1, r % 2048) } else { 0 };
        let block = |r: usize| {
            if public(0, "is_const", r) == 1 {
                public(0, "const", r)
            } else if public(0, "copy", r) == 1 {
                tbit(instances + public(0, "copy_src", r) as usize, public(0, "copy_slot", r) as usize)
            } else {
                tbit(r / 2048, r % 2048) ^ prev(r)
            }
        };
        let value = |side: usize, col: usize, r: usize| -> Fp {
            let (_, t) = d.table(["kin", "kout"][side]).unwrap();
            let column = &t.columns()[col];
            Fp::new(match (column.kind(), side, column.name()) {
                (ColumnKind::Committed, 0, "bit") => tbit(r / 2048, r % 2048),
                (ColumnKind::Committed, 1, "bit") => tbit(instances + r / 2048, r % 2048),
                (ColumnKind::Committed, 0, "block") => block(r),
                (ColumnKind::Committed, 0, "prev") => prev(r),
                (ColumnKind::Public, _, name) => public(side, name, r),
                other => panic!("column {other:?}"),
            })
        };
        for t in d.tables() {
            assert_eq!(t.rows(), rows);
        }
        for g in d.poly_gates() {
            let side = side_of(d.tables()[g.table()].name());
            for r in 0..rows {
                assert_eq!(g.expr().eval(|c| value(side, c, r)), Fp::ZERO, "gate {} row {r}", g.name());
            }
        }
        for b in d.buses() {
            let mut counts: HashMap<Vec<Fp>, i64> = HashMap::new();
            for term in b.terms() {
                let side = side_of(d.tables()[term.table()].name());
                for r in 0..rows {
                    let m = term.numerator().eval(|c| value(side, c, r));
                    if m == Fp::ZERO {
                        continue;
                    }
                    let tuple: Vec<Fp> = term.tuple().iter().map(|e| e.eval(|c| value(side, c, r))).collect();
                    *counts.entry(tuple).or_default() += if m == Fp::ONE { 1 } else { assert_eq!(m, Fp::ZERO - Fp::ONE); -1 };
                }
            }
            assert!(counts.values().all(|&n| n == 0), "bus {}", b.name());
            assert!(!counts.is_empty(), "bus {} is exercised", b.name());
        }
    }

    /// Wall time of the wiring prover and verifier on `sigs` XMSS verifications (release:
    /// `cargo test --release -p dsig-agg --lib wiring::tests::timing -- --ignored --nocapture`).
    #[test]
    #[ignore]
    fn timing() {
        let (_, trace1) = fixture();
        for sigs in [1usize, 32] {
            let calls = many_xmss_calls(sigs);
            let trace: Vec<State> = (0..sigs).flat_map(|_| trace1.iter().copied()).collect();
            let instances = total_permutations(&calls).next_power_of_two();
            let words = table(&trace, instances);
            let reps = 5;
            let mut tp_best = f64::MAX;
            let mut tv_best = f64::MAX;
            for _ in 0..reps {
                let mut tp = BinTranscript::new(b"wiring-timing");
                let t0 = std::time::Instant::now();
                let (proof, _) = prove(&calls, &words, instances, &mut tp).unwrap();
                tp_best = tp_best.min(t0.elapsed().as_secs_f64());
                let mut tv = BinTranscript::new(b"wiring-timing");
                let t1 = std::time::Instant::now();
                verify(&calls, instances, &proof, &mut tv).unwrap();
                tv_best = tv_best.min(t1.elapsed().as_secs_f64());
            }
            println!("wiring sigs={sigs} instances={instances}: prove {:.2} ms, verify {:.3} ms (best of {reps})", 1e3 * tp_best, 1e3 * tv_best);
        }
    }

    #[test]
    fn swapped_chain_steps_are_rejected() {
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
