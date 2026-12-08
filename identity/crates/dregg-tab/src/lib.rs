// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Dependency-free zero-alloc `#![no_std]` post-quantum `Tab` / `PayWord` core: the one tick and
//! voucher wire format, hash chain, streaming verifier, and payers used by every party.
//!
//! Each inference matrix / token tick reveals one `32 B` single-block `Keccak-256` (`Keccak-f[1600]`,
//! `24` rounds, `rate = 136`, legacy pad `0x01 .. 0x80`, byte-identical to Solana's native
//! `sol_keccak256` syscall) hash-chain preimage:
//!
//! ```text
//! H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x)          (104 B, one block)
//! pay_root = H^{max_ticks}(pay_seed)
//! tick_k   = H^{max_ticks - k}(pay_seed)    (1 <= k <= max_ticks)
//! ```
//!
//! The same bytes are produced and checked by:
//! - the credential-layer allowance payer and payee verifier (`qsag-cred`),
//! - the inference client and node sessions and the `DRGTAB01` escrow state machine
//!   (`dreggference-wire`, which re-exports this crate as `tab_voucher`),
//! - the C++ GPU worker's `tab_tick_verifier` (`dark-pouw/stream-reinspire.cpp`), and
//! - the on-chain `CLAIM_PQ_TAB_TICKS` instruction, which walks the chain with `sol_keccak256` at
//!   `85 + 52 = 137 CU` per step (a `delta = 4096` checkpoint is `~0.6M CU`); a software
//!   permutation in SBPF bytecode would cost tens of times more per step.
//!
//! `chain_id` is whatever 32-byte domain the settlement layer commits to for one allowance (the
//! escrow-derived `tab_chain_id`, or the credential layer's `payword_domain`); the hash chain does
//! not include `allowance_id`, which travels in the frame as routing metadata bound through
//! `chain_id`.
//!
//! Verification of tick `k` from previously verified `(highest_tick, highest_preimage)` executes
//! `delta = k - highest_tick` single-block permutations (zero per-tick elliptic-curve or PQ
//! signatures) and enforces a DoS cap `delta <= max_step_ticks` strictly before hashing.

#![no_std]

#[cfg(feature = "alloc")]
extern crate alloc;

use core::fmt;
use core::sync::atomic::{compiler_fence, Ordering};

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

pub mod merkle;
pub mod vault;

/// 32-byte canonical digest / identifier.
pub type Digest32 = [u8; 32];
/// 32-byte unique `Tab` / escrow identifier.
pub type TabId = Digest32;
/// 32-byte unique `Allowance` identifier.
pub type AllowanceId = Digest32;

/// Fixed 8-byte domain tag prefixed to every single-block `Keccak-256` PayWord step.
pub const TAB_PAYWORD_TAG: [u8; 8] = *b"DTABPW01";

/// Canonical 8-byte wire magic for serialized [`TabTickFrame`] messages.
pub const TAB_TICK_WIRE_MAGIC: [u8; 8] = *b"DTIK0001";

/// Canonical 8-byte wire magic for serialized [`TabTickVoucher`] settlement claims.
pub const TAB_VOUCHER_WIRE_MAGIC: [u8; 8] = *b"DVCH0001";

/// Exact canonical byte length of one encoded [`TabTickFrame`] (`8 + 32 + 32 + 4 + 32 = 108 B`).
pub const TAB_TICK_WIRE_BYTES: usize = 8 + 32 + 32 + 4 + 32;

/// Exact canonical byte length of one encoded [`TabTickVoucher`] (`8 + 32 + 32 + 4 + 32 = 108 B`).
pub const TAB_VOUCHER_WIRE_BYTES: usize = 8 + 32 + 32 + 4 + 32;

/// Default DoS cap on PayWord hashes spent verifying a single tick message.
pub const DEFAULT_MAX_STEP_TICKS: u32 = 4_096;

/// Upper bound on `max_ticks` of one inference allowance (`1 << 20`).
pub const MAX_ALLOWANCE_TICKS: u32 = 1 << 20;
/// Step cap for [`TabTickVoucher::verify_against_root_capped`] on a voucher whose terms the
/// sender chose (a delegation bundle, an RPC argument): `2^16` permutations, a few milliseconds,
/// where an uncapped check runs up to [`MAX_ALLOWANCE_TICKS`] of them from `108 B` of input.
pub const UNTRUSTED_ROOT_VERIFY_MAX_STEPS: u32 = 1 << 16;

/// Checkpoint stride inside [`CheckpointedTabPayer`] for amortized `O(1)` tick emission.
#[cfg(feature = "alloc")]
const PAYER_CHECKPOINT_STRIDE: u32 = 64;

/// Errors returned by [`TabTickFrame`], [`TabTickVoucher`], [`TabTickVerifier`], and payers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabVoucherError {
    /// Allowance configuration is invalid (`max_ticks == 0`, `> MAX_ALLOWANCE_TICKS`, `unit_price == 0`, or `max_step_ticks == 0`).
    InvalidConfig,
    /// `tick * unit_price` overflowed `u64`.
    BudgetOverflow,
    /// Wire frame has wrong byte length or magic prefix.
    MalformedWire,
    /// Frame `tab_id` does not match the verifier's bound `tab_id`.
    TabIdMismatch,
    /// Frame `allowance_id` does not match the verifier's bound `allowance_id`.
    AllowanceIdMismatch,
    /// Tick index is `0` or exceeds `max_ticks`.
    TickExceedsMax,
    /// Incoming tick is `<= highest_tick` (stale or replayed tick).
    StaleOrReplayTick,
    /// `tick - highest_tick` exceeds `max_step_ticks` (rejected before hashing).
    TickStepTooLarge,
    /// PayWord preimage does not hash to the expected root or previous verified preimage.
    InvalidPaywordPreimage,
    /// Verifier or payer is already closed / exhausted.
    AlreadyClosed,
    /// A Merkle-indexed tick outside the chain of the last verified one came without its path.
    MerklePathRequired,
}

impl fmt::Display for TabVoucherError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

#[inline(always)]
fn bytes32_to_u64x4(bytes: &[u8; 32]) -> [u64; 4] {
    [
        u64::from_le_bytes([
            bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
        ]),
        u64::from_le_bytes([
            bytes[8], bytes[9], bytes[10], bytes[11], bytes[12], bytes[13], bytes[14], bytes[15],
        ]),
        u64::from_le_bytes([
            bytes[16], bytes[17], bytes[18], bytes[19], bytes[20], bytes[21], bytes[22], bytes[23],
        ]),
        u64::from_le_bytes([
            bytes[24], bytes[25], bytes[26], bytes[27], bytes[28], bytes[29], bytes[30], bytes[31],
        ]),
    ]
}

#[inline(always)]
fn u64x4_to_bytes32(words: &[u64; 4]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut i = 0usize;
    while i < 4 {
        let le = words[i].to_le_bytes();
        out[8 * i] = le[0];
        out[8 * i + 1] = le[1];
        out[8 * i + 2] = le[2];
        out[8 * i + 3] = le[3];
        out[8 * i + 4] = le[4];
        out[8 * i + 5] = le[5];
        out[8 * i + 6] = le[6];
        out[8 * i + 7] = le[7];
        i += 1;
    }
    out
}

/// Constant-time 32-byte equality comparison (4-word `u64` XOR fold).
#[inline(always)]
pub fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let aw = bytes32_to_u64x4(a);
    let bw = bytes32_to_u64x4(b);
    ct_eq_u64x4(&aw, &bw)
}

#[inline(always)]
fn ct_eq_u64x4(a: &[u64; 4], b: &[u64; 4]) -> bool {
    ((a[0] ^ b[0]) | (a[1] ^ b[1]) | (a[2] ^ b[2]) | (a[3] ^ b[3])) == 0
}

#[inline(never)]
fn wipe_u64s(buf: &mut [u64]) {
    for w in buf.iter_mut() {
        // SAFETY: `w` is a valid, aligned, exclusively borrowed `u64`.
        unsafe { core::ptr::write_volatile(w, 0u64) };
    }
    compiler_fence(Ordering::SeqCst);
}

#[inline(never)]
fn wipe_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: `b` is a valid, aligned, exclusively borrowed `u8`.
        unsafe { core::ptr::write_volatile(b, 0u8) };
    }
    compiler_fence(Ordering::SeqCst);
}

/// The `24` `Keccak-f[1600]` round constants (FIPS 202 `iota`).
const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808A, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808B, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008A, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000A,
    0x0000_0000_8000_808B, 0x8000_0000_0000_008B, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800A, 0x8000_0000_8000_000A,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

/// Byte length of one PayWord hash input (`"DTABPW01" || tab_id || chain_id || x`).
pub const PAYWORD_INPUT_BYTES: usize = 8 + 32 + 32 + 32;

/// Keccak-256 rate in bytes.
const KECCAK256_RATE: usize = 136;

/// Full `24`-round `Keccak-f[1600]` permutation with straight-line `theta/rho/pi/chi` rounds.
#[inline(always)]
fn keccak_f1600(a: &mut [u64; 25]) {
    macro_rules! kround {
        ($rc:expr) => {{
            let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
            let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
            let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
            let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
            let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

            let d0 = c4 ^ c1.rotate_left(1);
            let d1 = c0 ^ c2.rotate_left(1);
            let d2 = c1 ^ c3.rotate_left(1);
            let d3 = c2 ^ c4.rotate_left(1);
            let d4 = c3 ^ c0.rotate_left(1);

            let b00 = a[0] ^ d0;
            let b01 = (a[6] ^ d1).rotate_left(44);
            let b02 = (a[12] ^ d2).rotate_left(43);
            let b03 = (a[18] ^ d3).rotate_left(21);
            let b04 = (a[24] ^ d4).rotate_left(14);
            let b05 = (a[3] ^ d3).rotate_left(28);
            let b06 = (a[9] ^ d4).rotate_left(20);
            let b07 = (a[10] ^ d0).rotate_left(3);
            let b08 = (a[16] ^ d1).rotate_left(45);
            let b09 = (a[22] ^ d2).rotate_left(61);
            let b10 = (a[1] ^ d1).rotate_left(1);
            let b11 = (a[7] ^ d2).rotate_left(6);
            let b12 = (a[13] ^ d3).rotate_left(25);
            let b13 = (a[19] ^ d4).rotate_left(8);
            let b14 = (a[20] ^ d0).rotate_left(18);
            let b15 = (a[4] ^ d4).rotate_left(27);
            let b16 = (a[5] ^ d0).rotate_left(36);
            let b17 = (a[11] ^ d1).rotate_left(10);
            let b18 = (a[17] ^ d2).rotate_left(15);
            let b19 = (a[23] ^ d3).rotate_left(56);
            let b20 = (a[2] ^ d2).rotate_left(62);
            let b21 = (a[8] ^ d3).rotate_left(55);
            let b22 = (a[14] ^ d4).rotate_left(39);
            let b23 = (a[15] ^ d0).rotate_left(41);
            let b24 = (a[21] ^ d1).rotate_left(2);

            a[0] = b00 ^ ((!b01) & b02) ^ $rc;
            a[1] = b01 ^ ((!b02) & b03);
            a[2] = b02 ^ ((!b03) & b04);
            a[3] = b03 ^ ((!b04) & b00);
            a[4] = b04 ^ ((!b00) & b01);

            a[5] = b05 ^ ((!b06) & b07);
            a[6] = b06 ^ ((!b07) & b08);
            a[7] = b07 ^ ((!b08) & b09);
            a[8] = b08 ^ ((!b09) & b05);
            a[9] = b09 ^ ((!b05) & b06);

            a[10] = b10 ^ ((!b11) & b12);
            a[11] = b11 ^ ((!b12) & b13);
            a[12] = b12 ^ ((!b13) & b14);
            a[13] = b13 ^ ((!b14) & b10);
            a[14] = b14 ^ ((!b10) & b11);

            a[15] = b15 ^ ((!b16) & b17);
            a[16] = b16 ^ ((!b17) & b18);
            a[17] = b17 ^ ((!b18) & b19);
            a[18] = b18 ^ ((!b19) & b15);
            a[19] = b19 ^ ((!b15) & b16);

            a[20] = b20 ^ ((!b21) & b22);
            a[21] = b21 ^ ((!b22) & b23);
            a[22] = b22 ^ ((!b23) & b24);
            a[23] = b23 ^ ((!b24) & b20);
            a[24] = b24 ^ ((!b20) & b21);
        }};
    }
    let mut r = 0usize;
    while r < 24 {
        kround!(KECCAK_RC[r]);
        r += 1;
    }
}

/// Single-block legacy `Keccak-256` (pad `0x01 .. 0x80`) of `data` with `data.len() < 136`:
/// byte-identical to Solana's `sol_keccak256` over the same contiguous bytes. Returns `None`
/// for inputs that do not fit one rate block.
pub fn keccak256_single_block(data: &[u8]) -> Option<Digest32> {
    if data.len() >= KECCAK256_RATE {
        return None;
    }
    let mut block = [0u8; KECCAK256_RATE];
    block[..data.len()].copy_from_slice(data);
    block[data.len()] ^= 0x01;
    block[KECCAK256_RATE - 1] ^= 0x80;
    let mut st = [0u64; 25];
    let mut i = 0usize;
    while i < KECCAK256_RATE / 8 {
        let mut w = [0u8; 8];
        w.copy_from_slice(&block[8 * i..8 * i + 8]);
        st[i] = u64::from_le_bytes(w);
        i += 1;
    }
    keccak_f1600(&mut st);
    Some(u64x4_to_bytes32(&[st[0], st[1], st[2], st[3]]))
}

/// Legacy `Keccak-256` of the concatenation of `parts`, of any length: equal to `sol_keccak256`
/// over the same slices.
pub fn keccak256_parts(parts: &[&[u8]]) -> Digest32 {
    fn absorb(st: &mut [u64; 25], block: &[u8; KECCAK256_RATE]) {
        let mut i = 0usize;
        while i < KECCAK256_RATE / 8 {
            let mut w = [0u8; 8];
            w.copy_from_slice(&block[8 * i..8 * i + 8]);
            st[i] ^= u64::from_le_bytes(w);
            i += 1;
        }
        keccak_f1600(st);
    }
    let mut st = [0u64; 25];
    let mut block = [0u8; KECCAK256_RATE];
    let mut fill = 0usize;
    for part in parts {
        for &byte in *part {
            block[fill] = byte;
            fill += 1;
            if fill == KECCAK256_RATE {
                absorb(&mut st, &block);
                fill = 0;
            }
        }
    }
    block[fill..].fill(0);
    block[fill] ^= 0x01;
    block[KECCAK256_RATE - 1] ^= 0x80;
    absorb(&mut st, &block);
    u64x4_to_bytes32(&[st[0], st[1], st[2], st[3]])
}

/// The contiguous `104 B` PayWord hash input `"DTABPW01" || tab_id || chain_id || value`, exactly
/// the bytes the on-chain claim passes to `sol_keccak256`.
#[inline]
pub fn payword_input(tab_id: &TabId, chain_id: &Digest32, value: &Digest32) -> [u8; PAYWORD_INPUT_BYTES] {
    let mut out = [0u8; PAYWORD_INPUT_BYTES];
    out[0..8].copy_from_slice(&TAB_PAYWORD_TAG);
    out[8..40].copy_from_slice(tab_id);
    out[40..72].copy_from_slice(chain_id);
    out[72..104].copy_from_slice(value);
    out
}

/// Fast public-input PayWord word iteration using pre-unpacked `[u64; 4]` domain words.
#[inline(always)]
fn payword_iterate_words_public(
    tab_w: &[u64; 4],
    chain_w: &[u64; 4],
    mut cur: [u64; 4],
    steps: u32,
) -> [u64; 4] {
    let tag_w = u64::from_le_bytes(TAB_PAYWORD_TAG);
    let mut s = 0u32;
    while s < steps {
        let mut st = [
            tag_w, tab_w[0], tab_w[1], tab_w[2], tab_w[3],
            chain_w[0], chain_w[1], chain_w[2], chain_w[3],
            cur[0], cur[1], cur[2], cur[3],
            0x01u64, 0, 0, 1u64 << 63,
            0, 0, 0, 0, 0, 0, 0, 0,
        ];
        keccak_f1600(&mut st);
        cur = [st[0], st[1], st[2], st[3]];
        s = s.wrapping_add(1);
    }
    cur
}

/// Fast public-input PayWord iteration (no secret material in `start`, avoids volatile stack spills).
#[inline]
fn payword_iterate_public(tab_id: &TabId, chain_id: &Digest32, start: Digest32, steps: u32) -> Digest32 {
    if steps == 0 {
        return start;
    }
    let tab_w = bytes32_to_u64x4(tab_id);
    let chain_w = bytes32_to_u64x4(chain_id);
    let out = payword_iterate_words_public(&tab_w, &chain_w, bytes32_to_u64x4(&start), steps);
    u64x4_to_bytes32(&out)
}

/// One single-block `Keccak-256` PayWord hash step domain-bound to `(tab_id, chain_id)`:
/// `H(x) = Keccak256("DTABPW01" || tab_id || chain_id || x)`, equal to
/// `keccak256_single_block(&payword_input(tab_id, chain_id, x))`.
#[inline]
pub fn payword_step(tab_id: &TabId, chain_id: &Digest32, value: &Digest32) -> Digest32 {
    payword_iterate(tab_id, chain_id, *value, 1)
}

/// Evaluate `H^{steps}(start)` for the `(tab_id, chain_id)`-bound `Keccak-256` PayWord chain.
///
/// Zero heap allocation; wipes intermediate Keccak state before returning.
pub fn payword_iterate(tab_id: &TabId, chain_id: &Digest32, start: Digest32, steps: u32) -> Digest32 {
    if steps == 0 {
        return start;
    }
    let tag_w = u64::from_le_bytes(TAB_PAYWORD_TAG);
    let tab_w = bytes32_to_u64x4(tab_id);
    let chain_w = bytes32_to_u64x4(chain_id);
    let mut cur = bytes32_to_u64x4(&start);
    let mut st = [0u64; 25];

    let mut s = 0u32;
    while s < steps {
        st[0] = tag_w;
        st[1] = tab_w[0];
        st[2] = tab_w[1];
        st[3] = tab_w[2];
        st[4] = tab_w[3];
        st[5] = chain_w[0];
        st[6] = chain_w[1];
        st[7] = chain_w[2];
        st[8] = chain_w[3];
        st[9] = cur[0];
        st[10] = cur[1];
        st[11] = cur[2];
        st[12] = cur[3];
        // Byte 104: Keccak-256 legacy pad 0x01; Byte 135: 0x80 rate pad.
        st[13] = 0x01u64;
        st[14] = 0;
        st[15] = 0;
        st[16] = 1u64 << 63;
        let mut idx = 17usize;
        while idx < 25 {
            st[idx] = 0;
            idx += 1;
        }
        keccak_f1600(&mut st);
        cur = [st[0], st[1], st[2], st[3]];
        s += 1;
    }

    let out = u64x4_to_bytes32(&cur);
    wipe_u64s(&mut st);
    wipe_u64s(&mut cur);
    out
}

fn encode_fixed_frame(
    magic: &[u8; 8],
    tab_id: &TabId,
    allowance_id: &AllowanceId,
    tick: u32,
    preimage: &Digest32,
) -> [u8; TAB_TICK_WIRE_BYTES] {
    let mut out = [0u8; TAB_TICK_WIRE_BYTES];
    out[0..8].copy_from_slice(magic);
    out[8..40].copy_from_slice(tab_id);
    out[40..72].copy_from_slice(allowance_id);
    out[72..76].copy_from_slice(&tick.to_le_bytes());
    out[76..108].copy_from_slice(preimage);
    out
}

fn decode_fixed_frame(
    magic: &[u8; 8],
    bytes: &[u8],
) -> Result<(TabId, AllowanceId, u32, Digest32), TabVoucherError> {
    if bytes.len() != TAB_TICK_WIRE_BYTES {
        return Err(TabVoucherError::MalformedWire);
    }
    if &bytes[0..8] != magic {
        return Err(TabVoucherError::MalformedWire);
    }
    let mut tab_id = [0u8; 32];
    tab_id.copy_from_slice(&bytes[8..40]);
    let mut allowance_id = [0u8; 32];
    allowance_id.copy_from_slice(&bytes[40..72]);
    let tick = u32::from_le_bytes([bytes[72], bytes[73], bytes[74], bytes[75]]);
    let mut preimage = [0u8; 32];
    preimage.copy_from_slice(&bytes[76..108]);
    Ok((tab_id, allowance_id, tick, preimage))
}

/// One streamed post-quantum PayWord micropayment tick (`108 B` canonical wire frame, `0` EC/PQ
/// signatures per call).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabTickFrame {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    /// Monotone tick number (`1..=max_ticks`).
    pub tick: u32,
    /// 32-byte PayWord preimage `H^{max_ticks - tick}(pay_seed)`.
    pub preimage: Digest32,
}

impl TabTickFrame {
    /// Zero-alloc canonical `108 B` encoding (`"DTIK0001" || tab_id || allowance_id || tick_le4 || preimage`).
    #[inline]
    pub fn to_wire_bytes(&self) -> [u8; TAB_TICK_WIRE_BYTES] {
        encode_fixed_frame(
            &TAB_TICK_WIRE_MAGIC,
            &self.tab_id,
            &self.allowance_id,
            self.tick,
            &self.preimage,
        )
    }

    /// Strict zero-alloc inverse of [`Self::to_wire_bytes`].
    #[inline]
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, TabVoucherError> {
        let (tab_id, allowance_id, tick, preimage) = decode_fixed_frame(&TAB_TICK_WIRE_MAGIC, bytes)?;
        Ok(Self {
            tab_id,
            allowance_id,
            tick,
            preimage,
        })
    }
}

/// Payee/worker settlement voucher carrying the highest verified PayWord tick (`108 B` canonical
/// wire frame).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabTickVoucher {
    pub tab_id: TabId,
    pub allowance_id: AllowanceId,
    pub tick: u32,
    pub preimage: Digest32,
}

impl TabTickVoucher {
    /// Zero-alloc canonical `108 B` encoding (`"DVCH0001" || tab_id || allowance_id || tick_le4 || preimage`).
    #[inline]
    pub fn to_wire_bytes(&self) -> [u8; TAB_VOUCHER_WIRE_BYTES] {
        encode_fixed_frame(
            &TAB_VOUCHER_WIRE_MAGIC,
            &self.tab_id,
            &self.allowance_id,
            self.tick,
            &self.preimage,
        )
    }

    /// Strict zero-alloc inverse of [`Self::to_wire_bytes`].
    #[inline]
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, TabVoucherError> {
        let (tab_id, allowance_id, tick, preimage) =
            decode_fixed_frame(&TAB_VOUCHER_WIRE_MAGIC, bytes)?;
        Ok(Self {
            tab_id,
            allowance_id,
            tick,
            preimage,
        })
    }

    /// [`Self::verify_against_root`] for a voucher from an untrusted sender: a voucher more than
    /// `max_steps` ticks from the root is refused with [`TabVoucherError::TickStepTooLarge`]
    /// before anything is hashed, so one call costs at most `max_steps` permutations. A verifier
    /// that must accept a longer chain keeps a checkpoint ([`TabTickVerifier`]) instead.
    pub fn verify_against_root_capped(
        &self,
        chain_id: &Digest32,
        pay_root: &Digest32,
        max_steps: u32,
    ) -> Result<(), TabVoucherError> {
        if self.tick > max_steps {
            return Err(TabVoucherError::TickStepTooLarge);
        }
        let reached = payword_iterate_public(&self.tab_id, chain_id, self.preimage, self.tick);
        if !ct_eq_32(&reached, pay_root) {
            return Err(TabVoucherError::InvalidPaywordPreimage);
        }
        Ok(())
    }

    /// Stateless escrow/settlement verification against `(chain_id, pay_root, max_ticks)`.
    /// Checks `H^{tick}(preimage) == pay_root` in constant time (`tick == 0` requires `preimage == pay_root`).
    /// Costs `tick` permutations, up to [`MAX_ALLOWANCE_TICKS`]: for a voucher whose sender is
    /// not trusted use [`Self::verify_against_root_capped`].
    pub fn verify_against_root(
        &self,
        chain_id: &Digest32,
        pay_root: &Digest32,
        max_ticks: u32,
    ) -> Result<(), TabVoucherError> {
        if max_ticks == 0 || max_ticks > MAX_ALLOWANCE_TICKS {
            return Err(TabVoucherError::InvalidConfig);
        }
        if self.tick > max_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        let reached = payword_iterate_public(&self.tab_id, chain_id, self.preimage, self.tick);
        if !ct_eq_32(&reached, pay_root) {
            return Err(TabVoucherError::InvalidPaywordPreimage);
        }
        Ok(())
    }
}

/// Zero-alloc `#![no_std]` worker/payee streaming PayWord verifier (one permutation per sequential tick).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabTickVerifier {
    tab_id: TabId,
    allowance_id: AllowanceId,
    chain_id: Digest32,
    pay_root: Digest32,
    tab_w: [u64; 4],
    allowance_w: [u64; 4],
    chain_w: [u64; 4],
    max_ticks: u32,
    unit_price: u64,
    max_step_ticks: u32,
    /// Tick this verifier started from (`0` unless built by [`Self::resume`]).
    base_tick: u32,
    highest_tick: u32,
    highest_preimage: Digest32,
    highest_preimage_w: [u64; 4],
    closed: bool,
}

impl TabTickVerifier {
    /// Construct a verifier pinned to `(tab_id, allowance_id, chain_id, pay_root, max_ticks, unit_price)`.
    pub fn new(
        tab_id: TabId,
        allowance_id: AllowanceId,
        chain_id: Digest32,
        pay_root: Digest32,
        max_ticks: u32,
        unit_price: u64,
        max_step_ticks: u32,
    ) -> Result<Self, TabVoucherError> {
        if max_ticks == 0
            || max_ticks > MAX_ALLOWANCE_TICKS
            || unit_price == 0
            || max_step_ticks == 0
        {
            return Err(TabVoucherError::InvalidConfig);
        }
        u64::from(max_ticks)
            .checked_mul(unit_price)
            .ok_or(TabVoucherError::BudgetOverflow)?;
        Ok(Self {
            tab_id,
            allowance_id,
            chain_id,
            pay_root,
            tab_w: bytes32_to_u64x4(&tab_id),
            allowance_w: bytes32_to_u64x4(&allowance_id),
            chain_w: bytes32_to_u64x4(&chain_id),
            max_ticks,
            unit_price,
            max_step_ticks,
            base_tick: 0,
            highest_tick: 0,
            highest_preimage: pay_root,
            highest_preimage_w: bytes32_to_u64x4(&pay_root),
            closed: false,
        })
    }

    /// Construct a verifier that continues a chain from an already settled checkpoint
    /// `(settled_tick, settled_preimage)`, as a payee does when it takes over a chain whose
    /// earlier ticks were paid to a predecessor. The checkpoint is trusted input: the caller
    /// reads it from the settlement layer, which verified it against `pay_root`.
    /// [`Self::accrued_payout`] counts only ticks verified past `settled_tick`.
    #[allow(clippy::too_many_arguments)]
    pub fn resume(
        tab_id: TabId,
        allowance_id: AllowanceId,
        chain_id: Digest32,
        pay_root: Digest32,
        max_ticks: u32,
        unit_price: u64,
        max_step_ticks: u32,
        settled_tick: u32,
        settled_preimage: Digest32,
    ) -> Result<Self, TabVoucherError> {
        let mut v = Self::new(
            tab_id,
            allowance_id,
            chain_id,
            pay_root,
            max_ticks,
            unit_price,
            max_step_ticks,
        )?;
        if settled_tick > max_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        if settled_tick == 0 && !ct_eq_32(&settled_preimage, &pay_root) {
            return Err(TabVoucherError::InvalidPaywordPreimage);
        }
        v.base_tick = settled_tick;
        v.highest_tick = settled_tick;
        v.highest_preimage = settled_preimage;
        v.highest_preimage_w = bytes32_to_u64x4(&settled_preimage);
        Ok(v)
    }

    #[inline]
    pub fn tab_id(&self) -> TabId {
        self.tab_id
    }

    #[inline]
    pub fn allowance_id(&self) -> AllowanceId {
        self.allowance_id
    }

    #[inline]
    pub fn chain_id(&self) -> Digest32 {
        self.chain_id
    }

    #[inline]
    pub fn pay_root(&self) -> Digest32 {
        self.pay_root
    }

    #[inline]
    pub fn max_ticks(&self) -> u32 {
        self.max_ticks
    }

    #[inline]
    pub fn unit_price(&self) -> u64 {
        self.unit_price
    }

    #[inline]
    pub fn highest_tick(&self) -> u32 {
        self.highest_tick
    }

    /// Tick this verifier started from (`0` unless built by [`Self::resume`]).
    #[inline]
    pub fn base_tick(&self) -> u32 {
        self.base_tick
    }

    #[inline]
    pub fn highest_preimage(&self) -> Digest32 {
        self.highest_preimage
    }

    #[inline]
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// Accrued payout owed to the worker (`(highest_tick - base_tick) * unit_price`).
    #[inline]
    pub fn accrued_payout(&self) -> Result<u64, TabVoucherError> {
        u64::from(self.highest_tick - self.base_tick)
            .checked_mul(self.unit_price)
            .ok_or(TabVoucherError::BudgetOverflow)
    }

    /// Verify one incoming [`TabTickFrame`] strictly enforcing the DoS work cap before any hashing.
    /// Returns the number of newly paid ticks (`delta >= 1`) on success.
    pub fn verify_tick(&mut self, tick: &TabTickFrame) -> Result<u32, TabVoucherError> {
        if self.closed {
            return Err(TabVoucherError::AlreadyClosed);
        }
        let tick_tab_w = bytes32_to_u64x4(&tick.tab_id);
        if !ct_eq_u64x4(&tick_tab_w, &self.tab_w) {
            return Err(TabVoucherError::TabIdMismatch);
        }
        let tick_aid_w = bytes32_to_u64x4(&tick.allowance_id);
        if !ct_eq_u64x4(&tick_aid_w, &self.allowance_w) {
            return Err(TabVoucherError::AllowanceIdMismatch);
        }
        if tick.tick == 0 || tick.tick > self.max_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        if tick.tick <= self.highest_tick {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let delta = tick.tick - self.highest_tick;
        if delta > self.max_step_ticks {
            return Err(TabVoucherError::TickStepTooLarge);
        }
        let pre_w = bytes32_to_u64x4(&tick.preimage);
        let reached_w = payword_iterate_words_public(&self.tab_w, &self.chain_w, pre_w, delta);
        if !ct_eq_u64x4(&reached_w, &self.highest_preimage_w) {
            return Err(TabVoucherError::InvalidPaywordPreimage);
        }
        self.highest_tick = tick.tick;
        self.highest_preimage = tick.preimage;
        self.highest_preimage_w = pre_w;
        Ok(delta)
    }

    /// Decode and verify a raw `108 B` [`TabTickFrame`] wire message in one zero-alloc call.
    #[inline]
    pub fn verify_wire_tick(&mut self, wire: &[u8]) -> Result<u32, TabVoucherError> {
        let frame = TabTickFrame::from_wire_bytes(wire)?;
        self.verify_tick(&frame)
    }

    /// Snapshot the highest verified [`TabTickVoucher`] for settlement.
    #[inline]
    pub fn current_voucher(&self) -> TabTickVoucher {
        TabTickVoucher {
            tab_id: self.tab_id,
            allowance_id: self.allowance_id,
            tick: self.highest_tick,
            preimage: self.highest_preimage,
        }
    }

    /// Close this verifier so no further ticks are accepted.
    #[inline]
    pub fn close(&mut self) {
        self.closed = true;
    }
}

/// Zero-alloc `#![no_std]` client-side PayWord emitter (volatile-zeroized on [`Drop`], non-`Clone`).
pub struct StackTabPayer {
    tab_id: TabId,
    allowance_id: AllowanceId,
    chain_id: Digest32,
    max_ticks: u32,
    pay_root: Digest32,
    pay_seed: Digest32,
    next_tick: u32,
}

impl Drop for StackTabPayer {
    fn drop(&mut self) {
        wipe_bytes(&mut self.pay_seed);
    }
}

impl fmt::Debug for StackTabPayer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("StackTabPayer")
            .field("tab_id", &self.tab_id)
            .field("allowance_id", &self.allowance_id)
            .field("max_ticks", &self.max_ticks)
            .field("next_tick", &self.next_tick)
            .field("pay_seed", &"[REDACTED]")
            .finish()
    }
}

impl StackTabPayer {
    /// Initialize a stack-only PayWord chain from a fresh secret `pay_seed`, returning `(payer, pay_root)`.
    pub fn new(
        tab_id: TabId,
        allowance_id: AllowanceId,
        chain_id: Digest32,
        max_ticks: u32,
        pay_seed: Digest32,
    ) -> Result<(Self, Digest32), TabVoucherError> {
        if max_ticks == 0 || max_ticks > MAX_ALLOWANCE_TICKS {
            return Err(TabVoucherError::InvalidConfig);
        }
        let pay_root = payword_iterate(&tab_id, &chain_id, pay_seed, max_ticks);
        Ok((
            Self {
                tab_id,
                allowance_id,
                chain_id,
                max_ticks,
                pay_root,
                pay_seed,
                next_tick: 1,
            },
            pay_root,
        ))
    }

    #[inline]
    pub fn pay_root(&self) -> Digest32 {
        self.pay_root
    }

    #[inline]
    pub fn ticks_emitted(&self) -> u32 {
        self.next_tick.saturating_sub(1)
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        self.max_ticks.saturating_sub(self.ticks_emitted())
    }

    /// Emit the next sequential tick (`1..=max_ticks`).
    #[inline]
    pub fn next_tick(&mut self) -> Result<TabTickFrame, TabVoucherError> {
        self.advance_by(1)
    }

    /// Pay `delta_ticks >= 1` ticks at once: emit the single frame `delta_ticks` past the last
    /// one emitted. The payee verifies it in `delta_ticks` hashes, so `delta_ticks` must not
    /// exceed its `max_step_ticks`. This payer keeps no checkpoints and walks
    /// `max_ticks - tick` hashes from the seed on every emission, whatever the step.
    pub fn advance_by(&mut self, delta_ticks: u32) -> Result<TabTickFrame, TabVoucherError> {
        if delta_ticks == 0 {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let tick = self
            .ticks_emitted()
            .checked_add(delta_ticks)
            .ok_or(TabVoucherError::TickExceedsMax)?;
        self.issue_tick(tick)
    }

    /// Emit explicit tick `tick` (`self.next_tick <= tick <= self.max_ticks`).
    pub fn issue_tick(&mut self, tick: u32) -> Result<TabTickFrame, TabVoucherError> {
        if tick == 0 || tick > self.max_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        if tick < self.next_tick {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let preimage = payword_iterate(&self.tab_id, &self.chain_id, self.pay_seed, self.max_ticks - tick);
        self.next_tick = tick.saturating_add(1);
        Ok(TabTickFrame {
            tab_id: self.tab_id,
            allowance_id: self.allowance_id,
            tick,
            preimage,
        })
    }
}

/// Checkpointed amortized-`O(1)` client-side PayWord emitter (stride 64, non-`Clone`,
/// volatile-zeroized on [`Drop`]).
#[cfg(feature = "alloc")]
pub struct CheckpointedTabPayer {
    tab_id: TabId,
    allowance_id: AllowanceId,
    chain_id: Digest32,
    max_ticks: u32,
    pay_root: Digest32,
    checkpoints: Vec<Digest32>,
    next_tick: u32,
}

#[cfg(feature = "alloc")]
impl Drop for CheckpointedTabPayer {
    fn drop(&mut self) {
        for cp in &mut self.checkpoints {
            wipe_bytes(cp);
        }
    }
}

#[cfg(feature = "alloc")]
impl fmt::Debug for CheckpointedTabPayer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("CheckpointedTabPayer")
            .field("tab_id", &self.tab_id)
            .field("allowance_id", &self.allowance_id)
            .field("max_ticks", &self.max_ticks)
            .field("next_tick", &self.next_tick)
            .field("checkpoints", &"[REDACTED]")
            .finish()
    }
}

#[cfg(feature = "alloc")]
impl CheckpointedTabPayer {
    /// Build a checkpointed PayWord chain from `pay_seed`, returning `(payer, pay_root)`.
    pub fn new(
        tab_id: TabId,
        allowance_id: AllowanceId,
        chain_id: Digest32,
        max_ticks: u32,
        mut pay_seed: Digest32,
    ) -> Result<(Self, Digest32), TabVoucherError> {
        if max_ticks == 0 || max_ticks > MAX_ALLOWANCE_TICKS {
            wipe_bytes(&mut pay_seed);
            return Err(TabVoucherError::InvalidConfig);
        }
        let full_strides = max_ticks / PAYER_CHECKPOINT_STRIDE;
        let rem = max_ticks % PAYER_CHECKPOINT_STRIDE;
        let mut checkpoints = Vec::with_capacity(full_strides as usize + 1);
        let mut cur = pay_seed;
        checkpoints.push(cur);
        let mut s = 0u32;
        while s < full_strides {
            cur = payword_iterate(&tab_id, &chain_id, cur, PAYER_CHECKPOINT_STRIDE);
            checkpoints.push(cur);
            s += 1;
        }
        let pay_root = payword_iterate(&tab_id, &chain_id, cur, rem);
        wipe_bytes(&mut pay_seed);
        wipe_bytes(&mut cur);
        Ok((
            Self {
                tab_id,
                allowance_id,
                chain_id,
                max_ticks,
                pay_root,
                checkpoints,
                next_tick: 1,
            },
            pay_root,
        ))
    }

    /// Set the `allowance_id` stamped on emitted frames. The hash chain is bound through
    /// `chain_id` alone, so a settlement layer whose allowance identifier commits to `pay_root`
    /// builds the chain first and names the allowance afterwards.
    #[inline]
    pub fn rebind_allowance(&mut self, allowance_id: AllowanceId) {
        self.allowance_id = allowance_id;
    }

    #[inline]
    pub fn tab_id(&self) -> TabId {
        self.tab_id
    }

    #[inline]
    pub fn allowance_id(&self) -> AllowanceId {
        self.allowance_id
    }

    #[inline]
    pub fn chain_id(&self) -> Digest32 {
        self.chain_id
    }

    #[inline]
    pub fn pay_root(&self) -> Digest32 {
        self.pay_root
    }

    #[inline]
    pub fn max_ticks(&self) -> u32 {
        self.max_ticks
    }

    #[inline]
    pub fn ticks_emitted(&self) -> u32 {
        self.next_tick.saturating_sub(1)
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        self.max_ticks.saturating_sub(self.ticks_emitted())
    }

    /// Emit the next sequential tick (`1..=max_ticks`).
    #[inline]
    pub fn next_tick(&mut self) -> Result<TabTickFrame, TabVoucherError> {
        self.advance_by(1)
    }

    /// Pay `delta_ticks >= 1` ticks at once: emit the single frame `delta_ticks` past the last
    /// one emitted, in fewer than [`PAYER_CHECKPOINT_STRIDE`] hashes whatever the step. The
    /// payee verifies it in `delta_ticks` hashes, so `delta_ticks` must not exceed its
    /// `max_step_ticks`.
    pub fn advance_by(&mut self, delta_ticks: u32) -> Result<TabTickFrame, TabVoucherError> {
        if delta_ticks == 0 {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let tick = self
            .ticks_emitted()
            .checked_add(delta_ticks)
            .ok_or(TabVoucherError::TickExceedsMax)?;
        self.issue_tick(tick)
    }

    /// Emit explicit tick `tick` (`self.next_tick <= tick <= self.max_ticks`).
    pub fn issue_tick(&mut self, tick: u32) -> Result<TabTickFrame, TabVoucherError> {
        if tick == 0 || tick > self.max_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        if tick < self.next_tick {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let depth = self.max_ticks - tick;
        let cp_idx = (depth / PAYER_CHECKPOINT_STRIDE) as usize;
        let rem = depth % PAYER_CHECKPOINT_STRIDE;
        let preimage = payword_iterate(&self.tab_id, &self.chain_id, self.checkpoints[cp_idx], rem);
        self.next_tick = tick.saturating_add(1);
        Ok(TabTickFrame {
            tab_id: self.tab_id,
            allowance_id: self.allowance_id,
            tick,
            preimage,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn payword_step_is_sol_keccak256_single_block() {
        fn hex32(h: &str) -> Digest32 {
            let mut out = [0u8; 32];
            for (i, b) in out.iter_mut().enumerate() {
                *b = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
            }
            out
        }
        // Legacy Keccak-256 (Ethereum / `sol_keccak256`) known-answer vectors.
        assert_eq!(
            keccak256_single_block(b"").unwrap(),
            hex32("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        );
        assert_eq!(
            keccak256_single_block(b"abc").unwrap(),
            hex32("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
        );
        assert!(keccak256_single_block(&[0u8; 136]).is_none());

        let tab_id = [0x11u8; 32];
        let chain_id = [0x22u8; 32];
        let seed = [0x33u8; 32];

        let fast = payword_step(&tab_id, &chain_id, &seed);
        // Cross-language known answers, pinned identically by the C++ GPU worker test.
        let want = [
            "f1fa36341892a076343dc72bc718bfc0ff295439be1ae69ae1e6a7d98fbd7c15",
            "829270354d8d822ff30ee240d487307f67197ec9f2d144daf73f39b6ed37ae9d",
            "b8a3c53a127a0aaa0a6cceeac4797ee09cb84ebea29c242a2cbab7b365fb5230",
        ];
        for (i, w) in want.iter().enumerate() {
            assert_eq!(payword_iterate(&tab_id, &chain_id, seed, i as u32 + 1), hex32(w));
        }
        let reference = keccak256_single_block(&payword_input(&tab_id, &chain_id, &seed)).unwrap();
        assert_eq!(fast, reference, "word-level PayWord step must equal Keccak-256 over the 104 B input");
        assert_eq!(
            payword_iterate_public(&tab_id, &chain_id, seed, 3),
            payword_iterate(&tab_id, &chain_id, seed, 3)
        );

        // Domain separation: changing tab_id or chain_id produces distinct hash chains
        let mut other_tab = tab_id;
        other_tab[0] ^= 1;
        assert_ne!(payword_step(&other_tab, &chain_id, &seed), fast);
        let mut other_chain = chain_id;
        other_chain[31] ^= 1;
        assert_ne!(payword_step(&tab_id, &other_chain, &seed), fast);
    }

    #[test]
    fn zero_alloc_stack_and_checkpointed_payer_streaming_verify_and_tamper_checks() {
        let tab_id = [0xA1u8; 32];
        let allowance_id = [0xB2u8; 32];
        let chain_id = [0xC3u8; 32];
        let seed = [0xD4u8; 32];
        let max_ticks = 200u32;
        let unit_price = 500u64;

        let (mut stack_payer, root_stack) =
            StackTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, seed).unwrap();
        let (mut cp_payer, root_cp) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, seed).unwrap();
        assert_eq!(root_stack, root_cp);

        let mut verifier = TabTickVerifier::new(
            tab_id,
            allowance_id,
            chain_id,
            root_cp,
            max_ticks,
            unit_price,
            16,
        )
        .unwrap();

        // Sequential + batched steps match across both payers and wire codecs
        for expected in 1..=10u32 {
            let t_stack = stack_payer.next_tick().unwrap();
            let t_cp = cp_payer.next_tick().unwrap();
            assert_eq!(t_stack, t_cp);
            let wire = t_cp.to_wire_bytes();
            assert_eq!(wire.len(), TAB_TICK_WIRE_BYTES);
            assert_eq!(TabTickFrame::from_wire_bytes(&wire).unwrap(), t_cp);
            assert_eq!(verifier.verify_wire_tick(&wire).unwrap(), 1);
            assert_eq!(verifier.highest_tick(), expected);
        }

        // Stale/replayed tick rejected
        let replay = TabTickFrame {
            tab_id,
            allowance_id,
            tick: 10,
            preimage: verifier.highest_preimage(),
        };
        assert_eq!(verifier.verify_tick(&replay), Err(TabVoucherError::StaleOrReplayTick));

        // Oversized step rejected BEFORE hashing (max_step_ticks = 16)
        let big_jump = cp_payer.issue_tick(50).unwrap();
        assert_eq!(verifier.verify_tick(&big_jump), Err(TabVoucherError::TickStepTooLarge));
        assert_eq!(verifier.highest_tick(), 10, "state unchanged on rejected step");

        // Tampered preimage rejected
        let mut bad = stack_payer.issue_tick(12).unwrap();
        bad.preimage[0] ^= 0x80;
        assert_eq!(verifier.verify_tick(&bad), Err(TabVoucherError::InvalidPaywordPreimage));
        assert_eq!(verifier.highest_tick(), 10);

        // Legitimate jump within max_step_ticks accepted (10 -> 20)
        let jump_ok = stack_payer.issue_tick(20).unwrap();
        assert_eq!(verifier.verify_tick(&jump_ok).unwrap(), 10);
        assert_eq!(verifier.highest_tick(), 20);
        assert_eq!(verifier.accrued_payout().unwrap(), 20 * unit_price);

        // Voucher roundtrip and stateless settlement verification against pay_root
        let voucher = verifier.current_voucher();
        let v_wire = voucher.to_wire_bytes();
        assert_eq!(v_wire.len(), TAB_VOUCHER_WIRE_BYTES);
        let v_dec = TabTickVoucher::from_wire_bytes(&v_wire).unwrap();
        assert_eq!(v_dec, voucher);
        v_dec.verify_against_root(&chain_id, &root_cp, max_ticks).unwrap();
        // The capped check agrees inside its cap and refuses past it before hashing: a voucher
        // with a garbage preimage one tick over the cap is `TickStepTooLarge`, not a bad preimage.
        v_dec.verify_against_root_capped(&chain_id, &root_cp, v_dec.tick).unwrap();
        assert_eq!(
            v_dec.verify_against_root_capped(&chain_id, &root_cp, v_dec.tick - 1),
            Err(TabVoucherError::TickStepTooLarge)
        );
        let far = TabTickVoucher { tick: MAX_ALLOWANCE_TICKS, preimage: [0xEE; 32], ..v_dec };
        assert_eq!(
            far.verify_against_root_capped(&chain_id, &root_cp, UNTRUSTED_ROOT_VERIFY_MAX_STEPS),
            Err(TabVoucherError::TickStepTooLarge)
        );

        // Tampered voucher fails root check
        let mut bad_v = voucher;
        bad_v.tick += 1;
        assert_eq!(
            bad_v.verify_against_root(&chain_id, &root_cp, max_ticks),
            Err(TabVoucherError::InvalidPaywordPreimage)
        );

        // Closed verifier refuses further ticks
        verifier.close();
        let next = stack_payer.issue_tick(21).unwrap();
        assert_eq!(verifier.verify_tick(&next), Err(TabVoucherError::AlreadyClosed));
    }

    #[test]
    fn variable_delta_advance_matches_explicit_ticks_and_respects_the_step_cap() {
        let (tab_id, allowance_id, chain_id, seed) = ([1u8; 32], [2u8; 32], [3u8; 32], [4u8; 32]);
        let max_ticks = 1_000u32;
        let (mut stack, root) =
            StackTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, seed).unwrap();
        let (mut cp, _) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, seed).unwrap();
        let (mut explicit, _) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, seed).unwrap();
        let mut verifier =
            TabTickVerifier::new(tab_id, allowance_id, chain_id, root, max_ticks, 7, 128).unwrap();

        assert_eq!(cp.advance_by(0), Err(TabVoucherError::StaleOrReplayTick));
        assert_eq!(stack.advance_by(0), Err(TabVoucherError::StaleOrReplayTick));
        let mut at = 0u32;
        // Steps on both sides of a checkpoint stride, and the largest the verifier admits.
        for delta in [1u32, 5, 1, 63, 64, 65, 128, 3] {
            at += delta;
            let frame = cp.advance_by(delta).unwrap();
            assert_eq!(frame.tick, at);
            assert_eq!(frame, stack.advance_by(delta).unwrap());
            assert_eq!(frame, explicit.issue_tick(at).unwrap());
            assert_eq!(verifier.verify_tick(&frame).unwrap(), delta);
            assert_eq!(cp.ticks_emitted(), at);
        }
        assert_eq!(verifier.accrued_payout().unwrap(), u64::from(at) * 7);

        // A step past the verifier's cap is refused before hashing and leaves it unchanged;
        // the same tick is then reachable only through an intermediate frame.
        let over = cp.advance_by(129).unwrap();
        assert_eq!(verifier.verify_tick(&over), Err(TabVoucherError::TickStepTooLarge));
        assert_eq!(verifier.highest_tick(), at);

        // The allowance bounds the step, and a refused step emits nothing.
        let emitted = cp.ticks_emitted();
        assert_eq!(cp.advance_by(max_ticks), Err(TabVoucherError::TickExceedsMax));
        assert_eq!(cp.advance_by(u32::MAX), Err(TabVoucherError::TickExceedsMax));
        assert_eq!(cp.ticks_emitted(), emitted);
        let last = cp.advance_by(max_ticks - emitted).unwrap();
        assert_eq!(last.tick, max_ticks);
        assert_eq!(cp.remaining_ticks(), 0);
        assert_eq!(cp.advance_by(1), Err(TabVoucherError::TickExceedsMax));
    }

    #[test]
    fn resumed_verifier_continues_a_settled_chain() {
        let (tab_id, allowance_id, chain_id, seed) = ([5u8; 32], [6u8; 32], [7u8; 32], [8u8; 32]);
        let max_ticks = 300u32;
        let (mut payer, root) =
            CheckpointedTabPayer::new(tab_id, allowance_id, chain_id, max_ticks, seed).unwrap();
        let settled = payer.advance_by(100).unwrap();
        let mut successor = TabTickVerifier::resume(
            tab_id, allowance_id, chain_id, root, max_ticks, 9, 64, settled.tick, settled.preimage,
        )
        .unwrap();
        assert_eq!(successor.base_tick(), 100);
        assert_eq!(successor.accrued_payout().unwrap(), 0);
        // Ticks at or before the checkpoint are stale; later ones chain back to it.
        assert_eq!(successor.verify_tick(&settled), Err(TabVoucherError::StaleOrReplayTick));
        assert_eq!(successor.verify_tick(&payer.advance_by(40).unwrap()).unwrap(), 40);
        assert_eq!(successor.accrued_payout().unwrap(), 40 * 9);
        successor
            .current_voucher()
            .verify_against_root(&chain_id, &root, max_ticks)
            .unwrap();

        // A checkpoint that is not on the chain accepts nothing.
        let mut wrong = TabTickVerifier::resume(
            tab_id, allowance_id, chain_id, root, max_ticks, 9, 64, 140, [0xEE; 32],
        )
        .unwrap();
        assert_eq!(
            wrong.verify_tick(&payer.advance_by(1).unwrap()),
            Err(TabVoucherError::InvalidPaywordPreimage)
        );
        assert_eq!(
            TabTickVerifier::resume(tab_id, allowance_id, chain_id, root, max_ticks, 9, 64, 0, [1; 32])
                .err(),
            Some(TabVoucherError::InvalidPaywordPreimage)
        );
        assert_eq!(
            TabTickVerifier::resume(
                tab_id, allowance_id, chain_id, root, max_ticks, 9, 64, max_ticks + 1, root
            )
            .err(),
            Some(TabVoucherError::TickExceedsMax)
        );
    }
}
