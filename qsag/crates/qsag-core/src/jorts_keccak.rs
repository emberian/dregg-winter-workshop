//! Native `Keccak-256` (`0x01` pad, matching Solana Agave `sol_keccak256` byte-for-byte)
//! addressable tweakable `WOTS+C` and `JortsKeccak256` threshold custody suite.
//!
//! Ships two primary security tiers side-by-side plus an ultra-compact Cat-1 profile:
//! - **`Everyday80-1TX`** (`JortsKeccakProfile::Ev80_1TX`, first-class default):
//!   `(n=20, w=32, v=32, T=640, h=10)` — `>= 159`-bit classical / `>= 80`-bit quantum Grover,
//!   `1,024` reusable leaves, `868 B` signature fitting inside **1 single atomic Solana tx
//!   (`<= 1,232 B`, `0` staging PDAs, `0` staging rent, `< 95k CU`)**.
//! - **`Standard128`** (`JortsKeccakProfile::Std128Jorts` + `JortsKeccakProfile::Std128Guard`):
//!   `Jorts(n=32, w=16, v=64, T=560, h=10)` (`1,024` leaves, `2,408 B`) + independent 1-use
//!   `WOTS+C-Guard(n=32, w=16, v=64, T=560, h=0)` (`2,084 B`) — `> 254.9`-bit classical /
//!   `>= 128`-bit quantum Cat-5 dual-auth, `4,564 B` staged in 5 chunks and verified + settled
//!   atomically in **1 single transaction (`< 195k CU < 200k` default budget, zero cursor)**.
//! - **`Cat1-1TX`** (`JortsKeccakProfile::Cat1_1TX`):
//!   `(n=16, w=16, v=32, T=240, h=10)` — `127`-bit classical / `64`-bit quantum, `1,024` leaves,
//!   `696 B` signature fitting inside **1 single atomic Solana tx (`<= 1,232 B`)**.
//!
//! ### Addressable Tweakable Hash `Th_n(A, P, M) = Trunc_n(Keccak256(A || P || M))`
//! Every hash call passes ONE contiguous slice (`k = 1` on Agave `sol_keccak256`, charging
//! `85 + max(10, floor(L / 2))` CU) beginning with the 16-byte little-endian address `A`:
//! `[0] profile_id | [1] role | [2..4] 0 | [4..8] key_pair | [8..12] idx1 | [12..16] idx2`,
//! followed by `pk_seed[n]` and the fixed-size role payload `M`.
//! Because `(profile_id, role)` sits at bytes `0..2`, all profiles and all roles are
//! structurally prefix-disjoint, and every MPC secret call (`WotsPrf`, `WotsChainF`) fits
//! inside a single `136`-byte Keccak-256 rate block (`<= 80 B <= 135 B`).

use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use qsag_accel::keccak::keccak256 as host_keccak256;
use qsag_asm::KeccakState4x;

use crate::belt_latch::{
    BeltLatch, BeltLatchError, BeltLatchRecord, DurableWal, EchoMacKeys, OpenPermit,
    derive_echo_mac_key, permits_authorise,
};
use crate::field::tower::{TowerGf256, lagrange_weights_zero_gf256};
use crate::keccak_mpc::RssKeyShare256;
use crate::rss256::{
    LANES, Plane, Rss256Engine, Rss256Error, SharedDigest256, SharedState256, active_lane_mask,
};
use crate::sponge::keccak::{SHAKE256_RATE_BYTES, cshake256_32_multi_frame};
use crate::wipe::{SecretBuffer, ct_eq_bytes, ct_eq_bytes32, wipe_bytes, wipe_bytes32};

// ============================================================================
// 1. Profile Constants & Wire Sizes
// ============================================================================

/// Default shipping profile ID: `Everyday80-1TX` (`n=20, w=32, v=32, T=640, h=10`).
pub const PROFILE_ID_EV80_1TX: u8 = 1;
/// High-security Cat-5 primary quorum ID: `Std128-Jorts` (`n=32, w=16, v=64, T=560, h=10`).
pub const PROFILE_ID_STD128_JORTS: u8 = 2;
/// High-security Cat-5 secondary 1-use guard ID: `Std128-Guard` (`n=32, w=16, v=64, T=560, h=0`).
pub const PROFILE_ID_STD128_GUARD: u8 = 3;
/// Ultra-compact Cat-1 profile ID: `Cat1-1TX` (`n=16, w=16, v=32, T=240, h=10`).
pub const PROFILE_ID_CAT1_1TX: u8 = 4;

/// Tree height for all reusable vault profiles (`2^10 = 1,024` leaves).
pub const JORTS_KECCAK_TREE_HEIGHT: usize = 10;
/// Reusable leaf capacity (`1,024` leaves).
pub const JORTS_KECCAK_MAX_LEAVES: usize = 1 << JORTS_KECCAK_TREE_HEIGHT;

// Everyday80-1TX exact constants (`n=20, w=32, v=32, T=640, h=10`).
pub const EV80_N: usize = 20;
pub const EV80_W: usize = 32;
pub const EV80_W_STEPS: usize = EV80_W - 1;
pub const EV80_V: usize = 32;
pub const EV80_TARGET_SUM: usize = 640;
pub const EV80_VERIFY_STEPS: usize = EV80_V * EV80_W_STEPS - EV80_TARGET_SUM; // 352
pub const EV80_PK_BYTES: usize = 2 * EV80_N; // 40
pub const EV80_SIG_BYTES: usize =
    4 + 4 + EV80_N + EV80_V * EV80_N + JORTS_KECCAK_TREE_HEIGHT * EV80_N; // 868
pub const EV80_MAX_GRIND: u32 = 1 << 24;

// Standard128 exact constants (`n=32, w=16, v=64, T=560`, `h=10` Jorts + `h=0` Guard).
pub const STD128_N: usize = 32;
pub const STD128_W: usize = 16;
pub const STD128_W_STEPS: usize = STD128_W - 1;
pub const STD128_V: usize = 64;
pub const STD128_TARGET_SUM: usize = 560;
pub const STD128_VERIFY_STEPS: usize = STD128_V * STD128_W_STEPS - STD128_TARGET_SUM; // 400
pub const STD128_PK_BYTES: usize = 2 * STD128_N; // 64
pub const STD128_JORTS_SIG_BYTES: usize =
    4 + 4 + STD128_N + STD128_V * STD128_N + JORTS_KECCAK_TREE_HEIGHT * STD128_N; // 2,408
pub const STD128_GUARD_SIG_BYTES: usize = 4 + STD128_N + STD128_V * STD128_N; // 2,084
/// Full Standard128 dual-auth payload: `amount[8] || guard_pk[64] || jorts_sig[2408] || guard_sig[2084]`.
pub const STD128_DUAL_PAYLOAD_BYTES: usize =
    8 + STD128_PK_BYTES + STD128_JORTS_SIG_BYTES + STD128_GUARD_SIG_BYTES; // 4,564
pub const STD128_MAX_GRIND: u32 = 1 << 24;

// Cat1-1TX exact constants (`n=16, w=16, v=32, T=240, h=10`).
pub const CAT1_N: usize = 16;
pub const CAT1_W: usize = 16;
pub const CAT1_W_STEPS: usize = CAT1_W - 1;
pub const CAT1_V: usize = 32;
pub const CAT1_TARGET_SUM: usize = 240;
pub const CAT1_VERIFY_STEPS: usize = CAT1_V * CAT1_W_STEPS - CAT1_TARGET_SUM; // 240
pub const CAT1_PK_BYTES: usize = 2 * CAT1_N; // 32
pub const CAT1_SIG_BYTES: usize =
    4 + 4 + CAT1_N + CAT1_V * CAT1_N + JORTS_KECCAK_TREE_HEIGHT * CAT1_N; // 696
pub const CAT1_MAX_GRIND: u32 = 1 << 22;

const ECHO_WIRE_BYTES: u64 = 2 * (8 + 32 + 32 + 32 + 32);
const SALT_COIN_LABEL: &[u8] = b"QSAG-JORTS-KECCAK-SALT-v2";

/// Deployed `JortsKeccak256` / `WOTS+C-Guard` parameter profiles.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JortsKeccakProfile {
    /// First-class default: `n=20, w=32, v=32, T=640, h=10` (`868 B` sig, `1` atomic Solana tx).
    Ev80_1TX,
    /// High-security Cat-5 primary: `n=32, w=16, v=64, T=560, h=10` (`2,408 B` sig).
    Std128Jorts,
    /// High-security Cat-5 independent 1-use guard: `n=32, w=16, v=64, T=560, h=0` (`2,084 B` sig).
    Std128Guard,
    /// Ultra-compact Cat-1 `1D`: `n=16, w=16, v=32, T=240, h=10` (`696 B` sig, `1` atomic Solana tx).
    Cat1_1TX,
}

impl JortsKeccakProfile {
    #[inline]
    pub const fn from_id(id: u8) -> Option<Self> {
        match id {
            PROFILE_ID_EV80_1TX => Some(Self::Ev80_1TX),
            PROFILE_ID_STD128_JORTS => Some(Self::Std128Jorts),
            PROFILE_ID_STD128_GUARD => Some(Self::Std128Guard),
            PROFILE_ID_CAT1_1TX => Some(Self::Cat1_1TX),
            _ => None,
        }
    }

    #[inline]
    pub const fn id(self) -> u8 {
        match self {
            Self::Ev80_1TX => PROFILE_ID_EV80_1TX,
            Self::Std128Jorts => PROFILE_ID_STD128_JORTS,
            Self::Std128Guard => PROFILE_ID_STD128_GUARD,
            Self::Cat1_1TX => PROFILE_ID_CAT1_1TX,
        }
    }

    #[inline]
    pub const fn n(self) -> usize {
        match self {
            Self::Ev80_1TX => EV80_N,
            Self::Std128Jorts | Self::Std128Guard => STD128_N,
            Self::Cat1_1TX => CAT1_N,
        }
    }

    #[inline]
    pub const fn w(self) -> usize {
        match self {
            Self::Ev80_1TX => EV80_W,
            Self::Std128Jorts | Self::Std128Guard | Self::Cat1_1TX => STD128_W,
        }
    }

    #[inline]
    pub const fn w_steps(self) -> usize {
        self.w() - 1
    }

    #[inline]
    pub const fn chains(self) -> usize {
        match self {
            Self::Ev80_1TX => EV80_V,
            Self::Std128Jorts | Self::Std128Guard => STD128_V,
            Self::Cat1_1TX => CAT1_V,
        }
    }

    #[inline]
    pub const fn target_sum(self) -> usize {
        match self {
            Self::Ev80_1TX => EV80_TARGET_SUM,
            Self::Std128Jorts | Self::Std128Guard => STD128_TARGET_SUM,
            Self::Cat1_1TX => CAT1_TARGET_SUM,
        }
    }

    #[inline]
    pub const fn height(self) -> usize {
        match self {
            Self::Ev80_1TX | Self::Std128Jorts | Self::Cat1_1TX => JORTS_KECCAK_TREE_HEIGHT,
            Self::Std128Guard => 0,
        }
    }

    #[inline]
    pub const fn capacity(self) -> usize {
        1usize << self.height()
    }

    #[inline]
    pub const fn pk_bytes(self) -> usize {
        2 * self.n()
    }

    #[inline]
    pub const fn sig_bytes(self) -> usize {
        match self {
            Self::Ev80_1TX => EV80_SIG_BYTES,
            Self::Std128Jorts => STD128_JORTS_SIG_BYTES,
            Self::Std128Guard => STD128_GUARD_SIG_BYTES,
            Self::Cat1_1TX => CAT1_SIG_BYTES,
        }
    }

    #[inline]
    pub const fn max_grind(self) -> u32 {
        match self {
            Self::Ev80_1TX => EV80_MAX_GRIND,
            Self::Std128Jorts | Self::Std128Guard => STD128_MAX_GRIND,
            Self::Cat1_1TX => CAT1_MAX_GRIND,
        }
    }
}

/// Role separation byte at offset `1` of the 16-byte address `A`.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeccakRole {
    WotsPrf = 0,
    WotsChainF = 1,
    WotsLeafPk = 2,
    MerkleTree = 3,
    DigestGrind = 4,
    MsgBind = 5,
    UnassignedLeaf = 6,
}

/// Encode the compact 16-byte little-endian address `A`:
/// `[0] profile_id | [1] role | [2..4] 0 | [4..8] key_pair | [8..12] idx1 | [12..16] idx2`.
#[inline(always)]
pub const fn encode_keccak_adrs(
    profile: JortsKeccakProfile,
    role: KeccakRole,
    key_pair: u32,
    idx1: u32,
    idx2: u32,
) -> [u8; 16] {
    let kp = key_pair.to_le_bytes();
    let a = idx1.to_le_bytes();
    let b = idx2.to_le_bytes();
    [
        profile.id(),
        role as u8,
        0,
        0,
        kp[0],
        kp[1],
        kp[2],
        kp[3],
        a[0],
        a[1],
        a[2],
        a[3],
        b[0],
        b[1],
        b[2],
        b[3],
    ]
}

// ============================================================================
// 2. Pluggable Keccak-256 Oracle (Host pure-Rust & SBF `sol_keccak256` syscall)
// ============================================================================

/// Pluggable single-slice `Keccak-256` (`0x01` pad, rate 136) primitive.
///
/// Host signers and tests use [`HostKeccak256`]; Solana SBF implements this over native
/// `pinocchio::syscalls::sol_keccak256` with `k = 1` contiguous slice (`85 + max(10, L/2)` CU).
pub trait Keccak256Oracle {
    fn keccak256(&self, data: &[u8]) -> [u8; 32];

    /// Write `Keccak-256(data)` directly into `out` (`out` must be disjoint from `data`).
    #[inline(always)]
    fn keccak256_into(&self, data: &[u8], out: &mut [u8; 32]) {
        *out = self.keccak256(data);
    }

    /// Advance a WOTS+C chain from `start_step` to `end_step` across two disjoint fixed-size
    /// ping-pong buffers `buf0`/`buf1` (`[adrs(16) | pk_seed(N) | node(32)]`), storing the
    /// `NODE_LEN`-byte endpoint directly into `ep_dst`.
    #[inline(always)]
    fn keccak256_chain_steps<
        const BUF_LEN: usize,
        const NODE_OFF: usize,
        const NODE_LEN: usize,
    >(
        &self,
        buf0: &mut [u8; BUF_LEN],
        buf1: &mut [u8; BUF_LEN],
        start_step: usize,
        end_step: usize,
        ep_dst: &mut [u8; NODE_LEN],
    ) {
        const {
            assert!(NODE_OFF >= 16);
            assert!(NODE_LEN <= 32);
            assert!(NODE_OFF + 32 <= BUF_LEN);
        }
        let input_len = NODE_OFF + NODE_LEN;
        let mut step = start_step;
        if NODE_LEN == 32 && step < end_step {
            while step.wrapping_add(2) < end_step {
                buf0[12..16].copy_from_slice(&(step as u32).to_le_bytes());
                self.keccak256_into(
                    &buf0[..input_len],
                    (&mut buf1[NODE_OFF..NODE_OFF + 32]).try_into().unwrap(),
                );
                let step1 = step.wrapping_add(1);
                buf1[12..16].copy_from_slice(&(step1 as u32).to_le_bytes());
                self.keccak256_into(
                    &buf1[..input_len],
                    (&mut buf0[NODE_OFF..NODE_OFF + 32]).try_into().unwrap(),
                );
                step = step.wrapping_add(2);
            }
            let dst32: &mut [u8; 32] = ep_dst.as_mut_slice().try_into().unwrap();
            if step.wrapping_add(1) == end_step {
                buf0[12..16].copy_from_slice(&(step as u32).to_le_bytes());
                self.keccak256_into(&buf0[..input_len], dst32);
            } else {
                buf0[12..16].copy_from_slice(&(step as u32).to_le_bytes());
                self.keccak256_into(
                    &buf0[..input_len],
                    (&mut buf1[NODE_OFF..NODE_OFF + 32]).try_into().unwrap(),
                );
                let step1 = step.wrapping_add(1);
                buf1[12..16].copy_from_slice(&(step1 as u32).to_le_bytes());
                self.keccak256_into(&buf1[..input_len], dst32);
            }
            return;
        }
        let mut in_buf1 = false;
        while step.wrapping_add(1) < end_step {
            buf0[12..16].copy_from_slice(&(step as u32).to_le_bytes());
            self.keccak256_into(
                &buf0[..input_len],
                (&mut buf1[NODE_OFF..NODE_OFF + 32]).try_into().unwrap(),
            );
            let step1 = step.wrapping_add(1);
            buf1[12..16].copy_from_slice(&(step1 as u32).to_le_bytes());
            self.keccak256_into(
                &buf1[..input_len],
                (&mut buf0[NODE_OFF..NODE_OFF + 32]).try_into().unwrap(),
            );
            step = step.wrapping_add(2);
        }
        if step < end_step {
            buf0[12..16].copy_from_slice(&(step as u32).to_le_bytes());
            self.keccak256_into(
                &buf0[..input_len],
                (&mut buf1[NODE_OFF..NODE_OFF + 32]).try_into().unwrap(),
            );
            in_buf1 = true;
        }
        let src = if in_buf1 {
            &buf1[NODE_OFF..input_len]
        } else {
            &buf0[NODE_OFF..input_len]
        };
        ep_dst.copy_from_slice(src);
    }
}

/// Pure-Rust `Keccak-256` (`0x01` pad) matching Agave `sol_keccak256` bit-for-bit.
#[derive(Clone, Copy, Debug, Default)]
pub struct HostKeccak256;

impl Keccak256Oracle for HostKeccak256 {
    #[inline]
    fn keccak256(&self, data: &[u8]) -> [u8; 32] {
        host_keccak256(data)
    }
}

// ============================================================================
// 3. Bijective Digit Extraction & Zero-Heap SBF-Ready Verifiers
// ============================================================================

/// Extract 32 base-32 (`5`-bit) digits from a 20-byte (`160`-bit) digest and check `sum == 640`.
#[inline]
pub fn extract_digits_ev80(digest: &[u8; EV80_N], out: &mut [u8; EV80_V]) -> bool {
    let mut sum = 0usize;
    let mut g = 0usize;
    while g < 4 {
        let base = g.wrapping_mul(5);
        let bits = u64::from_le_bytes([
            digest[base],
            digest[base + 1],
            digest[base + 2],
            digest[base + 3],
            digest[base + 4],
            0,
            0,
            0,
        ]);
        let dst = g << 3;
        let mut k = 0usize;
        while k < 8 {
            let d = ((bits >> k.wrapping_mul(5)) & 0x1F) as u8;
            out[dst | k] = d;
            sum = sum.wrapping_add(d as usize);
            k = k.wrapping_add(1);
        }
        g = g.wrapping_add(1);
    }
    sum == EV80_TARGET_SUM
}

/// Extract 64 base-16 (`4`-bit) digits from a 32-byte (`256`-bit) digest and check `sum == 560`.
#[inline]
pub fn extract_digits_std128(digest: &[u8; STD128_N], out: &mut [u8; STD128_V]) -> bool {
    let mut sum = 0usize;
    let mut i = 0usize;
    while i < STD128_N {
        let byte = digest[i];
        let lo = byte & 0x0F;
        let hi = byte >> 4;
        out[i << 1] = lo;
        out[(i << 1) | 1] = hi;
        sum = sum.wrapping_add((lo as usize).wrapping_add(hi as usize));
        i = i.wrapping_add(1);
    }
    sum == STD128_TARGET_SUM
}

/// Extract 32 base-16 (`4`-bit) digits from a 16-byte (`128`-bit) digest and check `sum == 240`.
#[inline]
pub fn extract_digits_cat1(digest: &[u8; CAT1_N], out: &mut [u8; CAT1_V]) -> bool {
    let mut sum = 0usize;
    let mut i = 0usize;
    while i < CAT1_N {
        let byte = digest[i];
        let lo = byte & 0x0F;
        let hi = byte >> 4;
        out[i << 1] = lo;
        out[(i << 1) | 1] = hi;
        sum = sum.wrapping_add((lo as usize).wrapping_add(hi as usize));
        i = i.wrapping_add(1);
    }
    sum == CAT1_TARGET_SUM
}

/// Zero-heap `Everyday80-1TX` verifier (`n=20, w=32, v=32, T=640, h=10`).
///
/// Reuses `leaf_buf` for `MsgBind`/`MerkleTree` and 2x-unrolled disjoint ping-pong chain buffers
/// so each WOTS step writes its digest directly into the opposite buffer without intermediate
/// copies or zero-initialization. Stack frame stays `< 1,000 B` on Solana SBF.
#[inline(never)]
pub fn verify_jorts_ev80_wire<H: Keccak256Oracle>(
    oracle: &H,
    pk_seed: &[u8; EV80_N],
    pk_root: &[u8; EV80_N],
    msg_digest: &[u8; 32],
    sig: &[u8; EV80_SIG_BYTES],
) -> Option<u32> {
    let leaf = u32::from_le_bytes([sig[0], sig[1], sig[2], sig[3]]);
    let ctr = u32::from_le_bytes([sig[4], sig[5], sig[6], sig[7]]);
    if (leaf as usize) >= JORTS_KECCAK_MAX_LEAVES || ctr >= EV80_MAX_GRIND {
        return None;
    }
    let salt = &sig[8..8 + EV80_N];

    // Single primary workspace (`676 B`) reused for MsgBind (108 B), WotsLeafPk (676 B), Merkle (76 B).
    let mut leaf_buf = [0u8; 16 + EV80_N + EV80_V * EV80_N];
    leaf_buf[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Ev80_1TX,
        KeccakRole::MsgBind,
        leaf,
        0,
        0,
    ));
    leaf_buf[16..16 + EV80_N].copy_from_slice(pk_seed);
    leaf_buf[16 + EV80_N..16 + 2 * EV80_N].copy_from_slice(pk_root);
    leaf_buf[16 + 2 * EV80_N..16 + 3 * EV80_N].copy_from_slice(salt);
    leaf_buf[16 + 3 * EV80_N..16 + 3 * EV80_N + 32].copy_from_slice(msg_digest);

    // Disjoint ping-pong buffers (`68 B` = `16 + N + 32`); `buf0` starts as `DigestGrind`.
    let mut buf0 = [0u8; 16 + EV80_N + 32];
    let mut buf1 = [0u8; 16 + EV80_N + 32];
    buf0[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Ev80_1TX,
        KeccakRole::DigestGrind,
        leaf,
        0,
        ctr,
    ));
    buf0[16..16 + EV80_N].copy_from_slice(pk_seed);
    oracle.keccak256_into(
        &leaf_buf[..16 + 3 * EV80_N + 32],
        (&mut buf0[16 + EV80_N..16 + EV80_N + 32]).try_into().unwrap(),
    );

    // 2. Evaluate codeword hash at `ctr` and verify target sum `T = 640`.
    oracle.keccak256_into(&buf0, (&mut buf1[..32]).try_into().unwrap());
    let cw: &[u8; EV80_N] = (&buf1[..EV80_N]).try_into().unwrap();
    let mut digits = [0u8; EV80_V];
    if !extract_digits_ev80(cw, &mut digits) {
        return None;
    }

    // 3. Complete all 32 chains via 2x-unrolled disjoint ping-pong (`buf0 <-> buf1`).
    leaf_buf[1] = KeccakRole::WotsLeafPk as u8;
    buf0[1] = KeccakRole::WotsChainF as u8;
    buf1[..16].copy_from_slice(&buf0[..16]);
    buf1[16..16 + EV80_N].copy_from_slice(pk_seed);

    let chains_off = 8 + EV80_N;
    let mut c = 0usize;
    let mut sig_node_off = chains_off;
    let mut ep_off = 16 + EV80_N;
    while c < EV80_V {
        let step0 = digits[c] as usize;
        if step0 == EV80_W_STEPS {
            leaf_buf[ep_off..ep_off + EV80_N]
                .copy_from_slice(&sig[sig_node_off..sig_node_off + EV80_N]);
        } else {
            let c_le = (c as u32).to_le_bytes();
            buf0[8..12].copy_from_slice(&c_le);
            buf1[8..12].copy_from_slice(&c_le);
            buf0[16 + EV80_N..16 + 2 * EV80_N]
                .copy_from_slice(&sig[sig_node_off..sig_node_off + EV80_N]);
            oracle.keccak256_chain_steps::<{ 16 + EV80_N + 32 }, { 16 + EV80_N }, EV80_N>(
                &mut buf0,
                &mut buf1,
                step0,
                EV80_W_STEPS,
                (&mut leaf_buf[ep_off..ep_off + EV80_N]).try_into().unwrap(),
            );
        }
        sig_node_off = sig_node_off.wrapping_add(EV80_N);
        ep_off = ep_off.wrapping_add(EV80_N);
        c = c.wrapping_add(1);
    }

    // 4. Single-syscall leaf compression + 10 Merkle tree levels reusing `leaf_buf` prefix.
    let mut cur32 = [0u8; 32];
    oracle.keccak256_into(&leaf_buf, &mut cur32);

    let merkle_buf = &mut leaf_buf[..16 + 3 * EV80_N];
    merkle_buf[1] = KeccakRole::MerkleTree as u8;
    merkle_buf[4..8].copy_from_slice(&0u32.to_le_bytes());

    let mut auth_off = chains_off + EV80_V * EV80_N;
    let mut level = 0usize;
    while level < JORTS_KECCAK_TREE_HEIGHT {
        let sib = &sig[auth_off..auth_off + EV80_N];
        let parent_idx = leaf >> level.wrapping_add(1);
        merkle_buf[8..12].copy_from_slice(&(level as u32).to_le_bytes());
        merkle_buf[12..16].copy_from_slice(&parent_idx.to_le_bytes());
        if ((leaf >> level) & 1) == 0 {
            merkle_buf[16 + EV80_N..16 + 2 * EV80_N].copy_from_slice(&cur32[..EV80_N]);
            merkle_buf[16 + 2 * EV80_N..].copy_from_slice(sib);
        } else {
            merkle_buf[16 + EV80_N..16 + 2 * EV80_N].copy_from_slice(sib);
            merkle_buf[16 + 2 * EV80_N..].copy_from_slice(&cur32[..EV80_N]);
        }
        oracle.keccak256_into(merkle_buf, &mut cur32);
        auth_off = auth_off.wrapping_add(EV80_N);
        level = level.wrapping_add(1);
    }

    if ct_eq_bytes(&cur32[..EV80_N], pk_root) {
        Some(leaf)
    } else {
        None
    }
}

/// Zero-heap `Standard128` primary quorum verifier (`n=32, w=16, v=64, T=560, h=10`).
///
/// Stack frame is kept below 2,500 bytes (`< 4,096 B` SBF stack frame limit). Returns `Some(leaf)`.
#[inline(never)]
pub fn verify_jorts_std128_wire<H: Keccak256Oracle>(
    oracle: &H,
    pk_seed: &[u8; STD128_N],
    pk_root: &[u8; STD128_N],
    msg_digest: &[u8; 32],
    sig: &[u8; STD128_JORTS_SIG_BYTES],
) -> Option<u32> {
    let leaf = u32::from_le_bytes([sig[0], sig[1], sig[2], sig[3]]);
    let ctr = u32::from_le_bytes([sig[4], sig[5], sig[6], sig[7]]);
    if (leaf as usize) >= JORTS_KECCAK_MAX_LEAVES || ctr >= STD128_MAX_GRIND {
        return None;
    }
    let salt = &sig[8..8 + STD128_N];

    // Reuse `leaf_buf` (`2,096 B`) for MsgBind (144 B), WotsLeafPk (2,096 B), and Merkle (112 B).
    let mut leaf_buf = [0u8; 16 + STD128_N + STD128_V * STD128_N];
    leaf_buf[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Std128Jorts,
        KeccakRole::MsgBind,
        leaf,
        0,
        0,
    ));
    leaf_buf[16..16 + STD128_N].copy_from_slice(pk_seed);
    leaf_buf[16 + STD128_N..16 + 2 * STD128_N].copy_from_slice(pk_root);
    leaf_buf[16 + 2 * STD128_N..16 + 3 * STD128_N].copy_from_slice(salt);
    leaf_buf[16 + 3 * STD128_N..16 + 3 * STD128_N + 32].copy_from_slice(msg_digest);

    // Disjoint ping-pong buffers (`80 B` each); `buf0` starts as `DigestGrind`.
    let mut buf0 = [0u8; 16 + 2 * STD128_N];
    let mut buf1 = [0u8; 16 + 2 * STD128_N];
    buf0[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Std128Jorts,
        KeccakRole::DigestGrind,
        leaf,
        0,
        ctr,
    ));
    buf0[16..16 + STD128_N].copy_from_slice(pk_seed);
    oracle.keccak256_into(
        &leaf_buf[..16 + 3 * STD128_N + 32],
        (&mut buf0[16 + STD128_N..]).try_into().unwrap(),
    );

    oracle.keccak256_into(&buf0, (&mut buf1[..32]).try_into().unwrap());
    let cw: &[u8; STD128_N] = (&buf1[..STD128_N]).try_into().unwrap();
    let mut digits = [0u8; STD128_V];
    if !extract_digits_std128(cw, &mut digits) {
        return None;
    }

    leaf_buf[1] = KeccakRole::WotsLeafPk as u8;
    buf0[1] = KeccakRole::WotsChainF as u8;
    buf1[..16].copy_from_slice(&buf0[..16]);
    buf1[16..16 + STD128_N].copy_from_slice(pk_seed);

    let chains_off = 8 + STD128_N;
    let mut c = 0usize;
    let mut sig_node_off = chains_off;
    let mut ep_off = 16 + STD128_N;
    while c < STD128_V {
        let step0 = digits[c] as usize;
        if step0 == STD128_W_STEPS {
            leaf_buf[ep_off..ep_off + STD128_N]
                .copy_from_slice(&sig[sig_node_off..sig_node_off + STD128_N]);
        } else {
            let c_le = (c as u32).to_le_bytes();
            buf0[8..12].copy_from_slice(&c_le);
            buf1[8..12].copy_from_slice(&c_le);
            buf0[16 + STD128_N..].copy_from_slice(&sig[sig_node_off..sig_node_off + STD128_N]);
            oracle.keccak256_chain_steps::<{ 16 + 2 * STD128_N }, { 16 + STD128_N }, STD128_N>(
                &mut buf0,
                &mut buf1,
                step0,
                STD128_W_STEPS,
                (&mut leaf_buf[ep_off..ep_off + STD128_N])
                    .try_into()
                    .unwrap(),
            );
        }
        sig_node_off = sig_node_off.wrapping_add(STD128_N);
        ep_off = ep_off.wrapping_add(STD128_N);
        c = c.wrapping_add(1);
    }

    let mut cur = [0u8; 32];
    oracle.keccak256_into(&leaf_buf, &mut cur);

    // Reuse prefix of `leaf_buf` as the 112-byte Merkle buffer (`pk_seed` already in `[16..48]`).
    let merkle_buf = &mut leaf_buf[..16 + 3 * STD128_N];
    merkle_buf[1] = KeccakRole::MerkleTree as u8;
    merkle_buf[4..8].copy_from_slice(&0u32.to_le_bytes());

    let mut auth_off = chains_off + STD128_V * STD128_N;
    let mut level = 0usize;
    while level < JORTS_KECCAK_TREE_HEIGHT {
        let sib = &sig[auth_off..auth_off + STD128_N];
        let parent_idx = leaf >> level.wrapping_add(1);
        merkle_buf[8..12].copy_from_slice(&(level as u32).to_le_bytes());
        merkle_buf[12..16].copy_from_slice(&parent_idx.to_le_bytes());
        if ((leaf >> level) & 1) == 0 {
            merkle_buf[16 + STD128_N..16 + 2 * STD128_N].copy_from_slice(&cur);
            merkle_buf[16 + 2 * STD128_N..].copy_from_slice(sib);
        } else {
            merkle_buf[16 + STD128_N..16 + 2 * STD128_N].copy_from_slice(sib);
            merkle_buf[16 + 2 * STD128_N..].copy_from_slice(&cur);
        }
        oracle.keccak256_into(merkle_buf, &mut cur);
        auth_off = auth_off.wrapping_add(STD128_N);
        level = level.wrapping_add(1);
    }

    if ct_eq_bytes(&cur, pk_root) {
        Some(leaf)
    } else {
        None
    }
}

/// Zero-heap `Standard128` 1-use `WOTS+C-Guard` verifier (`n=32, w=16, v=64, T=560, h=0`).
///
/// Separate `#[inline(never)]` frame (`< 2,500 B`) so its stack frame never overlaps with
/// [`verify_jorts_std128_wire`] on Solana SBF.
#[inline(never)]
pub fn verify_guard_std128_wire<H: Keccak256Oracle>(
    oracle: &H,
    pk_seed: &[u8; STD128_N],
    pk_root: &[u8; STD128_N],
    msg_digest: &[u8; 32],
    sig: &[u8; STD128_GUARD_SIG_BYTES],
) -> bool {
    let ctr = u32::from_le_bytes([sig[0], sig[1], sig[2], sig[3]]);
    if ctr >= STD128_MAX_GRIND {
        return false;
    }
    let salt = &sig[4..4 + STD128_N];

    // Reuse `leaf_buf` (`2,096 B`) for MsgBind (144 B) and WotsLeafPk (2,096 B).
    let mut leaf_buf = [0u8; 16 + STD128_N + STD128_V * STD128_N];
    leaf_buf[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Std128Guard,
        KeccakRole::MsgBind,
        0,
        0,
        0,
    ));
    leaf_buf[16..16 + STD128_N].copy_from_slice(pk_seed);
    leaf_buf[16 + STD128_N..16 + 2 * STD128_N].copy_from_slice(pk_root);
    leaf_buf[16 + 2 * STD128_N..16 + 3 * STD128_N].copy_from_slice(salt);
    leaf_buf[16 + 3 * STD128_N..16 + 3 * STD128_N + 32].copy_from_slice(msg_digest);

    let mut buf0 = [0u8; 16 + 2 * STD128_N];
    let mut buf1 = [0u8; 16 + 2 * STD128_N];
    buf0[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Std128Guard,
        KeccakRole::DigestGrind,
        0,
        0,
        ctr,
    ));
    buf0[16..16 + STD128_N].copy_from_slice(pk_seed);
    oracle.keccak256_into(
        &leaf_buf[..16 + 3 * STD128_N + 32],
        (&mut buf0[16 + STD128_N..]).try_into().unwrap(),
    );

    oracle.keccak256_into(&buf0, (&mut buf1[..32]).try_into().unwrap());
    let cw: &[u8; STD128_N] = (&buf1[..STD128_N]).try_into().unwrap();
    let mut digits = [0u8; STD128_V];
    if !extract_digits_std128(cw, &mut digits) {
        return false;
    }

    leaf_buf[1] = KeccakRole::WotsLeafPk as u8;
    buf0[1] = KeccakRole::WotsChainF as u8;
    buf1[..16].copy_from_slice(&buf0[..16]);
    buf1[16..16 + STD128_N].copy_from_slice(pk_seed);

    let chains_off = 4 + STD128_N;
    let mut c = 0usize;
    let mut sig_node_off = chains_off;
    let mut ep_off = 16 + STD128_N;
    while c < STD128_V {
        let step0 = digits[c] as usize;
        if step0 == STD128_W_STEPS {
            leaf_buf[ep_off..ep_off + STD128_N]
                .copy_from_slice(&sig[sig_node_off..sig_node_off + STD128_N]);
        } else {
            let c_le = (c as u32).to_le_bytes();
            buf0[8..12].copy_from_slice(&c_le);
            buf1[8..12].copy_from_slice(&c_le);
            buf0[16 + STD128_N..].copy_from_slice(&sig[sig_node_off..sig_node_off + STD128_N]);
            oracle.keccak256_chain_steps::<{ 16 + 2 * STD128_N }, { 16 + STD128_N }, STD128_N>(
                &mut buf0,
                &mut buf1,
                step0,
                STD128_W_STEPS,
                (&mut leaf_buf[ep_off..ep_off + STD128_N])
                    .try_into()
                    .unwrap(),
            );
        }
        sig_node_off = sig_node_off.wrapping_add(STD128_N);
        ep_off = ep_off.wrapping_add(STD128_N);
        c = c.wrapping_add(1);
    }

    let root = oracle.keccak256(&leaf_buf);
    ct_eq_bytes(&root, pk_root)
}

/// Zero-heap `Cat1-1TX` verifier (`n=16, w=16, v=32, T=240, h=10`).
#[inline(never)]
pub fn verify_jorts_cat1_wire<H: Keccak256Oracle>(
    oracle: &H,
    pk_seed: &[u8; CAT1_N],
    pk_root: &[u8; CAT1_N],
    msg_digest: &[u8; 32],
    sig: &[u8; CAT1_SIG_BYTES],
) -> Option<u32> {
    let leaf = u32::from_le_bytes([sig[0], sig[1], sig[2], sig[3]]);
    let ctr = u32::from_le_bytes([sig[4], sig[5], sig[6], sig[7]]);
    if (leaf as usize) >= JORTS_KECCAK_MAX_LEAVES || ctr >= CAT1_MAX_GRIND {
        return None;
    }
    let salt = &sig[8..8 + CAT1_N];

    // Single primary workspace (`544 B`) reused for MsgBind (96 B), WotsLeafPk (544 B), Merkle (64 B).
    let mut leaf_buf = [0u8; 16 + CAT1_N + CAT1_V * CAT1_N];
    leaf_buf[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Cat1_1TX,
        KeccakRole::MsgBind,
        leaf,
        0,
        0,
    ));
    leaf_buf[16..16 + CAT1_N].copy_from_slice(pk_seed);
    leaf_buf[16 + CAT1_N..16 + 2 * CAT1_N].copy_from_slice(pk_root);
    leaf_buf[16 + 2 * CAT1_N..16 + 3 * CAT1_N].copy_from_slice(salt);
    leaf_buf[16 + 3 * CAT1_N..16 + 3 * CAT1_N + 32].copy_from_slice(msg_digest);

    // Disjoint ping-pong buffers (`64 B` = `16 + N + 32`); `buf0` starts as `DigestGrind`.
    let mut buf0 = [0u8; 16 + CAT1_N + 32];
    let mut buf1 = [0u8; 16 + CAT1_N + 32];
    buf0[..16].copy_from_slice(&encode_keccak_adrs(
        JortsKeccakProfile::Cat1_1TX,
        KeccakRole::DigestGrind,
        leaf,
        0,
        ctr,
    ));
    buf0[16..16 + CAT1_N].copy_from_slice(pk_seed);
    oracle.keccak256_into(
        &leaf_buf[..16 + 3 * CAT1_N + 32],
        (&mut buf0[16 + CAT1_N..16 + CAT1_N + 32]).try_into().unwrap(),
    );

    oracle.keccak256_into(&buf0, (&mut buf1[..32]).try_into().unwrap());
    let cw: &[u8; CAT1_N] = (&buf1[..CAT1_N]).try_into().unwrap();
    let mut digits = [0u8; CAT1_V];
    if !extract_digits_cat1(cw, &mut digits) {
        return None;
    }

    leaf_buf[1] = KeccakRole::WotsLeafPk as u8;
    buf0[1] = KeccakRole::WotsChainF as u8;
    buf1[..16].copy_from_slice(&buf0[..16]);
    buf1[16..16 + CAT1_N].copy_from_slice(pk_seed);

    let chains_off = 8 + CAT1_N;
    let mut c = 0usize;
    let mut sig_node_off = chains_off;
    let mut ep_off = 16 + CAT1_N;
    while c < CAT1_V {
        let step0 = digits[c] as usize;
        if step0 == CAT1_W_STEPS {
            leaf_buf[ep_off..ep_off + CAT1_N]
                .copy_from_slice(&sig[sig_node_off..sig_node_off + CAT1_N]);
        } else {
            let c_le = (c as u32).to_le_bytes();
            buf0[8..12].copy_from_slice(&c_le);
            buf1[8..12].copy_from_slice(&c_le);
            buf0[16 + CAT1_N..16 + 2 * CAT1_N]
                .copy_from_slice(&sig[sig_node_off..sig_node_off + CAT1_N]);
            oracle.keccak256_chain_steps::<{ 16 + CAT1_N + 32 }, { 16 + CAT1_N }, CAT1_N>(
                &mut buf0,
                &mut buf1,
                step0,
                CAT1_W_STEPS,
                (&mut leaf_buf[ep_off..ep_off + CAT1_N]).try_into().unwrap(),
            );
        }
        sig_node_off = sig_node_off.wrapping_add(CAT1_N);
        ep_off = ep_off.wrapping_add(CAT1_N);
        c = c.wrapping_add(1);
    }

    let mut cur32 = [0u8; 32];
    oracle.keccak256_into(&leaf_buf, &mut cur32);

    let merkle_buf = &mut leaf_buf[..16 + 3 * CAT1_N];
    merkle_buf[1] = KeccakRole::MerkleTree as u8;
    merkle_buf[4..8].copy_from_slice(&0u32.to_le_bytes());

    let mut auth_off = chains_off + CAT1_V * CAT1_N;
    let mut level = 0usize;
    while level < JORTS_KECCAK_TREE_HEIGHT {
        let sib = &sig[auth_off..auth_off + CAT1_N];
        let parent_idx = leaf >> level.wrapping_add(1);
        merkle_buf[8..12].copy_from_slice(&(level as u32).to_le_bytes());
        merkle_buf[12..16].copy_from_slice(&parent_idx.to_le_bytes());
        if ((leaf >> level) & 1) == 0 {
            merkle_buf[16 + CAT1_N..16 + 2 * CAT1_N].copy_from_slice(&cur32[..CAT1_N]);
            merkle_buf[16 + 2 * CAT1_N..].copy_from_slice(sib);
        } else {
            merkle_buf[16 + CAT1_N..16 + 2 * CAT1_N].copy_from_slice(sib);
            merkle_buf[16 + 2 * CAT1_N..].copy_from_slice(&cur32[..CAT1_N]);
        }
        oracle.keccak256_into(merkle_buf, &mut cur32);
        auth_off = auth_off.wrapping_add(CAT1_N);
        level = level.wrapping_add(1);
    }

    if ct_eq_bytes(&cur32[..CAT1_N], pk_root) {
        Some(leaf)
    } else {
        None
    }
}

/// Dispatch wire verification across any [`JortsKeccakProfile`] (`0 B` heap).
pub fn verify_jorts_keccak_wire<H: Keccak256Oracle>(
    oracle: &H,
    profile: JortsKeccakProfile,
    pk_bytes: &[u8],
    msg_digest: &[u8; 32],
    sig_bytes: &[u8],
) -> Option<u32> {
    match profile {
        JortsKeccakProfile::Ev80_1TX => {
            if pk_bytes.len() != EV80_PK_BYTES || sig_bytes.len() != EV80_SIG_BYTES {
                return None;
            }
            let pk_seed: &[u8; EV80_N] = pk_bytes[..EV80_N].try_into().ok()?;
            let pk_root: &[u8; EV80_N] = pk_bytes[EV80_N..].try_into().ok()?;
            let sig: &[u8; EV80_SIG_BYTES] = sig_bytes.try_into().ok()?;
            verify_jorts_ev80_wire(oracle, pk_seed, pk_root, msg_digest, sig)
        }
        JortsKeccakProfile::Std128Jorts => {
            if pk_bytes.len() != STD128_PK_BYTES || sig_bytes.len() != STD128_JORTS_SIG_BYTES {
                return None;
            }
            let pk_seed: &[u8; STD128_N] = pk_bytes[..STD128_N].try_into().ok()?;
            let pk_root: &[u8; STD128_N] = pk_bytes[STD128_N..].try_into().ok()?;
            let sig: &[u8; STD128_JORTS_SIG_BYTES] = sig_bytes.try_into().ok()?;
            verify_jorts_std128_wire(oracle, pk_seed, pk_root, msg_digest, sig)
        }
        JortsKeccakProfile::Std128Guard => {
            if pk_bytes.len() != STD128_PK_BYTES || sig_bytes.len() != STD128_GUARD_SIG_BYTES {
                return None;
            }
            let pk_seed: &[u8; STD128_N] = pk_bytes[..STD128_N].try_into().ok()?;
            let pk_root: &[u8; STD128_N] = pk_bytes[STD128_N..].try_into().ok()?;
            let sig: &[u8; STD128_GUARD_SIG_BYTES] = sig_bytes.try_into().ok()?;
            verify_guard_std128_wire(oracle, pk_seed, pk_root, msg_digest, sig).then_some(0)
        }
        JortsKeccakProfile::Cat1_1TX => {
            if pk_bytes.len() != CAT1_PK_BYTES || sig_bytes.len() != CAT1_SIG_BYTES {
                return None;
            }
            let pk_seed: &[u8; CAT1_N] = pk_bytes[..CAT1_N].try_into().ok()?;
            let pk_root: &[u8; CAT1_N] = pk_bytes[CAT1_N..].try_into().ok()?;
            let sig: &[u8; CAT1_SIG_BYTES] = sig_bytes.try_into().ok()?;
            verify_jorts_cat1_wire(oracle, pk_seed, pk_root, msg_digest, sig)
        }
    }
}

// ============================================================================
// 4. Host Types, 4-Way SIMD Grinder, Merkle Builder & 1-Use `WOTS+C-Guard`
// ============================================================================

/// Public key for any [`JortsKeccakProfile`] (`pk_seed[n] || pk_root[n]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsKeccakPublicKey {
    pub profile: JortsKeccakProfile,
    pub pk_seed: Vec<u8>,
    pub pk_root: Vec<u8>,
}

impl JortsKeccakPublicKey {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.profile.pk_bytes());
        out.extend_from_slice(&self.pk_seed);
        out.extend_from_slice(&self.pk_root);
        out
    }

    pub fn from_bytes(profile: JortsKeccakProfile, raw: &[u8]) -> Option<Self> {
        let n = profile.n();
        if raw.len() != 2 * n {
            return None;
        }
        Some(Self {
            profile,
            pk_seed: raw[..n].to_vec(),
            pk_root: raw[n..].to_vec(),
        })
    }
}

/// Public Merkle tree material for a [`JortsKeccakPublicKey`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsKeccakKeyMaterial {
    pub pk: JortsKeccakPublicKey,
    pub active_leaves: usize,
    /// `levels[0]` are the `2^h` leaves (`n` bytes each), `levels[h][0]` is `pk_root`.
    pub levels: Vec<Vec<Vec<u8>>>,
}

impl JortsKeccakKeyMaterial {
    /// Bottom-up authentication path (`auth[0]` is leaf sibling, `auth[h-1]` is top sibling).
    pub fn auth_path(&self, leaf: usize) -> Vec<Vec<u8>> {
        let h = self.pk.profile.height();
        (0..h)
            .map(|level| self.levels[level][(leaf >> level) ^ 1].clone())
            .collect()
    }
}

/// Decoded signature for any [`JortsKeccakProfile`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsKeccakSig {
    pub profile: JortsKeccakProfile,
    pub leaf: u32,
    pub ctr: u32,
    pub retry_salt: Vec<u8>,
    pub chains: Vec<Vec<u8>>,
    pub auth: Vec<Vec<u8>>,
}

impl JortsKeccakSig {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.profile.sig_bytes());
        if self.profile.height() > 0 {
            out.extend_from_slice(&self.leaf.to_le_bytes());
        }
        out.extend_from_slice(&self.ctr.to_le_bytes());
        out.extend_from_slice(&self.retry_salt);
        for c in &self.chains {
            out.extend_from_slice(c);
        }
        for a in &self.auth {
            out.extend_from_slice(a);
        }
        debug_assert_eq!(out.len(), self.profile.sig_bytes());
        out
    }
}

/// Errors returned by `JortsKeccak256` threshold signers and guards.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum JortsKeccakError {
    InvalidParameters,
    EpochOutOfRange,
    GrindExhausted,
    NotStaged,
    Engine(Rss256Error),
    Latch(BeltLatchError),
    SelfCheckFailed,
    NotEnoughSigners { have: usize, need: usize },
    DuplicateParty(usize),
    PartyOutOfRange(usize),
    QuorumTooSmall { q: usize, n: usize, f: usize },
    EndpointMismatch { chain: usize },
    /// One or more signers presented share openings that failed per-share commitment
    /// verification, leaving fewer than `t` honest signers. `blamed` contains the sorted
    /// zero-based party IDs that submitted corrupted shares.
    CorruptedShares { blamed: Vec<usize> },
    GuardAlreadyUsed,
}

impl From<Rss256Error> for JortsKeccakError {
    fn from(e: Rss256Error) -> Self {
        Self::Engine(e)
    }
}

impl From<BeltLatchError> for JortsKeccakError {
    fn from(e: BeltLatchError) -> Self {
        Self::Latch(e)
    }
}

impl fmt::Display for JortsKeccakError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl core::error::Error for JortsKeccakError {}

/// Single-block `Keccak-256` (`0x01` pad, rate 136) helper returning `Trunc_n`.
fn keccak_trunc(n: usize, data: &[u8]) -> Vec<u8> {
    host_keccak256(data)[..n].to_vec()
}

/// Deterministic public unassigned leaf digest (`active_leaves..2^h`).
pub fn unassigned_leaf_digest(profile: JortsKeccakProfile, pk_seed: &[u8], leaf: u32) -> Vec<u8> {
    let n = profile.n();
    let mut buf = Vec::with_capacity(16 + n);
    buf.extend_from_slice(&encode_keccak_adrs(
        profile,
        KeccakRole::UnassignedLeaf,
        leaf,
        0,
        0,
    ));
    buf.extend_from_slice(pk_seed);
    keccak_trunc(n, &buf)
}

/// Compress `v` chain endpoints into a leaf digest using a single `Keccak-256` call.
pub fn compress_wots_leaf(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    leaf: u32,
    endpoints: &[Vec<u8>],
) -> Vec<u8> {
    let n = profile.n();
    let mut buf = Vec::with_capacity(16 + n + endpoints.len() * n);
    buf.extend_from_slice(&encode_keccak_adrs(
        profile,
        KeccakRole::WotsLeafPk,
        leaf,
        0,
        0,
    ));
    buf.extend_from_slice(pk_seed);
    for ep in endpoints {
        buf.extend_from_slice(&ep[..n]);
    }
    keccak_trunc(n, &buf)
}

/// Build full height-`h` Merkle tree levels from `active_leaves` real leaves + deterministic
/// unassigned leaves up to `2^h`.
pub fn build_merkle_material(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    active: Vec<Vec<u8>>,
) -> JortsKeccakKeyMaterial {
    let n = profile.n();
    let h = profile.height();
    let cap = profile.capacity();
    let active_leaves = active.len();
    let mut level0 = active;
    level0.reserve(cap.saturating_sub(active_leaves));
    for idx in active_leaves..cap {
        level0.push(unassigned_leaf_digest(profile, pk_seed, idx as u32));
    }
    let mut levels = Vec::with_capacity(h + 1);
    levels.push(level0);
    let mut buf = vec![0u8; 16 + 3 * n];
    buf[16..16 + n].copy_from_slice(pk_seed);
    for lvl in 0..h {
        let prev = &levels[lvl];
        let next_len = prev.len() / 2;
        let mut next = Vec::with_capacity(next_len);
        for parent in 0..next_len {
            buf[..16].copy_from_slice(&encode_keccak_adrs(
                profile,
                KeccakRole::MerkleTree,
                0,
                lvl as u32,
                parent as u32,
            ));
            buf[16 + n..16 + 2 * n].copy_from_slice(&prev[2 * parent]);
            buf[16 + 2 * n..].copy_from_slice(&prev[2 * parent + 1]);
            next.push(keccak_trunc(n, &buf));
        }
        levels.push(next);
    }
    let pk_root = levels[h][0].clone();
    JortsKeccakKeyMaterial {
        pk: JortsKeccakPublicKey {
            profile,
            pk_seed: pk_seed.to_vec(),
            pk_root,
        },
        active_leaves,
        levels,
    }
}

/// 4-way SIMD `Keccak-256` (`0x01` pad, rate 136) target-sum digit grinder.
pub struct KeccakDigestGrinder {
    profile: JortsKeccakProfile,
    base: [u64; 25],
}

impl KeccakDigestGrinder {
    pub fn new(
        pk: &JortsKeccakPublicKey,
        leaf: u32,
        retry_salt: &[u8],
        msg_digest: &[u8; 32],
    ) -> Self {
        let profile = pk.profile;
        let n = profile.n();
        let mut bind_buf = Vec::with_capacity(16 + 3 * n + 32);
        bind_buf.extend_from_slice(&encode_keccak_adrs(
            profile,
            KeccakRole::MsgBind,
            leaf,
            0,
            0,
        ));
        bind_buf.extend_from_slice(&pk.pk_seed);
        bind_buf.extend_from_slice(&pk.pk_root);
        bind_buf.extend_from_slice(&retry_salt[..n]);
        bind_buf.extend_from_slice(msg_digest);
        let bind = host_keccak256(&bind_buf);

        // Single rate block: `A(DigestGrind, leaf, 0, ctr=0)[16] || pk_seed[n] || bind[32] || 0x01 ... 0x80`.
        let mut block = [0u8; SHAKE256_RATE_BYTES];
        block[..16].copy_from_slice(&encode_keccak_adrs(
            profile,
            KeccakRole::DigestGrind,
            leaf,
            0,
            0,
        ));
        block[16..16 + n].copy_from_slice(&pk.pk_seed);
        block[16 + n..16 + n + 32].copy_from_slice(&bind);
        block[16 + n + 32] = 0x01;
        block[SHAKE256_RATE_BYTES - 1] ^= 0x80;

        let mut base = [0u64; 25];
        for (i, word) in base.iter_mut().take(17).enumerate() {
            let off = 8 * i;
            *word = u64::from_le_bytes([
                block[off],
                block[off + 1],
                block[off + 2],
                block[off + 3],
                block[off + 4],
                block[off + 5],
                block[off + 6],
                block[off + 7],
            ]);
        }
        Self { profile, base }
    }

    #[inline]
    fn hash4(&self, ctr: u32) -> [[u8; 32]; 4] {
        let mut st = KeccakState4x::default();
        for (lane, row) in st.0.iter_mut().enumerate() {
            *row = [self.base[lane]; 4];
        }
        // `ctr` sits at bytes `12..16`, which is the upper 32 bits of lane 1!
        for i in 0..4 {
            let c = ctr.wrapping_add(i as u32);
            st.0[1][i] ^= (c as u64) << 32;
        }
        qsag_asm::keccak_f1600_x4(&mut st);
        core::array::from_fn(|i| {
            let mut out = [0u8; 32];
            for l in 0..4 {
                out[8 * l..8 * l + 8].copy_from_slice(&st.0[l][i].to_le_bytes());
            }
            out
        })
    }

    fn try_digits(&self, hash: &[u8; 32]) -> Option<Vec<u8>> {
        match self.profile {
            JortsKeccakProfile::Ev80_1TX => {
                let mut cw = [0u8; EV80_N];
                cw.copy_from_slice(&hash[..EV80_N]);
                let mut d = [0u8; EV80_V];
                extract_digits_ev80(&cw, &mut d).then(|| d.to_vec())
            }
            JortsKeccakProfile::Std128Jorts | JortsKeccakProfile::Std128Guard => {
                let mut d = [0u8; STD128_V];
                extract_digits_std128(hash, &mut d).then(|| d.to_vec())
            }
            JortsKeccakProfile::Cat1_1TX => {
                let mut cw = [0u8; CAT1_N];
                cw.copy_from_slice(&hash[..CAT1_N]);
                let mut d = [0u8; CAT1_V];
                extract_digits_cat1(&cw, &mut d).then(|| d.to_vec())
            }
        }
    }

    /// Find the smallest counter `< max_grind` hitting the profile's target sum.
    pub fn grind(&self) -> Option<(u32, Vec<u8>)> {
        let max_grind = self.profile.max_grind();
        let mut ctr = 0u32;
        while ctr < max_grind {
            let hashes = self.hash4(ctr);
            for (i, h) in hashes.iter().enumerate() {
                let c = ctr.wrapping_add(i as u32);
                if c < max_grind {
                    if let Some(digits) = self.try_digits(h) {
                        return Some((c, digits));
                    }
                }
            }
            ctr = ctr.saturating_add(4);
        }
        None
    }
}

/// Single-party chain base (`WotsPrf`) and forward chain step (`WotsChainF`).
fn ref_wots_base(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    sk_seed: &[u8; 32],
    leaf: u32,
    chain: u32,
) -> Vec<u8> {
    let n = profile.n();
    let mut buf = [0u8; 16 + 32 + 32];
    let len = 16 + n + 32;
    buf[..16].copy_from_slice(&encode_keccak_adrs(
        profile,
        KeccakRole::WotsPrf,
        leaf,
        chain,
        0,
    ));
    buf[16..16 + n].copy_from_slice(pk_seed);
    buf[16 + n..len].copy_from_slice(sk_seed);
    let out = keccak_trunc(n, &buf[..len]);
    wipe_bytes(&mut buf);
    out
}

pub fn keccak_chain_steps(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    leaf: u32,
    chain: u32,
    start_step: usize,
    steps: usize,
    start_node: &[u8],
) -> Vec<u8> {
    let n = profile.n();
    let len = 16 + 2 * n;
    let mut buf = [0u8; 16 + 64];
    buf[..16].copy_from_slice(&encode_keccak_adrs(
        profile,
        KeccakRole::WotsChainF,
        leaf,
        chain,
        0,
    ));
    buf[16..16 + n].copy_from_slice(pk_seed);
    buf[16 + n..len].copy_from_slice(&start_node[..n]);
    for s in 0..steps {
        buf[12..16].copy_from_slice(&((start_step + s) as u32).to_le_bytes());
        let h = host_keccak256(&buf[..len]);
        buf[16 + n..len].copy_from_slice(&h[..n]);
    }
    let out = buf[16 + n..len].to_vec();
    wipe_bytes(&mut buf);
    out
}

/// Independent 1-use `WOTS+C-Guard` (`Std128Guard`, `h=0`, `2,084 B` signature) for Standard128 dual-auth.
pub struct WotsGuardStd128Key {
    sk_seed: SecretBuffer<[u8; 32]>,
    pub pk: JortsKeccakPublicKey,
    used: bool,
}

impl WotsGuardStd128Key {
    pub fn keygen(sk_seed: [u8; 32], pk_seed: [u8; STD128_N]) -> Self {
        let profile = JortsKeccakProfile::Std128Guard;
        let endpoints: Vec<Vec<u8>> = (0..STD128_V as u32)
            .map(|c| {
                let base = ref_wots_base(profile, &pk_seed, &sk_seed, 0, c);
                keccak_chain_steps(profile, &pk_seed, 0, c, 0, STD128_W_STEPS, &base)
            })
            .collect();
        let pk_root = compress_wots_leaf(profile, &pk_seed, 0, &endpoints);
        Self {
            sk_seed: SecretBuffer(sk_seed),
            pk: JortsKeccakPublicKey {
                profile,
                pk_seed: pk_seed.to_vec(),
                pk_root,
            },
            used: false,
        }
    }

    /// Sign `msg_digest` once and permanently consume the guard key in memory.
    pub fn sign_once(
        &mut self,
        msg_digest: &[u8; 32],
        retry_salt: [u8; STD128_N],
    ) -> Result<JortsKeccakSig, JortsKeccakError> {
        if self.used {
            return Err(JortsKeccakError::GuardAlreadyUsed);
        }
        let profile = JortsKeccakProfile::Std128Guard;
        let (ctr, digits) = KeccakDigestGrinder::new(&self.pk, 0, &retry_salt, msg_digest)
            .grind()
            .ok_or(JortsKeccakError::GrindExhausted)?;
        let chains: Vec<Vec<u8>> = (0..STD128_V)
            .map(|c| {
                let base = ref_wots_base(profile, &self.pk.pk_seed, &self.sk_seed.0, 0, c as u32);
                keccak_chain_steps(
                    profile,
                    &self.pk.pk_seed,
                    0,
                    c as u32,
                    0,
                    usize::from(digits[c]),
                    &base,
                )
            })
            .collect();
        self.used = true;
        wipe_bytes32(&mut self.sk_seed.0);
        let sig = JortsKeccakSig {
            profile,
            leaf: 0,
            ctr,
            retry_salt: retry_salt.to_vec(),
            chains,
            auth: Vec::new(),
        };
        let raw = sig.to_bytes();
        if verify_jorts_keccak_wire(
            &HostKeccak256,
            profile,
            &self.pk.to_bytes(),
            msg_digest,
            &raw,
        )
        .is_none()
        {
            return Err(JortsKeccakError::SelfCheckFailed);
        }
        Ok(sig)
    }
}

/// Single-party reference keygen for KAT cross-checking against MPC keygen.
pub fn jorts_keccak_reference_keygen(
    profile: JortsKeccakProfile,
    sk_seed: &[u8; 32],
    pk_seed: &[u8],
    active_leaves: usize,
) -> JortsKeccakKeyMaterial {
    let leaves: Vec<Vec<u8>> = (0..active_leaves as u32)
        .map(|leaf| {
            let endpoints: Vec<Vec<u8>> = (0..profile.chains() as u32)
                .map(|c| {
                    let base = ref_wots_base(profile, pk_seed, sk_seed, leaf, c);
                    keccak_chain_steps(profile, pk_seed, leaf, c, 0, profile.w_steps(), &base)
                })
                .collect();
            compress_wots_leaf(profile, pk_seed, leaf, &endpoints)
        })
        .collect();
    build_merkle_material(profile, pk_seed, leaves)
}

/// Single-party reference `Everyday80-1TX` signature of `msg_digest` with one-time `leaf` of the
/// key [`jorts_keccak_reference_keygen`] made from `sk_seed`, checked with
/// [`verify_jorts_ev80_wire`] before it is returned. The caller never signs two digests with one
/// leaf.
pub fn jorts_ev80_reference_sign(
    key: &JortsKeccakKeyMaterial,
    sk_seed: &[u8; 32],
    leaf: u32,
    msg_digest: &[u8; 32],
    retry_salt: [u8; EV80_N],
) -> Result<[u8; EV80_SIG_BYTES], JortsKeccakError> {
    let profile = key.pk.profile;
    if profile != JortsKeccakProfile::Ev80_1TX || leaf as usize >= key.active_leaves {
        return Err(JortsKeccakError::InvalidParameters);
    }
    let (ctr, digits) = KeccakDigestGrinder::new(&key.pk, leaf, &retry_salt, msg_digest)
        .grind()
        .ok_or(JortsKeccakError::GrindExhausted)?;
    let chains = (0..EV80_V)
        .map(|c| {
            let base = ref_wots_base(profile, &key.pk.pk_seed, sk_seed, leaf, c as u32);
            keccak_chain_steps(profile, &key.pk.pk_seed, leaf, c as u32, 0, usize::from(digits[c]), &base)
        })
        .collect();
    let sig = JortsKeccakSig {
        profile,
        leaf,
        ctr,
        retry_salt: retry_salt.to_vec(),
        chains,
        auth: key.auth_path(leaf as usize),
    };
    let mut out = [0u8; EV80_SIG_BYTES];
    out.copy_from_slice(&sig.to_bytes());
    let (Ok(pk_seed), Ok(pk_root)) = (
        <&[u8; EV80_N]>::try_from(&key.pk.pk_seed[..]),
        <&[u8; EV80_N]>::try_from(&key.pk.pk_root[..]),
    ) else {
        return Err(JortsKeccakError::InvalidParameters);
    };
    if verify_jorts_ev80_wire(&HostKeccak256, pk_seed, pk_root, msg_digest, &out) != Some(leaf) {
        return Err(JortsKeccakError::SelfCheckFailed);
    }
    Ok(out)
}

// ============================================================================
// 5. Real 2-of-3 Cut-the-Hash MPC on `Rss256Engine` (Mode 3A & Mode 3B Window)
// ============================================================================

/// Zero initial sponge state for raw `Keccak-256` (`0x01` pad, no cSHAKE customization).
const KECCAK256_ZERO_MIDSTATE: [u64; 25] = [0u64; 25];

/// Single-block public frame for `WotsPrf`: `A[16] || pk_seed[n] || 0[32] || 0x01 ... 0x80`.
fn keccak_prf_mpc_frame(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    leaf: u32,
    chain: u32,
) -> [u8; SHAKE256_RATE_BYTES] {
    let n = profile.n();
    let mut frame = [0u8; SHAKE256_RATE_BYTES];
    frame[..16].copy_from_slice(&encode_keccak_adrs(
        profile,
        KeccakRole::WotsPrf,
        leaf,
        chain,
        0,
    ));
    frame[16..16 + n].copy_from_slice(&pk_seed[..n]);
    frame[16 + n + 32] = 0x01;
    frame[SHAKE256_RATE_BYTES - 1] ^= 0x80;
    frame
}

/// Single-block public frame for `WotsChainF`: `A[16] || pk_seed[n] || 0[n] || 0x01 ... 0x80`.
fn keccak_chain_mpc_frame(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    leaf: u32,
    chain: u32,
    step: u32,
) -> [u8; SHAKE256_RATE_BYTES] {
    let n = profile.n();
    let mut frame = [0u8; SHAKE256_RATE_BYTES];
    frame[..16].copy_from_slice(&encode_keccak_adrs(
        profile,
        KeccakRole::WotsChainF,
        leaf,
        chain,
        step,
    ));
    frame[16..16 + n].copy_from_slice(&pk_seed[..n]);
    frame[16 + 2 * n] = 0x01;
    frame[SHAKE256_RATE_BYTES - 1] ^= 0x80;
    frame
}

/// Shared level-by-level `Keccak-256` WOTS+C sweep on the 256-lane replicated engine.
pub struct JortsKeccakSweep {
    profile: JortsKeccakProfile,
    lane_count: usize,
    pos: Vec<Vec<SharedDigest256>>,
}

impl JortsKeccakSweep {
    /// Evaluate every `(leaf, chain)` pair in `lanes` up to `max_steps` under 2-of-3 RSS MPC.
    pub fn evaluate(
        engine: &mut Rss256Engine,
        profile: JortsKeccakProfile,
        pk_seed: &[u8],
        lanes: &[(u32, u32)],
        max_steps: usize,
    ) -> Result<Self, Rss256Error> {
        let n = profile.n();
        if lanes.is_empty() || pk_seed.len() != n || max_steps > profile.w_steps() {
            return Err(Rss256Error::InvalidParameters);
        }
        let mut pos: Vec<Vec<SharedDigest256>> = Vec::new();
        engine.mark_sequential_level();
        for chunk in lanes.chunks(LANES) {
            let frames: Vec<[u8; SHAKE256_RATE_BYTES]> = chunk
                .iter()
                .map(|&(leaf, chain)| keccak_prf_mpc_frame(profile, pk_seed, leaf, chain))
                .collect();
            let mut st = SharedState256::from_public_frames(&KECCAK256_ZERO_MIDSTATE, &frames)?;
            st.xor_shared_key(
                16 + n,
                engine.sk_seed_slots(),
                &active_lane_mask(chunk.len()),
            )?;
            engine.permute(&mut st, chunk.len())?;
            pos.push(vec![st.digest()]);
        }
        for step in 0..max_steps {
            engine.mark_sequential_level();
            for (wave, chunk) in lanes.chunks(LANES).enumerate() {
                let frames: Vec<[u8; SHAKE256_RATE_BYTES]> = chunk
                    .iter()
                    .map(|&(leaf, chain)| {
                        keccak_chain_mpc_frame(profile, pk_seed, leaf, chain, step as u32)
                    })
                    .collect();
                let mut st = SharedState256::from_public_frames(&KECCAK256_ZERO_MIDSTATE, &frames)?;
                st.xor_shared_digest_prefix(16 + n, n, &pos[wave][step])?;
                engine.permute(&mut st, chunk.len())?;
                pos[wave].push(st.digest());
            }
        }
        Ok(Self {
            profile,
            lane_count: lanes.len(),
            pos,
        })
    }

    /// Open `Trunc_n` bytes for each `(lane, position)` pick after the barrier check has passed.
    pub fn open_positions(
        &self,
        engine: &mut Rss256Engine,
        picks: &[(usize, u8)],
    ) -> Result<Vec<Vec<u8>>, Rss256Error> {
        let n = self.profile.n();
        let mut out = vec![vec![0u8; n]; picks.len()];
        let mut groups: Vec<(usize, u8, Plane, Vec<usize>)> = Vec::new();
        for (i, &(lane, position)) in picks.iter().enumerate() {
            let wave = lane / LANES;
            if lane >= self.lane_count || usize::from(position) >= self.pos[wave].len() {
                return Err(Rss256Error::InvalidParameters);
            }
            let in_wave = lane % LANES;
            let slot = match groups.iter().position(|g| g.0 == wave && g.1 == position) {
                Some(idx) => idx,
                None => {
                    groups.push((wave, position, [0u64; 4], Vec::new()));
                    groups.len() - 1
                }
            };
            groups[slot].2[in_wave / 64] |= 1u64 << (in_wave % 64);
            groups[slot].3.push(i);
        }
        for (wave, position, mask, members) in groups {
            let opened =
                engine.open_digests(&self.pos[wave][usize::from(position)], &mask, LANES)?;
            for i in members {
                out[i].copy_from_slice(&opened[picks[i].0 % LANES][..n]);
            }
        }
        Ok(out)
    }

    pub fn wipe_lanes(&mut self, lanes: core::ops::Range<usize>) {
        let zero = SharedDigest256::zeroed();
        for lane in lanes {
            let mut mask = [0u64; 4];
            mask[(lane % LANES) / 64] = 1u64 << (lane % 64);
            for digest in &mut self.pos[lane / LANES] {
                digest.assign_masked(&zero, &mask);
            }
        }
    }
}

/// Distributed 2-of-3 RSS Cut-the-Hash key generation over `active_leaves` (`1..=1024`).
///
/// Zero secret reconstruction: evaluates every chain under `Rss256Engine`, verifies the active
/// multiplication proof barrier, and opens only the public chain endpoints `y^(w-1)`.
pub fn jorts_keccak_keygen_mpc(
    engine: &mut Rss256Engine,
    profile: JortsKeccakProfile,
    active_leaves: usize,
) -> Result<JortsKeccakKeyMaterial, JortsKeccakError> {
    if profile.height() == 0 || active_leaves == 0 || active_leaves > profile.capacity() {
        return Err(JortsKeccakError::InvalidParameters);
    }
    let pk_seed_full = engine.pk_seed();
    let pk_seed = &pk_seed_full[..profile.n()];
    let chains = profile.chains();
    let mut lanes = Vec::with_capacity(active_leaves * chains);
    for leaf in 0..active_leaves as u32 {
        for c in 0..chains as u32 {
            lanes.push((leaf, c));
        }
    }
    let sweep = JortsKeccakSweep::evaluate(engine, profile, pk_seed, &lanes, profile.w_steps())?;
    engine.check()?;
    engine.mark_open_round();
    let picks: Vec<(usize, u8)> = (0..lanes.len())
        .map(|l| (l, profile.w_steps() as u8))
        .collect();
    let endpoints = sweep.open_positions(engine, &picks)?;
    let leaves: Vec<Vec<u8>> = endpoints
        .chunks_exact(chains)
        .enumerate()
        .map(|(leaf, eps)| compress_wots_leaf(profile, pk_seed, leaf as u32, eps))
        .collect();
    Ok(build_merkle_material(profile, pk_seed, leaves))
}

struct StagedKeccakWindow {
    first_epoch: u64,
    spent: Vec<bool>,
    sweep: JortsKeccakSweep,
}

fn echo_mac_keys_keccak(
    pk: &JortsKeccakPublicKey,
    share: &RssKeyShare256,
) -> Result<EchoMacKeys, JortsKeccakError> {
    let p = share.party_id;
    if p >= 3 {
        return Err(JortsKeccakError::InvalidParameters);
    }
    let (next, prev) = ((p + 1) % 3, (p + 2) % 3);
    let mut context = Vec::with_capacity(1 + pk.pk_seed.len() + pk.pk_root.len());
    context.push(pk.profile.id());
    context.extend_from_slice(&pk.pk_seed);
    context.extend_from_slice(&pk.pk_root);
    let (seed_primary, seed_secondary) = share.sk_seed_shares();
    let (prf_primary, prf_secondary) = share.sk_prf_shares();
    let with_next = derive_echo_mac_key(&context, p, next, &[seed_secondary, prf_secondary]);
    let with_prev = derive_echo_mac_key(&context, p, prev, &[seed_primary, prf_primary]);
    Ok(EchoMacKeys::new(p, with_next, with_prev)?)
}

/// 2-of-3 Cut-the-Hash threshold `JortsKeccak256` signer on `Rss256Engine` with durable
/// `BeltLatch` echoes and both `Mode 3A` (online) and `Mode 3B` (rolling window) signing.
pub struct JortsKeccakRssSigner<W: DurableWal> {
    key: JortsKeccakKeyMaterial,
    latches: [BeltLatch<W>; 3],
    windows: Vec<StagedKeccakWindow>,
}

impl<W: DurableWal> JortsKeccakRssSigner<W> {
    pub fn new(
        key: JortsKeccakKeyMaterial,
        wals: [W; 3],
        shares: &[RssKeyShare256; 3],
    ) -> Result<Self, JortsKeccakError> {
        let profile = key.pk.profile;
        if profile.height() == 0 {
            return Err(JortsKeccakError::InvalidParameters);
        }
        for (p, share) in shares.iter().enumerate() {
            if share.party_id != p || share.pk_seed[..profile.n()] != key.pk.pk_seed[..] {
                return Err(JortsKeccakError::InvalidParameters);
            }
        }
        let [w0, w1, w2] = wals;
        let recover = |wal: W, share: &RssKeyShare256| -> Result<BeltLatch<W>, JortsKeccakError> {
            let keys = echo_mac_keys_keccak(&key.pk, share)?;
            Ok(BeltLatch::recover_with_echo_keys(wal, profile.height(), keys)?)
        };
        let latches = [
            recover(w0, &shares[0])?,
            recover(w1, &shares[1])?,
            recover(w2, &shares[2])?,
        ];
        Ok(Self {
            key,
            latches,
            windows: Vec::new(),
        })
    }

    pub fn public_key(&self) -> &JortsKeccakPublicKey {
        &self.key.pk
    }

    /// Mode 3B background preparation: evaluate and verify `count` leaves in RAM.
    pub fn stage_window(
        &mut self,
        engine: &mut Rss256Engine,
        first_epoch: u64,
        count: usize,
    ) -> Result<(), JortsKeccakError> {
        let profile = self.key.pk.profile;
        let end = first_epoch
            .checked_add(count as u64)
            .ok_or(JortsKeccakError::EpochOutOfRange)?;
        if count == 0 || (end as usize) > self.key.active_leaves {
            return Err(JortsKeccakError::EpochOutOfRange);
        }
        let chains = profile.chains();
        let mut lanes = Vec::with_capacity(count * chains);
        for epoch in first_epoch..end {
            for c in 0..chains as u32 {
                lanes.push((epoch as u32, c));
            }
        }
        let sweep = JortsKeccakSweep::evaluate(
            engine,
            profile,
            &self.key.pk.pk_seed,
            &lanes,
            profile.w_steps(),
        )?;
        engine.check()?;
        self.windows.push(StagedKeccakWindow {
            first_epoch,
            spent: vec![false; count],
            sweep,
        });
        Ok(())
    }

    fn latch_epoch(
        &mut self,
        engine: &mut Rss256Engine,
        epoch: u64,
        msg_digest: &[u8; 32],
    ) -> Result<(u32, BeltLatchRecord, [OpenPermit; 3]), JortsKeccakError> {
        if (epoch as usize) >= self.key.active_leaves {
            return Err(JortsKeccakError::EpochOutOfRange);
        }
        let mut persisted = [None; 3];
        for (slot, latch) in persisted.iter_mut().zip(self.latches.iter()) {
            *slot = latch.latched_salt(epoch, msg_digest)?;
        }
        let salt32 = match persisted {
            [Some(a), Some(b), Some(c)] if a == b && b == c => a,
            [None, None, None] => {
                let mut binding = [0u8; 32];
                binding[..8].copy_from_slice(&epoch.to_be_bytes());
                binding[8..].copy_from_slice(&msg_digest[..24]);
                engine.joint_coin(SALT_COIN_LABEL, &binding)?
            }
            _ => return Err(BeltLatchError::RetrySaltUnavailable.into()),
        };
        let n = self.key.pk.profile.n();
        let (ctr, digits) =
            KeccakDigestGrinder::new(&self.key.pk, epoch as u32, &salt32[..n], msg_digest)
                .grind()
                .ok_or(JortsKeccakError::GrindExhausted)?;
        for latch in &mut self.latches {
            latch.bind(epoch, msg_digest, &salt32, &digits)?;
        }
        let mut echoes = Vec::with_capacity(6);
        for (p, latch) in self.latches.iter().enumerate() {
            for receiver in (0..3).filter(|r| *r != p) {
                echoes.push(latch.echo_for(receiver)?);
            }
        }
        engine.charge_broadcast(ECHO_WIRE_BYTES, 1);
        let p0 = self.latches[0].verify_peer_echoes(&echoes)?;
        let p1 = self.latches[1].verify_peer_echoes(&echoes)?;
        let p2 = self.latches[2].verify_peer_echoes(&echoes)?;
        let rec = self.latches[0]
            .in_flight()
            .cloned()
            .ok_or(BeltLatchError::NothingBound)?;
        Ok((ctr, rec, [p0, p1, p2]))
    }

    fn assemble(
        &self,
        engine: &mut Rss256Engine,
        sweep: &JortsKeccakSweep,
        first_lane: usize,
        ctr: u32,
        rec: &BeltLatchRecord,
        permits: &[OpenPermit; 3],
        msg_digest: &[u8; 32],
    ) -> Result<JortsKeccakSig, JortsKeccakError> {
        permits_authorise(permits, rec)?;
        let profile = self.key.pk.profile;
        let n = profile.n();
        let picks: Vec<(usize, u8)> = rec
            .target_sum_digits
            .iter()
            .enumerate()
            .map(|(c, d)| (first_lane + c, *d))
            .collect();
        engine.mark_open_round();
        let chains = sweep.open_positions(engine, &picks)?;
        let sig = JortsKeccakSig {
            profile,
            leaf: rec.epoch as u32,
            ctr,
            retry_salt: rec.retry_salt[..n].to_vec(),
            chains,
            auth: self.key.auth_path(rec.epoch as usize),
        };
        let raw = sig.to_bytes();
        if verify_jorts_keccak_wire(
            &HostKeccak256,
            profile,
            &self.key.pk.to_bytes(),
            msg_digest,
            &raw,
        ) != Some(sig.leaf)
        {
            return Err(JortsKeccakError::SelfCheckFailed);
        }
        Ok(sig)
    }

    /// Mode 3A: evaluate the leaf online under MPC, verify barrier, and open selected nodes.
    pub fn sign_mode3a(
        &mut self,
        engine: &mut Rss256Engine,
        epoch: u64,
        msg_digest: &[u8; 32],
    ) -> Result<JortsKeccakSig, JortsKeccakError> {
        let (ctr, rec, permits) = self.latch_epoch(engine, epoch, msg_digest)?;
        let profile = self.key.pk.profile;
        let lanes: Vec<(u32, u32)> = (0..profile.chains() as u32)
            .map(|c| (epoch as u32, c))
            .collect();
        let deepest = rec.target_sum_digits.iter().copied().max().unwrap_or(0) as usize;
        let sweep =
            JortsKeccakSweep::evaluate(engine, profile, &self.key.pk.pk_seed, &lanes, deepest)?;
        engine.check()?;
        self.assemble(engine, &sweep, 0, ctr, &rec, &permits, msg_digest)
    }

    /// Mode 3B: open pre-staged leaf shares with zero online Keccak gates.
    pub fn sign_mode3b(
        &mut self,
        engine: &mut Rss256Engine,
        epoch: u64,
        msg_digest: &[u8; 32],
    ) -> Result<JortsKeccakSig, JortsKeccakError> {
        let found = self.windows.iter().enumerate().find_map(|(w, win)| {
            let idx = epoch.checked_sub(win.first_epoch)? as usize;
            (idx < win.spent.len() && !win.spent[idx]).then_some((w, idx))
        });
        let (window, index) = found.ok_or(JortsKeccakError::NotStaged)?;
        let (ctr, rec, permits) = self.latch_epoch(engine, epoch, msg_digest)?;
        let chains = self.key.pk.profile.chains();
        let sig = self.assemble(
            engine,
            &self.windows[window].sweep,
            index * chains,
            ctr,
            &rec,
            &permits,
            msg_digest,
        )?;
        let win = &mut self.windows[window];
        win.spent[index] = true;
        win.sweep.wipe_lanes(index * chains..(index + 1) * chains);
        Ok(sig)
    }
}

// ============================================================================
// 6. General `t`-of-`n` (2-of-3, 3-of-4, ...) Quorum-Switching Threshold Custody
// ============================================================================

/// Shamir-shared prepared chain states for `t`-of-`n` quorum-switching `JortsKeccak256`
/// (`2-of-3`, `3-of-4`, etc.) with BFT `BeltLatch` intersection (`2q > n + (t - 1)`) and
/// forward-hash endpoint verification against any tampered signer share.
/// Domain-separated 256-bit commitment to one custodian's Shamir share for `(leaf, chain, step)`.
///
/// The 16-byte prefix `b"QSAG.JK.SHCOM.V1"` (leading byte `0x51`) is structurally disjoint from
/// all `encode_keccak_adrs` hashes (whose leading byte is `profile_id in 1..=4`), and the entire
/// preimage fits within a single 136-byte Keccak-256 rate block (`<= 94 B`).
pub fn jorts_keccak_share_commitment(
    profile: JortsKeccakProfile,
    pk_seed: &[u8],
    party: usize,
    leaf: u32,
    chain: u32,
    step: u32,
    share: &[u8],
) -> [u8; 32] {
    let n = profile.n();
    debug_assert!(party <= u8::MAX as usize);
    debug_assert!(pk_seed.len() >= n && share.len() >= n);
    let mut buf = [0u8; 30 + 2 * STD128_N];
    buf[..16].copy_from_slice(b"QSAG.JK.SHCOM.V1");
    buf[16] = profile.id();
    buf[17] = party as u8;
    buf[18..22].copy_from_slice(&leaf.to_le_bytes());
    buf[22..26].copy_from_slice(&chain.to_le_bytes());
    buf[26..30].copy_from_slice(&step.to_le_bytes());
    buf[30..30 + n].copy_from_slice(&pk_seed[..n]);
    buf[30 + n..30 + 2 * n].copy_from_slice(&share[..n]);
    let digest = host_keccak256(&buf[..30 + 2 * n]);
    wipe_bytes(&mut buf[30 + n..30 + 2 * n]);
    digest
}

/// Latched leaf session bound to one `(leaf, ctr, retry_salt, digits, msg_digest)` tuple.
///
/// Created by [`JortsKeccakShamirQuorum::begin_quorum_session`] after a BFT ack quorum latches
/// `leaf`, allowing incremental collection of isolated party openings without burning another leaf
/// when an initial subset contains corrupted shares.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsKeccakPendingSession {
    pub leaf: u32,
    pub ctr: u32,
    pub retry_salt: Vec<u8>,
    pub digits: Vec<u8>,
    pub msg_digest: [u8; 32],
}

/// Isolated single-party share opening for a [`JortsKeccakPendingSession`], zeroized on drop.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsKeccakShareOpening {
    pub party: usize,
    pub leaf: u32,
    pub nodes: Vec<Vec<u8>>,
}

impl Drop for JortsKeccakShareOpening {
    fn drop(&mut self) {
        for node in &mut self.nodes {
            wipe_bytes(node);
        }
    }
}

/// Result of a grief-repellent threshold signature combining `>= t` honest share openings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JortsKeccakRobustOutcome {
    pub leaf: u64,
    pub sig: JortsKeccakSig,
    /// Exact `t` honest zero-based party IDs used in Lagrange interpolation.
    pub used_signers: Vec<usize>,
    /// Sorted zero-based party IDs whose openings failed per-share commitment verification.
    pub blamed: Vec<usize>,
}

pub struct JortsKeccakShamirQuorum {
    t: usize,
    n: usize,
    key: JortsKeccakKeyMaterial,
    /// Public chain endpoints `[leaf][chain]` (`n` bytes) for verifying every reconstructed node.
    endpoints: Vec<Vec<Vec<u8>>>,
    /// Public per-share commitments `[party][leaf][chain][step]` for cheater attribution &
    /// grief-repellent honest-subset selection.
    share_commitments: Vec<Vec<Vec<Vec<[u8; 32]>>>>,
    /// Per-party Shamir shares `[party][leaf][chain][step]` (`step in 0..w_steps`, `n` bytes).
    /// Evaluation point for party `p` is `TowerGf256::from_u8((p + 1) as u8)`.
    shares: Vec<Vec<Vec<Vec<Vec<u8>>>>>,
    /// Per-party monotonic high-water leaf index (`0..=active_leaves`).
    high_water: Vec<u64>,
    /// Next leaf to allocate.
    next_leaf: u64,
    /// Seed stream for deterministic salt/polynomial derivation.
    rng_seed: SecretBuffer<[u8; 32]>,
    salt_ctr: u64,
}

impl Drop for JortsKeccakShamirQuorum {
    fn drop(&mut self) {
        for party in &mut self.shares {
            for leaf in party {
                for chain in leaf {
                    for step in chain {
                        wipe_bytes(step);
                    }
                }
            }
        }
    }
}

impl JortsKeccakShamirQuorum {
    /// Stage a `t`-of-`n` `JortsKeccak256` threshold committee (`2 <= t <= n <= 255`) with
    /// `active_leaves` provisioned leaves inside the height-10 (`1,024`-leaf) Merkle tree.
    pub fn stage(
        profile: JortsKeccakProfile,
        seed: [u8; 32],
        t: usize,
        n: usize,
        active_leaves: usize,
    ) -> Result<Self, JortsKeccakError> {
        if profile.height() == 0
            || t < 2
            || t > n
            || n > 255
            || active_leaves == 0
            || active_leaves > profile.capacity()
        {
            return Err(JortsKeccakError::InvalidParameters);
        }
        let hash_n = profile.n();
        let w_steps = profile.w_steps();
        let chains = profile.chains();

        let pk_seed_full = cshake256_32_multi_frame(
            b"QSAG.JK.SHAMIR.PKSEED/v1",
            &[&[profile.id()], &seed],
        );
        let pk_seed = pk_seed_full[..hash_n].to_vec();
        let mut sk_seed = cshake256_32_multi_frame(
            b"QSAG.JK.SHAMIR.SKSEED/v1",
            &[&[profile.id()], &seed],
        );
        let rng_seed = cshake256_32_multi_frame(
            b"QSAG.JK.SHAMIR.RNG/v1",
            &[&[profile.id()], &seed],
        );

        let mut leaf_digests = Vec::with_capacity(active_leaves);
        let mut endpoints = Vec::with_capacity(active_leaves);
        let mut shares = vec![Vec::with_capacity(active_leaves); n];
        let mut share_commitments = vec![Vec::with_capacity(active_leaves); n];

        for leaf in 0..active_leaves {
            let mut leaf_eps = Vec::with_capacity(chains);
            for p in 0..n {
                shares[p].push(Vec::with_capacity(chains));
                share_commitments[p].push(Vec::with_capacity(chains));
            }
            for c in 0..chains {
                let mut cur = ref_wots_base(profile, &pk_seed, &sk_seed, leaf as u32, c as u32);
                let mut states = Vec::with_capacity(w_steps);
                for s in 0..w_steps {
                    states.push(cur.clone());
                    cur = keccak_chain_steps(profile, &pk_seed, leaf as u32, c as u32, s, 1, &cur);
                }
                leaf_eps.push(cur);

                // Share each secret state `y^(0) .. y^(w-2)` bytewise over GF(2^8) with degree `t - 1`.
                for p in 0..n {
                    shares[p][leaf].push(vec![vec![0u8; hash_n]; w_steps]);
                    share_commitments[p][leaf].push(vec![[0u8; 32]; w_steps]);
                }
                for (s, secret_node) in states.iter().enumerate() {
                    let mut coeffs = vec![vec![0u8; hash_n]; t];
                    coeffs[0].copy_from_slice(secret_node);
                    for deg in 1..t {
                        let c_hash = cshake256_32_multi_frame(
                            b"QSAG.JK.SHAMIR.POLY/v1",
                            &[
                                &rng_seed,
                                &(leaf as u32).to_le_bytes(),
                                &(c as u32).to_le_bytes(),
                                &(s as u32).to_le_bytes(),
                                &(deg as u32).to_le_bytes(),
                            ],
                        );
                        coeffs[deg].copy_from_slice(&c_hash[..hash_n]);
                    }
                    for p in 0..n {
                        let x = TowerGf256((p + 1) as u8);
                        for byte_idx in 0..hash_n {
                            let mut acc = TowerGf256::ZERO;
                            let mut x_pow = TowerGf256::ONE;
                            for coeff in &coeffs {
                                acc = acc.add(TowerGf256(coeff[byte_idx]).mul(x_pow));
                                x_pow = x_pow.mul(x);
                            }
                            shares[p][leaf][c][s][byte_idx] = acc.0;
                        }
                        share_commitments[p][leaf][c][s] = jorts_keccak_share_commitment(
                            profile,
                            &pk_seed,
                            p,
                            leaf as u32,
                            c as u32,
                            s as u32,
                            &shares[p][leaf][c][s],
                        );
                    }
                    for coeff in &mut coeffs {
                        wipe_bytes(coeff);
                    }
                }
                for st in &mut states {
                    wipe_bytes(st);
                }
            }
            leaf_digests.push(compress_wots_leaf(profile, &pk_seed, leaf as u32, &leaf_eps));
            endpoints.push(leaf_eps);
        }
        wipe_bytes32(&mut sk_seed);

        let key = build_merkle_material(profile, &pk_seed, leaf_digests);
        Ok(Self {
            t,
            n,
            key,
            endpoints,
            share_commitments,
            shares,
            high_water: vec![0; n],
            next_leaf: 0,
            rng_seed: SecretBuffer(rng_seed),
            salt_ctr: 0,
        })
    }

    pub fn threshold_and_size(&self) -> (usize, usize) {
        (self.t, self.n)
    }

    pub fn public_key(&self) -> &JortsKeccakPublicKey {
        &self.key.pk
    }

    pub fn high_water_leaf(&self) -> u64 {
        self.next_leaf
    }

    /// Public commitment to party `party`'s share at `(leaf, chain, step)`.
    pub fn share_commitment(
        &self,
        party: usize,
        leaf: usize,
        chain: usize,
        step: usize,
    ) -> Option<[u8; 32]> {
        self.share_commitments
            .get(party)?
            .get(leaf)?
            .get(chain)?
            .get(step)
            .copied()
    }

    fn wipe_leaf_shares(&mut self, leaf: usize) {
        if leaf >= self.key.active_leaves {
            return;
        }
        for p in 0..self.n {
            for chain in &mut self.shares[p][leaf] {
                for step in chain {
                    wipe_bytes(step);
                }
            }
        }
    }

    fn validate_subset(&self, subset: &[usize]) -> Result<(), JortsKeccakError> {
        for (i, &p) in subset.iter().enumerate() {
            if p >= self.n {
                return Err(JortsKeccakError::PartyOutOfRange(p));
            }
            if subset[..i].contains(&p) {
                return Err(JortsKeccakError::DuplicateParty(p));
            }
        }
        Ok(())
    }

    /// Latch the next leaf across `ackers` (`2q > n + (t - 1)`) for `msg_digest` and return a
    /// [`JortsKeccakPendingSession`] bound to `(leaf, ctr, retry_salt, digits, msg_digest)`.
    ///
    /// Once latched, `leaf` is permanently bound to this message and digit vector so it can never
    /// be reused on another message, while callers can incrementally fetch openings from additional
    /// honest custodians if an initial subset contains corrupted shares.
    pub fn begin_quorum_session(
        &mut self,
        ackers: &[usize],
        msg_digest: &[u8; 32],
    ) -> Result<JortsKeccakPendingSession, JortsKeccakError> {
        self.validate_subset(ackers)?;
        let f = self.t - 1;
        if 2 * ackers.len() <= self.n + f {
            return Err(JortsKeccakError::QuorumTooSmall {
                q: ackers.len(),
                n: self.n,
                f,
            });
        }
        let leaf = self.next_leaf as usize;
        if leaf >= self.key.active_leaves {
            return Err(JortsKeccakError::EpochOutOfRange);
        }
        for &a in ackers {
            if (leaf as u64) < self.high_water[a] {
                return Err(BeltLatchError::EpochConsumed.into());
            }
        }

        let profile = self.key.pk.profile;
        let hash_n = profile.n();
        let salt_full = cshake256_32_multi_frame(
            b"QSAG.JK.SHAMIR.SALT/v1",
            &[
                &self.rng_seed.0,
                &(leaf as u64).to_le_bytes(),
                &self.salt_ctr.to_le_bytes(),
                msg_digest,
            ],
        );
        self.salt_ctr = self.salt_ctr.wrapping_add(1);
        let retry_salt = salt_full[..hash_n].to_vec();

        let (ctr, digits) =
            KeccakDigestGrinder::new(&self.key.pk, leaf as u32, &retry_salt, msg_digest)
                .grind()
                .ok_or(JortsKeccakError::GrindExhausted)?;

        // Monotonically advance every acker's latch before opening any shares.
        for &a in ackers {
            self.high_water[a] = (leaf as u64) + 1;
        }
        self.next_leaf = (leaf as u64) + 1;

        Ok(JortsKeccakPendingSession {
            leaf: leaf as u32,
            ctr,
            retry_salt,
            digits,
            msg_digest: *msg_digest,
        })
    }

    /// Produce isolated party `party`'s share opening for `session`.
    pub fn open_party_share(
        &self,
        session: &JortsKeccakPendingSession,
        party: usize,
    ) -> Result<JortsKeccakShareOpening, JortsKeccakError> {
        if party >= self.n {
            return Err(JortsKeccakError::PartyOutOfRange(party));
        }
        let leaf = session.leaf as usize;
        if leaf >= self.key.active_leaves {
            return Err(JortsKeccakError::EpochOutOfRange);
        }
        let profile = self.key.pk.profile;
        let w_steps = profile.w_steps();
        if session.digits.len() != profile.chains() {
            return Err(JortsKeccakError::InvalidParameters);
        }
        let mut nodes = Vec::with_capacity(profile.chains());
        for (c, &d) in session.digits.iter().enumerate() {
            let d_usize = usize::from(d);
            if d_usize > w_steps {
                return Err(JortsKeccakError::InvalidParameters);
            }
            if d_usize == w_steps {
                nodes.push(self.endpoints[leaf][c].clone());
            } else {
                nodes.push(self.shares[party][leaf][c][d_usize].clone());
            }
        }
        Ok(JortsKeccakShareOpening {
            party,
            leaf: session.leaf,
            nodes,
        })
    }

    /// Verify every share in `opening` against the public per-share commitments and endpoints.
    pub fn verify_share_opening(
        &self,
        session: &JortsKeccakPendingSession,
        opening: &JortsKeccakShareOpening,
    ) -> bool {
        let leaf = session.leaf as usize;
        let profile = self.key.pk.profile;
        let hash_n = profile.n();
        let w_steps = profile.w_steps();
        if opening.party >= self.n
            || opening.leaf != session.leaf
            || leaf >= self.key.active_leaves
            || session.digits.len() != profile.chains()
            || opening.nodes.len() != profile.chains()
        {
            return false;
        }
        for (c, &d) in session.digits.iter().enumerate() {
            let d_usize = usize::from(d);
            if d_usize > w_steps || opening.nodes[c].len() != hash_n {
                return false;
            }
            if d_usize == w_steps {
                if !ct_eq_bytes(&opening.nodes[c], &self.endpoints[leaf][c]) {
                    return false;
                }
            } else {
                let expected = self.share_commitments[opening.party][leaf][c][d_usize];
                let got = jorts_keccak_share_commitment(
                    profile,
                    &self.key.pk.pk_seed,
                    opening.party,
                    session.leaf,
                    c as u32,
                    d_usize as u32,
                    &opening.nodes[c],
                );
                if !ct_eq_bytes32(&got, &expected) {
                    return false;
                }
            }
        }
        true
    }

    /// Explicitly wipe all secret shares for an abandoned pending session's leaf.
    pub fn abort_session(&mut self, session: &JortsKeccakPendingSession) {
        self.wipe_leaf_shares(session.leaf as usize);
    }

    /// Combine party openings for `session`, filtering out any corrupted openings with exact
    /// cheater blame.
    ///
    /// If at least `t` honest openings are present, interpolates from the first `t` honest parties,
    /// verifies every endpoint and the serialized wire signature, wipes all secret shares for
    /// `session.leaf`, and returns the signature alongside `used_signers` and `blamed`.
    ///
    /// If fewer than `t` honest openings are present, returns `CorruptedShares { blamed }` (or
    /// `NotEnoughSigners`) **without** wiping the remaining parties' shares for `session.leaf` so
    /// the caller can fetch additional openings for the exact same bound session or call
    /// [`Self::abort_session`].
    pub fn combine_openings_robust(
        &mut self,
        session: &JortsKeccakPendingSession,
        openings: &[JortsKeccakShareOpening],
    ) -> Result<JortsKeccakRobustOutcome, JortsKeccakError> {
        let leaf = session.leaf as usize;
        let profile = self.key.pk.profile;
        if leaf >= self.key.active_leaves || session.digits.len() != profile.chains() {
            return Err(JortsKeccakError::InvalidParameters);
        }
        let mut seen = vec![false; self.n];
        let mut honest: Vec<&JortsKeccakShareOpening> = Vec::with_capacity(openings.len());
        let mut blamed: Vec<usize> = Vec::new();
        for opening in openings {
            if opening.party >= self.n {
                return Err(JortsKeccakError::PartyOutOfRange(opening.party));
            }
            if seen[opening.party] {
                return Err(JortsKeccakError::DuplicateParty(opening.party));
            }
            seen[opening.party] = true;
            if self.verify_share_opening(session, opening) {
                honest.push(opening);
            } else {
                blamed.push(opening.party);
            }
        }
        blamed.sort_unstable();
        if honest.len() < self.t {
            if !blamed.is_empty() {
                return Err(JortsKeccakError::CorruptedShares { blamed });
            }
            return Err(JortsKeccakError::NotEnoughSigners {
                have: honest.len(),
                need: self.t,
            });
        }

        let active = &honest[..self.t];
        let used_signers: Vec<usize> = active.iter().map(|o| o.party).collect();
        let xs: Vec<TowerGf256> = used_signers
            .iter()
            .map(|&p| TowerGf256((p + 1) as u8))
            .collect();
        let lambdas =
            lagrange_weights_zero_gf256(&xs).ok_or(JortsKeccakError::InvalidParameters)?;

        let hash_n = profile.n();
        let w_steps = profile.w_steps();
        let mut sig_chains = Vec::with_capacity(profile.chains());
        for (c, &d) in session.digits.iter().enumerate() {
            let d_usize = usize::from(d);
            let node = if d_usize == w_steps {
                self.endpoints[leaf][c].clone()
            } else {
                let mut reconstructed = vec![0u8; hash_n];
                for byte_idx in 0..hash_n {
                    let mut acc = TowerGf256::ZERO;
                    for (idx, opening) in active.iter().enumerate() {
                        acc = acc.add(lambdas[idx].mul(TowerGf256(opening.nodes[c][byte_idx])));
                    }
                    reconstructed[byte_idx] = acc.0;
                }
                let check_ep = keccak_chain_steps(
                    profile,
                    &self.key.pk.pk_seed,
                    session.leaf,
                    c as u32,
                    d_usize,
                    w_steps - d_usize,
                    &reconstructed,
                );
                if !ct_eq_bytes(&check_ep, &self.endpoints[leaf][c]) {
                    wipe_bytes(&mut reconstructed);
                    self.wipe_leaf_shares(leaf);
                    return Err(JortsKeccakError::EndpointMismatch { chain: c });
                }
                reconstructed
            };
            sig_chains.push(node);
        }

        self.wipe_leaf_shares(leaf);

        let sig = JortsKeccakSig {
            profile,
            leaf: session.leaf,
            ctr: session.ctr,
            retry_salt: session.retry_salt.clone(),
            chains: sig_chains,
            auth: self.key.auth_path(leaf),
        };
        let raw = sig.to_bytes();
        if verify_jorts_keccak_wire(
            &HostKeccak256,
            profile,
            &self.key.pk.to_bytes(),
            &session.msg_digest,
            &raw,
        ) != Some(sig.leaf)
        {
            return Err(JortsKeccakError::SelfCheckFailed);
        }
        Ok(JortsKeccakRobustOutcome {
            leaf: u64::from(session.leaf),
            sig,
            used_signers,
            blamed,
        })
    }

    /// Grief-repellent threshold signing: latches `ackers` (`2q > n + (t - 1)`), opens shares for
    /// all `signers` (`>= t`), verifies every party's share against its per-share commitment,
    /// recovers automatically from any `t` honest signers when up to `signers.len() - t` signers
    /// are corrupted, reports exact blamed party IDs, and unconditionally wipes the leaf's secret
    /// shares on both success and failure.
    pub fn sign_quorum_robust(
        &mut self,
        signers: &[usize],
        ackers: &[usize],
        msg_digest: &[u8; 32],
    ) -> Result<JortsKeccakRobustOutcome, JortsKeccakError> {
        self.validate_subset(signers)?;
        if signers.len() < self.t {
            return Err(JortsKeccakError::NotEnoughSigners {
                have: signers.len(),
                need: self.t,
            });
        }
        let session = self.begin_quorum_session(ackers, msg_digest)?;
        let mut openings = Vec::with_capacity(signers.len());
        for &p in signers {
            openings.push(self.open_party_share(&session, p)?);
        }
        let res = self.combine_openings_robust(&session, &openings);
        if res.is_err() {
            self.wipe_leaf_shares(session.leaf as usize);
        }
        res
    }

    /// Sign `msg_digest` using `signers` (`>= t` custodians) after `ackers` (`2q > n + (t - 1)`)
    /// monotonically latch the leaf index. Automatically recovers from corrupted signers when
    /// `signers` contains at least `t` honest custodians. Returns `(leaf, signature)`.
    pub fn sign_quorum(
        &mut self,
        signers: &[usize],
        ackers: &[usize],
        msg_digest: &[u8; 32],
    ) -> Result<(u64, JortsKeccakSig), JortsKeccakError> {
        let outcome = self.sign_quorum_robust(signers, ackers, msg_digest)?;
        Ok((outcome.leaf, outcome.sig))
    }

    #[cfg(test)]
    fn corrupt_party_share(&mut self, party: usize, leaf: usize, chain: usize, step: usize) {
        self.shares[party][leaf][chain][step][0] ^= 0x5A;
    }

    #[cfg(test)]
    fn leaf_shares_all_zero(&self, leaf: usize) -> bool {
        self.shares.iter().all(|party| {
            party[leaf]
                .iter()
                .all(|chain| chain.iter().all(|step| step.iter().all(|&b| b == 0)))
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::belt_latch::MemoryWal;
    use crate::keccak_mpc::run_dealerless_rss_dkg_2of3;
    use crate::preprocessing::PartyPrivateRng;

    /// The single-party signature checks at its leaf, and only for its digest.
    #[test]
    fn reference_ev80_signature_checks_at_its_leaf() {
        let profile = JortsKeccakProfile::Ev80_1TX;
        let key = jorts_keccak_reference_keygen(profile, &[7; 32], &[9; EV80_N], 4);
        let msg = host_keccak256(b"reference leaf 3");
        let sig = jorts_ev80_reference_sign(&key, &[7; 32], 3, &msg, [1; EV80_N]).unwrap();
        let (seed, root): (&[u8; EV80_N], &[u8; EV80_N]) =
            (key.pk.pk_seed[..].try_into().unwrap(), key.pk.pk_root[..].try_into().unwrap());
        assert_eq!(verify_jorts_ev80_wire(&HostKeccak256, seed, root, &msg, &sig), Some(3));
        let other = host_keccak256(b"another digest");
        assert_eq!(verify_jorts_ev80_wire(&HostKeccak256, seed, root, &other, &sig), None);
        assert_eq!(
            jorts_ev80_reference_sign(&key, &[7; 32], 4, &msg, [1; EV80_N]),
            Err(JortsKeccakError::InvalidParameters)
        );
    }

    fn test_rss_engine(tag: u8) -> (Rss256Engine, [u8; 32]) {
        let sid = [tag; 32];
        let mut rngs: [PartyPrivateRng; 3] = core::array::from_fn(|p| {
            PartyPrivateRng::from_seed([tag ^ ((p as u8) << 4); 32], b"jorts-keccak")
        });
        let (keys, _) = run_dealerless_rss_dkg_2of3(sid, 32, &mut rngs).unwrap();
        let engine = Rss256Engine::new(sid, keys, rngs).unwrap();
        let slots = engine.sk_seed_slots();
        let sk_seed = core::array::from_fn(|i| slots[0][i] ^ slots[1][i] ^ slots[2][i]);
        (engine, sk_seed)
    }

    #[test]
    fn rss256_cut_the_hash_ev80_and_std128_match_reference_and_verify() {
        for profile in [
            JortsKeccakProfile::Ev80_1TX,
            JortsKeccakProfile::Std128Jorts,
            JortsKeccakProfile::Cat1_1TX,
        ] {
            let (mut engine, sk_seed) = test_rss_engine(profile.id().wrapping_mul(17));
            let key = jorts_keccak_keygen_mpc(&mut engine, profile, 4).unwrap();
            let ref_key = jorts_keccak_reference_keygen(
                profile,
                &sk_seed,
                &engine.pk_seed()[..profile.n()],
                4,
            );
            assert_eq!(key.pk, ref_key.pk, "MPC keygen must match reference for {profile:?}");

            let wals = [MemoryWal::new(), MemoryWal::new(), MemoryWal::new()];
            let mut signer = JortsKeccakRssSigner::new(key, wals, engine.keys()).unwrap();
            let msg0 = host_keccak256(b"spend leaf 0");
            let sig0 = signer.sign_mode3a(&mut engine, 0, &msg0).unwrap();
            let raw0 = sig0.to_bytes();
            assert_eq!(raw0.len(), profile.sig_bytes());
            assert_eq!(
                verify_jorts_keccak_wire(
                    &HostKeccak256,
                    profile,
                    &signer.public_key().to_bytes(),
                    &msg0,
                    &raw0,
                ),
                Some(0)
            );

            // Stage Mode 3B rolling window for leaves 1..3 and sign with zero online gates!
            signer.stage_window(&mut engine, 1, 2).unwrap();
            let before = engine.stats();
            let msg1 = host_keccak256(b"spend leaf 1 mode3b");
            let sig1 = signer.sign_mode3b(&mut engine, 1, &msg1).unwrap();
            let after = engine.stats();
            assert_eq!(after.lane_perms, before.lane_perms);
            assert_eq!(after.checks, before.checks);
            let raw1 = sig1.to_bytes();
            assert_eq!(
                verify_jorts_keccak_wire(
                    &HostKeccak256,
                    profile,
                    &signer.public_key().to_bytes(),
                    &msg1,
                    &raw1,
                ),
                Some(1)
            );

            // Tampered signature byte must be rejected.
            let mut bad = raw1.clone();
            bad[raw1.len() - 1] ^= 1;
            assert!(
                verify_jorts_keccak_wire(
                    &HostKeccak256,
                    profile,
                    &signer.public_key().to_bytes(),
                    &msg1,
                    &bad,
                )
                .is_none()
            );
        }
    }

    #[test]
    fn shamir_2of3_and_3of4_committees_and_std128_guard_verify() {
        for (t, n, subsets) in [
            (2usize, 3usize, vec![vec![0, 1], vec![1, 2]]),
            (3usize, 4usize, vec![vec![0, 1, 2], vec![1, 2, 3]]),
        ] {
            let ackers: Vec<usize> = (0..n).collect();
            for profile in [
                JortsKeccakProfile::Ev80_1TX,
                JortsKeccakProfile::Std128Jorts,
                JortsKeccakProfile::Cat1_1TX,
            ] {
                let mut quorum =
                    JortsKeccakShamirQuorum::stage(profile, [42; 32], t, n, 2).unwrap();
                for (i, signers) in subsets.iter().enumerate() {
                    let msg = host_keccak256(&[profile.id(), t as u8, n as u8, i as u8]);
                    assert!(matches!(
                        quorum.sign_quorum(&signers[..t - 1], &ackers, &msg),
                        Err(JortsKeccakError::NotEnoughSigners { .. })
                    ));
                    let (leaf, sig) = quorum.sign_quorum(signers, &ackers, &msg).unwrap();
                    assert_eq!(leaf, i as u64);
                    let raw = sig.to_bytes();
                    assert_eq!(
                        verify_jorts_keccak_wire(
                            &HostKeccak256,
                            profile,
                            &quorum.public_key().to_bytes(),
                            &msg,
                            &raw,
                        ),
                        Some(i as u32)
                    );
                }
            }
        }

        // Verify 1-use Std128Guard and single-use consumption.
        let mut guard = WotsGuardStd128Key::keygen([7; 32], [9; 32]);
        let msg = host_keccak256(b"std128 dual auth guard");
        let sig = guard.sign_once(&msg, [13; 32]).unwrap();
        let raw = sig.to_bytes();
        assert_eq!(raw.len(), STD128_GUARD_SIG_BYTES);
        assert_eq!(
            verify_jorts_keccak_wire(
                &HostKeccak256,
                JortsKeccakProfile::Std128Guard,
                &guard.pk.to_bytes(),
                &msg,
                &raw,
            ),
            Some(0)
        );
        assert_eq!(
            guard.sign_once(&msg, [14; 32]),
            Err(JortsKeccakError::GuardAlreadyUsed)
        );
    }

    #[test]
    fn shamir_quorum_repels_griefing_blames_exact_cheaters_and_wipes_on_abort() {
        // 1. 2-of-3 with 1 corrupted signer in `signers = [0, 1, 2]`: recovers automatically via [1, 2] and blames [0].
        let mut q23 = JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, [71; 32], 2, 3, 3)
            .unwrap();
        // Corrupt every step of chain 0 for party 0 on leaf 0 so any digit < w_steps triggers blame.
        for c in 0..JortsKeccakProfile::Ev80_1TX.chains() {
            for s in 0..JortsKeccakProfile::Ev80_1TX.w_steps() {
                q23.corrupt_party_share(0, 0, c, s);
            }
        }
        let msg0 = host_keccak256(b"grief-repellent 2of3 leaf 0");
        let outcome0 = q23.sign_quorum_robust(&[0, 1, 2], &[0, 1, 2], &msg0).unwrap();
        assert_eq!(outcome0.leaf, 0);
        assert_eq!(outcome0.used_signers, vec![1, 2]);
        assert_eq!(outcome0.blamed, vec![0]);
        assert!(q23.leaf_shares_all_zero(0));
        assert_eq!(
            verify_jorts_keccak_wire(
                &HostKeccak256,
                JortsKeccakProfile::Ev80_1TX,
                &q23.public_key().to_bytes(),
                &msg0,
                &outcome0.sig.to_bytes(),
            ),
            Some(0)
        );

        // 2. Insufficient honest signers (`[0, 1]` where party 1 is corrupted on leaf 1):
        //    must return exact blame `[1]` AND wipe all leaf-1 shares (zero RAM leak on error).
        for c in 0..JortsKeccakProfile::Ev80_1TX.chains() {
            for s in 0..JortsKeccakProfile::Ev80_1TX.w_steps() {
                q23.corrupt_party_share(1, 1, c, s);
            }
        }
        let msg1 = host_keccak256(b"abort-and-wipe 2of3 leaf 1");
        let err1 = q23.sign_quorum_robust(&[0, 1], &[0, 1, 2], &msg1).unwrap_err();
        assert_eq!(err1, JortsKeccakError::CorruptedShares { blamed: vec![1] });
        assert!(q23.leaf_shares_all_zero(1), "aborted leaf shares must be wiped");
        assert_eq!(q23.high_water_leaf(), 2, "latched leaf must not be reused on a different message");

        // 3. Resumable incremental session on leaf 2: corrupted opening from party 1 is caught
        //    with exact blame, then party 2's honest opening finishes the SAME leaf without burning!
        let msg2 = host_keccak256(b"resumable-session 2of3 leaf 2");
        let session2 = q23.begin_quorum_session(&[0, 1, 2], &msg2).unwrap();
        assert_eq!(session2.leaf, 2);
        let open0 = q23.open_party_share(&session2, 0).unwrap();
        let mut bad_open1 = q23.open_party_share(&session2, 1).unwrap();
        let corrupt_chain = session2
            .digits
            .iter()
            .position(|&d| usize::from(d) < JortsKeccakProfile::Ev80_1TX.w_steps())
            .unwrap();
        bad_open1.nodes[corrupt_chain][0] ^= 0xFF;
        assert!(!q23.verify_share_opening(&session2, &bad_open1));
        assert_eq!(
            q23.combine_openings_robust(&session2, &[open0.clone(), bad_open1.clone()]),
            Err(JortsKeccakError::CorruptedShares { blamed: vec![1] })
        );
        // Fetch party 2's honest opening for the same bound session and finish leaf 2 cleanly.
        let open2 = q23.open_party_share(&session2, 2).unwrap();
        let outcome2 = q23
            .combine_openings_robust(&session2, &[open0, bad_open1, open2])
            .unwrap();
        assert_eq!(outcome2.leaf, 2);
        assert_eq!(outcome2.used_signers, vec![0, 2]);
        assert_eq!(outcome2.blamed, vec![1]);
        assert!(q23.leaf_shares_all_zero(2));
        assert_eq!(
            verify_jorts_keccak_wire(
                &HostKeccak256,
                JortsKeccakProfile::Ev80_1TX,
                &q23.public_key().to_bytes(),
                &msg2,
                &outcome2.sig.to_bytes(),
            ),
            Some(2)
        );

        // 4. 3-of-5 with TWO simultaneous corrupted signers (parties 0 and 2): recovers via [1, 3, 4].
        let mut q35 = JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Cat1_1TX, [72; 32], 3, 5, 1)
            .unwrap();
        for c in 0..JortsKeccakProfile::Cat1_1TX.chains() {
            for s in 0..JortsKeccakProfile::Cat1_1TX.w_steps() {
                q35.corrupt_party_share(0, 0, c, s);
                q35.corrupt_party_share(2, 0, c, s);
            }
        }
        let msg35 = host_keccak256(b"grief-repellent 3of5 two cheaters");
        let out35 = q35
            .sign_quorum_robust(&[0, 1, 2, 3, 4], &[0, 1, 2, 3, 4], &msg35)
            .unwrap();
        assert_eq!(out35.used_signers, vec![1, 3, 4]);
        assert_eq!(out35.blamed, vec![0, 2]);
        assert!(q35.leaf_shares_all_zero(0));
        assert_eq!(
            verify_jorts_keccak_wire(
                &HostKeccak256,
                JortsKeccakProfile::Cat1_1TX,
                &q35.public_key().to_bytes(),
                &msg35,
                &out35.sig.to_bytes(),
            ),
            Some(0)
        );
    }
}
