// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bit-exact `no_std` TurboSHAKE12 primitives matching Lean `RvCfgLeg.compH`,
//! `PortfolioKvLeg.derivedKey` / `kvLeaf2`, and Rust `panzk_orders::solana_squared::step::h`.
//!
//! Note: Under `--rvcfg-portfolio-kv-leg`, key derivation and depth-64 Merkle climbing run
//! natively inside the Lean-emitted SemVM verifier book (zero software Keccak cycles inside
//! the RV64IMC guest!). These `no_std` helpers are shared with host witness builders, tests,
//! and guests that explicitly compute composite digests or verify Merkle paths standalone.

pub type Word256 = [u64; 4];
pub const ZERO: Word256 = [0; 4];

/// Matches Lean `PortfolioKvLeg.portfolioKeyTag` (`"SSQPKVK1"`).
pub const PORTFOLIO_KEY_TAG: u64 = 0x5353_5150_4b56_4b31;

/// Matches Lean `PortfolioKvLeg.portfolioBundleTag` (`"SSQPKTX1"`).
pub const PORTFOLIO_BUNDLE_TAG: u64 = 0x5353_5150_4b54_5831;

/// Matches Lean `RvCfgWrap.wrapTag` (`"SSQWRAP1"`).
pub const WRAP_TAG: u64 = 0x5353_5157_5241_5031;

/// Matches Lean `PortfolioKvLeg.kvDepth`.
pub const KV_DEPTH: usize = 64;

const RC12: [u64; 12] = [
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

const ROT: [u32; 25] = [
    0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14,
];

/// Keccak-p[1600, 12] permutation matching Lean `SlabKeccak.keccakP12`.
pub fn keccak_p12(s: &mut [u64; 25]) {
    for &rc in &RC12 {
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20];
        }
        let mut b = [0u64; 25];
        for y in 0..5 {
            for x in 0..5 {
                let v = s[x + 5 * y] ^ c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
                b[y + 5 * ((2 * x + 3 * y) % 5)] = v.rotate_left(ROT[x + 5 * y]);
            }
        }
        for y in 0..5 {
            for x in 0..5 {
                s[x + 5 * y] = b[x + 5 * y] ^ (!b[(x + 1) % 5 + 5 * y] & b[(x + 2) % 5 + 5 * y]);
            }
        }
        s[0] ^= rc;
    }
}

/// 2-to-1 TurboSHAKE12 compression matching Lean `RvCfgLeg.compH` and Rust `step::h`.
pub fn h(a: Word256, b: Word256) -> Word256 {
    let mut st = [0u64; 25];
    st[0..4].copy_from_slice(&a);
    st[4..8].copy_from_slice(&b);
    st[8] = 0x1F;
    st[16] = 1u64 << 63;
    keccak_p12(&mut st);
    [st[0], st[1], st[2], st[3]]
}

/// Matches Lean `Book.chainFrom`.
pub fn chain_from(mut acc: Word256, blocks: &[Word256]) -> Word256 {
    for &b in blocks {
        acc = h(acc, b);
    }
    acc
}

/// Matches Lean `Book.chain`.
pub fn chain(blocks: &[Word256]) -> Word256 {
    chain_from(ZERO, blocks)
}

/// Matches Lean `PortfolioKvLeg.derivedKey`: `H ⟨PORTFOLIO_KEY_TAG, ns, 0, 0⟩ raw_key`.
pub fn derived_key(ns: u64, raw_key: Word256) -> Word256 {
    h([PORTFOLIO_KEY_TAG, ns, 0, 0], raw_key)
}

/// 64-bit sparse Merkle path index for `(ns, raw_key)`: `(derived_key ns raw_key)[0]`.
pub fn path_index(ns: u64, raw_key: Word256) -> u64 {
    derived_key(ns, raw_key)[0]
}

/// Matches Lean `PortfolioKvLeg.kvLeaf2`:
/// - `present = false` -> `ZERO` (absence)
/// - `present = true`  -> `H (derived_key ns raw_key) value` (even when `value == ZERO`)
pub fn kv_leaf(ns: u64, raw_key: Word256, value: Word256, present: bool) -> Word256 {
    if present {
        h(derived_key(ns, raw_key), value)
    } else {
        ZERO
    }
}

/// Climb a depth-64 LSB-first sparse Merkle path from `leaf` at `index` using `siblings`.
/// Matches Lean `RvCfgLeg.climbPath` at depth 64.
pub fn climb_path_64(mut cur: Word256, mut index: u64, siblings: &[Word256; KV_DEPTH]) -> Word256 {
    for &sib in siblings {
        cur = if (index & 1) == 1 { h(sib, cur) } else { h(cur, sib) };
        index >>= 1;
    }
    cur
}

/// Matches Lean `RvCfgWrap.wrapTerms`: `H (H ⟨WRAP_TAG, 0, 0, 0⟩ inner_shape) inner_args`.
pub fn wrap_terms(inner_shape: Word256, inner_args: Word256) -> Word256 {
    h(h([WRAP_TAG, 0, 0, 0], inner_shape), inner_args)
}
