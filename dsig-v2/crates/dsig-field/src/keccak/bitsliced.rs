//! `Keccak-f[1600]` on 64 instances at once, bitsliced: word `64 lane + z` of a [`Block`] holds
//! bit `z` of lane `lane` of every instance, instance `k` in bit `k` of the word.
//!
//! This is the layout of the Keccak GKR trace, of its CPU reference for the GPU kernels, and of
//! the share-wise permutation of the threshold signer, where a word is one bit of the state
//! across 64 parallel instances and every linear step is a word permutation or XOR.
//!
//! Destination-passing entry points ([`pack_into`], [`unpack_into`], [`linear_into`],
//! [`chi_inputs_into`], [`round_into`]) avoid 12.8 KiB [`Block`] stack temporaries so every
//! non-inlined symbol compiled into `dsig-field` stays well within constrained target frame
//! budgets (such as the 4,096-byte Solana SBPF frame limit) while keeping L1 working sets small.

use core::mem::MaybeUninit;

use super::{PI_SRC, RHO, State};
#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// Bits of a `Keccak-f[1600]` state.
pub const STATE_BITS: usize = 1600;

/// 64 bitsliced states.
pub type Block = [u64; STATE_BITS];

/// Bit-index maps of the round's linear steps. For each bit `j = 64 (x + 5y) + z`:
/// `rho_pi_src[j]` is the bit of the theta output that `pi . rho` moves to `j`, and
/// `next1`, `next2`, `prev1`, `prev2` are the bits at `x + 1`, `x + 2`, `x + 4`, `x + 3` (mod 5)
/// in the same `(y, z)` row (`prev1[next1[j]] == j`, `prev2[next2[j]] == j`), the operands of chi.
pub struct Maps {
    pub rho_pi_src: [u16; STATE_BITS],
    pub next1: [u16; STATE_BITS],
    pub next2: [u16; STATE_BITS],
    pub prev1: [u16; STATE_BITS],
    pub prev2: [u16; STATE_BITS],
}

/// The [`maps`] value, computed at compile time.
const MAPS: Maps = {
    let mut m = Maps {
        rho_pi_src: [0; STATE_BITS],
        next1: [0; STATE_BITS],
        next2: [0; STATE_BITS],
        prev1: [0; STATE_BITS],
        prev2: [0; STATE_BITS],
    };
    let mut y = 0;
    while y < 5 {
        let mut x = 0;
        while x < 5 {
            let lane = x + 5 * y;
            let src = PI_SRC[lane];
            let rot = RHO[src] as usize;
            let mut z = 0;
            while z < 64 {
                let j = 64 * lane + z;
                m.rho_pi_src[j] = (64 * src + (z + 64 - rot) % 64) as u16;
                m.next1[j] = (64 * ((x + 1) % 5 + 5 * y) + z) as u16;
                m.next2[j] = (64 * ((x + 2) % 5 + 5 * y) + z) as u16;
                m.prev1[j] = (64 * ((x + 4) % 5 + 5 * y) + z) as u16;
                m.prev2[j] = (64 * ((x + 3) % 5 + 5 * y) + z) as u16;
                z += 1;
            }
            x += 1;
        }
        y += 1;
    }
    m
};

pub fn maps() -> &'static Maps {
    &MAPS
}

/// Write `pi(rho(theta(a)))` directly to `out_ptr` (`1600` non-overlapping `u64` words) using
/// only the 2,560-byte `theta` parity scratch `[u64; 320]` on the stack.
///
/// # Safety
/// `out_ptr` must be valid for writes of `STATE_BITS` `u64` words and must not alias `a`.
unsafe fn linear_ptr(a: &Block, out_ptr: *mut u64) {
    let mut c = [[0u64; 64]; 5];
    for x in 0..5 {
        for z in 0..64 {
            c[x][z] = a[64 * x + z]
                ^ a[64 * (x + 5) + z]
                ^ a[64 * (x + 10) + z]
                ^ a[64 * (x + 15) + z]
                ^ a[64 * (x + 20) + z];
        }
    }
    let mut prev = [c[0][63], c[1][63], c[2][63], c[3][63], c[4][63]];
    for z in 0..64 {
        let cur = [c[0][z], c[1][z], c[2][z], c[3][z], c[4][z]];
        for x in 0..5 {
            c[x][z] = cur[(x + 4) % 5] ^ prev[(x + 1) % 5];
        }
        prev = cur;
    }
    for lane in 0..25 {
        let src = PI_SRC[lane];
        let dx = &c[src % 5];
        let src_lane = &a[64 * src..64 * (src + 1)];
        let rot = RHO[src] as usize;
        // SAFETY: `out_ptr` covers `0..1600` and `64 * lane + z < 1600`.
        unsafe {
            let dst_lane = out_ptr.add(64 * lane);
            for z in 0..rot {
                let sz = z + 64 - rot;
                dst_lane.add(z).write(src_lane[sz] ^ dx[sz]);
            }
            for z in rot..64 {
                let sz = z - rot;
                dst_lane.add(z).write(src_lane[sz] ^ dx[sz]);
            }
        }
    }
}

/// Write `pi(rho(theta(a)))`, the linear part of a round, into `out`.
pub fn linear_into(a: &Block, out: &mut Block) {
    // SAFETY: `out` is a valid `Block` disjoint from `a`.
    unsafe { linear_ptr(a, out.as_mut_ptr()) };
}

/// `pi(rho(theta(a)))`, the linear part of a round.
#[inline]
pub fn linear(a: &Block) -> Block {
    let mut b = MaybeUninit::<Block>::uninit();
    // SAFETY: `linear_ptr` initializes every word of `b` and `b` does not alias `a`.
    unsafe {
        linear_ptr(a, b.as_mut_ptr().cast::<u64>());
        b.assume_init()
    }
}

/// Write the three chi operands `(W_0, W_1, W_2)` of the round on `a` to non-overlapping blocks.
///
/// # Safety
/// `w0`, `w1`, `w2` must each be valid for writes of `STATE_BITS` `u64` words and pairwise
/// non-overlapping with each other and with `a`.
unsafe fn chi_inputs_ptr(a: &Block, w0: *mut u64, w1: *mut u64, w2: *mut u64) {
    // SAFETY: `w0` is valid for `STATE_BITS` `u64` writes and disjoint from `a`.
    unsafe { linear_ptr(a, w0) };
    for y in 0..5 {
        for x in 0..5 {
            let dst = 64 * (x + 5 * y);
            let s1 = 64 * ((x + 1) % 5 + 5 * y);
            let s2 = 64 * ((x + 2) % 5 + 5 * y);
            // SAFETY: `w0` is initialized and `w0`, `w1`, `w2` are non-overlapping `1600`-word blocks.
            unsafe {
                core::ptr::copy_nonoverlapping(w0.add(s1), w1.add(dst), 64);
                core::ptr::copy_nonoverlapping(w0.add(s2), w2.add(dst), 64);
            }
        }
    }
}

/// Write the three chi operands `(W_0, W_1, W_2)` of the round on `a` into `(w0, w1, w2)`.
pub fn chi_inputs_into(a: &Block, w0: &mut Block, w1: &mut Block, w2: &mut Block) {
    // SAFETY: `&Block` and the three `&mut Block` references are pairwise non-overlapping.
    unsafe { chi_inputs_ptr(a, w0.as_mut_ptr(), w1.as_mut_ptr(), w2.as_mut_ptr()) };
}

/// The three chi operands `(W_0, W_1, W_2)` of the round on `a`: `W_0 = linear(a)` and `W_1`,
/// `W_2` its `x + 1`, `x + 2` neighbours, so chi is `W_0 ^ (!W_1 & W_2)`.
#[inline]
pub fn chi_inputs(a: &Block) -> (Block, Block, Block) {
    let mut out = MaybeUninit::<(Block, Block, Block)>::uninit();
    // SAFETY: `out` holds three non-overlapping `Block` fields initialized by `chi_inputs_ptr`.
    unsafe {
        let p = out.as_mut_ptr();
        chi_inputs_ptr(
            a,
            core::ptr::addr_of_mut!((*p).0).cast::<u64>(),
            core::ptr::addr_of_mut!((*p).1).cast::<u64>(),
            core::ptr::addr_of_mut!((*p).2).cast::<u64>(),
        );
        out.assume_init()
    }
}

/// Write one round with round constant `rc` on `active_mask` directly to `out_ptr`.
///
/// # Safety
/// `out_ptr` must be valid for writes of `Block` and must not alias `a`.
unsafe fn round_ptr(a: &Block, rc: u64, active_mask: u64, out_ptr: *mut Block) {
    // SAFETY: `out_ptr` is valid for writes of `Block` and disjoint from `a`.
    let out = unsafe {
        linear_ptr(a, out_ptr.cast::<u64>());
        &mut *out_ptr
    };
    for y in 0..5 {
        let row = &mut out[320 * y..320 * (y + 1)];
        for z in 0..64 {
            let (b0, b1, b2, b3, b4) = (row[z], row[64 + z], row[128 + z], row[192 + z], row[256 + z]);
            row[z] = (b0 ^ (!b1 & b2)) & active_mask;
            row[64 + z] = (b1 ^ (!b2 & b3)) & active_mask;
            row[128 + z] = (b2 ^ (!b3 & b4)) & active_mask;
            row[192 + z] = (b3 ^ (!b4 & b0)) & active_mask;
            row[256 + z] = (b4 ^ (!b0 & b1)) & active_mask;
        }
    }
    let mut v = rc;
    while v != 0 {
        let z = v.trailing_zeros() as usize;
        out[z] ^= active_mask;
        v &= v - 1;
    }
}

/// Write one round with round constant `rc` on `active_mask` into `out`; inactive instances' bits
/// are zero in `out`.
pub fn round_into(a: &Block, rc: u64, active_mask: u64, out: &mut Block) {
    // SAFETY: `out` is a valid `Block` disjoint from `a`.
    unsafe { round_ptr(a, rc, active_mask, out) };
}

/// One round with round constant `rc` on the instances selected by `active_mask`; the other
/// instances' bits are zero in the output.
#[inline]
pub fn round(a: &Block, rc: u64, active_mask: u64) -> Block {
    let mut out = MaybeUninit::<Block>::uninit();
    // SAFETY: `round_ptr` initializes every word of `out` and `out` does not alias `a`.
    unsafe {
        round_ptr(a, rc, active_mask, out.as_mut_ptr());
        out.assume_init()
    }
}

/// Bitslice up to 64 states directly into `blk_ptr`, instance `k` into bit `k`.
///
/// # Safety
/// `blk_ptr` must be valid for writes of `Block` and must not alias `states`.
unsafe fn pack_ptr(states: &[State], blk_ptr: *mut Block) {
    assert!(states.len() <= 64);
    // SAFETY: `blk_ptr` is valid for writes of `Block` and disjoint from `states`.
    let blk = unsafe {
        core::ptr::write_bytes(blk_ptr, 0, 1);
        &mut *blk_ptr
    };
    for (inst, s) in states.iter().enumerate() {
        let bit = 1u64 << inst;
        for (w, &lane) in s.iter().enumerate() {
            let base = &mut blk[64 * w..64 * (w + 1)];
            let mut lane = lane;
            while lane != 0 {
                let z = lane.trailing_zeros() as usize;
                base[z] |= bit;
                lane &= lane - 1;
            }
        }
    }
}

/// Bitslice up to 64 states into `blk`, instance `k` into bit `k`.
pub fn pack_into(states: &[State], blk: &mut Block) {
    // SAFETY: `blk` is a valid `Block` disjoint from `states`.
    unsafe { pack_ptr(states, blk) };
}

/// Bitslice up to 64 states, instance `k` into bit `k`.
#[inline]
pub fn pack(states: &[State]) -> Block {
    let mut blk = MaybeUninit::<Block>::uninit();
    // SAFETY: `pack_ptr` zeroes `blk` before setting active bits, and `blk` does not alias `states`.
    unsafe {
        pack_ptr(states, blk.as_mut_ptr());
        blk.assume_init()
    }
}

/// Unpack the first `out.len()` states (`<= 64`) of a bitsliced block into `out`.
pub fn unpack_into(blk: &Block, out: &mut [State]) {
    let count = out.len();
    assert!(count <= 64);
    out.fill([0u64; 25]);
    if count == 0 {
        return;
    }
    let mask = if count == 64 { u64::MAX } else { (1u64 << count) - 1 };
    for (j, &word) in blk.iter().enumerate() {
        let (w, z) = (j / 64, j % 64);
        let bit = 1u64 << z;
        let mut word = word & mask;
        while word != 0 {
            let inst = word.trailing_zeros() as usize;
            out[inst][w] |= bit;
            word &= word - 1;
        }
    }
}

/// The first `count` states of a block.
#[cfg(feature = "alloc")]
pub fn unpack(blk: &Block, count: usize) -> Vec<State> {
    assert!(count <= 64);
    let mut out = vec![[0u64; 25]; count];
    unpack_into(blk, &mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::{RC, keccak_f};
    use crate::rng::SplitMix64;

    #[test]
    fn bitsliced_rounds_are_the_scalar_permutation() {
        let mut rng = SplitMix64::new(1600);
        for count in [0usize, 1, 37, 64] {
            let states: Vec<State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mask = if count == 64 { u64::MAX } else if count == 0 { 0 } else { (1u64 << count) - 1 };
            let mut blk = pack(&states);
            let mut blk_into = [u64::MAX; STATE_BITS];
            pack_into(&states, &mut blk_into);
            assert_eq!(blk_into, blk);
            assert_eq!(unpack(&blk, count), states);
            for &rc in &RC {
                let mut next_into = [0u64; STATE_BITS];
                round_into(&blk, rc, mask, &mut next_into);
                blk = round(&blk, rc, mask);
                assert_eq!(next_into, blk);
            }
            let want: Vec<State> = states
                .iter()
                .map(|s| {
                    let mut s = *s;
                    keccak_f(&mut s);
                    s
                })
                .collect();
            assert_eq!(unpack(&blk, count), want);
            // Inactive instances stay zero.
            assert!(blk.iter().all(|w| w & !mask == 0));
        }
    }

    #[test]
    fn linear_and_chi_inputs_match_maps() {
        let mut rng = SplitMix64::new(0xBEEF_1600);
        let a: Block = [(); STATE_BITS].map(|_| rng.next_u64());
        let m = maps();
        let b = linear(&a);
        let mut b_into = [0u64; STATE_BITS];
        linear_into(&a, &mut b_into);
        assert_eq!(b_into, b);
        let (w0, w1, w2) = chi_inputs(&a);
        assert_eq!(w0, b);
        for j in 0..STATE_BITS {
            assert_eq!(w1[j], b[m.next1[j] as usize]);
            assert_eq!(w2[j], b[m.next2[j] as usize]);
        }
        let (mut u0, mut u1, mut u2) = ([0u64; STATE_BITS], [0u64; STATE_BITS], [0u64; STATE_BITS]);
        chi_inputs_into(&a, &mut u0, &mut u1, &mut u2);
        assert_eq!((u0, u1, u2), (w0, w1, w2));
    }

    #[test]
    fn neighbour_maps_invert() {
        let m = maps();
        for j in 0..STATE_BITS {
            assert_eq!(m.prev1[m.next1[j] as usize] as usize, j);
            assert_eq!(m.prev2[m.next2[j] as usize] as usize, j);
        }
        let mut seen = [false; STATE_BITS];
        for &s in &m.rho_pi_src {
            seen[s as usize] = true;
        }
        assert!(seen.iter().all(|&b| b), "rho . pi is a permutation of the bits");
    }
}
