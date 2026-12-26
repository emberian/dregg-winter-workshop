// SPDX-License-Identifier: AGPL-3.0-or-later
//! Little-endian input: [iterations, route, depth, ..5 seed bytes], then
//! 1 + route % 3 words. Output is a variable slice of the final two cells.
//! Routes 0, 1 and 2 take different indirect calls. Odd routes also run the
//! crossing-store loop. The native version is an independent byte oracle.
#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;

#[inline(never)]
fn mix(x: u64) -> u64 {
    x.rotate_left(9) ^ x.wrapping_add(0x543)
}

#[inline(never)]
fn other(x: u64) -> u64 {
    x.wrapping_mul(37) ^ (x >> 5)
}

#[inline(never)]
fn third(x: u64) -> u64 {
    x.wrapping_sub(0x819).rotate_right(13)
}

static DISPATCH: [fn(u64) -> u64; 3] = [mix, other, third];

// Both subtrees and their caller need their own frame. mix is called from
// here and directly from run with a different stack pointer.
#[inline(never)]
fn tree(x: u64, depth: u8) -> u64 {
    if depth == 0 {
        return mix(x) ^ x;
    }
    let left = tree(x ^ 17, depth - 1);
    let right = tree(x.rotate_left(7), depth - 1);
    left.wrapping_add(right) ^ x
}

// Keep the actual instructions even on strict-alignment targets. The buffer
// is 8-byte aligned and every access is wholly inside the two cells.
fn scatter(cells: &mut [u64; 2], offset: usize, x: u64) -> u64 {
    assert!((1..=7).contains(&offset));
    let p = unsafe { cells.as_mut_ptr().cast::<u8>().add(offset) };
    macro_rules! roundtrip {
        ($store:literal, $load:literal, $ty:ty, $v:expr) => {{
            let v = $v;
            #[cfg(all(target_os = "zkvm", target_arch = "riscv64"))]
            unsafe {
                let r: u64;
                core::arch::asm!(
                    concat!($store, " {v}, 0({p})"),
                    concat!($load, " {r}, 0({p})"),
                    p = in(reg) p, v = in(reg) v, r = lateout(reg) r, options(nostack)
                );
                r
            }
            #[cfg(not(all(target_os = "zkvm", target_arch = "riscv64")))]
            unsafe {
                p.cast::<$ty>().write_unaligned(v as $ty);
                p.cast::<$ty>().read_unaligned() as u64
            }
        }};
    }
    let a = roundtrip!("sd", "ld", u64, x);
    let b = roundtrip!("sw", "lwu", u32, a >> 11);
    let c = roundtrip!("sh", "lhu", u16, b >> 3);
    let d = roundtrip!("sb", "lbu", u8, c >> 5);
    a ^ b ^ c ^ d ^ cells[0] ^ cells[1]
}

fn run() -> usize {
    let mut header = [0];
    if read(&mut header) != 1 {
        return 1;
    }
    let seed = header[0];
    let route = (seed >> 8) as u8 as usize;
    let which = route % 3;
    let n = 1 + which;
    let start = route & 1;
    let mut data = [0; 4];
    if read(&mut data[start..start + n]) != n {
        return 2;
    }
    let f = opaque(DISPATCH[which]);
    let mut x = f(mix(seed) ^ data[start]);
    let mut cells = [x, data[start + n - 1]];
    if start != 0 {
        for i in 1..=7 {
            x = scatter(&mut cells, i, x);
        }
    } else {
        x ^= tree(x, (seed >> 16) as u8 & 3);
    }
    for i in 0..seed as u8 {
        x = opaque(x.rotate_left(3).wrapping_add(i as u64) ^ seed);
    }
    cells[1] ^= scatter(&mut cells, 7, x);
    let bytes = unsafe { core::slice::from_raw_parts(cells.as_ptr().cast::<u8>(), 16) };
    write(&bytes[which..which + 9 + (route & 3)]);
    0
}

entry!(run);
