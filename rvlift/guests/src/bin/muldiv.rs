#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
// Every RV64M operation and every shift by a register, on operands no constant folding sees: a xorshift state gives `a`,
// and `b` is the state shifted right arithmetically by six of its own bits, so `b` takes every magnitude and is often
// 0 or -1; `m` is the sign bit of `a` alone, so `m / b` is the signed overflow whenever `b` is -1 and `a` is negative.
// The results are folded into an accumulator, which the guest writes. The native build computes the same with the
// manual's definitions, for the expected output.
const ITERATIONS: u64 = 400;

macro_rules! op {
    ($name:ident, $asm:literal, |$a:ident, $b:ident| $e:expr) => {
        #[inline(always)]
        fn $name($a: u64, $b: u64) -> u64 {
            #[cfg(all(target_os = "zkvm", target_arch = "riscv64"))]
            unsafe {
                let r: u64;
                core::arch::asm!(concat!($asm, " {r}, {a}, {b}"), r = out(reg) r, a = in(reg) $a, b = in(reg) $b,
                    options(pure, nomem, nostack));
                r
            }
            #[cfg(not(all(target_os = "zkvm", target_arch = "riscv64")))]
            $e
        }
    };
}
fn sx(x: i32) -> u64 { x as i64 as u64 }
op!(div, "div", |a, b| if b == 0 { !0 } else { (a as i64).wrapping_div(b as i64) as u64 });
op!(divu, "divu", |a, b| if b == 0 { !0 } else { a / b });
op!(rem, "rem", |a, b| if b == 0 { a } else { (a as i64).wrapping_rem(b as i64) as u64 });
op!(remu, "remu", |a, b| if b == 0 { a } else { a % b });
op!(divw, "divw", |a, b| if b as u32 == 0 { !0 } else { sx((a as i32).wrapping_div(b as i32)) });
op!(divuw, "divuw", |a, b| if b as u32 == 0 { !0 } else { sx((a as u32 / b as u32) as i32) });
op!(remw, "remw", |a, b| if b as u32 == 0 { sx(a as i32) } else { sx((a as i32).wrapping_rem(b as i32)) });
op!(remuw, "remuw", |a, b| if b as u32 == 0 { sx(a as i32) } else { sx((a as u32 % b as u32) as i32) });
op!(mulh, "mulh", |a, b| ((a as i64 as i128 * b as i64 as i128) >> 64) as u64);
op!(mulhu, "mulhu", |a, b| ((a as u128 * b as u128) >> 64) as u64);
op!(mulw, "mulw", |a, b| sx((a as i32).wrapping_mul(b as i32)));
op!(mulhsu, "mulhsu", |a, b| ((a as i64 as i128).wrapping_mul(b as i128) >> 64) as u64);
op!(sll, "sll", |a, b| a << (b & 63));
op!(srl, "srl", |a, b| a >> (b & 63));
op!(sra, "sra", |a, b| ((a as i64) >> (b & 63)) as u64);
op!(sllw, "sllw", |a, b| sx((a as i32) << (b & 31)));
op!(srlw, "srlw", |a, b| sx((a as u32 >> (b & 31)) as i32));
op!(sraw, "sraw", |a, b| sx((a as i32) >> (b & 31)));
op!(slt, "slt", |a, b| ((a as i64) < (b as i64)) as u64);

fn run() -> usize {
    let mut a: u64 = opaque(0x243F_6A88_85A3_08D3);
    let mut acc: u64 = 0;
    marker(1);
    for _ in 0..opaque(ITERATIONS) {
        a ^= a << 13;
        a ^= a >> 7;
        a ^= a << 17;
        let b = sra(a.rotate_left(32), a);
        let m = a & (1 << 63);
        for r in [
            div(a, b), rem(a, b), divu(a, b), remu(a, b), divw(a, b), remw(a, b), divuw(a, b), remuw(a, b),
            div(m, b), rem(m, b), divw(m >> 32, b), remw(m >> 32, b), mulh(a, b), mulhsu(a, b), mulhu(a, b), a.wrapping_mul(b), mulw(a, b),
            sll(b, a), srl(b, a), sllw(b, a), srlw(b, a), sraw(b, a), slt(a, b),
        ] {
            acc = acc.rotate_left(5) ^ r;
        }
    }
    marker(2);
    write_hex(&acc.to_le_bytes());
    0
}
entry!(run);
