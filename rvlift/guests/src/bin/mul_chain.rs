#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
// Nullstar's full-product chain (tools/fixture-guests/asm/gen_mul_chain.py of LayerZero-Labs/nullstar, the 50% mul-chain
// of the Binary Jolt paper): per step (lo, hi) = s0 * s1, s0 = lo ^ hi, s1 = s1 + s0; 64 steps an iteration of
// MUL, MULHU, XOR, ADD, then the counter's ADDI and BNEZ. 16,256 iterations = their 2^22 - 8 step program.
const ITERATIONS: u64 = 16_256;
fn run() -> usize {
    let iters: u64 = opaque(ITERATIONS);
    let (mut s0, mut s1): (u64, u64) = (0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344);
    marker(1);
    #[cfg(all(target_os = "zkvm", target_arch = "riscv64"))]
    unsafe {
        core::arch::asm!(
            "2:",
            ".rept 64",
            "mul {t1}, {s0}, {s1}",
            "mulhu {t2}, {s0}, {s1}",
            "xor {s0}, {t1}, {t2}",
            "add {s1}, {s1}, {s0}",
            ".endr",
            "addi {n}, {n}, -1",
            "bnez {n}, 2b",
            s0 = inout(reg) s0, s1 = inout(reg) s1, n = inout(reg) iters => _,
            t1 = out(reg) _, t2 = out(reg) _,
            options(nomem, nostack),
        );
    }
    #[cfg(not(all(target_os = "zkvm", target_arch = "riscv64")))]
    for _ in 0..iters * 64 {
        let p = s0 as u128 * s1 as u128;
        s0 = (p as u64) ^ ((p >> 64) as u64);
        s1 = s1.wrapping_add(s0);
    }
    marker(2);
    write_hex(&s0.to_le_bytes());
    write_hex(&s1.to_le_bytes());
    0
}
entry!(run);
