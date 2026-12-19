#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
// Nullstar's published multiplication benchmark (tests/fixtures/benchmarks/mul-chain.elf at nullstar 8b57719, the 88%
// mul-chain of the Binary Jolt paper), same instruction stream: a block takes the full product of (x, y), then three
// more full products of the previous (lo, hi), and x = lo ^ hi; blocks alternate (s0, s1) -> s0 and (s1, s0) -> s1,
// 16 blocks (144 instructions, 128 multiplies) an iteration plus ADDI, BNEZ. Theirs runs 229,823 iterations (2^25
// cycles); 28,720 here fill 2^22.
const ITERATIONS: u64 = 28_720;
#[cfg(not(all(target_os = "zkvm", target_arch = "riscv64")))]
fn full(x: u64, y: u64) -> (u64, u64) {
    let p = x as u128 * y as u128;
    (p as u64, (p >> 64) as u64)
}
fn run() -> usize {
    let iters: u64 = opaque(ITERATIONS);
    let (mut s0, mut s1): (u64, u64) = (0x243F_6A88_85A3_08D3, 0x1319_8A2E_0370_7344);
    marker(1);
    #[cfg(all(target_os = "zkvm", target_arch = "riscv64"))]
    unsafe {
        core::arch::asm!(
            "2:",
            ".rept 8",
            "mul {t1}, {s0}, {s1}", "mulhu {t2}, {s0}, {s1}",
            "mul {t3}, {t1}, {t2}", "mulhu {t4}, {t1}, {t2}",
            "mul {t1}, {t3}, {t4}", "mulhu {t2}, {t3}, {t4}",
            "mul {t3}, {t1}, {t2}", "mulhu {t4}, {t1}, {t2}",
            "xor {s0}, {t3}, {t4}",
            "mul {t1}, {s1}, {s0}", "mulhu {t2}, {s1}, {s0}",
            "mul {t3}, {t1}, {t2}", "mulhu {t4}, {t1}, {t2}",
            "mul {t1}, {t3}, {t4}", "mulhu {t2}, {t3}, {t4}",
            "mul {t3}, {t1}, {t2}", "mulhu {t4}, {t1}, {t2}",
            "xor {s1}, {t3}, {t4}",
            ".endr",
            "addi {n}, {n}, -1",
            "bnez {n}, 2b",
            s0 = inout(reg) s0, s1 = inout(reg) s1, n = inout(reg) iters => _,
            t1 = out(reg) _, t2 = out(reg) _, t3 = out(reg) _, t4 = out(reg) _,
            options(nomem, nostack),
        );
    }
    #[cfg(not(all(target_os = "zkvm", target_arch = "riscv64")))]
    for _ in 0..iters * 8 {
        for k in 0..2 {
            let (x, y) = if k == 0 { (s0, s1) } else { (s1, s0) };
            let (a, b) = full(x, y);
            let (a, b) = full(a, b);
            let (a, b) = full(a, b);
            let (a, b) = full(a, b);
            if k == 0 { s0 = a ^ b } else { s1 = a ^ b }
        }
    }
    marker(2);
    write_hex(&s0.to_le_bytes());
    write_hex(&s1.to_le_bytes());
    0
}
entry!(run);
