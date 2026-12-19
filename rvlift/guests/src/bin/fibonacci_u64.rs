#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
// Binary Jolt's fibonacci-u64 workload (scripts/perf/eval_guests/fibonacci-u64 of a16z/binary-jolt): fib(n) by 64-bit
// wrapping addition, `for _ in 1..n`, five instructions an iteration; n = 838,815 fills their 2^22-cycle trace.
fn run() -> usize {
    let n: u32 = opaque(838_815);
    let (mut a, mut b): (u64, u64) = (0, 1);
    marker(1);
    for _ in 1..n { let s = a.wrapping_add(b); a = b; b = s; }
    marker(2);
    write_hex(&b.to_le_bytes());
    0
}
entry!(run);
