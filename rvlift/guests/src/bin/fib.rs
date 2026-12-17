#![cfg_attr(target_os = "zkvm", no_std, no_main)]
use rvguests::*;
// SP1/zkvm-perf style Fibonacci: n iterations of a wrapping add (u32 in their guest; here the native word).
fn run() -> usize {
    let n: u32 = opaque(300_000);
    let (mut a, mut b): (u32, u32) = (0, 1);
    marker(1);
    for _ in 0..n { let c = a.wrapping_add(b); a = b; b = c; }
    marker(2);
    write_hex(&a.to_le_bytes());
    0
}
entry!(run);
