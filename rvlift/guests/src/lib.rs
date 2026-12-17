#![no_std]
// Minimal runtime for the census guests: _start sets sp/gp, calls main, exits through ecall.
// ecall a7=93: exit(a0). a7=0x100: region marker a0. a7=64: write(fd=a0, ptr=a1, len=a2).
use core::arch::asm;

#[inline(always)]
pub fn exit(code: usize) -> ! {
    unsafe { asm!("ecall", in("a0") code, in("a7") 93usize, options(noreturn)) }
}
#[inline(always)]
pub fn marker(id: usize) {
    unsafe { asm!("ecall", in("a0") id, in("a7") 0x100usize) }
}
pub fn write(bytes: &[u8]) {
    unsafe { asm!("ecall", in("a0") 1usize, in("a1") bytes.as_ptr(), in("a2") bytes.len(), in("a7") 64usize) }
}
pub fn write_hex(bytes: &[u8]) {
    let hex = b"0123456789abcdef";
    let mut buf = [0u8; 2];
    for b in bytes { buf[0] = hex[(b >> 4) as usize]; buf[1] = hex[(b & 15) as usize]; write(&buf); }
    write(b"\n");
}
/// Opaque value so the optimiser cannot fold the benchmark away.
#[inline(always)]
pub fn opaque<T>(x: T) -> T { core::hint::black_box(x) }

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { exit(101) }

#[macro_export]
macro_rules! entry {
    ($main:path) => {
        core::arch::global_asm!(
            ".section .text._start",
            ".global _start",
            "_start:",
            "li sp, 0x7ff00000",
            "call {m}",
            "li a7, 93",
            "ecall",
            m = sym __rv_main,
        );
        #[no_mangle]
        extern "C" fn __rv_main() -> usize { $main() }
    };
}
