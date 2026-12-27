//! Runtime of the rvlift benchmark guests.
//!
//! On the zkVM targets (`riscv64im-succinct-zkvm-elf`, `riscv32im-succinct-zkvm-elf`), `_start`
//! sets `sp` and calls the guest; the calls are ECALLs of the ABI of `RvLift.Isa.Sem`:
//! `a7 = 93` exit(a0), `a7 = 64` write(fd = a0 = 1, ptr = a1, len = a2), `a7 = 0x100` marker(a0),
//! which delimits the measured region, `a7 = 63` read(fd = a0 = 0, ptr = a1, len = a2) of the private input. On any other target the same guests run natively
//! (standard input and output, process exit status), which gives their expected outputs.
#![cfg_attr(target_os = "zkvm", no_std)]

pub mod art;

#[cfg(target_os = "zkvm")]
mod rt {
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
    /// Fill `words` from the private input; how many whole words it held.
    pub fn read(words: &mut [u64]) -> usize {
        let mut n = 0usize;
        unsafe { asm!("ecall", inlateout("a0") n, in("a1") words.as_mut_ptr(), in("a2") 8 * words.len(), in("a7") 63usize) }
        n / 8
    }

    #[panic_handler]
    fn panic(_: &core::panic::PanicInfo) -> ! {
        exit(101)
    }
}

#[cfg(not(target_os = "zkvm"))]
mod rt {
    pub fn exit(code: usize) -> ! {
        std::process::exit(code as i32)
    }
    pub fn marker(_id: usize) {}
    pub fn write(bytes: &[u8]) {
        use std::io::Write;
        std::io::stdout().write_all(bytes).unwrap();
    }
    pub fn read(words: &mut [u64]) -> usize {
        use std::io::Read;
        for (k, w) in words.iter_mut().enumerate() {
            let mut b = [0u8; 8];
            if std::io::stdin().read_exact(&mut b).is_err() { return k; }
            *w = u64::from_le_bytes(b);
        }
        words.len()
    }
}

pub use rt::{exit, marker, read, write};

/// Write the first `n` bytes of `words`.
pub fn write_digest_tail(words: &[u64], n: usize) {
    // the words' own bytes: both the guest and the machines it runs on natively are little-endian
    write(&unsafe { core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), 8 * words.len()) }[..n]);
}

pub fn write_digest(d: &art::Digest) { write_digest_tail(d, art::DIGEST_BYTES); }

pub fn write_hex(bytes: &[u8]) {
    let hex = b"0123456789abcdef";
    let mut buf = [0u8; 2];
    for b in bytes {
        buf[0] = hex[(b >> 4) as usize];
        buf[1] = hex[(b & 15) as usize];
        write(&buf);
    }
    write(b"\n");
}

/// Opaque value so the optimiser cannot fold the benchmark away.
#[inline(always)]
pub fn opaque<T>(x: T) -> T {
    core::hint::black_box(x)
}

/// The guest's entry: `entry!(run)` with `fn run() -> usize` returning the exit code.
#[macro_export]
macro_rules! entry {
    ($run:path) => {
        #[cfg(target_os = "zkvm")]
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
        #[cfg(target_os = "zkvm")]
        #[no_mangle]
        extern "C" fn __rv_main() -> usize {
            $run()
        }
        #[cfg(not(target_os = "zkvm"))]
        fn main() {
            $crate::exit($run())
        }
    };
}

pub mod kv_sdk;
pub mod timelock;

/// Entry point for a registered K-slot KV guest. The book enforces the exact
/// input and output byte lengths, including the signed context and deltas.
pub fn kv_contract<const K: usize>(
    apply: fn(&kv_sdk::ContractCtx, &mut kv_sdk::KvStore<'_>) -> Result<(), kv_sdk::Error>,
) -> usize {
    use kv_sdk::*;
    // Keep the mark in the loaded image, also under LTO: a key hashes the image, and
    // the emitter finds the mark there. The rows, the caller and the intent are advice
    // here, so no book that leaves them unchecked may take this guest.
    static KV_ABI: [u8; 16] = *b"SSQKV-CALLER-v01";
    core::hint::black_box(&KV_ABI);
    let mut rows = [[0; ROW]; K];
    let mut place = [0; CONTEXT];
    if read(rows.as_flattened_mut()) != K * ROW || read(&mut place) != CONTEXT { return 1; }
    let ctx = ContractCtx::decode(&place);
    let Ok(mut db) = KvStore::open(&mut rows) else { return 2 };
    if apply(&ctx, &mut db).is_err() { return 3; }
    write_digest_tail(rows.as_flattened(), K * ROW * 8);
    write_digest_tail(&ctx.gains(), 16);
    0
}
