// SPDX-License-Identifier: AGPL-3.0-or-later
//! [`private_runtime::run`] as a program. Its input is a transcript after the number of its words. It is no program of a ledger: whoever
//! runs it answers its invocations, each of which asks to chain blocks of 32 bytes (`sol_invoke_signed_c(state, blocks, n, out, 0)`), or, the last,
//! publishes a digest (`(digest, 0, 0, 0, 1)`).
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
mod program {
    use core::alloc::{GlobalAlloc, Layout};
    use pinocchio::syscalls::sol_invoke_signed_c;
    use private_runtime::{Dg, Host};

    pinocchio::nostd_panic_handler!();

    const HEAP: u64 = 3 << 32;
    const HEAP_LEN: u64 = 1 << 20;

    /// The heap from below. Its first word is where it is free, which [`entrypoint`] sets: nothing is taken for zero that was not written.
    struct Bump;

    unsafe impl GlobalAlloc for Bump {
        #[inline]
        unsafe fn alloc(&self, l: Layout) -> *mut u8 {
            let at = HEAP as *mut u64;
            let from = (unsafe { *at }).next_multiple_of(l.align() as u64);
            let to = from + l.size() as u64;
            if to > HEAP + HEAP_LEN {
                return core::ptr::null_mut();
            }
            unsafe { *at = to };
            from as *mut u8
        }
        #[inline]
        unsafe fn dealloc(&self, _: *mut u8, _: Layout) {}
    }

    #[global_allocator]
    static ALLOCATOR: Bump = Bump;

    struct Asked;

    impl Host for Asked {
        #[inline(always)]
        fn chain(&self, state: &Dg, blocks: &[Dg]) -> Dg {
            let mut out = core::mem::MaybeUninit::<Dg>::uninit();
            unsafe {
                sol_invoke_signed_c(state.as_ptr().cast(), blocks.as_ptr().cast(), blocks.len() as u64, out.as_mut_ptr().cast(), 0);
                out.assume_init()
            }
        }
    }

    /// # Safety
    /// `input` is the program's input.
    #[unsafe(no_mangle)]
    pub unsafe extern "C" fn entrypoint(input: *const u64) -> u64 {
        unsafe { *(HEAP as *mut u64) = HEAP + 8 };
        let n = unsafe { *input } as usize;
        if n >= 1 << 28 {
            return 1;
        }
        let transcript = unsafe { core::slice::from_raw_parts(input.add(1), n) };
        match private_runtime::run(&Asked, transcript) {
            Ok(d) => {
                unsafe { sol_invoke_signed_c(d.as_ptr().cast(), core::ptr::null(), 0, core::ptr::null(), 1) };
                0
            }
            Err(e) => e as u64,
        }
    }
}
