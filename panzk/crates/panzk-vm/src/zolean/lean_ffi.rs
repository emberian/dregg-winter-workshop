//! All raw pointers are scoped to one synchronous call. The bridge owns all
//! Lean objects. No Rust slice is installed as a Lean heap allocation.
use std::sync::Once;

unsafe extern "C" {
    fn panzk_init() -> i32;
    #[cfg(feature = "full")]
    fn dww_slot_init() -> i32;
    fn lean_initialize_thread();
    fn lean_finalize_thread();
    fn panzk_run(
        kind: u32,
        levels: *const u64,
        nl: usize,
        input: *const u64,
        ni: usize,
        output: *mut u64,
        no: usize,
    ) -> usize;
}

// SAFETY: bridge.c passes a local eight-word array and a disjoint four-word result.
#[unsafe(no_mangle)]
unsafe extern "C" fn panzk_rust_ts12(input: *const [u64; 8], output: *mut [u64; 4]) {
    unsafe { output.write(super::ts12(input.read())) }
}

struct Thread;
impl Drop for Thread {
    fn drop(&mut self) {
        // SAFETY: paired with this thread's initialization, after its last kernel.
        unsafe { lean_finalize_thread() }
    }
}
thread_local! {
    static THREAD:Thread = {
        // SAFETY: once per calling thread, after module initialization.
        unsafe {lean_initialize_thread()}
        Thread
    };
}

/// Initialize the runtime and the modules of everything linked, once per process: `solana_slot`'s
/// receivers first, because their closure holds the `Lean` package, whose initializers throw once any
/// module's initialization has been marked as ended.
fn ensure_init() {
    static INIT: Once = Once::new();
    // SAFETY: serialize initialization of the statically linked Lean modules.
    INIT.call_once(|| {
        #[cfg(feature = "full")]
        assert_eq!(unsafe { dww_slot_init() }, 1, "the Lean receiver's modules did not initialize");
        assert_eq!(
            unsafe { panzk_init() },
            1,
            "Lean module initialization failed"
        )
    });
}

/// Run `f` on this thread as a Lean thread: every thread that calls into the statically linked
/// Lean code (these kernels, `solana_slot`'s receiver) is initialized once, here, after the modules.
pub(crate) fn on_lean_thread<R>(f: impl FnOnce() -> R) -> R {
    ensure_init();
    THREAD.with(|_| f())
}

pub(super) fn run(kind: u32, levels: &[u64], input: &[u64], output: &mut [u64]) -> bool {
    ensure_init();
    if output.is_empty() {
        return input.is_empty() && kind <= 2;
    }
    on_lean_thread(|| {
        // SAFETY: byte sizes describe the borrowed slices exactly. No buffer
        // aliases the output, and the bridge retains no pointers on return.
        let copies = unsafe {
            panzk_run(
                kind,
                levels.as_ptr(),
                size_of_val(levels),
                input.as_ptr(),
                size_of_val(input),
                output.as_mut_ptr(),
                size_of_val(output),
            )
        };
        if copies == usize::MAX {
            return false;
        }
        #[cfg(test)]
        assert_eq!(
            copies, 0,
            "Lean copied a shared output buffer in kernel {kind}"
        );
        true
    })
}

#[test]
fn accelerator_matches_lean_rounds() {
    for i in 0..256u64 {
        let block =
            std::array::from_fn(|j| i.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(7 * j as u32));
        let mut out = [0; 4];
        assert!(run(3, &[], &block, &mut out));
        assert_eq!(out, super::ts12(block));
    }
}
