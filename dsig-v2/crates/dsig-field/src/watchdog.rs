// SPDX-License-Identifier: AGPL-3.0-or-later
//! Progress of the operation on this thread. Other proofs and background checks
//! must never renew a stalled worker's lease. No hook on wasm or without std.

#[cfg(all(feature = "std", not(target_arch = "wasm32")))]
mod imp {
    use std::cell::{Cell, RefCell};
    use std::rc::Rc;

    type Hook = Rc<dyn Fn()>;

    thread_local! {
        static ACTIVE: Cell<bool> = const { Cell::new(false) };
        static HOOK: RefCell<Option<Hook>> = const { RefCell::new(None) };
    }

    /// Report work completed by the calling thread while running `f`.
    pub fn scope<T>(hook: impl Fn() + 'static, f: impl FnOnce() -> T) -> T {
        struct Guard(Option<Hook>);
        impl Drop for Guard {
            fn drop(&mut self) {
                ACTIVE.set(self.0.is_some());
                HOOK.replace(self.0.take());
            }
        }

        let _guard = Guard(HOOK.replace(Some(Rc::new(hook))));
        ACTIVE.set(true);
        f()
    }

    #[cold]
    fn pulse_slow() {
        let hook = HOOK.with(|h| h.borrow().clone());
        if let Some(f) = hook {
            f();
        }
    }

    /// A bounded step of work finished on this thread.
    #[inline(always)]
    pub fn pulse() {
        if ACTIVE.get() {
            pulse_slow();
        }
    }

    #[test]
    fn scope_is_thread_local_and_restores_the_previous_hook() {
        let count = Rc::new(Cell::new(0));
        let outer = count.clone();
        scope(move || outer.set(outer.get() + 1), || {
            pulse();
            std::thread::spawn(pulse).join().unwrap();
            assert_eq!(count.get(), 1);
            let inner = count.clone();
            scope(move || inner.set(inner.get() + 10), pulse);
            assert_eq!(count.get(), 11);
            pulse();
        });
        pulse();
        assert_eq!(count.get(), 12);
    }
}

#[cfg(all(feature = "std", not(target_arch = "wasm32")))]
pub use imp::{pulse, scope};

#[cfg(not(all(feature = "std", not(target_arch = "wasm32"))))]
#[inline(always)]
pub fn pulse() {}

/// Run the same operation without progress reporting on targets without a hook.
#[cfg(not(all(feature = "std", not(target_arch = "wasm32"))))]
#[inline(always)]
pub fn scope<T>(_hook: impl Fn() + 'static, f: impl FnOnce() -> T) -> T {
    f()
}
