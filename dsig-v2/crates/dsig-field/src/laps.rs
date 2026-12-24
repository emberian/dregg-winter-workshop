// SPDX-License-Identifier: AGPL-3.0-or-later
//! Where a prover's time goes: with `DSIG_SLAB_TRACE=1` in the environment (needs `std`) each phase is a line on standard
//! error, its wall time and what was counted in it ([`crate::traffic`]). Without it nothing is timed or said.

/// Whether phases are timed.
pub fn enabled() -> bool {
    #[cfg(feature = "std")]
    {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *ON.get_or_init(|| std::env::var_os("DSIG_SLAB_TRACE").is_some_and(|v| v != "0"))
    }
    #[cfg(not(feature = "std"))]
    false
}

/// Phases one after another, on the thread that starts them.
pub struct Laps {
    #[cfg(feature = "std")]
    since: Option<(&'static str, std::time::Instant, crate::traffic::Traffic)>,
}

impl Laps {
    /// `tag` begins each line.
    pub fn start(tag: &'static str) -> Self {
        #[cfg(not(feature = "std"))]
        let _ = tag;
        Self {
            #[cfg(feature = "std")]
            since: enabled().then(|| (tag, std::time::Instant::now(), crate::traffic::snapshot())),
        }
    }

    /// Say the phase that ends here, and begin the next.
    pub fn lap(&mut self, what: &str) {
        #[cfg(not(feature = "std"))]
        let _ = what;
        #[cfg(feature = "std")]
        if let Some((tag, began, before)) = &mut self.since {
            let ms = began.elapsed().as_secs_f64() * 1e3;
            std::eprintln!("[{tag}] {ms:>9.3} ms  {what}  ({})", crate::traffic::snapshot().since(*before));
            (*began, *before) = (std::time::Instant::now(), crate::traffic::snapshot());
        }
    }
}

/// The parts of a phase whose tasks each do all `N` of them: the time of each part, over all threads.
pub struct Parts<const N: usize> {
    #[cfg(feature = "std")]
    nanos: Option<[core::sync::atomic::AtomicU64; N]>,
}

impl<const N: usize> Parts<N> {
    pub fn new(on: bool) -> Self {
        #[cfg(not(feature = "std"))]
        let _ = on;
        Self {
            #[cfg(feature = "std")]
            nanos: on.then(|| [const { core::sync::atomic::AtomicU64::new(0) }; N]),
        }
    }

    /// `f`, which is some of part `n`.
    #[inline]
    pub fn of<R>(&self, n: usize, f: impl FnOnce() -> R) -> R {
        #[cfg(not(feature = "std"))]
        let _ = n;
        #[cfg(feature = "std")]
        if let Some(nanos) = &self.nanos {
            let began = std::time::Instant::now();
            let r = f();
            nanos[n].fetch_add(began.elapsed().as_nanos() as u64, core::sync::atomic::Ordering::Relaxed);
            return r;
        }
        f()
    }

    pub fn say(&self, tag: &str, names: [&str; N]) {
        #[cfg(not(feature = "std"))]
        let _ = (tag, names);
        #[cfg(feature = "std")]
        for (name, nanos) in names.iter().zip(self.nanos.iter().flatten()) {
            std::eprintln!("[{tag}] {:>9.3} ms of all threads  {name}", nanos.load(core::sync::atomic::Ordering::Relaxed) as f64 / 1e6);
        }
    }
}
