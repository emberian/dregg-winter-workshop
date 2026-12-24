//! `DSIG_QAX_TRACE=1`: the wall time of each stage of [`crate::qax::prove_certificate`] and
//! [`crate::qax::verify_certificate`] and of the wiring sumcheck inside them, printed to stderr
//! (the Keccak-GKR's own phases are `DSIG_GKR_TRACE`). Off, a stage costs one load of a cached
//! flag.

/// The stage timer: one per proof or verification, every mark a line on stderr.
pub(crate) struct Stages {
    t0: Option<std::time::Instant>,
    last: std::cell::Cell<Option<std::time::Instant>>,
}

impl Stages {
    pub(crate) fn start() -> Self {
        static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        let on = *ON.get_or_init(|| std::env::var_os("DSIG_QAX_TRACE").is_some_and(|v| v != "0"));
        let now = on.then(std::time::Instant::now);
        Stages { t0: now, last: std::cell::Cell::new(now) }
    }

    pub(crate) fn mark(&self, what: &str) {
        if let Some(last) = self.last.get() {
            let now = std::time::Instant::now();
            eprintln!("[qax] {what:<16} {:>10.3} ms", (now - last).as_secs_f64() * 1e3);
            self.last.set(Some(now));
        }
    }

    /// [`Stages::mark`] of a stage that has a size.
    pub(crate) fn mark_sized(&self, what: &str, size: usize) {
        if self.last.get().is_some() {
            self.mark(&format!("{what}={size}"));
        }
    }

    /// Mark a stage that contains a sub-stage of `inner_ns`, printed separately.
    pub(crate) fn mark_with(&self, what: &str, inner: &str, inner_ns: u64) {
        if let (Some(last), Some(t0)) = (self.last.get(), self.t0) {
            let now = std::time::Instant::now();
            let all = (now - last).as_secs_f64() * 1e3;
            let ins = inner_ns as f64 / 1e6;
            eprintln!("[qax] {inner:<16} {ins:>10.3} ms");
            eprintln!("[qax] {what:<16} {:>10.3} ms", all - ins);
            eprintln!("[qax] total            {:>10.3} ms", (now - t0).as_secs_f64() * 1e3);
            self.last.set(Some(now));
        }
    }
}
