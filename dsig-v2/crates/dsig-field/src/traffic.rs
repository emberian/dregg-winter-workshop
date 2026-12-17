//! Bytes streamed by the large passes over memory, for the phase traces (`DSIG_SLAB_TRACE`,
//! `DSIG_PCS_TRACE`): every pass over a table that does not fit in cache records, once, the bytes
//! it reads and writes (table size times passes, not exact to the byte), and a phase's traffic is
//! the difference of two [`snapshot`]s. Unlike a time it does not depend on the machine.
//! Recording is one relaxed atomic add per pass; a work-in-cache kernel records nothing.

#[cfg(target_has_atomic = "64")]
static READ: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);
#[cfg(target_has_atomic = "64")]
static WRITTEN: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

/// Bytes read and written so far, and the process's minor page faults (under `std` on Linux:
/// each is a fresh page the kernel zeroed and mapped, `4 KiB` or a `2 MiB` huge page).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Traffic {
    pub read: u64,
    pub written: u64,
    pub faults: u64,
}

impl Traffic {
    /// The traffic since `earlier`.
    pub fn since(self, earlier: Traffic) -> Traffic {
        Traffic {
            read: self.read.wrapping_sub(earlier.read),
            written: self.written.wrapping_sub(earlier.written),
            faults: self.faults.wrapping_sub(earlier.faults),
        }
    }
}

impl core::fmt::Display for Traffic {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mb = |b: u64| b as f64 / (1u64 << 20) as f64;
        write!(f, "r {:.1} MiB, w {:.1} MiB, {} faults", mb(self.read), mb(self.written), self.faults)
    }
}

/// Record one pass that reads `read` bytes and writes `written` bytes.
#[inline]
pub fn stream(read: usize, written: usize) {
    #[cfg(target_has_atomic = "64")]
    {
        READ.fetch_add(read as u64, core::sync::atomic::Ordering::Relaxed);
        WRITTEN.fetch_add(written as u64, core::sync::atomic::Ordering::Relaxed);
    }
    #[cfg(not(target_has_atomic = "64"))]
    let _ = (read, written);
}

/// Record one pass over `n` elements of type `T` read from `reads` tables and written to `writes`.
#[inline]
pub fn pass<T>(n: usize, reads: usize, writes: usize) {
    let b = n * core::mem::size_of::<T>();
    stream(b * reads, b * writes);
}

/// The traffic recorded so far.
pub fn snapshot() -> Traffic {
    #[cfg(target_has_atomic = "64")]
    return Traffic {
        read: READ.load(core::sync::atomic::Ordering::Relaxed),
        written: WRITTEN.load(core::sync::atomic::Ordering::Relaxed),
        faults: minor_faults(),
    };
    #[cfg(not(target_has_atomic = "64"))]
    Traffic::default()
}

/// The process's minor page faults so far (`getrusage`, Linux), `0` elsewhere.
pub fn minor_faults() -> u64 {
    #[cfg(all(feature = "std", target_os = "linux"))]
    {
        // SAFETY: `getrusage` writes the whole `rusage` it is given, which is plain data.
        let mut usage: libc::rusage = unsafe { core::mem::zeroed() };
        if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } == 0 {
            return usage.ru_minflt as u64;
        }
    }
    0
}
