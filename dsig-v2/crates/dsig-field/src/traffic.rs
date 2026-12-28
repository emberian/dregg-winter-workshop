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
    /// User-mode instructions retired by the thread that took the first snapshot (Linux
    /// `perf_event_open`; worker threads are added only when they exit, so it is the whole count
    /// with `DSIG_THREADS=1`; `0` where no counter opens).
    pub instructions: u64,
    /// The operations counted so far ([`crate::opcount::snapshot`]; zeros without the `opcount`
    /// feature).
    pub ops: [u64; crate::opcount::OPS.len()],
    /// The process's resident bytes at the later snapshot, and the most there had been by then
    /// ([`resident`]).
    pub resident: [u64; 2],
    /// Bytes of the large tables in existence at the later snapshot, and the most there had been by then
    /// ([`crate::arena::live_bytes`]).
    pub tables: [u64; 2],
}

impl Traffic {
    /// The traffic since `earlier`.
    pub fn since(self, earlier: Traffic) -> Traffic {
        Traffic {
            read: self.read.wrapping_sub(earlier.read),
            written: self.written.wrapping_sub(earlier.written),
            faults: self.faults.wrapping_sub(earlier.faults),
            instructions: self.instructions.wrapping_sub(earlier.instructions),
            ops: core::array::from_fn(|i| self.ops[i].wrapping_sub(earlier.ops[i])),
            resident: self.resident,
            tables: self.tables,
        }
    }
}

impl core::fmt::Display for Traffic {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let mb = |b: u64| b as f64 / (1u64 << 20) as f64;
        write!(f, "r {:.1} MiB, w {:.1} MiB, {} faults", mb(self.read), mb(self.written), self.faults)?;
        if self.instructions > 0 {
            write!(f, ", {:.1} M instr", self.instructions as f64 / 1e6)?;
        }
        if self.ops.iter().any(|&n| n != 0) {
            write!(f, "; ")?;
            crate::opcount::fmt_counts(&self.ops, f)?;
        }
        if self.resident[1] > 0 {
            let gb = |b: u64| b as f64 / (1u64 << 30) as f64;
            write!(f, "; tables {:.2} GiB, peak {:.2} GiB; resident {:.2} GiB, peak {:.2} GiB", gb(self.tables[0]), gb(self.tables[1]), gb(self.resident[0]), gb(self.resident[1]))?;
        }
        Ok(())
    }
}

/// Record one pass that reads `read` bytes and writes `written` bytes.
#[inline]
pub fn stream(read: usize, written: usize) {
    crate::watchdog::pulse();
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
        instructions: instructions(),
        ops: crate::opcount::snapshot(),
        resident: resident(),
        #[cfg(feature = "std")]
        tables: crate::arena::live_bytes(),
        #[cfg(not(feature = "std"))]
        tables: [0; 2],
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

/// The process's resident bytes now and the most there ever were (`VmRSS` and `VmHWM` of
/// `/proc/self/status`, Linux), zeros elsewhere. A phase in which the second number grew is where
/// the process's peak was.
pub fn resident() -> [u64; 2] {
    #[cfg(all(feature = "std", target_os = "linux"))]
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        let field = |name: &str| {
            let line = status.lines().find_map(|l| l.strip_prefix(name))?;
            Some(line.trim().trim_end_matches(" kB").parse::<u64>().ok()? << 10)
        };
        return [field("VmRSS:").unwrap_or(0), field("VmHWM:").unwrap_or(0)];
    }
    [0; 2]
}

/// User-mode instructions retired so far ([`Traffic::instructions`]).
pub fn instructions() -> u64 {
    #[cfg(all(feature = "std", target_os = "linux"))]
    {
        static FD: std::sync::OnceLock<i32> = std::sync::OnceLock::new();
        return hardware_counter(&FD, 1);
    }
    #[allow(unreachable_code)]
    0
}

/// User-mode CPU cycles so far, counted as [`instructions`] counts: the calling thread's, with
/// worker threads added when they exit; `0` where no counter opens.
pub fn cycles() -> u64 {
    #[cfg(all(feature = "std", target_os = "linux"))]
    {
        static FD: std::sync::OnceLock<i32> = std::sync::OnceLock::new();
        return hardware_counter(&FD, 0);
    }
    #[allow(unreachable_code)]
    0
}

/// The count of the hardware event `config` (`PERF_COUNT_HW_CPU_CYCLES` is 0,
/// `PERF_COUNT_HW_INSTRUCTIONS` is 1), from a counter opened once and kept in `fd`.
#[cfg(all(feature = "std", target_os = "linux"))]
fn hardware_counter(fd: &std::sync::OnceLock<i32>, config: u64) -> u64 {
    let fd = *fd.get_or_init(|| {
        // `struct perf_event_attr` as its first 64 bytes (`PERF_ATTR_SIZE_VER0`): type
        // `PERF_TYPE_HARDWARE`, the event, flags `inherit`, `exclude_kernel`, `exclude_hv`.
        let mut attr = [0u64; 8];
        attr[0] = 64u64 << 32;
        attr[1] = config;
        attr[5] = (1 << 1) | (1 << 5) | (1 << 6);
        // SAFETY: `attr` is a valid `perf_event_attr` of the size it declares; the call
        // returns a descriptor or -1.
        unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 0) as i32 }
    });
    if fd >= 0 {
        let mut count = 0u64;
        // SAFETY: reading one `u64` count from the counter's descriptor into `count`.
        if unsafe { libc::read(fd, (&mut count as *mut u64).cast(), 8) } == 8 {
            return count;
        }
    }
    0
}
