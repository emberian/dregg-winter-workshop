//! Data parallelism: a persistent pool of worker threads under `std`; without it every operation
//! runs sequentially on the calling thread, so no-`std` targets (Solana SBF, embedded) compile the
//! same call sites unchanged.
//!
//! Every operation cuts its work into a fixed list of tasks (chunks of a slice, ranges of an index
//! set) whose boundaries depend only on the input length, the caller's grain and [`threads`], so a
//! result never depends on which thread ran which task. There are up to `TASKS_PER_THREAD` times
//! as many tasks as threads, taken in turn from a shared counter, so a thread that runs slower (an
//! efficiency core of a hybrid CPU, a core shared with another process) takes fewer of them
//! instead of holding up an evenly split dispatch. A dispatch claims the workers that are idle
//! at that moment, and the calling thread and the claimed workers take tasks from a shared counter
//! until none are left. Workers a dispatch did not need (the caller finished every task before they
//! picked the job up) are handed back without waiting for them; a dispatch made from inside a task
//! claims whatever workers are still idle, or runs its tasks on its own thread.
//!
//! An idle worker polls for its next job for a while (`DSIG_SPIN_US`) before it sleeps, so a
//! sequence of dispatches (a sum-check's rounds) costs about a cache-line transfer each rather
//! than a wake-up of every worker; a guest VM pays tens of microseconds per wake-up.
//!
//! Configuration, read once from the environment, and where that says nothing from what the program
//! asked for with [`configure`] before its first dispatch:
//! * `DSIG_THREADS`: threads per dispatch, the calling thread included (default: on Linux the
//!   physical cores of the process's CPU set, elsewhere `std::thread::available_parallelism`).
//! * `DSIG_PIN`: on Linux, unless `0` (or unset, in a program that asked not to be pinned), worker `i` is pinned to the `i`-th CPU of the cores this
//!   process takes, in the order "one hardware thread of every physical core, then the second of
//!   every core, ...", so no two of the first `cores` threads share a core. Slot 0 is the caller's:
//!   the thread that starts the pool (its first dispatch) is pinned to the hardware threads of the
//!   first core that no worker is pinned to. Left to the OS, it was placed beside a worker on one
//!   core most of the time, and every evenly split dispatch waited for those two at half speed.
//!
//!   The cores a process takes are those of its CPU set that no other process of this module on
//!   the host holds (`topology::claim`: an advisory lock per core, held until the process exits).
//!   Two provers started on one box with the same CPU set used to pin to the same cores, and their
//!   pinned threads then spin and yield against each other: measured on a 24-thread box, two
//!   8-thread provers at once spent 40 to 70 s in the kernel on work that takes 3 to 8 s alone.
//!   A process that finds too few free cores for its threads pins none of them. The first process to
//!   dispatch keeps its cores for as long as it runs, so where one process of a host computes all day
//!   and others only now and then, the others ask not to be pinned.
//! * `DSIG_SPIN_US`: how long an idle worker polls before it sleeps (default 200).
//! * `DSIG_PAR_TRACE`: `1` records every dispatch by call site; [`trace_summary`] reports them
//!   ([`trace_reset`] starts over).

#[cfg(all(feature = "std", any(not(target_arch = "wasm32"), feature = "wasm-threads")))]
mod imp {
    use std::any::Any;
    use std::collections::HashMap;
    use std::panic::{self, AssertUnwindSafe, Location};
    use std::ptr;
    use std::sync::atomic::Ordering::{AcqRel, Acquire, Relaxed, Release, SeqCst};
    use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize};
    use std::sync::{Mutex, OnceLock};
    use std::thread::{self, Thread};
    use std::time::{Duration, Instant};

    /// Largest supported thread count (the idle set is a fixed bitmask).
    const MAX_THREADS: usize = 256;
    const MASK_WORDS: usize = MAX_THREADS / 64;
    const DEFAULT_SPIN_US: u64 = 200;
    /// Tasks per thread of a split dispatch (at most; the caller's grain may allow fewer). On
    /// a hybrid CPU with 8 performance and 8 efficiency cores, an even split of a pass into 16 tasks
    /// ran at the efficiency cores' speed.
    const TASKS_PER_THREAD: usize = 4;

    /// Tasks for `units` units of work of which a task takes at least `min_units`.
    fn task_count(units: usize, min_units: usize) -> usize {
        (threads() * TASKS_PER_THREAD).min(units.div_ceil(min_units.max(1))).max(1)
    }

    struct Config {
        threads: usize,
        /// Per worker id, the CPU to pin it to (empty: leave placement to the OS).
        cpus: Vec<usize>,
        /// The CPUs of the thread that starts the pool (empty: leave placement to the OS).
        caller_cpus: Vec<usize>,
        spin: Duration,
        trace: bool,
    }

    fn env_usize(name: &str) -> Option<usize> {
        std::env::var(name).ok().and_then(|s| s.trim().parse::<usize>().ok())
    }

    /// What the program asked for: threads, and whether to pin them.
    static ASKED: OnceLock<(Option<usize>, bool)> = OnceLock::new();

    /// Ask for a pool of `threads` threads (the default number for `None`), pinned to cores of their own or not. The environment's words go before
    /// these. It is for the start of a program: whether it was the first to ask, and before anything read the configuration.
    pub fn configure(threads: Option<usize>, pin: bool) -> bool {
        ASKED.set((threads, pin)).is_ok() && CONFIG.get().is_none()
    }

    /// The threads of the pool and whether they are pinned, from the environment, what the program asked for, and the number there is by default.
    pub(super) fn wanted(threads: Option<usize>, pin: Option<bool>, asked: Option<(Option<usize>, bool)>, default: usize) -> (usize, bool) {
        let some = |n: Option<usize>| n.filter(|n| *n > 0);
        let threads = some(threads).or(some(asked.and_then(|a| a.0))).unwrap_or(default);
        (threads.clamp(1, MAX_THREADS), pin.or(asked.map(|a| a.1)).unwrap_or(true))
    }

    static CONFIG: OnceLock<Config> = OnceLock::new();

    fn config() -> &'static Config {
        CONFIG.get_or_init(|| {
            // `wasm32` has no threads unless built for shared memory (`wasm-threads`, where the host
            // sets `DSIG_THREADS`): every call site takes its sequential path.
            if cfg!(all(target_arch = "wasm32", not(feature = "wasm-threads"))) {
                return Config { threads: 1, cpus: Vec::new(), caller_cpus: Vec::new(), spin: Duration::ZERO, trace: false };
            }
            let all = topology::cores();
            let default = match all.len() {
                0 => std::thread::available_parallelism().map_or(1, |n| n.get()),
                n => n,
            };
            let pin = std::env::var("DSIG_PIN").ok().map(|v| v.trim() != "0");
            let (threads, pin) = wanted(env_usize("DSIG_THREADS"), pin, ASKED.get().copied(), default);
            // The cores this process's threads are pinned to; a process of one thread starts no
            // pool and takes none.
            let cores = if pin && threads > 1 { topology::claim(&all, threads) } else { Vec::new() };
            // One hardware thread of every core taken, then the second of every one, and so on.
            let depth = cores.iter().map(Vec::len).max().unwrap_or(0);
            let order: Vec<usize> =
                (0..depth).flat_map(|d| cores.iter().filter_map(move |c| c.get(d).copied())).collect();
            let cpus: Vec<usize> =
                if order.is_empty() { Vec::new() } else { (0..threads).map(|i| order[i % order.len()]).collect() };
            // The first core's hardware threads that no worker has; at least its first.
            let caller_cpus = match (cpus.first(), cores.first()) {
                (Some(&own), Some(core)) => {
                    let free: Vec<usize> = core.iter().copied().filter(|c| !cpus[1..].contains(c)).collect();
                    if free.is_empty() { vec![own] } else { free }
                }
                _ => Vec::new(),
            };
            Config {
                threads,
                cpus,
                caller_cpus,
                spin: Duration::from_micros(env_usize("DSIG_SPIN_US").map_or(DEFAULT_SPIN_US, |v| v as u64)),
                trace: std::env::var("DSIG_PAR_TRACE").is_ok_and(|v| v.trim() == "1"),
            }
        })
    }

    #[cfg(target_os = "linux")]
    mod topology {
        /// The hardware threads of the process's CPU set grouped by physical core, cores in the
        /// order of their first CPU (a CPU without topology files is a core of its own).
        pub fn cores() -> Vec<Vec<usize>> {
            let read = |cpu: usize, file: &str| -> Option<usize> {
                std::fs::read_to_string(format!("/sys/devices/system/cpu/cpu{cpu}/topology/{file}"))
                    .ok()
                    .and_then(|s| s.trim().parse().ok())
            };
            let mut cores: Vec<((usize, usize), Vec<usize>)> = Vec::new();
            for cpu in allowed_cpus() {
                let key = match (read(cpu, "physical_package_id"), read(cpu, "core_id")) {
                    (Some(p), Some(c)) => (p, c),
                    _ => (usize::MAX, cpu),
                };
                match cores.iter_mut().find(|(k, _)| *k == key) {
                    Some((_, v)) => v.push(cpu),
                    None => cores.push((key, vec![cpu])),
                }
            }
            cores.into_iter().map(|(_, v)| v).collect()
        }

        fn allowed_cpus() -> Vec<usize> {
            // SAFETY: `cpu_set_t` is plain data; `sched_getaffinity` writes at most its size.
            unsafe {
                let mut set: libc::cpu_set_t = core::mem::zeroed();
                if libc::sched_getaffinity(0, core::mem::size_of::<libc::cpu_set_t>(), &mut set) != 0 {
                    return Vec::new();
                }
                (0..libc::CPU_SETSIZE as usize).filter(|&c| libc::CPU_ISSET(c, &set)).collect()
            }
        }

        /// Of `cores` (the process's CPU set by physical core), the ones this process takes for its
        /// `threads` threads, so that two processes of this module on one host pin to different
        /// cores. A core is taken with an exclusive advisory lock on a file named after its first
        /// CPU, which the process holds until it exits. Cores are taken in order until every
        /// thread has one of its own; a process with more threads than cores takes them all. When
        /// fewer are free, the ones taken serve if their hardware threads are at least `threads`;
        /// otherwise none is kept and the threads are left to the OS, as with `DSIG_PIN=0`. Where
        /// the lock directory cannot be made, the first cores are taken without locks.
        pub fn claim(cores: &[Vec<usize>], threads: usize) -> Vec<Vec<usize>> {
            // SAFETY: `getuid` has no preconditions.
            let dir = std::format!("/dev/shm/dsig-cores-{}", unsafe { libc::getuid() });
            claim_in(std::path::Path::new(&dir), cores, threads)
        }

        /// [`claim`] with its lock files in `dir`.
        pub(super) fn claim_in(dir: &std::path::Path, cores: &[Vec<usize>], threads: usize) -> Vec<Vec<usize>> {
            use std::os::fd::IntoRawFd;
            let want = threads.min(cores.len());
            if std::fs::create_dir_all(dir).is_err() {
                return cores[..want].to_vec();
            }
            // The cores taken, each with the descriptor that holds its lock.
            let mut held: Vec<(usize, libc::c_int)> = Vec::new();
            for (i, core) in cores.iter().enumerate() {
                if held.len() == want {
                    break;
                }
                let Some(first) = core.first() else { continue };
                let file = std::fs::OpenOptions::new().create(true).truncate(false).write(true).open(dir.join(std::format!("{first}")));
                let Ok(file) = file else { continue };
                let fd = file.into_raw_fd();
                // SAFETY: `fd` is an open descriptor that this function owns.
                if unsafe { libc::flock(fd, libc::LOCK_EX | libc::LOCK_NB) } == 0 {
                    held.push((i, fd));
                } else {
                    // SAFETY: as above; it is closed once.
                    unsafe { libc::close(fd) };
                }
            }
            let hardware: usize = held.iter().map(|&(i, _)| cores[i].len()).sum();
            if held.len() < want && hardware < threads {
                for &(_, fd) in &held {
                    // SAFETY: each descriptor is open and closed once; closing it gives the core up.
                    unsafe { libc::close(fd) };
                }
                return Vec::new();
            }
            // The descriptors stay open, and the cores held, until the process exits.
            held.iter().map(|&(i, _)| cores[i].clone()).collect()
        }

        #[cfg(test)]
        mod tests {
            use super::claim_in;

            /// Twelve cores of two hardware threads: the first process takes a core a thread, the
            /// second the cores that are left on both hardware threads, a third nothing; a
            /// process with more threads than cores takes every core that is free.
            #[test]
            fn processes_take_different_cores() {
                let dir = std::env::temp_dir().join(std::format!("dsig-cores-test-{}", std::process::id()));
                let _ = std::fs::remove_dir_all(&dir);
                let cores: Vec<Vec<usize>> = (0..12).map(|c| vec![c, c + 12]).collect();
                let first = claim_in(&dir, &cores, 8);
                assert_eq!(first, cores[..8].to_vec());
                let second = claim_in(&dir, &cores, 8);
                assert_eq!(second, cores[8..].to_vec(), "four free cores have eight hardware threads");
                assert_eq!(claim_in(&dir, &cores, 2), Vec::<Vec<usize>>::new(), "no core is free");
                let other = dir.join("other");
                assert_eq!(claim_in(&other, &cores[..2], 2), cores[..2].to_vec());
                assert_eq!(claim_in(&other, &cores[..4], 8), Vec::<Vec<usize>>::new(), "two free cores, four hardware threads, eight threads");
                assert_eq!(claim_in(&other, &cores[..4], 4), cores[2..4].to_vec(), "the refused claim kept nothing");
                assert_eq!(claim_in(&dir.join("wide"), &cores[..3], 32), cores[..3].to_vec(), "more threads than cores: every core");
                let _ = std::fs::remove_dir_all(&dir);
            }
        }

        /// Pin the calling thread to `cpus` (a refused call leaves it where the OS puts it).
        pub fn pin_current(cpus: &[usize]) {
            // SAFETY: `cpu_set_t` is plain data and every `cpu < CPU_SETSIZE` (they came from the set).
            unsafe {
                let mut set: libc::cpu_set_t = core::mem::zeroed();
                for &cpu in cpus {
                    libc::CPU_SET(cpu, &mut set);
                }
                libc::sched_setaffinity(0, core::mem::size_of::<libc::cpu_set_t>(), &set);
            }
        }
    }

    /// No placement elsewhere: macOS has no thread-to-core binding, and Apple silicon no SMT.
    #[cfg(not(target_os = "linux"))]
    mod topology {
        pub fn cores() -> Vec<Vec<usize>> {
            Vec::new()
        }

        pub fn claim(_cores: &[Vec<usize>], _threads: usize) -> Vec<Vec<usize>> {
            Vec::new()
        }

        pub fn pin_current(_cpus: &[usize]) {}
    }

    /// Threads per dispatch, the calling thread included: `DSIG_THREADS` if set and > 0, else the
    /// default of the module docs (at least 1).
    pub fn threads() -> usize {
        config().threads
    }

    /// One dispatch: `tasks` calls of `task`, handed out by `next`. Lives on the dispatching
    /// thread's stack until `pending` (claimed workers not yet done with it) is zero.
    struct Job<'a> {
        task: &'a (dyn Fn(usize) + Sync),
        tasks: usize,
        next: AtomicUsize,
        pending: AtomicUsize,
        panic: Mutex<Option<Box<dyn Any + Send>>>,
    }

    impl Job<'_> {
        /// Take and run tasks until none are left; a panicking task stops the handing out and its
        /// payload is kept for the dispatcher.
        fn run(&self) {
            loop {
                let i = self.next.fetch_add(1, Relaxed);
                if i >= self.tasks {
                    return;
                }
                if let Err(p) = panic::catch_unwind(AssertUnwindSafe(|| (self.task)(i))) {
                    self.next.store(usize::MAX / 2, Relaxed);
                    self.panic.lock().unwrap_or_else(|e| e.into_inner()).get_or_insert(p);
                }
            }
        }
    }

    /// A worker's mailbox, one cache line apart from its neighbours'.
    #[repr(align(128))]
    struct Slot {
        job: AtomicPtr<Job<'static>>,
        sleeping: AtomicBool,
        thread: OnceLock<Thread>,
    }

    struct Pool {
        slots: Box<[Slot]>,
        /// Bit `i` set: worker `i` is idle and may be claimed.
        idle: [AtomicU64; MASK_WORDS],
        spin: Duration,
    }

    type Claimed = [u64; MASK_WORDS];

    impl Pool {
        fn get() -> &'static Pool {
            static POOL: OnceLock<&'static Pool> = OnceLock::new();
            POOL.get_or_init(|| {
                let cfg = config();
                let workers = cfg.threads - 1;
                let slots: Box<[Slot]> = (0..workers)
                    .map(|_| Slot { job: AtomicPtr::new(ptr::null_mut()), sleeping: AtomicBool::new(false), thread: OnceLock::new() })
                    .collect();
                let idle = core::array::from_fn(|w| {
                    let lo = w * 64;
                    let bits = workers.saturating_sub(lo).min(64);
                    AtomicU64::new(if bits == 64 { u64::MAX } else { (1u64 << bits) - 1 })
                });
                let pool: &'static Pool = Box::leak(Box::new(Pool { slots, idle, spin: cfg.spin }));
                for id in 0..workers {
                    let cpu = cfg.cpus.get(id + 1).copied();
                    let handle = thread::Builder::new()
                        .name(format!("dsig-worker-{}", id + 1))
                        .spawn(move || {
                            if let Some(cpu) = cpu {
                                topology::pin_current(&[cpu]);
                            }
                            pool.worker(id)
                        })
                        .expect("failed to spawn a dsig worker thread");
                    let _ = pool.slots[id].thread.set(handle.thread().clone());
                }
                if !cfg.caller_cpus.is_empty() {
                    topology::pin_current(&cfg.caller_cpus);
                }
                pool
            })
        }

        /// Claim up to `want` idle workers, lowest ids first.
        fn claim(&self, want: usize) -> (Claimed, usize) {
            let mut got = [0u64; MASK_WORDS];
            let mut n = 0;
            for (w, word) in self.idle.iter().enumerate() {
                if n == want {
                    break;
                }
                let mut cur = word.load(Relaxed);
                while cur != 0 {
                    let (mut take, mut rest, mut k) = (0u64, cur, 0);
                    while rest != 0 && n + k < want {
                        let bit = rest.isolate_lowest_one();
                        take |= bit;
                        rest ^= bit;
                        k += 1;
                    }
                    match word.compare_exchange_weak(cur, cur & !take, Acquire, Relaxed) {
                        Ok(_) => {
                            got[w] = take;
                            n += k;
                            break;
                        }
                        Err(now) => cur = now,
                    }
                }
            }
            (got, n)
        }

        fn release(&self, id: usize) {
            self.idle[id / 64].fetch_or(1 << (id % 64), Release);
        }

        fn worker(&'static self, id: usize) -> ! {
            let slot = &self.slots[id];
            loop {
                let job = self.wait(slot);
                // SAFETY: the dispatcher keeps the job alive until `pending` reaches zero, which
                // needs this worker's decrement below.
                let job = unsafe { &*job };
                job.run();
                self.release(id);
                job.pending.fetch_sub(1, Release);
            }
        }

        /// Poll the mailbox for `spin`, then sleep until a dispatcher posts and wakes.
        fn wait(&self, slot: &Slot) -> *const Job<'static> {
            let mut since = Instant::now();
            let mut polls = 0u32;
            loop {
                let p = slot.job.load(Acquire);
                if !p.is_null() && slot.job.compare_exchange(p, ptr::null_mut(), Acquire, Relaxed).is_ok() {
                    return p;
                }
                core::hint::spin_loop();
                polls = polls.wrapping_add(1);
                if polls.is_multiple_of(64) && since.elapsed() >= self.spin {
                    // Paired with `post`: either the dispatcher sees `sleeping` and unparks, or this
                    // load sees its job.
                    slot.sleeping.store(true, SeqCst);
                    if slot.job.load(SeqCst).is_null() {
                        thread::park();
                    }
                    slot.sleeping.store(false, Relaxed);
                    since = Instant::now();
                }
            }
        }

        fn post(&self, id: usize, job: *mut Job<'static>) {
            let slot = &self.slots[id];
            slot.job.store(job, SeqCst);
            if slot.sleeping.load(SeqCst)
                && let Some(t) = slot.thread.get()
            {
                t.unpark();
            }
        }

        /// Take back a posted job a worker has not picked up; `true` if it was still there.
        fn retract(&self, id: usize, job: *mut Job<'static>) -> bool {
            self.slots[id].job.compare_exchange(job, ptr::null_mut(), AcqRel, Relaxed).is_ok()
        }
    }

    fn for_each_claimed(claimed: &Claimed, mut f: impl FnMut(usize)) {
        for (w, &bits) in claimed.iter().enumerate() {
            let mut b = bits;
            while b != 0 {
                f(w * 64 + b.trailing_zeros() as usize);
                b &= b - 1;
            }
        }
    }

    /// Run `task(0..tasks)` on the calling thread and the idle workers; returns when all have run.
    /// A panic in any task is re-raised here after every claimed worker has let go of the job.
    fn dispatch(tasks: usize, task: &(dyn Fn(usize) + Sync)) {
        if tasks <= 1 || threads() <= 1 {
            (0..tasks).for_each(task);
            return;
        }
        let pool = Pool::get();
        let (claimed, n) = pool.claim((tasks - 1).min(pool.slots.len()));
        if n == 0 {
            (0..tasks).for_each(task);
            return;
        }
        let job = Job { task, tasks, next: AtomicUsize::new(0), pending: AtomicUsize::new(n), panic: Mutex::new(None) };
        let jp: *mut Job<'static> = (&job as *const Job<'_>).cast_mut().cast();
        for_each_claimed(&claimed, |id| pool.post(id, jp));
        job.run();
        for_each_claimed(&claimed, |id| {
            if pool.retract(id, jp) {
                pool.release(id);
                job.pending.fetch_sub(1, Relaxed);
            }
        });
        let mut polls = 0u32;
        while job.pending.load(Acquire) != 0 {
            core::hint::spin_loop();
            polls = polls.wrapping_add(1);
            if polls >= 1 << 14 {
                thread::yield_now();
            }
        }
        trace::helped(n);
        if let Some(p) = job.panic.into_inner().unwrap_or_else(|e| e.into_inner()) {
            panic::resume_unwind(p);
        }
    }

    /// Calls by call site (`DSIG_PAR_TRACE=1`): every call of a public operation, split or not.
    mod trace {
        use super::*;
        use std::cell::Cell;

        #[derive(Default, Clone, Copy)]
        pub struct Site {
            pub calls: u64,
            pub nanos: u64,
            pub split: u64,
            pub helpers: u64,
        }

        thread_local! {
            /// Workers the last dispatch on this thread claimed (0: it ran on this thread alone).
            static HELPERS: Cell<usize> = const { Cell::new(0) };
        }

        pub fn sites() -> &'static Mutex<HashMap<&'static Location<'static>, Site>> {
            static S: OnceLock<Mutex<HashMap<&'static Location<'static>, Site>>> = OnceLock::new();
            S.get_or_init(|| Mutex::new(HashMap::new()))
        }

        #[inline]
        pub fn start() -> Option<Instant> {
            config().trace.then(Instant::now)
        }

        #[inline]
        pub fn helped(n: usize) {
            if config().trace {
                HELPERS.set(n);
            }
        }

        /// Close the call opened by `start` (a no-op when tracing is off).
        #[inline]
        pub fn record(at: &'static Location<'static>, start: Option<Instant>) {
            if let Some(s) = start {
                let nanos = s.elapsed().as_nanos() as u64;
                let helpers = HELPERS.replace(0);
                let mut m = sites().lock().unwrap_or_else(|e| e.into_inner());
                let e = m.entry(at).or_default();
                e.calls += 1;
                e.nanos += nanos;
                e.split += u64::from(helpers > 0);
                e.helpers += helpers as u64;
            }
        }
    }

    /// With `DSIG_PAR_TRACE=1`, the calls so far by call site, most total time first: calls, total
    /// and mean wall time, the share of calls that were split, and the mean workers a split call
    /// claimed. `None` when tracing is off.
    pub fn trace_summary() -> Option<String> {
        use core::fmt::Write as _;
        if !config().trace {
            return None;
        }
        let m = trace::sites().lock().unwrap_or_else(|e| e.into_inner());
        let mut rows: Vec<_> = m.iter().map(|(l, s)| (*l, *s)).collect();
        rows.sort_by_key(|r| core::cmp::Reverse(r.1.nanos));
        let mut out = String::from("par calls: count, total ms, mean us, split %, workers per split, call site\n");
        for (l, s) in rows {
            let c = s.calls.max(1) as f64;
            let _ = writeln!(
                out,
                "{:>8} {:>10.2} {:>9.1} {:>5.0} {:>5.1}  {}:{}",
                s.calls,
                s.nanos as f64 / 1e6,
                s.nanos as f64 / 1e3 / c,
                100.0 * s.split as f64 / c,
                s.helpers as f64 / s.split.max(1) as f64,
                l.file(),
                l.line()
            );
        }
        Some(out)
    }

    /// Forget the calls recorded so far (with `DSIG_PAR_TRACE=1`), so [`trace_summary`] reports
    /// only what follows.
    pub fn trace_reset() {
        trace::sites().lock().unwrap_or_else(|e| e.into_inner()).clear();
    }

    /// A raw pointer that the tasks of one dispatch share; each task touches a disjoint part.
    struct Shared<T>(*mut T);
    // SAFETY: every use hands each task a disjoint region of a `&mut [T]` with `T: Send`.
    unsafe impl<T: Send> Send for Shared<T> {}
    unsafe impl<T: Send> Sync for Shared<T> {}
    impl<T> Shared<T> {
        fn get(&self) -> *mut T {
            self.0
        }
    }

    /// Run `body` as one call of a public operation, recorded under its caller when tracing.
    #[track_caller]
    #[inline]
    fn traced<R>(body: impl FnOnce() -> R) -> R {
        let at = Location::caller();
        let start = trace::start();
        let r = body();
        // Also covers single-threaded operations that never enter dispatch.
        crate::watchdog::pulse();
        trace::record(at, start);
        r
    }

    /// Run two closures concurrently: `a` on the calling thread, `b` on an idle worker if there is
    /// one (else after `a`, on the calling thread).
    #[track_caller]
    pub fn join<A: Send, B: Send>(a: impl FnOnce() -> A + Send, b: impl FnOnce() -> B + Send) -> (A, B) {
        traced(|| {
            if threads() <= 1 {
                return (a(), b());
            }
            let (a, b) = (Mutex::new(Some(a)), Mutex::new(Some(b)));
            let (ra, rb) = (Mutex::new(None), Mutex::new(None));
            dispatch(2, &|i| {
                if i == 0 {
                    let f = a.lock().unwrap().take().unwrap();
                    *ra.lock().unwrap() = Some(f());
                } else {
                    let f = b.lock().unwrap().take().unwrap();
                    *rb.lock().unwrap() = Some(f());
                }
            });
            (ra.into_inner().unwrap().unwrap(), rb.into_inner().unwrap().unwrap())
        })
    }

    /// Run `f(offset, chunk)` over contiguous chunks of `data` in parallel; chunks are at least
    /// `min_chunk` long, so small inputs stay on the calling thread without pool dispatch overhead.
    #[track_caller]
    pub fn for_each_chunk_mut<T: Send>(data: &mut [T], min_chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
        traced(|| split_chunks(data, min_chunk, &f))
    }

    fn split_chunks<T: Send>(data: &mut [T], min_chunk: usize, f: &(impl Fn(usize, &mut [T]) + Sync)) {
        let n = data.len();
        let tasks = task_count(n, min_chunk);
        if tasks == 1 || threads() <= 1 {
            f(0, data);
            return;
        }
        chunks(data, n.div_ceil(tasks), f);
    }

    /// Dispatch `f` over the chunks of length `chunk` (the last one shorter) of `data`.
    fn chunks<T: Send>(data: &mut [T], chunk: usize, f: &(impl Fn(usize, &mut [T]) + Sync)) {
        let n = data.len();
        let base = Shared(data.as_mut_ptr());
        dispatch(n.div_ceil(chunk), &|k| {
            let off = k * chunk;
            // SAFETY: task `k` alone touches `data[off..off + len]`, inside `data`.
            let part = unsafe { core::slice::from_raw_parts_mut(base.get().add(off), chunk.min(n - off)) };
            f(off, part);
        });
    }

    /// Like [`for_each_chunk_mut`], keeping every chunk offset and interior boundary a multiple of
    /// `align` elements (`align >= 1`).
    #[track_caller]
    pub fn for_each_aligned_chunk_mut<T: Send>(
        data: &mut [T],
        align: usize,
        min_units: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) {
        assert!(align >= 1);
        traced(|| split_aligned(data, align, min_units, &f))
    }

    fn split_aligned<T: Send>(data: &mut [T], align: usize, min_units: usize, f: &(impl Fn(usize, &mut [T]) + Sync)) {
        let units = data.len().div_ceil(align);
        let tasks = task_count(units, min_units);
        if tasks <= 1 || units <= 1 || threads() <= 1 {
            if !data.is_empty() {
                f(0, data);
            }
            return;
        }
        chunks(data, units.div_ceil(tasks) * align, f);
    }

    /// Fill `part` with `value`; the filled slice.
    fn init<T: Copy>(part: &mut [core::mem::MaybeUninit<T>], value: T) -> &mut [T] {
        for slot in part.iter_mut() {
            slot.write(value);
        }
        // SAFETY: every element of `part` was just initialized, and `MaybeUninit<T>` has the
        // layout of `T`.
        unsafe { &mut *(part as *mut [core::mem::MaybeUninit<T>] as *mut [T]) }
    }

    /// `vec![value; n]` followed by [`for_each_chunk_mut`]`(min_chunk, f)` on it, with each task
    /// filling its own chunk just before `f` runs on it. The chunks are the same, so the result is;
    /// what changes is where a large buffer is first touched: its fill and its page faults happen
    /// on the workers, in parallel and in cache, instead of in one serial pass on the caller.
    ///
    /// If `f` panics the buffer is freed empty, as in [`map_range`].
    #[cfg(feature = "alloc")]
    #[track_caller]
    pub fn fill_vec<T: Copy + Send + Sync>(
        n: usize,
        value: T,
        min_chunk: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) -> alloc::vec::Vec<T> {
        traced(|| {
            let mut out: alloc::vec::Vec<T> = alloc::vec::Vec::with_capacity(n);
            crate::par::advise_huge(out.as_mut_ptr(), n);
            split_chunks(&mut out.spare_capacity_mut()[..n], min_chunk, &|off, part| f(off, init(part, value)));
            // SAFETY: the chunks tile `0..n` and each was initialized by `init` before `f` ran.
            unsafe { out.set_len(n) };
            out
        })
    }

    /// [`fill_vec`] with the chunks of [`for_each_aligned_chunk_mut`]`(align, min_units, f)`.
    #[cfg(feature = "alloc")]
    #[track_caller]
    pub fn fill_vec_aligned<T: Copy + Send + Sync>(
        n: usize,
        value: T,
        align: usize,
        min_units: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) -> alloc::vec::Vec<T> {
        assert!(align >= 1);
        traced(|| {
            let mut out: alloc::vec::Vec<T> = alloc::vec::Vec::with_capacity(n);
            crate::par::advise_huge(out.as_mut_ptr(), n);
            split_aligned(&mut out.spare_capacity_mut()[..n], align, min_units, &|off, part| f(off, init(part, value)));
            // SAFETY: as in `fill_vec`; with `n == 0` there is nothing to initialize.
            unsafe { out.set_len(n) };
            out
        })
    }

    /// `(0..n).map(f).collect()` in parallel, in order, written straight into the output buffer.
    ///
    /// If `f` panics the panic propagates out of the dispatch before the length is set, so the
    /// already-written values are leaked (never dropped, never read) and the buffer is freed empty.
    #[cfg(feature = "alloc")]
    #[track_caller]
    pub fn map_range<R: Send>(n: usize, min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> alloc::vec::Vec<R> {
        traced(|| {
            let mut out: alloc::vec::Vec<R> = alloc::vec::Vec::with_capacity(n);
            crate::par::advise_huge(out.as_mut_ptr(), n);
            split_chunks(&mut out.spare_capacity_mut()[..n], min_chunk, &|off, part| {
                for (k, slot) in part.iter_mut().enumerate() {
                    slot.write(f(off + k));
                }
            });
            // SAFETY: `split_chunks` returned normally, so its chunks (which tile `0..n`) were all
            // visited and every slot in `0..n` was initialized exactly once by `slot.write`.
            unsafe { out.set_len(n) };
            out
        })
    }

    /// Reduce `(0..n)` in parallel: each task folds a contiguous range with `f`, the partial
    /// results are combined with `combine` in order.
    #[track_caller]
    pub fn fold_range<R: Send>(
        n: usize,
        min_chunk: usize,
        init: impl Fn() -> R + Sync,
        f: impl Fn(R, usize) -> R + Sync,
        combine: impl Fn(R, R) -> R,
    ) -> R {
        traced(|| {
            let tasks = task_count(n, min_chunk);
            if tasks == 1 || threads() <= 1 {
                return (0..n).fold(init(), &f);
            }
            let chunk = n.div_ceil(tasks);
            let tasks = n.div_ceil(chunk);
            let mut parts: alloc::vec::Vec<Option<R>> = (0..tasks).map(|_| None).collect();
            let base = Shared(parts.as_mut_ptr());
            dispatch(tasks, &|w| {
                let part = (w * chunk..((w + 1) * chunk).min(n)).fold(init(), &f);
                // SAFETY: task `w` alone writes `parts[w]`, `w < tasks`.
                unsafe { *base.get().add(w) = Some(part) };
            });
            parts.into_iter().map(|p| p.expect("every task ran")).reduce(combine).unwrap_or_else(init)
        })
    }

    /// Run `f(worker_idx)` across `workers` tasks concurrently on the persistent pool.
    #[track_caller]
    pub fn for_each_worker(workers: usize, f: impl Fn(usize) + Sync) {
        traced(|| dispatch(workers.max(1), &f))
    }

    /// Parallelize jointly across `(block, butterfly_segment)` for radix-2 DIF/DIT stages where each
    /// `block_len`-element block splits into `(lo, hi)` halves of length `block_len / 2`.
    #[track_caller]
    pub fn for_each_block_pair_mut<T: Send>(
        data: &mut [T],
        block_len: usize,
        min_butterflies: usize,
        f: impl Fn(usize, &mut [T], &mut [T]) + Sync,
    ) {
        traced(|| {
            let half = block_len / 2;
            let total_butterflies = data.len() / 2;
            let workers = task_count(total_butterflies, min_butterflies);
            if workers == 1 || threads() <= 1 {
                for block in data.chunks_exact_mut(block_len) {
                    let (lo, hi) = block.split_at_mut(half);
                    f(0, lo, hi);
                }
                return;
            }
            let seg = total_butterflies.div_ceil(workers).min(half).max(1);
            let segs = half.div_ceil(seg);
            let blocks = data.len() / block_len;
            let base = Shared(data.as_mut_ptr());
            dispatch(blocks * segs, &|t| {
                let (b, s) = (t / segs, t % segs);
                let off = s * seg;
                let len = seg.min(half - off);
                // SAFETY: task `t` alone touches `[off, off + len)` of block `b`'s two halves, which
                // lie inside `data` (`b < blocks`, `off + len <= half`).
                let (lo, hi) = unsafe {
                    let lo = base.get().add(b * block_len + off);
                    (core::slice::from_raw_parts_mut(lo, len), core::slice::from_raw_parts_mut(lo.add(half), len))
                };
                f(off, lo, hi);
            });
        })
    }
}

#[cfg(not(all(feature = "std", any(not(target_arch = "wasm32"), feature = "wasm-threads"))))]
mod imp {
    /// Sequential fallback: one worker, the calling thread.
    pub fn threads() -> usize {
        1
    }

    /// There is no pool to ask for.
    pub fn configure(_threads: Option<usize>, _pin: bool) -> bool {
        false
    }

    #[cfg(feature = "std")]
    pub fn trace_reset() {}

    #[cfg(feature = "std")]
    pub fn trace_summary() -> Option<alloc::string::String> {
        None
    }

    /// Sequential fallback for `join`: run `a` then `b` on the calling thread.
    #[inline]
    pub fn join<A: Send, B: Send>(a: impl FnOnce() -> A + Send, b: impl FnOnce() -> B + Send) -> (A, B) {
        (a(), b())
    }

    /// Sequential fallback: one chunk, the whole slice.
    pub fn for_each_chunk_mut<T: Send>(data: &mut [T], _min_chunk: usize, f: impl Fn(usize, &mut [T]) + Sync) {
        f(0, data);
    }

    /// Sequential fallback: one aligned chunk, the whole slice.
    pub fn for_each_aligned_chunk_mut<T: Send>(
        data: &mut [T],
        align: usize,
        _min_units: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) {
        assert!(align >= 1);
        if !data.is_empty() {
            f(0, data);
        }
    }

    /// Sequential `vec![value; n]` and `f` on the whole of it.
    #[cfg(feature = "alloc")]
    pub fn fill_vec<T: Copy + Send + Sync>(
        n: usize,
        value: T,
        _min_chunk: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) -> alloc::vec::Vec<T> {
        let mut v = alloc::vec![value; n];
        f(0, &mut v);
        v
    }

    /// Sequential `vec![value; n]` and `f` on the whole of it (nothing when `n == 0`).
    #[cfg(feature = "alloc")]
    pub fn fill_vec_aligned<T: Copy + Send + Sync>(
        n: usize,
        value: T,
        align: usize,
        _min_units: usize,
        f: impl Fn(usize, &mut [T]) + Sync,
    ) -> alloc::vec::Vec<T> {
        assert!(align >= 1);
        let mut v = alloc::vec![value; n];
        if n > 0 {
            f(0, &mut v);
        }
        v
    }

    /// Sequential `(0..n).map(f).collect()`, in order.
    #[cfg(feature = "alloc")]
    pub fn map_range<R: Send>(n: usize, _min_chunk: usize, f: impl Fn(usize) -> R + Sync) -> alloc::vec::Vec<R> {
        (0..n).map(f).collect()
    }

    /// Sequential fold of `(0..n)`: `combine` is unused, matching the single-worker path of the
    /// threaded implementation.
    pub fn fold_range<R: Send>(
        n: usize,
        _min_chunk: usize,
        init: impl Fn() -> R + Sync,
        f: impl Fn(R, usize) -> R + Sync,
        _combine: impl Fn(R, R) -> R,
    ) -> R {
        (0..n).fold(init(), f)
    }

    /// Sequential fallback: run `f(0..workers)` on the calling thread.
    pub fn for_each_worker(workers: usize, f: impl Fn(usize) + Sync) {
        for i in 0..workers.max(1) {
            f(i);
        }
    }

    /// Sequential fallback: every block on the calling thread.
    pub fn for_each_block_pair_mut<T: Send>(
        data: &mut [T],
        block_len: usize,
        _min_butterflies: usize,
        f: impl Fn(usize, &mut [T], &mut [T]) + Sync,
    ) {
        let half = block_len / 2;
        for block in data.chunks_exact_mut(block_len) {
            let (lo, hi) = block.split_at_mut(half);
            f(0, lo, hi);
        }
    }
}

pub use imp::*;

/// The spare capacity of a `Vec` that the tasks of one dispatch fill in disjoint ranges: for a
/// pass that writes more than one buffer, or reduces while it writes (with [`fold_range`]), where
/// [`fill_vec`] does not fit. Each task fills its range from a buffer of its own in cache.
/// Ask for `2 MiB` pages under the `n` values at `ptr` (not yet touched): on Linux, where
/// transparent huge pages are in `madvise` mode, `madvise(MADV_HUGEPAGE)` on the whole `2 MiB`
/// pages inside a buffer of `4 MiB` or more, so its first touch faults and zeroes one huge page
/// per `2 MiB` instead of 512 small ones. Elsewhere, or for a smaller buffer, nothing.
#[inline]
pub fn advise_huge<T>(ptr: *mut T, n: usize) {
    #[cfg(all(feature = "std", target_os = "linux"))]
    {
        const HUGE: usize = 1 << 21;
        let bytes = n.saturating_mul(core::mem::size_of::<T>());
        if bytes >= 2 * HUGE {
            let start = (ptr as usize).next_multiple_of(HUGE);
            let end = (ptr as usize + bytes) & !(HUGE - 1);
            if end > start {
                // SAFETY: `start .. end` lies inside the allocation behind `ptr`; the advice
                // changes only how its pages are backed, not their contents.
                unsafe { libc::madvise(start as *mut libc::c_void, end - start, libc::MADV_HUGEPAGE) };
            }
        }
    }
    #[cfg(not(all(feature = "std", target_os = "linux")))]
    let _ = (ptr, n);
}

#[cfg(feature = "alloc")]
pub struct DisjointOut<'a, T>(*mut T, usize, core::marker::PhantomData<&'a mut alloc::vec::Vec<T>>);

// SAFETY: tasks write only through `put`, whose ranges the caller keeps disjoint and inside the
// capacity; the `Vec` outlives the dispatch.
#[cfg(feature = "alloc")]
unsafe impl<T: Send> Sync for DisjointOut<'_, T> {}

#[cfg(feature = "alloc")]
impl<'a, T: Copy> DisjointOut<'a, T> {
    /// The spare capacity of `v` (empty), `n` entries of it.
    pub fn new(v: &'a mut alloc::vec::Vec<T>, n: usize) -> Self {
        assert!(v.is_empty() && v.capacity() >= n, "an empty buffer with room for the output");
        advise_huge(v.as_mut_ptr(), n);
        Self(v.as_mut_ptr(), n, core::marker::PhantomData)
    }

    /// Copy `src` to entries `at .. at + src.len()`.
    ///
    /// # Safety
    /// No other task writes any of these entries.
    pub unsafe fn put(&self, at: usize, src: &[T]) {
        assert!(at + src.len() <= self.1, "inside the output");
        // SAFETY: inside the capacity (checked), and no other task writes these entries (the
        // caller's guarantee).
        unsafe { core::ptr::copy_nonoverlapping(src.as_ptr(), self.0.add(at), src.len()) };
    }
}

#[cfg(all(test, feature = "std"))]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    #[test]
    fn the_environment_goes_before_the_program_and_that_before_the_default() {
        let wanted = super::imp::wanted;
        assert_eq!(wanted(None, None, None, 12), (12, true));
        assert_eq!(wanted(None, None, Some((None, false)), 12), (12, false));
        assert_eq!(wanted(None, None, Some((Some(3), true)), 12), (3, true));
        assert_eq!(wanted(Some(5), Some(true), Some((Some(3), false)), 12), (5, true));
        assert_eq!(wanted(Some(0), Some(false), Some((Some(0), true)), 12), (12, false), "no number is not a number of threads");
        assert_eq!(wanted(Some(100_000), None, None, 12).0, 256);
    }

    #[test]
    fn chunks_tile_the_slice_once() {
        for n in [0usize, 1, 2, 7, 64, 1000, 4097] {
            for min_chunk in [1usize, 3, 64, 5000] {
                let mut v = vec![0u32; n];
                for_each_chunk_mut(&mut v, min_chunk, |off, part| {
                    for (k, x) in part.iter_mut().enumerate() {
                        *x += (off + k) as u32 + 1;
                    }
                });
                assert!(v.iter().enumerate().all(|(i, &x)| x == i as u32 + 1), "n {n} min_chunk {min_chunk}");
            }
        }
    }

    #[test]
    fn aligned_chunks_keep_alignment() {
        for n in [1usize, 10, 333, 4096] {
            let mut v = vec![0u8; n];
            for_each_aligned_chunk_mut(&mut v, 7, 1, |off, part| {
                assert_eq!(off % 7, 0);
                if off + part.len() < n {
                    assert_eq!(part.len() % 7, 0);
                }
                part.iter_mut().for_each(|x| *x += 1);
            });
            assert!(v.iter().all(|&x| x == 1));
        }
    }

    #[test]
    fn fill_vec_matches_fill_then_chunks() {
        // Each chunk records its offset and length in its first element: the chunks must be those
        // of `for_each_chunk_mut` / `for_each_aligned_chunk_mut`, every element filled first.
        let mark = |off: usize, part: &mut [u64]| {
            assert!(part.iter().all(|&x| x == 7), "filled before f runs");
            let len = part.len() as u64;
            if let Some(x) = part.first_mut() {
                *x = (off as u64) << 32 | len;
            }
        };
        for n in [0usize, 1, 5, 64, 1000, 4097, 1 << 16] {
            for min_chunk in [1usize, 3, 64, 5000] {
                let mut want = vec![7u64; n];
                for_each_chunk_mut(&mut want, min_chunk, mark);
                assert_eq!(fill_vec(n, 7u64, min_chunk, mark), want, "n {n} min_chunk {min_chunk}");
                let mut want = vec![7u64; n];
                for_each_aligned_chunk_mut(&mut want, 6, min_chunk, mark);
                assert_eq!(fill_vec_aligned(n, 7u64, 6, min_chunk, mark), want, "aligned n {n} min_units {min_chunk}");
            }
        }
    }

    #[test]
    fn fold_combines_in_order() {
        // Concatenation is not commutative: any reordering of the partial results shows.
        let got = fold_range(
            1000,
            1,
            Vec::new,
            |mut a, i| {
                a.push(i);
                a
            },
            |mut a, b| {
                a.extend(b);
                a
            },
        );
        assert_eq!(got, (0..1000).collect::<Vec<_>>());
        assert_eq!(map_range(777, 1, |i| i * 3), (0..777).map(|i| i * 3).collect::<Vec<_>>());
    }

    #[test]
    fn block_pairs_match_sequential() {
        for (n, block) in [(1usize << 12, 1usize << 12), (1 << 12, 1 << 4), (1 << 10, 2)] {
            let mut v: Vec<u64> = (0..n as u64).collect();
            for_each_block_pair_mut(&mut v, block, 1, |off, lo, hi| {
                for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                    *a = *a * 1_000_003 + (off + k) as u64;
                    *b = *b * 7 + *a;
                }
            });
            let mut w: Vec<u64> = (0..n as u64).collect();
            for blk in w.chunks_exact_mut(block) {
                let (lo, hi) = blk.split_at_mut(block / 2);
                for (k, (a, b)) in lo.iter_mut().zip(hi.iter_mut()).enumerate() {
                    *a = *a * 1_000_003 + k as u64;
                    *b = *b * 7 + *a;
                }
            }
            assert_eq!(v, w, "n {n} block {block}");
        }
    }

    #[test]
    fn nested_and_concurrent_dispatches_complete() {
        let ran = AtomicUsize::new(0);
        // Dispatches from several outside threads at once, each nesting another dispatch.
        std::thread::scope(|s| {
            for _ in 0..4 {
                s.spawn(|| {
                    for round in 0..300 {
                        for_each_worker(5, |w| {
                            let inner = fold_range(64 + round, 1, || 0usize, |a, i| a + i, |a, b| a + b);
                            assert_eq!(inner, (64 + round) * (63 + round) / 2);
                            ran.fetch_add(w + 1, Relaxed);
                        });
                    }
                });
            }
        });
        assert_eq!(ran.load(Relaxed), 4 * 300 * 15);
        let (a, b) = join(|| map_range(100, 1, |i| i).len(), || fold_range(100, 1, || 0, |a, i| a + i, |a, b| a + b));
        assert_eq!((a, b), (100, 4950));
    }

    #[test]
    fn a_task_panic_reaches_the_caller_and_the_pool_survives() {
        let r = std::panic::catch_unwind(|| {
            for_each_worker(16, |w| {
                if w == 11 {
                    panic!("task 11");
                }
            })
        });
        let msg = r.expect_err("the panic must propagate");
        assert_eq!(msg.downcast_ref::<&str>(), Some(&"task 11"));
        assert_eq!(map_range(5000, 1, |i| i as u64).iter().sum::<u64>(), 4999 * 5000 / 2);
    }
}
