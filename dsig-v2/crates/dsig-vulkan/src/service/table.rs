//! Resident slab tables on the service: a slab prover's table words uploaded once for its whole
//! proof ([`ServiceTable`]), committed from VRAM, and read there by every coprocessor that needs a
//! range of them ([`ServiceWords::Table`]).

use std::rc::Rc;

use dsig_binfield::pcs::{AcceleratedBinProverState, BinCommitment, BinPcsParams};

use super::{GpuClient, Lent, Server, ServiceBinState};
use crate::binpcs::TableOrder;
use crate::wiring::{BlockExpand, BlockWords, RowTerms};
use crate::{Buffer, Error};

thread_local! {
    /// The scopes this thread has open ([`super::with_service`]), innermost last.
    static SCOPES: std::cell::RefCell<Vec<u64>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// While alive, `scope` is this thread's innermost scope.
pub(super) struct ScopeMark;

impl ScopeMark {
    pub(super) fn enter(scope: u64) -> Self {
        SCOPES.with(|s| s.borrow_mut().push(scope));
        Self
    }
}

impl Drop for ScopeMark {
    fn drop(&mut self) {
        SCOPES.with(|s| s.borrow_mut().pop());
    }
}

/// A slab prover's table words on the service's device for the whole proof: uploaded once, its
/// commitment computed from them ([`ServiceTable::commit`]), and every coprocessor that needs a
/// range of them reads it there ([`ServiceWords::Table`]) instead of uploading it again.
pub struct ServiceTable {
    client: GpuClient,
    id: u64,
    words: usize,
}

impl ServiceTable {
    /// Upload `words` to the service's device, except the ranges `zero` (`(first word, words)`,
    /// sorted and disjoint), which the device fills with zeros: words the host never wrote and a
    /// device job writes there (a slab table's ARX slots, `arx_run.comp`), so they need not cross
    /// the bus.
    pub fn upload(client: &GpuClient, words: &[u64], zero: &[(usize, usize)]) -> Result<Self, Error> {
        let mut gaps = Vec::with_capacity(zero.len() + 1);
        let mut at = 0usize;
        for &(z, len) in zero {
            if z < at || z + len > words.len() {
                return Err(Error::Shape(format!("zero ranges of a resident table: ({z}, {len}) after word {at} of {}", words.len())));
            }
            debug_assert!(words[z..z + len].iter().all(|&w| w == 0), "a zero range of a resident table holds words");
            gaps.push((at, z - at));
            at = z + len;
        }
        gaps.push((at, words.len() - at));
        let (lent, zero) = (Lent::new(words), zero.to_vec());
        let id = client.call(false, move |s| -> Result<u64, Error> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let words = unsafe { lent.get() };
            let buf = s.dev.buffer((words.len().max(1) * 8) as u64)?;
            let mut steps: Vec<crate::Step<'_>> = gaps
                .iter()
                .filter(|g| g.1 > 0)
                .map(|&(at, len)| crate::Step::UploadAt(&buf, (at * 8) as u64, crate::words_as_bytes(&words[at..at + len])))
                .collect();
            steps.extend(zero.iter().filter(|z| z.1 > 0).map(|&(at, len)| crate::Step::ZeroAt(&buf, (at * 8) as u64, (len * 8) as u64)));
            s.dev.run_with(&steps, |_| ())?;
            let id = s.id();
            s.tables.insert(id, Rc::new(buf));
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), id, words: words.len() })
    }

    /// The table's length in words.
    pub fn words(&self) -> usize {
        self.words
    }

    /// Commit the whole table (`2^params.word_vars` words, held in `order`) on the device, in the
    /// calling thread's innermost scope ([`super::with_service`]): the accelerated prover state its opening runs on.
    pub fn commit(&self, params: &BinPcsParams, order: TableOrder) -> Result<(BinCommitment, Box<dyn AcceleratedBinProverState>), Error> {
        let scope = SCOPES.with(|s| s.borrow().last().copied()).ok_or(Error::Unsupported("a resident table commits inside a GPU service scope"))?;
        let (table, params) = (self.id, params.clone());
        let (commitment, id) = self.client.call(false, move |s| -> Result<(BinCommitment, u64), Error> {
            let words = s.tables.get(&table).expect("resident table live").clone();
            let (commitment, state) = s.scope(scope).commit_resident(&params, &words, order)?;
            let id = s.id();
            s.bin.insert(id, (scope, Box::new(state)));
            Ok((commitment, id))
        })?;
        Ok((commitment, Box::new(ServiceBinState { client: self.client.clone(), id })))
    }

    /// Words `at .. at + len` of the table, for a job that reads them on the device.
    pub fn slice(&self, at: usize, len: usize) -> ServiceWords<'_> {
        assert!(at + len <= self.words, "a range of the resident table");
        ServiceWords::Table(self, at, len)
    }
}

impl Drop for ServiceTable {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.tables.remove(&id);
        });
    }
}

/// Words a service job reads: lent by the host, or a range of a resident table
/// ([`ServiceTable::slice`]), copied on the device.
#[derive(Clone, Copy)]
pub enum ServiceWords<'a> {
    Host(&'a [u64]),
    Table(&'a ServiceTable, usize, usize),
}

impl ServiceWords<'_> {
    pub fn len(&self) -> usize {
        match self {
            Self::Host(w) => w.len(),
            Self::Table(_, _, len) => *len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The words as a job on the service thread holds them until it runs.
    pub(super) fn lend(&self) -> LentWords {
        match *self {
            Self::Host(w) => LentWords::Host(Lent::new(w)),
            Self::Table(t, at, len) => LentWords::Table(t.id, at, len),
        }
    }
}

/// [`ServiceWords`] carried to the service thread.
pub(super) enum LentWords {
    Host(Lent<u64>),
    Table(u64, usize, usize),
}

impl LentWords {
    /// The resident buffer this job reads (none for lent host words).
    pub(super) fn table(&self, s: &Server) -> Option<Rc<Buffer>> {
        match self {
            Self::Host(_) => None,
            Self::Table(id, _, _) => Some(s.tables.get(id).expect("resident table live").clone()),
        }
    }

    /// SAFETY: call only inside the job the lender is blocked on; `table` is [`Self::table`]'s.
    pub(super) unsafe fn get<'a>(&'a self, table: Option<&'a Buffer>) -> BlockWords<'a> {
        match self {
            Self::Host(w) => BlockWords::Host(unsafe { w.get() }),
            Self::Table(_, at, len) => BlockWords::Device(table.expect("the resident table"), *at, *len),
        }
    }
}

/// A packed block for [`super::ServiceWiringBlocks::place`]: its words, the host's entries and
/// the entries the device writes from a compact description ([`crate::wiring::BlockPlan`]).
pub struct ServiceBlockPlan<'a> {
    pub words: ServiceWords<'a>,
    pub host: Vec<(u32, Vec<u32>)>,
    pub expand: Option<BlockExpand<'a>>,
}

/// A [`BlockExpand`] carried to the service thread: its row terms lent.
pub(super) struct LentExpand {
    runs: Vec<[u32; 6]>,
    rows: Vec<(Lent<u32>, Lent<u32>, [u32; 3], Vec<(u32, u32, u32)>)>,
}

impl LentExpand {
    pub(super) fn new(e: BlockExpand<'_>) -> Self {
        let rows = e.rows.into_iter().map(|r| (Lent::new(r.terms), Lent::new(r.offsets), [r.sides, r.a_at, r.b_at], r.ops)).collect();
        Self { runs: e.runs, rows }
    }

    /// SAFETY: call only inside the job the lender is blocked on.
    pub(super) unsafe fn get(&self) -> BlockExpand<'_> {
        BlockExpand {
            runs: self.runs.clone(),
            rows: self.rows.iter().map(|(t, o, [sides, a_at, b_at], ops)| RowTerms {
                terms: unsafe { t.get() },
                offsets: unsafe { o.get() },
                sides: *sides,
                a_at: *a_at,
                b_at: *b_at,
                ops: ops.clone(),
            }).collect(),
        }
    }
}

/// [`crate::skip::fold_slots`] on the service's device: blocks of `words` (a range of a resident
/// table, or the host's) folded at the weights `eq`, and the kernel's milliseconds.
pub fn fold_slots(client: &GpuClient, words: ServiceWords<'_>, slot_words: usize, eq: &[dsig_binfield::BinExt]) -> Result<(Vec<dsig_binfield::BinExt>, f64), Error> {
    let (lw, le) = (words.lend(), Lent::new(eq));
    client.call(false, move |s| {
        let table = lw.table(s);
        // SAFETY: the lender blocks in `call` until this job has finished.
        unsafe { crate::skip::fold_slots(&s.dev, lw.get(table.as_deref()), slot_words, le.get()) }
    })
}

/// [`crate::skip::arx_run`] on the service's device: an ARX program's slots written into the
/// resident table `table` from the resident witness `witness`; the failing instances' bits and
/// the kernel's milliseconds.
#[allow(clippy::too_many_arguments)]
pub fn arx_run(
    client: &GpuClient,
    program: &[u32],
    witness: &ServiceTable,
    codes_in: &[u32],
    codes_out: &[u32],
    table: &ServiceTable,
    parts: &[crate::skip::ArxRunPart],
    instances: usize,
    live: usize,
) -> Result<(Vec<u32>, f64), Error> {
    let (lp, li, lo, parts) = (Lent::new(program), Lent::new(codes_in), Lent::new(codes_out), parts.to_vec());
    let (wid, tid) = (witness.id, table.id);
    client.call(false, move |s| {
        let w = s.tables.get(&wid).expect("resident witness live").clone();
        let t = s.tables.get(&tid).expect("resident table live").clone();
        // SAFETY: the lender blocks in `call` until this job has finished.
        unsafe { crate::skip::arx_run(&s.dev, lp.get(), &w, li.get(), lo.get(), &t, &parts, instances, live) }
    })
}

/// A host slice a job on the service thread writes; only [`ServiceTable::download_into`] makes
/// one, and its lender blocks until the job has run.
struct LentMut(*mut u64, usize);

// SAFETY: the lender keeps the slice alive and untouched until the job writing it has finished.
unsafe impl Send for LentMut {}

impl ServiceTable {
    /// Copy words `at .. at + out.len()` of the table into `out`.
    pub fn download_into(&self, at: usize, out: &mut [u64]) -> Result<(), Error> {
        assert!(at + out.len() <= self.words, "a range of the resident table");
        let (id, dst) = (self.id, LentMut(out.as_mut_ptr(), out.len()));
        self.client.call(false, move |s| {
            let buf = s.tables.get(&id).expect("resident table live").clone();
            let dst = dst;
            s.dev.run_with(&[crate::Step::Download(&buf, (at * 8) as u64, (dst.1 * 8) as u64)], |slices| {
                // SAFETY: the lender blocks in `call` until this job has finished, and lends its
                // slice to it alone.
                let out = unsafe { std::slice::from_raw_parts_mut(dst.0.cast::<u8>(), dst.1 * 8) };
                out.copy_from_slice(slices[0]);
            })
        })
    }
}
