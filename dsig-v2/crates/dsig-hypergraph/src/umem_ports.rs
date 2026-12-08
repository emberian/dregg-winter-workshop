//! A region kernel bound to `Umem` pages by coeffect-typed ports.
//!
//! A [`UmemProgram`] is a [`RegionKernel`] together with a [`PortMap`]: every kernel input reads
//! one cell of one page, and every kernel output is written to one cell of a RAM page or emitted
//! as a public result. Pages are of two kinds ([`PageKind`]):
//!
//! * `Rom`: read-only (`!`, a `Shout` table: weights, the sensory inbox). Any number of ports may
//!   read the same ROM cell, and nothing writes one.
//! * `Ram`: read/write (a `Twist` page: recurrent state, one-shot tokens). A RAM cell is a linear
//!   resource: at most one input port reads it and at most one output port writes it, so one
//!   step never sees two names for one cell.
//!
//! Inputs come in three grades ([`InPort`]): `Rom` and `Ram` reads are graded
//! `Usage::Many` (the value read may be copied inside the kernel: the Gated-DeltaNet state is
//! multiplied by both the decay and the key), `RamOnce` reads are graded `Usage::One` (a mask, a
//! salt or a consumed inbox token: the kernel may use the value at most once, and the cell is
//! burned to `0` unless an output overwrites it). [`UmemProgram::new`] refuses a map that
//! breaks any of this: the aliasing rules are checked on the map, the grades by the
//! `Usage × WidthGrade` checker ([`check_region_coeffects`]) at the port grades and the proof
//! regime's budget, so a kernel that copies a `RamOnce` value is refused before anything runs.
//!
//! [`prove_umem_step`] gathers the inputs from the page images, proves the kernel with
//! `Optic + Shout` ([`prove_compute`]) for a context that also binds the program's digest
//! ([`UmemProgram::digest`], kernel and port map), and writes the outputs back.
//! [`verify_umem_step`] recomputes the inputs from the page images it is given, verifies the
//! compute receipt and returns the post-page images. The page images are public: this is the
//! public-page mode a frame opens its active pages in (the caller binds each image to the
//! commitment in its state tree); kernel inputs are public in an `Optic + Shout` receipt anyway.
//! [`crate::veiled_region`] proves the same step with pages held as hiding commitments and no
//! ported word shown.

use dsig_field::rng::XofRng;

use crate::coeffects::{Coeffect, CoeffectError};
use crate::kernel_receipt::{
    CoeffectCertificate, HypergraphComputeReceipt, KernelDigest, ReceiptError, RegionKernel, digest32, prove_compute,
    verify_compute,
};
use crate::pancake_catena_weld::{MAX_PROOF_BITS, Ty, Val};

/// Largest page a program may declare (`2^20` words): pages are opened as whole images.
pub const MAX_PAGE_LOG_WORDS: u8 = 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PageKind {
    /// Read-only `!` page (`Shout` table).
    Rom,
    /// Read/write page (`Twist` memory).
    Ram,
}

/// One page the program touches: its kind and `2^log_words` 64-bit cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PageDecl {
    pub kind: PageKind,
    pub log_words: u8,
}

impl PageDecl {
    pub const fn rom(log_words: u8) -> Self {
        Self { kind: PageKind::Rom, log_words }
    }

    pub const fn ram(log_words: u8) -> Self {
        Self { kind: PageKind::Ram, log_words }
    }

    pub const fn words(&self) -> usize {
        1usize << self.log_words
    }
}

/// Cell `cell` of the program's page number `page`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Cell {
    pub page: u32,
    pub cell: u32,
}

impl Cell {
    pub const fn new(page: u32, cell: u32) -> Self {
        Self { page, cell }
    }
}

/// Where a kernel input comes from, with its usage grade.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InPort {
    /// A ROM cell, graded `Many`.
    Rom(Cell),
    /// A RAM cell this port alone reads, graded `Many`.
    Ram(Cell),
    /// A RAM cell this port alone reads, graded `One`; burned to `0` after the step unless an
    /// output overwrites it.
    RamOnce(Cell),
}

impl InPort {
    pub const fn cell(&self) -> Cell {
        match self {
            Self::Rom(c) | Self::Ram(c) | Self::RamOnce(c) => *c,
        }
    }
}

/// Where a kernel output goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OutPort {
    /// Written to a RAM cell no other output writes.
    Ram(Cell),
    /// A public result only.
    Emit,
}

/// The ports of every kernel input and output, and the pages they name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PortMap {
    pub pages: Vec<PageDecl>,
    pub inputs: Vec<InPort>,
    pub outputs: Vec<OutPort>,
}

impl PortMap {
    /// Canonical encoding (bound into [`UmemProgram::digest`]).
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&(self.pages.len() as u64).to_le_bytes());
        for p in &self.pages {
            out.push(match p.kind {
                PageKind::Rom => 0,
                PageKind::Ram => 1,
            });
            out.push(p.log_words);
        }
        let cell = |out: &mut Vec<u8>, c: Cell| {
            out.extend_from_slice(&c.page.to_le_bytes());
            out.extend_from_slice(&c.cell.to_le_bytes());
        };
        out.extend_from_slice(&(self.inputs.len() as u64).to_le_bytes());
        for p in &self.inputs {
            let (tag, c) = match p {
                InPort::Rom(c) => (0, c),
                InPort::Ram(c) => (1, c),
                InPort::RamOnce(c) => (2, c),
            };
            out.push(tag);
            cell(&mut out, *c);
        }
        out.extend_from_slice(&(self.outputs.len() as u64).to_le_bytes());
        for p in &self.outputs {
            match p {
                OutPort::Ram(c) => {
                    out.push(1);
                    cell(&mut out, *c);
                }
                OutPort::Emit => out.push(0),
            }
        }
        out
    }
}

/// Which port a [`PortError`] is about.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PortRef {
    Input(usize),
    Output(usize),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PortError {
    /// The map has another number of input or output ports than the kernel.
    Arity { port: PortRef, expected: usize, found: usize },
    /// A page larger than [`MAX_PAGE_LOG_WORDS`].
    PageTooLarge { page: u32 },
    /// A port names a page the map does not declare, or a cell beyond its page.
    OutOfRange { port: PortRef, cell: Cell },
    /// A ROM port on a RAM page, a RAM port on a ROM page, or an output to a ROM page.
    KindMismatch { port: PortRef, cell: Cell },
    /// The kernel input or output at this port is not a word.
    NotWord { port: PortRef },
    /// Two input ports read one RAM cell, or two outputs write one cell.
    Alias { first: PortRef, second: PortRef, cell: Cell },
    /// The kernel uses the value of a `One`-graded input more than once.
    Fanout { input: usize, uses: usize },
    /// The coeffect checker refused the kernel at the port grades.
    Coeffect(CoeffectError),
    /// A page image has the wrong length, or there are not as many images as pages.
    PageShape { page: u32 },
    /// The receipt names another program, or its inputs are not the cells of the given pages.
    Statement(&'static str),
    /// The compute receipt was refused or could not be made.
    Receipt(ReceiptError),
    /// The veiled step was refused or could not be made ([`crate::veiled_region`]).
    Veil(crate::veiled_region::VeilError),
}

impl core::fmt::Display for PortError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Arity { port, expected, found } => write!(f, "{port:?}: {found} ports for {expected}"),
            Self::PageTooLarge { page } => write!(f, "page {page} exceeds 2^{MAX_PAGE_LOG_WORDS} words"),
            Self::OutOfRange { port, cell } => write!(f, "{port:?} names {cell:?} outside the declared pages"),
            Self::KindMismatch { port, cell } => write!(f, "{port:?} has the wrong page kind for {cell:?}"),
            Self::NotWord { port } => write!(f, "{port:?} is not a word port"),
            Self::Alias { first, second, cell } => write!(f, "{first:?} and {second:?} both own {cell:?}"),
            Self::Fanout { input, uses } => write!(f, "one-shot input {input} is used {uses} times"),
            Self::Coeffect(e) => write!(f, "coeffects: {e}"),
            Self::PageShape { page } => write!(f, "page image {page} has the wrong shape"),
            Self::Statement(m) => write!(f, "statement: {m}"),
            Self::Receipt(e) => write!(f, "receipt: {e}"),
            Self::Veil(e) => write!(f, "veiled step: {e}"),
        }
    }
}

impl std::error::Error for PortError {}

impl From<ReceiptError> for PortError {
    fn from(e: ReceiptError) -> Self {
        Self::Receipt(e)
    }
}

/// A region kernel with a checked port map.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemProgram {
    pub kernel: RegionKernel,
    pub ports: PortMap,
    /// The checker's certificate at [`UmemProgram::port_grades`] (stricter than the kernel's own
    /// all-`Many` certificate whenever a port is `RamOnce`).
    pub certificate: CoeffectCertificate,
}

impl UmemProgram {
    /// Check `ports` against `kernel` and the coeffect checker.
    pub fn new(kernel: RegionKernel, ports: PortMap) -> Result<Self, PortError> {
        let n_in = kernel.region.inputs.len();
        let n_out = kernel.region.outputs.len();
        if ports.inputs.len() != n_in {
            return Err(PortError::Arity { port: PortRef::Input(ports.inputs.len()), expected: n_in, found: ports.inputs.len() });
        }
        if ports.outputs.len() != n_out || kernel.circuit.output_tys.len() != n_out {
            return Err(PortError::Arity { port: PortRef::Output(ports.outputs.len()), expected: n_out, found: ports.outputs.len() });
        }
        if let Some(page) = ports.pages.iter().position(|p| p.log_words > MAX_PAGE_LOG_WORDS) {
            return Err(PortError::PageTooLarge { page: page as u32 });
        }
        let locate = |port: PortRef, c: Cell, want: PageKind| -> Result<(), PortError> {
            let decl = ports.pages.get(c.page as usize).ok_or(PortError::OutOfRange { port, cell: c })?;
            if c.cell as usize >= decl.words() {
                return Err(PortError::OutOfRange { port, cell: c });
            }
            if decl.kind != want {
                return Err(PortError::KindMismatch { port, cell: c });
            }
            Ok(())
        };
        let mut ram_readers: Vec<(Cell, PortRef)> = Vec::new();
        for (i, (p, ty)) in ports.inputs.iter().zip(&kernel.region.inputs).enumerate() {
            let port = PortRef::Input(i);
            if *ty != Ty::Word {
                return Err(PortError::NotWord { port });
            }
            match p {
                InPort::Rom(c) => locate(port, *c, PageKind::Rom)?,
                InPort::Ram(c) | InPort::RamOnce(c) => {
                    locate(port, *c, PageKind::Ram)?;
                    if let Some((_, first)) = ram_readers.iter().find(|(d, _)| d == c) {
                        return Err(PortError::Alias { first: *first, second: port, cell: *c });
                    }
                    ram_readers.push((*c, port));
                }
            }
        }
        let mut writers: Vec<(Cell, PortRef)> = Vec::new();
        for (j, (p, ty)) in ports.outputs.iter().zip(&kernel.circuit.output_tys).enumerate() {
            let port = PortRef::Output(j);
            if let OutPort::Ram(c) = p {
                if *ty != Ty::Word {
                    return Err(PortError::NotWord { port });
                }
                locate(port, *c, PageKind::Ram)?;
                if let Some((_, first)) = writers.iter().find(|(d, _)| d == c) {
                    return Err(PortError::Alias { first: *first, second: port, cell: *c });
                }
                writers.push((*c, port));
            }
        }
        let grades = port_grades(&kernel, &ports);
        let certificate = CoeffectCertificate::check(&kernel.region, grades, MAX_PROOF_BITS).map_err(|e| match e {
            ReceiptError::Coeffect(Some(CoeffectError::AffineReuse { wire, uses })) => PortError::Fanout { input: wire, uses },
            ReceiptError::Coeffect(Some(e)) => PortError::Coeffect(e),
            e => PortError::Receipt(e),
        })?;
        Ok(Self { kernel, ports, certificate })
    }

    /// The grade of each input: its declared width, `One` for `RamOnce`, `Many` otherwise.
    pub fn port_grades(&self) -> Vec<Coeffect> {
        port_grades(&self.kernel, &self.ports)
    }

    /// The name of the program: its kernel and its port map.
    pub fn digest(&self) -> KernelDigest {
        digest32(b"dsig.umem.program.v1", &[&self.kernel.digest(), &self.ports.canonical_bytes()])
    }

    fn check_pages(&self, pages: &[Vec<u64>]) -> Result<(), PortError> {
        if pages.len() != self.ports.pages.len() {
            return Err(PortError::PageShape { page: pages.len() as u32 });
        }
        for (i, (img, decl)) in pages.iter().zip(&self.ports.pages).enumerate() {
            if img.len() != decl.words() {
                return Err(PortError::PageShape { page: i as u32 });
            }
        }
        Ok(())
    }

    /// The kernel inputs the ports read from `pages`.
    pub fn gather(&self, pages: &[Vec<u64>]) -> Result<Vec<Val>, PortError> {
        self.check_pages(pages)?;
        Ok(self
            .ports
            .inputs
            .iter()
            .map(|p| {
                let c = p.cell();
                Val::W(pages[c.page as usize][c.cell as usize])
            })
            .collect())
    }

    /// `pages` after the step that produced `outputs`: one-shot cells burned, outputs written.
    pub fn apply(&self, pages: &[Vec<u64>], outputs: &[Val]) -> Result<Vec<Vec<u64>>, PortError> {
        self.check_pages(pages)?;
        if outputs.len() != self.ports.outputs.len() {
            return Err(PortError::Statement("output count"));
        }
        let mut post = pages.to_vec();
        for p in &self.ports.inputs {
            if let InPort::RamOnce(c) = p {
                post[c.page as usize][c.cell as usize] = 0;
            }
        }
        for (p, v) in self.ports.outputs.iter().zip(outputs) {
            if let OutPort::Ram(c) = p {
                let Val::W(w) = v else {
                    return Err(PortError::Statement("a RAM output is not a word"));
                };
                post[c.page as usize][c.cell as usize] = *w;
            }
        }
        Ok(post)
    }
}

impl UmemProgram {
    /// Every cell a port reads or writes, sorted, once each.
    pub fn touched(&self) -> Vec<Cell> {
        let mut cells: Vec<Cell> = self.ports.inputs.iter().map(InPort::cell).collect();
        cells.extend(self.ports.outputs.iter().filter_map(|p| match p {
            OutPort::Ram(c) => Some(*c),
            OutPort::Emit => None,
        }));
        cells.sort();
        cells.dedup();
        cells
    }

    /// The value of cell `c`, holding `pre` before the step, after the step that produced
    /// `outputs`: the output written to it, else `0` if a one-shot port read it, else `pre`.
    /// Agrees with [`Self::apply`] on every cell.
    pub fn post_cell(&self, c: Cell, pre: u64, outputs: &[Val]) -> Result<u64, PortError> {
        if outputs.len() != self.ports.outputs.len() {
            return Err(PortError::Statement("output count"));
        }
        for (p, v) in self.ports.outputs.iter().zip(outputs) {
            if *p == OutPort::Ram(c) {
                let Val::W(w) = v else {
                    return Err(PortError::Statement("a RAM output is not a word"));
                };
                return Ok(*w);
            }
        }
        Ok(if self.ports.inputs.contains(&InPort::RamOnce(c)) { 0 } else { pre })
    }
}

fn port_grades(kernel: &RegionKernel, ports: &PortMap) -> Vec<Coeffect> {
    ports
        .inputs
        .iter()
        .zip(&kernel.spec.input_bits)
        .map(|(p, &bits)| match p {
            InPort::Rom(_) | InPort::Ram(_) => Coeffect::unrestricted(bits),
            InPort::RamOnce(_) => Coeffect::affine(bits),
        })
        .collect()
}

/// One proved step of a [`UmemProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UmemStepReceipt {
    pub program: KernelDigest,
    pub compute: HypergraphComputeReceipt,
}

/// The context the compute proof is bound to: the program (kernel and ports) and the caller's.
pub fn step_context(program: &KernelDigest, context: &[u8]) -> [u8; 32] {
    digest32(b"dsig.umem.step.context.v1", &[program, context])
}

/// Run `program` on `pages` and prove it for `context`. Returns the post-page images.
pub fn prove_umem_step(
    program: &UmemProgram,
    pages: &[Vec<u64>],
    context: &[u8],
    rng: &mut XofRng,
) -> Result<(Vec<Vec<u64>>, UmemStepReceipt), PortError> {
    let inputs = program.gather(pages)?;
    let digest = program.digest();
    let compute = prove_compute(&program.kernel, &inputs, &step_context(&digest, context), rng)?;
    let post = program.apply(pages, &compute.outputs)?;
    Ok((post, UmemStepReceipt { program: digest, compute }))
}

/// Accept iff `receipt` proves `program` on `pages` for `context`. Returns the post-page images.
pub fn verify_umem_step(
    program: &UmemProgram,
    pages: &[Vec<u64>],
    receipt: &UmemStepReceipt,
    context: &[u8],
) -> Result<Vec<Vec<u64>>, PortError> {
    let digest = program.digest();
    if receipt.program != digest {
        return Err(PortError::Statement("the receipt names another program"));
    }
    if receipt.compute.inputs != program.gather(pages)? {
        return Err(PortError::Statement("the receipt's inputs are not the cells of these pages"));
    }
    verify_compute(&program.kernel, &receipt.compute, &step_context(&digest, context))?;
    program.apply(pages, &receipt.compute.outputs)
}

/// Accept iff `receipt` proves `program` for `context` on the input words `read` gives for the
/// cells its input ports name. The caller holds no page image: it answers for the cells of
/// [`UmemProgram::touched`] alone, and places the returned outputs with
/// [`UmemProgram::post_cell`]. `read` returning `None` refuses the step.
pub fn verify_umem_step_at_ports(
    program: &UmemProgram,
    read: impl Fn(Cell) -> Option<u64>,
    receipt: &UmemStepReceipt,
    context: &[u8],
) -> Result<Vec<Val>, PortError> {
    let digest = program.digest();
    if receipt.program != digest {
        return Err(PortError::Statement("the receipt names another program"));
    }
    let inputs: Option<Vec<Val>> = program.ports.inputs.iter().map(|p| read(p.cell()).map(Val::W)).collect();
    if inputs.as_ref() != Some(&receipt.compute.inputs) {
        return Err(PortError::Statement("the receipt's inputs are not the cells of these pages"));
    }
    verify_compute(&program.kernel, &receipt.compute, &step_context(&digest, context))?;
    Ok(receipt.compute.outputs.clone())
}

/// Port maps for the pinned Catena kernel `stdlib.qwen35.quantized.group-project-delta`
/// (inputs `row n0 n1 tid x0 x1 w00 w01 w10 w11 s0 s1 k0 k1 q0 q1 decay rate`, outputs
/// `ns0 ns1 out tag`).
pub mod group_delta {
    use super::{Cell, InPort, OutPort, PageDecl, PortMap};

    /// Page 0: the sensory ROM (`row n0 n1 tid decay rate`, two spare cells).
    pub const SENSORY: u32 = 0;
    /// Page 1: the weight ROM (`w00 w01 w10 w11 k0 k1 q0 q1`).
    pub const WEIGHTS: u32 = 1;
    /// Page 2: the recurrent state RAM (`s0 s1 out tag`).
    pub const STATE: u32 = 2;
    /// Page 3: the one-shot inbox RAM (`x0 x1`).
    pub const INBOX: u32 = 3;

    /// Sensory and weights read-only, the state read and rewritten in place, the inbox consumed.
    pub fn ports() -> PortMap {
        let rom = |p, c| InPort::Rom(Cell::new(p, c));
        let ram = |c| InPort::Ram(Cell::new(STATE, c));
        let once = |c| InPort::RamOnce(Cell::new(INBOX, c));
        PortMap {
            pages: vec![PageDecl::rom(3), PageDecl::rom(3), PageDecl::ram(2), PageDecl::ram(1)],
            inputs: vec![
                rom(SENSORY, 0),
                rom(SENSORY, 1),
                rom(SENSORY, 2),
                rom(SENSORY, 3),
                once(0),
                once(1),
                rom(WEIGHTS, 0),
                rom(WEIGHTS, 1),
                rom(WEIGHTS, 2),
                rom(WEIGHTS, 3),
                ram(0),
                ram(1),
                rom(WEIGHTS, 4),
                rom(WEIGHTS, 5),
                rom(WEIGHTS, 6),
                rom(WEIGHTS, 7),
                rom(SENSORY, 4),
                rom(SENSORY, 5),
            ],
            outputs: (0..4).map(|c| OutPort::Ram(Cell::new(STATE, c))).collect(),
        }
    }

    /// Page images holding the inputs `args` (in the kernel's input order) under [`ports`].
    pub fn pages(args: &[u64; 18]) -> Vec<Vec<u64>> {
        let a = args;
        vec![
            vec![a[0], a[1], a[2], a[3], a[16], a[17], 0, 0],
            vec![a[6], a[7], a[8], a[9], a[12], a[13], a[14], a[15]],
            vec![a[10], a[11], 0, 0],
            vec![a[4], a[5]],
        ]
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel_receipt::pinned;

    /// The in-regime inputs and outputs of `tests/kernel_receipt.rs`.
    const ARGS: [u64; 18] = [7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64];
    const OUT: [u64; 4] = [1, 1, 0, 15];

    fn program(ports: PortMap) -> Result<UmemProgram, PortError> {
        UmemProgram::new(pinned::catena_group_delta().unwrap(), ports)
    }

    #[test]
    fn the_port_map_is_typed_by_kind_ownership_and_grade() {
        let ok = program(group_delta::ports()).unwrap();
        assert_eq!(ok.certificate.input_grades[4], Coeffect::affine(10));
        assert_eq!(ok.certificate.input_grades[10], Coeffect::unrestricted(10));

        // The state is read twice inside the kernel (decay * s and k . s): as a one-shot value it
        // is refused by the checker, as an owned RAM cell it is fine.
        let mut ports = group_delta::ports();
        ports.inputs[10] = InPort::RamOnce(Cell::new(group_delta::STATE, 0));
        assert_eq!(program(ports).unwrap_err(), PortError::Fanout { input: 10, uses: 2 });
        // So is the decay, which three nodes read.
        let mut ports = group_delta::ports();
        ports.inputs[16] = InPort::RamOnce(Cell::new(group_delta::INBOX, 0));
        ports.inputs[4] = InPort::Rom(Cell::new(group_delta::SENSORY, 6));
        assert_eq!(program(ports).unwrap_err(), PortError::Fanout { input: 16, uses: 2 });

        // Two readers of one RAM cell, two writers of one cell.
        let mut ports = group_delta::ports();
        ports.inputs[11] = InPort::Ram(Cell::new(group_delta::STATE, 0));
        assert!(matches!(program(ports), Err(PortError::Alias { first: PortRef::Input(10), second: PortRef::Input(11), .. })));
        let mut ports = group_delta::ports();
        ports.outputs[3] = OutPort::Ram(Cell::new(group_delta::STATE, 2));
        assert!(matches!(program(ports), Err(PortError::Alias { first: PortRef::Output(2), second: PortRef::Output(3), .. })));
        // Two readers of one ROM cell are fine.
        let mut ports = group_delta::ports();
        ports.inputs[1] = InPort::Rom(Cell::new(group_delta::SENSORY, 0));
        assert!(program(ports).is_ok());

        // Writing a ROM page, reading a RAM page through a ROM port, a cell past the page.
        let mut ports = group_delta::ports();
        ports.outputs[0] = OutPort::Ram(Cell::new(group_delta::WEIGHTS, 0));
        assert!(matches!(program(ports), Err(PortError::KindMismatch { port: PortRef::Output(0), .. })));
        let mut ports = group_delta::ports();
        ports.inputs[0] = InPort::Rom(Cell::new(group_delta::STATE, 3));
        assert!(matches!(program(ports), Err(PortError::KindMismatch { port: PortRef::Input(0), .. })));
        let mut ports = group_delta::ports();
        ports.inputs[11] = InPort::Ram(Cell::new(group_delta::STATE, 4));
        assert!(matches!(program(ports), Err(PortError::OutOfRange { .. })));
        let mut ports = group_delta::ports();
        ports.inputs.pop();
        assert!(matches!(program(ports), Err(PortError::Arity { .. })));

        // Another port map is another program.
        let mut ports = group_delta::ports();
        ports.outputs[3] = OutPort::Emit;
        assert_ne!(program(ports).unwrap().digest(), ok.digest());
    }

    #[test]
    fn a_step_reads_the_pages_and_writes_back_only_its_ram_cells() {
        let prog = program(group_delta::ports()).unwrap();
        let pre = group_delta::pages(&ARGS);
        let mut rng = XofRng::from_seed([5; 32]);
        let (post, receipt) = prove_umem_step(&prog, &pre, b"frame 1", &mut rng).unwrap();
        assert_eq!(receipt.compute.outputs, OUT.map(Val::W).to_vec());
        assert_eq!(post[group_delta::STATE as usize], OUT.to_vec());
        assert_eq!(post[group_delta::INBOX as usize], vec![0, 0]);
        assert_eq!(post[..2], pre[..2]);
        assert_eq!(verify_umem_step(&prog, &pre, &receipt, b"frame 1").unwrap(), post);

        // Other pages than the receipt read, another frame, another program.
        let mut other = pre.clone();
        other[group_delta::WEIGHTS as usize][0] += 1;
        assert!(matches!(verify_umem_step(&prog, &other, &receipt, b"frame 1"), Err(PortError::Statement(_))));
        assert!(matches!(verify_umem_step(&prog, &pre, &receipt, b"frame 2"), Err(PortError::Receipt(_))));
        let mut ports = group_delta::ports();
        ports.outputs[3] = OutPort::Emit;
        let emit = program(ports).unwrap();
        assert!(matches!(verify_umem_step(&emit, &pre, &receipt, b"frame 1"), Err(PortError::Statement(_))));
        let mut relabelled = receipt.clone();
        relabelled.program = emit.digest();
        assert!(matches!(verify_umem_step(&emit, &pre, &relabelled, b"frame 1"), Err(PortError::Receipt(_))));
    }
}
