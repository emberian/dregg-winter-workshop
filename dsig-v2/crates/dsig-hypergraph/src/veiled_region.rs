//! Region kernels proved over hidden port cells: no ported word is shown to the verifier.
//!
//! [`crate::pancake_catena_weld::prove_region`] takes the region's inputs and outputs as public
//! values. Here they are cells of tables the caller holds behind zero-knowledge WHIR commitments
//! ([`hiding_table`]), and the verifier sees commitments only.
//!
//! **Statement.** For a region circuit, a [`VeilBinding`] and one commitment per bound table:
//! there are table contents and a circuit witness such that every hidden input is the bound
//! table cell and an integer below its declared width, the circuit's constraints hold (so its
//! outputs are the region's on those inputs, as for [`crate::pancake_catena_weld::verify_region`]),
//! every hidden output is the bound table cell, every public input and output is the value the
//! verifier holds, and the binding's cell equalities and zero cells hold.
//!
//! **Construction.** The circuit is lowered to a hypergraph without `Lookup` edges
//! ([`crate::open_hypergraph::OpenHypergraph::lower_for_veil`]): each lookup becomes a committed
//! one-hot selector with polynomial constraints, each hidden word input gets a bit
//! decomposition, and each binding is a linear constraint between a circuit wire and a table
//! cell. Every constraint is an output of the lowered hypergraph with a constant expected value,
//! so the statement is `lowered(cells) = expected`, proved by the masked reverse-adjoint
//! sumcheck [`prove_zk_from_trace`] with the bound tables, one witness table (circuit inputs,
//! lookup values, selectors, bits) and the auxiliary mask table as its hidden tables. The
//! verifier's random cotangent on the outputs batches all constraints; nothing new is added to
//! the sumcheck protocol itself.
//!
//! **Soundness.** That of [`verify_optic_adjoint_zk`] for the lowered hypergraph, plus the
//! lowering: a boolean vector summing to one is one-hot, so the selector constraints hold iff
//! the lookup does, and `bits` boolean cells weighted by powers of two are an integer below
//! `2^bits < p`. The claims this module returns for the bound tables ([`PortClaims`]) must be
//! opened by the caller against the commitments, in the one opening each commitment gets.
//!
//! **What is hidden.** Public: the circuit, the binding (which cell each port names, all
//! shapes), the commitments, and the inputs and outputs bound [`PortBind::Public`]. Hidden,
//! honest-verifier and statistical, by the argument of [`crate::chained_training`] (Libra-masked
//! rounds, dummy-masked layer claims, `T || 0 || R` tables opened once at points with a uniform
//! top coordinate): every table cell, every circuit wire, every selector and bit. That argument
//! is not mechanized, it assumes one opening per commitment, and the lowering to one-hot
//! selectors is written in Rust, not emitted by the Lean compiler.
//!
//! **Umem steps.** [`prove_umem_step_veiled`] runs a [`UmemProgram`] with some pages veiled. A
//! veiled page is a [`CarriedCommitment`] of its words. A step opens the pre-commitment of each
//! veiled page once (at its pending claims and the step's), commits each post-page twice (the
//! `C' / carry` pattern of [`crate::chained_training`]): the first is opened in the step, so
//! everything the step states is checked when it is verified; the second is handed on unopened
//! with one pending claim, the value of the common table at a point drawn after both
//! commitments. A carried commitment that does not hold the post-page can never be opened, so
//! no later step verifies from it; nothing the step itself stated depends on it. Cells no port
//! names are carried by an equality constraint between the pre- and post-table, one-shot cells
//! are constrained to zero, and written cells to the region's outputs: the verifier learns the
//! post-commitments and no word. A read-only page is re-committed too, since a zero-knowledge
//! WHIR commitment is opened once. The cost is linear in the page size.

use dsig_field::poly::mle_eval_base;
use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript};
use dsig_whir::{Commitment, ProverState, WhirError, WhirParams, WhirProof, commit, open, verify};

use crate::chained_training::CarriedCommitment;
use crate::kernel_receipt::KernelDigest;
use crate::open_hypergraph::{HgError, VeilLowered, VeilRef, VeilSpec};
use crate::optic_adjoint::{
    AdjointError, ZkAdjointProof, ZkLayout, ZkShape, hiding_params, hiding_table, hiding_vars, prove_zk_from_trace,
    verify_optic_adjoint_zk, zk_aux_table, zk_shape,
};
use crate::pancake_catena_weld::{
    FP_MODULUS, ProofSpec, Region, RegionCircuit, Ty, Val, WeldError, lower_region_to_circuit, output_fp, public_input_fp,
    region_witness,
};
use crate::umem_ports::{Cell, InPort, OutPort, PortError, UmemProgram};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VeilError {
    /// The region has no circuit or no honest witness on these inputs.
    Region(WeldError),
    Graph(HgError),
    /// The binding does not fit the circuit, or the public values do not fit the binding.
    Binding(&'static str),
    /// The prover's tables do not satisfy the statement.
    Witness(&'static str),
    /// The masked proof was refused.
    Proof(AdjointError),
    /// The opening of table `table` (bound tables, then the witness table, then the mask table).
    Opening { table: usize, err: WhirError },
}

impl core::fmt::Display for VeilError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for VeilError {}

impl From<WeldError> for VeilError {
    fn from(e: WeldError) -> Self {
        Self::Region(e)
    }
}

impl From<HgError> for VeilError {
    fn from(e: HgError) -> Self {
        Self::Graph(e)
    }
}

impl From<AdjointError> for VeilError {
    fn from(e: AdjointError) -> Self {
        Self::Proof(e)
    }
}

/// Where a region input or output lives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PortBind {
    /// A value the verifier holds.
    Public,
    /// Cell `cell` of bound table `table`.
    Cell { table: usize, cell: usize },
}

/// The bound tables of a veiled region proof and what ties the region to them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VeilBinding {
    /// Data cells of each bound table (its commitment holds [`hiding_table`] of them).
    pub table_lens: Vec<usize>,
    /// One per region input.
    pub inputs: Vec<PortBind>,
    /// One per region output.
    pub outputs: Vec<PortBind>,
    /// Pairs of `(table, cell)` that hold the same value.
    pub equal: Vec<[(usize, usize); 2]>,
    /// Cells `(table, cell)` that hold zero.
    pub zero: Vec<(usize, usize)>,
}

/// The evaluation claims a veiled proof leaves on each bound table, in binding order. The proof
/// is accepted only once each list is opened against its table's commitment.
pub type PortClaims = Vec<Vec<(Vec<Ext5>, Ext5)>>;

/// The lowered statement of a circuit under a binding: both sides compute it.
struct VeilStatement {
    lowered: VeilLowered,
    layout: ZkLayout,
    shape: ZkShape,
    /// Region outputs bound [`PortBind::Public`], ascending.
    public_outputs: Vec<usize>,
    /// Region inputs bound [`PortBind::Public`], ascending.
    public_inputs: Vec<usize>,
    /// Circuit outputs after the region's: its zero checks.
    zero_checks: usize,
}

impl VeilStatement {
    fn new(circ: &RegionCircuit, binding: &VeilBinding) -> Result<Self, VeilError> {
        let n_out_hg = circ.hg.outputs().len();
        if binding.inputs.len() != circ.n_public
            || circ.input_tys.len() != circ.n_public
            || circ.input_bits.len() != circ.n_public
            || binding.outputs.len() != circ.n_outputs
            || circ.n_outputs > n_out_hg
            || circ.n_public > circ.hg.inputs().len()
        {
            return Err(VeilError::Binding("one binding per region input and output"));
        }
        if binding.table_lens.contains(&0) {
            return Err(VeilError::Binding("an empty table"));
        }
        // The zero checks are exactly the circuit outputs after the region's.
        if circ.zero_outputs.len() != n_out_hg - circ.n_outputs || circ.zero_outputs.iter().enumerate().any(|(j, z)| *z != circ.n_outputs + j) {
            return Err(VeilError::Binding("the circuit's zero checks are not its trailing outputs"));
        }
        let mut offsets = Vec::with_capacity(binding.table_lens.len());
        let mut ext = 0usize;
        for len in &binding.table_lens {
            offsets.push(ext);
            ext += len;
        }
        let at = |(table, cell): (usize, usize)| match binding.table_lens.get(table) {
            Some(len) if cell < *len => Ok(VeilRef::Ext(offsets[table] + cell)),
            _ => Err(VeilError::Binding("a cell outside the bound tables")),
        };
        let minus_one = -Fp::ONE;
        let mut spec = VeilSpec { ext, ..VeilSpec::default() };
        let mut public_inputs = Vec::new();
        for (i, bind) in binding.inputs.iter().enumerate() {
            match *bind {
                PortBind::Public => {
                    public_inputs.push(i);
                    spec.exposed.push(VeilRef::Input(i));
                }
                PortBind::Cell { table, cell } => {
                    spec.linear.push(vec![(VeilRef::Input(i), Fp::ONE), (at((table, cell))?, minus_one)]);
                    if circ.input_tys[i] == Ty::Word {
                        spec.ranges.push((i, circ.input_bits[i]));
                    }
                }
            }
        }
        let mut public_outputs = Vec::new();
        for (k, bind) in binding.outputs.iter().enumerate() {
            match *bind {
                PortBind::Public => public_outputs.push(k),
                PortBind::Cell { table, cell } => spec.linear.push(vec![(VeilRef::Output(k), Fp::ONE), (at((table, cell))?, minus_one)]),
            }
        }
        for [a, b] in &binding.equal {
            spec.linear.push(vec![(at(*a)?, Fp::ONE), (at(*b)?, minus_one)]);
        }
        for z in &binding.zero {
            spec.exposed.push(at(*z)?);
        }
        spec.public_outputs = public_outputs.iter().copied().chain(circ.n_outputs..n_out_hg).collect();
        let lowered = circ.hg.lower_for_veil(&spec)?;
        let layout = ZkLayout { segments: binding.table_lens.iter().map(|l| (*l, true)).chain([(lowered.witness_len(), true)]).collect() };
        let shape = zk_shape(&lowered.hg, &layout)?;
        Ok(Self { lowered, layout, shape, public_outputs, public_inputs, zero_checks: n_out_hg - circ.n_outputs })
    }

    /// The outputs the lowered hypergraph must have for these public output and input values
    /// (in the order of [`Self::public_outputs`] and [`Self::public_inputs`]).
    fn expected(&self, outputs: &[Fp], inputs: &[Fp], zero_cells: usize) -> Vec<Fp> {
        let mut e = outputs.to_vec();
        e.extend(core::iter::repeat_n(Fp::ZERO, self.zero_checks));
        e.extend_from_slice(inputs);
        e.extend(core::iter::repeat_n(Fp::ZERO, zero_cells));
        e.extend_from_slice(&self.lowered.expected_tail);
        e
    }

    fn witness_params(&self) -> WhirParams {
        hiding_params(self.lowered.witness_len())
    }

    fn aux_params(&self) -> WhirParams {
        hiding_params(self.shape.aux_len())
    }
}

/// A proof that a region's circuit holds on hidden cells, up to the [`PortClaims`] on the bound
/// tables.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VeiledRegionProof {
    /// Commitment of the witness table: circuit inputs, lookup values, selectors, range bits.
    pub witness_commitment: Commitment,
    /// Commitment of the auxiliary table: round masks and layer dummies.
    pub aux_commitment: Commitment,
    pub adjoint: ZkAdjointProof,
    pub witness_opening: WhirProof,
    pub aux_opening: WhirProof,
}

impl VeiledRegionProof {
    pub fn size_bytes(&self) -> usize {
        self.witness_commitment.to_bytes().len()
            + self.aux_commitment.to_bytes().len()
            + self.adjoint.size_bytes()
            + self.witness_opening.to_bytes().len()
            + self.aux_opening.to_bytes().len()
    }
}

/// Prove `region(inputs)` with the ports bound as `binding` says. `tables[j]` is the full hiding
/// table behind `commitments[j]`; its bound cells must already hold the inputs and the outputs.
/// Returns the region's outputs, the proof and the claims the caller must open on each table.
#[allow(clippy::too_many_arguments)]
pub fn prove_region_veiled_zk(
    region: &Region,
    spec: &ProofSpec,
    inputs: &[Val],
    binding: &VeilBinding,
    tables: &[&[Fp]],
    commitments: &[Commitment],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Val>, VeiledRegionProof, PortClaims), VeilError> {
    prove_region_veiled_claimed(region, spec, inputs, binding, tables, commitments, true, t, rng)
}

/// [`prove_region_veiled_zk`]; with `honest` unset the tables are proved as they are, whatever
/// they hold (a cheating prover, for tests: the result does not verify unless the statement
/// holds).
#[allow(clippy::too_many_arguments)]
fn prove_region_veiled_claimed(
    region: &Region,
    spec: &ProofSpec,
    inputs: &[Val],
    binding: &VeilBinding,
    tables: &[&[Fp]],
    commitments: &[Commitment],
    honest: bool,
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Vec<Val>, VeiledRegionProof, PortClaims), VeilError> {
    let circ = lower_region_to_circuit(region, spec)?;
    let st = VeilStatement::new(&circ, binding)?;
    let n = binding.table_lens.len();
    if tables.len() != n
        || commitments.len() != n
        || tables.iter().zip(&binding.table_lens).any(|(tab, len)| tab.len() != 1 << hiding_vars(*len))
    {
        return Err(VeilError::Binding("one hiding table and one commitment per bound table"));
    }
    let all_in = region_witness(region, spec, inputs)?;
    let wires = circ.hg.eval_wires(&all_in)?;
    let full: Vec<Fp> = circ.hg.outputs().iter().map(|w| wires[*w as usize]).collect();
    if full[circ.n_outputs..].iter().any(|z| *z != Fp::ZERO) {
        return Err(VeilError::Witness("a gadget constraint is unsatisfied"));
    }
    let outs: Vec<Val> =
        full[..circ.n_outputs].iter().zip(&circ.output_tys).map(|(f, ty)| if *ty == Ty::Field { Val::F(*f) } else { Val::W(f.value()) }).collect();

    let ext: Vec<Fp> = tables.iter().zip(&binding.table_lens).flat_map(|(tab, len)| tab[..*len].iter().copied()).collect();
    let low_in = st.lowered.inputs(&circ.hg, &ext, &wires)?;
    let low_wires = st.lowered.hg.eval_wires(&low_in)?;
    let pub_out: Vec<Fp> = st.public_outputs.iter().map(|k| full[*k]).collect();
    let pub_in: Vec<Fp> = st.public_inputs.iter().map(|i| all_in[*i]).collect();
    let expected = st.expected(&pub_out, &pub_in, binding.zero.len());
    if honest && st.lowered.hg.outputs().iter().zip(&expected).any(|(w, e)| low_wires[*w as usize] != *e) {
        return Err(VeilError::Witness("the tables do not hold the ports, or a cell constraint fails"));
    }

    let witness_table = hiding_table(&low_in[ext.len()..], rng);
    let (witness_commitment, witness_state) = commit(&st.witness_params(), &witness_table, rng);
    let aux_table = zk_aux_table(&st.shape, rng);
    let (aux_commitment, aux_state) = commit(&st.aux_params(), &aux_table, rng);
    let tabs: Vec<&[Fp]> = tables.iter().copied().chain([&witness_table[..], &aux_table[..]]).collect();
    let comms: Vec<Commitment> = commitments.iter().copied().chain([witness_commitment, aux_commitment]).collect();
    let (adjoint, claims) = prove_zk_from_trace(&st.lowered.hg, &st.layout, &st.shape, &low_wires, &expected, &tabs, &comms, t)?;
    let witness_opening =
        open(&st.witness_params(), witness_state, &claims.tables[n], t).map_err(|err| VeilError::Opening { table: n, err })?;
    let aux_opening = open(&st.aux_params(), aux_state, &claims.tables[n + 1], t).map_err(|err| VeilError::Opening { table: n + 1, err })?;
    let mut port_claims = claims.tables;
    port_claims.truncate(n);
    Ok((outs, VeiledRegionProof { witness_commitment, aux_commitment, adjoint, witness_opening, aux_opening }, port_claims))
}

/// Accept iff `proof` shows the circuit's statement under `binding` for the bound tables behind
/// `commitments`, given that the returned claims hold on them. `public_inputs[i]` and
/// `public_outputs[k]` are `Some` exactly for the ports bound [`PortBind::Public`].
pub fn verify_region_veiled_zk(
    circ: &RegionCircuit,
    binding: &VeilBinding,
    public_inputs: &[Option<Val>],
    public_outputs: &[Option<Val>],
    commitments: &[Commitment],
    proof: &VeiledRegionProof,
    t: &mut Transcript,
) -> Result<PortClaims, VeilError> {
    let st = VeilStatement::new(circ, binding)?;
    let n = binding.table_lens.len();
    if commitments.len() != n || public_inputs.len() != binding.inputs.len() || public_outputs.len() != binding.outputs.len() {
        return Err(VeilError::Binding("one commitment per bound table, one value slot per port"));
    }
    let shown = |v: &Option<Val>, bind: &PortBind| v.is_some() == (*bind == PortBind::Public);
    if !public_inputs.iter().zip(&binding.inputs).all(|(v, b)| shown(v, b)) || !public_outputs.iter().zip(&binding.outputs).all(|(v, b)| shown(v, b)) {
        return Err(VeilError::Binding("a value is shown for a hidden port, or missing for a public one"));
    }
    let mut pub_in = Vec::with_capacity(st.public_inputs.len());
    for &i in &st.public_inputs {
        let v = public_inputs[i].as_ref().and_then(|v| public_input_fp(circ, i, v));
        pub_in.push(v.ok_or(VeilError::Binding("a public input has the wrong type or width"))?);
    }
    let mut pub_out = Vec::with_capacity(st.public_outputs.len());
    for &k in &st.public_outputs {
        let v = public_outputs[k].as_ref().and_then(|v| output_fp(circ, k, v));
        pub_out.push(v.ok_or(VeilError::Binding("a public output has the wrong type or width"))?);
    }
    let expected = st.expected(&pub_out, &pub_in, binding.zero.len());
    let comms: Vec<Commitment> = commitments.iter().copied().chain([proof.witness_commitment, proof.aux_commitment]).collect();
    let claims = verify_optic_adjoint_zk(&st.lowered.hg, &st.layout, &st.shape, &[], &expected, &comms, &proof.adjoint, t)?;
    verify(&st.witness_params(), &proof.witness_commitment, &claims.tables[n], &proof.witness_opening, t)
        .map_err(|err| VeilError::Opening { table: n, err })?;
    verify(&st.aux_params(), &proof.aux_commitment, &claims.tables[n + 1], &proof.aux_opening, t)
        .map_err(|err| VeilError::Opening { table: n + 1, err })?;
    let mut port_claims = claims.tables;
    port_claims.truncate(n);
    Ok(port_claims)
}

// ---------------------------------------------------------------------------------------------
// Umem steps over veiled pages
// ---------------------------------------------------------------------------------------------

/// A veiled page as its holder keeps it: the words, and the unopened commitment of them. A step
/// consumes it, since the commitment is opened once.
pub struct VeiledPage {
    words: Vec<u64>,
    table: Vec<Fp>,
    state: ProverState,
    public: CarriedCommitment,
}

impl core::fmt::Debug for VeiledPage {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("VeiledPage").field("public", &self.public).finish_non_exhaustive()
    }
}

/// WHIR parameters of the commitment of a veiled page of `words` words.
pub fn veiled_page_params(words: usize) -> WhirParams {
    hiding_params(words)
}

impl VeiledPage {
    /// Commit `words` (each below the field modulus) under fresh randomness. Nothing is pending.
    pub fn seal(words: Vec<u64>, rng: &mut XofRng) -> Result<Self, VeilError> {
        if words.is_empty() || words.iter().any(|w| *w >= FP_MODULUS) {
            return Err(VeilError::Binding("a veiled page holds field-sized words"));
        }
        let cells: Vec<Fp> = words.iter().map(|w| Fp::new(*w)).collect();
        let table = hiding_table(&cells, rng);
        let (commitment, state) = commit(&veiled_page_params(words.len()), &table, rng);
        Ok(Self { words, table, state, public: CarriedCommitment { commitment, pending: Vec::new() } })
    }

    pub fn words(&self) -> &[u64] {
        &self.words
    }

    /// What the page's leaf commits to: the commitment and the claims its opening must include.
    pub fn public(&self) -> &CarriedCommitment {
        &self.public
    }
}

/// A page of a veiled step as the prover holds it.
#[derive(Debug)]
pub enum StepPage {
    /// Its ported words are shown to the verifier.
    Public(Vec<u64>),
    Veiled(VeiledPage),
}

impl StepPage {
    pub fn words(&self) -> &[u64] {
        match self {
            Self::Public(w) => w,
            Self::Veiled(p) => p.words(),
        }
    }
}

/// One proved step of a [`UmemProgram`] with veiled pages. It names no word of a veiled page.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VeiledStepReceipt {
    pub program: KernelDigest,
    /// The region's outputs that are emitted or written to a public page; `None` for an output
    /// written to a veiled page.
    pub outputs: Vec<Option<Val>>,
    /// Per veiled page, in page order: the commitment of the post-page opened in this step.
    pub post: Vec<Commitment>,
    /// Per veiled page: the second commitment of the same table, handed to the next step.
    pub carry: Vec<Commitment>,
    /// Per veiled page: the common value of `post` and `carry` at the link point.
    pub link_values: Vec<Ext5>,
    pub proof: VeiledRegionProof,
    /// The one opening of each pre-page commitment and of each `post` commitment.
    pub pre_openings: Vec<WhirProof>,
    pub post_openings: Vec<WhirProof>,
}

/// The binding of `program` with the pages of `veiled` hidden: bound tables are the pre-pages of
/// the veiled pages in page order, then their post-pages.
fn step_binding(program: &UmemProgram, veiled: &[bool]) -> VeilBinding {
    let index: Vec<Option<usize>> = veiled
        .iter()
        .scan(0usize, |n, v| {
            let i = v.then_some(*n);
            *n += *v as usize;
            Some(i)
        })
        .collect();
    let nv = veiled.iter().filter(|v| **v).count();
    let lens: Vec<usize> = program.ports.pages.iter().zip(veiled).filter(|(_, v)| **v).map(|(d, _)| d.words()).collect();
    let pre = |c: Cell| index[c.page as usize].map(|j| (j, c.cell as usize));
    let post = |c: Cell| index[c.page as usize].map(|j| (nv + j, c.cell as usize));
    let bind = |at: Option<(usize, usize)>| at.map_or(PortBind::Public, |(table, cell)| PortBind::Cell { table, cell });
    let inputs = program.ports.inputs.iter().map(|p| bind(pre(p.cell()))).collect();
    let outputs = program
        .ports
        .outputs
        .iter()
        .map(|p| match p {
            OutPort::Ram(c) => bind(post(*c)),
            OutPort::Emit => PortBind::Public,
        })
        .collect();
    let (mut equal, mut zero) = (Vec::new(), Vec::new());
    for (page, decl) in program.ports.pages.iter().enumerate() {
        for cell in 0..decl.words() as u32 {
            let c = Cell::new(page as u32, cell);
            let (Some(a), Some(b)) = (post(c), pre(c)) else { continue };
            // The post-value of a cell, as `UmemProgram::post_cell` gives it.
            if program.ports.outputs.contains(&OutPort::Ram(c)) {
                continue;
            }
            if program.ports.inputs.contains(&InPort::RamOnce(c)) {
                zero.push(a);
            } else {
                equal.push([a, b]);
            }
        }
    }
    VeilBinding { table_lens: [&lens[..], &lens].concat(), inputs, outputs, equal, zero }
}

fn step_transcript(program: &KernelDigest, context: &[u8], pre: &[&CarriedCommitment], post: &[Commitment], carry: &[Commitment]) -> Transcript {
    let mut t = Transcript::new(b"dsig.umem.step.veiled.v1");
    t.absorb(b"program", program);
    t.absorb(b"context", context);
    for c in pre {
        t.absorb(b"pre", &c.canonical_bytes());
    }
    for c in post {
        t.absorb(b"post", &c.to_bytes());
    }
    for c in carry {
        t.absorb(b"carry", &c.to_bytes());
    }
    t
}

/// The link point of veiled page `j`: every coordinate, the top one included, is a challenge.
fn link_point(j: usize, words: usize, t: &mut Transcript) -> Vec<Ext5> {
    t.absorb(b"umem-veil/link-point", &(j as u64).to_le_bytes());
    t.challenge_exts(hiding_vars(words))
}

/// What a cheating prover of the tests commits instead of the honest post-pages.
#[derive(Default)]
struct Forgery<'a> {
    /// Rewrites the words of the post-page of veiled page `j` before both commitments.
    post: Option<&'a dyn Fn(usize, &mut Vec<u64>)>,
    /// Rewrites the words behind the carried commitment only.
    carry: Option<&'a dyn Fn(usize, &mut Vec<u64>)>,
}

/// Run `program` on `pages` and prove the step for `context`, showing no word of a veiled page.
/// Returns the post-pages (veiled ones under their carried commitments) and the receipt.
pub fn prove_umem_step_veiled(
    program: &UmemProgram,
    pages: Vec<StepPage>,
    context: &[u8],
    rng: &mut XofRng,
) -> Result<(Vec<StepPage>, VeiledStepReceipt), PortError> {
    prove_step(program, pages, context, &Forgery::default(), rng)
}

fn prove_step(
    program: &UmemProgram,
    pages: Vec<StepPage>,
    context: &[u8],
    forge: &Forgery<'_>,
    rng: &mut XofRng,
) -> Result<(Vec<StepPage>, VeiledStepReceipt), PortError> {
    let images: Vec<Vec<u64>> = pages.iter().map(|p| p.words().to_vec()).collect();
    let inputs = program.gather(&images)?;
    let reference = program.kernel.region.eval_honest(&inputs).map_err(|e| PortError::Veil(e.into()))?;
    let post_images = program.apply(&images, &reference)?;
    let veiled: Vec<bool> = pages.iter().map(|p| matches!(p, StepPage::Veiled(_))).collect();
    let binding = step_binding(program, &veiled);
    let digest = program.digest();

    let mut pre: Vec<VeiledPage> = Vec::new();
    let mut posts: Vec<(Vec<u64>, Vec<Fp>, Commitment, ProverState)> = Vec::new();
    let mut carries: Vec<(Vec<u64>, Vec<Fp>, Commitment, ProverState)> = Vec::new();
    for (page, post_words) in pages.into_iter().zip(&post_images) {
        let StepPage::Veiled(p) = page else { continue };
        let j = pre.len();
        let params = veiled_page_params(post_words.len());
        let mut words = post_words.clone();
        if let Some(f) = forge.post {
            f(j, &mut words);
        }
        let table = hiding_table(&words.iter().map(|w| Fp::new(*w)).collect::<Vec<_>>(), rng);
        let (c, s) = commit(&params, &table, rng);
        let mut carried_words = words.clone();
        let carry_table = match forge.carry {
            Some(f) => {
                f(j, &mut carried_words);
                hiding_table(&carried_words.iter().map(|w| Fp::new(*w)).collect::<Vec<_>>(), rng)
            }
            None => table.clone(),
        };
        let (cc, cs) = commit(&params, &carry_table, rng);
        posts.push((words, table, c, s));
        carries.push((carried_words, carry_table, cc, cs));
        pre.push(p);
    }
    let nv = pre.len();
    let pre_public: Vec<&CarriedCommitment> = pre.iter().map(|p| &p.public).collect();
    let post_commitments: Vec<Commitment> = posts.iter().map(|p| p.2).collect();
    let carry_commitments: Vec<Commitment> = carries.iter().map(|p| p.2).collect();
    let mut t = step_transcript(&digest, context, &pre_public, &post_commitments, &carry_commitments);

    let tables: Vec<&[Fp]> = pre.iter().map(|p| &p.table[..]).chain(posts.iter().map(|p| &p.1[..])).collect();
    let commitments: Vec<Commitment> = pre.iter().map(|p| p.public.commitment).chain(post_commitments.iter().copied()).collect();
    let honest = forge.post.is_none();
    let (outs, proof, claims) =
        prove_region_veiled_claimed(&program.kernel.region, &program.kernel.spec, &inputs, &binding, &tables, &commitments, honest, &mut t, rng)
            .map_err(PortError::Veil)?;

    let mut links = Vec::with_capacity(nv);
    for (j, post) in posts.iter().enumerate() {
        let z = link_point(j, post.0.len(), &mut t);
        let v = mle_eval_base(&post.1, &z);
        t.absorb_ext(b"umem-veil/link-value", &[v]);
        links.push((z, v));
    }
    let mut pre_openings = Vec::with_capacity(nv);
    for (j, p) in pre.into_iter().enumerate() {
        let mut cl = p.public.pending.clone();
        cl.extend(claims[j].iter().cloned());
        let params = veiled_page_params(p.words.len());
        pre_openings.push(open(&params, p.state, &cl, &mut t).map_err(|err| PortError::Veil(VeilError::Opening { table: j, err }))?);
    }
    let mut post_openings = Vec::with_capacity(nv);
    for (j, (words, _, _, state)) in posts.into_iter().enumerate() {
        let mut cl = claims[nv + j].clone();
        cl.push(links[j].clone());
        let params = veiled_page_params(words.len());
        post_openings.push(open(&params, state, &cl, &mut t).map_err(|err| PortError::Veil(VeilError::Opening { table: nv + j, err }))?);
    }

    let outputs = outs.iter().zip(&binding.outputs).map(|(v, b)| (*b == PortBind::Public).then_some(*v)).collect();
    let link_values = links.iter().map(|l| l.1).collect();
    let mut carried = carries.into_iter().zip(links);
    let post_pages = veiled
        .iter()
        .zip(post_images)
        .map(|(v, image)| match v.then(|| carried.next()).flatten() {
            Some(((words, table, commitment, state), link)) => {
                StepPage::Veiled(VeiledPage { words, table, state, public: CarriedCommitment { commitment, pending: vec![link] } })
            }
            None => StepPage::Public(image),
        })
        .collect();
    let receipt = VeiledStepReceipt {
        program: digest,
        outputs,
        post: post_commitments,
        carry: carry_commitments,
        link_values,
        proof,
        pre_openings,
        post_openings,
    };
    Ok((post_pages, receipt))
}

/// Accept iff `receipt` proves a step of `program` for `context` from the veiled pages behind
/// `veiled` (`Some` per veiled page, `None` per public page) and the public words `read` gives
/// for the ported cells of public pages. Returns the public outputs (to be placed with
/// [`UmemProgram::post_cell`]) and, per veiled page, the carried commitment of its post-page.
pub fn verify_umem_step_veiled(
    program: &UmemProgram,
    veiled: &[Option<&CarriedCommitment>],
    read: impl Fn(Cell) -> Option<u64>,
    receipt: &VeiledStepReceipt,
    context: &[u8],
) -> Result<(Vec<Option<Val>>, Vec<Option<CarriedCommitment>>), PortError> {
    let digest = program.digest();
    if receipt.program != digest {
        return Err(PortError::Statement("the receipt names another program"));
    }
    if veiled.len() != program.ports.pages.len() {
        return Err(PortError::PageShape { page: veiled.len() as u32 });
    }
    let pre: Vec<(&CarriedCommitment, usize)> =
        veiled.iter().zip(&program.ports.pages).filter_map(|(c, decl)| c.map(|c| (c, decl.words()))).collect();
    let nv = pre.len();
    if receipt.post.len() != nv
        || receipt.carry.len() != nv
        || receipt.link_values.len() != nv
        || receipt.pre_openings.len() != nv
        || receipt.post_openings.len() != nv
        || pre.iter().any(|(c, words)| c.pending.iter().any(|(point, _)| point.len() != hiding_vars(*words)))
    {
        return Err(PortError::Statement("one commitment pair, link and opening pair per veiled page"));
    }
    let is_veiled: Vec<bool> = veiled.iter().map(Option::is_some).collect();
    let binding = step_binding(program, &is_veiled);
    let mut public_inputs = Vec::with_capacity(binding.inputs.len());
    for (port, bind) in program.ports.inputs.iter().zip(&binding.inputs) {
        public_inputs.push(match bind {
            PortBind::Public => Some(Val::W(read(port.cell()).ok_or(PortError::Statement("a public page does not show a ported cell"))?)),
            PortBind::Cell { .. } => None,
        });
    }
    let pre_public: Vec<&CarriedCommitment> = pre.iter().map(|p| p.0).collect();
    let mut t = step_transcript(&digest, context, &pre_public, &receipt.post, &receipt.carry);
    let commitments: Vec<Commitment> = pre.iter().map(|p| p.0.commitment).chain(receipt.post.iter().copied()).collect();
    let claims =
        verify_region_veiled_zk(&program.kernel.circuit, &binding, &public_inputs, &receipt.outputs, &commitments, &receipt.proof, &mut t)
            .map_err(PortError::Veil)?;
    let mut links = Vec::with_capacity(nv);
    for (j, (_, words)) in pre.iter().enumerate() {
        let z = link_point(j, *words, &mut t);
        t.absorb_ext(b"umem-veil/link-value", &[receipt.link_values[j]]);
        links.push((z, receipt.link_values[j]));
    }
    for (j, (c, words)) in pre.iter().enumerate() {
        let mut cl = c.pending.clone();
        cl.extend(claims[j].iter().cloned());
        verify(&veiled_page_params(*words), &c.commitment, &cl, &receipt.pre_openings[j], &mut t)
            .map_err(|err| PortError::Veil(VeilError::Opening { table: j, err }))?;
    }
    for (j, (_, words)) in pre.iter().enumerate() {
        let mut cl = claims[nv + j].clone();
        cl.push(links[j].clone());
        verify(&veiled_page_params(*words), &receipt.post[j], &cl, &receipt.post_openings[j], &mut t)
            .map_err(|err| PortError::Veil(VeilError::Opening { table: nv + j, err }))?;
    }
    let mut carried = receipt.carry.iter().zip(links);
    let post = is_veiled
        .iter()
        .map(|v| v.then(|| carried.next()).flatten().map(|(c, link)| CarriedCommitment { commitment: *c, pending: vec![link] }))
        .collect();
    Ok((receipt.outputs.clone(), post))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel_receipt::pinned;
    use crate::open_hypergraph::{Op, OpenHypergraph};
    use crate::umem_ports::group_delta;

    const ARGS: [u64; 18] = [7, 3, 5, 77, 210, 220, 17, 29, 31, 41, 2, 3, 11, 13, 19, 23, 128, 64];
    const OUT: [u64; 4] = [1, 1, 0, 15];

    fn program() -> UmemProgram {
        UmemProgram::new(pinned::catena_group_delta().unwrap(), group_delta::ports()).unwrap()
    }

    fn seal_all(images: &[Vec<u64>], rng: &mut XofRng) -> Vec<StepPage> {
        images.iter().map(|w| StepPage::Veiled(VeiledPage::seal(w.clone(), rng).unwrap())).collect()
    }

    /// Every page veiled but the inbox, which its writer refills between steps.
    fn seal_but_inbox(images: &[Vec<u64>], rng: &mut XofRng) -> Vec<StepPage> {
        let inbox = group_delta::INBOX as usize;
        let seal = |(i, w): (usize, &Vec<u64>)| if i == inbox { StepPage::Public(w.clone()) } else { StepPage::Veiled(VeiledPage::seal(w.clone(), rng).unwrap()) };
        images.iter().enumerate().map(seal).collect()
    }

    /// `pages` with the inbox refilled, and their images.
    fn refill(mut pages: Vec<StepPage>) -> (Vec<StepPage>, Vec<Vec<u64>>) {
        pages[group_delta::INBOX as usize] = StepPage::Public(vec![ARGS[4], ARGS[5]]);
        let images = pages.iter().map(|p| p.words().to_vec()).collect();
        (pages, images)
    }

    fn publics(pages: &[StepPage]) -> Vec<Option<CarriedCommitment>> {
        pages
            .iter()
            .map(|p| match p {
                StepPage::Veiled(v) => Some(v.public().clone()),
                StepPage::Public(_) => None,
            })
            .collect()
    }

    fn check(
        prog: &UmemProgram,
        pre: &[Option<CarriedCommitment>],
        images: &[Vec<u64>],
        receipt: &VeiledStepReceipt,
        context: &[u8],
    ) -> Result<(Vec<Option<Val>>, Vec<Option<CarriedCommitment>>), PortError> {
        let veiled: Vec<Option<&CarriedCommitment>> = pre.iter().map(Option::as_ref).collect();
        let read = |c: Cell| pre[c.page as usize].is_none().then(|| images[c.page as usize][c.cell as usize]);
        verify_umem_step_veiled(prog, &veiled, read, receipt, context)
    }

    /// The lowering of one lookup holds exactly on the table's graph: every address of a
    /// one-vector table (8 entries) and of a two-digit table (64 entries), and no wrong value.
    #[test]
    fn veiled_zk_lowering_of_a_lookup_is_the_lookup() {
        for len in [8usize, 64] {
            let table: Vec<Fp> = (0..len).map(|i| Fp::new((i * i + 7) as u64)).collect();
            let hg = OpenHypergraph::singleton(Op::Lookup { len: len as u32, at: 0 }, &table);
            let spec = VeilSpec { exposed: vec![VeilRef::Input(0), VeilRef::Output(0)], ..VeilSpec::default() };
            let low = hg.lower_for_veil(&spec).unwrap();
            assert!(low.hg.ops().iter().all(Op::is_quadratic));
            assert_eq!(low.witness_len(), 2 + if len == 64 { 16 } else { 8 });
            for a in 0..len {
                let wires = hg.eval_wires(&[Fp::new(a as u64)]).unwrap();
                let mut inputs = low.inputs(&hg, &[], &wires).unwrap();
                let outs = low.hg.eval(&inputs).unwrap();
                assert_eq!(outs[..2], [Fp::new(a as u64), table[a]]);
                assert_eq!(outs[2..], low.expected_tail[..]);
                // Another value, another address, a selector that is not one-hot.
                for cell in [0, 1, 2] {
                    inputs[cell] += Fp::ONE;
                    let outs = low.hg.eval(&inputs).unwrap();
                    assert_ne!(outs[2..], low.expected_tail[..], "len {len} address {a} cell {cell}");
                    inputs[cell] -= Fp::ONE;
                }
            }
            let wires = vec![Fp::new(len as u64), Fp::ZERO];
            assert!(low.inputs(&hg, &[], &wires).is_err());
        }
    }

    /// Two steps of the pinned kernel with every page veiled: the receipts name no word, the
    /// second step discharges the pending claims of the first, and the holder's post-pages are
    /// the open-page semantics.
    #[test]
    fn veiled_zk_steps_chain_without_showing_a_word() {
        let prog = program();
        let mut rng = XofRng::from_seed([21; 32]);
        let images = group_delta::pages(&ARGS);
        let pages = seal_all(&images, &mut rng);
        let pre = publics(&pages);
        let (post_pages, receipt) = prove_umem_step_veiled(&prog, pages, b"frame 1", &mut rng).unwrap();
        assert!(receipt.outputs.iter().all(Option::is_none));
        let (outs, post) = check(&prog, &pre, &images, &receipt, b"frame 1").unwrap();
        assert!(outs.iter().all(Option::is_none));
        assert_eq!(post, publics(&post_pages));
        let expected = prog.apply(&images, &OUT.map(Val::W)).unwrap();
        assert!(post_pages.iter().zip(&expected).all(|(p, e)| p.words() == &e[..]));
        assert!(post.iter().all(|c| c.as_ref().unwrap().pending.len() == 1));

        // Another context, another program digest, the pre-pages of another sealing.
        assert!(matches!(check(&prog, &pre, &images, &receipt, b"frame 2"), Err(PortError::Veil(_))));
        let other = publics(&seal_all(&images, &mut rng));
        assert!(matches!(check(&prog, &other, &images, &receipt, b"frame 1"), Err(PortError::Veil(_))));
        // A swapped carried commitment, a bent link value.
        let mut swapped = receipt.clone();
        swapped.carry.swap(0, 1);
        assert!(matches!(check(&prog, &pre, &images, &swapped, b"frame 1"), Err(PortError::Veil(_))));
        let mut bent = receipt.clone();
        bent.link_values[2].0[0] += Fp::ONE;
        assert!(matches!(check(&prog, &pre, &images, &bent, b"frame 1"), Err(PortError::Veil(_))));

    }

    /// The next step starts from the carried pages and discharges their pending claims. The
    /// inbox is a public page here: its writer refills it between the steps.
    #[test]
    fn veiled_zk_next_step_opens_the_carried_pages() {
        let prog = program();
        let mut rng = XofRng::from_seed([22; 32]);
        let images = group_delta::pages(&ARGS);
        let pages = seal_but_inbox(&images, &mut rng);
        let pre = publics(&pages);
        let (post_pages, receipt) = prove_umem_step_veiled(&prog, pages, b"frame 1", &mut rng).unwrap();
        let (_, post) = check(&prog, &pre, &images, &receipt, b"frame 1").unwrap();
        assert_eq!(post_pages[group_delta::INBOX as usize].words(), &[0, 0]);

        let (pages2, images2) = refill(post_pages);
        let (post_pages2, receipt2) = prove_umem_step_veiled(&prog, pages2, b"frame 2", &mut rng).unwrap();
        let (_, post2) = check(&prog, &post, &images2, &receipt2, b"frame 2").unwrap();
        assert_eq!(post2, publics(&post_pages2));
        // The first receipt does not verify from the carried pages, the second not from the
        // first pre-pages, and a pending claim can be neither dropped nor bent.
        assert!(check(&prog, &post, &images2, &receipt, b"frame 1").is_err());
        assert!(check(&prog, &pre, &images2, &receipt2, b"frame 2").is_err());
        let mut dropped = post.clone();
        dropped[0].as_mut().unwrap().pending.clear();
        assert!(matches!(check(&prog, &dropped, &images2, &receipt2, b"frame 2"), Err(PortError::Veil(_))));
        let mut bent = post.clone();
        bent[0].as_mut().unwrap().pending[0].1.0[0] += Fp::ONE;
        assert!(matches!(check(&prog, &bent, &images2, &receipt2, b"frame 2"), Err(PortError::Veil(_))));
    }

    /// Cheating provers. A post-page whose written cell is not the region's output, one whose
    /// unported cell changed, and one whose consumed cell was kept: each receipt is refused. A
    /// carried commitment of other words than the post-page verifies as a step (its claim is
    /// pending) and no step verifies from it.
    #[test]
    fn veiled_zk_refuses_a_wrong_result_and_a_broken_frame() {
        let prog = program();
        let images = group_delta::pages(&ARGS);
        let (state, sensory, inbox) = (group_delta::STATE as usize, group_delta::SENSORY as usize, group_delta::INBOX as usize);
        let forgeries: [(usize, usize, &str); 3] = [(state, 3, "a wrong output"), (sensory, 6, "an unported cell"), (inbox, 0, "a kept token")];
        for (seed, (page, cell, what)) in forgeries.into_iter().enumerate() {
            let mut rng = XofRng::from_seed([30 + seed as u8; 32]);
            let pages = seal_all(&images, &mut rng);
            let pre = publics(&pages);
            let bend = |j: usize, words: &mut Vec<u64>| {
                if j == page {
                    words[cell] += 1;
                }
            };
            let (_, receipt) = prove_step(&prog, pages, b"frame", &Forgery { post: Some(&bend), carry: None }, &mut rng).unwrap();
            assert!(matches!(check(&prog, &pre, &images, &receipt, b"frame"), Err(PortError::Veil(VeilError::Proof(_)))), "{what}");
        }

        // The carried commitment of the sensory page holds another word in a cell no port names.
        let mut rng = XofRng::from_seed([40; 32]);
        let pages = seal_but_inbox(&images, &mut rng);
        let pre = publics(&pages);
        let bend = |j: usize, words: &mut Vec<u64>| {
            if j == sensory {
                words[6] += 1;
            }
        };
        let (post_pages, receipt) = prove_step(&prog, pages, b"frame", &Forgery { post: None, carry: Some(&bend) }, &mut rng).unwrap();
        let (_, post) = check(&prog, &pre, &images, &receipt, b"frame").unwrap();
        let (post_pages, images2) = refill(post_pages);
        // The prover cannot open the carried commitment at its pending claim, or its opening is refused.
        match prove_umem_step_veiled(&prog, post_pages, b"next", &mut rng) {
            Ok((_, next)) => assert!(matches!(check(&prog, &post, &images2, &next, b"next"), Err(PortError::Veil(VeilError::Opening { .. })))),
            Err(e) => assert!(matches!(e, PortError::Veil(VeilError::Opening { .. })), "{e:?}"),
        }
    }

    /// A page mix: the weight ROM public, the rest veiled. The public words are the verifier's,
    /// and another weight word is refused.
    #[test]
    fn veiled_zk_step_with_a_public_page() {
        let prog = program();
        let mut rng = XofRng::from_seed([50; 32]);
        let images = group_delta::pages(&ARGS);
        let weights = group_delta::WEIGHTS as usize;
        let pages: Vec<StepPage> = images
            .iter()
            .enumerate()
            .map(|(i, w)| if i == weights { StepPage::Public(w.clone()) } else { StepPage::Veiled(VeiledPage::seal(w.clone(), &mut rng).unwrap()) })
            .collect();
        let pre = publics(&pages);
        let (_, receipt) = prove_umem_step_veiled(&prog, pages, b"frame", &mut rng).unwrap();
        check(&prog, &pre, &images, &receipt, b"frame").unwrap();
        let mut other = images.clone();
        other[weights][0] += 1;
        assert!(matches!(check(&prog, &pre, &other, &receipt, b"frame"), Err(PortError::Veil(VeilError::Proof(_)))));
    }

    /// Two secret state words `w != w'`: both steps verify, the receipts have the same shape and
    /// no public value, and every prover message differs between two proofs of the same words
    /// under fresh randomness as much as between the two words.
    #[test]
    fn veiled_zk_transcripts_are_randomized_and_shaped_alike() {
        let prog = program();
        let mut args2 = ARGS;
        args2[10] = 1;
        let run = |args: &[u64; 18], seed: u8| {
            let mut rng = XofRng::from_seed([seed; 32]);
            let images = group_delta::pages(args);
            let pages = seal_all(&images, &mut rng);
            let pre = publics(&pages);
            let (_, receipt) = prove_umem_step_veiled(&prog, pages, b"frame", &mut rng).unwrap();
            check(&prog, &pre, &images, &receipt, b"frame").unwrap();
            receipt
        };
        let (a, a2, b) = (run(&ARGS, 60), run(&ARGS, 61), run(&args2, 62));
        let messages = |r: &VeiledStepReceipt| -> Vec<Ext5> {
            let mut m = Vec::new();
            for l in &r.proof.adjoint.levels {
                m.extend([l.h, l.a, l.b]);
                m.extend(l.sumcheck.rounds.iter().flatten().copied());
                m.extend(l.sumcheck.mask_evals.iter().copied());
            }
            m.extend(r.proof.adjoint.inputs.rounds.iter().flatten().copied());
            m.extend(r.proof.adjoint.inputs.mask_evals.iter().copied());
            m.extend(r.proof.adjoint.table_values.iter().copied());
            m.extend(r.link_values.iter().copied());
            m
        };
        let (ma, ma2, mb) = (messages(&a), messages(&a2), messages(&b));
        assert!(ma.len() > 100 && ma.len() == ma2.len() && ma.len() == mb.len());
        // Same words, fresh randomness: no message repeats. Other words: none either.
        assert!(ma.iter().zip(&ma2).all(|(x, y)| x != y));
        assert!(ma.iter().zip(&mb).all(|(x, y)| x != y));
        assert_ne!(a.post, a2.post);
        assert_eq!(a.proof.adjoint.size_bytes(), b.proof.adjoint.size_bytes());
        // No message is a base-field constant (a word in the clear would be one).
        let in_base = |x: &Ext5| x.0[1..].iter().all(|c| *c == Fp::ZERO);
        assert!(!ma.iter().chain(&mb).any(in_base));
    }
}
