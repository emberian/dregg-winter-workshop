// SPDX-License-Identifier: AGPL-3.0-or-later
//! A child ledger that runs Solana programs and settles in a step ledger without saying what it did, nor how much
//! (Lean `PanZk.Zkvm.PrivateL3Svm`, `PanZk.Zkvm.PrivateTier`).
//!
//! The child is a step ledger ([`super::step`]) of Solana accounts, each with its owner, lamports and data, and of its users' accounts, under one-time
//! keys that the ledger's program checks. A transaction runs deployed sBPF bytecode, whose programs invoke each other and sign for the addresses that
//! their seeds derive ([`world`]). What it leaves to be checked is a claim of the accounts it wrote, whose statement a [`super::evidence::StepProof`]
//! would have to show. Here the parent gets the claims' digest, and in place of the claims' proofs:
//!
//! * a hiding proof of each run, of which it sees a root under a salt ([`Hidden`]);
//! * a hiding proof of a run of the *private runtime* ([`private_runtime`]), a program that is given the messages, the accounts and what each run touched and
//!   asked, checks that the runtime of Solana makes the claims' transactions of those runs, and publishes one digest: of the instance, the claims and the runs' roots;
//! * a hiding proof of what the runtime's host answered it (`sbpf_zk_exec::host`).
//!
//! **What a parent, and whoever reads it, sees** ([`PrivateLeg`]): the child's root before and after, what it took in and paid, digests, and a [`Tier`]. A tier
//! fixes how many actions and runs a batch has and how many instructions, words of memory and hashes each proof is of. A batch is padded to its tier: with ticks, with
//! runs of a program that does nothing, and in each proof with lanes that do nothing; and every statement is the same function of the tier and of the digests
//! ([`Hidden::statement`]). No account of the child, no program, instruction or amount inside, and of no run how long it was, what it invoked or how much memory it touched.
//!
//! **Its users leave by its operator's goodwill alone.** The proofs keep the operator from taking what is theirs and from making more. But nobody else has the child's state, so nobody else can make the
//! batch that takes a user up, and out of a frozen vault nobody else can give the user the opening of its account. A user keeps the last opening that the operator gave it, and that one is
//! good for the state it was made of.

pub mod tier;
pub mod world;

use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_solana_wire::ledger_run::Crossing;

pub use tier::Tier;

use super::evidence::{StepChain, World};
use super::fission::Book;
use super::shielded_amm::{Buy, Opening, bytes};
use super::step::{Batch, HiddenBatch, Ledger, Root, narrow, short, wide};
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::sbpf_zk_exec::cpi::Program;
use crate::sbpf_zk_exec::host::{self, chain, pinned_sbpf_host_program};
use crate::sbpf_zk_exec::{
    SBPF_MM_INPUT_START, SBPF_MM_STACK_START, SbpfLayout, SbpfShardInput, SbpfSysCfg, compute_sbpf_init_regs_digest, execute_padded_run,
    pinned_sbpf_zk_exec_sparse_program, recorded_calls,
};
use crate::sem_vm::{CondSClkEnvelope, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmProgram, SemVmStatement, SemVmZkProof};
use world::{Performed, RunOf};

const ZERO: Root = [0; 4];

/// The private runtime, as `cargo build-sbf` makes it of `private-runtime-sbf`.
const RUNTIME: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/private_defi/private_runtime.so");
/// The runtime's heap, which is its own and not a ledger program's.
const RUNTIME_HEAP: u64 = 1 << 20;

fn runtime() -> &'static Program {
    static P: OnceLock<Program> = OnceLock::new();
    P.get_or_init(|| Program::from_elf(RUNTIME).expect("the runtime is a program of the third version"))
}

/// The input of a run of the runtime on `transcript`, in a tier.
fn runtime_input(transcript: &[u64], tier: &Tier) -> Result<SbpfShardInput, String> {
    if 8 * (transcript.len() as u64 + 1) > tier.transcript {
        return Err(format!("a transcript of {} bytes in a tier of {}", 8 * transcript.len(), tier.transcript));
    }
    let p = runtime();
    let words = std::iter::once(transcript.len() as u64).chain(transcript.iter().copied());
    Ok(SbpfShardInput {
        shard_index: 0,
        version: p.version(),
        code_slots: p.code().to_vec(),
        entry_pc: p.entry(),
        rodata: p.rodata().to_vec(),
        initial_regs: runtime_registers(),
        initial_ram: words.enumerate().map(|(i, w)| (SBPF_MM_INPUT_START + 8 * i as u64, w)).collect(),
        layout: runtime_layout(tier),
        sys: SbpfSysCfg { hosted: true, ..Default::default() },
        fuel_budget: (1 << 31) - 1,
    })
}

fn runtime_registers() -> [u64; 10] {
    let mut r = [0; 10];
    (r[0], r[9]) = (SBPF_MM_INPUT_START, SBPF_MM_STACK_START + crate::sbpf_zk_exec::SBPF_FRAME_SIZE);
    r
}

fn runtime_layout(tier: &Tier) -> SbpfLayout {
    SbpfLayout { heap_len: RUNTIME_HEAP, ..SbpfLayout::for_version(runtime().version(), tier.transcript) }
}

// --- What the parent gets ---

/// A proof of which its receiver knows a digest and the size that it is padded to.
#[derive(Clone, Debug)]
pub struct Hidden {
    pub root: Root,
    pub proof: SemVmZkProof,
}

impl Hidden {
    /// What the proof states: a function of `room` and the root.
    pub fn statement(book: &SemVmProgram, room: &CondSClkEnvelope, root: Root) -> SemVmStatement {
        SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: room.resolved_fuel_bucket(book).fuel_envelope,
            pre_root: ZERO,
            ret0: tier::last_cell(room),
            fuel_out: 0,
            outcome: SemOutcome::Ok,
            settled_root: root,
            args: vec![],
            outs: vec![],
        }
    }

    fn prove(book: &SemVmProgram, exec: &SemExecution, room: &CondSClkEnvelope, profile: BinZkProfile, seed: [u8; 32]) -> Result<Self, String> {
        let policy = SemHidingPolicy::oblivious(profile, Destination::Offchain, room);
        let proof = book.prove(exec, &SemProveOptions::new(policy, seed)).map_err(|e| format!("{e:?}"))?;
        Ok(Hidden { root: exec.statement.settled_root, proof })
    }

    fn verify(&self, book: &'static SemVmProgram, room: &'static CondSClkEnvelope, profile: BinZkProfile) -> Result<(), String> {
        crate::checked::vm(book, &Self::statement(book, room, self.root), &self.proof, profile, Some(room)).map_err(|e| format!("{e:?}"))
    }
}

/// What the runtime publishes of claims with the digest `claims` that runs with these roots answer.
fn answered(inst: &Root, claims: &Root, runs: impl Iterator<Item = Root>) -> Root {
    chain(&ZERO, &[*inst, *claims].into_iter().chain(runs).collect::<Vec<_>>())
}

/// Where lamports go that a child pays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pays {
    /// To the ledger's public pool, for tokens in a shielded note.
    Order(Buy),
    /// To an address above the parent, by an exit of the parent's transaction.
    Above { to: Root, lamports: u64 },
}

impl Pays {
    /// The child's exit: its recipient and amount.
    pub fn exit(&self) -> Option<Crossing> {
        Some(match self {
            Pays::Order(b) => Crossing::value(b.digest(), b.spends()?),
            Pays::Above { to, lamports } => Crossing::value(*to, *lamports),
        })
    }
}

/// The leg of a private child's account.
#[derive(Clone, Debug)]
pub struct PrivateLeg {
    /// The child's [`StepChain::code`].
    pub chain: Digest,
    /// Its place in [`tier::TIERS`].
    pub tier: u8,
    pub batch: HiddenBatch,
    /// As many as the tier has, of programs of the child and of [`tier::nothing`].
    pub runs: Vec<Hidden>,
    pub runtime: Hidden,
    pub host: Hidden,
    pub deposits: Vec<Crossing>,
    pub pays: Vec<Pays>,
    /// The parent's transaction, opened with the salt [`settle_salt`].
    pub nonce: u64,
    pub opening: Opening,
}

/// The key of a private child's account: the child's code, the runtime and the two books that its claims are checked by.
pub fn vk_digest(chain: &Digest) -> Digest {
    let le = |d: Root| d.map(u64::to_le_bytes).as_flattened().to_vec();
    let books = [pinned_sbpf_zk_exec_sparse_program(), pinned_sbpf_host_program()].map(|b| b.expect("the pinned books load").book_digest());
    let image = runtime().sparse_image().digest(&runtime_layout(&tier::TIERS[0]));
    digest50(b"solana-squared.vk.private-step/v1", &[chain, &le(image), books[0], books[1]])
}

/// The salt of the parent's transaction: whoever signs it signs the entries the child takes in, each whole.
pub fn settle_salt(deposits: &[Crossing], nonce: u64) -> Root {
    let d: Vec<u8> = deposits.iter().flat_map(Crossing::to_bytes).collect();
    short(&digest50(b"solana-squared.private-settle/v1", &[&d, &nonce.to_le_bytes()]))
}

impl PrivateLeg {
    /// Check the leg that `st` states of an account under [`vk_digest`] of `child`, but for its orders, which `book` settles.
    pub(super) fn verify(&self, child: &StepChain, st: &LegStatement, book: &Book) -> Result<(), String> {
        if !self.opening.opens(&st.tx, &settle_salt(&self.deposits, self.nonce)) {
            return Err("deposits the transaction does not name".into());
        }
        let exits = self.pays.iter().map(Pays::exit).collect::<Option<Vec<_>>>().ok_or("an amount")?;
        let above = self.pays.iter().filter_map(|p| if let Pays::Above { to, lamports } = p { Some(Crossing::value(*to, *lamports)) } else { None });
        if !above.eq(self.opening.exits.iter().copied()) {
            return Err("the transaction does not pay the child's exits".into());
        }
        let sum = |l: &[Crossing]| l.iter().map(|x| x.n as i128).sum::<i128>();
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0)
            || st.deltas.iter().filter(|d| d.asset == NATIVE).map(|d| d.delta as i128).sum::<i128>() != sum(&self.deposits) - sum(&exits)
        {
            return Err("the leg does not move what the child's vault gained".into());
        }
        let root = |d: &Digest| narrow(d).ok_or("a digest of more than 32 bytes");
        if wide(&self.batch.post) != st.after {
            return Err("the child's state after".into());
        }
        let tier = tier::TIERS.get(self.tier as usize).ok_or("a tier there is not")?;
        let (inst, profile) = (child.instance(), child.profile);
        self.batch.verify_in(&tier.batch, tier.actions, &inst, &root(&st.before)?, &self.deposits, &exits, profile).map_err(|e| format!("the child's batch: {e:?}"))?;
        if self.runs.len() != tier.runs {
            return Err("not as many runs as the tier has".into());
        }
        let sparse = pinned_sbpf_zk_exec_sparse_program().map_err(|e| format!("{e:?}"))?;
        for r in &self.runs {
            r.verify(sparse, &tier.run, profile).map_err(|e| format!("a run: {e}"))?;
        }
        self.runtime.verify(sparse, &tier.runtime, profile).map_err(|e| format!("the runtime: {e}"))?;
        // The run was the runtime's, and published the batch's claims and these runs.
        let says = answered(&inst, &self.batch.claims, self.runs.iter().map(|r| r.root));
        if self.host.root != host_root(tier, &self.runtime.root, &says) {
            return Err("a claim of the child's batch that its runs do not answer".into());
        }
        let hosts = pinned_sbpf_host_program().map_err(|e| format!("{e:?}"))?;
        self.host.verify(hosts, &tier.host, profile).map_err(|e| format!("the runtime's host: {e}"))?;
        for (p, Crossing { to, n, .. }) in self.pays.iter().zip(&exits) {
            if let Pays::Order(_) = p {
                book.owes(st.tx, *to, *n);
            }
        }
        Ok(())
    }

    /// Bytes of proofs: the batch's, the runs', the runtime's and its host's.
    pub fn proof_bytes(&self) -> [usize; 4] {
        let runs = self.runs.iter().map(|r| r.proof.byte_len()).sum();
        [self.batch.proof.byte_len(), runs, self.runtime.proof.byte_len(), self.host.proof.byte_len()]
    }

    /// Every word of the leg that is not a proof's.
    pub fn public_words(&self) -> Vec<u64> {
        let mut w = [self.batch.post, self.batch.claims].concat();
        w.extend([self.tier as u64, self.nonce]);
        for r in self.runs.iter().chain([&self.runtime, &self.host]) {
            w.extend(r.root);
        }
        for x in self.deposits.iter().copied().chain(self.pays.iter().filter_map(Pays::exit)) {
            w.extend(x.to);
            w.extend([x.n, x.kind]);
            w.extend(x.data);
        }
        w
    }
}

/// The root of the host's proof for a run of the runtime in `tier` with this root, that published `says`.
fn host_root(tier: &Tier, run: &Root, says: &Root) -> Root {
    let layout = runtime_layout(tier);
    let image = runtime().sparse_image().digest(&layout);
    host::root(&image, &compute_sbpf_init_regs_digest(&runtime_registers(), &layout, 1), run, says)
}

// --- The child's operator ---

/// A seed of the proof `what` with the number `i`, and of the salt in its root. No two have one, or two equal runs would show as such.
fn seed_of(seed: &[u8; 32], what: &[u8], i: usize) -> [u8; 32] {
    bytes(&short(&digest50(b"solana-squared.private-run/v1", &[seed, what, &(i as u64).to_le_bytes()])))
}

fn salt_of(seed: &[u8; 32]) -> Root {
    let mut rng = XofRng::bound(*seed, b"solana-squared/private-salt/v1", &[], &[]);
    std::array::from_fn(|_| rng.next_u64())
}

/// What the operator executes before it proves: the runs, padded to the tier, and the runtime's run on them with its host.
pub struct Executed {
    pub runs: Vec<SemExecution>,
    pub runtime: SemExecution,
    pub host: SemExecution,
    /// The words of the runtime's transcript, and the instructions it took.
    pub transcript: usize,
    pub instructions: usize,
}

/// Execute the runs of `performed` and the runtime over them, for the claims of a batch of `inst` in the slot `slot`.
pub fn execute(tier: &Tier, inst: &Root, slot: u64, performed: &[Performed], seed: &[u8; 32]) -> Result<Executed, String> {
    let of: Vec<&RunOf> = performed.iter().flat_map(|p| &p.runs).collect();
    if of.len() > tier.runs {
        return Err(format!("{} runs in a tier of {}", of.len(), tier.runs));
    }
    let nothing = tier::nothing();
    let (mut runs, mut ios) = (Vec::new(), Vec::new());
    for i in 0..tier.runs {
        let salt = salt_of(&seed_of(seed, b"run", i));
        let (input, program) = of.get(i).map_or_else(|| (&nothing.0, &nothing.1), |r| (&r.input, &r.program));
        let (_, io, exec) = execute_padded_run(input, program.sparse_image(), &tier.run, salt).map_err(|e| format!("run {i}: {e:?}"))?;
        runs.push(exec);
        ios.push(io);
    }
    let transcript = world::transcript(inst, slot, performed, &ios);
    let mut input = runtime_input(&transcript, tier)?;
    // The program itself, before its bytecode: it says why it refuses.
    let native = private_runtime::run(&world::Native, &transcript).map_err(|e| format!("the runtime refuses: {e:?}"))?;
    let trace = crate::sbpf_zk_exec::trace_run(&input).map_err(|e| format!("the runtime's run: {e:?}"))?;
    if trace.exit_code != 0 {
        return Err(format!("the runtime ends with {}", trace.exit_code));
    }
    input.sys.calls = recorded_calls(&trace);
    let salt = salt_of(&seed_of(seed, b"runtime", 0));
    let (_, io, runtime) =
        execute_padded_run(&input, self::runtime().sparse_image(), &tier.runtime, salt).map_err(|e| format!("the runtime: {e:?}"))?;
    if host::published(&input.sys.calls) != Some(native) {
        return Err("the runtime's bytecode published something else".into());
    }
    let host = host::execute(&io, &input.sys.calls, &tier.host).map_err(|e| format!("the runtime's host: {e:?}"))?;
    Ok(Executed { runs, runtime, host, transcript: transcript.len(), instructions: trace.pcs.len() })
}

/// Close a batch of the private child `of` in the tier `tier`: the parts of its leg, and the ledger after it. `performed` are the transactions that its claims
/// are of, in their order and in the slot `slot`, before which the batch may not end. The leg's `pays` are the batch's exits, whose recipients the child's users signed.
#[allow(clippy::too_many_arguments)]
pub fn prove(
    of: &StepChain, tier: u8, mut batch: Batch, slot: u64, performed: &[Performed], deposits: Vec<Crossing>, pays: Vec<Pays>, nonce: u64, opening: Opening,
    seed: [u8; 32],
) -> Result<(PrivateLeg, Ledger), String> {
    let (inst, code) = (of.instance(), of.code(&World::default()).ok_or("a private child of public Solana programs")?);
    let number = tier;
    let tier = tier::TIERS.get(tier as usize).ok_or("a tier there is not")?;
    let sparse = pinned_sbpf_zk_exec_sparse_program().map_err(|e| format!("{e:?}"))?;
    let e = execute(tier, &inst, slot, performed, &seed)?;
    batch.pad(tier.actions).map_err(|e| format!("{e:?}"))?;
    let (b, after) = batch.prove_in(&tier.batch, of.profile, seed_of(&seed, b"batch", 0)).map_err(|e| format!("the child's batch: {e:?}"))?;
    let batch = b.hide(&inst).ok_or("a claim the program does not make")?;
    let mut runs = Vec::new();
    for (i, r) in e.runs.iter().enumerate() {
        runs.push(Hidden::prove(sparse, r, &tier.run, of.profile, seed_of(&seed, b"run", i))?);
    }
    let says = answered(&inst, &batch.claims, runs.iter().map(|r| r.root));
    let runtime = Hidden::prove(sparse, &e.runtime, &tier.runtime, of.profile, seed_of(&seed, b"runtime", 0))?;
    if e.host.statement.settled_root != host_root(tier, &runtime.root, &says) {
        return Err("the transactions are not the ones the batch claims".into());
    }
    let host = Hidden::prove(pinned_sbpf_host_program().map_err(|e| format!("{e:?}"))?, &e.host, &tier.host, of.profile, seed_of(&seed, b"host", 0))?;
    Ok((PrivateLeg { chain: code, tier: number, batch, runs, runtime, host, deposits, pays, nonce, opening }, after))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_digests_of_zeros_are_of_trees_over_zeros() {
        use private_runtime::Host;
        use private_runtime::data::{Data, MAX_DEPTH, PAGE, ZEROS};
        let h = world::Native;
        let page = Data::whole(8 * PAGE as u64, &[0; PAGE]).digest(&h, 0, 0).expect("a page that is shown");
        let levels: Vec<_> = std::iter::successors(Some(page), |d| Some(h.join(d, d))).take(MAX_DEPTH + 1).collect();
        assert_eq!(levels, ZEROS);
    }

    #[test]
    fn no_two_proofs_have_a_seed() {
        let of = [&b"run"[..], b"runtime", b"host", b"batch"];
        let seeds: std::collections::BTreeSet<_> = of.iter().flat_map(|w| (0..200).map(move |i| seed_of(&[7; 32], w, i))).chain([[7; 32]]).collect();
        assert_eq!(seeds.len(), 801);
    }
}
