// SPDX-License-Identifier: AGPL-3.0-or-later
//! A child ledger that runs private sBPF programs and settles in a step ledger without saying what it did
//! (Lean `PanZk.Zkvm.PrivateL3Svm`, `PanZk.Zkvm.PrivateRun`).
//!
//! The child is a step ledger ([`super::step`]). Its users' accounts are under one-time keys its program checks. An account of a
//! *private program* is under the key [`App::vk`] of the program's digest, its commitment is of its data ([`commit`]), and a leg of
//! it is a run of the program on the runtime's own input for one account ([`App::call`]). What such a leg leaves to be checked is a
//! claim, whose statement a [`super::evidence::StepProof`] would have to show. Here the parent gets the claims' digest, and of each a
//! [`HiddenCall`]: a hiding proof of the run, whose statement is one salted digest, and a hiding proof that the next claim is of a leg
//! that this run carries out ([`link_circuit`], Lean `linkCircuit_sound`).
//!
//! **What a parent, and whoever reads it, sees** ([`PrivateLeg`]): the child's root before and after, what it took in and paid, how many
//! actions the batch has and how many runs, the digests, and the size of each run: the steps of the book it took (`fuel_out`), where its
//! result is (`ret0`), and the proofs' lengths. No account of the child, no program, instruction or amount inside. Ticks make batches of one
//! number of actions; nothing here makes runs of one size.
//!
//! **Its users leave by its operator's goodwill alone.** The proofs keep the operator from taking what is theirs and from making more. But nobody else has the child's state, so nobody else can make the
//! batch that takes a user up, and out of a frozen vault nobody else can give the user the opening of its account. A user keeps the last opening that the operator gave it, and that one is
//! good for the state it was made of.

use dsig_solana_wire::ledger_run::Crossing;
use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::drglink::digest48_to_words;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use dsig_solana_wire::ledger_run::owed;

use super::evidence::{StepChain, World};
use super::fission::Book;
use super::shielded_amm::{Buy, Opening, bytes};
use super::step::claims::Claim;
use super::step::{self, Batch, HiddenBatch, Ledger, Moves, Root, chain, h, narrow, short, wide};
use super::tape::Tape;
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::sbpf_zk_exec::cpi::{self, Instr, InstrAccount, Program, Txn};
use crate::sbpf_zk_exec::{
    SBPF_MAX_SEM_FUEL, SBPF_MM_INPUT_START, SbpfLayout, SbpfPublicIo, SbpfVersion, compute_sbpf_init_regs_digest, compute_sbpf_prog_digest,
    pinned_sbpf_zk_exec_program, prove_sbpf_shard_zk,
};
use crate::sem_vm::{SemHidingPolicy, SemOutcome, SemVmStatement, SemVmZkProof};

/// Words of an account's data (Lean `layout 2 1`).
pub const DATA: usize = 8;
/// Words of an instruction after the caller's address.
pub const ARGS: usize = 2;
/// Words of stack and heap a run may touch.
const SCRATCH: usize = 4;
/// Compute units a call may use.
const UNITS: u64 = 200_000;
const ZERO: Root = [0; 4];
/// `"SBPFSTLD"`.
const DOM_SETTLED: u64 = crate::sbpf_zk_exec::DOM_SBPF_SETTLED;
/// Lean `appKey`'s tag.
const APP: u64 = 0x7072_7673_626c_6b;

pub type Data = [u64; DATA];

/// Lean `linkCircuit (layout 2 1)`.
fn link_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../../artifacts/private_defi/private_run_link.slbc")).expect("the link circuit loads")
    })
}

/// The commitment of an account with this data (Lean `commit`).
pub fn commit(data: &Data) -> Root {
    chain(data.as_chunks::<4>().0)
}

/// A private program: sBPF v3 bytecode that takes one account.
#[derive(Clone, Debug)]
pub struct App {
    pub program: Program,
}

/// A run of a private program, with its leg's part of the claim.
#[derive(Clone, Debug)]
pub struct Call {
    pub app: App,
    pub key: Root,
    pub caller: Root,
    pub args: [u64; ARGS],
    pub before: Data,
    pub after: Data,
}

impl App {
    pub fn new(code: Vec<u64>) -> Self {
        App { program: Program::new(SbpfVersion::V3, code, 0, Vec::new()) }
    }

    fn digest(&self) -> Root {
        let p = &self.program;
        compute_sbpf_prog_digest(p.version, &p.code, p.entry, &p.rodata, &SbpfLayout::for_version(p.version, 0))
    }

    /// The key of the program's accounts (Lean `appKey`).
    pub fn vk(&self) -> Root {
        h(self.digest(), [APP, SbpfVersion::V3.as_u64(), ARGS as u64, DATA as u64 / 4 - 1])
    }

    /// The runtime's transaction and instruction: the account at `key` with `data`, writable, and the caller's address before `args`.
    fn instruction(&self, key: &Root, caller: &Root, args: &[u64; ARGS], data: &Data) -> Result<(Txn, Instr), String> {
        let owner = bytes(&self.vk());
        let le = |w: &[u64]| w.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>();
        let account = cpi::Account { lamports: 0, data: le(data), owner, executable: false };
        let program = cpi::Account { lamports: 0, data: vec![], owner: [0; 32], executable: true };
        let mut txn = Txn { keys: vec![bytes(key), owner], accounts: vec![account, program], stack: vec![], trace: 0, resize: 0, came: None };
        let instr = Instr { program: 1, accounts: vec![InstrAccount { index: 0, writable: true, signer: false }], data: le(&[&caller[..], args].concat()) };
        txn.push(&instr).map_err(|e| format!("{e:?}"))?;
        Ok((txn, instr))
    }

    /// Run the program on the account at `key`, called by `caller`. `Err` when it refuses.
    pub fn call(&self, key: Root, caller: Root, args: [u64; ARGS], before: &Data) -> Result<Call, String> {
        let (txn, instr) = self.instruction(&key, &caller, &args, before)?;
        let reserved = cpi::Reserved::runtime();
        let mut none = |_: &Txn, _: &Instr, _: u64| Err(cpi::CpiError::Callee("a private program invokes nobody"));
        let (_, now, _) = cpi::run_program(&self.program, &txn, &instr, UNITS, (&reserved, None), &mut none).map_err(|e| format!("{e:?}"))?;
        let data = &now.accounts[0].data;
        if data.len() != 8 * DATA {
            return Err("a program that changes the size of its account".into());
        }
        let after = std::array::from_fn(|i| u64::from_le_bytes(data[8 * i..8 * i + 8].try_into().expect("8 bytes")));
        Ok(Call { app: self.clone(), key, caller, args, before: *before, after })
    }
}

impl Call {
    /// What the leg moves: what the data says the account has more of.
    pub fn moves(&self) -> Moves {
        let d = |i: usize| self.after[i].wrapping_sub(self.before[i]) as i64;
        Moves { lamports: d(0), asset: self.before[2], amount: d(1) }
    }
}

// --- What the parent gets ---

/// A run of the sBPF book, of which its receiver knows a digest.
#[derive(Clone, Debug)]
pub struct HiddenRun {
    pub root: Root,
    pub fuel_limit: u64,
    pub ret0: u64,
    pub fuel_out: u64,
    pub proof: SemVmZkProof,
}

impl HiddenRun {
    fn verify(&self, profile: BinZkProfile) -> Result<(), String> {
        if self.fuel_limit >= SBPF_MAX_SEM_FUEL {
            return Err("a run's fuel limit".into());
        }
        let st = SemVmStatement {
            entry_region: 0,
            arg0: 0,
            arg1: 0,
            fuel_limit: self.fuel_limit,
            pre_root: ZERO,
            ret0: self.ret0,
            fuel_out: self.fuel_out,
            outcome: SemOutcome::Ok,
            settled_root: self.root,
            args: vec![],
            outs: vec![],
        };
        let book = pinned_sbpf_zk_exec_program().map_err(|e| format!("{e:?}"))?;
        book.verify(&st, &self.proof, &SemHidingPolicy::new(profile, Destination::Offchain)).map_err(|e| format!("a run: {e:?}"))
    }
}

/// A claim of the batch, answered.
#[derive(Clone, Debug)]
pub struct HiddenCall {
    pub run: HiddenRun,
    /// The digest of the batch's claims up to this one.
    pub claims: Root,
    pub link: SlabCircuitProof,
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
    pub batch: HiddenBatch,
    pub calls: Vec<HiddenCall>,
    pub deposits: Vec<Crossing>,
    pub pays: Vec<Pays>,
    /// The parent's transaction, opened with the salt [`settle_salt`].
    pub nonce: u64,
    pub opening: Opening,
}

/// The key of a private child's account.
pub fn vk_digest(chain: &Digest) -> Digest {
    digest50(b"solana-squared.vk.private-step/v1", &[chain, link_circuit().digest50()])
}

/// The salt of the parent's transaction: whoever signs it signs the entries the child takes in, each whole.
pub fn settle_salt(deposits: &[Crossing], nonce: u64) -> Root {
    let d: Vec<u8> = deposits.iter().flat_map(Crossing::to_bytes).collect();
    short(&digest50(b"solana-squared.private-settle/v1", &[&d, &nonce.to_le_bytes()]))
}

fn link_words(inst: &Root, before: &Root, after: &Root, run: &Root) -> Vec<u64> {
    [*inst, *before, *after, *run].concat()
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
        let inst = child.instance();
        self.batch.verify(&inst, &root(&st.before)?, &self.deposits, &exits, child.profile).map_err(|e| format!("the child's batch: {e:?}"))?;
        // The claims, one after another, from none to all of them.
        let mut acc = ZERO;
        for c in &self.calls {
            c.run.verify(child.profile)?;
            let public = link_words(&inst, &acc, &c.claims, &c.run.root);
            verify_slab_circuit(link_circuit(), &public, &self.chain, child.profile, Destination::Offchain, &c.link)
                .map_err(|e| format!("a claim's link: {e:?}"))?;
            acc = c.claims;
        }
        if acc != self.batch.claims {
            return Err("a claim of the child's batch that nothing answers".into());
        }
        for (p, Crossing { to, n, .. }) in self.pays.iter().zip(&exits) {
            if let Pays::Order(_) = p {
                book.owes(st.tx, *to, *n);
            }
        }
        Ok(())
    }

    /// Bytes of proofs: the batch's, the runs' and the links'.
    pub fn proof_bytes(&self) -> [usize; 3] {
        [
            self.batch.proof.byte_len(),
            self.calls.iter().map(|c| c.run.proof.byte_len()).sum(),
            self.calls.iter().map(|c| c.link.byte_len()).sum(),
        ]
    }

    /// Every word of the leg that is not a proof's.
    pub fn public_words(&self) -> Vec<u64> {
        let mut w = [self.batch.post, self.batch.claims].concat();
        w.extend([self.batch.acts, self.batch.ret0, self.batch.fuel_out, self.nonce]);
        for c in &self.calls {
            w.extend([c.run.root, c.claims].concat());
            w.extend([c.run.fuel_limit, c.run.ret0, c.run.fuel_out]);
        }
        for x in self.deposits.iter().copied().chain(self.pays.iter().filter_map(Pays::exit)) {
            w.extend(x.to);
            w.extend([x.n, x.kind]);
            w.extend(x.data);
        }
        w
    }
}

// --- The child's operator ---

/// A word a run touched: its address, and what it has before and after.
type Touched = (u64, u64, u64);

/// The witness of a link, as Lean `linkM` allocates it.
struct Link<'a> {
    call: &'a Call,
    io: &'a SbpfPublicIo,
    slots: &'a [Touched],
    /// The digest of the child transaction's salt and exits.
    head: Root,
    nonce: u64,
    slot: u64,
}

impl Link<'_> {
    /// The addresses of the input's words, in order, with what they have before and after (Lean `Call.input`).
    fn input(&self, vk: &Root) -> Vec<(u64, u64, u64, bool)> {
        let c = self.call;
        let mut l = Vec::new();
        let mut at = SBPF_MM_INPUT_START;
        let mut put = |l: &mut Vec<_>, at: &mut u64, before: &[u64], after: &[u64], fixed: bool| {
            for (b, a) in before.iter().zip(after) {
                l.push((*at, *b, *a, fixed));
                *at += 8;
            }
        };
        let same = |put: &mut dyn FnMut(&mut Vec<_>, &mut u64, &[u64], &[u64], bool), l: &mut Vec<_>, at: &mut u64, w: &[u64], fixed| put(l, at, w, w, fixed);
        same(&mut put, &mut l, &mut at, &[1, 0x100ff], true);
        same(&mut put, &mut l, &mut at, &c.key, false);
        same(&mut put, &mut l, &mut at, vk, false);
        same(&mut put, &mut l, &mut at, &[0, 8 * DATA as u64], true);
        put(&mut l, &mut at, &c.before, &c.after, false);
        at += 10_240;
        same(&mut put, &mut l, &mut at, &[u64::MAX, 8 * (4 + ARGS as u64)], true);
        same(&mut put, &mut l, &mut at, &c.caller, false);
        same(&mut put, &mut l, &mut at, &c.args, false);
        same(&mut put, &mut l, &mut at, vk, false);
        l
    }

    /// The witness after `public`. `Err` for a run the circuit has no place for.
    fn witness(&self, public: &[u64]) -> Result<Vec<u64>, String> {
        let c = self.call;
        let mut t = Tape(public.to_vec());
        let [inst, acc_in]: [Root; 2] = [0, 4].map(|i| public[i..i + 4].try_into().expect("4 words"));
        let compress = |t: &mut Tape, a: Root, b: Root| t.sponge(&[], &[a, b].concat());
        let chained = |t: &mut Tape, l: &[Root]| l.iter().fold(ZERO, |x, y| t.sponge(&[], &[x, *y].concat()));
        t.words([0, 1, 2, SBPF_MM_INPUT_START]);
        let prog = t.words(self.io.prog_digest);
        t.words(c.key);
        t.words(c.caller);
        t.words(self.head);
        t.words([self.nonce, self.slot, self.io.cu_used]);
        let bus: [u64; 6] = t.words(digest48_to_words(&self.io.export_bus_port.commit));
        t.words(c.args);
        t.words(c.before);
        t.words(c.after);
        let shape = t.words([APP, SbpfVersion::V3.as_u64(), ARGS as u64, DATA as u64 / 4 - 1]);
        let vk = compress(&mut t, prog, shape);
        // `changeW`: the change and the carries.
        let mut change = |a: u64, b: u64| {
            let d = b.wrapping_sub(a);
            t.word(d);
            t.carry(a, d);
            d
        };
        let (lam, tok) = (change(c.before[0], c.after[0]), change(c.before[1], c.after[1]));
        // The run's touched words: those under the input first.
        let (mut pre, mut post, mut count) = (ZERO, ZERO, 0u64);
        let mut touch = |t: &mut Tape, addr: u64, before: u64, after: u64, hit: bool| {
            t.word(if hit { u64::MAX } else { 0 });
            let p = t.sponge(&[], &[&pre[..], &[addr, before, count, 1]].concat());
            let q = t.sponge(&[], &[&post[..], &[addr, after, count, 2]].concat());
            pre = t.select(hit, p, pre);
            post = t.select(hit, q, post);
            let [more] = t.select(hit, [1], [0]);
            count = t.add(count, more).expect("a small count");
        };
        let (low, high): (Vec<Touched>, Vec<Touched>) = self.slots.iter().partition(|s| s.0 < SBPF_MM_INPUT_START);
        if low.len() > SCRATCH || low.iter().any(|s| s.1 != 0) {
            return Err("a run that touches more of the stack and heap than a private program may".into());
        }
        for i in 0..SCRATCH {
            let (addr, _, after) = low.get(i).copied().unwrap_or_default();
            t.words([addr, after]);
            t.less(addr, SBPF_MM_INPUT_START);
            touch(&mut t, addr, 0, after, i < low.len());
        }
        let touched: BTreeMap<u64, (u64, u64)> = high.iter().map(|s| (s.0, (s.1, s.2))).collect();
        let mut left = touched.len();
        for (addr, before, after, fixed) in self.input(&vk) {
            let hit = touched.get(&addr);
            if hit.is_some_and(|w| *w != (before, after)) || (hit.is_none() && before != after) {
                return Err(format!("the word at {addr:#x} is not what the call has there"));
            }
            left -= hit.is_some() as usize;
            t.word(addr);
            if fixed {
                t.word(before);
            }
            touch(&mut t, addr, before, after, hit.is_some());
        }
        if left != 0 {
            return Err("a run that touches a word that is not the account's or the instruction's".into());
        }
        let regs = t.words(self.io.init_regs_digest);
        let calls = t.words(self.io.calls_digest);
        let ver = t.word(SbpfVersion::V3.as_u64());
        let (dom, dom_) = (t.word(DOM_SETTLED), t.word(DOM_SETTLED ^ 1));
        let pr = compress(&mut t, prog, regs);
        let ram = compress(&mut t, pre, post);
        let l = compress(&mut t, pr, ram);
        let lo = compress(&mut t, [dom, ver, 0, self.io.cu_used], bus[..4].try_into().expect("4 words"));
        let hi = compress(&mut t, [dom_, bus[4], bus[5], 0], lo);
        let run = compress(&mut t, l, hi);
        compress(&mut t, run, calls);
        let tx = chained(&mut t, &[self.head, c.caller, c.key]);
        let was = chained(&mut t, c.before.as_chunks::<4>().0);
        let now = chained(&mut t, c.after.as_chunks::<4>().0);
        let claim = chained(&mut t, &[tx, c.key, now, [lam, c.before[2], tok, 0], was, vk, inst, [1, self.nonce, self.slot, 0]]);
        compress(&mut t, acc_in, claim);
        Ok(t.0)
    }
}

/// A call as the child's batch has it: with the salt and the exits of its transaction, whose accounts are the caller and the program's, in
/// this order.
#[derive(Clone, Debug)]
pub struct Called {
    pub call: Call,
    pub salt: Root,
    pub exits: Vec<Crossing>,
}

fn prove_call(called: &Called, claim: &Claim, inst: &Root, chain: &Digest, acc: Root, profile: BinZkProfile, seed: [u8; 32]) -> Result<HiddenCall, String> {
    let c = &called.call;
    let Claim::Leg { nonce, slot, .. } = claim else { return Err("a claim that is not a leg's".into()) };
    let (txn, instr) = c.app.instruction(&c.key, &c.caller, &c.args, &c.before)?;
    let (input, _) = c.app.program.start(&txn, &instr, UNITS, None).map_err(|e| format!("{e:?}"))?;
    let (proof, trace, _) = prove_sbpf_shard_zk(&input, profile, seed).map_err(|e| format!("{e:?}"))?;
    let io = &proof.public_io;
    debug_assert_eq!(io.init_regs_digest, compute_sbpf_init_regs_digest(&input.initial_regs, &input.layout, 1));
    let slots: Vec<_> = trace.slots.iter().map(|s| (s.addr, s.pre_val, s.post_val)).collect();
    let st = &proof.statement;
    let run = HiddenRun { root: st.settled_root, fuel_limit: st.fuel_limit, ret0: st.ret0, fuel_out: st.fuel_out, proof: proof.zk_proof };
    let claims = h(acc, claim.digest(inst).ok_or("a claim the program does not make")?);
    let public = link_words(inst, &acc, &claims, &run.root);
    let w = Link { call: c, io: &proof.public_io, slots: &slots, head: h(called.salt, owed(&called.exits)), nonce: *nonce, slot: *slot }.witness(&public)?;
    let mut rng = XofRng::bound(seed, b"solana-squared/private-link/v1", &[chain], &[&w]);
    let link = prove_slab_circuit(link_circuit(), &public, &w, chain, profile, Destination::Offchain, &mut rng).map_err(|e| format!("a claim's link: {e:?}"))?;
    Ok(HiddenCall { run, claims, link })
}

/// The seed of the proofs of call `i`, and of the salt in its run's digest. No two calls have one, or two equal calls would show as such.
fn call_seed(seed: &[u8; 32], i: usize) -> [u8; 32] {
    bytes(&short(&digest50(b"solana-squared.private-call/v1", &[seed, &(i as u64).to_le_bytes()])))
}

/// Close a batch of the private child `of`: the parts of its leg, and the ledger after it. `called` are the calls its claims are of, in
/// order. The leg's `pays` are the batch's exits, whose recipients the child's users signed.
#[allow(clippy::too_many_arguments)]
pub fn prove(
    of: &StepChain, batch: Batch, called: &[Called], deposits: Vec<Crossing>, pays: Vec<Pays>, nonce: u64, opening: Opening, seed: [u8; 32],
) -> Result<(PrivateLeg, Ledger), String> {
    let (inst, chain) = (of.instance(), of.code(&World::default()).ok_or("a private child of Solana programs")?);
    let claims = batch.claims().to_vec();
    if claims.len() != called.len() {
        return Err(format!("{} calls for {} claims", called.len(), claims.len()));
    }
    let mut calls = Vec::new();
    let mut acc = ZERO;
    for (i, (c, claim)) in called.iter().zip(&claims).enumerate() {
        let c = prove_call(c, claim, &inst, &chain, acc, of.profile, call_seed(&seed, i))?;
        acc = c.claims;
        calls.push(c);
    }
    let (b, after) = batch.prove(of.profile, seed).map_err(|e| format!("{e:?}"))?;
    let batch = b.hide(&inst).ok_or("a claim the program does not make")?;
    Ok((PrivateLeg { chain, batch, calls, deposits, pays, nonce, opening }, after))
}

/// An account of the private program `app` with the data `data`, holding what the data says.
pub fn account(app: &App, data: &Data) -> super::Account {
    let mut port = vec![(NATIVE, data[0] as i128)];
    if data[2] != NATIVE {
        port.push((data[2], data[1] as i128));
    }
    super::Account::Vk(super::VkAccount { vk: wide(&app.vk()), floor: None, commitment: wide(&step::chain(data.as_chunks::<4>().0)), port, nonce: 0 })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn no_two_calls_have_a_seed() {
        let seeds: std::collections::BTreeSet<_> = (0..600).map(|i| call_seed(&[7; 32], i)).chain([[7; 32]]).collect();
        assert_eq!(seeds.len(), 601);
    }
}
