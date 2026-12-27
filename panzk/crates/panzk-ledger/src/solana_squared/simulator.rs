// SPDX-License-Identifier: AGPL-3.0-or-later
//! A SolanaSquared instance over several epochs with people in it who cheat, from one seed.
//!
//! What runs here is the protocol's own code: the kernel ([`State::apply`]), messages and their signatures, the committee's keys,
//! votes and releases ([`blind_seq`](super::blind_seq)), ML-KEM envelopes, ZODA headers and samples, hand-offs and the light
//! client's walk, the judge and the bond, the L1 vault's rules ([`bridge_vault`](l1)), and the sequencer's desk. Two things are
//! stand-ins. A transaction carries no proof: its receiver runs it again and evaluates the rows ([`Rerun`]), which is what a proof is
//! of. And L1 is
//! [`L1`], a few lines over the vault's own functions, in place of the program.
//!
//! [`run`] fails with the first broken expectation. It holds, after every batch: the kernel's supply of each asset against its
//! vault, L1's lamports against what it owes, every order's fate against what its sender did, and the desk's cover; and, at
//! every fault, that the judge convicts whoever made it and nobody else.

use dsig_solana_wire::ledger_run::bytes;
use std::collections::{BTreeMap, BTreeSet};

use dsig_solana_wire::bridge_vault::{self as l1, Handoff, Header, cert_message, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::samasika::{self, Block, Preconf, Tip};
use ed25519_dalek::{Signer as _, SigningKey};
use pqtr_sched::{PublishedTicketKey, TicketRelease};

use super::batch::{Availability, Place, exit_tree, publish};
use super::blind_seq::{self as blind, Ballot, BlindBatch, BlindError, Committee, Lane, Member, Payload, Phase, Reservation, SealedOrder, seal};
use super::economics::{self, Answer, Desk, Prices, Risk, Roles, Usage, fee_message, quote, share};
use super::evidence::{
    Address, BRIDGE_PROGRAM, Chain, Exit, INSTRUCTION_UNITS, Instruction, Proof, Verifier, VkDesc, World, bridged_with, deposit_data, exit_data,
    exits_of, handover_tx, ledger_accounts, message, rerun, tx_digest,
};
use super::operator::{Bond, Certificate, Fault, Step, certified, follow, judge};
use super::pq_wallet::Keyset;
use super::{
    Account, Action, Backend, Balances, Delta, Deposit, Digest, Evidence, Exec, Key, Leg, LegStatement, NATIVE, Refused, Rules, State, SvmStatement,
    VkAccount, digest50, net, solana_key,
};
use crate::sbpf_zk_exec::cpi::{self, Instr, Program, Programs, Reserved, Txn};
use crate::solana_slot::account_proof::AccountInfoSnapshot;
use crate::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM, check_conservation_steps};

const USD: super::Asset = 7;
const USD_MINT: Address = [0x0D; 32];
const CHILD: Address = [0xC4; 32];
const WALLET: Address = [0xA7; 32];
/// What a token account holds to be one.
const RENT: u64 = 2_039_280;
const SOL: u64 = 1_000_000_000;

/// `(device, digest) -> ML-DSA-65 signature` under [`WALLET_CTX`](super::pq_wallet::WALLET_CTX).
pub type DeviceSign<'a> = &'a dyn Fn(usize, &Digest) -> Vec<u8>;

/// A post-quantum wallet's devices: their public keys, and what signs for them.
#[derive(Clone, Copy)]
pub struct Devices<'a> {
    pub keys: &'a [Vec<u8>],
    pub sign: DeviceSign<'a>,
}

#[derive(Clone)]
pub struct Config<'a> {
    pub seed: u64,
    pub epochs: u64,
    /// Sequence numbers an epoch.
    pub batches: u64,
    /// `2^bits` tickets a batch.
    pub bits: u8,
    /// Committee size and corrupt members of it.
    pub members: (u32, u32),
    /// A token program's bytecode to run, or the conservation rule of its transfers.
    pub token: Option<Program>,
    pub wallet: Option<Devices<'a>>,
}

impl Config<'_> {
    pub fn new(seed: u64) -> Self {
        Config { seed, epochs: 6, batches: 7, bits: 4, members: (4, 1), token: None, wallet: None }
    }
}

/// What a run saw. Every count of a kind of fault is of faults the judge convicted.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Outcome {
    /// Actions the kernel took.
    pub actions: u64,
    pub batches: u64,
    pub rounds_failed: u64,
    /// Orders by what became of them.
    pub filled: u64,
    pub garbage: u64,
    pub refused_by_kernel: u64,
    pub over_their_bits: u64,
    pub left_out: u64,
    pub copies_refused: u64,
    /// Attempts to open what no lock asks for, all without success.
    pub peeks: u64,
    pub leaks_convicted: u64,
    pub double_votes_convicted: u64,
    pub equivocations: u64,
    pub broken_promises: u64,
    pub away: u64,
    pub bad_strips: u64,
    /// Evidence made up against honest operators, all thrown out.
    pub false_accusations: u64,
    pub handoffs: u64,
    pub handoff_attacks: u64,
    pub deposits: u64,
    pub refunds: u64,
    pub child_batches: u64,
    pub child_overdrafts_refused: u64,
    pub wallet_moves: u64,
    pub exits_claimed: u64,
    pub promised: u64,
    /// Actions sequenced with no promise, the desk being full.
    pub unpromised: u64,
    pub burnt: u64,
    pub bounties: u64,
    pub fees: u64,
    pub trace_bits: u64,
}

/// A generator for the script, not for keys: SplitMix64.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
    fn one_in(&mut self, n: u64) -> bool {
        self.below(n) == 0
    }
}

fn person(kind: u8, n: u64) -> SigningKey {
    SigningKey::from_bytes(digest50(b"solana-squared.simulator.person/v1", &[&[kind], &n.to_le_bytes()]).first_chunk().expect("32 bytes"))
}

fn addr(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

// --- Transactions without proofs ---

/// What an action carries where a proof would be.
#[derive(Clone, Debug)]
pub enum Rerun {
    /// A transaction's message and signatures, and its accounts as they were.
    Solana { message: Vec<u8>, signatures: Vec<[u8; 64]>, before: Vec<AccountInfoSnapshot> },
    /// A leg of a key that is not an instance's, with what a batch has.
    Key(Box<Proof>),
    /// A child's batch.
    Child { message: Vec<u8>, batch: Box<Actions> },
}

/// A batch: the state before, the actions, and the messages of those that are transactions.
#[derive(Clone, Debug)]
pub struct Actions {
    pub pre: State,
    pub actions: Vec<Action<Rerun>>,
    pub messages: BTreeMap<Digest, Vec<u8>>,
    pub deposits: Vec<Deposit>,
}

struct Rerunning<'a> {
    world: &'a World,
    chain: &'a Chain,
}

fn run_of<'a>(chain: &'a Chain, units: &'a mut u64) -> impl FnMut(usize, &Txn, &Instr) -> Result<Txn, String> + 'a {
    move |_, txn, instr| {
        let programs = &chain.programs;
        let program = &programs.deployed.iter().find(|p| p.0 == txn.keys[instr.program]).ok_or("no such program")?.1;
        let mut callee = |t: &Txn, i: &Instr, u: u64| cpi::execute(programs, t, i, u).map_err(|_| cpi::CpiError::Callee("its run fails"));
        let (_, after, used) = cpi::run_program(program, txn, instr, INSTRUCTION_UNITS, (&programs.reserved, Some(&programs.rent)), &mut callee).map_err(|e| format!("{e:?}"))?;
        *units += used;
        Ok(after)
    }
}

impl Rerunning<'_> {
    fn solana(&self, st: &SvmStatement, p: &Rerun) -> bool {
        let Rerun::Solana { message, signatures, before } = p else { return false };
        rerun(self.chain, st, message, Some(signatures), (before, &Default::default()), &|a, _| self.chain.account_of(a), &mut run_of(self.chain, &mut 0))
            .and_then(|w| check_conservation_steps(&w.ports))
            .is_ok()
    }

    fn child(&self, vk: &Digest, st: &LegStatement, message: &[u8], b: &Actions) -> Option<()> {
        let id = self.chain.child_id(&st.key);
        let child = self.world.chains.values().find(|c| c.id == id && VkDesc::Instance(c.code()).digest() == *vk)?;
        let post = replay(self.world, child, b).ok()?;
        let ok = tx_digest(message) == st.tx && b.pre.commitment() == st.before && post.commitment() == st.after;
        let exits = exits_made(b).ok()?;
        let address: Address = *st.key.first_chunk()?;
        let moved: i128 = st.deltas.iter().map(|d| i128::from(d.delta)).sum();
        let paid = bridged_with(message, &address).ok()? == (b.deposits.clone(), exits);
        (ok && paid && st.deltas.iter().all(|d| d.asset == NATIVE) && moved == net(&post.vault, NATIVE) - net(&b.pre.vault, NATIVE)).then_some(())
    }
}

impl Backend<Rerun> for Rerunning<'_> {
    fn builtin(&self, st: &SvmStatement, p: &Rerun) -> bool {
        self.solana(st, p)
    }
    fn bytecode(&self, st: &SvmStatement, p: &Rerun) -> bool {
        self.solana(st, p)
    }
    fn leg(&self, vk: &Digest, st: &LegStatement, p: &Rerun) -> bool {
        match p {
            Rerun::Key(p) => Verifier::new(self.world, self.chain).leg(vk, st, p),
            Rerun::Child { message, batch } => self.child(vk, st, message, batch).is_some(),
            Rerun::Solana { .. } => false,
        }
    }
    fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &Rerun) -> bool {
        false
    }
    fn floor(&self, _: &Digest, _: &Digest, _: Option<&Rerun>) -> bool {
        false
    }
}

/// The place of an address where the ledger's tree has `2^32`: the step ledger's.
fn place(k: &Key) -> u64 {
    u64::from(u32::from_le_bytes(*k.first_chunk().expect("4 bytes")))
}

fn with_rules<R>(chain: &Chain, first: u64, deposits: &[Deposit], messages: &BTreeMap<Digest, Vec<u8>>, f: impl FnOnce(&Rules<'_>) -> R) -> R {
    f(&Rules {
        bridged: &|a| chain.is_bridged(a),
        asset_of: &|k| chain.asset_of(k),
        first,
        deposits,
        empty: chain.empty_account(),
        place: Some(&place),
        names: &|tx| Some(ledger_accounts(chain, messages.get(tx)?, &[]).ok()?.iter().map(solana_key).collect()),
        handover_tx: &|key, nonce, next| handover_tx(&chain.digest(), key, nonce, next),
        home: &super::evidence::home,
    })
}

/// What a receiver does with a batch: run the kernel on it from the state before.
fn replay(world: &World, chain: &Chain, b: &Actions) -> Result<State, (usize, Refused)> {
    with_rules(chain, b.pre.inbox, &b.deposits, &b.messages, |cfg| b.pre.apply_all(cfg, &Rerunning { world, chain }, &b.actions))
}

/// The exits of a batch, by its messages and its refunds.
fn exits_made(b: &Actions) -> Result<Vec<Exit>, String> {
    let mut out = Vec::new();
    for a in &b.actions {
        match a {
            Action::Exec(e) => out.extend(exits_of(b.messages.get(&e.tx).ok_or("no message")?)?),
            Action::Refund(d) => out.push(Exit::pay(*d.to.first_chunk().expect("32 bytes"), d.amount)),
            Action::Draw(n) => out.push(Exit::pay(dsig_solana_wire::bridge_vault::SETTLER, *n)),
            _ => {}
        }
    }
    Ok(out)
}

/// An instance as whoever runs it has it.
#[derive(Clone)]
struct Node {
    chain: Digest,
    state: State,
    images: BTreeMap<Address, AccountInfoSnapshot>,
}

/// Why a transaction leaves nothing.
#[derive(Debug, PartialEq, Eq)]
enum No {
    Message(String),
    Bits,
    Kernel(Refused),
}

impl Node {
    fn new(world: &World, chain: Digest, images: Vec<AccountInfoSnapshot>) -> Self {
        let mut state = State::default();
        for i in &images {
            state.accounts.put(solana_key(&i.pubkey), world.chains[&chain].account_of(i).expect("an account")).expect("a whole tree");
        }
        state.vault = vec![(NATIVE, images.iter().map(|i| i128::from(i.lamports)).sum())];
        Node { chain, state, images: images.into_iter().map(|i| (i.pubkey, i)).collect() }
    }

    fn begin(&self, deposits: Vec<Deposit>) -> Actions {
        Actions { pre: self.state.clone(), actions: Vec::new(), messages: BTreeMap::new(), deposits }
    }

    fn act(&mut self, world: &World, b: &mut Actions, a: Action<Rerun>) -> Result<(), Refused> {
        let chain = &world.chains[&self.chain];
        self.state = with_rules(chain, b.pre.inbox, &b.deposits, &b.messages, |cfg| self.state.apply(cfg, &Rerunning { world, chain }, &a))?;
        b.actions.push(a);
        Ok(())
    }

    /// The deposits at hand: each to its account, or back where no account can take it. How many went back.
    fn take_deposits(&mut self, world: &World, b: &mut Actions) -> Result<u64, Refused> {
        let mut back = 0;
        for d in b.deposits.clone() {
            match self.act(world, b, Action::Deposit) {
                Ok(()) => {
                    let k = *d.to.first_chunk::<32>().expect("32 bytes");
                    if self.state.accounts.get(&d.to)?.is_some_and(|a| a.as_vk().is_none()) {
                        self.images.entry(k).or_insert(empty(k)).lamports += d.amount;
                    }
                }
                Err(Refused::Deposit) => {
                    self.act(world, b, Action::Refund(d))?;
                    back += 1;
                }
                Err(e) => return Err(e),
            }
        }
        Ok(back)
    }

    /// Run a transaction within `bits` trace bits. What it took of them.
    fn transact(&mut self, world: &World, b: &mut Actions, m: Vec<u8>, signatures: Vec<[u8; 64]>, legs: Vec<Leg<Rerun>>, bits: u64) -> Result<u64, No> {
        let chain = &world.chains[&self.chain];
        if !chain.names(&m) {
            return Err(No::Message("of another instance".into()));
        }
        let called: Vec<Key> = legs.iter().map(|g| g.key).collect();
        let named = ledger_accounts(chain, &m, &called).map_err(No::Message)?;
        let exits = exits_of(&m).map_err(No::Message)?.iter().map(|e| (NATIVE, e.amount)).collect();
        let mut e = Exec { tx: tx_digest(&m), writes: Vec::new(), evidence: None, legs, exits, fee: 0 };
        let mut left = Vec::new();
        let mut spent = 0;
        if !named.is_empty() {
            let before: Vec<_> = named.iter().filter_map(|k| self.images.get(k).cloned()).collect();
            let images: Vec<_> = named.iter().map(|k| self.images.get(k).cloned().unwrap_or(empty(*k))).collect();
            let calls = e.legs.iter().map(|g| (*g.key.first_chunk().expect("32 bytes"), g.deltas.iter().map(|d| i128::from(d.delta)).sum())).collect();
            let mut units = 0;
            let w = super::evidence::walk(chain, &m, &images, &Default::default(), &calls, &mut run_of(chain, &mut units)).map_err(No::Message)?;
            check_conservation_steps(&w.ports).map_err(No::Message)?;
            spent = economics::trace_bits(w.ports.len() as u64, units);
            if spent > bits {
                return Err(No::Bits);
            }
            for i in &w.after {
                e.writes.push((solana_key(&i.pubkey), chain.account_of(i).map_err(No::Message)?));
            }
            (e.fee, left) = (w.fee, w.after);
            let p = Rerun::Solana { message: m.clone(), signatures, before };
            e.evidence = Some(if units == 0 { Evidence::Builtin(p) } else { Evidence::Bytecode(p) });
        }
        b.messages.insert(e.tx, m);
        self.act(world, b, Action::Exec(e)).map_err(No::Kernel)?;
        self.images.extend(left.into_iter().map(|i| (i.pubkey, i)));
        Ok(spent)
    }

    fn balance(&self, k: &Address) -> u64 {
        self.images.get(k).map_or(0, |i| i.lamports)
    }
}

fn empty(k: Address) -> AccountInfoSnapshot {
    AccountInfoSnapshot { pubkey: k, lamports: 0, owner: SYSTEM, executable: false, data: Vec::new() }
}

fn tokens_of(k: &SigningKey) -> Address {
    let mut a = addr(k);
    // Its place in the tree is its own.
    a[0] ^= 0x55;
    a
}

fn token_image(at: Address, owner: &Address, amount: u64) -> AccountInfoSnapshot {
    let mut data = vec![0; 165];
    data[..32].copy_from_slice(&USD_MINT);
    data[32..64].copy_from_slice(owner);
    data[64..72].copy_from_slice(&amount.to_le_bytes());
    data[108] = 1;
    AccountInfoSnapshot { owner: TOKEN, data, lamports: RENT, ..empty(at) }
}

fn mint_image(supply: u64) -> AccountInfoSnapshot {
    let mut data = vec![0; 82];
    data[36..44].copy_from_slice(&supply.to_le_bytes());
    (data[44], data[45]) = (6, 1);
    AccountInfoSnapshot { owner: TOKEN, data, ..empty(USD_MINT) }
}

fn transfer(src: Address, signs: bool, dst: Address, amount: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
    Instruction { program: SYSTEM, accounts: vec![(src, signs, true), (dst, false, true)], data }
}

fn token_transfer(by: &SigningKey, to: &SigningKey, amount: u64) -> Instruction {
    let accounts = vec![(tokens_of(by), false, true), (USD_MINT, false, false), (tokens_of(to), false, true), (addr(by), true, false)];
    Instruction { program: TOKEN, accounts, data: [&[12][..], &amount.to_le_bytes(), &[6]].concat() }
}

fn exit_to(src: Address, amount: u64, recipient: Address) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(src, true, true)], data: exit_data(amount, &recipient) }
}

/// The signatures a message asks for, of `keys`.
fn sign_message(m: &[u8], keys: &[&SigningKey]) -> Vec<[u8; 64]> {
    let n = m[0] as usize;
    let at = |i: usize| &m[4 + 32 * i..36 + 32 * i];
    (0..n).filter_map(|i| keys.iter().find(|k| addr(k) == at(i)).map(|k| k.sign(m).to_bytes())).collect()
}

// --- L1 ---

/// The vault's records and rules.
struct L1 {
    slot: u64,
    lamports: u64,
    /// Every deposit, and how many a batch took.
    queue: Vec<Deposit>,
    inbox: u64,
    inbox_chain: [u8; 32],
    seq: u64,
    state: Digest,
    /// The digest of each settled batch.
    settled: BTreeMap<u64, [u8; 32]>,
    /// The chain's tip, and its least window.
    tip: Tip,
    least: u32,
    owed: u64,
    claimed: BTreeSet<(u64, u32)>,
    roster: Handoff,
    /// The batches settled ([`Header::leaves`]).
    closing: [u8; 32],
}

impl L1 {
    fn deposit(&mut self, to: Key, amount: u64) {
        self.lamports += amount;
        self.queue.push(Deposit::value(amount, to));
    }

    /// What the program checks of `SETTLE`, whoever sends it.
    fn settle(&mut self, h: &Header, cert: &Certificate) -> Result<(), &'static str> {
        if (h.instance, h.epoch, h.seq, h.prev_state, h.trail) != (self.roster.instance, self.roster.epoch, self.seq, self.state, self.closing) {
            return Err("not the next batch");
        }
        let took = &self.queue.get(self.inbox as usize..h.inbox as usize).ok_or("deposits that were not made")?;
        let chain = took.iter().zip(self.inbox..).fold(self.inbox_chain, |c, (d, i)| l1::deposit_link(&H, &c, i, d.amount, &d.to, d.kind, &bytes(&d.data())));
        if chain != h.inbox_chain {
            return Err("other deposits");
        }
        if !certified(&self.roster, &cert_message(&h.digest(&H)), cert) {
            return Err("no quorum");
        }
        let least = if h.tip.slot > self.slot { None } else { self.tip.span(self.least, &h.tip) }.ok_or("no block of this chain")?;
        (self.tip, self.least) = (h.tip, least);
        (self.inbox, self.inbox_chain, self.state, self.closing) = (h.inbox, chain, h.post_state, h.leaves(&H));
        self.settled.insert(h.seq, h.digest(&H));
        self.owed += h.exits_total;
        self.seq += 1;
        Ok(())
    }

    fn claim(&mut self, h: &Header, exits: &[Exit], i: usize) -> Result<(), &'static str> {
        let (root, paths) = exit_tree(&h.instance, h.seq, exits);
        let e = exits[i];
        let leaf = l1::exit_leaf(&H, &h.instance, h.seq, i as u32, &e.crossing());
        if root != h.exits_root || l1::exit_root_of_path(&H, leaf, i as u32, &paths[i]) != root {
            return Err("no such exit");
        }
        if !self.claimed.insert((h.seq, i as u32)) {
            return Err("claimed");
        }
        (self.lamports, self.owed) = (self.lamports - e.amount, self.owed - e.amount);
        Ok(())
    }
}

// --- The committee and the seat ---

/// The members of an epoch, with their secrets.
struct Seats {
    com: Committee,
    members: Vec<Member>,
    keys: Vec<SigningKey>,
}

impl Seats {
    /// The roster `keys` after `last`, each member's keys made by itself alone.
    fn new(roster: Handoff, keys: Vec<SigningKey>, seqs: std::ops::Range<u64>, bits: u8) -> Result<Self, BlindError> {
        let secret = |k: &SigningKey| *digest50(b"solana-squared.simulator.member/v1", &[k.as_bytes()]).first_chunk().expect("32 bytes");
        let members = keys.iter().zip(0..).map(|(k, i)| Member::new(&roster, i, &secret(k), seqs.clone(), 2, bits)).collect::<Result<Vec<_>, _>>()?;
        let regs: Vec<_> = members.iter().zip(&keys).map(|(m, k)| m.register(&roster, |b| k.sign(b).to_bytes())).collect();
        let addrs: Vec<Address> = keys.iter().map(addr).collect();
        Ok(Seats { com: Committee::new(roster, &addrs, bits, &regs)?, members, keys })
    }

    fn certificate(&self, m: &[u8], who: impl Iterator<Item = usize>) -> Certificate {
        Certificate { members: self.keys.iter().map(addr).collect(), stakes: vec![], signatures: who.map(|i| (i as u32, self.keys[i].sign(m).to_bytes())).collect() }
    }

    fn published(&self, lane: &Lane, ticket: u32) -> Result<Vec<PublishedTicketKey>, BlindError> {
        self.members.iter().map(|m| m.publish(lane, ticket)).collect()
    }
}

fn roster(instance: [u8; 32], epoch: u64, keys: &[SigningKey], f: u32, prev: Option<(&Handoff, [u8; 32])>) -> Handoff {
    let addrs: Vec<Address> = keys.iter().map(addr).collect();
    let n = keys.len() as u32;
    Handoff {
        instance,
        epoch,
        prev_entry: prev.map_or([0; 32], |p| p.0.digest(&H)),
        prev_closing_batch: prev.map_or([0; 32], |p| p.1),
        members_root: l1::members_root(&H, addrs.as_flattened()),
        committee_size: n,
        fault_bound: f,
        quorum: two_thirds_rule(n, f),
    }
}

/// How a seated operator behaves at one sequence number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Conduct {
    Honest,
    Equivocates,
    /// It promised, and is not heard of again for longer than anybody waits.
    IsAway,
    /// It promises one batch, once, and settles another.
    BreaksAPromise,
    ServesABadStrip,
}

struct Seat {
    key: SigningKey,
    desk: Desk,
    /// Lamports of promises at each unsettled sequence number.
    promised: u64,
}

const RISK: Risk = Risk { audit_bps: 9_000, price: 40_000_000, haircut_bps: 2_500 };
/// `$DREGG` units a seat bonds: forty of nine decimals, which cover about one SOL. The gates' payments fill that often, and the desk
/// has to stop promising.
const BOND: u64 = 40_000_000_000;

impl Seat {
    fn new(n: u64) -> Self {
        Seat { key: person(3, n), desk: Desk::new(RISK, Bond { bonded: BOND, unbonding: 0 }), promised: 0 }
    }
}

/// A lamport a byte and a millionth of one a trace bit. The second is six times what a core costs that proves a run of the token
/// program (4.6 seconds), at two cents an hour of it and 150 USD a SOL.
pub const PRICES: Prices = Prices { byte: 1, bit: 1, margin: 1_000 };
const SEAT_BPS: u16 = 6_000;

/// A strip an operator served: a sampled opening of a batch's published data.
type Strip = (Header, Availability);

fn strip_bytes((h, a): &Strip) -> Vec<u8> {
    let rows: Vec<u8> = a.sample.x_rows.iter().chain(&a.sample.y_cols).flatten().flat_map(|w| w.0.to_le_bytes()).collect();
    digest50(b"solana-squared.strip/v1", &[&h.to_bytes(), &a.published, &rows]).to_vec()
}

fn strip_of(s: &Strip) -> (Vec<u8>, bool) {
    (strip_bytes(s), s.1.sample_ok(&s.0))
}

/// What a sender did with an order, by which its fate is known.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Kind {
    Sound,
    /// The plaintext is no transaction.
    Noise,
    /// A bit of the ciphertext is another.
    Bent,
    /// A transaction of another instance.
    Foreign,
    /// It spends what its payer has not.
    Overdrawn,
    /// It takes more trace bits than it pays for.
    Heavy,
}

/// The fee message of an order, which everyone recomputes.
pub fn order_fee(chain: &Chain, roles: &Roles, o: &SealedOrder) -> Option<Vec<u8>> {
    let usage = Usage { bytes: o.ciphertext.len() as u64 + 256, bits: o.bits };
    let s = share(SEAT_BPS, &quote(&PRICES, &usage, o.tip)?);
    Some(fee_message(chain, SealedOrder::fee_nonce(&o.ciphertext), &o.payer, roles, &s))
}

macro_rules! ensure {
    ($ok:expr, $($why:tt)*) => {
        if !$ok {
            return Err(format!($($why)*));
        }
    };
}

fn text<E: std::fmt::Debug>(what: &'static str) -> impl Fn(E) -> String {
    move |e| format!("{what}: {e:?}")
}

struct Sim<'a> {
    cfg: Config<'a>,
    rng: Rng,
    world: World,
    node: Node,
    child: Node,
    l1: L1,
    seats: Seats,
    seat: Seat,
    /// Operators seated so far.
    operators: u64,
    users: Vec<SigningKey>,
    maker: SigningKey,
    roles: Roles,
    keyset: Keyset,
    /// Root of the last blind batch, and who holds the next one's tickets.
    last: Digest,
    holders: Vec<Address>,
    walk: Vec<Step>,
    nonce: u64,
    /// Gated withdrawals: when their verdicts mature, and what they paid.
    gated: Vec<(u64, u64)>,
    /// Pre-confirmations every operator signed.
    said: Vec<(Preconf, [u8; 64])>,
    out: Outcome,
}

/// Run a script. The first thing that is not as it should be is the error.
pub fn run(cfg: &Config<'_>) -> Result<Outcome, String> {
    let mut s = Sim::new(cfg)?;
    for e in 0..cfg.epochs {
        for _ in 0..cfg.batches {
            s.sequence()?;
        }
        if e + 1 < cfg.epochs {
            s.hand_off()?;
        }
    }
    s.finish()
}

impl<'a> Sim<'a> {
    fn new(cfg: &Config<'a>) -> Result<Self, String> {
        let mut rng = Rng(cfg.seed);
        let instance = [0x51; 32];
        let mut world = World::default();
        let deployed: Vec<_> = cfg.token.iter().map(|p| (TOKEN, p.clone())).collect();
        let chain = |id, deployed| Chain {
            id,
            assets: BTreeMap::from([(USD_MINT, USD)]),
            bridged: Default::default(),
            programs: Programs { deployed, token: TOKEN, reserved: Reserved::runtime(), rent: crate::sbpf_zk_exec::cpi::RENT },
            profile: dsig_binfield::BinZkProfile::Everyday80,
        };
        let parent = world.add(chain(solana_key(&instance), deployed));
        let child = world.add(chain(world.chains[&parent].child_id(&solana_key(&CHILD)), Vec::new()));
        let users: Vec<_> = (0..12).map(|n| person(0, n)).collect();
        let maker = person(1, 0);
        let roles = Roles { settler: addr(&person(2, 0)), prover: addr(&person(2, 1)), seat: addr(&person(2, 2)), committee: addr(&person(2, 3)) };
        let mut images: Vec<_> = roles.all().into_iter().map(empty).collect();
        images.push(mint_image(13_000_000_000));
        for k in users.iter().chain([&maker]) {
            images.push(AccountInfoSnapshot { lamports: 200 * SOL, ..empty(addr(k)) });
            images.push(token_image(tokens_of(k), &addr(k), 1_000_000_000));
        }
        let mut node = Node::new(&world, parent, images);
        let kid = Node::new(&world, child, vec![empty(addr(&person(4, 0)))]);
        let mut put = |k: &Address, vk, commitment, lamports: u64| {
            let port: Balances = vec![(NATIVE, i128::from(lamports))];
            super::bump(&mut node.state.vault, NATIVE, i128::from(lamports));
            node.state.accounts.put(solana_key(k), Account::Vk(VkAccount { vk, floor: None, commitment, port, nonce: 0 })).expect("a whole tree");
        };
        put(&CHILD, VkDesc::Instance(world.chains[&child].code()).digest(), kid.state.commitment(), 0);
        let devices = cfg.wallet.iter().flat_map(|w| w.keys).map(|k| world.devices.add(k).ok_or("a device key")).collect::<Result<_, _>>()?;
        let keyset = Keyset { need: 2, devices };
        if cfg.wallet.is_some() {
            put(&WALLET, keyset.digest(), [1; 50], 100 * SOL);
        }
        let (n, f) = cfg.members;
        let keys: Vec<_> = (0..u64::from(n)).map(|_| person(5, rng.next())).collect();
        let first = roster(instance, 0, &keys, f, None);
        let seats = Seats::new(first, keys, 0..cfg.batches, cfg.bits).map_err(text("the first committee"))?;
        let l1 = L1 {
            slot: 0,
            lamports: net(&node.state.vault, NATIVE) as u64,
            queue: Vec::new(),
            inbox: 0,
            inbox_chain: [0; 32],
            seq: 0,
            state: node.state.commitment(),
            tip: Tip::GENESIS,
            least: samasika::FULL_DENSITY,
            settled: BTreeMap::new(),
            owed: 0,
            claimed: BTreeSet::new(),
            roster: first,
            closing: [0; 32],
        };
        Ok(Sim {
            cfg: cfg.clone(),
            rng,
            world,
            node,
            child: kid,
            l1,
            seats,
            seat: Seat::new(0),
            operators: 1,
            users,
            maker,
            roles,
            keyset,
            last: [0; 50],
            holders: Vec::new(),
            walk: Vec::new(),
            nonce: 0,
            gated: Vec::new(),
            said: Vec::new(),
            out: Outcome::default(),
        })
    }

    fn fresh(&mut self) -> u64 {
        self.nonce += 1;
        self.nonce
    }

    fn chain(&self) -> &Chain {
        &self.world.chains[&self.node.chain]
    }

    /// The corrupt members are the last `f`.
    fn honest(&self) -> usize {
        (self.cfg.members.0 - self.cfg.members.1) as usize
    }

    // --- Orders ---

    /// An order for `ticket`, whose holder is `by`.
    fn order(&mut self, lane: &Lane, ticket: u32, by: &SigningKey, kind: Kind) -> Result<SealedOrder, String> {
        let (me, other) = (addr(by), self.users[self.rng.below(12) as usize].clone());
        let nonce = self.fresh();
        let amount = 1 + self.rng.below(2_000_000);
        let mut keys = vec![by];
        let maker = self.maker.clone();
        let ix = match self.rng.below(3) {
            _ if kind == Kind::Overdrawn => vec![transfer(me, true, addr(&other), 1 << 50)],
            // Tokens to somebody; tokens against lamports with the maker, who signed the quote; lamports.
            0 if other != *by => vec![token_transfer(by, &other, amount)],
            1 => {
                keys.push(&maker);
                vec![token_transfer(by, &maker, amount), transfer(addr(&maker), true, me, amount * 5)]
            }
            _ => vec![transfer(me, true, addr(&maker), amount)],
        };
        let chain = &self.world.chains[if kind == Kind::Foreign { &self.child.chain } else { &self.node.chain }];
        let m = message(chain, nonce, &me, &ix);
        let plain = match kind {
            Kind::Noise => vec![0xEE; 300],
            _ => Payload { signatures: sign_message(&m, &keys), message: m }.to_bytes(),
        };
        let published = self.seats.published(lane, ticket).map_err(text("keys"))?;
        let access = self.seats.com.access(lane, ticket, &published).map_err(text("access"))?;
        let mut ciphertext = seal(&access, lane, &me, &plain).map_err(text("seal"))?;
        if kind == Kind::Bent {
            // Anywhere behind the header, which the admission check reads.
            let at = ciphertext.len() - 1 - self.rng.below(plain.len() as u64 + 1_000) as usize;
            ciphertext[at] ^= 1 << self.rng.below(8);
        }
        let bits = if kind == Kind::Heavy { 1 } else { economics::trace_bits(6, if self.cfg.token.is_some() { 105 } else { 0 }) };
        let mut o = SealedOrder { ticket, payer: me, ciphertext, bits, tip: self.rng.below(20_000), fee: Vec::new(), fee_signature: [0; 64], void: None, signature: [0; 64] };
        o.fee = order_fee(self.chain(), &self.roles, &o).ok_or("a fee")?;
        o.fee_signature = by.sign(&o.fee).to_bytes();
        o.signature = by.sign(&o.digest(lane)).to_bytes();
        Ok(o)
    }

    /// The orders of a round. A sender that gets no lock seals the same intent again for the next round.
    fn orders(&mut self, lane: &Lane) -> Result<Vec<(Kind, SealedOrder)>, String> {
        let mut out = Vec::new();
        for (t, who) in self.holders.clone().into_iter().enumerate() {
            let by = self.users.iter().find(|k| addr(k) == who).expect("a user").clone();
            let kind = match self.rng.below(20) {
                0 => Kind::Noise,
                1 => Kind::Bent,
                2 => Kind::Foreign,
                3 => Kind::Overdrawn,
                4 => Kind::Heavy,
                _ => Kind::Sound,
            };
            out.push((kind, self.order(lane, t as u32, &by, kind)?));
        }
        Ok(out)
    }

    // --- The public part ---

    /// Deposits, exits, wallet legs and a child's batch, which nobody hides.
    fn public(&mut self, b: &mut Actions) -> Result<(), String> {
        let refunds = self.node.take_deposits(&self.world, b).map_err(text("deposits"))?;
        (self.out.deposits, self.out.refunds) = (self.out.deposits + b.deposits.len() as u64, self.out.refunds + refunds);
        let k = self.users[self.rng.below(12) as usize].clone();
        // An exit, some of them let go by a gate on a verdict that may still be challenged.
        let amount = 1_000_000 + self.rng.below(SOL);
        let plain = self.rng.one_in(3);
        let gated = !plain && self.seat.desk.gate(amount);
        if plain || gated {
            let nonce = self.fresh();
            let m = message(self.chain(), nonce, &addr(&k), &[exit_to(addr(&k), amount, addr(&k))]);
            let s = sign_message(&m, &[&k]);
            self.node.transact(&self.world, b, m, s, Vec::new(), u64::MAX).map_err(text("an exit"))?;
            if gated {
                self.gated.push((self.l1.slot + 8, amount));
            }
        }
        if self.cfg.wallet.is_some() {
            self.wallet_move(b, &k)?;
        }
        if self.rng.one_in(2) {
            self.child_batch(b, &k)?;
        }
        self.node.act(&self.world, b, Action::Tick).map_err(text("a tick"))
    }

    fn statement(&self, key: &Address, m: &[u8], after: Digest, delta: i64) -> (LegStatement, Leg<()>) {
        let g = Leg { skip: 0, key: solana_key(key), commitment: after, deltas: vec![Delta { asset: NATIVE, delta }], proof: () };
        let v = self.node.state.accounts.get(&g.key).expect("a whole tree").and_then(Account::as_vk).expect("a key's account");
        (v.states(tx_digest(m), self.node.state.slot, &g), g)
    }

    /// Two of three devices send lamports; one device alone is refused.
    fn wallet_move(&mut self, b: &mut Actions, k: &SigningKey) -> Result<(), String> {
        let sign = self.cfg.wallet.expect("a wallet").sign;
        let amount = 1 + self.rng.below(SOL / 10);
        let nonce = self.fresh();
        let m = message(self.chain(), nonce, &addr(k), &[transfer(WALLET, false, addr(k), amount)]);
        let mut after = [2; 50];
        after[..8].copy_from_slice(&nonce.to_le_bytes());
        let (st, g) = self.statement(&WALLET, &m, after, -(amount as i64));
        for (devices, ok) in [(&[1][..], false), (&[0, 2], true)] {
            let approval = devices.iter().map(|&i| (i as u8, sign(i, &st.digest()))).collect();
            let proof = Rerun::Key(Box::new(Proof::PqSigned { desc: VkDesc::PqWallet(self.keyset.clone()), approval }));
            let leg = Leg { skip: 0, key: g.key, commitment: after, deltas: g.deltas.clone(), proof };
            let r = self.node.transact(&self.world, b, m.clone(), sign_message(&m, &[k]), vec![leg], u64::MAX);
            ensure!(r.is_ok() == ok, "a wallet's leg by {devices:?}: {r:?}");
        }
        self.out.wallet_moves += 1;
        Ok(())
    }

    /// The child takes a deposit, moves it about and pays some back; now and then its operator first asks for more than the
    /// parent holds for it.
    fn child_batch(&mut self, b: &mut Actions, k: &SigningKey) -> Result<(), String> {
        let carol = person(4, 0);
        let (put, pay) = (SOL / 100 + self.rng.below(SOL / 10), 1 + self.rng.below(SOL / 200));
        let into = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(addr(k), true, true), (CHILD, false, true)], data: deposit_data(put, &solana_key(&addr(&carol))) };
        let nonce = self.fresh();
        let mut c = self.child.clone();
        let mut inner = c.begin(vec![Deposit::value_back(put, solana_key(&addr(&carol)), addr(k))]);
        c.take_deposits(&self.world, &mut inner).map_err(text("the child's deposit"))?;
        for i in 0..3 {
            let to = addr(&person(4, 1 + self.rng.below(4)));
            let ix = if i == 2 { exit_to(addr(&carol), pay, addr(k)) } else { transfer(addr(&carol), true, to, 1 + self.rng.below(1_000_000)) };
            let m = message(&self.world.chains[&self.child.chain], nonce + (i << 32), &addr(&carol), &[ix]);
            let s = sign_message(&m, &[&carol]);
            c.transact(&self.world, &mut inner, m, s, Vec::new(), u64::MAX).map_err(text("the child's transaction"))?;
        }
        let mut asked = vec![into, transfer(CHILD, false, addr(k), pay)];
        if self.rng.one_in(3) {
            // A child that says it has a vault of a million: its state before is not the one its parent has.
            let mut lie = inner.clone();
            lie.pre.vault = vec![(NATIVE, i128::from(1_000_000 * SOL))];
            let port = net(&self.node.state.accounts.get(&solana_key(&CHILD)).map_err(text("the child"))?.expect("a child").holds(), NATIVE);
            let over = port as u64 + put + 1;
            asked[1] = transfer(CHILD, false, addr(k), over);
            let m = message(self.chain(), nonce, &addr(k), &asked);
            let (_, g) = self.statement(&CHILD, &m, c.state.commitment(), put as i64 - over as i64);
            for batch in [lie, inner.clone()] {
                let leg = Leg { skip: 0, key: g.key, commitment: g.commitment, deltas: g.deltas.clone(), proof: Rerun::Child { message: m.clone(), batch: Box::new(batch) } };
                let r = self.node.transact(&self.world, b, m.clone(), sign_message(&m, &[k]), vec![leg], u64::MAX);
                ensure!(matches!(r, Err(No::Kernel(Refused::Leg))), "a child took more than its port: {r:?}");
            }
            // And with every verifier of it convinced, the parent's port still says no.
            let g = Leg { skip: 0, key: g.key, commitment: g.commitment, deltas: g.deltas, proof: Rerun::Key(Box::new(Proof::Signed { desc: VkDesc::Gate, signature: [0; 64] })) };
            ensure!(self.port_refuses(&g), "the port went below zero");
            self.out.child_overdrafts_refused += 1;
            asked[1] = transfer(CHILD, false, addr(k), pay);
        }
        let m = message(self.chain(), nonce, &addr(k), &asked);
        let leg = Leg { skip: 0,
            key: solana_key(&CHILD),
            commitment: c.state.commitment(),
            deltas: vec![Delta { asset: NATIVE, delta: put as i64 - pay as i64 }],
            proof: Rerun::Child { message: m.clone(), batch: Box::new(inner) },
        };
        let s = sign_message(&m, &[k]);
        self.node.transact(&self.world, b, m, s, vec![leg], u64::MAX).map_err(text("the child's batch"))?;
        self.child = c;
        self.out.child_batches += 1;
        Ok(())
    }

    /// Whether the kernel refuses `g` when its proof is taken for good.
    fn port_refuses(&self, g: &Leg<Rerun>) -> bool {
        struct Yes;
        impl Backend<Rerun> for Yes {
            fn builtin(&self, _: &SvmStatement, _: &Rerun) -> bool {
                true
            }
            fn bytecode(&self, _: &SvmStatement, _: &Rerun) -> bool {
                true
            }
            fn leg(&self, _: &Digest, _: &LegStatement, _: &Rerun) -> bool {
                true
            }
            fn handover(&self, _: &Digest, _: &Digest, _: &Key, _: u64, _: &Digest, _: &Rerun) -> bool {
                true
            }
            fn floor(&self, _: &Digest, _: &Digest, _: Option<&Rerun>) -> bool {
                true
            }
        }
        let e = Exec { tx: [9; 50], writes: Vec::new(), evidence: None, legs: vec![g.clone()], exits: Vec::new(), fee: 0 };
        let names = |_: &Digest| Some(vec![g.key]);
        with_rules(self.chain(), 0, &[], &BTreeMap::new(), |cfg| {
            self.node.state.apply(&Rules { names: &names, ..*cfg }, &Yes, &Action::Exec(e)).err() == Some(Refused::Port)
        })
    }

    // --- One sequence number ---

    fn sequence(&mut self) -> Result<(), String> {
        let seq = self.l1.seq;
        self.l1.slot += 1 + self.rng.below(3);
        self.gated.retain(|&(at, v)| {
            let open = at > self.l1.slot;
            if !open {
                self.seat.desk.matured(v);
            }
            open
        });
        // Deposits, which nobody can keep out: one to a user, and one to an address made to have a user's place.
        let (a, b) = (self.rng.below(12) as usize, self.rng.below(12) as usize);
        let amount = 1 + self.rng.below(SOL);
        self.l1.deposit(solana_key(&addr(&self.users[a])), amount);
        if self.rng.one_in(2) {
            let mut twin = [0xDD; 32];
            twin[..4].copy_from_slice(&addr(&self.users[b])[..4]);
            twin[8..16].copy_from_slice(&self.rng.next().to_le_bytes());
            self.l1.deposit(solana_key(&twin), 1 + self.rng.below(1_000));
        }

        // The public part and the fees run before the vote.
        let before = self.node.clone();
        let mut acts = self.node.begin(self.l1.queue[self.l1.inbox as usize..].to_vec());
        self.public(&mut acts)?;
        let next = self.reservations(seq + 1);
        let public = digest50(b"solana-squared.public/v1", &[&self.node.state.commitment()]);

        let (batch, kinds, lock) = self.agree(seq, &next, public)?;
        for o in &batch.orders {
            let r = self.node.transact(&self.world, &mut acts, o.fee.clone(), vec![o.fee_signature], Vec::new(), u64::MAX);
            ensure!(r.is_ok(), "a fee that ran before the vote: {r:?}");
        }
        let opened = self.open(&batch, &lock)?;
        self.settle_orders(&mut acts, &batch, &kinds, opened)?;
        (self.last, self.holders) = (batch.root(), next.iter().map(|r| r.payer).collect());

        self.receive(&before, &acts)?;
        self.close(seq, &acts)
    }

    fn reservations(&mut self, seq: u64) -> Vec<Reservation> {
        let instance = self.l1.roster.instance;
        let most = (1u64 << self.cfg.bits) - self.rng.below(4);
        (0..most)
            .map(|_| {
                let k = &self.users[self.rng.below(12) as usize];
                Reservation { payer: addr(k), signature: k.sign(&Reservation::message(&instance, seq, &addr(k))).to_bytes() }
            })
            .collect()
    }

    /// Rounds of the committee until a batch locks.
    fn agree(&mut self, seq: u64, next: &[Reservation], public: Digest) -> Result<(BlindBatch, Vec<Kind>, blind::Certificate), String> {
        let fails = self.rng.one_in(4);
        let (honest, corrupt) = (self.honest(), self.seats.members.len() - 1);
        let mut stale: Option<(BlindBatch, Vec<SealedOrder>)> = None;
        for round in 0..2u8 {
            let lane = self.seats.com.lane(seq, round);
            let mut orders = self.orders(&lane)?;
            // One order is left out: its sender, or the sequencer, or the network.
            let left = (!orders.is_empty()).then(|| orders.remove(self.rng.below(orders.len() as u64) as usize));
            let (kinds, orders): (Vec<_>, Vec<_>) = orders.into_iter().unzip();
            let (batch, avail) = BlindBatch::new(lane, self.last, 0, orders, next.to_vec(), public).map_err(text("a batch"))?;
            batch.check(&self.seats.com, &self.last, 0, &self.holders, &avail).map_err(text("an honest batch"))?;
            ensure!(BlindBatch::sample_ok(&batch.root(), &batch.zoda, &avail), "a light client's sample");
            for o in &batch.orders {
                ensure!(order_fee(self.chain(), &self.roles, o).as_ref() == Some(&o.fee), "an order's fee");
            }
            // A member votes for a batch whose fees run on the state the public part left.
            let mut trial = self.node.clone();
            let mut paid = trial.begin(Vec::new());
            for o in &batch.orders {
                trial.transact(&self.world, &mut paid, o.fee.clone(), vec![o.fee_signature], Vec::new(), u64::MAX).map_err(text("a fee before the vote"))?;
            }
            self.copy_refused(&batch, &avail)?;

            // The corrupt member votes for this batch and for another, and leaks what it can from the start.
            let mut other = batch.clone();
            other.public[0] ^= 1;
            let ballot = |phase, batch| Ballot { lane: lane.into(), phase, batch };
            let online = if fails && round == 0 { self.seats.com.roster.quorum as usize - 1 - self.cfg.members.1 as usize } else { honest };
            let mut votes = Vec::new();
            for m in &mut self.seats.members[..online] {
                let v = m.prevote(&self.seats.com, lane, &batch, None).ok_or("an honest member does not vote")?;
                votes.extend(m.sign(&[v]));
            }
            let bad = &self.seats.members[corrupt];
            let twice = [batch.root(), other.root()].map(|r| bad.sign(&[ballot(Phase::Prevote, r)]).remove(0));
            ensure!(self.seats.com.convicts_votes(&twice[0], &twice[1]) == Some(corrupt as u32), "a double vote");
            ensure!(self.seats.com.convicts_votes(&votes[0], &twice[1]).is_none(), "an honest member convicted");
            self.out.double_votes_convicted += 1;
            votes.push(twice[0].clone());
            ensure!(blind::Certificate::gather(&self.seats.com, ballot(Phase::Prevote, other.root()), &twice[1..]).is_err(), "a batch by one vote");
            let polka = match blind::Certificate::gather(&self.seats.com, ballot(Phase::Prevote, batch.root()), &votes) {
                Ok(c) => c,
                Err(e) => {
                    ensure!(fails && round == 0, "no quorum: {e:?}");
                    self.out.rounds_failed += 1;
                    stale = Some((batch.clone(), batch.orders.clone()));
                    continue;
                }
            };
            let mut votes = Vec::new();
            for m in &mut self.seats.members[..honest] {
                let v = m.precommit(&self.seats.com, &polka).ok_or("an honest member does not precommit")?;
                votes.extend(m.sign(&[v]));
            }
            let lock = blind::Certificate::gather(&self.seats.com, ballot(Phase::Precommit, batch.root()), &votes).map_err(text("the lock"))?;
            ensure!(self.seats.com.locks(&lock, &other, &[]).is_err(), "a lock of another batch");
            self.peek(&batch, &lock, left.map(|l| l.1), stale)?;
            return Ok((batch, kinds, lock));
        }
        Err("no round locked".into())
    }

    /// A thief puts an order's ciphertext under its own name, and an old round's order in the batch.
    fn copy_refused(&mut self, batch: &BlindBatch, avail: &Availability) -> Result<(), String> {
        let Some(o) = batch.orders.first() else { return Ok(()) };
        let thief = person(6, 0);
        let mut copy = SealedOrder { payer: addr(&thief), ..o.clone() };
        copy.fee_signature = thief.sign(&copy.fee).to_bytes();
        copy.signature = thief.sign(&copy.digest(&batch.lane)).to_bytes();
        let mut b = batch.clone();
        b.orders[0] = copy;
        let mut holders = self.holders.clone();
        ensure!(matches!(b.check(&self.seats.com, &self.last, 0, &holders, avail), Err(BlindError::Order(0, "the ticket is another's"))), "a copy at another's ticket");
        holders[b.orders[0].ticket as usize] = addr(&thief);
        ensure!(matches!(b.check(&self.seats.com, &self.last, 0, &holders, avail), Err(BlindError::Order(0, "sealed for another payer"))), "a copied ciphertext");
        self.out.copies_refused += 1;
        Ok(())
    }

    /// The corrupt member's keys, with everything the honest ones will hand out, open neither what the batch left out nor what a
    /// failed round held.
    fn peek(&mut self, batch: &BlindBatch, lock: &blind::Certificate, left: Option<SealedOrder>, stale: Option<(BlindBatch, Vec<SealedOrder>)>) -> Result<(), String> {
        let bad = self.seats.members.len() - 1;
        let mut targets: Vec<(Lane, SealedOrder)> = left.into_iter().map(|o| (batch.lane, o)).collect();
        targets.extend(stale.into_iter().flat_map(|(b, orders)| orders.into_iter().take(2).map(move |o| (b.lane, o))));
        self.out.left_out += targets.iter().filter(|t| t.0 == batch.lane).count() as u64;
        for (lane, o) in targets {
            let leak = self.seats.members[bad].leak(&lane, &[o.ticket]).map_err(text("a leak"))?;
            let alone = BlindBatch { lane, orders: vec![o.clone()], ..batch.clone() };
            let keys = |t: u32| self.seats.published(&lane, t);
            ensure!(self.seats.com.open(&alone, &keys, std::slice::from_ref(&leak)) == Err(BlindError::Short), "an order nobody locked was opened");
            let opening = leak.opening(o.ticket).map_err(text("an opening"))?;
            ensure!(self.seats.com.convicts_opening(lock, batch, &opening), "a leak convicts nobody");
            self.out.peeks += 1;
            self.out.leaks_convicted += 1;
        }
        Ok(())
    }

    /// The releases, and the orders as any two members' open them.
    fn open(&mut self, batch: &BlindBatch, lock: &blind::Certificate) -> Result<Vec<Option<Payload>>, String> {
        let mut releases: Vec<TicketRelease> = Vec::new();
        for i in 0..self.honest() {
            let r = self.seats.members[i].release(&self.seats.com, lock, batch, &[]).map_err(text("a release"))?;
            for o in r.iter().flat_map(|r| r.tickets().into_iter().map(|t| r.opening(t))) {
                ensure!(!self.seats.com.convicts_opening(lock, batch, &o.map_err(text("an opening"))?), "an honest release convicts");
            }
            releases.extend(r);
        }
        let keys = |t: u32| self.seats.published(&batch.lane, t);
        let opened = self.seats.com.open(batch, &keys, &releases).map_err(text("the opening"))?;
        let again = self.seats.com.open(batch, &keys, &releases[releases.len().min(1)..]).map_err(text("the opening again"))?;
        ensure!(opened == again, "two openers read two batches");
        Ok(opened)
    }

    fn settle_orders(&mut self, acts: &mut Actions, batch: &BlindBatch, kinds: &[Kind], opened: Vec<Option<Payload>>) -> Result<(), String> {
        for ((o, kind), p) in batch.orders.iter().zip(kinds).zip(opened) {
            let was = (self.node.state.commitment(), self.node.balance(&o.payer));
            let Some(p) = p else {
                ensure!(matches!(kind, Kind::Bent | Kind::Noise), "{kind:?} opened to nothing");
                self.out.garbage += 1;
                continue;
            };
            let r = self.node.transact(&self.world, acts, p.message, p.signatures, Vec::new(), o.bits);
            match (kind, &r) {
                (Kind::Sound, Ok(bits)) => {
                    self.out.filled += 1;
                    self.out.trace_bits += bits;
                    // The promise is of the order's outcome; its worth is taken as what the payer moved, a cent at least.
                    let worth = self.node.balance(&o.payer).abs_diff(was.1).max(100_000);
                    match self.seat.desk.promise(worth) {
                        Answer::Promised => (self.seat.promised, self.out.promised) = (self.seat.promised + worth, self.out.promised + 1),
                        Answer::Sequenced => self.out.unpromised += 1,
                    }
                    ensure!(self.seat.desk.covered(), "a desk past its bond");
                    continue;
                }
                (Kind::Foreign | Kind::Overdrawn | Kind::Noise, Err(No::Message(_) | No::Kernel(_))) => self.out.refused_by_kernel += 1,
                (Kind::Heavy, Err(No::Bits)) => self.out.over_their_bits += 1,
                _ => return Err(format!("{kind:?} came to {r:?}")),
            }
            ensure!((self.node.state.commitment(), self.node.balance(&o.payer)) == was, "a refused order changed something");
        }
        Ok(())
    }

    /// What every member does before it signs: run the batch from the state before. And the sums.
    fn receive(&mut self, before: &Node, acts: &Actions) -> Result<(), String> {
        let post = replay(&self.world, self.chain(), acts).map_err(text("the receiver"))?;
        ensure!(post.commitment() == self.node.state.commitment(), "the receiver's state is another");
        for (a, n) in [(NATIVE, &self.node), (USD, &self.node), (NATIVE, &self.child)] {
            ensure!(n.state.supply(a) == net(&n.state.vault, a), "asset {a}: {} held, {} in the vault", n.state.supply(a), net(&n.state.vault, a));
        }
        let port = net(&self.node.state.accounts.get(&solana_key(&CHILD)).map_err(text("the child"))?.expect("a child").holds(), NATIVE);
        ensure!(port == net(&self.child.state.vault, NATIVE), "the child's vault is not its port");
        self.out.actions += acts.actions.len() as u64;
        self.out.fees += self.node.state.fees - before.state.fees;
        Ok(())
    }

    // --- Settlement and the operator ---

    fn header(&self, seq: u64, acts: &Actions) -> Result<(Header, Vec<Exit>, Strip), String> {
        let exits = exits_made(acts)?;
        let took = acts.deposits.iter().zip(self.l1.inbox..);
        let inbox_chain = took.fold(self.l1.inbox_chain, |c, (d, i)| l1::deposit_link(&H, &c, i, d.amount, &d.to, d.kind, &bytes(&d.data())));
        let tip = self.l1.tip.block(self.l1.slot).ok_or("a slot that has its block")?;
        let at = Place { instance: self.l1.roster.instance, epoch: self.l1.roster.epoch, seq, inbox_chain, tip, trail: self.l1.closing };
        let bytes: Vec<u8> = acts.messages.values().flatten().copied().collect();
        let (zoda, state) = publish(&bytes).map_err(text("the published data"))?;
        let h = Header {
            instance: at.instance,
            epoch: at.epoch,
            seq,
            prev_state: acts.pre.commitment(),
            post_state: self.node.state.commitment(),
            zoda,
            inbox: self.node.state.inbox,
            inbox_chain,
            exits_root: exit_tree(&at.instance, seq, &exits).0,
            exits_total: exits.iter().map(|e| e.amount).sum(),
            tip,
            trail: at.trail,
        };
        let a = Availability::open(&h, &bytes, &state).map_err(text("the samples"))?;
        Ok((h, exits, (h, a)))
    }

    fn judged(&self, operator: &Address, f: &Fault<Strip>) -> bool {
        judge(operator, &self.l1.roster.instance, |s| self.l1.settled.get(&s).copied(), strip_of, f)
    }

    /// Settle the batch, by its operator or in its place.
    fn close(&mut self, seq: u64, acts: &Actions) -> Result<(), String> {
        let (h, exits, strip) = self.header(seq, acts)?;
        let me = addr(&self.seat.key);
        let conduct = match self.rng.below(12) {
            0 => Conduct::Equivocates,
            1 => Conduct::IsAway,
            2 => Conduct::ServesABadStrip,
            3 => Conduct::BreaksAPromise,
            _ => Conduct::Honest,
        };
        let say = |k: &SigningKey, digest| {
            let p = Preconf { instance: h.instance, slot: h.tip.slot, seq, digest };
            (p, k.sign(&p.to_bytes()).to_bytes())
        };
        let truth = say(&self.seat.key, h.digest(&H));
        self.said.push(truth);
        let serve = |k: &SigningKey, s: Strip| Fault::ZodaStrip { signature: k.sign(&strip_bytes(&s)).to_bytes(), strip: s };
        ensure!(!self.judged(&me, &serve(&self.seat.key, strip.clone())), "a good strip convicted");
        self.accuse(&me, &truth, &strip)?;

        let quorum = self.seats.com.roster.quorum as usize;
        let cert = self.seats.certificate(&cert_message(&h.digest(&H)), 0..quorum);
        let few = self.seats.certificate(&cert_message(&h.digest(&H)), 0..quorum - 1);
        ensure!(self.l1.settle(&h, &few) == Err("no quorum"), "settled without a quorum");
        let early = Header { tip: Tip { slot: self.l1.slot + 1, ..h.tip }, ..h };
        let signed = self.seats.certificate(&cert_message(&early.digest(&H)), 0..quorum);
        ensure!(self.l1.settle(&early, &signed) == Err("no block of this chain"), "settled a block of a slot to come");
        match conduct {
            Conduct::Honest => self.l1.settle(&h, &cert).map_err(text("settlement"))?,
            Conduct::Equivocates => {
                let lie = say(&self.seat.key, [0xBB; 32]);
                ensure!(self.judged(&me, &Fault::Equivocation([truth, lie])), "an equivocation goes free");
                let block = |digest| {
                    let b = Block { instance: h.instance, slot: h.tip.slot, digest };
                    (b, self.seat.key.sign(&b.to_bytes()).to_bytes())
                };
                ensure!(self.judged(&me, &Fault::TwoBlocks([block(h.digest(&H)), block([0xBB; 32])])), "two blocks for a slot go free");
                self.out.equivocations += 1;
                self.convict()?;
                // The seat's successor settles what the committee certified: no promise of it is broken.
                self.l1.settle(&h, &cert).map_err(text("the successor's settlement"))?;
            }
            Conduct::IsAway => {
                // It is gone for as long as may be, and somebody else settles what the committee certified. Nothing it signed is evidence, so it keeps its bond.
                self.l1.slot += self.rng.below(100_000);
                self.l1.settle(&h, &cert).map_err(text("anyone's settlement"))?;
                self.accuse(&me, &truth, &strip)?;
                self.out.away += 1;
            }
            Conduct::BreaksAPromise => {
                // It said one thing, once, and settles another: what it said is evidence from then on, and what it settled is none.
                let f = Fault::BrokenPreconf(say(&self.seat.key, [0xBB; 32]));
                ensure!(!self.judged(&me, &f), "convicted before anything settled");
                self.l1.settle(&h, &cert).map_err(text("settlement"))?;
                ensure!(self.judged(&me, &f), "a broken promise goes free");
                ensure!(!self.judged(&me, &Fault::BrokenPreconf(truth)), "a kept promise convicted");
                self.out.broken_promises += 1;
                self.convict()?;
            }
            Conduct::ServesABadStrip => {
                let mut bad = strip.clone();
                let row = self.rng.below(bad.1.sample.x_rows.len() as u64) as usize;
                bad.1.sample.x_rows[row][0].0 ^= 1;
                ensure!(self.judged(&me, &serve(&self.seat.key, bad)), "a bad strip goes free");
                self.out.bad_strips += 1;
                self.l1.settle(&h, &cert).map_err(text("settlement"))?;
                self.convict()?;
            }
        }
        let settled = std::mem::take(&mut self.seat.promised);
        self.seat.desk.settled(settled);
        ensure!(self.l1.settle(&h, &cert) == Err("not the next batch") || self.l1.seq != seq + 1, "settled twice");
        for i in 0..exits.len() {
            self.l1.claim(&h, &exits, i).map_err(text("a claim"))?;
            self.out.exits_claimed += 1;
        }
        if !exits.is_empty() {
            ensure!(self.l1.claim(&h, &exits, 0) == Err("claimed"), "claimed twice");
        }
        let waiting: u64 = self.l1.queue[self.l1.inbox as usize..].iter().map(|d| d.amount).sum();
        let owed = i128::from(waiting + self.l1.owed) + net(&self.node.state.vault, NATIVE);
        ensure!(i128::from(self.l1.lamports) == owed, "L1 holds {} and owes {owed}", self.l1.lamports);
        self.out.batches += 1;
        Ok(())
    }

    /// The seat's bond burns, its finder is paid, and another operator with its own bond is seated.
    fn convict(&mut self) -> Result<(), String> {
        let b = self.seat.desk.bond;
        let (burnt, bounty) = b.slash();
        ensure!(burnt + bounty == b.bonded + b.unbonding && burnt >= 9 * bounty, "the slash's split");
        // Lean `covered_is_deterred`: what was promised is within the audit's share of what burns.
        ensure!(self.seat.desk.covered(), "a cheat worth its bond");
        (self.out.burnt, self.out.bounties) = (self.out.burnt + burnt, self.out.bounties + bounty);
        self.seat = Seat::new(self.operators);
        self.operators += 1;
        self.gated.clear();
        Ok(())
    }

    /// Evidence against an operator that did nothing wrong.
    fn accuse(&mut self, me: &Address, truth: &(Preconf, [u8; 64]), strip: &Strip) -> Result<(), String> {
        let liar = person(6, 1);
        let mut forged = *truth;
        forged.0.digest = [0xCC; 32];
        forged.1 = liar.sign(&forged.0.to_bytes()).to_bytes();
        let earlier = self.said.iter().rev().find(|p| p.0.seq != truth.0.seq).copied().unwrap_or(*truth);
        let mut bad = strip.clone();
        bad.1.sample.x_rows[0][0].0 ^= 1;
        let signature = liar.sign(&strip_bytes(&bad)).to_bytes();
        let made_up = [
            Fault::Equivocation([*truth, *truth]),
            Fault::Equivocation([*truth, forged]),
            Fault::Equivocation([*truth, earlier]),
            Fault::BrokenPreconf(*truth),
            Fault::BrokenPreconf(earlier),
            Fault::BrokenPreconf(forged),
            Fault::ZodaStrip { strip: bad, signature },
        ];
        for f in &made_up {
            ensure!(!self.judged(me, f), "an honest operator convicted by {f:?}");
            self.out.false_accusations += 1;
        }
        Ok(())
    }

    // --- Hand-offs ---

    fn hand_off(&mut self) -> Result<(), String> {
        let (now, f) = (self.l1.roster, self.cfg.members.1);
        // One member stays, the others are new.
        let mut keys = vec![self.seats.keys[0].clone()];
        keys.extend((1..self.cfg.members.0).map(|_| person(5, self.rng.next())));
        let next = roster(now.instance, now.epoch + 1, &keys, f, Some((&now, self.l1.closing)));
        let step = |next: Handoff, who: usize| Step { next, closing: self.l1.closing, cert: self.seats.certificate(&next.to_bytes(), 0..who) };
        let quorum = now.quorum as usize;
        let mut attacks = vec![
            step(next, quorum - 1),
            step(Handoff { quorum: 1, fault_bound: 0, ..next }, quorum),
            step(Handoff { prev_closing_batch: [7; 32], ..next }, quorum),
            step(Handoff { epoch: now.epoch + 2, ..next }, quorum),
            step(Handoff { prev_entry: [7; 32], ..next }, quorum),
        ];
        // One member's signature in three places.
        let mut echo = step(next, 1);
        let one = echo.cert.signatures[0];
        echo.cert.signatures.extend([one; 3]);
        attacks.push(echo);
        // A quorum of keys that are not the roster's.
        let mut others = step(next, quorum);
        others.cert = Certificate {
            members: keys.iter().map(addr).collect(),
            stakes: vec![],
            signatures: (0..quorum).map(|i| (i as u32, keys[i].sign(&next.to_bytes()).to_bytes())).collect(),
        };
        attacks.push(others);
        for (i, a) in attacks.iter().enumerate() {
            ensure!(follow(&now, std::slice::from_ref(a)).is_none(), "hand-off attack {i} is followed");
        }
        // A roster that names one key twice has fewer members than it says.
        let mut double = keys.clone();
        double[2] = double[1].clone();
        let twice = roster(now.instance, now.epoch + 1, &double, f, Some((&now, self.l1.closing)));
        let seqs = self.l1.seq..self.l1.seq + self.cfg.batches;
        ensure!(matches!(Seats::new(twice, double, seqs.start..seqs.start + 1, 1), Err(BlindError::Committee("a key named twice"))), "a key counted twice");
        self.out.handoff_attacks += attacks.len() as u64 + 1;

        let good = step(next, quorum);
        ensure!(follow(&now, std::slice::from_ref(&good)) == Some(next), "a hand-off");
        self.walk.push(good);
        self.seats = Seats::new(next, keys, seqs, self.cfg.bits).map_err(text("the next committee"))?;
        self.l1.roster = next;
        self.out.handoffs += 1;
        Ok(())
    }

    fn finish(mut self) -> Result<Outcome, String> {
        // A light client that has the first roster alone.
        let anchor = {
            let mut rng = Rng(self.cfg.seed);
            let keys: Vec<_> = (0..self.cfg.members.0).map(|_| person(5, rng.next())).collect();
            roster(self.l1.roster.instance, 0, &keys, self.cfg.members.1, None)
        };
        ensure!(follow(&anchor, &self.walk) == Some(self.l1.roster), "a light client's walk");
        if self.walk.len() > 1 {
            ensure!(follow(&anchor, &self.walk[1..]).is_none(), "a walk with a step left out");
        }
        ensure!(self.node.state.supply(NATIVE) == net(&self.node.state.vault, NATIVE), "lamports at the end");
        self.said.clear();
        Ok(self.out)
    }
}

#[cfg(test)]
#[path = "simulator_tests.rs"]
mod tests;
