// SPDX-License-Identifier: AGPL-3.0-or-later
//! An instance's life against L1, end to end: what `solana_squared demo` runs.
//!
//! Both vaults settle by proof. In the first the committee also runs the Solana kernel, checks the aggregate of
//! the wallet's ML-DSA-65 signatures, and verifies a child batch and its gate. The gate releases 2 SOL of 1,000
//! on a verdict backed by 10 SOL after the time to refute it. L1 checks the corresponding Step balances,
//! signatures and exits. It does not run the model or check the wallet aggregate. The second vault proves a
//! deposit, transfer and exit directly, with no kernel batch beside them.

use std::collections::BTreeMap;
use dsig_solana_wire::bridge_vault::Header;
use dsig_solana_wire::ledger_run::Crossing;
use std::path::Path;
use std::time::{Duration, Instant};

use dreggference_qwen_verify::WeightModelRoot24L;
use dreggference_qwen_verify::claim::{Ruling, Screen, evm_address};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
use dsig_solana_wire::semvm::machine::Refused;
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

use super::batch::{Availability, BatchProof, Node, Proposer, publish, published, receive};
use super::devnet::{Devnet, Spent, prove_step};
use super::operator::Certificate;
use super::evidence::{home, Address, BRIDGE_PROGRAM, Chain, Exit, Instruction, Proof, StepChain, StepProof, VkDesc, World, deposit_data, exit_data, message};
use super::pq_wallet::{Aggregate, Keyset, WALLET_CTX, strip};
use super::qwen_gate::{Config, Gate, GateKey, GateLeg, Move, OPTIMISTIC, Opening, Place, VALIDITY_PROOF, address_of, signer};
use super::step::claims::{ClaimBundle, key_of, vk_of};
use super::step::settle::{LightProof, crossings, header_of, light_verify};
use super::step::{Auth, Batch, Keys, Ledger, Moves, StepLeg, Transaction, Root, account, narrow, short, tx_of, wide};
use super::{Account, Action, Delta, Deposit, Digest, Leg, NATIVE, net, solana_key};
use crate::sbpf_zk_exec::cpi::{Programs, Reserved};
use crate::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID};

const SOL: u64 = 1_000_000_000;
const PROFILE: BinZkProfile = BinZkProfile::Standard128;

/// One line of the receipt: what, how long it took, and what it cost L1 where it cost anything.
#[derive(Clone, Debug)]
pub struct Line {
    pub what: String,
    pub took: Duration,
    pub units: Option<u64>,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub lines: Vec<Line>,
    /// What L1 paid out, by recipient.
    pub paid: Vec<(Address, u64)>,
    /// The state each vault holds at the end, and its operator's.
    pub states: Vec<(Digest, Digest)>,
    /// One completed L1 proof check per settled batch, in order.
    pub proof_checks: Vec<Spent>,
    /// Lamports credited to the Step fee balance by each settled batch.
    pub fees: Vec<u64>,
    /// Bytes of the light client's proof: samples, and path.
    pub light: (usize, usize),
}

struct Device {
    sk: ExpandedSigningKey<MlDsa65>,
    pk: Vec<u8>,
}

impl Device {
    fn new(n: u8) -> Self {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        Device { sk, pk }
    }

    fn sign(&self, m: &[u8]) -> Result<Vec<u8>, String> {
        Ok(self.sk.sign_deterministic(m, WALLET_CTX).map_err(|e| format!("{e:?}"))?.encode().as_slice().to_vec())
    }
}

fn why<E: std::fmt::Debug>(e: E) -> String {
    format!("{e:?}")
}

fn seed() -> Result<[u8; 32], String> {
    crate::fresh_zk_seed(b"solana-squared/lifecycle/v1", [0; 32]).map_err(why)
}

fn transfer(src: Address, signs: bool, dst: Address, amount: u64) -> Instruction {
    let data = [&2u32.to_le_bytes()[..], &amount.to_le_bytes()].concat();
    Instruction { program: SYSTEM_PROGRAM_ID, accounts: vec![(src, signs, true), (dst, false, true)], data }
}

fn lamports(delta: i64) -> Vec<Delta> {
    vec![Delta { asset: NATIVE, delta }]
}

fn address(k: &SigningKey) -> Address {
    k.verifying_key().to_bytes()
}

/// Send a transaction signed by `by`, with the legs `legs` makes for its message.
fn send(
    p: &mut Proposer<'_>, by: &SigningKey, nonce: u64, instructions: &[Instruction],
    legs: impl FnOnce(&Proposer<'_>, &[u8]) -> Result<Vec<Leg<Proof>>, String>,
) -> Result<(), String> {
    let m = message(p.chain(), nonce, &address(by), instructions);
    let legs = legs(p, &m)?;
    let signature = by.sign(&m).to_bytes();
    p.transaction(m, vec![signature], legs, seed()?).map_err(why)
}

// --- The child: a gate under a language model ---

/// The gate's address, where the child's ledger begins with it.
fn gate_address() -> Address {
    evm_address(&[0x5e; 20])
}

fn payee() -> Address {
    evm_address(&[0xa1; 20])
}

const FUNDER: Address = [0x46; 32];
const BROUGHT: u64 = 4_000 * SOL;
const RELEASED: u64 = 2 * SOL;
/// Slots a posted verdict waits to be refuted.
const WINDOW: u64 = 4;

struct GateRun<'a> {
    world: &'a World,
    b: Batch,
    key: GateKey,
    gate: Gate,
    at: Place,
    owner: &'a [Device],
    operator: &'a [Device],
    funder: Keys,
    proofs: Vec<Proof>,
    salt: u64,
}

impl GateRun<'_> {
    /// Make the move `m`: a transaction of the gate, and of the funder too when the move takes lamports in.
    fn go(&mut self, m: Move) -> Result<(), String> {
        let (after, flow) = self.gate.step(&self.key, &self.at, self.b.ledger().slot, &self.world.screens, &m)?;
        self.salt += 1;
        let (salt, key) = ([self.salt, 0, 0, 0], key_of(&gate_address()));
        let exits: Vec<Crossing> = flow.paid.iter().map(|(to, n)| Crossing::value(key_of(to), *n)).collect();
        let moved = flow.taken as i64 - exits.iter().map(|e| e.n as i64).sum::<i64>();
        let gate = (key, short(&after.commitment()), Moves::lamports(moved));
        let from = (flow.taken > 0).then(|| (key_of(&FUNDER), [1, 0, 0, 0], Moves::lamports(-moved)));
        let tx = tx_of(&salt, &exits, from.iter().map(|f| f.0).chain([key]));
        let mut legs = Vec::new();
        if let Some((k, c, n)) = from {
            let nonce = self.b.ledger().get(&k).and_then(Account::as_vk).ok_or("no funder")?.nonce;
            let s = self.funder.sign(nonce, &self.b.leg_digest(&tx, &k, &c, &n).ok_or("no funder")?).ok_or("the funder's keys are used up")?;
            legs.push(StepLeg { key: k, commitment: c, moves: n, auth: Auth::Signed(s) });
        }
        let usage = wide(&self.b.leg_digest(&tx, &gate.0, &gate.1, &gate.2).ok_or("no gate")?);
        let devices = if let Move::Post { .. } = m { self.operator } else { self.owner };
        let approval = match signer(&self.key, &m) {
            Some(_) => [2u8, 0].iter().map(|&i| Ok((i, devices[i as usize].sign(&usage)?))).collect::<Result<_, String>>()?,
            None => Vec::new(),
        };
        legs.push(StepLeg { key: gate.0, commitment: gate.1, moves: gate.2, auth: Auth::Claimed });
        self.b.transaction(&Transaction { salt, legs, exits, ..Transaction::default() }).map_err(why)?;
        let leg = GateLeg { key: self.key.clone(), before: self.gate.clone(), action: m, approval, opening: Opening::Salt(salt) };
        self.proofs.push(Proof::QwenGate(Box::new(leg)));
        self.gate = after;
        Ok(())
    }
}

// --- The run ---

struct Out<'a> {
    say: &'a mut dyn FnMut(&str),
    report: Report,
}

impl Out<'_> {
    fn line(&mut self, what: impl Into<String>, took: Duration, units: Option<u64>) {
        let what = what.into();
        let cost = units.map_or(String::new(), |u| format!("{u} units"));
        (self.say)(&format!("  {what:<72} {:>10} {cost:>16}", format!("{took:.2?}")));
        self.report.lines.push(Line { what, took, units });
    }

    fn title(&mut self, s: &str) {
        (self.say)(s);
    }

    fn time<T>(&mut self, what: &str, f: impl FnOnce() -> Result<T, String>) -> Result<T, String> {
        let t = Instant::now();
        let r = f().map_err(|e| format!("{what}: {e}"))?;
        self.line(what, t.elapsed(), None);
        Ok(r)
    }
}

/// Run all of it against the L1 program `so`, with the files of the workshop at `root`.
pub fn run(so: &[u8], root: &Path, say: &mut dyn FnMut(&str)) -> Result<Report, String> {
    let mut out = Out { say, report: Report::default() };
    with_kernel(so, root, &mut out)?;
    by_proof(so, root, &mut out)?;
    Ok(out.report)
}

fn with_kernel(so: &[u8], root: &Path, out: &mut Out<'_>) -> Result<(), String> {
    let fixture = |name: &str| {
        let path = root.join("dreggference/crates/dreggference-qwen-verify/tests/fixtures").join(name);
        std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
    };
    let (alice, bob) = (SigningKey::from_bytes(&[1; 32]), SigningKey::from_bytes(&[2; 32]));
    let above: Address = [0xAB; 32];

    out.title("wallet and child checked by the committee, payments proved to L1");
    // What every receiver knows.
    let mut w = World::default();
    let programs = Programs { deployed: Vec::new(), token: SPL_TOKEN_PROGRAM_ID, reserved: Reserved::runtime(), rent: crate::sbpf_zk_exec::cpi::RENT };
    let id = solana_key(&Devnet::vault_address());
    let chain = w.add(Chain { id, assets: Default::default(), bridged: Default::default(), programs, profile: PROFILE });
    // The child's key is of its code, its account's address is of the key, and its name is of the address.
    let child_at = |id| StepChain { id, profile: PROFILE, solana: None, floors: None };
    let step = VkDesc::Step(child_at([0; 50]).code(&w).ok_or("the child's code")?);
    let devices: Vec<Device> = (0x30..0x33).chain(0x40..0x49).map(Device::new).collect();
    let known: Vec<Digest> = devices.iter().map(|d| w.devices.add(&d.pk).ok_or("a device key")).collect::<Result<_, _>>()?;
    let keyset = |i: usize| Keyset { need: 2, devices: known[3 * i..3 * i + 3].to_vec() };
    let pq = VkDesc::PqWallet(keyset(0));
    let key = GateKey { owner: keyset(1), council: keyset(2), operator: keyset(3), lock: 6, review: 3, delay: 5 };
    let (model, policy) = w.screens.add(Screen::new(WeightModelRoot24L::from_bytes(&fixture("model_root.bin")?)?));

    let funder = Keys::new([0x46; 32]);
    let gate = Gate::new(
        Config { model, policy, classes: VALIDITY_PROOF | OPTIMISTIC, cap: 950 * SOL, audit_bps: 5_000, window: WINDOW, grace: 10, activates_at: 0 },
        vec![payee()],
    );
    let gated = account(&vk_of(&VkDesc::QwenGate(key.clone())), &short(&gate.commitment()));
    let mut kid = Ledger::genesis(vec![(key_of(&FUNDER), account(&funder.vk(), &[1, 0, 0, 0])), (key_of(&gate_address()), gated)], &[]).map_err(why)?;
    let made = |vk: &Digest, commitment: &Digest| -> Address { home(vk, None, commitment, 0)[..32].try_into().expect("32 bytes") };
    let (wallet, child) = (made(&pq.digest(), &[1; 50]), made(&step.digest(), &kid.commitment()));
    let of = child_at(w.chains[&chain].child_id(&solana_key(&child)));
    w.add_step(of);
    let mut node = Node::new(&w, chain, Vec::new())?;
    let mut backing = Backing::new([address(&alice), address(&bob), wallet, child, payee()], node.state.commitment())?;

    // The room key comes from this batch. Check the anticipated deposit against the actual L1 queue before settlement.
    let amount = 5_000 * SOL;
    let mut p = node.propose(&w, vec![Deposit::value(amount, solana_key(&address(&alice)))]);
    let kept = std::cell::RefCell::new(Vec::new());
    out.time("L2 batch 1: a transfer, a wallet made, paid and paying", || {
        p.act(Action::Deposit).map_err(why)?;
        for vk in [pq.digest(), step.digest()] {
            p.act(Action::Register(vk)).map_err(why)?;
        }
        let create = |vk, commitment| Action::Create { vk, floor: None, commitment, number: 0, admission: None };
        p.act(create(pq.digest(), [1; 50])).map_err(why)?;
        p.act(create(step.digest(), kid.commitment())).map_err(why)?;
        send(&mut p, &alice, 0, &[transfer(address(&alice), true, address(&bob), SOL)], |_, _| Ok(Vec::new()))?;
        let pays = |p: &Proposer<'_>, m: &[u8], after: Digest, delta: i64| -> Result<Vec<Leg<Proof>>, String> {
            let st = p.leg_statement(m, solana_key(&wallet), after, lamports(delta)).ok_or("no wallet")?;
            let mut approval = Vec::new();
            for i in [0u8, 1] {
                let d = &devices[i as usize];
                let (c, s) = strip(&d.pk, &st.digest(), &d.sign(&st.digest())?).ok_or("a signature the aggregate does not take")?;
                kept.borrow_mut().push(s);
                approval.push((i, c));
            }
            Ok(vec![Leg { skip: 0, key: solana_key(&wallet), commitment: after, deltas: lamports(delta), proof: Proof::PqStripped { desc: pq.clone(), approval } }])
        };
        let n = 3 * SOL;
        send(&mut p, &alice, 1, &[transfer(address(&alice), true, wallet, n)], |p, m| pays(p, m, [2; 50], n as i64))?;
        send(&mut p, &bob, 2, &[transfer(wallet, false, address(&bob), SOL)], |p, m| pays(p, m, [3; 50], -(SOL as i64)))
    })?;
    let mut batch = p.finish();
    let claims = batch.claims(&w, &w.chains[&chain]).map_err(why)?;
    let what = format!("{} ML-DSA-65 signatures out of the batch, one proof in", claims.len());
    batch.pq = Some(out.time(&what, || Aggregate::prove(&w.devices, &claims, &kept.borrow(), seed()?))?);
    let first = backing.payments(root, &w, &node, &batch, out)?;
    let t = Instant::now();
    let mut l = Devnet::open_step(so, &backing.of, &backing.ledger, &first.key)?;
    let units = l.deposit(amount, &address(&alice))?;
    out.line("L1: vault opened, operator bonded, 5,000 SOL deposited", t.elapsed(), Some(units));
    first.settle(&mut l, &backing.ledger, out)?;
    backing.ledger = first.after;
    backing.kernel = node.state.commitment();

    // The child's batch.
    let mut b = Batch::new(of.instance(), &kid);
    // Alice pays it in above, so she is who has it back.
    b.deposit_back(key_of(&FUNDER), BROUGHT, key_of(&address(&alice))).map_err(why)?;
    let at = Place { ledger: address_of(&of.id)?, gate: gate_address() };
    let mut g = GateRun { world: &w, b, key, gate, at, owner: &devices[3..6], operator: &devices[9..12], funder, proofs: Vec::new(), salt: 0 };
    out.time("L3 child: a gate of 1,000 SOL, 2 released on a verdict with 10 SOL behind it", || {
        g.go(Move::Fund { amount: 1_000 * SOL })?;
        g.go(Move::Bond { amount: 10 * SOL })?;
        g.go(Move::Queue { recipient: payee(), amount: RELEASED })?;
        g.go(Move::Post { id: 1, ruling: Ruling::Clean })?;
        (0..WINDOW).for_each(|_| g.b.tick());
        g.go(Move::Mature { id: 1 })
    })?;
    let (b, proofs) = (g.b, g.proofs);
    let (z, after) = out.time("L3 batch proved", || b.prove(PROFILE, seed()?).map_err(why))?;
    kid = after;

    // Batch 2: the parent takes the child's proof, and bob leaves with what he has.
    let mut p = node.propose(&w, Vec::new());
    let what = format!("L2 batch 2: the child's {} actions settled by its {} B proof", z.acts, z.proof.byte_len());
    out.time(&what, || {
        let into = Instruction {
            program: BRIDGE_PROGRAM,
            accounts: vec![(address(&alice), true, true), (child, false, true)],
            data: deposit_data(BROUGHT, &solana_key(&FUNDER)),
        };
        send(&mut p, &alice, 3, &[into, transfer(child, false, payee(), RELEASED)], |_, m| {
            let claims = ClaimBundle { proofs, pq: None };
            let proof = Proof::Step(Box::new(StepProof { chain: of.code(&w).ok_or("the child's code")?, message: m.to_vec(), called: Vec::new(), batch: z, claims, l1_proof: None }));
            Ok(vec![Leg { skip: 0, key: solana_key(&child), commitment: kid.commitment(), deltas: lamports((BROUGHT - RELEASED) as i64), proof }])
        })?;
        let leave = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(address(&bob), true, true)], data: exit_data(SOL, &above) };
        send(&mut p, &bob, 4, &[leave], |_, _| Ok(Vec::new()))
    })?;
    let batch = p.finish();
    let second = backing.payments(root, &w, &node, &batch, out)?;
    let (header, cert, availability) = second.settle(&mut l, &backing.ledger, out)?;

    // Open the payee under the very header L1 settled. Its Step account names the kernel
    // account (including its data) and holds the same two SOL.
    let key = key_of(&payee());
    let light = LightProof { walk: Vec::new(), header, cert, availability, opening: second.after.open(&key) };
    let a = node.state.accounts.get(&wide(&key)).map_err(why)?.ok_or("missing payee")?;
    let paid = second.after.get(&key).ok_or("missing Step payee")?;
    if !matches!(a, Account::Svm { lamports, .. } if *lamports == RELEASED)
        || balance(paid) != RELEASED as i128 || paid.as_vk().map(|v| v.commitment) != Some(wide(&receipt(&node.state.commitment(), a)))
    {
        return Err("the gate's payee was not paid".into());
    }
    let mut took = Duration::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        light_verify(l.roster(), &light, &key, paid).map_err(why)?;
        took = took.min(t.elapsed());
    }
    if light_verify(l.roster(), &light, &key_of(&child), paid).is_ok() {
        return Err("the payee opening also verified for the child".into());
    }
    out.report.light = (light.availability.sample.byte_len(), light.opening.byte_len());
    let what = format!("light client: payee's 2 SOL, 144 B header, {} B samples, {} B path", out.report.light.0, out.report.light.1);
    out.line(what, took, None);
    out.report.states.push((l.state(), second.after.commitment()));
    Ok(())
}

/// The L1 proof checks Step signatures, the exact flows and the resulting balances.
/// The committee checks the kernel computation, including each wallet and child proof.
/// Each touched Step account commits to its kernel account and the full kernel root.
fn receipt(state: &Digest, account: &Account) -> Root {
    key_of(&HostKeccak256.keccak256_slices(&[b"solana-squared/receipt/v1", state, &account.to_bytes()]))
}

fn balance(a: &Account) -> i128 {
    net(&a.holds(), NATIVE)
}

struct Backing {
    of: StepChain,
    ledger: Ledger,
    keys: BTreeMap<Root, Keys>,
    kernel: Digest,
}

impl Backing {
    fn new(holders: [Address; 5], kernel: Digest) -> Result<Self, String> {
        let of = StepChain { id: solana_key(&Devnet::vault_address()), profile: PROFILE, solana: None, floors: None };
        let keys: BTreeMap<_, _> = holders.into_iter().enumerate().map(|(i, k)| (key_of(&k), Keys::new([30 + i as u8; 32]))).collect();
        let accounts = keys.iter().map(|(k, v)| (*k, account(&v.vk(), &[0; 4]))).collect();
        Ok(Self { of, ledger: Ledger::genesis(accounts, &[]).map_err(why)?, keys, kernel })
    }

    /// Re-execute the proposed batch against the last accepted kernel root before signing
    /// any Step leg. The deposit has already increased the Step balance when computing deltas.
    fn payments(&self, root: &Path, w: &World, node: &Node, batch: &BatchProof, out: &mut Out<'_>) -> Result<Payments, String> {
        let got = out.time("committee: verify the kernel batch and all its proofs", || {
            receive(w, &w.chains[&node.chain], batch, &self.kernel).map_err(why)
        })?;
        let post = got.post.commitment();
        if post != node.state.commitment() {
            return Err("the receiver and operator disagree on the kernel state".into());
        }
        let mut b = Batch::new(self.of.instance(), &self.ledger);
        for d in &batch.deposits {
            b.deposit_back(short(&d.to), d.amount, key_of(&d.back)).map_err(why)?;
        }
        let exits: Vec<_> = got.exits.iter().map(Exit::crossing).collect();
        let salt = key_of(&HostKeccak256.keccak256_slices(&[b"solana-squared/payments/v1", &self.kernel, &post]));
        let tx = tx_of(&salt, &exits, batch.after.keys().map(short));
        let mut legs = Vec::new();
        for (address, a) in &batch.after {
            let key = narrow(address).ok_or("a kernel account outside the Step address space")?;
            let holder = self.keys.get(&key).ok_or("no Step holder for this kernel account")?;
            let before = b.ledger().get(&key).ok_or("missing Step balance")?;
            let nonce = before.as_vk().ok_or("no holder key")?.nonce;
            let moves = Moves::lamports((balance(a) - balance(before)).try_into().map_err(why)?);
            let commitment = receipt(&post, a);
            let usage = b.leg_digest(&tx, &key, &commitment, &moves).ok_or("no Step account")?;
            let auth = Auth::Signed(holder.sign(nonce, &usage).ok_or("used up")?);
            legs.push(StepLeg { key, commitment, moves, auth });
        }
        // The kernel already debited the message payers. Credit the same fees once in
        // the Step transaction so its signed legs, exits and fee balance together.
        let fee = got.post.fees.checked_sub(batch.pre.fees).ok_or("unexpected fee withdrawal")?;
        b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() }).map_err(why)?;
        let ledger = b.ledger();
        if ledger.fees != got.post.fees || ledger.inbox != got.post.inbox || i128::from(ledger.vault) != net(&got.post.vault, NATIVE) {
            return Err("Step fees, inbox or vault balance differ from the kernel".into());
        }
        for (k, a) in &batch.after {
            let actual = b.ledger().get(&short(k)).ok_or("missing payment")?;
            if balance(actual) != balance(a) || actual.as_vk().map(|v| v.commitment) != Some(wide(&receipt(&post, a))) {
                return Err("the payment does not match its kernel account".into());
            }
        }
        let mut payment = Payments::prove(root, "large", b, out)?;
        payment.data.extend(published(batch));
        Ok(payment)
    }
}

/// A batch without outstanding claims. Retain the exact advice, entries and exits proved
/// so the first proof can supply the key before any money is put into the vault.
struct Payments {
    key: Vec<u64>,
    book: Vec<u64>,
    words: Vec<u64>,
    data: Vec<u8>,
    step_len: usize,
    pre: Digest,
    after: Ledger,
    deposits: Vec<Crossing>,
    exits: Vec<Exit>,
}

impl Payments {
    fn prove(root: &Path, name: &str, batch: Batch, out: &mut Out<'_>) -> Result<Self, String> {
        if !batch.claims().is_empty() {
            return Err("payments require a proof with no outstanding claims".into());
        }
        let data = batch.published();
        let deposits = batch.deposits().to_vec();
        let exits = batch.exits().iter().map(Exit::of).collect();
        let (proof, programs, after) = out.time("Step payments proved for L1 (transparent, Common128)", || {
            prove_step(&root.join("panzk/crates/panzk-zkvm/artifacts"), name, batch)
        })?;
        let key = proof.key(&programs).map_err(why)?;
        let words = proof.words().map_err(why)?;
        Ok(Self { key, book: programs.book, words, step_len: data.len(), data, pre: wide(&proof.statement.pre_root), after, deposits, exits })
    }

    fn settle(&self, l: &mut Devnet, before: &Ledger, out: &mut Out<'_>) -> Result<(Header, Certificate, Availability), String> {
        let at = l.place();
        if self.pre != before.commitment() || l.state() != self.pre || l.inbox() != before.inbox || crossings(&l.queue()).map_err(why)? != self.deposits {
            return Err("the payment proof does not start at this vault and queue".into());
        }
        let mut replay = before.clone();
        replay.replay(&self.data[..self.step_len]).map_err(why)?;
        if replay.commitment() != self.after.commitment() {
            return Err("published Step payments give another state".into());
        }
        let (zoda, state) = publish(&self.data).map_err(why)?;
        let h = header_of(&at, before.inbox, &self.pre, &self.after.commitment(), &self.deposits, &self.exits, zoda).map_err(why)?;
        let availability = Availability::open(&h, &self.data, &state).map_err(why)?;
        if !availability.binds(&h, &self.data) {
            return Err("the header does not bind the batch".into());
        }
        let t = Instant::now();
        let ((sealed, uploads), (book, more)) = (l.seal(&self.key)?, l.seal(&self.book)?);
        if uploads + more > 0 {
            let bytes = 8 * (self.key.len() + self.book.len());
            out.line(format!("L1: verifier and rows sealed, {bytes} B in {} transactions", uploads + more), t.elapsed(), None);
        }
        let t = Instant::now();
        let (check, spent) = l.check(&self.key, &sealed, &book, &self.words)?;
        let what = format!("L1: {} B proof checked in {} calls, at most {} units each", 8 * self.words.len(), spent.calls, spent.most);
        out.line(what, t.elapsed(), Some(spent.units));
        let digest = Devnet::key_digest(&self.key);
        let exits: Vec<_> = self.exits.iter().map(Exit::crossing).collect();
        let units = l.flows(&check, &self.deposits, &exits)?;
        // The same key is present, but the execution name commits to the entire list.
        let err = l.settle_check(&check, &[digest, digest], None).err().ok_or("accepted another execution name")?;
        if err != format!("InstructionError(0, Custom({}))", Refused::Key as u32) {
            return Err(format!("unexpected execution refusal: {err}"));
        }
        let units = units + l.settle_check(&check, &[digest], None)?;
        let mut wrong = h;
        wrong.post_state[0] ^= 1;
        let mut foreign = h;
        foreign.instance[0] ^= 1;
        for (header, shown, reason) in [
            (h, None, "InvalidInstructionData"),
            (wrong, Some(check), "MissingRequiredSignature"),
            (foreign, Some(check), "InvalidAccountData"),
        ] {
            let cert = l.certificate(&header, &[0, 1, 2, 3]);
            let result = l.settle(&header, &cert, true, shown);
            if result != Err(format!("InstructionError(1, {reason})")) || l.frontier() != (at.seq, before.inbox, self.pre) {
                return Err(format!("unexpected result for an invalid settlement ({reason}): {result:?}"));
            }
        }
        (out.say)("  L1 refused a different execution, a certificate alone, a false state and another vault");
        let cert = l.certificate(&h, &[0, 1, 2]);
        let t = Instant::now();
        let units = units + l.settle(&h, &cert, true, Some(check))?;
        if l.frontier() != (at.seq + 1, self.after.inbox, self.after.commitment()) {
            return Err("L1 did not settle these payments".into());
        }
        let fee = self.after.fees.checked_sub(before.fees).ok_or("unexpected Step fee withdrawal")?;
        out.line(format!("L1: batch {} settled by its proof, {fee} lamports in fees", at.seq), t.elapsed(), Some(units));
        out.report.fees.push(fee);
        out.report.proof_checks.push(spent);
        pay(l, &h, &self.exits, out)?;
        Ok((h, cert, availability))
    }
}

fn pay(l: &mut Devnet, h: &Header, exits: &[Exit], out: &mut Out<'_>) -> Result<(), String> {
    for (i, e) in exits.iter().enumerate() {
        let t = Instant::now();
        let (paid, units) = l.claim_payment(h, exits, i)?;
        out.report.paid.push((e.recipient, paid));
        out.line(format!("L1: an exit of {} lamports claimed", e.amount), t.elapsed(), Some(units));
    }
    Ok(())
}

fn by_proof(so: &[u8], root: &Path, out: &mut Out<'_>) -> Result<(), String> {
    out.title("a step ledger's batch, settled by its proof on L1");
    let of = StepChain { id: solana_key(&Devnet::vault_address()), profile: PROFILE, solana: None, floors: None };
    let (a, b, to): (Address, Address, Address) = ([0xA1; 32], [0xB2; 32], [0xAC; 32]);
    let keys = [21, 22].map(|n| Keys::new([n; 32]));
    let accounts = [a, b].iter().zip(&keys).map(|(k, v)| (key_of(k), account(&v.vk(), &[1, 0, 0, 0]))).collect();
    let genesis = Ledger::genesis(accounts, &[]).map_err(why)?;

    // 0.02 SOL in, a transfer, and an exit.
    let (brought, leaves) = (20_000_000, 1_000_000);
    let mut batch = Batch::new(of.instance(), &genesis);
    batch.deposit(key_of(&a), brought).map_err(why)?;
    let mut run = |salt: u64, moves: &[(usize, i64)], exits: Vec<Crossing>| -> Result<(), String> {
        let (salt, at) = ([salt, 7, 0, 0], |i: usize| key_of(&[a, b][i]));
        let tx = tx_of(&salt, &exits, moves.iter().map(|m| at(m.0)));
        let mut legs = Vec::new();
        for &(i, n) in moves {
            let (key, commitment, moves) = (at(i), [salt[0], 1, 0, 0], Moves::lamports(n));
            let nonce = batch.ledger().get(&key).and_then(Account::as_vk).ok_or("no account")?.nonce;
            let s = keys[i].sign(nonce, &batch.leg_digest(&tx, &key, &commitment, &moves).ok_or("no account")?).ok_or("used up")?;
            legs.push(StepLeg { key, commitment, moves, auth: Auth::Signed(s) });
        }
        batch.transaction(&Transaction { salt, legs, exits, ..Transaction::default() }).map_err(why)
    };
    run(1, &[(0, -1_000), (1, 1_000)], Vec::new())?;
    run(2, &[(0, -(leaves as i64))], vec![Crossing::value(key_of(&to), leaves)])?;
    let payment = Payments::prove(root, "small", batch, out)?;
    let mut l = Devnet::open_step(so, &of, &genesis, &payment.key)?;
    l.airdrop(&to, 1_000_000)?;
    l.deposit(brought, &a)?;
    payment.settle(&mut l, &genesis, out)?;
    out.report.states.push((l.state(), payment.after.commitment()));
    Ok(())
}
