// SPDX-License-Identifier: AGPL-3.0-or-later
//! An instance's life against L1, end to end: what `solana_squared demo` runs.
//!
//! [`run`] has two vaults, one for each way L1 takes a batch.
//!
//! * **By its committee.** An instance of the kernel ([`super::batch`]) takes lamports in from L1, moves them between Solana
//!   accounts by the System program's rule, and keeps a wallet of three ML-DSA-65 devices whose signatures one proof a batch
//!   stands for. A child of it is a step ledger, whose batch is one proof to its parent. In the child a gate under a language model holds
//!   1,000 SOL and releases 2 of them on a verdict its operator posted, once the time to refute it has passed, with 10 SOL of the operator's behind it. (A
//!   receipt of the model names the ledger it is for, and a child's name is of its account, so the recorded one is for another: `solana_squared_qwen24l_gate` checks it.)
//! * **By its proof.** L1 checks the proof of a step ledger's batch itself, call by call, and the committee's signatures alone
//!   would not settle it.

use dsig_solana_wire::ledger_run::Crossing;
use std::path::Path;
use std::time::{Duration, Instant};

use dreggference_qwen_verify::WeightModelRoot24L;
use dreggference_qwen_verify::claim::{Ruling, Screen, evm_address};
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::semvm::settle;
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

use super::batch::{LightProof, Node, Proposer, Settled, light_verify, publish};
use super::devnet::Devnet;
use super::evidence::{home, Address, BRIDGE_PROGRAM, Chain, Exit, Instruction, Proof, StepChain, StepProof, VkDesc, World, deposit_data, exit_data, message};
use super::pq_wallet::{Aggregate, Keyset, WALLET_CTX, strip};
use super::qwen_gate::{Config, Gate, GateKey, GateLeg, Move, OPTIMISTIC, Opening, Place, VALIDITY_PROOF, address_of, signer};
use super::step::claims::{ClaimBundle, key_of, vk_of};
use super::step::l1::{self as l1_proof, Opening1, ROOMS};
use super::step::settle::header_of;
use super::step::{Auth, Batch, Keys, Ledger, Moves, StepLeg, Transaction, account, short, tx_of, wide};
use super::{Account, Action, Delta, Deposit, Digest, Leg, NATIVE, solana_key};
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
    by_committee(so, root, &mut out)?;
    by_proof(so, root, &mut out)?;
    Ok(out.report)
}

fn by_committee(so: &[u8], root: &Path, out: &mut Out<'_>) -> Result<(), String> {
    let fixture = |name: &str| {
        let path = root.join("dreggference/crates/dreggference-qwen-verify/tests/fixtures").join(name);
        std::fs::read(&path).map_err(|e| format!("{}: {e}", path.display()))
    };
    let (alice, bob) = (SigningKey::from_bytes(&[1; 32]), SigningKey::from_bytes(&[2; 32]));
    let above: Address = [0xAB; 32];

    out.title("an instance, its wallet and its child, settled by the committee");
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
    let t = Instant::now();
    let mut l = Devnet::open(so, &node.state.commitment(), [0; 32])?;
    let units = l.deposit(5_000 * SOL, &address(&alice))?;
    out.line("L1: vault opened, operator bonded, 5,000 SOL deposited", t.elapsed(), Some(units));

    // Batch 1.
    let mut p = node.propose(&w, l.queue());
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
    settle_kernel(&w, &chain, &mut l, batch, out)?;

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
    let (s, cert) = settle_kernel(&w, &chain, &mut l, batch, out)?;

    // A light client.
    let k = solana_key(&payee());
    let light = LightProof {
        walk: Vec::new(),
        header: s.header,
        cert,
        availability: s.availability,
        state: node.state.header(),
        path: node.state.accounts.tree().prune([&k]).to_bytes(),
    };
    let account = node.state.accounts.get(&k).map_err(why)?.cloned();
    if !matches!(account, Some(Account::Svm { lamports: RELEASED, .. })) {
        return Err("the gate's payee was not paid".into());
    }
    let mut took = Duration::MAX;
    for _ in 0..5 {
        let t = Instant::now();
        light_verify(l.roster(), &light, &k, account.as_ref()).map_err(why)?;
        took = took.min(t.elapsed());
    }
    out.report.light = (light.availability.sample.byte_len(), light.path.len());
    let what = format!("light client: payee's 2 SOL, 144 B header, {} B samples, {} B path", out.report.light.0, out.report.light.1);
    out.line(what, took, None);
    out.report.states.push((l.state(), node.state.commitment()));
    Ok(())
}

/// Publish a batch of the kernel, have a member check it, settle it on L1 and pay its exits.
fn settle_kernel(
    w: &World, chain: &Digest, l: &mut Devnet, batch: super::batch::BatchProof, out: &mut Out<'_>,
) -> Result<(Settled, super::operator::Certificate), String> {
    let (at, chain) = (l.place(), &w.chains[chain]);
    let (s, got) = Settled::new(w, chain, &at, batch).map_err(why)?;
    out.time("a committee member's whole check", || s.verify(w, chain, &at, &l.state()).map(|_| ()).map_err(why))?;
    let cert = l.certificate(&s.header, &[0, 1, 2]);
    let t = Instant::now();
    let units = l.settle(&s.header, &cert, true, None)?;
    out.line(format!("L1: batch {} settled on 3 of 4 signatures", at.seq), t.elapsed(), Some(units));
    pay(l, &s.header, &got.exits, out)?;
    Ok((s, cert))
}

fn pay(l: &mut Devnet, h: &dsig_solana_wire::bridge_vault::Header, exits: &[Exit], out: &mut Out<'_>) -> Result<(), String> {
    for (i, e) in exits.iter().enumerate() {
        let (had, t) = (l.lamports(&e.recipient), Instant::now());
        let units = l.claim(h, exits, i)?;
        out.report.paid.push((e.recipient, l.lamports(&e.recipient) - had));
        out.line(format!("L1: an exit of {} lamports claimed", e.amount), t.elapsed(), Some(units));
    }
    Ok(())
}

fn by_proof(so: &[u8], root: &Path, out: &mut Out<'_>) -> Result<(), String> {
    out.title("a step ledger's batch, settled by its proof on L1");
    let name = "small";
    let programs = l1_proof::Programs::read(&root.join("panzk/crates/panzk-zkvm/artifacts/sem_vm/solana_squared_l1"), name)?;
    let room = ROOMS.iter().find(|r| r.0 == name).ok_or("the room")?.1.counts().map_err(why)?;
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
    let data = batch.published();
    let (proof, after) = out.time("batch of 3 actions proved for L1 (transparent, Common128)", || batch.prove_l1(Opening1::COMMON, &room, seed()?).map_err(why))?;
    let (words, key) = (proof.words().map_err(why)?, proof.key(&programs).map_err(why)?);

    // The vault's name has the key's digest: the committee cannot settle anything else.
    let digest = Devnet::key_digest(&key);
    let mut l = Devnet::open(so, &genesis.commitment(), settle::name(&HostKeccak256, &of.instance(), &digest))?;
    l.airdrop(&to, 1_000_000)?;
    l.deposit(brought, &a)?;
    let t = Instant::now();
    let ((sealed, uploads), (book, more)) = (l.seal(&key)?, l.seal(&programs.book)?);
    let bytes = 8 * (key.len() + programs.book.len());
    out.line(format!("L1: the key and its circuits' rows sealed once, {bytes} B in {} transactions", uploads + more), t.elapsed(), None);
    let t = Instant::now();
    let (check, spent) = l.check(&key, &sealed, &book, &words)?;
    let what = format!("L1: the {} B proof checked in {} calls, at most {} units each", 8 * words.len(), spent.calls, spent.most);
    out.line(what, t.elapsed(), Some(spent.units));
    let (deposits, exits) = ([Deposit::value(brought, solana_key(&a))], [Exit::pay(to, leaves)]);
    let units = l.tell(&check, &[deposits[0].crossing().expect("32 bytes")], &[Crossing::value(key_of(&to), leaves)], &[digest])?;
    let (at, zoda) = (l.place(), publish(&data).map_err(why)?.0);
    let h = header_of(&at, l.inbox(), &genesis.commitment(), &after.commitment(), &[deposits[0].crossing().expect("32 bytes")], &exits, zoda).map_err(why)?;
    // The same header with a state the proof does not leave, signed by all four.
    let mut false_header = h;
    false_header.post_state[0] ^= 1;
    let cert = l.certificate(&false_header, &[0, 1, 2, 3]);
    if l.settle(&false_header, &cert, true, Some(check)).is_ok() {
        return Err("L1 took a state its check does not show".into());
    }
    (out.say)("  L1: a false state signed by all four members, refused");
    let t = Instant::now();
    let units = units + l.settle(&h, &l.certificate(&h, &[0, 1, 2]), true, Some(check))?;
    out.line("L1: batch 0 settled by its proof", t.elapsed(), Some(units));
    pay(&mut l, &h, &exits, out)?;
    out.report.states.push((l.state(), after.commitment()));
    Ok(())
}
