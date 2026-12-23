// SPDX-License-Identifier: AGPL-3.0-or-later
//! Qualification of SolanaSquared: the protocol under people who cheat, and what each part of a realistic mix costs.
//!
//!     cargo run --profile measure -p panzk-zkvm --example qualify_solana_squared -- <part> [arguments]
//!
//! * `simulate [first seed] [seeds]`: `solana_squared::simulator` with mainnet's token program run as bytecode;
//! * `blind`: the committee at 4, 16 and 64 members: keys, sealing, votes, certificates, releases, openings;
//! * `votes`: a quorum's ML-DSA-65 signatures against one proof of them, and where the proof becomes the shorter;
//! * `published`: the 144-byte header, its sample and the light client's check, by the size of a batch;
//! * `runs`: a transfer by conservation steps and a swap by two runs of the token program, proved and checked;
//! * `proofs [times]`: the proof of one run alone: a transfer by the token program, and a router's quotes, without and with
//!   the token transfer it invokes;
//! * `batch [large|huge] [gpu]`: a batch of the step ledger as one hiding proof, and as the proof that L1 checks, over `GF(2^192)` and
//!   `GF(2^320)`; with `gpu`, made on the Vulkan device (a build with `--features vulkan`), each twice: the first compiles pipelines;
//! * `cost <L1 units> <L1 transactions> <actions> <USD a SOL>`: the mix, priced;
//! * `spans <USD a SOL>`: a batch or a span settled by its proof, by its length and by the proof's field, against what its actions pay.
//!
//! Each part prints rows of `name<TAB>value`. `cost` takes what L1 spent from the LiteSVM tests of `solana_squared_e2e`, which run the
//! vault's program; nothing here guesses it. Times are of one machine; bytes, bits and units are not.

use std::collections::BTreeMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_binfield::{BinExt, BinExt192, BinZkProfile};
use dsig_solana_wire::bridge_vault::{Handoff, members_root, two_thirds_rule};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};
use panzk_zkvm::sbpf_zk_exec::cpi::{self, Program, Programs, Reserved};
use panzk_zkvm::sbpf_zk_exec::{SBPF_MM_HEAP_START as HEAP, SBPF_MM_RODATA_START as RODATA, SbpfVersion, SbpfShardInput, SbpfSysCfg, execute_sparse_run, insn, pinned_sbpf_zk_exec_sparse_program, sbpf_raw, syscall_number};
use panzk_zkvm::sem_vm::{SemField, SemTileCounts};
use panzk_zkvm::solana_slot::account_proof::AccountInfoSnapshot;
use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, STEP_BITS, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::batch::{Availability, Node, publish};
use panzk_zkvm::solana_squared::blind_seq::{Ballot, BlindBatch, Certificate, Committee, Lane, Member, Payload, Phase, SealedOrder, seal};
use panzk_zkvm::solana_squared::economics::{Usage, quote, share, trace_bits};
use panzk_zkvm::solana_squared::evidence::{Address, Chain, Instruction, Proof, World, message};
use panzk_zkvm::solana_squared::pq_wallet::{Aggregate, SigClaim, WALLET_CTX, strip};
use panzk_zkvm::solana_squared::simulator::{self, Devices, PRICES};
use panzk_zkvm::solana_squared::step::l1::{Opening1, ROOMS};
use panzk_zkvm::solana_squared::step::{Auth, Batch, Keys, Ledger, Moves, Root, StepLeg, Transaction, account, step_book, tx_of, verify_batch_zk};
use panzk_zkvm::solana_squared::{Action, Deposit, Digest, Evidence, NATIVE, solana_key};
use solana_program_runtime::solana_sbpf::{elf::Executable, program::BuiltinProgram, vm::Config};

// The provers' tables from one pool, as the `solana_squared` program has them (`dsig_field::huge_alloc`).
dsig_field::huge_pages_allocator!();

fn row(name: impl std::fmt::Display, value: impl std::fmt::Debug) {
    println!("{name}\t{value:?}");
}

fn once<R>(f: impl FnOnce() -> R) -> (Duration, R) {
    let t = Instant::now();
    let r = f();
    (t.elapsed(), r)
}

/// The least of `n` runs of `f`, and the last result.
fn least<R>(n: usize, mut f: impl FnMut() -> R) -> (Duration, R) {
    let mut best = Duration::MAX;
    let mut out = None;
    for _ in 0..n {
        let t = Instant::now();
        let r = std::hint::black_box(f());
        best = best.min(t.elapsed());
        out = Some(r);
    }
    (best, out.expect("a run"))
}

/// Mainnet's token program as the runtime's loader leaves it, calls relative.
fn token_program() -> Program {
    let root = std::env::var("WORKSHOP_ROOT").unwrap_or_else(|_| concat!(env!("CARGO_MANIFEST_DIR"), "/../../..").into());
    let elf = std::fs::read(format!("{root}/solana-lift/programs/spl_token.so")).expect("solana-lift/programs/spl_token.so");
    type Ctx = solana_program_runtime::invoke_context::InvokeContext<'static, 'static>;
    let loader = BuiltinProgram::<Ctx>::new_loader(Config { optimize_rodata: false, ..Config::default() });
    let exe = Executable::<Ctx>::load(&elf, Arc::new(loader)).expect("an ELF the loader takes");
    let call = |(pc, w): (usize, &[u8])| {
        let (w, imm) = (u64::from_le_bytes(w.try_into().unwrap()), u32::from_le_bytes(w[4..].try_into().unwrap()));
        match exe.get_function_registry().lookup_by_key(imm) {
            _ if w as u8 != 0x85 => w,
            Some((_, target)) => sbpf_raw(0x85, 0, 1, 0, target as i32 - pc as i32 - 1),
            None => sbpf_raw(0x85, 0, 0, 0, imm as i32),
        }
    };
    let code = exe.get_text_bytes().1.chunks_exact(8).enumerate().map(call).collect();
    Program::new(SbpfVersion::V0, code, exe.get_entrypoint_instruction_offset(), exe.get_ro_section().to_vec())
}

struct Device(ExpandedSigningKey<MlDsa65>, Vec<u8>);

impl Device {
    fn new(n: u8) -> Self {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([n; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        Device(sk, pk)
    }
    fn sign(&self, d: &Digest) -> Vec<u8> {
        self.0.sign_deterministic(d, WALLET_CTX).expect("the context fits").encode().as_slice().to_vec()
    }
}

fn simulate(first: u64, seeds: u64) {
    let devices: Vec<Device> = (0x30..0x33).map(Device::new).collect();
    let keys: Vec<Vec<u8>> = devices.iter().map(|d| d.1.clone()).collect();
    let sign = |i: usize, d: &Digest| devices[i].sign(d);
    let token = token_program();
    for seed in first..first + seeds {
        let cfg = simulator::Config { token: Some(token.clone()), wallet: Some(Devices { keys: &keys, sign: &sign }), ..simulator::Config::new(seed) };
        let t = Instant::now();
        let o = simulator::run(&cfg).unwrap_or_else(|e| panic!("seed {seed}: {e}"));
        println!("seed {seed}\t{:?}\t{o:?}", t.elapsed());
    }
}

// --- The committee ---

struct Seats {
    com: Committee,
    members: Vec<Member>,
}

const BITS: u8 = 5;

fn seats(n: u32, f: u32) -> Seats {
    let keys: Vec<SigningKey> = (0..n).map(|i| SigningKey::from_bytes(&[i as u8 + 1; 32])).collect();
    let addrs: Vec<Address> = keys.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let roster = Handoff {
        instance: [0x51; 32],
        epoch: 0,
        prev_entry: [0; 32],
        prev_closing_batch: [0; 32],
        members_root: members_root(&HostKeccak256, addrs.as_flattened()),
        committee_size: n,
        fault_bound: f,
        quorum: two_thirds_rule(n, f),
    };
    let make = |i: usize| Member::new(&roster, i as u32, &[i as u8 + 9; 32], 0..8, 2, BITS).unwrap();
    let (one, _) = least(3, || make(0));
    row(format!("n={n} f={f}: a member's keys of 16 rounds of 32 tickets, made alone"), one);
    let members: Vec<Member> = (0..n as usize).map(make).collect();
    let regs: Vec<_> = members.iter().zip(&keys).map(|(m, k)| m.register(&roster, |b| k.sign(b).to_bytes())).collect();
    row(format!("n={n}: what a member registers, bytes"), 32 + 24 + regs[0].votes.len() + 64);
    let (t, com) = least(3, || Committee::new(roster, &addrs, BITS, &regs).unwrap());
    row(format!("n={n}: the roster's registrations checked"), t);
    Seats { com, members }
}

fn order(s: &Seats, lane: &Lane, ticket: u32, plain: &[u8]) -> (Duration, SealedOrder) {
    let user = SigningKey::from_bytes(&[200; 32]);
    let payer = user.verifying_key().to_bytes();
    let keys: Vec<_> = s.members.iter().map(|m| m.publish(lane, ticket).unwrap()).collect();
    let (t, ciphertext) = least(3, || seal(&s.com.access(lane, ticket, &keys).unwrap(), lane, &payer, plain).unwrap());
    let fee = vec![1; 300];
    let mut o = SealedOrder { ticket, payer, ciphertext, bits: 0, tip: 0, fee_signature: user.sign(&fee).to_bytes(), fee, signature: [0; 64] };
    o.signature = user.sign(&o.digest(lane)).to_bytes();
    (t, o)
}

fn vote(s: &mut Seats, b: &BlindBatch, votes: &mut dyn FnMut(&mut Member, &Committee) -> Option<Ballot>, phase: Phase) -> (Duration, Duration, Certificate) {
    let q = s.com.roster.quorum as usize;
    let mut sign = Duration::MAX;
    let mut all = Vec::new();
    for m in &mut s.members[..q] {
        let v = votes(m, &s.com).expect("a vote");
        let (t, mut w) = once(|| m.sign(&[v]));
        sign = sign.min(t);
        all.append(&mut w);
    }
    let ballot = Ballot { lane: b.lane, phase, batch: b.root() };
    let (gather, c) = least(3, || Certificate::gather(&s.com, ballot, &all).unwrap());
    (sign, gather, c)
}

fn blind() {
    for (n, f) in [(4, 1), (16, 5), (64, 21)] {
        let mut s = seats(n, f);
        let lane = s.com.lane(0, 0);
        let plain = Payload { message: vec![7; 400], signatures: vec![[1; 64]] }.to_bytes();
        let made: Vec<_> = (0..32).map(|t| order(&s, &lane, t, &plain)).collect();
        row(format!("n={n}: an order of {} B sealed", plain.len()), made.iter().map(|m| m.0).min().unwrap());
        row(format!("n={n}: its ciphertext, bytes"), made[0].1.ciphertext.len());
        let holders = vec![made[0].1.payer; 32];
        let orders: Vec<_> = made.into_iter().map(|m| m.1).collect();
        let (t, (b, a)) = least(3, || BlindBatch::new(lane, [0; 50], orders.clone(), Vec::new(), [0; 50]).unwrap());
        row(format!("n={n}: a batch of 32 orders put under its header"), t);
        let (check, _) = least(3, || b.check(&s.com, &[0; 50], &holders, &a).unwrap());
        row(format!("n={n}: and checked by a member"), check);
        let (sign, gather, polka) = vote(&mut s, &b, &mut |m, c| m.prevote(c, lane, &b, None), Phase::Prevote);
        row(format!("n={n}: a vote signed"), sign);
        row(format!("n={n}: a certificate gathered"), gather);
        row(format!("n={n}: a certificate, bytes"), polka.wire_len());
        let (certified, _) = least(3, || s.com.certified(&polka).unwrap());
        row(format!("n={n}: a certificate checked"), certified);
        let (_, _, lock) = vote(&mut s, &b, &mut |m, c| m.precommit(c, &polka), Phase::Precommit);
        let t = Instant::now();
        let first = s.members[0].release(&s.com, &lock, &b).unwrap().unwrap();
        let release = t.elapsed();
        row(format!("n={n}: a member's release for 32 of 32 tickets, the lock checked in it"), release);
        row(format!("n={n}: the release, bytes"), first.encode().unwrap().len());
        let mut releases = vec![first];
        for m in &mut s.members[1..s.com.threshold] {
            releases.push(m.release(&s.com, &lock, &b).unwrap().unwrap());
        }
        let keys = |t: u32| s.members.iter().map(|m| m.publish(&lane, t)).collect();
        let (open, got) = least(3, || s.com.open(&b, &keys, &releases).unwrap());
        assert!(got.iter().all(|p| p.as_ref().is_some_and(|p| p.to_bytes() == plain)));
        row(format!("n={n}: 32 orders opened, one thread"), open);
        // What a member and an opener compute between a full batch and its plaintext. The messages between them are three: the
        // batch and two rounds of votes, and the releases.
        row(format!("n={n}: from the batch to the lock, computing"), check + 2 * (sign + gather));
        row(format!("n={n}: from the lock to the plaintexts, computing"), release + open);
    }
}

/// Signatures of `n` wallets as a batch carries them and as one proof.
fn votes() {
    let device = Device::new(1);
    let mut world = World::default();
    let id = world.devices.add(&device.1).unwrap();
    let one = |i: u64| {
        let mut d = [0; 50];
        for salt in 0u64.. {
            d[..8].copy_from_slice(&i.to_le_bytes());
            d[8..16].copy_from_slice(&salt.to_le_bytes());
            if let Some((c_tilde, s)) = strip(&device.1, &d, &device.sign(&d)) {
                return (SigClaim { device: id, signed: d, c_tilde }, s);
            }
        }
        unreachable!("some signature has a short challenge")
    };
    for n in [4u64, 16, 64, 256] {
        let (claims, sigs): (Vec<_>, Vec<_>) = (0..n).map(one).unzip();
        let (made, a) = once(|| Aggregate::prove(&world.devices, &claims, &sigs, [1; 32]).unwrap());
        let (checked, _) = least(3, || a.verify(&world.devices, &claims).unwrap());
        let bytes = a.wire_len() + 48 * n as usize;
        println!("{n} signatures\t{} B as they are\t{bytes} B proved\tmade in {made:?}\tchecked in {checked:?}", 3309 * n);
    }
}

fn published() {
    for kib in [16usize, 64, 256, 1024] {
        let bytes: Vec<u8> = (0..kib << 10).map(|i| (i * 31 + (i >> 9)) as u8).collect();
        let (made, (zoda, state)) = least(3, || publish(&bytes).unwrap());
        let a = Availability::open_under(b"qualify", &bytes, &state).unwrap();
        let (sample, ok) = least(9, || a.sample_ok_under(b"qualify", &zoda));
        assert!(ok);
        println!("{kib} KiB\tcommitted in {made:?}\ta light client's sample of {} B checked in {sample:?}", a.sample.byte_len());
    }
}

// --- Transactions ---

const ALICE: [u8; 32] = [1; 32];
const MAKER: [u8; 32] = [2; 32];
const MINT: Address = [0x0D; 32];

fn runs() {
    let (alice, maker) = (SigningKey::from_bytes(&ALICE), SigningKey::from_bytes(&MAKER));
    let [a, m] = [&alice, &maker].map(|k| k.verifying_key().to_bytes());
    let tokens = |k: &Address| {
        let mut t = *k;
        t[0] ^= 0x55;
        t
    };
    let plain = |k: Address, lamports| AccountInfoSnapshot { pubkey: k, lamports, owner: SYSTEM, executable: false, data: Vec::new() };
    let token = |owner: &Address| {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(&MINT);
        data[32..64].copy_from_slice(owner);
        data[64..72].copy_from_slice(&1_000_000u64.to_le_bytes());
        data[108] = 1;
        AccountInfoSnapshot { owner: TOKEN, data, ..plain(tokens(owner), 2_039_280) }
    };
    let mut mint = AccountInfoSnapshot { owner: TOKEN, data: vec![0; 82], ..plain(MINT, 0) };
    mint.data[36..44].copy_from_slice(&2_000_000u64.to_le_bytes());
    (mint.data[44], mint.data[45]) = (6, 1);
    let pay = |from: Address, to: Address, n: u64| Instruction {
        program: SYSTEM,
        accounts: vec![(from, true, true), (to, false, true)],
        data: [&2u32.to_le_bytes()[..], &n.to_le_bytes()].concat(),
    };
    let send = |by: Address, to: Address, n: u64| Instruction {
        program: TOKEN,
        accounts: vec![(tokens(&by), false, true), (MINT, false, false), (tokens(&to), false, true), (by, true, false)],
        data: [&[12][..], &n.to_le_bytes(), &[6]].concat(),
    };
    let one = [("a transfer of lamports, by conservation steps", vec![pay(a, m, 5)], false), ("a transfer of tokens, by conservation steps", vec![send(a, m, 5)], false)];
    let more = [("a transfer of tokens, by the program's bytecode", vec![send(a, m, 5)], true), ("a swap of tokens for lamports with a maker, by bytecode", vec![send(a, m, 5), pay(m, a, 9)], true)];
    let spl = token_program();
    let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
    for (name, ix, bytecode) in one.into_iter().chain(more) {
        let mut world = World::default();
        let deployed = if bytecode { vec![(TOKEN, spl.clone())] } else { Vec::new() };
        let id = world.add(Chain {
            id: solana_key(&[0x11; 32]),
            assets: BTreeMap::from([(MINT, 7)]),
            bridged: Default::default(),
            programs: Programs { deployed, token: TOKEN, reserved: Reserved::runtime() },
            profile: BinZkProfile::Everyday80,
        });
        let mut node = Node::new(&world, id, vec![plain(a, 0), plain(m, 0), mint.clone(), token(&a), token(&m)]).unwrap();
        let deposits = [a, m].map(|k| Deposit { asset: NATIVE, amount: 1_000_000, to: solana_key(&k) }).to_vec();
        let mut p = node.propose(&world, deposits);
        (0..2).for_each(|_| p.act(Action::Deposit).unwrap());
        let msg = message(p.chain(), 0, &a, &ix);
        let signed: Vec<_> = [&alice, &maker].into_iter().take(msg[0] as usize).map(|k| k.sign(&msg).to_bytes()).collect();
        let t = Instant::now();
        p.transaction(msg.clone(), signed, Vec::new(), [9; 32]).unwrap();
        let both = t.elapsed();
        let b = p.finish();
        let Some(Action::Exec(e)) = b.actions.last() else { unreachable!() };
        let (Some(Evidence::Builtin(Proof::Solana(proof))) | Some(Evidence::Bytecode(Proof::Solana(proof)))) = &e.evidence else { unreachable!() };
        let pre = b.pre.commitment();
        let (checked, _) = least(3, || panzk_zkvm::solana_squared::batch::receive(&world, &world.chains[&id], &b, &pre).unwrap());
        let units: u64 = proof.runs.values().map(|r| r.proof.public_io.cu_used).sum();
        let run_bits: u64 = proof.runs.values().map(|r| book.zk_trace_bits(&r.proof.zk_proof.trace_shape).unwrap()).sum();
        let steps = 1 + ix.iter().filter(|i| !bytecode || i.program == SYSTEM).count() as u64;
        let bytes: usize = proof.runs.values().map(|r| r.proof.proof_byte_len()).sum();
        println!(
            "{name}\t{} B of message\t{units} units\t{} bits ({steps} steps, {run_bits} in runs; {} by the price's rule)\t{bytes} B of run proofs\tmade and checked in {both:?}\tchecked in {checked:?}",
            msg.len(),
            steps * STEP_BITS + run_bits,
            trace_bits(steps, units),
        );
    }
}

/// A router of `hops` constant-product pools whose reserves are in its first account: it compares its pool's program with
/// the one in its read-only data, quotes each hop by an internal call with a fee of 30 basis points, holds the result to a
/// least amount and writes the reserves back. With `invoke` it then has the token program move what comes in, from its
/// account 1 to its account 2, by account 3, a signer.
fn router(txn: &cpi::Txn, instr: &cpi::Instr, hops: i16, invoke: bool) -> Program {
    const V: SbpfVersion = SbpfVersion::V0;
    let places = cpi::serialize(txn, instr).unwrap().places;
    let key = |k: &[u8; 32]| k.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect::<Vec<_>>();
    let mut rodata = vec![0u8; 256];
    rodata.extend_from_slice(&txn.keys[instr.program]);
    // The invocation's structures: the program's id, three metas, three infos and the instruction, from `HEAP` on.
    let mut heap = key(&TOKEN);
    let metas: &[(usize, u64)] = if invoke { &[(1, 1), (2, 1), (3, 1 << 8)] } else { &[] };
    let at = |heap: &Vec<u64>| HEAP + 8 * heap.len() as u64;
    let metas_at = at(&heap);
    metas.iter().for_each(|&(i, f)| heap.extend([places[i].key, f]));
    let infos_at = at(&heap);
    metas.iter().for_each(|&(i, _)| heap.extend([places[i].key, places[i].lamports, places[i].len as u64, places[i].data, places[i].owner, u64::MAX, 0]));
    let data_at = at(&heap);
    // A Transfer: the tag and the first bytes of the amount, which the program fills in.
    heap.extend([3, 0]);
    let instruction_at = at(&heap);
    heap.extend([HEAP, metas_at, 3, data_at, 9]);
    let reg = |r: u8, v: u64| insn::lddw(r, v).to_vec();
    let sys = |n: u32| vec![insn::syscall(n)];
    let pool = places[0].data;
    let mut code = [
        reg(1, places[0].owner), reg(2, RODATA + 256), vec![insn::mov64_imm(3, 32)], reg(4, HEAP + 4096), sys(syscall_number::MEMCMP),
        reg(4, HEAP + 4096), vec![insn::ldxw(V, 0, 4, 0), insn::jeq_imm(0, 0, 2), insn::mov64_imm(0, 1), insn::exit()],
        reg(6, pool), vec![insn::ldxdw(V, 7, 6, 0), insn::add64_imm(6, 8), insn::mov64_imm(8, hops as i32)],
    ]
    .concat();
    let head = code.len();
    code.extend([insn::mov64_reg(1, 6), insn::mov64_reg(2, 7), 0, insn::mov64_reg(7, 0), insn::add64_imm(6, 16), insn::sub64_imm(8, 1)]);
    code.push(insn::jne_imm(8, 0, head as i16 - code.len() as i16 - 1));
    code.extend([insn::jgt_imm(7, 0, 2), insn::mov64_imm(0, 2), insn::exit()]);
    if !invoke {
        code.extend([insn::mov64_imm(0, 0), insn::exit()]);
    }
    code.extend(reg(1, HEAP));
    for (i, &w) in heap.iter().enumerate().filter(|w| *w.1 != 0) {
        code.extend([reg(2, w), vec![insn::stxdw(V, 1, 2, 8 * i as i16)]].concat());
    }
    let amount = (data_at - HEAP) as i16;
    code.extend([
        insn::mov64_reg(2, 7), insn::lsh64_imm(2, 8), insn::or64_imm(2, 3), insn::stxdw(V, 1, 2, amount),
        insn::rsh64_imm(7, 56), insn::stxdw(V, 1, 7, amount + 8),
    ]);
    code.extend([reg(1, instruction_at), reg(2, infos_at), vec![insn::mov64_imm(3, 3), insn::mov64_imm(4, 0), insn::mov64_imm(5, 0)]].concat());
    code.extend([insn::syscall(cpi::INVOKE_SIGNED_C), insn::mov64_imm(0, 0), insn::exit()]);
    // The quote: r1 the hop's two reserves, r2 what goes in; r0 what comes out.
    code[head + 2] = insn::call_rel((code.len() - head - 3) as i32);
    code.extend([
        insn::ldxdw(V, 3, 1, 0), insn::ldxdw(V, 4, 1, 8), insn::mov64_reg(5, 2), insn::mul64_imm(V, 5, 9_970), insn::div64_imm(V, 5, 10_000),
        insn::mov64_reg(0, 4), insn::mul64_reg(V, 0, 5), insn::add64_reg(5, 3), insn::div64_reg(V, 0, 5),
        insn::add64_reg(3, 2), insn::sub64_reg(4, 0), insn::stxdw(V, 1, 3, 0), insn::stxdw(V, 1, 4, 8), insn::exit(),
    ]);
    // Code that no run touches, to the size of a small program.
    code.resize(code.len().next_multiple_of(256), insn::exit());
    Program::new(V, code, 0, rodata)
}

/// Proofs of single runs, their callees' apart.
fn proofs(times: usize) {
    use cpi::{Account, Instr, InstrAccount, Txn};
    const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
    const UNITS: u64 = 200_000;
    let (router_id, mint, who) = ([0xCD; 32], [0x33; 32], [9; 32]);
    let plain = |owner| Account { lamports: 1 << 20, data: vec![], owner, executable: false };
    let token = |amount: u64| {
        let mut data = vec![0u8; 165];
        data[..32].copy_from_slice(&mint);
        data[32..64].copy_from_slice(&who);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        Account { lamports: 2_039_280, data, owner: TOKEN, executable: false }
    };
    let mint_account = {
        let mut data = vec![0u8; 82];
        data[36..44].copy_from_slice(&2_000_000u64.to_le_bytes());
        (data[44], data[45]) = (6, 1);
        Account { lamports: 1 << 20, data, owner: TOKEN, executable: false }
    };
    let code_account = || Account { lamports: 1, data: vec![0; 36], owner: [3; 32], executable: true };
    // `accounts` with their flags `(writable, signer)`; the program comes after them.
    let world = |accounts: Vec<([u8; 32], Account, bool, bool)>, program: [u8; 32], data: Vec<u8>| {
        let metas = accounts.iter().enumerate().map(|(index, a)| InstrAccount { index, writable: a.2, signer: a.3 }).collect();
        let at = accounts.len();
        let (keys, accounts) = accounts.into_iter().map(|a| (a.0, a.1)).chain([(program, code_account())]).unzip();
        let instr = Instr { program: at, accounts: metas, data };
        let mut txn = Txn { keys, accounts, stack: vec![], trace: 0, resize: 0 };
        txn.push(&instr).unwrap();
        (txn, instr)
    };
    let transfer = world(
        vec![([1; 32], token(1_000_000), true, false), (mint, mint_account, false, false), ([2; 32], token(5), true, false), (who, plain(SYSTEM), false, true)],
        TOKEN,
        [&[12][..], &5u64.to_le_bytes(), &[6]].concat(),
    );
    let mut cases = vec![("mainnet's token program, a transfer".to_string(), transfer, None)];
    for (hops, invoke) in [(1i16, false), (4, false), (4, true), (32, true)] {
        let reserves: Vec<u8> = [1_000u64].into_iter().chain((0..hops).flat_map(|i| [1_000_000 + i as u64, 1_100_000])).flat_map(u64::to_le_bytes).collect();
        let pool = Account { lamports: 1 << 20, data: reserves, owner: router_id, executable: false };
        let (txn, instr) = world(
            vec![([4; 32], pool, true, false), ([1; 32], token(1_000_000), true, false), ([2; 32], token(5), true, false), (who, plain(SYSTEM), false, true), (TOKEN, code_account(), false, false)],
            router_id,
            vec![],
        );
        let program = router(&txn, &instr, hops, invoke);
        let what = if invoke { "a token transfer invoked" } else { "no invocation" };
        cases.push((format!("a router over {hops} pools, {what}"), (txn, instr), Some(program)));
    }
    let book = pinned_sbpf_zk_exec_sparse_program().unwrap();
    let spl = token_program();
    for (name, (txn, instr), program) in cases {
        // The router's callee is answered by the transfer circuit; the transfer itself runs as bytecode.
        let (deployed, by_circuit) = match program {
            Some(p) => (vec![(router_id, p)], TOKEN),
            None => (vec![(TOKEN, spl.clone())], [0; 32]),
        };
        let programs = Programs { deployed, token: by_circuit, reserved: Reserved::runtime() };
        let prove = || cpi::prove_run(&programs, &txn, &instr, UNITS, PROFILE, [7; 32]).unwrap().0;
        let (first, run) = once(prove);
        let (made, _) = least(times, prove);
        let (checked, _) = least(times, || cpi::verify_run(&programs, &txn, &instr, UNITS, PROFILE, &run).unwrap());
        let shape = &run.proof.zk_proof.trace_shape;
        let bits = book.zk_trace_bits(shape).unwrap();
        println!(
            "{name}\t{} units\t{bits} bits = 2^{:.2}\t{} B\tmade in {made:?} (the first {first:?}, {} callees)\tchecked in {checked:?}",
            run.proof.public_io.cu_used,
            (bits as f64).log2(),
            run.proof.proof_byte_len(),
            run.calls.len(),
        );
        println!("\t{shape:?}");
        // The run's lanes, by region.
        let entry = programs.deployed[0].1.start(&txn, &instr, UNITS).unwrap().0;
        let input = SbpfShardInput { sys: SbpfSysCfg { calls: run.calls.iter().map(|c| c.0.clone()).collect(), ..entry.sys.clone() }, ..entry };
        let (_, io, exec) = execute_sparse_run(&input, programs.deployed[0].1.sparse_image()).unwrap();
        assert_eq!(io, run.proof.public_io);
        let cells = |i: usize| exec.arena_words[i];
        println!("\t{} touched words, {} entries, {} opened nodes, {} words of arena, {} of fuel", cells(18), cells(47), cells(51), exec.arena_words.len(), exec.statement.fuel_limit - exec.statement.fuel_out);
        println!("\tlanes {:?}, {} compressions, {} arena words", exec.activation_counts, exec.hash_ops.len(), exec.arena_words.len());
        let layout = book.zk_layout(&exec).unwrap();
        println!("\tcommitted 2^{}, {} of it data: {:?}", layout.committed_vars(), layout.committed_data_bits(), layout.segments().iter().map(|s| format!("{} 2^{}", s.name, s.vars)).collect::<Vec<_>>());
    }
}

// --- Batches of the step ledger ---

/// A batch that fills `transactions` transactions of `legs` signed legs in all, one deposit, and an exit in every tenth.
fn filled(transactions: usize, legs: usize) -> (Batch, Vec<(Root, u64)>, Vec<(Root, u64)>) {
    let keys = [1u8, 2].map(|n| Keys::new([n; 32]));
    let who: [Root; 2] = [[1, 0, 0, 0], [2, 0, 0, 0]];
    let ledger = Ledger::genesis(who.iter().zip(&keys).map(|(k, v)| (*k, account(&v.vk(), &[0; 4]))).collect(), &[]).unwrap();
    let mut b = Batch::new([1; 4], &ledger);
    b.deposit(who[0], 1_000_000).unwrap();
    let mut exits = Vec::new();
    for i in 0..transactions {
        let two = i < legs.saturating_sub(transactions);
        let out = if !two && i % 10 == 9 { vec![([900, 0, 0, 0], 50)] } else { vec![] };
        let moves: &[(usize, i64)] = if two { &[(0, -100), (1, 100)] } else if out.is_empty() { &[(0, 0)] } else { &[(0, -50)] };
        exits.extend(out.iter().copied());
        let salt = [i as u64, 7, 0, 0];
        let tx = tx_of(&salt, &out, moves.iter().map(|m| who[m.0]));
        let leg = |&(j, n): &(usize, i64)| {
            let (commitment, moves) = ([i as u64, 1, 0, 0], Moves::lamports(n));
            let nonce = b.ledger().get(&who[j]).unwrap().as_vk().unwrap().nonce;
            let s = keys[j].sign(nonce, &b.leg_digest(&tx, &who[j], &commitment, &moves).unwrap()).expect("a one-time key is left");
            StepLeg { key: who[j], commitment, moves, auth: Auth::Signed(s) }
        };
        let t = Transaction { salt, legs: moves.iter().map(leg).collect(), exits: out, ..Transaction::default() };
        b.transaction(&t).unwrap();
    }
    (b, vec![(who[0], 1_000_000)], exits)
}

/// `f` with a Vulkan device attached, run twice, or once on the CPU.
fn made<R>(gpu: bool, f: impl Fn() -> R) -> (Duration, R) {
    if !gpu {
        return once(f);
    }
    #[cfg(feature = "vulkan")]
    {
        use dsig_slab::gpu::{GpuService, try_with_gpu};
        static DEVICE: std::sync::OnceLock<GpuService> = std::sync::OnceLock::new();
        let device = DEVICE.get_or_init(|| GpuService::start().expect("a Vulkan device"));
        let run = || try_with_gpu(&device.client(), || once(&f)).expect("a GPU scope");
        let ((first, _), _) = run();
        let (r, stats) = run();
        println!("  on {}: {first:?} the first time; {stats:?}", device.info().name);
        r
    }
    #[cfg(not(feature = "vulkan"))]
    panic!("gpu needs a build with --features vulkan")
}

fn batch(name: &str, gpu: bool) {
    let (_, room) = ROOMS.iter().find(|r| r.0 == name).expect("a room of ROOMS");
    let make = || filled(room.transactions, room.legs - 1);
    let (_, deposits, exits) = make();
    let from = {
        let keys = [1u8, 2].map(|n| Keys::new([n; 32]));
        Ledger::genesis([[1, 0, 0, 0], [2, 0, 0, 0]].iter().zip(&keys).map(|(k, v)| (*k, account(&v.vk(), &[0; 4]))).collect(), &[]).unwrap().root()
    };
    let (time, (z, _)) = made(gpu, || make().0.prove(BinZkProfile::Everyday80, [6; 32]).unwrap());
    let (checked, _) = least(3, || verify_batch_zk(&[1; 4], &from, &deposits, &exits, BinZkProfile::Everyday80, &z).unwrap());
    row(format!("{name}: {} actions of {} signed legs, hiding, Everyday80: made in", z.acts, room.legs - 1), time);
    row(format!("{name}: checked in"), checked);
    row(format!("{name}: bytes"), z.proof.byte_len());
    row(format!("{name}: trace bits"), step_book().zk_trace_bits(&z.proof.trace_shape).unwrap());
    let counts = room.counts().unwrap();
    for opening in [Opening1::EVERYDAY, Opening1::COMMON] {
        batch_for_l1::<BinExt192>(name, opening, gpu, &counts, || make().0);
        batch_for_l1::<BinExt>(name, opening, gpu, &counts, || make().0);
    }
}

fn batch_for_l1<E: SemField>(name: &str, opening: Opening1, gpu: bool, counts: &SemTileCounts, make: impl Fn() -> Batch) {
    let (time, (p, _)) = made(gpu, || make().prove_l1_in::<E>(opening, counts, [5; 32]).unwrap());
    let (checked, _) = least(3, || p.verify().unwrap());
    println!("{name}, GF(2^{}), {:?}\tmade in {time:?}\tchecked in {checked:?}\t{} B for L1", E::BITS, opening.target, 8 * p.words().unwrap().len());
}

// --- Prices ---

/// The mix of actions that is priced: what each is, its part, and what it uses.
fn mix() -> [(&'static str, f64, Usage); 5] {
    let sealed = |n: usize| (4 + 8 + 48 + 41 + 100 + 1_120 * n + 500) as u64;
    [
        ("tokens and lamports by conservation steps, sealed to 4", 0.50, Usage { bytes: sealed(4), bits: trace_bits(2 + 5, 0) }),
        ("swaps by bytecode, sealed to 4", 0.25, Usage { bytes: sealed(4), bits: trace_bits(2 + 5, 105) }),
        ("wallets of ML-DSA-65 devices, 64 signatures to a proof", 0.15, Usage { bytes: 500, bits: trace_bits(2, 0) }),
        ("deposits and exits", 0.05, Usage { bytes: 250, bits: trace_bits(2, 0) }),
        ("a child's batch or a gated withdrawal", 0.05, Usage { bytes: 2_000, bits: trace_bits(3, 0) }),
    ]
}

fn cost(units: f64, transactions: f64, actions: f64, usd: f64) {
    let lamports = |l: f64| l / 1e9 * usd;
    // What L1 takes of a batch, for each action: five thousand lamports a transaction. Its units are paid for only under a
    // priority price, shown for a thousandth of a lamport a unit.
    let base = 5_000.0 * transactions / actions;
    let priority = units * 0.001 / actions;
    row("L1 units an action", units / actions);
    row("L1 lamports an action, no priority", base);
    row("L1 lamports an action at 1,000 micro-lamports a unit", base + priority);
    row("L1 USD an action, no priority", lamports(base));
    let mut mean = 0.0;
    for (name, part, u) in mix() {
        let q = quote(&PRICES, &u, 0).unwrap();
        let s = share(6_000, &q);
        let total = q.total().unwrap() as f64;
        mean += part * total;
        println!("{name}\t{:.0}%\t{} B\t{} bits\t{total} lamports\tUSD {:.6}\t{s:?}", part * 100.0, u.bytes, u.bits, lamports(total));
    }
    row("the mix's mean fee, lamports", mean);
    row("the mix's mean fee, USD", lamports(mean));
}

/// What L1 spent settling by a proof at the Common128 target, in LiteSVM (`solana_squared_e2e`): the room, how many actions it has a place
/// for, the bits of the field, `-log2` of the opening's rate, compute units, transactions.
const SETTLED: [(&str, u64, u32, u32, u64, u64); 11] = [
    ("small", 3, 192, 6, 50_325_976, 60),
    ("large", 21, 192, 4, 60_514_249, 84),
    ("large", 21, 192, 6, 58_155_793, 74),
    ("huge", 100, 192, 4, 65_801_898, 93),
    ("huge", 100, 192, 5, 64_475_349, 88),
    ("span", 1_000, 192, 4, 75_288_373, 114),
    ("large", 21, 320, 4, 122_091_109, 119),
    ("large", 21, 320, 6, 118_028_815, 108),
    ("huge", 100, 320, 4, 132_744_192, 133),
    ("huge", 100, 320, 5, 129_992_383, 124),
    ("span", 1_000, 320, 4, 149_723_104, 158),
];

/// The mean fee of the mix of [`cost`], in lamports.
fn mean_fee() -> f64 {
    mix().iter().map(|(_, part, u)| part * quote(&PRICES, u, 0).unwrap().total().unwrap() as f64).sum()
}

fn spans(usd: f64) {
    let fee = mean_fee();
    // Even: the length from which the whole of the fees covers L1's. The prover, the seat and the committee are paid out of what is over.
    row("the mix's mean fee, lamports", fee);
    for (room, most, bits, rate, units, transactions) in SETTLED {
        for (price, name) in [(0.0, "no priority"), (0.001, "1,000 micro-lamports a unit")] {
            let lamports = 5_000.0 * transactions as f64 + price * units as f64;
            let even = (lamports / fee).ceil();
            println!(
                "{room}, GF(2^{bits}), 2^-{rate}, {name}\t{units} units\t{transactions} transactions\t{lamports:.0} lamports\teven at {even} actions{}\t{:.0} lamports an action of {most}\tUSD {:.6}",
                if even as u64 > most { ", more than it has" } else { "" },
                lamports / most as f64,
                lamports / most as f64 / 1e9 * usd
            );
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let n = |i: usize, or: f64| args.get(i).map_or(or, |a| a.parse().expect("a number"));
    match args.first().map(String::as_str) {
        Some("simulate") => simulate(n(1, 0.0) as u64, n(2, 1.0) as u64),
        Some("blind") => blind(),
        Some("votes") => votes(),
        Some("published") => published(),
        Some("runs") => runs(),
        Some("proofs") => proofs(n(1, 5.0) as usize),
        Some("batch") => batch(args.get(1).map_or("large", |s| s), args.get(2).is_some_and(|s| s == "gpu")),
        Some("cost") if args.len() == 5 => cost(n(1, 0.0), n(2, 0.0), n(3, 0.0), n(4, 0.0)),
        Some("spans") => spans(n(1, 150.0)),
        _ => eprintln!("simulate | blind | votes | published | runs | proofs | batch | cost | spans: see the head of this file"),
    }
}
