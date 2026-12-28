// SPDX-License-Identifier: AGPL-3.0-or-later
use dsig_binfield::BinZkProfile;
use dsig_solana_wire::{
    claim_run::{TOKEN, dg},
    crossing::marked,
    deployed,
};
use ed25519_dalek::SigningKey;
use panzk_zkvm::{
    sbpf_zk_exec::{self, SbpfVersion, cpi::{Program, Programs, RENT, Reserved}, insn},
    sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram},
    solana_slot::account_proof::AccountInfoSnapshot as Image,
    solana_squared::{
        Account,
        evidence::{self, Aside, Chain, INSTRUCTION_UNITS, Instruction},
        step::{
            self, Batch, Ledger,
            claims::Claim,
            closed::Opening,
            closing, fold,
            last_wire::{LastOpening, LastWireProof},
            sbpf_evidence_book::{
                self, PostedRun, ProgramEntry, Stretch, room, sbpf_evidence_book,
            },
        },
    },
    verifier_machine::Descriptor,
};
use std::{fs, path::{Path, PathBuf}};
#[path = "solana_squared_l1/elf.rs"]
mod elf;

const PROGRAM: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const SRC: [u8; 32] = [0x55; 32];
const DST: [u8; 32] = [0x66; 32];
const MINT: [u8; 32] = [0x11; 32];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../..")
        .canonicalize()
        .expect("workspace root")
}

fn chain() -> Chain {
    let root = repo_root();
    let counter = Program::from_elf(
        &fs::read(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"))
            .expect("crossing_counter.so"),
    )
    .unwrap();
    let spl = elf::load_elf(&root.join("solana-lift/programs/spl_token.so"));
    Chain {
        id: [0x42; 50],
        assets: Default::default(),
        bridged: Default::default(),
        profile: BinZkProfile::Common128,
        programs: Programs {
            deployed: vec![(PROGRAM, counter), (TOKEN, spl)],
            token: TOKEN,
            rent: RENT,
            reserved: Reserved::runtime(),
        },
    }
}

fn image(pubkey: [u8; 32], owner: [u8; 32], data: Vec<u8>) -> Image {
    Image {
        pubkey,
        owner,
        data,
        lamports: 5_000_000,
        executable: false,
    }
}

fn token_images(h: &[u8; 32]) -> [Image; 4] {
    let token = |key, amount: u64| {
        let mut data = vec![0; 165];
        data[..32].copy_from_slice(&MINT);
        data[32..64].copy_from_slice(h);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        image(key, TOKEN, data)
    };
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&1000u64.to_le_bytes());
    mint[44..46].copy_from_slice(&[6, 1]);
    [image(*h, [0; 32], vec![]), token(SRC, 1000), token(DST, 0), image(MINT, TOKEN, mint)]
}

fn token_message(chain: &Chain, h: &[u8; 32]) -> Vec<u8> {
    let transfer = Instruction {
        program: TOKEN,
        accounts: vec![(SRC, false, true), (MINT, false, false), (DST, false, true), (*h, true, false)],
        data: [&[12][..], &42u64.to_le_bytes(), &[6]].concat(),
    };
    evidence::message(chain, 102, h, &[transfer])
}

fn counter_and_token_runs(chain: &Chain) -> ([PostedRun; 2], Vec<Claim>, [u64; 4]) {
    let h = SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes();
    let old = image(COUNTER, PROGRAM, [&h[..], &40u64.to_le_bytes()].concat());
    let payer = image(h, [0; 32], vec![]);
    let counter_imgs = [payer.clone(), old.clone()];
    let aside = Aside::from([(COUNTER, 1)].into_iter().collect::<evidence::Marks>());
    let add = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, true), (h, true, false)],
        data: vec![7],
    };
    let msg = evidence::message(chain, 101, &h, &[add]);
    let a = PostedRun::replay(chain, &msg, &counter_imgs, &aside, 0).unwrap();
    assert_eq!(a.after()[1].data[32..], 47u64.to_le_bytes());

    let spl = token_images(&h);
    let token_msg = token_message(chain, &h);
    let b = PostedRun::replay(chain, &token_msg, &spl, &Aside::default(), 0).unwrap();
    assert_eq!(b.after()[1].data[64..72], 958u64.to_le_bytes());
    assert_eq!(b.after()[2].data[64..72], 42u64.to_le_bytes());

    let initial = spl[1..]
        .iter()
        .cloned()
        .map(|mut x| {
            x.lamports = 0;
            (dg(&x.pubkey), evidence::step_account(&x).unwrap())
        })
        .collect();
    let ledger = Ledger::genesis_with(initial, &[], &[dg(&MINT)]).unwrap();
    let inst = Opening {
        id: chain.id,
        chain: chain.digest(),
    }
    .instance();
    let mut batch = Batch::new(inst, &ledger);
    for x in &spl[1..] {
        batch.deposit(dg(&x.pubkey), x.lamports).unwrap();
    }
    batch
        .arrive(
            dg(&COUNTER),
            old.lamports,
            dg(&h),
            marked(1, &PROGRAM, &old.data),
        )
        .unwrap();
    batch
        .call(dg(&h), 5_000_000, dg(&h), a.transaction())
        .unwrap();
    batch.call(dg(&h), 5000, dg(&h), b.transaction()).unwrap();
    let claims = batch.claims().to_vec();
    assert_eq!(claims.len(), 2);
    ([a, b], claims, inst)
}

#[test]
fn roots_and_ordered_runs() {
    let v1 = chain();
    let chain = v1.clone().with_sparse_programs();
    assert_eq!(chain.digest(), v1.digest());
    assert_eq!(
        chain.digest(),
        chain.clone().with_sparse_programs().digest()
    );
    let entry = ProgramEntry::of(&chain.programs.deployed[0].1);
    let spl_entry = ProgramEntry::of(&chain.programs.deployed[1].1);
    assert_eq!(entry.text_vaddr, 0x1_0000_0000);
    assert_eq!(spl_entry.text_vaddr, 0x1_0000_0120);
    let changed = |mutator: fn(&mut ProgramEntry)| {
        let mut x = entry.clone();
        mutator(&mut x);
        assert_ne!(entry.digest(&PROGRAM), x.digest(&PROGRAM));
    };
    changed(|e| e.entry ^= 1);
    changed(|e| e.slots ^= 1);
    changed(|e| e.ro_len ^= 1);
    changed(|e| e.code_root[2] ^= 1);
    changed(|e| e.ro_root[1] ^= 1);
    changed(|e| e.stack_len ^= 4096);
    changed(|e| e.text_vaddr ^= 8);
    {
        let mut x = spl_entry.clone();
        x.text_vaddr = 0x1_0000_0000;
        assert_ne!(spl_entry.digest(&TOKEN), x.digest(&TOKEN));
    }

    let h = SigningKey::from_bytes(&[0x61; 32])
        .verifying_key()
        .to_bytes();
    let old = image(COUNTER, PROGRAM, [&h[..], &40u64.to_le_bytes()].concat());
    let payer = image(h, [0; 32], vec![]);
    let counter_imgs = [payer, old];
    let aside = Aside::from([(COUNTER, 1)].into_iter().collect::<evidence::Marks>());
    let add = Instruction {
        program: PROGRAM,
        accounts: vec![(COUNTER, false, true), (h, true, false)],
        data: vec![7],
    };
    let msg = evidence::message(&chain, 101, &h, &[add]);
    let replay = |c: &Chain, m: &[u8], f| PostedRun::replay(c, m, &counter_imgs, &aside, f);
    for b in [1, 2, 4, 7, 8, 16, 32, u32::MAX] {
        assert!(replay(&chain, &msg, b).is_err());
    }
    let mut bad = msg.clone();
    bad[4] ^= 1;
    assert!(replay(&chain, &bad, 0).is_err());
    let mut other = chain.clone();
    other.id[1] ^= 1;
    assert!(replay(&other, &msg, 0).is_err());
    other = chain.clone();
    other.programs.deployed[0].1 = other.programs.deployed[1].1.clone();
    assert!(replay(&other, &msg, 0).is_err());
    assert!(replay(&v1, &msg, 0).is_ok());

    let ([a, b], claims, inst) = counter_and_token_runs(&chain);
    let cu = a.io().unwrap().cu_used;
    assert!(a.check_capture(cu + 1, 0, a.after()).is_err());
    assert!(a.check_capture(cu, 1, a.after()).is_err());
    let mut wrong_after = a.after().to_vec();
    wrong_after[1].data[32] = 48;
    assert!(a.check_capture(cu, 0, &wrong_after).is_err());

    let runs = [a, b];
    assert!(Stretch::new(&chain, &Ledger::default(), BEFORE, &[], &[]).is_err());
    assert!(Stretch::new(&chain, &Ledger::default(), BEFORE, &runs, &[claims[1].clone(), claims[0].clone()]).is_err());
    let mut forged = claims.clone();
    if let Claim::Evidence { items, .. } = &mut forged[0] {
        items.remove(0);
    }
    assert!(Stretch::new(&chain, &Ledger::default(), BEFORE, &runs, &forged).is_err());

    let counter = execute(&chain, &runs[..1], &claims[..1]);
    let token = execute(&chain, &runs[1..], &claims[1..]);
    let adv = &counter.arena_words;
    let mut wrong_inst = inst;
    wrong_inst[0] ^= 1;
    assert!(accepted(wrong_inst, adv.clone()).is_none());
    let p = 2 * adv[1] as usize;
    for (what, at, value) in [("units", p + 3, 200_001), ("count", 0, 65), ("count", 0, 0), ("features", 23, 1)] {
        let mut heap = adv.clone();
        heap[at] = value;
        assert!(accepted(inst, heap).is_none(), "{what} = {value}");
    }
    // A stack of another length and a text at another address than the program's name says: the machine's run is valid.
    let token_msg = token_message(&chain, &h);
    let token_images = token_images(&h);
    let none = Aside::default();
    for (stack, text) in [(8192, 0x1_0000_0000), (131_072, 0x1_0000_0000), (65_536, 0x1_0000_0120)] {
        assert!(accepted(inst, spliced(&chain, 0, &msg, &counter_imgs, &aside, &counter, stack, text)).is_none(), "{stack} {text:#x}");
    }
    assert!(accepted(inst, spliced(&chain, 0, &msg, &counter_imgs, &aside, &counter, 65_536, 0x1_0000_0000)).is_some());
    assert!(accepted(inst, spliced(&chain, 1, &token_msg, &token_images, &none, &token, 131_072, 0x1_0000_0000)).is_none());
    assert!(accepted(inst, spliced(&chain, 1, &token_msg, &token_images, &none, &token, 131_072, 0x1_0000_0120)).is_some());

    let both = execute(&chain, &runs, &claims);
    assert_eq!(both.statement.outs, sbpf_evidence_book::outs(2, &Ledger::default().root()));
    let swapped = execute(&chain, &[runs[1].clone(), runs[0].clone()], &[claims[1].clone(), claims[0].clone()]);
    assert_ne!(swapped.statement.settled_root, both.statement.settled_root);

    let cap = room();
    for (label, exec) in [("counter", &counter), ("token", &token), ("both", &both)] {
        let c = SemTileCounts::of(exec);
        println!("{label}: {c:?}");
        assert!(
            c.activations.iter().zip(&cap.activations).all(|(x, y)| x <= y) && c.arena_words <= cap.arena_words && c.hash_ops <= cap.hash_ops,
            "{label} exceeded universal room(): {c:?} vs {cap:?}"
        );
    }
}

const BEFORE: [u64; 4] = [7; 4];

fn execute(chain: &Chain, runs: &[PostedRun], claims: &[Claim]) -> SemExecution {
    Stretch::new(chain, &Ledger::default(), BEFORE, runs, claims).unwrap().execute(sbpf_evidence_book()).unwrap()
}

/// The root that the book ends with on this advice, if it takes it.
fn accepted(inst: [u64; 4], heap: Vec<u64>) -> Option<[u64; 4]> {
    let x = sbpf_evidence_book().execute_with_args(24, 0, 0, &inst, 1 << 29, BEFORE, heap).ok()?;
    (x.statement.outcome == SemOutcome::Ok).then_some(x.statement.settled_root)
}

/// The advice of one run with the machine's part of it made again, the stack `stack` bytes long and the text at `text`.
#[allow(clippy::too_many_arguments)]
fn spliced(chain: &Chain, program: usize, msg: &[u8], images: &[Image], aside: &Aside, good: &SemExecution, stack: u64, text: u64) -> Vec<u64> {
    let (_, prog) = &chain.programs.deployed[program];
    let mut forged = None;
    evidence::walk(chain, msg, images, aside, &Default::default(), &mut |_, t, ix| {
        let (mut input, sr) = prog.start(t, ix, INSTRUCTION_UNITS, Some(&RENT)).unwrap();
        input.layout.gaps = prog.version() == SbpfVersion::V0;
        input.layout.stack_len = stack;
        input.layout.text_vaddr = text;
        let (trace, io, exec) = sbpf_zk_exec::execute_sparse_run(&input, prog.sparse_image()).unwrap();
        assert_eq!(io.exit_code, 0);
        forged = Some((io.cu_used, exec.arena_words));
        let mut next = t.clone();
        sbpf_zk_exec::cpi::deserialize(&mut next, ix, &sr, &sbpf_zk_exec::cpi::input_after(&sr, &trace.post_ram)).unwrap();
        Ok(next)
    })
    .unwrap();
    let (units, sparse) = forged.unwrap();
    let mut heap = good.arena_words.clone();
    let p = 2 * heap[1] as usize;
    let tables: Vec<u64> = [28, 29].iter().flat_map(|&t| heap[2 * heap[t] as usize..][..512].to_vec()).collect();
    heap.resize(heap.len().next_multiple_of(4), 0);
    let base = heap.len();
    heap.extend(sparse);
    heap.resize(heap.len().next_multiple_of(4), 0);
    let at = heap.len() / 2;
    heap.extend(tables);
    heap.resize(heap.len() + 40, 0);
    heap[p] = base as u64 / 2;
    heap[p + 3] = units;
    heap[28..30].copy_from_slice(&[at as u64, at as u64 + 256]);
    heap[base + 25] = (at + 256 * usize::from(prog.version() == SbpfVersion::V3) - base / 2) as u64;
    heap
}

/// A version 0 program that is neither the counter nor the token program, and reads where its accounts are. Its accounts are two of its own, the payer, and the first again.
/// It moves the lamports that its instruction says from the first to the second, changes the last byte of the first, and makes the second longer by sixteen bytes.
fn mover() -> Vec<u64> {
    let v = SbpfVersion::V0;
    let next_account = |to: u8, len: u8, data: u8| {
        [insn::mov64_reg(to, len), insn::add64_imm(to, 7), insn::and64_imm(to, -8), insn::add64_reg(to, data), insn::add64_imm(to, 10_248)]
    };
    let mut code = vec![insn::mov64_reg(2, 1), insn::add64_imm(2, 8), insn::ldxdw(v, 3, 2, 80), insn::mov64_reg(4, 2), insn::add64_imm(4, 88)];
    code.extend(next_account(5, 3, 4));
    code.extend([insn::ldxdw(v, 6, 5, 80), insn::mov64_reg(7, 5), insn::add64_imm(7, 88)]);
    code.extend(next_account(8, 6, 7));
    code.extend([
        // The payer has no data, and the first account's second mention is one word.
        insn::add64_imm(8, 88 + 10_248 + 8),
        insn::ldxdw(v, 9, 8, 8),
        insn::ldxdw(v, 0, 2, 72),
        insn::sub64_reg(0, 9),
        insn::stxdw(v, 2, 0, 72),
        insn::ldxdw(v, 0, 5, 72),
        insn::add64_reg(0, 9),
        insn::stxdw(v, 5, 0, 72),
        insn::mov64_reg(0, 4),
        insn::add64_reg(0, 3),
        insn::ldxb(v, 3, 0, -1),
        insn::xor64_reg(3, 9),
        insn::stxb(v, 0, 3, -1),
        insn::mov64_reg(3, 6),
        insn::add64_imm(3, 16),
        insn::stxdw(v, 5, 3, 80),
        insn::mov64_reg(0, 7),
        insn::add64_reg(0, 6),
        insn::stxb(v, 0, 9, 0),
        insn::stxb(v, 0, 9, 15),
        insn::mov64_imm(0, 0),
        insn::exit(),
    ]);
    code
}

const FIRST: [u8; 32] = [0xd1; 32];
const SECOND: [u8; 32] = [0x2d; 32];
const MOVER: [u8; 32] = [0x7a; 32];

/// The mover's message, what it is given and what Solana's runtime makes of it.
struct Moved {
    chain: Chain,
    before: [Image; 3],
    aside: Aside,
    message: Vec<u8>,
    solana: [Image; 2],
}

fn moved(lens: [usize; 2], amount: u64, seed: u8) -> Moved {
    use litesvm::LiteSVM;
    use solana_account::Account as SvmAccount;
    use solana_address::Address as Pubkey;
    use solana_instruction::{AccountMeta, Instruction as SvmIx};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use solana_transaction::Transaction as SvmTx;

    let bytes = v0_elf(&mover());
    let payer = Keypair::new_from_array([0x61; 32]);
    let h = payer.pubkey().to_bytes();
    let data = |n: usize, by: u8| -> Vec<u8> { (0..n).map(|i| (i as u8).wrapping_mul(by) ^ seed).collect() };
    let own = |k, d| Image { lamports: 50_000_000, ..image(k, MOVER, d) };
    let before = [image(h, [0; 32], vec![]), own(FIRST, data(lens[0], 31)), own(SECOND, data(lens[1], 77))];
    // Bytes of its own behind the amount, so that the end of the input is at any place of a word.
    let call = [&amount.to_le_bytes()[..], &vec![seed; usize::from(seed % 11)]].concat();

    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    svm.add_program(Pubkey::new_from_array(MOVER), &bytes).unwrap();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    for a in &before[1..] {
        let account = SvmAccount { lamports: a.lamports, data: a.data.clone(), owner: Pubkey::new_from_array(MOVER), executable: false, rent_epoch: u64::MAX };
        svm.set_account(Pubkey::new_from_array(a.pubkey), account).unwrap();
    }
    let meta = |k: [u8; 32]| AccountMeta::new(Pubkey::new_from_array(k), false);
    let ix = SvmIx {
        program_id: Pubkey::new_from_array(MOVER),
        accounts: vec![meta(FIRST), meta(SECOND), AccountMeta::new_readonly(payer.pubkey(), true), meta(FIRST)],
        data: call.clone(),
    };
    svm.send_transaction(SvmTx::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &[&payer], svm.latest_blockhash())).unwrap();
    let solana = [FIRST, SECOND].map(|k| {
        let a = svm.get_account(&Pubkey::new_from_array(k)).unwrap();
        Image { pubkey: k, owner: a.owner.to_bytes(), data: a.data, lamports: a.lamports, executable: a.executable }
    });

    let mut chain = chain();
    chain.programs.deployed.push((MOVER, elf::load_elf_bytes(&bytes)));
    let chain = chain.with_sparse_programs();
    let ix = Instruction {
        program: MOVER,
        accounts: vec![(FIRST, false, true), (SECOND, false, true), (h, true, false), (FIRST, false, true)],
        data: call,
    };
    let message = evidence::message(&chain, 7, &h, &[ix]);
    let aside = Aside::from([(FIRST, 3), (SECOND, 4)].into_iter().collect::<evidence::Marks>());
    // The ledger's accounts are in the order of the message.
    let [payer, first, second] = before;
    Moved { chain, before: [payer, first, second], aside, message, solana }
}

/// A program that is neither of the two the book began with, over accounts of many lengths: Solana's runtime, the machine and the book agree.
#[test]
fn a_third_program_matches_solana() {
    let mut x = 0x9e37_79b9_7f4a_7c15u64;
    let mut draw = |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % n
    };
    // Lengths at which the text of an account's digest ends at the edges of a block, and some others.
    let mut lens = vec![[1, 0], [40, 41], [45, 24], [46, 25], [41, 47], [181, 160], [182, 161], [300, 1000]];
    lens.extend((0..8).map(|_| [1 + draw(400) as usize, draw(400) as usize]));
    for (i, lens) in lens.into_iter().enumerate() {
        let m = moved(lens, 1 + draw(1_000_000), 1 + i as u8);
        let run = PostedRun::reexecute(&m.chain, &m.message, &m.before, &m.aside).unwrap();
        assert_eq!(run.after()[1..], m.solana, "{lens:?}");
        let claim = run.claim(5);
        let exec = execute(&m.chain, &[run], std::slice::from_ref(&claim));
        println!("{lens:?}: {:?}", SemTileCounts::of(&exec));
    }
}

/// Run a v0 program with its own first account and a second one, then compare
/// the runtime's verdict with the book's verdict on the bytes it left.
fn left_by(body: &[u64], second: Image, fixed: bool, mark: Option<u64>) -> (Result<(), String>, bool) {
    let mut code = body.to_vec();
    code.extend([insn::mov64_imm(0, 0), insn::exit()]);
    let h = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
    let mut chain = chain();
    chain.programs.deployed.push((MOVER, elf::load_elf_bytes(&v0_elf(&code))));
    let chain = chain.with_sparse_programs();
    let key = second.pubkey;
    let accounts = vec![(FIRST, false, true), (key, false, !fixed), (h, true, false)];
    let message = evidence::message(&chain, 7, &h, &[Instruction { program: MOVER, accounts, data: vec![] }]);
    let first = Image { lamports: 50_000_000, ..image(FIRST, MOVER, vec![1; 40]) };
    let mut before = vec![image(h, [0; 32], vec![]), first, second];
    let place = evidence::ledger_accounts(&chain, &message, &[]).unwrap();
    before.sort_by_key(|a| place.iter().position(|k| *k == a.pubkey));
    let mut marks = evidence::Marks::from([(FIRST, 3)]);
    if let Some(n) = mark {
        marks.insert(key, n);
    }
    let aside = Aside::from(marks);
    let lawful = PostedRun::reexecute(&chain, &message, &before, &aside).map(drop);
    let run = PostedRun::lawless(&chain, &message, &before, &aside).unwrap();
    let claim = run.claim(5);
    let taken = Stretch::new(&chain, &Ledger::default(), BEFORE, &[run], &[claim]).unwrap().execute(sbpf_evidence_book()).is_ok();
    (lawful, taken)
}

/// Who may change what of an account: the book takes what Solana's rules allow and nothing else. The accounts have 40 bytes and 37, so that the second begins at `1 + 11 + 5 + 1281` words.
#[test]
fn the_rules_for_accounts() {
    const LAMPORTS: i16 = 8 + 72;
    const LEN: i16 = 8 + 80;
    const DATA: i16 = 8 + 88;
    let v = SbpfVersion::V0;
    let other = [0x99; 32];
    // `r2` is where the second account's words are, by the first's places.
    let second = [insn::mov64_reg(2, 1), insn::add64_imm(2, 8 * (11 + 5 + 1281))];
    let add = |base: u8, at: i16, n: i32| [insn::ldxdw(v, 3, base, at), insn::add64_imm(3, n), insn::stxdw(v, base, 3, at)];
    let with = |parts: &[&[u64]]| [&second[..], &parts.concat()].concat();
    let own = |k: [u8; 32]| (k, false);
    let cases: Vec<(&str, Vec<u64>, ([u8; 32], bool), bool)> = vec![
        ("nothing", with(&[]), own(other), true),
        ("lamports to another's account", with(&[&add(1, LAMPORTS, -9), &add(2, LAMPORTS, 9)]), own(other), true),
        ("lamports from another's account", with(&[&add(1, LAMPORTS, 9), &add(2, LAMPORTS, -9)]), own(other), false),
        ("lamports from its own", with(&[&add(1, LAMPORTS, 9), &add(2, LAMPORTS, -9)]), own(MOVER), true),
        ("lamports from nowhere", with(&[&add(1, LAMPORTS, 9)]), own(other), false),
        ("lamports to nowhere", with(&[&add(1, LAMPORTS, -9)]), own(other), false),
        ("lamports to a read-only account", with(&[&add(1, LAMPORTS, -9), &add(2, LAMPORTS, 9)]), (MOVER, true), false),
        ("its own data", with(&[&add(2, DATA, 1)]), own(MOVER), true),
        ("another's data", with(&[&add(2, DATA, 1)]), own(other), false),
        ("read-only data", with(&[&add(2, DATA, 1)]), (MOVER, true), false),
        ("another's length", with(&[&add(2, LEN, 8)]), own(other), false),
        ("its own length", with(&[&add(2, LEN, 8)]), own(MOVER), true),
        ("shorter", with(&[&add(2, LEN, -13)]), own(MOVER), true),
        ("too long", with(&[&add(2, LEN, 10_241)]), own(MOVER), false),
        ("as long as it may be", with(&[&add(2, LEN, 10_240)]), own(MOVER), true),
        ("less than its rent", with(&[&add(1, LAMPORTS, -49_900_000), &add(2, LAMPORTS, 49_900_000)]), own(other), false),
        ("emptied", with(&[&add(1, LAMPORTS, -50_000_000), &add(2, LAMPORTS, 50_000_000)]), own(other), true),
        ("another owner", with(&[&add(2, 8 + 40, 1)]), own(MOVER), false),
        ("behind the end of another's data", with(&[&[insn::mov64_imm(3, 5), insn::stxb(v, 2, 3, 8 + 88 + 37)]]), own(other), true),
        ("words that nobody reads back", with(&[&add(2, 0, 1 << 24), &add(2, 8, 1), &add(1, DATA + 48, 7)]), own(other), true),
    ];
    for (what, code, (owner, fixed), fine) in cases {
        let account = Image { lamports: 50_000_000, ..image(SECOND, owner, vec![1; 37]) };
        let (lawful, taken) = left_by(&code, account, fixed, Some(4));
        println!("{what}: {lawful:?}, the book takes it: {taken}");
        assert_eq!((lawful.is_ok(), taken), (fine, fine), "{what}");
    }

    // The claim carries these values separately from the data digest. A writable
    // account still belongs to the token program. Reading it must remain possible.
    let [_, token, _, mint] = token_images(&[7; 32]);
    for (account, offset) in [(token, 64), (mint, 36)] {
        let read = with(&[&[insn::ldxb(v, 3, 2, DATA + offset)]]);
        let (lawful, taken) = left_by(&read, account.clone(), false, None);
        assert_eq!((lawful, taken), (Ok(()), true), "read at {offset}");
        let write = with(&[&[insn::mov64_imm(3, 1), insn::stxb(v, 2, 3, DATA + offset)]]);
        let (lawful, taken) = left_by(&write, account, false, None);
        assert_eq!((lawful.is_ok(), taken), (false, false), "foreign write at {offset}");
    }
}

/// The typed getter writes 24 bytes, the generic one 17. Put them back to back so
/// the first record's check must stop before the next call's nonzero header.
#[test]
fn both_rent_calls_share_one_tape() {
    use sbpf_zk_exec::{SYSVAR_RENT_ID, syscall_number::{GET_RENT_SYSVAR, GET_SYSVAR}};

    let v = SbpfVersion::V0;
    let mut code = vec![insn::mov64_reg(1, 10), insn::add64_imm(1, -24), insn::syscall(GET_RENT_SYSVAR)];
    // Write the sysvar id below the result buffer, then ask for the whole Rent account.
    for (i, word) in SYSVAR_RENT_ID.chunks_exact(8).enumerate() {
        code.extend(insn::lddw(5, u64::from_le_bytes(word.try_into().unwrap())));
        code.push(insn::stxdw(v, 10, 5, -64 + 8 * i as i16));
    }
    code.extend([
        insn::mov64_reg(1, 10), insn::add64_imm(1, -64),
        insn::mov64_reg(2, 10), insn::add64_imm(2, -24),
        insn::mov64_imm(3, 0), insn::mov64_imm(4, 17),
        insn::syscall(GET_SYSVAR), insn::exit(),
    ]);
    let mut chain = chain();
    chain.programs.deployed.push((MOVER, Program::new(v, code, 0, vec![])));
    let payer = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
    let ix = Instruction { program: MOVER, accounts: vec![(payer, true, false)], data: vec![] };
    let msg = evidence::message(&chain, 9, &payer, &[ix]);
    let run = PostedRun::reexecute(&chain, &msg, &[image(payer, [0; 32], vec![])], &Aside::default()).unwrap();
    let claim = run.claim(5);
    let exec = execute(&chain, &[run], &[claim]);
    let used = SemTileCounts::of(&exec);
    assert_eq!(used.activations[7], 20, "both digest passes over the typed and generic rent records");
    assert!(used.fits(&room()), "both rent calls must fit the registered evidence room: {used:?}");

    // Read the actual sparse call tape from the run's advice, in two-word cells.
    let heap = &exec.arena_words;
    let base = 2 * heap[2 * heap[1] as usize] as usize;
    let tape = base + 2 * heap[base + 44] as usize;
    assert_eq!(heap[base + 45], 8 + 11 + 1);
    assert_eq!((heap[tape], heap[tape + 16]), (u64::from(GET_RENT_SYSVAR), u64::from(GET_SYSVAR)));
    let inst = sbpf_evidence_book::opening(&chain).unwrap().instance();
    assert!(accepted(inst, heap.clone()).is_some());
    // Either charge, either returned rate, the typed padding, or the next call's sysvar id.
    for offset in [2, 10, 12, 16 + 2, 16 + 10, 16 + 16] {
        let mut other = heap.clone();
        other[tape + offset] ^= if offset == 12 { 1 << 8 } else { 1 };
        assert!(accepted(inst, other).is_none(), "changed rent tape word {offset}");
    }

    let proof = LastWireProof::of(sbpf_evidence_book(), exec, LastOpening::ROOM, &room(), [31; 32]).unwrap();
    proof.verify().unwrap();
}

/// Instructions of the deployed token program, two of which ask for the rent, and what a run of each takes. The ledger's own rules say what they leave.
#[test]
fn the_token_program_instructions() {
    let chain = chain().with_sparse_programs();
    let h = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
    let some = |k: [u8; 32]| [&1u32.to_le_bytes()[..], &k].concat();
    let [payer, src, dst, mint] = token_images(&h);
    let mint = Image { data: [&some(h)[..], &mint.data[36..]].concat(), ..mint };
    let empty = Image { data: [&[0; 64][..], &[0; 101]].concat().iter().enumerate().map(|(i, _)| src.data[i] * u8::from(!(64..72).contains(&i))).collect(), ..src.clone() };
    let blank_account = Image { data: vec![0; 165], ..src.clone() };
    let blank_mint = Image { data: vec![0; 82], ..mint.clone() };
    let n = 42u64.to_le_bytes();
    let w = |k| (k, false, true);
    let r = |k| (k, false, false);
    let me = (h, true, false);
    let cases: Vec<(&str, Vec<([u8; 32], bool, bool)>, Vec<u8>, Vec<&Image>)> = vec![
        ("Transfer", vec![w(SRC), w(DST), me], [&[3][..], &n].concat(), vec![&src, &dst]),
        ("Approve", vec![w(SRC), r(DST), me], [&[4][..], &n].concat(), vec![&src, &dst]),
        ("Revoke", vec![w(SRC), me], vec![5], vec![&src]),
        ("SetAuthority", vec![w(SRC), me], [&[6, 2, 1][..], &DST].concat(), vec![&src]),
        ("MintTo", vec![w(MINT), w(DST), me], [&[7][..], &n].concat(), vec![&mint, &dst]),
        ("Burn", vec![w(SRC), w(MINT), me], [&[8][..], &n].concat(), vec![&src, &mint]),
        ("CloseAccount", vec![w(SRC), w(DST), me], vec![9], vec![&empty, &dst]),
        ("InitializeAccount3", vec![w(SRC), r(MINT)], [&[18][..], &DST].concat(), vec![&blank_account, &mint]),
        ("InitializeMint2", vec![w(MINT)], [&[20, 6][..], &DST, &[0]].concat(), vec![&blank_mint]),
        ("TransferChecked to itself", vec![w(SRC), r(MINT), w(SRC), me], [&[12][..], &n, &[6]].concat(), vec![&src, &mint]),
    ];
    for (what, accounts, data, images) in cases {
        let message = evidence::message(&chain, 9, &h, &[Instruction { program: TOKEN, accounts, data }]);
        let place = evidence::ledger_accounts(&chain, &message, &[]).unwrap();
        let mut before = vec![payer.clone()];
        before.extend(images.into_iter().cloned());
        before.sort_by_key(|a| place.iter().position(|k| *k == a.pubkey));
        let run = PostedRun::reexecute(&chain, &message, &before, &Aside::default()).unwrap_or_else(|e| panic!("{what}: {e}"));
        let (units, claim) = (run.io().unwrap().cu_used, run.claim(5));
        let exec = execute(&chain, &[run], &[claim]);
        let counts = SemTileCounts::of(&exec);
        println!("{what}: {units} units, {counts:?}");
        assert!(counts.fits(&room()), "{what}");
    }
}

/// Who may be the payer, and whom a message may name: a wallet, and no address that a program derived, which may have an account above.
#[test]
fn wallets_and_derived_addresses() {
    let code = [insn::mov64_imm(0, 0), insn::exit()];
    let mut chain = chain();
    chain.programs.deployed.push((MOVER, elf::load_elf_bytes(&v0_elf(&code))));
    let chain = chain.with_sparse_programs();
    let wallet = |n: u8| SigningKey::from_bytes(&[n; 32]).verifying_key().to_bytes();
    let derived = (0..=255u8).map(|n| [n; 32]).find(|k| !sbpf_zk_exec::cpi::on_curve(k)).unwrap();
    let judge = |payer: [u8; 32], owner: [u8; 32], named: [u8; 32]| {
        let accounts = vec![(named, false, true), (payer, true, false)];
        let message = evidence::message(&chain, 3, &payer, &[Instruction { program: MOVER, accounts, data: vec![] }]);
        let before = [image(payer, owner, vec![]), Image { lamports: 0, ..image(named, [0; 32], vec![]) }];
        let lawful = PostedRun::reexecute(&chain, &message, &before, &Aside::default()).map(drop);
        let run = PostedRun::lawless(&chain, &message, &before, &Aside::default()).unwrap();
        let claim = run.claim(5);
        let taken = Stretch::new(&chain, &Ledger::default(), BEFORE, &[run], &[claim]).unwrap().execute(sbpf_evidence_book()).is_ok();
        (lawful.is_ok(), taken)
    };
    // Both forms of the sign bit and many ordinates.
    for n in 1..40 {
        assert_eq!(judge(wallet(n), [0; 32], wallet(n + 100)), (true, true), "{n}");
    }
    assert_eq!(judge(wallet(1), [0; 32], derived), (false, false), "an account that may live above");
    assert_eq!(judge(derived, [0; 32], wallet(1)), (false, false), "a payer that a program derived");
    assert_eq!(judge(wallet(1), MOVER, wallet(2)), (false, false), "a payer that a program has");
}

/// A token account that came down stays one: it cannot be closed here.
#[test]
fn a_token_account_from_above_stays() {
    let chain = chain().with_sparse_programs();
    let h = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
    let [payer, _, dst, _] = token_images(&h);
    let closing = Image { pubkey: SRC, ..dst.clone() };
    let accounts = vec![(SRC, false, true), (DST, false, true), (h, true, false)];
    let message = evidence::message(&chain, 9, &h, &[Instruction { program: TOKEN, accounts, data: vec![9] }]);
    for came in [false, true] {
        let aside = Aside::from(came.then_some((SRC, 8)).into_iter().collect::<evidence::Marks>());
        let before = [payer.clone(), closing.clone(), dst.clone()];
        assert_eq!(PostedRun::reexecute(&chain, &message, &before, &aside).is_ok(), !came);
        let run = PostedRun::lawless(&chain, &message, &before, &aside).unwrap();
        let claim = run.claim(5);
        assert_eq!(Stretch::new(&chain, &Ledger::default(), BEFORE, &[run], &[claim]).unwrap().execute(sbpf_evidence_book()).is_ok(), !came, "came down: {came}");
    }
}

/// No word of the advice can be changed so that the book says something else of the same message.
#[test]
fn a_changed_word_says_nothing_else() {
    let m = moved([60, 100], 1234, 9);
    let run = PostedRun::reexecute(&m.chain, &m.message, &m.before, &m.aside).unwrap();
    let claim = run.claim(5);
    let inst = sbpf_evidence_book::opening(&m.chain).unwrap().instance();
    let good = execute(&m.chain, &[run], &[claim]);
    let heap = &good.arena_words;
    let root = accepted(inst, heap.clone()).unwrap();
    let p = 2 * heap[1] as usize;
    let keys = 2 * heap[p + 6] as usize;
    // What the ledger knows and the book only states: the slot, and the numbers of the accounts that came down.
    let stated: Vec<usize> = std::iter::once(p + 2).chain((0..4).flat_map(|a| [keys + 8 * a + 2, keys + 8 * a + 3])).collect();
    let mut refused = 0;
    for at in (0..2 * heap[p] as usize + 124).filter(|at| !stated.contains(at)) {
        for bit in [0, 40] {
            let mut heap = heap.clone();
            heap[at] ^= 1 << bit;
            match accepted(inst, heap) {
                None => refused += 1,
                // A word that no lane reads.
                Some(r) => assert_eq!(r, root, "word {at}, bit {bit}"),
            }
        }
    }
    println!("{refused} changes refused");
    assert!(refused > 500);
}


/// The name of a program that is deployed on a ledger: with zeros for its address.
fn name_here(p: &Program) -> [u64; 4] {
    step::short(&ProgramEntry::of(p).digest(&[0; 32]))
}

/// A ledger with a program that anybody deployed on it, and a message that calls it: `MOVER`'s code, whose accounts did not come down.
struct Stranger {
    chain: Chain,
    /// Where the program is.
    at: [u8; 32],
    accounts: Vec<([u64; 4], Account)>,
    before: Vec<Image>,
    message: Vec<u8>,
}

impl Stranger {
    fn new() -> Self {
        Self::on(chain())
    }

    fn on(base: Chain) -> Self {
        let program = elf::load_elf_bytes(&v0_elf(&mover())).deployed_here();
        let home = deployed::home(&name_here(&program), 0);
        let at = dsig_solana_wire::ledger_run::bytes(&home);
        let chain = base.with_deployed([(at, program)].into_iter());
        assert_eq!(chain.digest(), base.digest());
        let h = SigningKey::from_bytes(&[0x61; 32]).verifying_key().to_bytes();
        let own = |k, d| Image { lamports: 50_000_000, ..image(k, at, d) };
        let before = vec![image(h, [0; 32], vec![]), own(FIRST, vec![3; 60]), own(SECOND, vec![5; 100])];
        let ix = Instruction {
            program: at,
            accounts: vec![(FIRST, false, true), (SECOND, false, true), (h, true, false), (FIRST, false, true)],
            data: 1234u64.to_le_bytes().to_vec(),
        };
        let message = evidence::message(&chain, 7, &h, &[ix]);
        let accounts = before
            .iter()
            .map(|a| (dg(&a.pubkey), evidence::step_account(&Image { lamports: 0, ..a.clone() }).unwrap()))
            .collect();
        Self { chain, at, accounts, before, message }
    }

    fn inst(&self) -> [u64; 4] {
        sbpf_evidence_book::opening(&self.chain).unwrap().instance()
    }

    /// The ledger before the deployment, with what the accounts hold.
    fn ledger(&self, more: Vec<([u64; 4], Account)>) -> Ledger {
        let l = Ledger::genesis([self.accounts.clone(), more].concat(), &[deployed::vk()]).unwrap();
        let mut b = Batch::new(self.inst(), &l);
        for a in &self.before {
            b.deposit(dg(&a.pubkey), a.lamports).unwrap();
        }
        b.ledger().clone()
    }

    /// The same with some account at the program's address.
    fn with(&self, vk: [u64; 4], name: [u64; 4], floor: Option<[u64; 4]>) -> Ledger {
        let mut a = step::account(&vk, &name);
        if let Account::Vk(v) = &mut a {
            v.floor = floor.map(|f| step::wide(&f));
        }
        self.ledger(vec![(dg(&self.at), a)])
    }

    fn name(&self) -> [u64; 4] {
        name_here(&self.chain.programs.deployed.last().unwrap().1)
    }
}

/// The words of the state that `l` is at, and of what shows the account at `k` in it, put in the place of those that the advice `heap` has.
fn moved_to(heap: &[u64], l: &Ledger, k: &[u64; 4]) -> Vec<u64> {
    let words = |b: Vec<u8>| -> Vec<u64> { b.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect() };
    let mut heap = heap.to_vec();
    // The roots of the accounts, of what was done and of the registry; then the vault, the fees, the slot and the bonds.
    let s = words(l.l1_opening());
    heap[32..36].copy_from_slice(&l.root());
    heap[36..44].copy_from_slice(&s[4..12]);
    heap[44..50].copy_from_slice(&[s[13], l.inbox, s[12], s[14], s[15], 0]);
    heap[50..54].copy_from_slice(&s[..4]);
    if let Some(o) = l.account_opening(k) {
        // After three digests: the record, how many trees, the siblings.
        let o = words(o);
        let table = 2 * heap[31] as usize;
        heap.resize(heap.len().next_multiple_of(4), 0);
        let sibs = heap.len() as u64 / 2;
        heap.extend(&o[37..]);
        heap.resize(heap.len() + 40, 0);
        heap[table + 1..table + 4].copy_from_slice(&[sibs, o[12 + 9], o[36]]);
        heap[table + 4..table + 8].copy_from_slice(&o[12 + 20..36]);
    }
    heap
}

/// A program that was deployed in an earlier batch is called: its record is in the state that the batch begins with, whose root the book says. Beside it each ledger that has not this program there.
#[test]
fn a_program_deployed_on_the_ledger() {
    check_deployment(Stranger::new());
    // The default custody network has no programs in its name. Repeat all the
    // opening and refusal cases for a deployment made on that network.
    let mut base = chain();
    base.programs.deployed.clear();
    check_deployment(Stranger::on(base));
}

fn check_deployment(s: Stranger) {
    let home = dg(&s.at);
    let inst = s.inst();
    // Two batches: the deployment, and the call.
    let empty = s.ledger(vec![]);
    let mut first = Batch::new(inst, &empty);
    assert_eq!(first.create(deployed::vk(), None, s.name(), 0).unwrap(), home);
    first.run().unwrap();
    let after = first.ledger().clone();
    let run = PostedRun::reexecute(&s.chain, &s.message, &s.before, &Aside::default()).unwrap();
    assert_ne!(run.after()[1..], s.before[1..]);
    let mut second = Batch::new(inst, &after);
    let payer = dg(&s.before[0].pubkey);
    second.call(payer, 0, payer, run.transaction()).unwrap();
    second.run().unwrap();
    let claims = second.claims().to_vec();
    let stretch = |l: &Ledger| Stretch::new(&s.chain, l, BEFORE, &[run.clone()], &claims);
    let good = stretch(&after).unwrap().execute(sbpf_evidence_book()).unwrap();
    assert_eq!(good.statement.outs, sbpf_evidence_book::outs(1, &after.root()));
    println!("a deployed program: {:?}", SemTileCounts::of(&good));
    let said = |heap: Vec<u64>| {
        let x = sbpf_evidence_book().execute_with_args(24, 0, 0, &inst, 1 << 29, BEFORE, heap).ok()?;
        (x.statement.outcome == SemOutcome::Ok).then_some((x.statement.settled_root, x.statement.outs))
    };
    let heap = &good.arena_words;
    assert!(said(heap.clone()).is_some());

    // The ledger's own code and the book, of each other state. In the first the record is there, with money in it.
    let mut paid = Batch::new(inst, &after);
    paid.deposit(home, 77).unwrap();
    let far = [9, 9, 9, 9];
    let another = deployed::home(&s.name(), 1);
    let cases = [
        ("the same program with more", paid.ledger().clone(), home, true),
        ("another name", s.with(deployed::vk(), far, None), home, false),
        ("another key", s.with(far, s.name(), None), home, false),
        ("a floor", s.with(deployed::vk(), s.name(), Some(far)), home, false),
        ("the record of another address", s.ledger(vec![(another, step::account(&deployed::vk(), &s.name()))]), another, false),
        ("deployed by this very batch", empty, home, false),
    ];
    for (what, l, k, fine) in cases {
        assert_eq!(stretch(&l).is_ok(), fine, "{what}");
        let told = said(moved_to(heap, &l, &k));
        assert_eq!(told.map(|t| t.1), fine.then(|| sbpf_evidence_book::outs(1, &l.root())), "{what}");
    }

    // One word of what every lane reads, and of what shows the program.
    let p = 2 * heap[1] as usize;
    let table = 2 * heap[31] as usize;
    let sibs = 2 * heap[table + 1] as usize;
    for (what, at) in [("the genesis program count", 24), ("the root", 32), ("the accounts", 50), ("the count", table + 2), ("how many trees", table + 3), ("what it holds", table + 4), ("a sibling", sibs + 5), ("the last sibling", sibs + 127),
        ("no program was deployed", 30), ("which one is called", p + 11)] {
        let mut heap = heap.clone();
        heap[at] ^= 1;
        assert!(said(heap).is_none(), "{what}");
    }
}

/// A producer who says nothing of a deployed program that a message names would have the message write an account there. The ledger has another kind of account at the address, so no batch has that claim.
#[test]
fn a_deployed_program_is_no_account_of_a_message() {
    let s = Stranger::new();
    let h = s.before[0].pubkey;
    let empty = s.ledger(vec![]);
    let there = s.with(deployed::vk(), s.name(), None);
    // The counter's message, with the program's address behind its own accounts.
    let old = image(COUNTER, PROGRAM, [&h[..], &40u64.to_le_bytes()].concat());
    let aside = Aside::from([(COUNTER, 1)].into_iter().collect::<evidence::Marks>());
    let add = Instruction { program: PROGRAM, accounts: vec![(COUNTER, false, true), (h, true, false), (s.at, false, false)], data: vec![7] };
    let message = evidence::message(&s.chain, 101, &h, &[add]);
    let batch = |l: &Ledger, run: &PostedRun| {
        let mut b = Batch::new(s.inst(), l);
        b.arrive(dg(&COUNTER), old.lamports, dg(&h), marked(1, &PROGRAM, &old.data)).unwrap();
        b.call(dg(&h), 0, dg(&h), run.transaction()).and_then(|()| b.run()).is_ok()
    };
    // Where it is known as a program, the message writes two accounts, on a ledger that has it.
    let known = PostedRun::reexecute(&s.chain, &message, &[s.before[0].clone(), old.clone()], &aside).unwrap();
    assert_eq!(known.transaction().writes.len(), 2);
    let claim = known.claim(1);
    let told = Stretch::new(&s.chain, &there, BEFORE, &[known.clone()], std::slice::from_ref(&claim)).unwrap().execute(sbpf_evidence_book()).unwrap();
    assert!(batch(&there, &known));
    // The producer's own word that this is no program leaves the book with an account that is not what the message has.
    let keys = 2 * told.arena_words[2 * told.arena_words[1] as usize + 6] as usize;
    let place = (0..4).find(|i| told.arena_words[keys + 8 * i + 6] != 0).unwrap();
    let mut heap = told.arena_words.clone();
    heap[keys + 8 * place + 6] = 0;
    assert!(accepted(s.inst(), heap).is_none());
    // Told as the chain's name alone has it, the message writes the address: fine where nothing is, and in no batch of a ledger that has the program.
    let blind = s.chain.with_deployed(std::iter::empty());
    let nothing = Image { lamports: 0, ..image(s.at, [0; 32], vec![]) };
    let mut images = vec![s.before[0].clone(), old.clone(), nothing];
    let order = evidence::ledger_accounts(&blind, &message, &[]).unwrap();
    images.sort_by_key(|a| order.iter().position(|k| *k == a.pubkey));
    let run = PostedRun::lawless(&blind, &message, &images, &aside).unwrap();
    assert_eq!(run.transaction().writes.len(), 3);
    assert!(batch(&empty, &run) && !batch(&there, &run));
}

/// A program that makes its first account sixteen bytes long and writes the first byte of its instruction there. The payer comes after the account, whose room for growth begins at its data.
fn maker() -> Vec<u64> {
    let v = SbpfVersion::V0;
    vec![
        insn::mov64_imm(3, 16),
        insn::stxdw(v, 1, 3, 88),
        // The account has no data yet: eleven words, its room and a word; the payer the same; the length of the instruction's data.
        insn::mov64_reg(2, 1),
        insn::add64_imm(2, 8 + 2 * (88 + 10_240 + 8) + 8),
        insn::ldxb(v, 4, 2, 0),
        insn::stxb(v, 1, 4, 96),
        insn::mov64_imm(0, 0),
        insn::exit(),
    ]
}

/// A new address is given to a program that anybody deployed, and the program makes it an account of its own: Solana's runtime, the ledger and the book agree. Then each thing that the book asks
/// of such a message, changed.
#[test]
fn an_account_for_a_deployed_program() {
    use litesvm::LiteSVM;
    use solana_address::Address as Pubkey;
    use solana_instruction::{AccountMeta, Instruction as SvmIx};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use solana_transaction::Transaction as SvmTx;

    const RENT_OF_NOTHING: u64 = 128 * 2575;
    let elf_ = v0_elf(&maker());
    let program = elf::load_elf_bytes(&elf_).deployed_here();
    let name = name_here(&program);
    let home = deployed::home(&name, 0);
    let at = dsig_solana_wire::ledger_run::bytes(&home);
    let chain = chain().with_deployed([(at, program)].into_iter());
    let inst = sbpf_evidence_book::opening(&chain).unwrap().instance();
    let [new, payer] = [[0x62; 32], [0x61; 32]].map(Keypair::new_from_array);
    let [n, h] = [&new, &payer].map(|k| k.pubkey().to_bytes());
    let wallet = |k, lamports| Image { lamports, ..image(k, [0; 32], vec![]) };
    let assign = |to: [u8; 32]| {
        let data = [&[1, 0, 0, 0][..], &to].concat();
        evidence::message(&chain, 1, &n, &[Instruction { program: [0; 32], accounts: vec![(n, true, true)], data }])
    };
    let make = Instruction { program: at, accounts: vec![(n, false, true), (h, true, false)], data: vec![9] };
    let make = evidence::message(&chain, 2, &h, &[make]);

    // What Solana does.
    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    svm.add_program(Pubkey::new_from_array(at), &elf_).unwrap();
    svm.airdrop(&new.pubkey(), 5_005_000).unwrap();
    svm.airdrop(&payer.pubkey(), 5_000_000).unwrap();
    let of = |svm: &LiteSVM, k: &Keypair| {
        let a = svm.get_account(&k.pubkey()).unwrap();
        Image { pubkey: k.pubkey().to_bytes(), owner: a.owner.to_bytes(), data: a.data, lamports: a.lamports, executable: a.executable }
    };
    let ix = SvmIx { program_id: Pubkey::new_from_array([0; 32]), accounts: vec![AccountMeta::new(new.pubkey(), true)], data: [&[1, 0, 0, 0][..], &at].concat() };
    let done = svm.send_transaction(SvmTx::new_signed_with_payer(&[ix], Some(&new.pubkey()), &[&new], svm.latest_blockhash())).unwrap();
    let given = of(&svm, &new);
    let ix = SvmIx { program_id: Pubkey::new_from_array(at), accounts: vec![AccountMeta::new(new.pubkey(), false), AccountMeta::new_readonly(payer.pubkey(), true)], data: vec![9] };
    svm.send_transaction(SvmTx::new_signed_with_payer(&[ix], Some(&payer.pubkey()), &[&payer], svm.latest_blockhash())).unwrap();
    let made = of(&svm, &new);
    assert_eq!((given.owner, given.lamports, made.data.len(), made.data[0]), (at, 5_000_000, 16, 9));

    // The same on a ledger that has the program, both in one batch.
    let there = [(home, step::account(&deployed::vk(), &name))];
    let genesis = Ledger::genesis(there.to_vec(), &[deployed::vk()]).unwrap();
    let a = PostedRun::reexecute(&chain, &assign(at), &[wallet(n, 5_005_000)], &Aside::default()).unwrap();
    assert_eq!(a.after(), std::slice::from_ref(&given));
    a.check_capture(done.compute_units_consumed, 0, std::slice::from_ref(&given)).unwrap();
    let b = PostedRun::reexecute(&chain, &make, &[wallet(h, 5_000_000), given.clone()], &Aside::default()).unwrap();
    assert_eq!(b.after()[1], made);
    let mut batch = Batch::new(inst, &genesis);
    batch.call(dg(&n), 5_005_000, dg(&n), a.transaction()).unwrap();
    batch.call(dg(&h), 5_000_000, dg(&h), b.transaction()).unwrap();
    batch.run().unwrap();
    let claims = batch.claims().to_vec();
    let both = Stretch::new(&chain, &genesis, BEFORE, &[a.clone(), b.clone()], &claims).unwrap().execute(sbpf_evidence_book()).unwrap();
    println!("an account and its program's run: {:?}", SemTileCounts::of(&both));
    let last = Stretch::new(&chain, &genesis, BEFORE, std::slice::from_ref(&a), &claims[..1]).unwrap().execute(sbpf_evidence_book()).unwrap();
    let cap = room();
    assert!(SemTileCounts::of(&both).fits(&cap) && SemTileCounts::of(&last).fits(&cap));

    // Who gets no address so, by the ledger's rules and by the book: a program of the chain's name, an address where no program is, and any program where the address has less than its rent.
    let refused = |to, lamports| PostedRun::reexecute(&chain, &assign(to), &[wallet(n, lamports)], &Aside::default()).map(drop).unwrap_err();
    refused(PROGRAM, 5_005_000);
    refused([0xee; 32], 5_005_000);
    refused(at, 5_000 + RENT_OF_NOTHING - 1);
    let down = Aside::from([(n, 1)].into_iter().collect::<evidence::Marks>());
    assert!(PostedRun::reexecute(&chain, &assign(at), &[wallet(n, 5_005_000)], &down).is_err(), "an address that came down");
    let least = PostedRun::reexecute(&chain, &assign(at), &[wallet(n, 5_000 + RENT_OF_NOTHING)], &Aside::default()).unwrap();
    let claim = least.claim(3);
    let least = Stretch::new(&chain, &genesis, BEFORE, &[least], &[claim]).unwrap().execute(sbpf_evidence_book()).unwrap();
    let heap = &least.arena_words;
    let root = accepted(inst, heap.clone()).unwrap();
    let p = 2 * heap[1] as usize;
    let changed = |f: &dyn Fn(&mut Vec<u64>)| {
        let mut h = heap.clone();
        f(&mut h);
        accepted(inst, h)
    };
    assert_ne!(changed(&|h| h[p] += 1).unwrap(), root, "more lamports are another claim");
    assert_eq!(changed(&|h| h[p] -= 1), None, "a lamport less than the rent");
    assert_eq!(changed(&|h| h[p + 5] = 0), None, "a program that is not said to be deployed here");
    assert_eq!(changed(&|h| h[54] = 25), None, "read as a run");
    assert_eq!(changed(&|h| h[54] = 43), None, "read by another region");
    let words = 2 * heap[p + 4] as usize;
    for at in 0..19 {
        for bit in [0, 33] {
            // The last word has five bytes.
            assert_eq!(changed(&|h| h[words + at] ^= 1 << bit), None, "word {at} of the message, bit {bit}");
        }
    }
    // The program is not on the ledger that the batch begins with.
    let without = Ledger::genesis(vec![], &[deployed::vk()]).unwrap();
    assert!(Stretch::new(&chain, &without, BEFORE, std::slice::from_ref(&a), &claims[..1]).is_err());
    assert_eq!(accepted(inst, moved_to(heap, &without, &home)), None);
}

#[test]
#[ignore = "proves three LastWireProofs and checks closing::room() fit (~2m)"]
fn proves_universal_room_and_fits_closing() {
    let chain = chain().with_sparse_programs();
    let (runs, claims, _) = counter_and_token_runs(&chain);
    let before = [7; 4];
    let vm = sbpf_evidence_book();
    let cap = room();
    let base_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("artifacts/sem_vm/verifier");
    let desc_dir = base_dir.join(sbpf_evidence_book::SHAPE);

    let cases: [(&str, SemExecution); 3] = [
        (
            "counter",
            Stretch::new(&chain, &Ledger::default(), before, &runs[..1], &claims[..1])
                .unwrap()
                .execute(vm)
                .unwrap(),
        ),
        (
            "token",
            Stretch::new(&chain, &Ledger::default(), before, &runs[1..], &claims[1..])
                .unwrap()
                .execute(vm)
                .unwrap(),
        ),
        (
            "both",
            Stretch::new(&chain, &Ledger::default(), before, &runs, &claims)
                .unwrap()
                .execute(vm)
                .unwrap(),
        ),
    ];

    let mut observed = Vec::new();
    for (i, (label, exec)) in cases.into_iter().enumerate() {
        let started = std::time::Instant::now();
        let proof =
            LastWireProof::of(vm, exec, LastOpening::ROOM, &cap, [i as u8; 32]).unwrap();
        let proved = started.elapsed();
        proof.verify().unwrap();
        println!("{label}: proved in {proved:?}, verified in {:?}", started.elapsed() - proved);
        let cost = observe(&base_dir, &desc_dir, &proof);
        println!(
            "{label}: proof_bytes={} verifier={cost:?}",
            proof.proof.to_bytes().len()
        );
        observed.push((label, cost));
    }

    let first = fold::room("open").unwrap().full().unwrap();
    let (one, _) = first.prove_child("open", [4; 32]).unwrap();
    let step_v = observe(&base_dir, &base_dir.join("open"), &one.proof);
    for (label, cost) in &observed {
        assert!(pair(&format!("{label}+open"), cost, &step_v));
    }

    let keys = fold::Keys::read(&base_dir).unwrap();
    let small_b = fold::room("small").unwrap().full().unwrap();
    let s_inst = *small_b.instance();
    let (s1, s_after) = small_b.prove_child("small", [5; 32]).unwrap();
    let (s2, _) = Batch::new(s_inst, &s_after)
        .prove_child("small", [6; 32])
        .unwrap();
    let folded = fold::fold_book()
        .prove_child(&s_inst, &keys, &[&s1, &s2], [7; 32])
        .unwrap();
    let fold_v = observe(&base_dir, &base_dir.join("fold"), &folded.proof);
    for (label, cost) in &observed {
        assert!(pair(&format!("{label}+fold"), cost, &fold_v));
    }
}

/// What a stretch of so many runs costs to prove, half of them the counter's and half `TransferChecked`, in a room of just its own counts.
#[test]
#[ignore = "a measurement, up to 64 runs in one proof"]
fn what_a_batch_costs() {
    let chain = chain().with_sparse_programs();
    let (runs, _, _) = counter_and_token_runs(&chain);
    let peak = || {
        let status = fs::read_to_string("/proc/self/status").unwrap_or_default();
        status.lines().find_map(|l| l.strip_prefix("VmHWM:")).map_or(String::new(), |x| x.trim().to_owned())
    };
    for n in [1, 2, 16, 64] {
        let runs: Vec<PostedRun> = runs.iter().cycle().take(n).cloned().collect();
        let claims: Vec<Claim> = runs.iter().map(|r| r.claim(5)).collect();
        let started = std::time::Instant::now();
        let exec = execute(&chain, &runs, &claims);
        let executed = started.elapsed();
        let counts = SemTileCounts::of(&exec);
        let started = std::time::Instant::now();
        let proof = LastWireProof::of(sbpf_evidence_book(), exec, LastOpening::ROOM, &counts, [n as u8; 32]).unwrap();
        let proved = started.elapsed();
        proof.verify().unwrap();
        println!("{n} runs: laid out and run in {executed:?}, proved in {proved:?}, {} bytes, peak memory of the process {}, {counts:?}", proof.proof.to_bytes().len(), peak());
    }
}

fn observe(verifier_dir: &Path, desc_dir: &Path, p: &LastWireProof) -> SemTileCounts {
    let desc = Descriptor::from_bytes(&fs::read(desc_dir.join("verifier.desc")).unwrap()).unwrap();
    let heap = desc.main_block(&p.streams().unwrap()).unwrap();
    let vm = SemVmProgram::from_lean_book_bytes(
        &fs::read(verifier_dir.join("verifier.sembook")).unwrap(),
    )
    .unwrap();
    let exec = vm.execute(0, 0, 0, 1 << 40, [0; 4], heap).unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);
    SemTileCounts::of(&exec)
}

/// The two child verifiers share the first nine regions of the closing book.
/// This checks their combined cost. The full closing also runs its own regions.
fn pair(label: &str, a: &SemTileCounts, b: &SemTileCounts) -> bool {
    const REGIONS: usize = 9;
    let mut cap = closing::room();
    cap.activations.truncate(REGIONS);
    if a.activations.len() != REGIONS || b.activations.len() != REGIONS {
        return false;
    }
    let Some(activations) = a.activations.iter().zip(&b.activations)
        .map(|(x, y)| x.checked_add(*y)).collect::<Option<Vec<_>>>()
    else { return false };
    let Some(arena_words) = a.arena_words.checked_add(b.arena_words) else { return false };
    let Some(hash_ops) = a.hash_ops.checked_add(b.hash_ops) else { return false };
    let total = SemTileCounts { activations, arena_words, hash_ops };
    let fits = total.fits(&cap);
    println!("{label}: verifier pair {total:?}, capacity {cap:?}, fits={fits}");
    fits
}

#[test]
fn verifier_pair_checks_every_limit_and_width() {
    let empty = || SemTileCounts { activations: vec![0; 9], arena_words: 0, hash_ops: 0 };
    let mut full = closing::room();
    full.activations.truncate(9);
    assert!(pair("exact", &full, &empty()));
    for i in 0..9 {
        let mut extra = empty();
        extra.activations[i] = 1;
        assert!(!pair("extra region row", &full, &extra));
    }
    assert!(!pair("extra hash", &full, &SemTileCounts { hash_ops: 1, ..empty() }));
    assert!(!pair("extra word", &full, &SemTileCounts { arena_words: 1, ..empty() }));
    for n in [8, 10] {
        let wrong = SemTileCounts { activations: vec![0; n], ..empty() };
        assert!(!pair("wrong width", &wrong, &empty()));
        assert!(!pair("same wrong width", &wrong, &wrong));
    }
}

/// Build a valid deployable sBPF v0 ELF whose `.text` begins at `sh_addr = sh_offset = 0x120`
/// (matching `spl_token.so`, so `text_vaddr = 0x1_0000_0120`) and executes an indirect `callx`
/// (`0x8d`) to `0x1_0000_0120 + 8 * 8` (slot 8). Slot 8 performs the token balance update and
/// returns `0`, while slot `8 + 36 = 44` (where the old hardcoded `text_vaddr = 0x1_0000_0000`
/// lands, since `0x120 / 8 = 36`) is a decoy returning error `42`.
fn build_v0_callx_offset_elf() -> Vec<u8> {
    let v = SbpfVersion::V0;
    let [lddw_lo, lddw_hi] = insn::lddw(4, 0x1_0000_0120 + 8 * 8);
    let mut slots: Vec<u64> = vec![
        insn::mov64_reg(2, 1),          // 0: r2 = input
        insn::add64_imm(2, 41785),      // 1: r2 = &ix_data[1] (amount low byte)
        insn::ldxb(v, 3, 2, 0),         // 2: r3 = amount (42)
        lddw_lo,                        // 3: r4 = 0x1_0000_0160 (slot 8 under text_vaddr=0x1_0000_0120)
        lddw_hi,                        // 4
        insn::callx(v, 4),              // 5: callx r4 -> slot 8 (or slot 44 under buggy 0x1_0000_0000)
        insn::exit(),                   // 6: return helper's r0
        insn::mov64_imm(0, 99),         // 7: unreachable filler
        // Slot 8..17: honest target at 0x1_0000_0120 + 8 * 8 = 0x1_0000_0160
        insn::ldxdw(v, 5, 1, 160),      // 8: r5 = SRC.amount
        insn::sub64_reg(5, 3),          // 9: r5 -= amount
        insn::stxdw(v, 1, 5, 160),      // 10: SRC.amount = r5
        insn::mov64_reg(2, 1),          // 11: r2 = input
        insn::add64_imm(2, 21088),      // 12: r2 = &DST.amount
        insn::ldxdw(v, 5, 2, 0),        // 13: r5 = DST.amount
        insn::add64_reg(5, 3),          // 14: r5 += amount
        insn::stxdw(v, 2, 5, 0),        // 15: DST.amount = r5
        insn::mov64_imm(0, 0),          // 16: r0 = 0
        insn::exit(),                   // 17: return to slot 6
    ];
    while slots.len() < 44 {
        slots.push(insn::mov64_imm(0, 99));
    }
    // Slot 44..45: decoy at pc = 8 + 0x120 / 8 = 44 (reached if text_vaddr were 0x1_0000_0000).
    slots.push(insn::mov64_imm(0, 42));
    slots.push(insn::exit());
    assert_eq!(slots.len(), 46);
    v0_elf(&slots)
}

/// A deployable sBPF v0 file of this code, with `.text` at `0x120`.
fn v0_elf(slots: &[u64]) -> Vec<u8> {
    let text_off: u64 = 0x120;
    let text_len: u64 = (slots.len() * 8) as u64;
    let shstrtab: &[u8] = b"\0.text\0.shstrtab\0";
    let shstr_off = text_off + text_len;
    let shoff = (shstr_off + shstrtab.len() as u64).next_multiple_of(8);

    let mut elf = vec![0u8; 64];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..18].copy_from_slice(&3u16.to_le_bytes()); // ET_DYN
    elf[18..20].copy_from_slice(&247u16.to_le_bytes()); // EM_BPF
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[24..32].copy_from_slice(&text_off.to_le_bytes()); // e_entry = 0x120
    elf[32..40].copy_from_slice(&64u64.to_le_bytes()); // e_phoff
    elf[40..48].copy_from_slice(&shoff.to_le_bytes()); // e_shoff
    elf[48..52].copy_from_slice(&0u32.to_le_bytes()); // e_flags = SBPF v0
    elf[52..54].copy_from_slice(&64u16.to_le_bytes()); // e_ehsize
    elf[54..56].copy_from_slice(&56u16.to_le_bytes()); // e_phentsize
    elf[56..58].copy_from_slice(&1u16.to_le_bytes()); // e_phnum
    elf[58..60].copy_from_slice(&64u16.to_le_bytes()); // e_shentsize
    elf[60..62].copy_from_slice(&3u16.to_le_bytes()); // e_shnum
    elf[62..64].copy_from_slice(&2u16.to_le_bytes()); // e_shstrndx

    // Program header 0: PT_LOAD (PF_R | PF_X) at 0x120
    elf.extend_from_slice(&1u32.to_le_bytes()); // p_type = PT_LOAD
    elf.extend_from_slice(&5u32.to_le_bytes()); // p_flags = PF_R | PF_X
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_offset
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_vaddr
    elf.extend_from_slice(&text_off.to_le_bytes()); // p_paddr
    elf.extend_from_slice(&text_len.to_le_bytes()); // p_filesz
    elf.extend_from_slice(&text_len.to_le_bytes()); // p_memsz
    elf.extend_from_slice(&4096u64.to_le_bytes()); // p_align
    assert_eq!(elf.len(), 120);
    elf.resize(text_off as usize, 0);
    for w in slots {
        elf.extend_from_slice(&w.to_le_bytes());
    }
    elf.extend_from_slice(shstrtab);
    elf.resize(shoff as usize, 0);

    // Section 0: SHT_NULL
    elf.extend_from_slice(&[0u8; 64]);
    // Section 1: .text (sh_addr = sh_offset = 0x120)
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_name = ".text"
    elf.extend_from_slice(&1u32.to_le_bytes()); // sh_type = SHT_PROGBITS
    elf.extend_from_slice(&6u64.to_le_bytes()); // sh_flags = SHF_ALLOC | SHF_EXECINSTR
    elf.extend_from_slice(&text_off.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&text_off.to_le_bytes()); // sh_offset
    elf.extend_from_slice(&text_len.to_le_bytes()); // sh_size
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&8u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    // Section 2: .shstrtab
    elf.extend_from_slice(&7u32.to_le_bytes()); // sh_name = ".shstrtab"
    elf.extend_from_slice(&3u32.to_le_bytes()); // sh_type = SHT_STRTAB
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_flags
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_addr
    elf.extend_from_slice(&shstr_off.to_le_bytes()); // sh_offset
    elf.extend_from_slice(&(shstrtab.len() as u64).to_le_bytes()); // sh_size
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_link
    elf.extend_from_slice(&0u32.to_le_bytes()); // sh_info
    elf.extend_from_slice(&1u64.to_le_bytes()); // sh_addralign
    elf.extend_from_slice(&0u64.to_le_bytes()); // sh_entsize
    elf
}

#[test]
fn v0_callx_with_nonzero_text_offset_matches_solana() {
    use litesvm::LiteSVM;
    use solana_account::Account as SvmAccount;
    use solana_address::Address as Pubkey;
    use solana_instruction::{AccountMeta, Instruction as SvmIx};
    use solana_keypair::Keypair;
    use solana_signer::Signer;
    use solana_transaction::Transaction as SvmTx;

    let elf_bytes = build_v0_callx_offset_elf();

    // 1. Real Solana runtime (LiteSVM / Agave solana-sbpf): callx jumps to slot 8 (SRC: 1000->958, DST: 0->42).
    let prog_pk = Pubkey::new_from_array([0xca; 32]);
    let src_pk = Pubkey::new_from_array(SRC);
    let mint_pk = Pubkey::new_from_array(MINT);
    let dst_pk = Pubkey::new_from_array(DST);
    let payer_kp = Keypair::new_from_array([0x61; 32]);
    let h = payer_kp.pubkey().to_bytes();

    let make_token_data = |amount: u64| {
        let mut data = vec![0u8; 165];
        data[..32].copy_from_slice(&MINT);
        data[32..64].copy_from_slice(&h);
        data[64..72].copy_from_slice(&amount.to_le_bytes());
        data[108] = 1;
        data
    };
    let mut mint_data = vec![0u8; 82];
    mint_data[36..44].copy_from_slice(&1000u64.to_le_bytes());
    mint_data[44..46].copy_from_slice(&[6, 1]);

    let mut svm = LiteSVM::new().with_mainnet_features().with_builtins();
    svm.add_program(prog_pk, &elf_bytes)
        .expect("Agave LiteSVM loads valid v0 callx ELF");
    svm.airdrop(&payer_kp.pubkey(), 10_000_000_000).unwrap();
    for (pk, data) in [
        (src_pk, make_token_data(1000)),
        (mint_pk, mint_data.clone()),
        (dst_pk, make_token_data(0)),
    ] {
        svm.set_account(
            pk,
            SvmAccount {
                lamports: 5_000_000,
                data,
                owner: prog_pk,
                executable: false,
                rent_epoch: u64::MAX,
            },
        )
        .unwrap();
    }
    let ix_data = [&[12u8][..], &42u64.to_le_bytes(), &[6u8]].concat();
    let svm_ix = SvmIx {
        program_id: prog_pk,
        accounts: vec![
            AccountMeta::new(src_pk, false),
            AccountMeta::new_readonly(mint_pk, false),
            AccountMeta::new(dst_pk, false),
            AccountMeta::new_readonly(payer_kp.pubkey(), true),
        ],
        data: ix_data.clone(),
    };
    let tx = SvmTx::new_signed_with_payer(
        &[svm_ix],
        Some(&payer_kp.pubkey()),
        &[&payer_kp],
        svm.latest_blockhash(),
    );
    svm.send_transaction(tx)
        .expect("LiteSVM v0 callx execution succeeds at slot 8");
    let svm_src = svm.get_account(&src_pk).unwrap();
    let svm_dst = svm.get_account(&dst_pk).unwrap();
    assert_eq!(&svm_src.data[64..72], &958u64.to_le_bytes());
    assert_eq!(&svm_dst.data[64..72], &42u64.to_le_bytes());

    // 2. panzk-vm loader preserves text_vaddr = 0x1_0000_0120, and sbpfEvidenceBook accepts the exact run.
    let v0_prog = elf::load_elf_bytes(&elf_bytes);
    assert_eq!(v0_prog.text_vaddr(), 0x1_0000_0120);
    assert_eq!(ProgramEntry::of(&v0_prog).text_vaddr, 0x1_0000_0120);
    assert_eq!(ProgramEntry::of(&v0_prog).stack_len, 131_072);

    let mut c = chain();
    c.programs.deployed[1].1 = v0_prog.clone();
    let c = c.with_sparse_programs();
    let spl_imgs = [
        image(h, [0; 32], vec![]),
        image(SRC, TOKEN, make_token_data(1000)),
        image(DST, TOKEN, make_token_data(0)),
        image(MINT, TOKEN, mint_data),
    ];
    let transfer = Instruction {
        program: TOKEN,
        accounts: vec![
            (SRC, false, true),
            (MINT, false, false),
            (DST, false, true),
            (h, true, false),
        ],
        data: ix_data,
    };
    let token_msg = evidence::message(&c, 202, &h, &[transfer]);
    let run = PostedRun::replay(&c, &token_msg, &spl_imgs, &Aside::default(), 0).unwrap();
    assert_eq!(run.after()[1].data[64..72], svm_src.data[64..72]);
    assert_eq!(run.after()[2].data[64..72], svm_dst.data[64..72]);

    let initial = spl_imgs[1..]
        .iter()
        .cloned()
        .map(|mut x| {
            x.lamports = 0;
            (dg(&x.pubkey), evidence::step_account(&x).unwrap())
        })
        .collect();
    let ledger = Ledger::genesis_with(initial, &[], &[dg(&MINT)]).unwrap();
    let inst = Opening {
        id: c.id,
        chain: c.digest(),
    }
    .instance();
    let mut batch = Batch::new(inst, &ledger);
    for x in &spl_imgs[1..] {
        batch.deposit(dg(&x.pubkey), x.lamports).unwrap();
    }
    batch.call(dg(&h), 5_000_000, dg(&h), run.transaction()).unwrap();
    let claims = batch.claims().to_vec();
    let exec = Stretch::new(&c, &Ledger::default(), [9; 4], &[run], &claims)
        .unwrap()
        .execute(sbpf_evidence_book())
        .unwrap();
    assert_eq!(exec.statement.outcome, SemOutcome::Ok);

    // 3. Contrast: forcing the old hardcoded text_vaddr = 0x1_0000_0000 jumps 36 slots too far
    //    into the decoy at slot 44 and diverges with exit_code = 42!
    let mut buggy_exit = None;
    let _ = evidence::walk(&c, &token_msg, &spl_imgs, &Aside::default(), &Default::default(), &mut |_, t, ix| {
        let (mut input, _) = v0_prog.start(t, ix, INSTRUCTION_UNITS, Some(&RENT)).unwrap();
        assert_eq!(input.layout.text_vaddr, 0x1_0000_0120);
        input.layout.gaps = true;
        input.layout.stack_len = sbpf_evidence_book::legacy_stack_len(&v0_prog);
        input.layout.text_vaddr = 0x1_0000_0000;
        let (_, io, _) = sbpf_zk_exec::execute_sparse_run(&input, v0_prog.sparse_image()).unwrap();
        buggy_exit = Some(io.exit_code);
        Err("expected divergence".into())
    });
    assert_eq!(buggy_exit, Some(42));
}
