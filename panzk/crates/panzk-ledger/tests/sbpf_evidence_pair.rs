// SPDX-License-Identifier: AGPL-3.0-or-later
//! A fixed descriptor recorded from a singleton must verify a real two-call
//! trace and close its one paid claim. The replacement key is in memory
//! for this test only. The installed key must still refuse the new trace.
#[path = "sbpf_posted_pair/fixture.rs"]
mod fixture;

use dsig_solana_wire::claim_run::dg;
use fixture::{Case, BALANCE, COUNTER, CREDIT};
use panzk_ledger::{
    sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram},
    solana_squared::{evidence::step_account_of, step::{
        Batch, Root, chain, claims::{self, Claim, EvItem},
        closing::{self, Shown, descriptor}, fold::{self, Keys, ROOMS},
        last_wire::{LastOpening, LastWireProof},
        sbpf_closing::{self, Engine, Executed},
        sbpf_evidence_book::{self as book, PostedRun, Stretch},
    }},
    verifier_machine::Descriptor,
};
use std::{fs, path::Path, time::Instant};

const ZERO: Root = [0; 4];

fn output(vm: &SemVmProgram, inst: &Root, heap: Vec<u64>) -> Option<Root> {
    let x = vm.execute_with_args(24, 0, 0, inst, 1 << 29, ZERO, heap).ok()?;
    (x.statement.outcome == SemOutcome::Ok).then_some(x.statement.settled_root)
}

// Go below Stretch::new and all Rust checks. In particular the intermediate
// account is absent from the claim, so matching just the net leaves is insufficient.
fn controls(vm: &SemVmProgram, inst: &Root, exec: &SemExecution) {
    let h = &exec.arena_words;
    let word = |i: usize| 2 * h[i] as usize;
    let p = word(1);
    let (a, b, msg) = (word(p), word(p + 3), word(p + 4));
    let keys = |at| word(at + 6);
    let counter = |at| word(keys(at) + 8);
    let (x, y, net) = (counter(a), counter(b), counter(p));
    assert_eq!([h[a + 3], h[b + 3]], [143, 149]);
    assert_eq!([h[a + 1], h[b + 1]], [328, 130]);
    assert_eq!(h[p + 5], 146);
    assert_eq!(h[msg].to_le_bytes(), *b"SSQPLD01");
    assert_eq!(h[x + 23], h[y + 22]);
    assert_ne!(h[x + 23], 0);
    assert_eq!([h[net + 30], h[net + 31]], [0, 7]);
    let expected = Some(exec.statement.settled_root);
    assert_eq!(output(vm, inst, h.clone()), expected);
    let reject = |why: &str, edit: &dyn Fn(&mut [u64])| {
        let mut altered = h.clone();
        edit(&mut altered);
        assert_ne!(output(vm, inst, altered), expected, "accepted {why}");
    };
    // The counter entrypoint stores its length on both calls. This write
    // is in the two physical traces but is absent from the net account.
    assert_eq!(h[x + 1], h[x] | (40u64 << 32));
    assert_eq!(h[y + 1], h[y] | (40u64 << 32));
    assert_eq!(h[x], h[y]);
    assert_eq!([h[net], h[net + 1]], [h[x], h[x]]);
    let changes = |at: usize| (0..16).filter(|&i| h[at + 2*i] != h[at + 2*i + 1]).collect::<Vec<_>>();
    assert_eq!(changes(x), [0, 11, 12, 13, 14]);
    assert_eq!(changes(y), [0, 15]);
    assert_eq!(changes(net), [11, 12, 13, 14, 15]);
    reject("forged original length", &|w| w[x + 1] ^= 1 << 32);
    reject("second call reuses the scratch length", &|w| w[y] = w[x + 1]);
    reject("different writable flag", &|w| w[y] ^= 1 << 16);
    reject("leaked scratch length", &|w| w[net + 1] = w[y + 1]);
    reject("reordered calls", &|w| w.swap(p, p + 3));
    reject("missing second call", &|w| w[p + 3] = 0);
    reject("first call twice", &|w| w[p + 3] = w[p]);
    reject("prefix only", &|w| w[p + 5] = 139);
    reject("trailing byte", &|w| w[p + 5] += 1);
    reject("second input from the initial state", &|w| w[y + 22] = w[x + 22]);
    reject("hidden first write", &|w| w[x + 23] = w[x + 22]);
    reject("untouched middle lamports", &|w| { w[x + 19] += 1; w[y + 18] += 1; });
    reject("second owner", &|w| w[y + 10] ^= 1);
    reject("different marks", &|w| w[keys(b) + 10] ^= 1);
    reject("duplicate account position", &|w| w[keys(b) + 9] = 2);
    reject("first output as final", &|w| w[net + 31] = w[x + 31]);
    reject("extra fee", &|w| w[word(keys(p)) + 19] -= 5000);
    reject("other transaction", &|w| w[p + 8] ^= 1);
    for call in [a, b] {
        reject("per-instruction CU", &|w| w[call + 1] = 200_001);
        reject("fuel", &|w| w[word(call) + 24] -= 1);
        reject("account cursor", &|w| w[call + 3] += 1);
        reject("wrong tail", &|w| w[word(call + 5) + 2] ^= 7);
    }
    for byte in [140usize, 141, 142, 143, 145, 146, 147, 148, 149, 151, 152, 153] {
        reject("instruction byte", &|w| w[msg + byte / 8] ^= 1 << (8 * (byte % 8)));
    }
    eprintln!("raw VM controls passed, including both calls, intermediate accounts, and EOF");
}

/// Compare the plain replay to the conventional runtime without generating
/// any sparse proofs, signing an L2 message or appending a ledger operation.
#[test]
fn paid_pair_execution_only() {
    use panzk_ledger::sbpf_zk_exec::{SbpfVersion::V0, cpi::Program, insn, syscall_number::GET_RENT_SYSVAR};

    let case = Case::new(7);
    let (chain, msg, before, aside) = (&case.chain, &case.message, &case.before, &case.aside);
    let replay = |m: &[u8]| PostedRun::reexecute_pair(chain, m, before, aside);
    let run = replay(msg).unwrap();
    let (actual, _, walked) = claims::solana_run(
        chain, msg.clone(), vec![], before.to_vec(), aside, vec![],
    ).unwrap();
    assert_eq!(run.pair_units(), Some([328, 130]));
    assert!(run.io().is_none());
    run.check_capture(walked.units, 0, &walked.after).unwrap();
    assert_eq!(run.transaction().salt, dg(&case.record.payload_hash));
    assert_eq!(run.transaction().writes, actual.writes);
    assert_eq!((actual.fee, run.transaction().fee, run.after()[0].lamports), (5000, 5000, BALANCE - 5000));
    assert_eq!(run.after()[1].data, [&before[0].pubkey[..], &7u64.to_le_bytes()].concat());
    assert!(PostedRun::reexecute(chain, msg, before, aside).is_err());
    assert!(PostedRun::replay(chain, msg, before, aside, 0).is_err());

    // The first instruction succeeds alone. A second initialization cannot
    // return that prefix, nor can an incomplete or overlong encoding.
    let mut prefix = msg[..139].to_vec();
    prefix[132] = 1;
    let one = PostedRun::reexecute(chain, &prefix, before, aside).unwrap();
    assert_eq!(one.pair_units(), None);
    assert_eq!(one.io().unwrap().cu_used, 328);
    assert!(replay(&prefix).is_err());
    let mut twice = msg.clone();
    twice[145] = 0;
    assert_eq!(replay(&twice).unwrap_err(), "a run that fails");
    assert!(replay(&msg[..145]).is_err());
    let mut trailing = msg.clone();
    trailing.push(0);
    assert!(replay(&trailing).is_err());
    let mut overlong = msg.clone();
    overlong.splice(144..145, [0x81, 0]);
    assert_eq!(replay(&overlong).unwrap_err(), "noncanonical instruction length");
    let mut third = msg.clone();
    third[132] = 3;
    third.extend_from_slice(&msg[139..]);
    assert!(replay(&third).is_err());
    let mut writable = msg.clone();
    writable[2] = 0;
    assert!(replay(&writable).is_err());
    let mut sysvar = case.clone();
    let key = solana_address::Address::from_str_const("Sysvar1nstructions1111111111111111111111111").to_bytes();
    sysvar.message[36..68].copy_from_slice(&key);
    sysvar.before[1].pubkey = key;
    sysvar.aside.marks = [(key, 1)].into();
    assert!(PostedRun::reexecute_pair(chain, &sysvar.message, &sysvar.before, &sysvar.aside).is_err());
    let mut short = before.clone();
    short[0].lamports = 4999;
    assert!(PostedRun::reexecute_pair(chain, msg, &short, aside).is_err());
    let mut large = before.clone();
    large[1].lamports = 1 << 57;
    assert!(PostedRun::reexecute_pair(chain, msg, &large, aside).is_err());
    let mut marked = aside.clone();
    marked.marks.insert(before[0].pubkey, 9);
    assert!(PostedRun::reexecute_pair(chain, msg, before, &marked).is_err());
    assert!(PostedRun::reexecute_pair(chain, msg, &[before[1].clone(), before[0].clone()], aside).is_err());

    // Keep the lifetime valid when changing the program. These operations
    // are legal on the first call alone, but outside the pair book.
    for mut code in [
        vec![insn::mov64_reg(1, 10), insn::add64_imm(1, -24), insn::syscall(GET_RENT_SYSVAR)],
        vec![insn::mov64_imm(2, 39), insn::stxdw(V0, 1, 2, 88)], // counter length
        vec![insn::mov64_imm(2, 1), insn::stxdw(V0, 1, 2, 48)], // counter owner
    ] {
        let mut other = chain.clone();
        code.extend([insn::mov64_imm(0, 0), insn::exit()]);
        other.programs.deployed[0].1 = Program::new(V0, code, 0, vec![]);
        let mut pair = msg.clone();
        pair[100..132].copy_from_slice(&other.lifetime(101));
        prefix[100..132].copy_from_slice(&pair[100..132]);
        PostedRun::reexecute(&other, &prefix, before, aside).unwrap();
        assert!(PostedRun::reexecute_pair(&other, &pair, before, aside).is_err());
    }
    // Both addresses name actual genesis code. The second call must use
    // the very same program index, even if the binaries are identical.
    let mut two = chain.clone();
    two.programs.deployed.push(([0xdd; 32], chain.programs.deployed[0].1.clone()));
    let mut split = msg.clone();
    split[2..4].copy_from_slice(&[2, 4]);
    split.splice(100..100, [0xdd; 32]);
    split[132..164].copy_from_slice(&two.lifetime(101));
    split[139 + 32] = 3;
    assert!(PostedRun::reexecute_pair(&two, &split, before, aside).is_err());

    let mut later = chain.clone();
    later.programs.deployed[0].1 = chain.programs.deployed[0].1.clone().deployed_here();
    let mut called = msg.clone();
    called[100..132].copy_from_slice(&later.lifetime(101));
    assert!(PostedRun::reexecute_pair(&later, &called, before, aside).is_err());
}

fn concrete(vm: &'static SemVmProgram, production: &SemVmProgram) -> (Batch, SemExecution) {
    let case = Case::new(7);
    let pair = case.pair().unwrap();
    let proofs = pair.prove([7; 32]).unwrap();
    let mut batch = case.batch();
    let inst = *batch.instance();
    let first = batch.ledger().clone();
    let tape = batch.proving_tape();
    assert!(pair.append(&mut batch, &proofs[..1]).is_err());
    assert!(pair.append(&mut batch, &[proofs[1].clone(), proofs[0].clone()]).is_err());
    assert_eq!(batch.proving_tape(), tape);

    // Same account positions, valid queue entry, second initialization fails.
    let bad = Case::new(0);
    let failing = bad.pair().unwrap();
    assert!(failing.prove([8; 32]).unwrap_err().contains("instruction 1"));
    assert!(failing.append(&mut batch, &proofs).is_err());
    assert!(claims::solana_run(&bad.chain, bad.message.clone(), vec![], bad.before.to_vec(), &bad.aside, vec![]).is_err());
    assert_eq!(batch.proving_tape(), tape);
    assert_eq!(batch.ledger().root(), first.root());
    assert!(batch.claims().is_empty() && batch.deposits().is_empty());
    assert_eq!(batch.ledger().get(&dg(&COUNTER)), first.get(&dg(&COUNTER)));

    let checked = pair.append(&mut batch, &proofs).unwrap();
    let verified = PostedRun::from_checked_pair(&checked).unwrap();
    let run = PostedRun::reexecute_pair(&case.chain, &case.message, &case.before, &case.aside).unwrap();
    checked.check_book(&run).unwrap();
    assert_eq!(run.pair_units(), Some(checked.instruction_units()));
    assert_eq!(run.pair_units(), verified.pair_units());
    assert_eq!(run.claim(first.slot), verified.claim(first.slot));
    assert_eq!(run.after(), verified.after());
    assert!(run.io().is_none(), "a pair cannot masquerade as a single execution");
    assert!(run.check_capture(328, 0, run.after()).is_err());
    assert!(PostedRun::reexecute(&case.chain, &case.message, &case.before, &case.aside).is_err());
    let (actual, _, walked) = claims::solana_run(
        &case.chain, case.message.clone(), vec![], case.before.to_vec(), &case.aside, vec![],
    ).unwrap();
    let tx = run.transaction();
    assert_eq!(tx.salt, dg(&case.record.payload_hash));
    assert_eq!((tx.fee, &tx.writes), (actual.fee, &actual.writes));
    assert_eq!(tx.writes.len(), 2);
    assert_eq!(tx.digest(), checked.transaction().digest());
    assert_eq!(walked.after, run.after());
    assert_eq!(walked.ports.len(), 1);
    assert_eq!(checked.instruction_units(), [328, 130]);
    assert_eq!(walked.units, 458);
    assert_eq!(batch.deposits().len(), 1);
    assert_eq!(batch.ledger().vault, first.vault + CREDIT);
    assert_eq!(batch.ledger().inbox, first.inbox + 1);
    assert_eq!(batch.ledger().fees, first.fees + 5000);
    assert_eq!(run.after()[0].lamports, BALANCE - 5000);
    assert_eq!(run.after()[1].lamports, BALANCE);
    assert_eq!(run.after()[1].data, [&case.before[0].pubkey[..], &7u64.to_le_bytes()].concat());
    let [Claim::Evidence { tx: id, fee: 5000, items, slot: 1 }] = batch.claims() else { panic!("one posted claim") };
    assert_eq!(*id, tx.digest());
    assert_eq!(items.len(), 3);
    assert_eq!(items[0], EvItem::Posted);
    for i in 0..2 {
        let key = dg(&case.before[i].pubkey);
        let old = Some(step_account_of(&case.before[i], &case.aside.marks).unwrap());
        let new = step_account_of(&run.after()[i], &case.aside.marks).unwrap();
        assert_eq!(batch.ledger().get(&key), Some(&new));
        assert_eq!(items[i + 1], EvItem::Write { key, old, new });
    }
    let step = batch.run().unwrap();
    let claims = chain(&[checked.claim().digest(&inst).unwrap()]);
    assert_eq!(step.statement.outs[0], 2);
    assert_eq!(step.statement.outs[1..5], claims);
    let stretch = || Stretch::new(&case.chain, &first, ZERO, std::slice::from_ref(&run), batch.claims()).unwrap();
    assert!(stretch().execute(production).is_err());
    let x = stretch().execute(vm).unwrap();
    assert_eq!(x.statement.outs, book::outs(1, &first.root()));
    assert_eq!(x.statement.settled_root, claims);
    let tiles = SemTileCounts::of(&x);
    assert_eq!(tiles.activations[0], 2);
    assert_eq!(tiles.activations[24..26], [1, 1]);
    assert_eq!(tiles.activations[31..34], [3, 5, 3]);
    assert_eq!(tiles.activations[45..], [1, 2, 3, 5]);
    eprintln!("paid V3 tx={id:?} claim={claims:?} instructions={:?} one credit={CREDIT} one fee={} payer={} counter={} step_root={:?}",
        checked.instruction_units(), tx.fee, run.after()[0].lamports, run.after()[1].lamports, step.statement.settled_root);
    eprintln!("evidence tiles {tiles:?}");
    controls(vm, &inst, &x);
    (batch, x)
}

fn prove(vm: &'static SemVmProgram, x: SemExecution) -> (LastWireProof, Descriptor) {
    let tiles = SemTileCounts::of(&x);
    let cap = book::pair_room();
    assert!(tiles.fits(&cap), "paid pair requires {tiles:?}");
    let start = Instant::now();
    let proof = LastWireProof::of(vm, x, LastOpening::ROOM, &cap, [0x32; 32]).unwrap();
    let elapsed = start.elapsed();
    proof.verify().unwrap();
    eprintln!("joined proof={} bytes proved={elapsed:?} verified={:?}", proof.proof.to_bytes().len(), start.elapsed() - elapsed);
    let vdir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
    // Only this rehearsal reads the descriptor. Compiling the ledger
    // and its tests must not start a recursive proof recording.
    let desc = descriptor(&vdir, "sbpf-evidence-pair").unwrap();
    let verifier = SemVmProgram::from_lean_book_bytes(&fs::read(vdir.join("verifier.sembook")).unwrap()).unwrap();
    let heap = desc.main_block(&proof.streams().unwrap()).unwrap();
    let observed = verifier.execute(0, 0, 0, 1 << 40, ZERO, heap).unwrap();
    assert_eq!(observed.statement.outcome, SemOutcome::Ok);
    eprintln!("private descriptor={:?} verifier={:?}", desc.digest(), SemTileCounts::of(&observed));
    (proof, desc)
}

#[test]
#[ignore = "two sparse invocations, one joined execution, a fold and a closing proof"]
fn paid_pair_evidence_and_closing_fit() {
    let vm = Box::leak(Box::new(SemVmProgram::from_lean_state_book_bytes(include_bytes!(
        "../../panzk-zkvm/artifacts/sem_vm/solana_squared_sbpf_evidence_pair.semstate"
    )).unwrap()));
    let production = book::sbpf_evidence_book();
    assert_eq!((production.regions().len(), vm.regions().len()), (45, 49));
    assert_ne!(production.book_digest(), vm.book_digest());
    let (batch, x) = concrete(vm, production);
    let (proof, desc) = prove(vm, x);
    let inst = *batch.instance();
    let executed = Executed::new(Engine::Sparse, inst, ZERO, batch.claims(), proof).unwrap();
    assert_eq!(executed.count(), 1);
    let vdir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
    let read = |name| descriptor(&vdir, name).unwrap();
    let core = Keys::new(read("fold"), read("closing"), read("orders"), read("rights"), ROOMS.map(read));
    let keys = sbpf_closing::with_execution(core, desc, None).unwrap();
    assert_ne!(keys.digest(), Keys::read(&vdir).unwrap().digest());
    let old = Keys::read(&vdir).unwrap();
    let (open, end) = batch.prove_child("open", [0x33; 32]).unwrap();
    let cap = closing::room();
    assert!(closing::closing_book().run(&inst, &old, &open, &[Shown::Executed(&executed)]).is_err(),
        "production keys accepted private pair proof");
    eprintln!("production descriptor refused the pair");
    let measure = |name: &str, child: &fold::Child| {
        let result = closing::closing_book().run(&inst, &keys, child, &[Shown::Executed(&executed)]).unwrap();
        assert_eq!(result.statement.outs[1..5], ZERO);
        assert_eq!(result.statement.settled_root, end.root());
        let demand = SemTileCounts::of(&result);
        eprintln!("whole closing {name}+pair {demand:?} fits={} capacity={cap:?}", demand.fits(&cap));
        demand.fits(&cap)
    };
    let open_ok = measure("open", &open);
    let (empty, _) = Batch::new(inst, &end).prove_child("small", [0x34; 32]).unwrap();
    let folded = fold::fold_book().prove_child(&inst, &keys, &[&open, &empty], [0x35; 32]).unwrap();
    let fold_ok = measure("fold", &folded);
    eprintln!("verifier fit open={open_ok} fold={fold_ok}");
    assert!(open_ok && fold_ok);
    let child = &folded;
    let start = Instant::now();
    let closed = closing::closing_book().prove_child(&inst, &keys, child, &[Shown::Executed(&executed)], [0x36;32]).unwrap();
    let proved = start.elapsed();
    closed.holds().unwrap();
    assert!(closed.claims.is_empty());
    assert_eq!(closed.statement().settled_root, end.root());
    assert_eq!(closed.deposits, child.deposits);
    assert_eq!(closed.exits, child.exits);
    eprintln!("closed fold proof={} bytes proved={proved:?} verified={:?} keys={:?} root={:?}",
        closed.to_bytes().len(), start.elapsed()-proved, keys.digest(), end.root());
}
