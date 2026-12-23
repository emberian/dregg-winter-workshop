// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account of a Solana program leaves Solana, is changed on the instance by the same program in a proved batch, and is back at its address with what
//! it became (Lean `PanZk.Zkvm.AccountHomes`). Nobody's word is taken: L1 checks the batch's proof and runs the program again on the account.
//! The program is `crossing-counter-sbf`.
use super::*;
use dsig_solana_wire::crossing::{self as cross, MOVER_SEED, SHELL_SEED, SIGNER_SEED, marked, strict_elf};
use dsig_solana_wire::ledger_run::ACCOUNT;
use panzk_zkvm::solana_squared::evidence::{Marks, release_data};

const COUNTERS: Pubkey = Pubkey::new_from_array([0xC0; 32]);
const COUNTER: Address = [0xC1; 32];
/// What the counter has, and what alice has below for the fee.
const HELD: u64 = 5_000_000;
const PURSE: u64 = 100_000;

fn elf() -> Vec<u8> {
    std::fs::read(root().join("dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so")).expect("scripts/emit-all panzk/crossing-counter-sbf")
}

fn counted(holder: &Address, n: u64) -> Vec<u8> {
    [&holder[..], &n.to_le_bytes()].concat()
}

/// The program's instruction for the crossing on an instance. What only Solana's bridge asks for is the System program's address there.
fn leave_below(holder: Address) -> Instruction {
    let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &COUNTERS);
    let none = (SYSTEM, false, false);
    let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (holder, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, none, (BRIDGE_PROGRAM, false, false), (holder, true, true)];
    Instruction { program: COUNTERS.to_bytes(), accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() }
}

fn units(r: TransactionResult) -> u64 {
    r.unwrap().compute_units_consumed
}

impl L1 {
    fn counter(&mut self, by: &Keypair, accounts: Vec<AccountMeta>, data: Vec<u8>) -> TransactionResult {
        self.svm.expire_blockhash();
        let ix = L1Instruction { program_id: COUNTERS, accounts, data };
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(400_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&self.payer.pubkey(), &[ix], self.svm.latest_blockhash(), config).unwrap();
        let signs = m.account_keys.iter().take(m.header.num_required_signatures as usize).any(|k| *k == by.pubkey());
        let keys: Vec<&Keypair> = std::iter::once(&self.payer).chain(signs.then_some(by)).collect();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(m), &keys).unwrap();
        self.svm.send_transaction(tx)
    }
}

#[test]
fn an_account_goes_down_is_changed_by_its_program_and_comes_home() {
    let alice = user(1);
    let hers = addr(&alice);
    let signer = Keypair::new_from_array([1; 32]);
    assert_eq!(signer.pubkey().to_bytes(), hers);
    let (key, k) = (root_of(&COUNTER), Pubkey::new_from_array(COUNTER));
    let vault = L1::vault_address();
    let shell = Pubkey::find_program_address(&[SHELL_SEED, &COUNTER], &PROGRAM).0;

    // The instance: its ledger is empty, and it has the program as it is deployed.
    let so = elf();
    let (code, data, entry) = strict_elf(&so).unwrap();
    let code = code.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    let program = Program::new(SbpfVersion::V3, code, entry as usize, data.to_vec());
    let id = solana_key(&vault.to_bytes());
    let programs = Programs { deployed: vec![(COUNTERS.to_bytes(), program)], token: TOKEN, reserved: Reserved::runtime() };
    let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let mut world = World::default();
    let of = StepChain { id, profile: E80, solana: Some(world.add(chain.clone())), floors: None };
    let genesis = StepLedger::genesis(vec![], &[]).unwrap();

    // The batch: alice's lamports arrive, then the counter at 3, the first of L1's queue being number 0. She counts five more and sends it home.
    let (mark, below) = (1u64, counted(&hers, 8));
    let x = marked(mark, &COUNTERS.to_bytes(), &counted(&hers, 3));
    let home = marked(mark, &COUNTERS.to_bytes(), &below);
    let count = Instruction { program: COUNTERS.to_bytes(), accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![5] };
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &home) };
    let m = message(&chain, 0, &hers, &[count, leave_below(hers), release]);
    let came = AccountInfoSnapshot { pubkey: COUNTER, lamports: HELD, owner: COUNTERS.to_bytes(), executable: false, data: counted(&hers, 3) };
    let marks = Marks::from([(COUNTER, mark)]);
    let (t, evidence, _) = claims::solana_transaction(&chain, m.clone(), vec![alice.sign(&m).to_bytes()], vec![wallet(hers, PURSE), came], &marks.into(), vec![], [4; 32]).unwrap();
    let mut b = Batch::new(of.instance(), &genesis);
    b.deposit(root_of(&hers), PURSE).unwrap();
    b.arrive(key, HELD, root_of(&shell.to_bytes()), x).unwrap();
    b.transaction(&t).unwrap();
    let made = b.claims().to_vec();
    claims::discharge(&world, &of, &made, &ClaimBundle { proofs: vec![evidence.clone()], pq: None }).unwrap();
    let exits = t.exits.clone();
    assert_eq!(exits, [Crossing { to: key, n: HELD, kind: ACCOUNT, data: home }]);
    let (counts, rooms) = room("claims");
    let start = Instant::now();
    let (proof, after) = b.prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap();
    println!("the batch proved in {:.2?}", start.elapsed());
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&rooms).unwrap())].concat());

    // Solana: the vault of that instance, the program, alice's counter at 3.
    let mut l = L1::open_with(&genesis.commitment(), settle::name(&H, &of.instance(), &digest));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    l.svm.add_program(COUNTERS, &so).unwrap();
    l.svm.set_account(k, SvmAccount { lamports: HELD, data: vec![0; 40], owner: COUNTERS, executable: false, rent_epoch: u64::MAX }).unwrap();
    let count = |l: &mut L1, n: u8| l.counter(&signer, vec![rw(k), AccountMeta::new_readonly(signer.pubkey(), true)], vec![n]);
    count(&mut l, 0).unwrap();
    count(&mut l, 3).unwrap();

    // Its accounts may cross: the ledger's name has the program, with the code it has here, and nobody can change it.
    let (sealed, records, _) = l.seal_programs(&chain);
    let script = l1_claims::script(&world, &of, &made, &[evidence], &Default::default()).unwrap();
    let opening = l1_claims::opening(&world, &of, &script).unwrap();
    let (shown, r) = l.open_claims(&opening, &script, &records, 70);
    r.unwrap();
    let payer = AccountMeta::new(l.payer.pubkey(), true);
    let loader = l.svm.get_account(&COUNTERS).unwrap().owner;
    let (code_at, mover) = (Pubkey::find_program_address(&[COUNTERS.as_ref()], &loader).0, Pubkey::find_program_address(&[MOVER_SEED, l.vault.as_ref(), COUNTERS.as_ref()], &PROGRAM).0);
    let accounts = vec![payer.clone(), ro(l.vault), ro(shown), ro(sealed[0]), ro(COUNTERS), ro(code_at), rw(mover), ro(Pubkey::default())];
    let wrong = l.ix(accounts.clone(), [&[cross::MOVER][..], &[9; 32]].concat());
    assert_eq!(error_of(l.send(&[wrong], false)), "InstructionError(0, InvalidAccountData)", "a vault of other keys");
    let ix = l.ix(accounts, [&[cross::MOVER][..], &digest].concat());
    let may = units(l.send(&[ix], false));

    // It leaves, by its program's own instruction.
    l.deposit(PURSE, hers);
    let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &COUNTERS);
    let record = l.record(l1::DEPOSIT_SEED, mark);
    let accounts = vec![rw(k), ro(signs), payer.clone(), rw(shell), rw(l.vault), ro(mover), rw(record), ro(Pubkey::default()), ro(PROGRAM), AccountMeta::new_readonly(signer.pubkey(), true)];
    let left = units(l.counter(&signer, accounts, [&b"SSQcross"[..], &[0, bump]].concat()));
    assert!(count(&mut l, 1).is_err(), "it is not here");
    let queue: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    assert_eq!(queue[1], Crossing { to: key, n: HELD, kind: ACCOUNT, data: dsig_solana_wire::ledger_run::carried(&root_of(&shell.to_bytes()), &x) });

    // L1 checks the proof, runs the transaction again, and settles.
    let sealed_key = l.seal(&proof, &rooms);
    assert_eq!(sealed_key.digest, digest);
    let (check, _) = l.upload(&sealed_key, &words, 50);
    let (checked, _) = l.check(&sealed_key, check, &words).unwrap();
    assert_eq!(l.tell(check, &queue, &exits, &[digest]).unwrap_err(), no(Unchecked::Claims), "nobody showed what the program did");
    let ran = l.show(shown, &script, &script.shows[0], &sealed).unwrap();
    l.settle_check(check, &[digest], Some(shown)).unwrap();
    let above = [Exit::of(&exits[0])];
    let h = Header { inbox: 2, ..header_of(&l, &genesis.commitment(), after.commitment(), &above) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2, 3]), true, &[check]).unwrap();

    // Anybody lands it, and its program fetches it.
    let batch = l.record(l1::BATCH_SEED, h.seq);
    let paid = l.paid_for(batch, l1::B_PAYER);
    let accounts = vec![payer.clone(), rw(l.vault), rw(batch), rw(paid), rw(k), rw(shell), ro(Pubkey::default()), ro(Pubkey::default())];
    let old = [&[cross::LAND][..], &claim_data(&h, &above, 0), &[0], &counted(&hers, 3)].concat();
    let ix = l.ix(accounts.clone(), old);
    assert_eq!(error_of(l.send(&[ix], false)), "InstructionError(0, MissingRequiredSignature)", "what it left with is not what it is");
    let ix = l.ix(accounts, [&[cross::LAND][..], &claim_data(&h, &above, 0), &[0], &below].concat());
    let landed = units(l.send(&[ix], false));
    let me = l.payer.pubkey();
    let fetched = units(l.counter(&signer, vec![rw(k), ro(signs), rw(shell), rw(me), rw(me), ro(PROGRAM)], [&b"SSQcross"[..], &[1, bump]].concat()));
    let there = l.svm.get_account(&k).unwrap();
    assert_eq!((there.owner, there.lamports, there.data), (COUNTERS, HELD, below));
    count(&mut l, 1).unwrap();
    assert_eq!(l.svm.get_account(&k).unwrap().data, counted(&hers, 9));
    println!("on Solana, for the account: may cross {may} units (once a program), leave {left}, land {landed}, fetch {fetched}");
    println!("for the batch: its proof {} units in {} calls, the program run again {} in {}", checked.units, checked.calls, ran.units, ran.calls);
}
