// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account of a Solana program leaves Solana, is changed on the instance by the same program in a proved batch, and is back at its address with what
//! it became (Lean `PanZk.Zkvm.AccountHomes`); and an address leaves with nothing at it, and is home with the account the program made there (`one_ledger`). Nobody's word is taken: L1 checks the batch's proof and runs the program again on the account.
//! The program is `crossing-counter-sbf`. And two token accounts leave, one pays the other there by the token program's own code, and is home with what is left (`TokenHomes`).
use super::*;
use dsig_solana_wire::crossing::{self as cross, MOVER_SEED, SHELL_SEED, SIGNER_SEED, marked, strict_elf};
use dsig_solana_wire::ledger_run::ACCOUNT;
use panzk_zkvm::sbpf_zk_exec::cpi::Rent;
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
fn leave_below(k: Address, holder: Address) -> Instruction {
    let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &COUNTERS);
    let none = (SYSTEM, false, false);
    let accounts = vec![(k, false, true), (signs.to_bytes(), false, false), (holder, true, true), none, (BRIDGE_PROGRAM, false, false), none, none, none, (BRIDGE_PROGRAM, false, false), (holder, true, true)];
    Instruction { program: COUNTERS.to_bytes(), accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() }
}

/// What rent is on this Solana, which is what the instance is opened with: the bridge takes no program of a ledger with another ([`cross::MOVER`]).
fn rent_here() -> Rent {
    let id = Pubkey::new_from_array(dsig_solana_wire::claim_run::RENT_ID);
    LiteSVM::new().get_account(&id).unwrap().data.try_into().unwrap()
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
    there_and_back(false, 0);
}

#[test]
fn an_address_goes_down_empty_and_comes_home_with_the_account_made_there() {
    there_and_back(true, 1);
}

#[test]
fn a_ledger_with_less_rent_than_solana_has_no_program_whose_accounts_cross() {
    there_and_back(false, -1);
}

/// `over`: lamports a byte that the ledger asks for beyond Solana's. Alice's counter, at 3 when it leaves; or, `born` below, the address where the program would make it.
fn there_and_back(born: bool, over: i64) {
    let alice = user(1);
    let hers = addr(&alice);
    let signer = Keypair::new_from_array([1; 32]);
    assert_eq!(signer.pubkey().to_bytes(), hers);
    let (made_at, made_bump) = Pubkey::find_program_address(&[b"counter", &hers], &COUNTERS);
    let counter = if born { made_at.to_bytes() } else { COUNTER };
    let (key, k) = (root_of(&counter), Pubkey::new_from_array(counter));
    let system = Pubkey::default();
    let mut rent = rent_here();
    let per_byte = u64::from_le_bytes(rent[..8].try_into().unwrap()).checked_add_signed(over).unwrap();
    rent[..8].copy_from_slice(&per_byte.to_le_bytes());
    let vault = L1::vault_address();
    let shell = Pubkey::find_program_address(&[SHELL_SEED, &counter], &PROGRAM).0;

    // The instance: its ledger is empty, and it has the program as it is deployed.
    let so = elf();
    let (code, data, entry) = strict_elf(&so).unwrap();
    let code = code.chunks(8).map(|w| u64::from_le_bytes(w.try_into().unwrap())).collect();
    let program = Program::new(SbpfVersion::V3, code, entry as usize, data.to_vec());
    let id = solana_key(&vault.to_bytes());
    let programs = Programs { deployed: vec![(COUNTERS.to_bytes(), program)], token: TOKEN, reserved: Reserved::runtime(), rent };
    let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let mut world = World::default();
    let of = StepChain { id, profile: E80, solana: Some(world.add(chain.clone())), floors: None };
    let genesis = StepLedger::genesis(vec![], &[]).unwrap();

    // The batch: alice's lamports arrive, then the counter at 3, the first of L1's queue being number 0. She counts five more and sends it home. Or the address arrives with one
    // lamport, the program makes the counter there, by the instruction that makes it on Solana, and she counts to eight.
    let (mark, below) = (1u64, counted(&hers, 8));
    let made_with = 168 * u64::from_le_bytes(rent[..8].try_into().unwrap());
    let (owner, data, arrives, held) = if born { (system, vec![], 1, made_with) } else { (COUNTERS, counted(&hers, 3), HELD, HELD) };
    let x = marked(mark, &owner.to_bytes(), &data);
    let home = marked(mark, &COUNTERS.to_bytes(), &below);
    let count = |n| Instruction { program: COUNTERS.to_bytes(), accounts: vec![(counter, false, true), (hers, true, false)], data: vec![n] };
    let make = Instruction { program: COUNTERS.to_bytes(), accounts: vec![(counter, false, true), (hers, true, true), (SYSTEM, false, false)], data: vec![1, made_bump] };
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(counter, false, true)], data: release_data(held, &home) };
    let work = if born { vec![make, count(8)] } else { vec![count(5)] };
    let m = message(&chain, 0, &hers, &[work, vec![leave_below(counter, hers), release]].concat());
    let purse = if born { 2_000_000 } else { PURSE };
    let came = AccountInfoSnapshot { pubkey: counter, lamports: arrives, owner: owner.to_bytes(), executable: false, data: data.clone() };
    let marks = Marks::from([(counter, mark)]);
    let (t, evidence, _) = claims::solana_transaction(&chain, m.clone(), vec![alice.sign(&m).to_bytes()], vec![wallet(hers, purse), came], &marks.into(), vec![], [4; 32]).unwrap();
    let mut b = Batch::new(of.instance(), &genesis);
    b.deposit(root_of(&hers), purse).unwrap();
    b.arrive(key, arrives, root_of(&shell.to_bytes()), x).unwrap();
    b.transaction(&t).unwrap();
    let made = b.claims().to_vec();
    claims::discharge(&world, &of, &made, &ClaimBundle { proofs: vec![evidence.clone()], pq: None }).unwrap();
    let exits = t.exits.clone();
    assert_eq!(exits, [Crossing { to: key, n: held, kind: ACCOUNT, data: home }]);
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
    if !born {
        l.svm.set_account(k, SvmAccount { lamports: held, data: vec![0; 40], owner: COUNTERS, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    let count = |l: &mut L1, n: u8| l.counter(&signer, vec![rw(k), AccountMeta::new_readonly(signer.pubkey(), true)], vec![n]);
    if !born {
        count(&mut l, 0).unwrap();
        count(&mut l, 3).unwrap();
    }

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
    let r = l.send(&[ix], false);
    if over < 0 {
        assert_eq!(error_of(r), "InstructionError(0, InvalidAccountData)");
        return;
    }
    let may = units(r);

    // It leaves, by its program's own instruction.
    l.deposit(purse, hers);
    let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &COUNTERS);
    let record = l.record(l1::DEPOSIT_SEED, mark);
    let holder = AccountMeta::new_readonly(signer.pubkey(), true);
    let (accounts, asks) = if born {
        (vec![rw(k), payer.clone(), rw(shell), rw(l.vault), rw(record), ro(system), ro(PROGRAM), holder], [2, made_bump])
    } else {
        (vec![rw(k), ro(signs), payer.clone(), rw(shell), rw(l.vault), ro(mover), rw(record), ro(system), ro(PROGRAM), holder], [0, bump])
    };
    let left = units(l.counter(&signer, accounts, [&b"SSQcross"[..], &asks].concat()));
    assert!(count(&mut l, 1).is_err(), "it is not here");
    let make = |l: &mut L1| l.counter(&signer, vec![rw(k), AccountMeta::new(signer.pubkey(), true), ro(system)], vec![1, made_bump]);
    assert!(!born || make(&mut l).is_err(), "nor is one made here");
    let queue: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    assert_eq!(queue[1], Crossing { to: key, n: arrives, kind: ACCOUNT, data: dsig_solana_wire::ledger_run::carried(&root_of(&shell.to_bytes()), &x) });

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
    let accounts = vec![payer.clone(), rw(l.vault), rw(batch), rw(paid), rw(k), rw(shell), ro(system), ro(system), ro(mover)];
    let old = [&[cross::LAND][..], &claim_data(&h.instance, h.seq, &above, 0), owner.as_ref(), &[0], &data].concat();
    let ix = l.ix(accounts.clone(), old);
    assert_eq!(error_of(l.send(&[ix], false)), "InstructionError(0, MissingRequiredSignature)", "what it left with is not what it is");
    let ix = l.ix(accounts, [&[cross::LAND][..], &claim_data(&h.instance, h.seq, &above, 0), COUNTERS.as_ref(), &[0], &below].concat());
    let landed = units(l.send(&[ix], false));
    let me = l.payer.pubkey();
    let fetched = units(l.counter(&signer, vec![rw(k), ro(signs), rw(shell), rw(me), rw(me), ro(PROGRAM)], [&b"SSQcross"[..], &[1, bump]].concat()));
    let there = l.svm.get_account(&k).unwrap();
    assert_eq!((there.owner, there.lamports, there.data), (COUNTERS, held, below));
    count(&mut l, 1).unwrap();
    assert_eq!(l.svm.get_account(&k).unwrap().data, counted(&hers, 9));
    println!("{}", if born { "an address with nothing at it, and an account made there" } else { "an account" });
    println!("on Solana, for the account: may cross {may} units (once a program), leave {left}, land {landed}, fetch {fetched}");
    println!("for the batch: its proof {} units in {} calls, the program run again {} in {}", checked.units, checked.calls, ran.units, ran.calls);
}

/// Alice's token account, with 100, and bob's, with 5, leave Solana. In a proved batch she pays him 30 and sends hers home. L1 runs the token program again, settles, and pays her
/// 70 out of the reserve, which then has what bob's account has below.
#[test]
fn token_accounts_leave_pay_below_and_one_is_home() {
    let (alice, bob) = (user(1), user(2));
    let (hers, his) = (addr(&alice), addr(&bob));
    let signers = [1, 2].map(|n| Keypair::new_from_array([n; 32]));
    let ([a, b], mint): ([Address; 2], Address) = ([[0x32; 32], [0x33; 32]], [0x31; 32]);
    let vault = L1::vault_address();
    let at = |seeds: &[&[u8]]| Pubkey::find_program_address(seeds, &PROGRAM).0;
    let shells = [a, b].map(|k| at(&[SHELL_SEED, &k]));
    let key = Pubkey::new_from_array;
    let rent = rent_here();
    let lent = 293 * u64::from_le_bytes(rent[..8].try_into().unwrap());
    let account = |k: Address, owner: Address, amount: u64| {
        let mut data = vec![0; cross::TOKEN_LEN];
        (data[..32].copy_from_slice(&mint), data[32..64].copy_from_slice(&owner), data[64..72].copy_from_slice(&amount.to_le_bytes()));
        data[108] = 1;
        AccountInfoSnapshot { pubkey: k, lamports: lent, owner: TOKEN, executable: false, data }
    };

    // The instance has mainnet's token program.
    let id = solana_key(&vault.to_bytes());
    let programs = Programs { deployed: vec![(TOKEN, load_elf(&root().join("solana-lift/programs/spl_token.so")))], token: TOKEN, reserved: Reserved::runtime(), rent };
    let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs, profile: E80 };
    let mut world = World::default();
    let of = StepChain { id, profile: E80, solana: Some(world.add(chain.clone())), floors: None };
    let genesis = StepLedger::genesis(vec![], &[]).unwrap();
    let (was, now) = ([account(a, hers, 100), account(b, his, 5)], account(a, hers, 70));
    let x: [_; 2] = std::array::from_fn(|i| marked(i as u64 + 1, &TOKEN, &was[i].data));
    let home = marked(1, &TOKEN, &now.data);
    let none = (SYSTEM, false, false);
    let work = [
        Instruction { program: TOKEN, accounts: vec![(a, false, true), (b, false, true), (hers, true, false)], data: [&[3][..], &30u64.to_le_bytes()].concat() },
        Instruction { program: BRIDGE_PROGRAM, accounts: vec![(a, false, true), (hers, true, false), none, none, (BRIDGE_PROGRAM, false, false)], data: vec![cross::SEND_TOKEN] },
        Instruction { program: BRIDGE_PROGRAM, accounts: vec![(a, false, true)], data: release_data(lent, &home) },
    ];
    let m = message(&chain, 0, &hers, &work);
    let marks = Marks::from([(a, 1), (b, 2)]);
    let before = [vec![wallet(hers, PURSE)], was.to_vec()].concat();
    let (t, evidence, _) = claims::solana_transaction(&chain, m.clone(), vec![alice.sign(&m).to_bytes()], before, &marks.into(), vec![], [4; 32]).unwrap();
    let mut batch = Batch::new(of.instance(), &genesis);
    batch.deposit(root_of(&hers), PURSE).unwrap();
    (0..2).for_each(|i| batch.arrive(root_of(&was[i].pubkey), lent, root_of(&shells[i].to_bytes()), x[i]).unwrap());
    batch.transaction(&t).unwrap();
    let made = batch.claims().to_vec();
    claims::discharge(&world, &of, &made, &ClaimBundle { proofs: vec![evidence.clone()], pq: None }).unwrap();
    let exits = t.exits.clone();
    assert_eq!(exits, [Crossing { to: root_of(&a), n: lent, kind: ACCOUNT, data: home }]);
    let (counts, rooms) = room("claims");
    let (proof, after) = batch.prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap();
    let words = proof.words().unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&rooms).unwrap())].concat());

    // Solana: the mint, the two accounts, and they leave.
    let mut l = L1::open_with(&genesis.commitment(), settle::name(&H, &of.instance(), &digest));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    let mut minted = vec![0; cross::MINT_LEN];
    (minted[36..44].copy_from_slice(&105u64.to_le_bytes()), minted[45] = 1);
    let token = key(TOKEN);
    for (k, data) in [(mint, minted), (a, was[0].data.clone()), (b, was[1].data.clone())] {
        l.svm.set_account(key(k), SvmAccount { lamports: lent, data, owner: token, executable: false, rent_epoch: u64::MAX }).unwrap();
    }
    l.deposit(PURSE, hers);
    let (payer, reserve) = (AccountMeta::new(l.payer.pubkey(), true), at(&[cross::RESERVE_SEED, l.vault.as_ref(), &mint]));
    for i in 0..2 {
        let accounts = vec![
            rw(key(was[i].pubkey)), AccountMeta::new_readonly(signers[i].pubkey(), true), payer.clone(), rw(shells[i]), rw(l.vault), rw(l.record(l1::DEPOSIT_SEED, i as u64 + 1)),
            ro(Pubkey::default()), ro(key(mint)), rw(reserve), ro(token),
        ];
        l.svm.expire_blockhash();
        let ix = l.ix(accounts, vec![cross::SEND_TOKEN]);
        let tx = solana_transaction::Transaction::new_signed_with_payer(&[ix], Some(&l.payer.pubkey()), &[&l.payer, &signers[i]], l.svm.latest_blockhash());
        println!("a token account leaves for {} units", l.svm.send_transaction(tx).unwrap().compute_units_consumed);
    }
    let tokens = |l: &L1, k: Pubkey| cross::TokenAccount::read(&l.svm.get_account(&k).unwrap().data).unwrap().amount;
    assert_eq!([tokens(&l, reserve), tokens(&l, key(a)), tokens(&l, key(b))], [105, 0, 0]);
    let queue: Vec<Crossing> = l.queue().iter().map(|d| d.crossing().unwrap()).collect();
    for i in 0..2 {
        let data = dsig_solana_wire::ledger_run::carried(&root_of(&shells[i].to_bytes()), &x[i]);
        assert_eq!(queue[i + 1], Crossing { to: root_of(&was[i].pubkey), n: lent, kind: ACCOUNT, data });
    }

    // L1 checks the proof and runs the token program again.
    let (sealed, records, _) = l.seal_programs(&chain);
    let script = l1_claims::script(&world, &of, &made, &[evidence], &Default::default()).unwrap();
    let opening = l1_claims::opening(&world, &of, &script).unwrap();
    let (shown, r) = l.open_claims(&opening, &script, &records, 70);
    r.unwrap();
    let sealed_key = l.seal(&proof, &rooms);
    assert_eq!(sealed_key.digest, digest);
    let (check, _) = l.upload(&sealed_key, &words, 50);
    l.check(&sealed_key, check, &words).unwrap();
    l.tell(check, &queue, &exits, &[digest]).unwrap_err();
    let ran = l.show(shown, &script, &script.shows[0], &sealed).unwrap();
    l.settle_check(check, &[digest], Some(shown)).unwrap();
    let above = [Exit::of(&exits[0])];
    let h = Header { inbox: 3, ..header_of(&l, &genesis.commitment(), after.commitment(), &above) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2, 3]), true, &[check]).unwrap();

    // Hers is home with 70, and the reserve has bob's 35.
    let record = l.record(l1::BATCH_SEED, h.seq);
    let paid = l.paid_for(record, l1::B_PAYER);
    let accounts = vec![payer, rw(l.vault), rw(record), rw(paid), rw(key(a)), rw(shells[0]), ro(Pubkey::default()), ro(Pubkey::default())];
    let as_it_left = l.ix(accounts.clone(), [&[cross::LAND][..], &claim_data(&h.instance, h.seq, &above, 0), &TOKEN, &[0], &was[0].data].concat());
    assert_eq!(error_of(l.send(&[as_it_left], false)), "InstructionError(0, MissingRequiredSignature)");
    let ix = l.ix(accounts, [&[cross::LAND][..], &claim_data(&h.instance, h.seq, &above, 0), &TOKEN, &[0], &now.data].concat());
    let landed = units(l.send(&[ix], false));
    let ix = l.ix(vec![rw(key(a)), rw(shells[0]), rw(l.payer.pubkey()), rw(l.vault), rw(reserve), ro(token)], vec![cross::FETCH_TOKEN]);
    let fetched = units(l.send(&[ix], false));
    let there = l.svm.get_account(&key(a)).unwrap();
    assert_eq!((there.owner, there.lamports, there.data), (token, lent, now.data));
    assert_eq!([tokens(&l, reserve), tokens(&l, key(b))], [35, 0]);
    println!("on Solana, for a token account: land {landed} units, fetch {fetched}; the token program run again {} in {} calls", ran.units, ran.calls);
}
