// SPDX-License-Identifier: AGPL-3.0-or-later
//! What does not leave a ledger below by one signature: a treasury, an account under a book's key, and the account of a program that went on into it.
use super::*;
use item::below::{self, Went, home_id};

/// `3 a = w` and `in + w = out`: the code, and what one update shows from the count `from`.
fn circuit() -> Vec<u8> {
    let wire = |k: u8, n: u64| [&[k][..], &n.to_le_bytes()].concat();
    [&1u64.to_le_bytes()[..], &[1], &wire(2, 0), &wire(3, 3), &wire(2, 1), &[0], &wire(0, 0), &wire(2, 1), &wire(1, 0)].concat()
}
fn update(from: u64, a: u64) -> Vec<u8> {
    let code = circuit();
    [&[0][..], &FLOOR, &COUNT.to_le_bytes(), &(3 * a).to_le_bytes(), &(code.len() as u16).to_le_bytes(), &code, &[2], &le(&[a, 3 * a, from + 3 * a])].concat()
}
fn treasury() -> [Dg; 6] {
    keyed(vk("solana-squared.vk.vault/v1", &[&FLOOR, &Circuit::read(&circuit()).unwrap().digest()]), 6, cell(COUNT))
}

impl Net {
    /// A run of the account that `a` asks for.
    fn begin_below(&mut self, a: &Asked<'_>) -> Result<Address, Option<u32>> {
        self.salt += 1;
        let (me, p) = (self.payer.pubkey(), pins());
        let at = Address::find_program_address(&[below::STEPS_SEED, me.as_ref(), &self.salt.to_le_bytes()], &PROGRAM).0;
        let (vault, root) = (self.vault, self.root);
        let ask = Leaves { by: a.by, vault: vault.as_array(), root: &root, inbox: INBOX, pins: &p, to: a.to.as_array(), opening: a.opening, unmade: None };
        let all = ask.below(&a.way, &[]);
        let from = self.lay(&all);
        let data = ask.below_steps_data(self.salt, a.way.len() as u8, Err((5, all.len() as u32)));
        let units = self.send(vec![], PROGRAM, vec![signer(me), rw(at), ro(SYSTEM), ro(from)], data, &[])?;
        println!("BELOW_STEPS, {} deep: {units} units", a.way.len());
        Ok(at)
    }

    /// `all` in an account, after five bytes of something else.
    fn lay(&mut self, all: &[u8]) -> Address {
        let from = Address::new_from_array([0xBB; 32]);
        self.svm.set_account(from, Account { lamports: 1 << 30, data: [&[9; 5][..], all].concat(), owner: SYSTEM, executable: false, rent_epoch: u64::MAX }).unwrap();
        from
    }

    fn step_below(&mut self, first: Vec<Instruction>, run: Address, more: &[AccountMeta], last: bool, shows: &[u8]) -> Sent {
        let accounts = [&[signer(self.payer.pubkey()), rw(run)][..], more].concat();
        self.send(first, PROGRAM, accounts, [&[below::STEP, last as u8][..], shows].concat(), &[])
    }

    /// The share's record and the counts of the ledgers `keys`.
    fn counted_at(&self, keys: &[Dg], id: &[u8; 32]) -> Vec<AccountMeta> {
        let find = |seeds: &[&[u8]]| Address::find_program_address(seeds, &PROGRAM).0;
        [rw(find(&[item::SHARE_SEED, self.vault.as_ref(), &self.root, id]))]
            .into_iter()
            .chain((1..=keys.len()).map(|n| rw(find(&[item::COUNT_SEED, self.vault.as_ref(), &self.root, &self.name(&keys[..n])]))))
            .collect()
    }

    fn certify_below(&mut self, run: Address, keys: &[Dg], id: &[u8; 32]) -> Sent {
        let accounts = [vec![signer(self.payer.pubkey()), rw(run), ro(SYSTEM)], self.counted_at(keys, id)].concat();
        self.send(vec![], PROGRAM, accounts, vec![below::CERTIFY], &[])
    }
}

/// A treasury two ledgers down is paid by updates that its owner signs for that ledger, in one receipt, and out of what is held for each ledger on the way.
#[test]
fn a_treasury_below_leaves_by_its_updates() {
    let ann = Keypair::new_from_array([1; 32]);
    let hers = dg(ann.pubkey().as_ref());
    // The inner ledger has more than is held for it: the treasury's part and hers do not both fit.
    let inner = Child::new(2, HELD + 600, &[treasury(), bare(hers, HELD)]);
    let outer = Child::new(1, 3 * HELD, &[inner.record()]);
    let mut n = Net::frozen(&[outer.record(), notes(), treasury()]);
    // What it is paid is less than an account's rent, so it goes to one that is there.
    n.svm.airdrop(&TO, 1_000_000).unwrap();
    let top = n.opened[0].clone();
    let keys = vec![outer.key, inner.key];
    let of = |to| Asked { way: vec![outer.down(&top), inner.down(&outer.opened[0])], keys: keys.clone(), opening: &inner.opened[0], by: TREASURY, to, shows: vec![] };
    let (name, id) = (n.name(&keys), item::below_id(&H, &n.name(&keys), &KEY));
    let says = |name: &[u8; 32], from: u64, a: u64, last: bool| vec![signed(&holder(), &item::release(name, &KEY, TO.as_array(), from, from + 3 * a, last))];
    let more = [ro(SYSVAR)];

    // One that leaves whole does not begin so.
    assert_eq!(n.begin_below(&Asked { by: SIGNER, ..of(TO) }), Err(Some(1272)));
    let run = n.begin_below(&of(TO)).unwrap();
    // What its owner signs for the vault's own ledger, where the same treasury is at the same address, or for the ledger between, is not for this one.
    for other in [*n.vault.as_array(), n.name(&keys[..1])] {
        assert_eq!(n.step_below(says(&other, COUNT, 100, false), run, &more, false, &update(COUNT, 100)), Err(Some(707)));
    }
    // And no step of the vault's own ledger goes on with the run: the receipt would be counted nowhere.
    let here = *n.vault.as_array();
    assert_eq!(n.step(says(&here, COUNT, 100, true), run, &more, true, &update(COUNT, 100)), Err(Some(1292)));
    println!("a step below: {} units", n.step_below(says(&name, COUNT, 100, false), run, &more, false, &update(COUNT, 100)).unwrap());
    assert_eq!(n.certify_below(run, &keys, &id), Err(Some(1298)), "its owner has not said that it was the last");
    n.step_below(says(&name, COUNT + 300, 100, true), run, &more, true, &update(COUNT + 300, 100)).unwrap();
    assert_eq!(n.step_below(says(&name, COUNT + 600, 100, true), run, &more, true, &update(COUNT + 600, 100)), Err(Some(1296)));
    // The run is no receipt until it is counted, at every ledger on the way and at these.
    assert_eq!(n.escape(run, &id, &TO), Err(Some(708)));
    assert_eq!(n.certify_below(run, &keys[..1], &id), Err(Some(1297)));
    assert_eq!(n.certify_below(run, &[inner.key, outer.key], &id).map_err(|e| e.is_some()), Err(true));
    println!("BELOW_CERTIFY: {} units", n.certify_below(run, &keys, &id).unwrap());
    n.pays(run, &id, &TO, 600);

    // Another recipient, or another sum, is another share under the id that is written.
    for (to, a) in [(EVE, 200), (TO, 201)] {
        let again = n.begin_below(&of(to)).unwrap();
        let m = vec![signed(&holder(), &item::release(&name, &KEY, to.as_array(), COUNT, COUNT + 3 * a, true))];
        n.step_below(m, again, &more, true, &update(COUNT, a)).unwrap();
        assert_eq!(n.certify_below(again, &keys, &id), Err(Some(1333)));
    }
    // Hers still fits, to the lamport.
    let whole = Asked { opening: &inner.opened[1], by: SELF, ..of(TO) };
    let at = n.below(&whole, &hers, vec![], AccountMeta::new_readonly(ann.pubkey(), true), &[&ann]).unwrap();
    n.pays(at, &item::below_id(&H, &name, &hers), &TO, HELD);
}

/// What the treasury takes counts against the others in its ledger, whoever is first.
#[test]
fn steps_below_take_no_more_than_is_held() {
    let ann = Keypair::new_from_array([1; 32]);
    let hers = dg(ann.pubkey().as_ref());
    let child = Child::new(1, HELD + 599, &[treasury(), bare(hers, HELD)]);
    let mut n = Net::frozen(&[child.record()]);
    let top = n.opened[0].clone();
    let keys = vec![child.key];
    let of = |by, i: usize| Asked { way: vec![child.down(&top)], keys: keys.clone(), opening: &child.opened[i], by, to: TO, shows: vec![] };
    let name = n.name(&keys);
    let at = n.below(&of(SELF, 1), &hers, vec![], AccountMeta::new_readonly(ann.pubkey(), true), &[&ann]).unwrap();
    n.pays(at, &item::below_id(&H, &name, &hers), &TO, HELD);
    let id = item::below_id(&H, &name, &KEY);
    for (a, fits) in [(200, false), (199, true)] {
        let run = n.begin_below(&of(TREASURY, 0)).unwrap();
        let m = vec![signed(&holder(), &item::release(&name, &KEY, TO.as_array(), COUNT, COUNT + 3 * a, true))];
        n.step_below(m, run, &[ro(SYSVAR)], true, &update(COUNT, a)).unwrap();
        if fits {
            n.certify_below(run, &keys, &id).unwrap();
            n.pays(run, &id, &TO, 3 * a);
        } else {
            assert_eq!(n.certify_below(run, &keys, &id), Err(Some(1331)));
            let me = n.payer.pubkey();
            n.send(vec![], PROGRAM, vec![signer(me), rw(run), rw(me)], vec![item::CLOSE], &[]).unwrap();
        }
    }
}

/// An account under a book's key in a ledger below leaves by last proofs that name that ledger.
#[test]
fn a_books_account_below_leaves_by_its_proofs() {
    let words = |st: &Dg| -> [u64; 32] { core::array::from_fn(|i| match i { 4..8 => st[i - 4], 0..4 | 10 => 70 + i as u64, _ => 0 }) };
    let vk = book_vk(&last_proof::key(&H, PROVER.as_array(), &BOOK, &words(&ZERO)));
    let child = Child::new(1, 2 * HELD, &[keyed(vk, 5, [8; 4])]);
    let mut n = Net::frozen(&[child.record()]);
    let top = n.opened[0].clone();
    let keys = vec![child.key];
    let (name, id) = (n.name(&keys), item::below_id(&H, &n.name(&keys), &KEY));
    let now = 100 + WIND + 1;
    let settled = v::VaultV3::from_bytes(&n.data(&n.vault)).unwrap().last_settle_slot;
    let st = |of: &[u8; 32], before: Dg, after: Dg, out: u64, legs: u64, last: bool| leg_named(&exit_tx(of, &KEY, TO.as_array(), last), of, &KEY, &vk, &before, &after, out, 9 + legs, SLOT + (now - settled));
    let checked = |n: &mut Net, st: &Dg| {
        let mut d = vec![0u8; 500];
        d[..8].copy_from_slice(&last_proof::CHECKED.to_le_bytes());
        d[8..40].copy_from_slice(&BOOK);
        d[136..392].copy_from_slice(&le(&words(st)));
        n.svm.set_account(CHECKED, Account { lamports: 1 << 30, data: d, owner: PROVER, executable: false, rent_epoch: u64::MAX }).unwrap();
    };
    let more = [ro(CHECKED), ro(n.vault)];
    let shows = |after: Dg, out: u64| [&bytes(&after)[..], &out.to_le_bytes(), &now.to_le_bytes()].concat();
    let run = n.begin_below(&Asked { way: vec![child.down(&top)], keys: keys.clone(), opening: &child.opened[0], by: PROVED, to: TO, shows: vec![] }).unwrap();
    // A proof for the vault's own ledger is of another account.
    let here = *n.vault.as_array();
    checked(&mut n, &st(&here, [8; 4], [9; 4], 1_000, 0, false));
    assert_eq!(n.step_below(vec![], run, &more, false, &shows([9; 4], 1_000)), Err(Some(1306)));
    checked(&mut n, &st(&name, [8; 4], [9; 4], 1_000, 0, false));
    println!("a leg below: {} units", n.step_below(vec![], run, &more, false, &shows([9; 4], 1_000)).unwrap());
    checked(&mut n, &st(&name, [9; 4], [10; 4], HELD - 1_000, 1, true));
    n.step_below(vec![], run, &more, true, &shows([10; 4], HELD - 1_000)).unwrap();
    n.certify_below(run, &keys, &id).unwrap();
    n.pays(run, &id, &TO, HELD);
}

/// The account of a program goes home out of a ledger that it went on into, by the word that it left at each ledger, and only so.
#[test]
fn a_programs_account_goes_home_from_below() {
    let (own, was, now) = ([0xC0; 32], b"a counter at three".to_vec(), b"a counter at nine".to_vec());
    let home = Address::new_from_array([0x61; 32]);
    let key = dg(home.as_ref());
    let rec = |x: Dg, n: u64| [key, x, [1, n, 0, 0], ZERO, ZERO, ZERO];
    let mark = 4;
    let gone = |to: &Dg, with: &Dg| -> [u8; 96] { [&bytes(to)[..], &own, bytes(with)].concat().try_into().unwrap() };
    let away = |g: &[u8; 96]| marked(mark, &BELOW, g);
    let x = marked(mark, &own, &now);
    // Two ledgers down. A ledger beside says that it has the account too, and nobody sent it there.
    let inner = Child::new(2, 2 * HELD, &[rec(x, HELD)]);
    let g2 = gone(&inner.key, &marked(mark, &own, &was));
    let outer = Child::new(1, 3 * HELD, &[rec(away(&g2), 0), inner.record()]);
    let g1 = gone(&outer.key, &marked(mark, &own, &was));
    let liar = Child::new(3, 9 * HELD, &[rec(x, 8 * HELD)]);
    let mut n = Net::frozen(&[rec(away(&g1), 0), outer.record(), liar.record()]);
    let (opened, p) = (n.opened.clone(), pins());
    let keys = [outer.key, inner.key];
    let id = home_id(&H, &n.name(&keys), &key, &x);

    let ask = |n: &mut Net, to: Address, mark: u64, way: &[Went<'_>], keys: &[Dg], data: &[u8]| {
        n.salt += 1;
        let (salt, me) = (n.salt, n.payer.pubkey());
        let at = Address::find_program_address(&[ACCOUNT_SEED, me.as_ref(), &salt.to_le_bytes()], &PROGRAM).0;
        let (vault, root) = (n.vault, n.root);
        let of = Leaves { by: GUEST, vault: vault.as_array(), root: &root, inbox: INBOX, pins: &p, to: to.as_array(), opening: &opened[0], unmade: None };
        let all = of.home(mark, way, &own, data);
        let from = n.lay(&all);
        let accounts = [vec![signer(me), rw(at), ro(SYSTEM), ro(from)], n.counted_at(keys, &home_id(&H, &n.name(keys), &key, &marked(mark, &own, data)))].concat();
        n.send(vec![], PROGRAM, accounts, of.home_data(salt, way.len() as u8, Err((5, all.len() as u32))), &[]).map(|units| {
            println!("BELOW_HOME, {} deep: {units} units", way.len());
            at
        })
    };
    let first = Went { gone: &g1, into: outer.down(&opened[1]), opening: &outer.opened[0] };
    let second = Went { gone: &g2, into: inner.down(&outer.opened[1]), opening: &inner.opened[0] };
    let way = [first, second];
    assert_eq!(ask(&mut n, EVE, mark, &way, &keys, &now), Err(Some(1280)), "to its own address");
    assert_eq!(ask(&mut n, home, mark, &way, &keys, &was), Err(Some(1282)), "as it is there");
    assert_eq!(ask(&mut n, home, mark + 1, &way, &keys, &now), Err(Some(1347)));
    // The ledger that has it and that nobody sent it to: the record above names another.
    let made_up = gone(&liar.key, &marked(mark, &own, &was));
    let lies = |g| [Went { gone: g, into: liar.down(&opened[2]), opening: &liar.opened[0] }];
    assert_eq!(ask(&mut n, home, mark, &lies(&made_up), &[liar.key], &now), Err(Some(1347)));
    assert_eq!(ask(&mut n, home, mark, &lies(&g1), &[liar.key], &now), Err(Some(1348)));
    // Nor is it home where it only passed.
    assert_eq!(ask(&mut n, home, mark, &way[..1], &keys[..1], &now), Err(Some(1275)));
    let at = ask(&mut n, home, mark, &way, &keys, &now).unwrap();
    n.pays(at, &id, &home, HELD);
    let again = ask(&mut n, home, mark, &way, &keys, &now).unwrap();
    assert_eq!(n.escape(again, &id, &home), Err(Some(22)));
}
