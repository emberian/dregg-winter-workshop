// SPDX-License-Identifier: AGPL-3.0-or-later
use dreggference_wire::pool5::DrgPool5Note;
use ed25519_dalek::Signer as _;

use super::super::credentials::{Credential, CredentialPolicy, Issuer, Presentation, present};
use super::super::evidence::OpenDoor;
use super::super::shielded_amm::Shielded;
use super::super::shielded_note::{Owned, ShieldedKey, note_asset, owner_of};
use super::super::{Action, Refused as Kernel, Rules, VkAccount};
use super::*;
use crate::uniform_blind_vc::vc_hold;

const E80: BinZkProfile = BinZkProfile::Everyday80;
const TOKEN: Address = [0x70; 20];
const RESERVE: Address = [0x10; 20];
/// The administrator of a proxy.
const ADMIN: Address = [0xAD; 20];
const PROGRAM: Word = [0x5B; 32];
/// Base units of a token of 18 decimals that a lamport is.
const GWEI: u64 = 1_000_000_000;
const SLOT: u64 = 3;

fn unhex(s: &str) -> Vec<u8> {
    let s = s.trim_start_matches("0x");
    let s = if s.len() % 2 == 1 { format!("0{s}") } else { s.to_string() };
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

fn hash(s: &str) -> Word {
    unhex(s).try_into().unwrap()
}

/// A holder on Ethereum's side.
struct Holder(k256::ecdsa::SigningKey);

impl Holder {
    fn new(n: u8) -> Self {
        Holder(k256::ecdsa::SigningKey::from_slice(&[n; 32]).unwrap())
    }
    fn address(&self) -> Address {
        address_of(self.0.verifying_key())
    }
    fn sign(&self, digest: &Word) -> Signature {
        let (sig, id) = self.0.sign_prehash_recoverable(digest).unwrap();
        Signature { rs: sig.to_bytes().into(), odd: id.is_y_odd() }
    }
}

fn pay(from: Address, to: Address, n: u128) -> Transfer {
    Transfer { from, to, amount: word(n) }
}

/// The transfer that anvil's node recorded takes the storage's root before to the one the node reported after.
#[test]
fn a_recorded_transfer() {
    // The strings of the file in order: each field's name, then its value.
    let file = include_str!("../../../../../dreggference/fixtures/evm/weth9-transfer-anvil.json");
    let words: Vec<&str> = file.split('"').skip(1).step_by(2).collect();
    let place = |from: usize, name: &str| from + words[from..].iter().position(|w| *w == name).unwrap() + 1;
    let (pre, post) = (place(0, "pre"), place(0, "post"));
    let root = |at: usize| hash(words[place(at, "storageHash")]);
    // Two slots, each with its key, its word and two nodes.
    let first = place(pre, "key");
    let second = place(first, "key");
    let proof: Vec<Vec<u8>> = [first, second].iter().flat_map(|k| [1, 2].map(|i| unhex(words[place(*k, "proof") + i - 1]))).collect();
    let nodes: BTreeMap<Word, &[u8]> = proof.iter().map(|n| (keccak(&[n]), &n[..])).collect();
    assert_eq!(hash(words[place(0, "codeHash")]), WETH9_CODE);
    let terms = Terms::weth9(1, TOKEN, RESERVE, NATIVE, 1);
    let from: Address = unhex(words[place(0, "from")]).try_into().unwrap();
    let call = unhex(words[place(0, "input")]);
    let (to, amount): (Address, Word) = (call[16..36].try_into().unwrap(), call[36..68].try_into().unwrap());
    let (a, b) = (terms.slot(&from), terms.slot(&to));
    assert_eq!(a, hash(words[first]));
    let s = Node::open(&root(pre), &nodes).unwrap();
    let left = sub(&s.word(&a).unwrap(), &amount).unwrap();
    let got = add(&s.word(&b).unwrap(), &amount).unwrap();
    let after = s.store(&a, &left).unwrap().store(&b, &got).unwrap();
    assert_eq!(after.root(), root(post));
}

/// A trie after any writes is the trie of what is left, and a step run on the nodes it is sent has the root that the whole state has.
#[test]
fn roots_do_not_depend_on_the_way() {
    let terms = Terms::weth9(BASE, TOKEN, RESERVE, NATIVE, 1);
    let mut rng = dsig_field::rng::SplitMix64::new(7);
    let people: Vec<Address> = (0..40u8).map(|i| [i + 0x40; 20]).chain([RESERVE]).collect();
    let mut v = Vault::new(terms, word(1_000_000)).unwrap();
    let mut held: BTreeMap<Address, u128> = BTreeMap::from([(RESERVE, 1_000_000)]);
    for round in 0..60 {
        let transfers: Vec<Transfer> = (0..1 + rng.next_u64() % 4)
            .map(|_| {
                let rich: Vec<Address> = held.iter().filter(|h| *h.1 > 0).map(|h| *h.0).collect();
                let from = rich[rng.next_u64() as usize % rich.len()];
                let to = people[rng.next_u64() as usize % people.len()];
                // Often all that the sender has, so that leaves go too.
                let n = if rng.next_u64() % 2 == 0 { held[&from] } else { 1 + u128::from(rng.next_u64()) % held[&from] };
                *held.get_mut(&from).unwrap() -= n;
                *held.entry(to).or_default() += n;
                pay(from, to, n)
            })
            .collect();
        let step = v.step(transfers.clone());
        v = v.follow(&transfers).unwrap();
        let ran = step.run(&terms).unwrap_or_else(|e| panic!("round {round}: {e:?}"));
        assert_eq!(ran.root, v.root());
        let mut fresh = Node::Empty;
        for (a, n) in held.iter().filter(|h| *h.1 > 0) {
            fresh = fresh.store(&terms.slot(a), &word(*n)).unwrap();
        }
        assert_eq!(fresh, v.storage);
        for (a, n) in &held {
            assert_eq!(v.balance(a), Ok(word(*n)));
        }
    }
    // A step without one of its nodes says so, and one with a changed node does too.
    let from = *held.iter().find(|h| *h.1 > 0).unwrap().0;
    let step = v.step(vec![pay(from, RESERVE, 1)]);
    for i in 0..step.nodes.len() {
        let mut s = step.clone();
        s.nodes.remove(i);
        assert!(s.run(&terms).is_err() || s.run(&terms).unwrap().root == step.run(&terms).unwrap().root);
        let mut s = step.clone();
        s.nodes[i][5] ^= 1;
        assert!(s.run(&terms).is_err() || s.run(&terms).unwrap().root == step.run(&terms).unwrap().root);
    }
}

/// The sample of Lean `Weth9Solana.sampleInput`: 7 of 100 to an account with 5.
fn input_of(payer: &Word, from: &Word, to: &Word, stored: &Word, had: u64, amount: u64, lamports: u64) -> Vec<u8> {
    let mut d = vec![0; input::LEN];
    let mut put = |k: usize, b: &[u8]| d[k..k + b.len()].copy_from_slice(b);
    put(0, &3u64.to_le_bytes());
    put(9, &[1]);
    [10_344, 20_744].iter().for_each(|k| put(*k, &[255]));
    [(10_424, 64u64), (20_824, 64), (31_144, 32), (input::FROM_DATA + 32, had), (input::TO_DATA + 32, 5), (input::AMOUNT, amount), (input::FROM + 64, lamports)]
        .iter()
        .for_each(|(k, n)| put(*k, &n.to_le_bytes()));
    put(input::PAYER, payer);
    put(input::FROM, from);
    put(input::FROM + 32, &PROGRAM);
    put(input::FROM_DATA, payer);
    put(input::TO, to);
    put(input::TO_DATA, stored);
    put(input::TO + 32, &PROGRAM);
    d
}

#[test]
fn the_transfer_program() {
    let d = input_of(&[1; 32], &[2; 32], &[3; 32], &[4; 32], 100, 7, 50);
    let out = sbpf_transfer(&d).unwrap();
    let at = |k: usize| u64::from_le_bytes(out[k..k + 8].try_into().unwrap());
    assert_eq!((at(input::FROM_DATA + 32), at(input::TO_DATA + 32)), (93, 12));
    assert_eq!(d.iter().zip(&out).filter(|(a, b)| a != b).count(), 2);
    assert_eq!(sbpf_transfer(&input_of(&[1; 32], &[2; 32], &[3; 32], &[4; 32], 6, 7, 50)), Err(10));
    let mut other = d.clone();
    other[input::PAYER] ^= 1;
    assert_eq!(sbpf_transfer(&other), Err(9));
    // The credit wraps, as the program's does.
    let mut full = d;
    full[input::TO_DATA + 32..input::TO_DATA + 64].fill(0xff);
    assert_eq!(sbpf_transfer(&full).unwrap()[input::TO_DATA + 32], 6);
}

fn statement(terms: &Terms, v: &Vault, after: &Vault, delta: i64) -> LegStatement {
    LegStatement { tx: [9; 50], key: [2; 50], nonce: 4, slot: SLOT, before: v.commitment(), after: after.commitment(), deltas: vec![Delta { asset: terms.asset, delta }] }
}

/// What a leg's verifier refuses, one at a time.
#[test]
fn a_leg_is_what_it_says() {
    let (alice, bob) = (Holder::new(1), Holder::new(2));
    let terms = Terms::weth9(BASE, TOKEN, RESERVE, NATIVE, GWEI);
    let unit = u128::from(GWEI);
    let v = Vault::new(terms, word(1_000_000 * unit)).unwrap().follow(&[pay(RESERVE, alice.address(), 500 * unit)]).unwrap();
    // Alice pays Bob, and takes 30 out.
    let transfers = vec![pay(alice.address(), bob.address(), 5 * unit + 1), pay(alice.address(), RESERVE, 30 * unit)];
    let (step, after) = (v.step(transfers.clone()), v.follow(&transfers).unwrap());
    let st = statement(&terms, &v, &after, -30);
    let ran = step.run(&terms).unwrap();
    let good = EvmProof::from_step(step, vec![alice.sign(&terms.message(&st, -30, &ran.batch))], vec![]);
    assert_eq!(good.check(&terms, &st, None), Ok(ran));
    let words = good.step.public_words(&terms, &ran);
    assert_eq!((words.len(), words[16]), (17, 2));

    let refuse = |p: &EvmProof, st: &LegStatement, e| assert_eq!(p.check(&terms, st, None), Err(e));
    refuse(&good, &LegStatement { deltas: vec![Delta { asset: NATIVE, delta: -31 }], ..st.clone() }, Refused::Port);
    refuse(&good, &LegStatement { deltas: vec![], ..st.clone() }, Refused::Port);
    refuse(&good, &LegStatement { after: v.commitment(), ..st.clone() }, Refused::After);
    refuse(&good, &LegStatement { before: after.commitment(), ..st.clone() }, Refused::Before);
    // The signature is for this transaction, account and count.
    refuse(&good, &LegStatement { nonce: 5, ..st.clone() }, Refused::Signature);
    refuse(&good, &LegStatement { tx: [8; 50], ..st.clone() }, Refused::Signature);
    refuse(&good, &LegStatement { key: [3; 50], ..st.clone() }, Refused::Signature);
    let by = |h: &Holder| EvmProof { signatures: vec![h.sign(&terms.message(&st, -30, &ran.batch))], ..good.clone() };
    refuse(&by(&bob), &st, Refused::Signature);
    // More than she has, a fraction of a unit out, and another contract's code.
    assert_eq!(v.step(vec![pay(alice.address(), bob.address(), 500 * unit + 1)]).run(&terms), Err(Refused::Funds));
    assert_eq!(v.step(vec![pay(alice.address(), RESERVE, unit + 1)]).run(&terms), Err(Refused::Port));
    assert_eq!(good.step.run(&Terms { code: [1; 32], ..terms }), Err(Refused::Token));
    assert_eq!(v.step(vec![]).run(&terms), Err(Refused::Batch));
    // A transfer to oneself moves nothing.
    let own = v.step(vec![pay(alice.address(), alice.address(), 500 * unit)]).run(&terms).unwrap();
    assert_eq!((own.root, own.moved), (v.root(), 0));
}

/// USDC's word of a balance has the issuer's hold in its top bit, and an account that is held neither pays nor receives.
#[test]
fn a_held_balance_does_not_move() {
    let terms = Terms::usdc_on_base(RESERVE, 7, ADMIN);
    let (alice, bob) = ([0xA1; 20], [0xB0; 20]);
    let mut v = Vault::new(terms, word(1_000)).unwrap().follow(&[pay(RESERVE, alice, 100), pay(RESERVE, bob, 50)]).unwrap();
    let mut held = word(50);
    held[0] |= 0x80;
    set(&mut v, &terms.token, &terms.slot(&bob), &held);
    assert_eq!(v.step(vec![pay(bob, alice, 1)]).run(&terms), Err(Refused::Held));
    assert_eq!(v.step(vec![pay(alice, bob, 1)]).run(&terms), Err(Refused::Held));
    assert!(v.step(vec![pay(alice, RESERVE, 1)]).run(&terms).is_ok());
    assert_eq!(v.step(vec![pay(alice, RESERVE, 1)]).run(&Terms { balances: word(3), ..terms }), Err(Refused::Token));
}

/// Store `w` at `slot` of an account of the state, as the chain's own transactions would.
fn set(v: &mut Vault, account: &Address, slot: &Word, w: &Word) {
    let s = if *account == v.terms.token { &mut v.storage } else { v.others.get_mut(account).unwrap() };
    *s = s.clone().store(slot, w).unwrap();
    let (root, at) = (s.root(), nibbles(&keccak(&[account])));
    let held = Held { storage: root, ..Held::read(v.state.get(&at).unwrap().unwrap()).unwrap() };
    v.state = v.state.clone().put(&at, held.encoded()).unwrap();
}

/// What the code asks of other words than the balances: the pause, who is blocked, and which implementation the proxy runs.
#[test]
fn a_token_moves_only_as_its_code_lets_it() {
    let (alice, bob) = ([0xA1; 20], [0xB0; 20]);
    let run = |v: &Vault, t: Transfer| v.step(vec![t]).run(&v.terms);
    let full = |terms: Terms| Vault::new(terms, word(1_000)).unwrap().follow(&[pay(RESERVE, alice, 100)]).unwrap();
    let refused = |v: &Vault, t| assert_eq!(run(v, t), Err(Refused::Law));

    let usdc = full(Terms::usdc_on_base(RESERVE, 7, ADMIN));
    assert_eq!(Vault::from_bytes(&usdc.to_bytes()).map(|v| v.to_bytes()), Some(usdc.to_bytes()));
    // The pauser's address is any, and the bit over it is the pause.
    let mut v = usdc.clone();
    let mut pauser = word(0);
    pauser[12..].fill(0x77);
    set(&mut v, &BASE_USDC, &word(1), &pauser);
    assert!(run(&v, pay(alice, bob, 1)).is_ok());
    pauser[11] = 1;
    set(&mut v, &BASE_USDC, &word(1), &pauser);
    refused(&v, pay(alice, bob, 1));
    // The proxy does not run the implementation for its administrator, and the implementation knows no address zero.
    refused(&usdc, pay(ADMIN, bob, 0));
    refused(&usdc, pay(alice, [0; 20], 1));
    assert_eq!(usdc.step(vec![pay(alice, bob, 1)]).run(&Terms { admin: Some(bob), ..usdc.terms }), Err(Refused::Law));
    assert_eq!(usdc.step(vec![pay(alice, bob, 1)]).run(&Terms { admin: None, ..usdc.terms }), Err(Refused::Token));

    let stock = full(Terms::equity(TOKEN, RESERVE, 7, 1, [0x33; 50]));
    assert_eq!(Vault::from_bytes(&stock.to_bytes()).map(|v| v.to_bytes()), Some(stock.to_bytes()));
    assert!(run(&stock, pay(alice, bob, 1)).is_ok());
    // Whom the beacon blocks neither pays nor receives.
    let mut v = stock.clone();
    set(&mut v, &EQUITY_BEACON, &mapped(&word(2), &bob), &word(1));
    refused(&v, pay(alice, bob, 1));
    refused(&v, pay(bob, alice, 0));
    assert!(run(&v, pay(alice, RESERVE, 1)).is_ok());
    // An implementation that nothing is proved of.
    let mut v = stock;
    set(&mut v, &EQUITY_BEACON, &word(1), &word(0xBAD));
    refused(&v, pay(alice, bob, 1));
}

/// A venue whose policy asks for whether somebody is a person, a credential that says so, and the venue's door in the issuer's era.
fn a_door() -> (CredentialPolicy, Credential, OpenDoor) {
    let mut issuer = Issuer::new([3; 32], 7, 40).unwrap();
    let policy = CredentialPolicy {
        venue: [0x5A; 32],
        issuer: issuer.key(),
        schema_id: 7,
        must_show: 0b100,
        shown: [0, 0, 1, 0, 0, 0],
        range: (18, 150),
        association: None,
        profile: E80,
    };
    let blind = [1, 2, 3];
    let place = issuer.enroll([34, 756, 1, 0, 0, 0], vc_hold(&blind)).unwrap();
    let credential = issuer.credential(place, blind).unwrap().unwrap();
    let open = OpenDoor { venue: Venue::from(policy.clone()), heartbeats: vec![issuer.word().unwrap().1], era: issuer.era() };
    (policy, credential, open)
}

fn rules<R>(names: &dyn Fn(&Digest) -> Option<Vec<Key>>, f: impl FnOnce(&Rules<'_>) -> R) -> R {
    f(&Rules {
        bridged: &|_| true,
        asset_of: &|_| None,
        first: 0,
        deposits: &[],
        empty: [0; 50],
        place: None,
        names,
        handover_tx: &|_, _, _| [0; 50],
        home: &|_, _, _, _| [0; 50],
    })
}

/// A payer's lamports and notes of the pool go to a holder on Ethereum's side in one transaction, with a proof of the spend; and with any one part off, none
/// of the three accounts changes.
#[test]
fn three_sides_in_one_transaction() {
    let payer = ed25519_dalek::SigningKey::from_bytes(&[5; 32]);
    let (alice, address) = (Holder::new(1), payer.verifying_key().to_bytes());
    let terms = Terms::weth9(BASE, TOKEN, RESERVE, NATIVE, GWEI);
    let v = Vault::new(terms, word(u128::from(u64::MAX) * u128::from(GWEI))).unwrap();
    let (evm, pool, instance) = ([2; 50], wide(&[4, 0, 0, 1]), [7, 7, 7, 7]);

    // The shielded account has a note of 1,000 lamports.
    let key = ShieldedKey { asset: 7, pool: [6; 50], slack: [1 << 12; 2], floor: 100_000, epoch_slots: 2, out: None };
    let (sk, guard) = ([0x51; 32], [0x62; 32]);
    let note = DrgPool5Note::standard(note_asset(NATIVE), 1_000, owner_of(&sk, &guard), [9; 24]);
    let owned = Owned { note, key: sk, guard };
    let empty = Shielded::new(key, instance, short(&pool), SLOT);
    let notes = empty.shield(vec![note], 0, Opening { exits: vec![], keys: vec![short(&pool)] }, SLOT).unwrap().after;

    let vk = |vk, commitment, port| Account::Vk(VkAccount { vk, floor: None, commitment, port, nonce: 0 });
    let mut s = State { slot: SLOT, vault: vec![(NATIVE, 2_000)], ..State::default() };
    s.accounts.put(solana_key(&address), Account::Svm { lamports: 1_000, token: None, data: [0; 50] }).unwrap();
    s.accounts.put(evm, vk(terms.vk(), v.commitment(), vec![])).unwrap();
    s.accounts.put(pool, vk(key.digest(), wide(&notes.commitment()), vec![(NATIVE, 1_000)])).unwrap();

    // 70 of the payer's and 530 of the notes are 600 of the holder's.
    let transfers = vec![pay(RESERVE, alice.address(), 600 * u128::from(GWEI))];
    let after = v.follow(&transfers).unwrap();
    let step = v.step(transfers);
    let batch = step.run(&terms).unwrap().batch;
    let order = Order { payer: address, evm, pool, asset: NATIVE, pays: 70, out: 530, up: 600, fee: 5, batch, nonce: 1 };
    let spend = notes.pay_out(&owned, 530, &short(&order.tx()), [3; 24], E80, [8; 32]).unwrap();
    let made = notes.paid(spend, 530, order.salt(), order.opening(), SLOT).unwrap();
    let payment = Payment { order, signature: payer.sign(&order.tx()).to_bytes(), run: None };
    let leg = (EvmProof::from_step(step, vec![], vec![]), after.commitment());
    let exec = compose(&order, &s, payment, leg, Some(made)).unwrap();

    let empty_circuits = BTreeMap::new();
    let be = Atomic { instance, terms: &[terms], door: None, circuits: &empty_circuits, program: PROGRAM, profile: E80 };
    let names = |tx: &Digest| (*tx == order.tx()).then(|| order.keys().to_vec());
    rules(&names, |cfg| {
        let run = |e: &Exec<Proof>| s.apply(cfg, &be, &Action::Exec(e.clone()));
        let t = run(&exec).unwrap();
        let of = |s: &State, k: &Key| s.accounts.get(k).unwrap().unwrap().clone();
        assert_eq!(of(&t, &solana_key(&address)), Account::Svm { lamports: 925, token: None, data: [0; 50] });
        assert_eq!(of(&t, &evm).as_vk().unwrap(), &VkAccount { vk: terms.vk(), floor: None, commitment: after.commitment(), port: vec![(NATIVE, 600)], nonce: 1 });
        assert_eq!(of(&t, &pool).as_vk().unwrap().port, vec![(NATIVE, 470)]);
        assert_eq!((t.supply(NATIVE), t.fees), (s.supply(NATIVE), 5));
        assert_eq!(after.balance(&alice.address()), Ok(word(600 * u128::from(GWEI))));
        // Done once.
        assert_eq!(t.apply(cfg, &be, &Action::Exec(exec.clone())).unwrap_err(), Kernel::Done);

        let off = |f: &dyn Fn(&mut Exec<Proof>)| {
            let mut e = exec.clone();
            f(&mut e);
            run(&e).unwrap_err()
        };
        // The payer keeps a lamport, or its signature is another's.
        assert_eq!(off(&|e| e.writes[0].1 = Account::Svm { lamports: 926, token: None, data: [0; 50] }), Kernel::Evidence);
        assert_eq!(
            off(&|e| if let Some(Evidence::Builtin(Proof::Payment(p))) = &mut e.evidence { p.signature[0] ^= 1 }),
            Kernel::Evidence
        );
        // The holder gets a unit more than comes in, by the leg's word or in the token's ledger.
        assert_eq!(off(&|e| e.legs[0].deltas[0].delta = 601), Kernel::Leg);
        assert_eq!(off(&|e| if let Proof::Evm(p) = &mut e.legs[0].proof { p.step.transfers[0].amount = word(601 * u128::from(GWEI)) }), Kernel::Leg);
        // The notes pay a lamport more than their proof takes out, or the proof is of something else.
        assert_eq!(off(&|e| e.legs[1].deltas[0].delta = -531), Kernel::Leg);
        assert_eq!(
            off(&|e| {
                if let Proof::Pool(p) = &mut e.legs[1].proof
                    && let super::super::shielded_amm::Op::Pay { spend, .. } = &mut p.op
                {
                    spend.nullifiers.swap(0, 1)
                }
            }),
            Kernel::Leg
        );
        // Every part in order but one left out.
        assert_eq!(off(&|e| drop(e.legs.pop())), Kernel::NotItsAccounts);
        assert_eq!(off(&|e| e.fee = 6), Kernel::Evidence);
    });
}

/// A tokenized equity on Robinhood Chain: a payer's tokens go by the transfer program, and whoever receives shows a credential that says no more than the venue
/// asks. Without it, or with somebody else's, nothing is done.
#[test]
fn an_equity_is_received_with_a_credential() {
    let (policy, credential, open) = a_door();
    let door = open.at(1_000);

    let payer = ed25519_dalek::SigningKey::from_bytes(&[5; 32]);
    let (address, account, evm) = (payer.verifying_key().to_bytes(), [0x22; 32], [2; 50]);
    let alice = Holder::new(1).address();
    let terms = Terms::equity(TOKEN, RESERVE, 7, 1, open.venue.digest());
    assert_eq!(terms.chain, 4663);
    let v = Vault::new(terms, word(1_000)).unwrap();
    let transfers = vec![pay(RESERVE, alice, 7)];
    let after = v.follow(&transfers).unwrap();
    let step = v.step(transfers);
    let batch = step.run(&terms).unwrap().batch;
    let order = Order { payer: address, evm, pool: [0; 50], asset: 7, pays: 7, out: 0, up: 7, fee: 5, batch, nonce: 1 };
    let d = input_of(&address, &account, &[0x33; 32], &evm[..32].try_into().unwrap(), 100, 7, 50);
    let image = AccountInfoSnapshot { pubkey: account, lamports: 50, owner: PROGRAM, executable: false, data: d[input::FROM_DATA..input::FROM_DATA + 64].to_vec() };
    let Ok(Account::Svm { data, .. }) = super::super::evidence::step_account(&image) else { panic!("an account") };

    let mut s = State { slot: SLOT, vault: vec![(7, 100)], ..State::default() };
    s.accounts.put(solana_key(&account), Account::Svm { lamports: 50, token: Some((7, 100)), data }).unwrap();
    s.accounts.put(evm, Account::Vk(VkAccount { vk: terms.vk(), floor: None, commitment: v.commitment(), port: vec![], nonce: 0 })).unwrap();

    let shown = |to: &Address| {
        let p = present(&policy, &credential, &terms.scope(&evm), &receiver(to, &order.tx()), None, [6; 32]).unwrap();
        Admission { presentation: Presentation::UniformBlind(p), innocence: None }
    };
    let exec = |admissions| {
        let payment = Payment { order, signature: payer.sign(&order.tx()).to_bytes(), run: Some(d.clone()) };
        let leg = (EvmProof::from_step(step.clone(), vec![], admissions), after.commitment());
        compose(&order, &s, payment, leg, None).unwrap()
    };
    let empty_circuits = BTreeMap::new();
    let be = Atomic { instance: [0; 4], terms: &[terms], door: Some(door), circuits: &empty_circuits, program: PROGRAM, profile: E80 };
    let names = |tx: &Digest| (*tx == order.tx()).then(|| vec![solana_key(&account), evm]);
    rules(&names, |cfg| {
        let run = |be: &Atomic<'_>, e: Exec<Proof>| s.apply(cfg, be, &Action::Exec(e));
        let t = run(&be, exec(vec![(alice, shown(&alice))])).unwrap();
        let Some(Account::Svm { lamports: 45, token: Some((7, 93)), .. }) = t.accounts.get(&solana_key(&account)).unwrap() else { panic!("the payer's account") };
        assert_eq!(t.accounts.get(&evm).unwrap().unwrap().as_vk().unwrap().port, vec![(7, 7)]);
        assert_eq!((t.supply(7), t.supply(NATIVE)), (s.supply(7), s.supply(NATIVE)));

        assert_eq!(run(&be, exec(vec![])).unwrap_err(), Kernel::Leg);
        // One shown for another address is good for no more than that.
        assert_eq!(run(&be, exec(vec![(alice, shown(&[0xB0; 20]))])).unwrap_err(), Kernel::Leg);
        assert_eq!(run(&Atomic { door: None, ..be }, exec(vec![(alice, shown(&alice))])).unwrap_err(), Kernel::Leg);
        // Accounts of another program are nobody's tokens.
        let other = Atomic { program: [1; 32], instance: [0; 4], terms: &[terms], door: Some(door), circuits: &empty_circuits, profile: E80 };
        assert_eq!(run(&other, exec(vec![(alice, shown(&alice))])).unwrap_err(), Kernel::Evidence);
    });
}

/// The vault froze. Whoever has a balance leaves with it by the nodes of two paths and its own key, in any order, once each, and the port has it for all of them.
#[test]
fn everybody_leaves_a_frozen_vault() {
    let holders: Vec<Holder> = (1..9).map(Holder::new).collect();
    let terms = Terms::weth9(BASE, TOKEN, RESERVE, NATIVE, GWEI);
    let unit = u128::from(GWEI);
    let mut v = Vault::new(terms, word(1_000_000 * unit)).unwrap();
    v = v.follow(&holders.iter().map(|h| pay(RESERVE, h.address(), 100 * unit)).collect::<Vec<_>>()).unwrap();
    // One pays another a fraction of a unit.
    v = v.follow(&[pay(holders[0].address(), holders[1].address(), 1)]).unwrap();
    let mut frozen = Frozen::new(terms, v.commitment(), 800);
    let to = [0x99; 50];
    let shows = |h: &Holder, to: &Digest| {
        let x = v.leaving(h.address());
        Leaving { signature: h.sign(&terms.exit_message(&v.commitment(), to, &v.balance(&h.address()).unwrap())), ..x }
    };
    for (i, h) in holders.iter().enumerate().rev() {
        let x = shows(h, &to);
        // To nobody else, by nobody else, and from no other state.
        assert_eq!(frozen.take(&[0x98; 50], &x), Err(Refused::Signature));
        assert_eq!(frozen.take(&to, &Leaving { signature: shows(&holders[(i + 1) % 8], &to).signature, ..x.clone() }), Err(Refused::Signature));
        assert_eq!(frozen.take(&to, &Leaving { seq: 1, ..x.clone() }), Err(Refused::Before));
        assert_eq!(frozen.take(&to, &x), Ok(if i == 0 { 99 } else { 100 }));
        assert_eq!(frozen.take(&to, &x), Err(Refused::Left));
    }
    assert_eq!((frozen.paid, frozen.left.len()), (799, 8));
    // Whoever has nothing has nothing to show, and is paid nothing.
    let stranger = Holder::new(77);
    assert_eq!(frozen.take(&to, &shows(&stranger, &to)), Ok(0));
}

/// The digests that Lean's definitions evaluate to, of the same terms: `Terms.commit`, `Terms.vk`, `Terms.message`, `Terms.exitMessage`, `balanceSlot` and `digestOf`.
#[test]
fn names_are_leans() {
    let key = |n: u8| -> Digest { std::array::from_fn(|i| if i == 0 { n } else { 0 }) };
    let token = unhex("C02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2").try_into().unwrap();
    let terms = Terms::weth9(BASE, token, RESERVE, 7, 1);
    let is = |b: &[u8], x: &str| assert_eq!(b.iter().map(|b| format!("{b:02x}")).collect::<String>(), x);
    is(&terms.commit(&[0x11; 32], 5), "2fc24f41b88a9ab36ad07fc3b9e9c026606b91020ae68b16f55ab39d23b209e4c63a7eddad054faf870c034c78edf75a0369");
    is(&terms.vk(), "2bcc6305f5f26d6bce24f26df71891b0f9517b000dd99dfba957f22fc171792843131584ffc694a0857629bcab10fd6b1036");
    let st = LegStatement { tx: key(9), key: key(2), nonce: 4, slot: 0, before: key(0), after: key(0), deltas: vec![] };
    is(&terms.message(&st, -30, &[0x22; 32]), "d43e2e2da27e2638eb014114fe50f8ae45f252f430b1be0a550d8fcffcf70b67");
    is(&terms.exit_message(&key(3), &key(4), &word(1000)), "b77add4488ae7321fd895b780c59b0e4d9e29a185124a2a1d87769626aa1e681");
    is(&terms.slot(&RESERVE), "71771163681abee58577df4eef04634dd63690bc00cc4db330705f9b2abb931a");
    is(&batch_digest(&posted(&[pay(RESERVE, [0x20; 20], 7)]).unwrap()), "0a98a5e8fcb23a25d9c25472f68037614969a1667fa1ed07d0524af2b421c601");
}

fn minimal_weth9_pub17_slbc() -> LoadedSlabCircuit {
    let lin = |idx: u32| -> Vec<u8> {
        let mut out = 0u64.to_le_bytes().to_vec();
        out.extend_from_slice(&1u32.to_le_bytes());
        out.extend_from_slice(&idx.to_le_bytes());
        out.extend_from_slice(&[0u8, 0u8]);
        out
    };
    let mut b = b"SLBC".to_vec();
    // version=1, num_words=18, pub_io_len=17, n_and=1, n_mul=0, n_tables=0, n_reads=0
    for v in [1u32, 18, 17, 1, 0, 0, 0] {
        b.extend_from_slice(&v.to_le_bytes());
    }
    for idx in 0..17u32 {
        b.extend_from_slice(&idx.to_le_bytes());
    }
    // One AND constraint binding w0 & w1 = w17.
    b.extend([lin(0), lin(1), lin(17)].concat());
    LoadedSlabCircuit::from_slbc_bytes(&b).expect("17-word SLBC loads")
}

/// Real `SlabCircuitProof` settlement for `EvmAccountLeg` wired through `evidence::Verifier`
/// (`VkDesc::EvmAccount` / `Proof::EvmAccount`) in both `Form::Kernel` and `Form::Step`, plus
/// strict refusal of caller-claimed non-WETH9 token semantics and tampered proofs.
#[test]
fn weth9_zk_proof_settles_through_evidence_verifier_and_refuses_spoofed_token() {
    use super::super::evidence::{self, Chain, Form, StepChain, Verifier, VkDesc, World};
    use super::super::step::{short, wide};
    use crate::sbpf_zk_exec::cpi::{Programs, Reserved, RENT};
    use crate::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;

    let (alice, bob) = (Holder::new(11), Holder::new(12));
    let circuit = minimal_weth9_pub17_slbc();
    let terms = Terms { circuit: Some(*circuit.digest50()), ..Terms::weth9(BASE, TOKEN, RESERVE, NATIVE, GWEI) };
    let unit = u128::from(GWEI);
    let v0 = Vault::new(terms, word(1_000_000 * unit)).unwrap();
    let v1 = v0.follow(&[pay(RESERVE, alice.address(), 500 * unit)]).unwrap();
    let transfers = vec![
        pay(RESERVE, alice.address(), 100 * unit),
        pay(alice.address(), bob.address(), 25 * unit),
    ];
    let step = v1.step(transfers.clone());
    let ran = step.run(&terms).unwrap();
    let v2 = v1.follow(&transfers).unwrap();
    assert_eq!(ran.root, v2.root());

    // Canonical wire roundtrips for Terms, Vault, and posted table.
    assert_eq!(Terms::from_bytes(&terms.to_bytes()), Some(terms));
    let v1_rt = Vault::from_bytes(&v1.to_bytes()).expect("vault roundtrips");
    assert_eq!((v1_rt.root(), v1_rt.seq), (v1.root(), v1.seq));
    let posted_words = posted(&transfers).unwrap();
    assert_eq!(decode_posted(&posted_words), Ok(transfers.clone()));

    let pub_io: [u64; 17] = step.public_words(&terms, &ran).try_into().expect("17 public words");
    let mut witness = pub_io.to_vec();
    witness.push(pub_io[0] & pub_io[1]);
    let zk = BatchZkProof::prove(&circuit, pub_io, &witness, posted_words, v1.seq, E80, [0x42; 32]).expect("prove");

    // Verify through `evidence::Verifier` in Form::Kernel (50-byte commitments).
    let mut world = World::default();
    let _digest = world.add_evm_circuit(circuit);
    let chain = Chain { id: [1; 50], assets: BTreeMap::new(), bridged: BTreeSet::new(), programs: Programs { deployed: vec![], token: SPL_TOKEN_PROGRAM_ID, reserved: Reserved::runtime(), rent: RENT }, profile: E80 };
    let st_kernel = LegStatement {
        tx: [0x99; 50],
        key: [0x22; 50],
        nonce: 1,
        slot: SLOT,
        before: v1.commitment(),
        after: v2.commitment(),
        deltas: vec![Delta { asset: NATIVE, delta: 100 }],
    };
    let sig_kernel = alice.sign(&terms.message(&st_kernel, 100, &ran.batch));
    let evm_proof = EvmProof::from_zk(zk.clone(), vec![sig_kernel], vec![]);
    let leg = EvmAccountLeg { terms, proof: evm_proof };
    let leg_rt = EvmAccountLeg::from_bytes(&leg.to_bytes()).expect("EvmAccountLeg wire roundtrip");
    let vk_desc = VkDesc::EvmAccount(Box::new(terms));
    assert_eq!(vk_desc.digest(), terms.vk());

    let ver_kernel = Verifier::new(&world, &chain);
    assert!(ver_kernel.leg(&vk_desc.digest(), &st_kernel, &evidence::Proof::EvmAccount(Box::new(leg_rt.clone()))));

    // Verify through `evidence::Verifier` in Form::Step (32-byte truncated commitments).
    let step_chain = StepChain { id: [2; 50], solana: None, floors: None, profile: E80 };
    let st_step = LegStatement {
        before: wide(&short(&v1.commitment())),
        after: wide(&short(&v2.commitment())),
        ..st_kernel.clone()
    };
    let sig_step = alice.sign(&terms.message(&st_step, 100, &ran.batch));
    let leg_step = EvmAccountLeg { terms, proof: EvmProof::from_zk(zk.clone(), vec![sig_step], vec![]) };
    let ver_step = Verifier::of(&world, Form::Step(&step_chain), evidence::Stripped::Refuse);
    let vk_step = wide(&short(&vk_desc.digest()));
    assert!(ver_step.leg(&vk_step, &st_step, &evidence::Proof::EvmAccount(Box::new(leg_step))));

    // Isolated trial, decoded wire claim and append share only the slab result.
    use super::super::step::{Moves, claims::{Claim, stripped_in_draft}};
    let st = LegStatement { tx: wide(&short(&st_step.tx)), key: wide(&short(&st_step.key)), ..st_step };
    let sig = alice.sign(&terms.message(&st, 100, &ran.batch));
    let trial = EvmProof::from_zk(zk.clone(), vec![sig], vec![]);
    let memo = BatchMemo::default();
    let run = |p: &EvmProof, st: &LegStatement| {
        p.check_in_draft(&terms, st, None, &world.evm_circuits, &|d| wide(&short(d)), Some(&memo))
    };
    assert_eq!(run(&trial, &st), Ok(ran));
    let wire = EvmAccountLeg { terms, proof: trial.clone() }.to_bytes();
    let mut read = EvmAccountLeg::from_bytes(&wire).unwrap();
    let claim = Claim::Leg {
        tx: short(&st.tx), key: short(&st.key), nonce: st.nonce, slot: st.slot, moves: Moves::lamports(100),
        vk: short(&vk_step), commitment: short(&st.after), before: short(&st.before),
    };
    let discharge = |leg: &EvmAccountLeg| {
        let proof = evidence::Proof::EvmAccount(Box::new(leg.clone()));
        stripped_in_draft(&world, &step_chain, std::slice::from_ref(&claim), &[proof], Some(&memo))
    };
    assert!(discharge(&read).unwrap().is_empty());
    assert_eq!(run(&read.proof, &st), Ok(ran));
    read.proof.signatures.clear();
    assert!(discharge(&read).is_err());
    assert_eq!(run(&trial, &LegStatement { before: [0; 50], ..st.clone() }), Err(Refused::Before));
    assert_eq!(memo.checks.get(), 1);

    // The admitted Arc, all public words, profile and proof distinguish checks.
    let mut changed = zk.clone();
    changed.pub_io[0] ^= 1;
    assert_eq!(changed.verify_run_in(&terms, &world.evm_circuits, Some(&memo)), Err(Refused::Proof));
    changed = zk.clone();
    changed.profile = BinZkProfile::Standard128;
    assert_eq!(changed.verify_run_in(&terms, &world.evm_circuits, Some(&memo)), Err(Refused::Proof));
    let other = BatchZkProof::prove(
        &world.evm_circuits[&zk.circuit_digest], pub_io, &witness, zk.posted.clone(), zk.seq, E80, [0x43; 32],
    ).unwrap();
    assert_ne!(other.proof, zk.proof);
    other.verify_run_in(&terms, &world.evm_circuits, Some(&memo)).unwrap();
    let replaced = BTreeMap::from([(zk.circuit_digest, Arc::new(minimal_weth9_pub17_slbc()))]);
    other.verify_run_in(&terms, &replaced, Some(&memo)).unwrap();
    assert_eq!(memo.checks.get(), 5);

    // Refusal 1: a code that nothing is proved of, or a proved one that is another token's.
    for spoofed in [
        Terms { code: [0xAB; 32], ..terms },
        Terms { balances: word(9), ..terms },
        Terms { holds: true, ..terms },
        Terms { venue: Some([0x33; 50]), ..terms },
        Terms { circuit: terms.circuit, ..Terms::usdc_on_base(RESERVE, NATIVE, ADMIN) },
    ] {
        assert!(!spoofed.is_verified_weth9());
        assert_eq!(zk.verify_run(&spoofed, &world.evm_circuits), Err(Refused::Token));
    }

    // A circuit admitted for a different account cannot authorize this account.
    for circuit in [None, Some([0x41; 50])] {
        let other = Terms { circuit, ..terms };
        assert_ne!(other.vk(), terms.vk());
        assert_eq!(zk.verify_run(&other, &world.evm_circuits), Err(Refused::Proof));
    }
    // Refusal 2: Un-admitted circuit is rejected.
    assert_eq!(zk.verify_run(&terms, &BTreeMap::new()), Err(Refused::Proof));

    // Refusal 3: Tampered public word (state root) fails cryptographic verification.
    let mut bad_root = zk.clone();
    bad_root.pub_io[0] ^= 1;
    assert_eq!(bad_root.verify_run(&terms, &world.evm_circuits), Err(Refused::Proof));

    // Refusal 4: Tampered token address in pub_io rejected with Refused::Token.
    let mut bad_tok = zk.clone();
    bad_tok.pub_io[8] ^= 1;
    assert_eq!(bad_tok.verify_run(&terms, &world.evm_circuits), Err(Refused::Token));

    // Refusal 5: Tampered posted transfer table rejected with Refused::Batch.
    let mut bad_posted = zk.clone();
    *bad_posted.posted.last_mut().unwrap() ^= 1;
    assert_eq!(bad_posted.verify_run(&terms, &world.evm_circuits), Err(Refused::Batch));

    // Refusal 6: Missing or wrong Ethereum signature rejected through Verifier.
    let unsigned = EvmAccountLeg { terms, proof: EvmProof::from_zk(zk, vec![], vec![]) };
    assert!(!ver_kernel.leg(&vk_desc.digest(), &st_kernel, &evidence::Proof::EvmAccount(Box::new(unsigned))));

    // If the real Lean-emitted `weth9_batch24` artifact is emitted on disk, prove and verify it too.
    let base = format!("{}/../../../dreggference/crates/dreggference-sdk/artifacts/evm/weth9_batch24", env!("CARGO_MANIFEST_DIR"));
    if let Ok(slcl) = std::fs::read(format!("{base}.slcl")) {
        let le_words = |b: &[u8]| b.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect::<Vec<u64>>();
        let real_circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("weth9_batch24 SLCL loads");
        let real_pub: [u64; 17] = le_words(&std::fs::read(format!("{base}.pub")).unwrap()).try_into().unwrap();
        let real_wit = le_words(&std::fs::read(format!("{base}.wit")).unwrap());
        let real_posted = le_words(&std::fs::read(format!("{base}.posted")).unwrap());
        let weth_token: Address = unhex("C02aaA39b223FE8D0A0e5C4F27eAD9083C756Cc2").try_into().unwrap();
        let real_terms = Terms { circuit: Some(*real_circuit.digest50()), ..Terms::weth9(1, weth_token, RESERVE, NATIVE, 1) };
        let real_zk = BatchZkProof::prove(&real_circuit, real_pub, &real_wit, real_posted, 0, E80, [0x77; 32]).expect("prove weth9_batch24");
        let mut real_world = World::default();
        real_world.add_evm_circuit(real_circuit);
        let (_, ran, xfers) = real_zk.verify_run(&real_terms, &real_world.evm_circuits).expect("verify real weth9_batch24");
        assert_eq!(xfers.len() as u64, real_pub[16]);
        assert_eq!(ran.root, words_to_word_le(&real_pub[4..8]));
        assert_eq!(real_zk.verify_run(&Terms { code: [0x11; 32], ..real_terms }, &real_world.evm_circuits), Err(Refused::Token));
    }
}

/// A transfer on a chain's own state: what `eth_getProof` gave at a block (`dreggference/fixtures/evm`), and the circuit that Lean made of it.
struct Captured {
    sender: Address,
    recipient: Address,
    /// The word of a slot, as the capture has it.
    words: BTreeMap<Word, Word>,
    step: Step,
    circuit: LoadedSlabCircuit,
    public: [u64; 17],
    witness: Vec<u64>,
    posted: Vec<u64>,
}

impl Captured {
    fn read(file: &str, name: &str, amounts: &[u128]) -> Self {
        let strings: Vec<&str> = file.split('"').skip(1).step_by(2).collect();
        let after = |k: &str| strings[strings.iter().position(|s| *s == k).unwrap() + 1];
        let address = |k: &str| -> Address { unhex(after(k)).try_into().unwrap() };
        let wide = |s: &str| -> Word { std::array::from_fn(|i| [vec![0; 32 - unhex(s).len()], unhex(s)].concat()[i]) };
        let words = strings.windows(4).filter(|w| w[0] == "key" && w[2] == "value").map(|w| (wide(w[1]), wide(w[3]))).collect();
        // Whatever is long enough for a node, for a node is found by its hash. A leaf with a word of one byte may have 32 bytes.
        let nodes = strings.iter().filter(|s| s.starts_with("0x") && s.len() >= 66).map(|s| unhex(s)).collect();
        let (sender, recipient) = (address("sender"), address("recipient"));
        let step = Step { root: hash(after("stateRoot")), seq: 0, nodes, transfers: amounts.iter().map(|n| pay(sender, recipient, *n)).collect() };
        let emitted = |ext: &str| {
            let path = format!("{}/../../../dreggference/crates/dreggference-sdk/artifacts/evm/{name}.{ext}", env!("CARGO_MANIFEST_DIR"));
            std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all dregg/usdc-base dregg/equity-robinhood)"))
        };
        let le = |ext: &str| emitted(ext).chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect::<Vec<u64>>();
        Captured {
            sender,
            recipient,
            words,
            step,
            circuit: LoadedSlabCircuit::from_slcl_bytes(&emitted("slcl")).unwrap(),
            public: le("pub").try_into().unwrap(),
            witness: le("wit"),
            posted: le("posted"),
        }
    }
}

/// USDC on Base and a stock token on Robinhood Chain move from the state their chains have, by a proof of the circuit that Lean made of the token's deployed
/// bytes or by the nodes themselves, and either is a leg of a step ledger.
#[test]
fn tokens_move_from_the_states_of_base_and_robinhood_chain() {
    use super::super::evidence::{self, Form, StepChain, Stripped, Verifier, VkDesc, World};
    use super::super::step::{short, wide};

    let usdc = Captured::read(include_str!("../../../../../dreggference/fixtures/evm/base-usdc-transfer.json"), "usdc_base", &[1_000_000, 250_000]);
    let stock = Captured::read(include_str!("../../../../../dreggference/fixtures/evm/robinhood-tsla-transfer.json"), "equity_robinhood", &[600_000_000_000_000_000]);
    // The root is of the header that Base's settlement contract on Ethereum had confirmed (`l2_rollup_finality_tests`).
    let header = include_str!("../../../panzk-zkvm/tests/data/rollup_anchors.txt").lines().find(|l| l.starts_with("base_header ")).unwrap();
    assert!(header.contains(&usdc.step.root.iter().map(|b| format!("{b:02x}")).collect::<String>()));

    let (policy, credential, open) = a_door();
    let (key, tx) = (wide(&[2, 0, 0, 0]), wide(&[9, 0, 0, 0]));
    let mut world = World::default();
    let venue = world.add_door(open);
    let admin = usdc.words.iter().find(|(k, _)| k[..4] == [0x10, 0xd6, 0xa5, 0x4a]).unwrap().1[12..].try_into().unwrap();
    let mut cases = [
        (Terms::usdc_on_base(usdc.sender, 7, admin), usdc, 1_250_000),
        (Terms::equity(hex_address("322f0929c4625ed5bad873c95208d54e1c003b2d"), stock.sender, 8, 1_000_000_000_000, venue), stock, 600_000),
    ];
    for (terms, c, _) in &mut cases {
        terms.circuit = Some(world.add_evm_circuit(c.circuit.clone()));
    }
    let chain = StepChain { id: [2; 50], solana: None, floors: None, profile: E80 };
    for (i, (terms, c, moved)) in cases.iter().enumerate() {
        // The verifier's own run of the transfers comes to what the circuit says.
        let ran = c.step.run(terms).unwrap();
        assert_eq!(ran.moved, *moved);
        assert_eq!(c.step.public_words(terms, &ran), c.public);
        assert_eq!(posted(&c.step.transfers).unwrap(), c.posted);

        let named = |root: &Word, seq| wide(&short(&terms.commit(root, seq)));
        let st = LegStatement { tx, key, nonce: 0, slot: SLOT, before: named(&c.step.root, 0), after: named(&ran.root, 1), deltas: vec![] };
        // As a step ledger says it: the lamports first, which are none.
        let st = LegStatement { deltas: vec![Delta { asset: NATIVE, delta: 0 }, Delta { asset: terms.asset, delta: *moved }], ..st };
        let admissions: Vec<_> = terms.venue.iter().map(|_| {
            let p = present(&policy, &credential, &terms.scope(&key), &receiver(&c.recipient, &tx), None, [6; 32]).unwrap();
            (c.recipient, Admission { presentation: Presentation::UniformBlind(p), innocence: None })
        }).collect();
        let zk = BatchZkProof::prove(&c.circuit, c.public, &c.witness, c.posted.clone(), 0, E80, [0x42; 32]).unwrap();
        let vk = wide(&short(&VkDesc::EvmAccount(Box::new(*terms)).digest()));
        let takes = |world: &World, st: &LegStatement, proof: EvmProof| {
            let leg = EvmAccountLeg::from_bytes(&EvmAccountLeg { terms: *terms, proof }.to_bytes()).unwrap();
            Verifier::of(world, Form::Step(&chain), Stripped::Refuse).leg(&vk, st, &evidence::Proof::EvmAccount(Box::new(leg)))
        };
        let proved = EvmProof::from_zk(zk.clone(), vec![], admissions.clone());
        assert!(takes(&world, &st, proved.clone()));
        assert!(takes(&world, &st, EvmProof::from_step(c.step.clone(), vec![], admissions)));

        // Another amount for the port, another state after, and a circuit that is another account's.
        for deltas in [
            vec![Delta { asset: NATIVE, delta: 0 }, Delta { asset: terms.asset, delta: moved + 1 }],
            vec![Delta { asset: NATIVE, delta: 1 }, Delta { asset: terms.asset, delta: *moved }],
            vec![Delta { asset: NATIVE, delta: *moved }],
            vec![Delta { asset: NATIVE, delta: 0 }],
        ] {
            assert!(!takes(&world, &LegStatement { deltas, ..st.clone() }, proved.clone()));
        }
        assert!(!takes(&world, &LegStatement { after: named(&c.step.root, 1), ..st.clone() }, proved.clone()));
        assert_eq!(zk.verify_run(&Terms { circuit: cases[1 - i].0.circuit, ..*terms }, &world.evm_circuits), Err(Refused::Proof));
        // The code of another token, though the account's circuit is the same.
        assert_eq!(zk.verify_run(&Terms { circuit: terms.circuit, ..cases[1 - i].0 }, &world.evm_circuits), Err(Refused::Token));
        // A sender that is not the reserve has to sign.
        let other = Terms { reserve: RESERVE, ..*terms };
        assert_eq!(EvmProof::from_zk(zk, vec![], vec![]).check_in_draft(&other, &LegStatement {
            before: other.commit(&c.step.root, 0), after: other.commit(&ran.root, 1), deltas: vec![Delta { asset: other.asset, delta: 0 }], ..st.clone()
        }, None, &world.evm_circuits, &|d| *d, None), Err(Refused::Signature));
        if terms.venue.is_some() {
            // No credential, and no door at which one could be shown.
            assert!(!takes(&world, &st, EvmProof { admissions: vec![], ..proved.clone() }));
            assert!(!takes(&World { evm_circuits: world.evm_circuits.clone(), ..World::default() }, &st, proved));
        }
    }
}

fn hex_address(s: &str) -> Address {
    unhex(s).try_into().unwrap()
}
