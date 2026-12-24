// SPDX-License-Identifier: AGPL-3.0-or-later
//! The conservation section of a receipt (`solana_slot::partial_zk`) and account proofs
//! (`solana_slot::account_proof`) against their receivers.
//!
//! [`sections_and_account_proofs_are_received_and_refused_for_their_reasons`] runs on the emitted
//! bank step descriptor: a table committed for the test holds the images of accounts it makes up, so
//! the circuit, the layout and the openings are the bank step's, and no bank proof covers those
//! images. Each refusal is matched on its reason. Which changes to a step break a row of the circuit is
//! `partial_zk`'s own test.
//!
//! [`markets_come_to_what_solana_and_their_ledger_say`]: two markets of a step ledger, one on a Solana account over a window of slots, opened in such tables, and one on another account of
//! the ledger, read under the ledger's own roots. Nobody signs a number.
//!
//! The ignored tests read captured mainnet slots: the costs of one slot's section and account proof
//! (`mainnet_section_costs`), and whole receipts of consecutive slots received in a chain
//! (`mainnet_chain_carries_sections`).

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Instant;

use dsig_binfield::pcs_plan::Destination;
use dsig_field::rng::XofRng;
use dsig_slab::layout::Layout;
use dsig_slab::slab::SlabProver;
use dsig_slab::slab_circuit::{
    CommittedSlabTable, LoadedSlabCircuit, prove_slab_circuit_transparent_with_table,
    verify_slab_circuit_transparent_words_claim,
};
use dsig_slab::wiring::Wiring;
use panzk_zkvm::solana_slot::account_proof::{
    AccountInfoProof, AccountInfoSnapshot, BankOpenStructure, BankTable, LightClientSlotAnchor, SilenceProof,
    blake3_root_pack13, prove_bank_words, verify_bank_words,
};
use panzk_zkvm::solana_slot::partial_zk::*;
use panzk_zkvm::solana_slot::{BankRecords, CONTEXT, ChangeRecords, Everyday80, Level, placed};

const SLOT: u64 = 482_658_250;
const OWNER: Key = [0x11; 32];
const BYSTANDER: Key = [0x22; 32];
const MINT: Key = [0x33; 32];
const PAYEE: Key = [0x99; 32];
const TABLE: Key = [0xCD; 32];

fn account(key: Key, lamports: u64, owner: Key, data: Vec<u8>) -> AccountInfoSnapshot {
    AccountInfoSnapshot { pubkey: key, lamports, owner, executable: false, data }
}

/// A token account: `delegate` its tag, address and allowance; `withheld` a Token-2022 account's
/// `TransferFeeAmount` extension (`None`: an SPL Token account).
fn token(key: u8, owner: Key, balance: u64, delegate: (u32, Key, u64), withheld: Option<u64>) -> AccountInfoSnapshot {
    let mut d = vec![0u8; 165];
    d[0..32].copy_from_slice(&MINT);
    d[32..64].copy_from_slice(&owner);
    d[64..72].copy_from_slice(&balance.to_le_bytes());
    d[72..76].copy_from_slice(&delegate.0.to_le_bytes());
    d[76..108].copy_from_slice(&delegate.1);
    d[108] = 1;
    d[121..129].copy_from_slice(&delegate.2.to_le_bytes());
    if let Some(w) = withheld {
        d.extend_from_slice(&[2, 2, 0, 8, 0]);
        d.extend_from_slice(&w.to_le_bytes());
    }
    account([key; 32], 2_100_000, if withheld.is_some() { TOKEN_2022_PROGRAM_ID } else { SPL_TOKEN_PROGRAM_ID }, d)
}

const NONE: (u32, Key, u64) = (0, [0; 32], 0);

/// A Token-2022 mint of 6 decimals whose fee is `bps`, at most `max`.
fn fee_mint(bps: u16, max: u64) -> AccountInfoSnapshot {
    let mut d = vec![0u8; 166];
    (d[44], d[45], d[165]) = (6, 1, 1);
    d.extend_from_slice(&[1, 0, 108, 0]);
    d.extend_from_slice(&[0; 72]);
    for _ in 0..2 {
        d.extend_from_slice(&0u64.to_le_bytes());
        d.extend_from_slice(&max.to_le_bytes());
        d.extend_from_slice(&bps.to_le_bytes());
    }
    account(MINT, 1, TOKEN_2022_PROGRAM_ID, d)
}

fn lookup_table_of(keys: &[Key]) -> AccountInfoSnapshot {
    let mut d = vec![0u8; 56];
    d[0] = 1;
    keys.iter().for_each(|k| d.extend_from_slice(k));
    account(TABLE, 1, LOOKUP_TABLE_PROGRAM_ID, d)
}

/// An instruction: its program, its accounts (each an index among the message's), its data.
type Ix = (u8, Vec<u8>, Vec<u8>);

/// A v0 message of `signers` signers over `keys`, whose next account index is entry 1 of [`TABLE`].
fn message(signers: u8, keys: &[Key], instructions: &[Ix]) -> Vec<u8> {
    let mut m = vec![0x80, signers, 0, 1, keys.len() as u8];
    keys.iter().for_each(|k| m.extend_from_slice(k));
    m.extend_from_slice(&[0xAB; 32]);
    m.push(instructions.len() as u8);
    for (program, accounts, data) in instructions {
        m.extend_from_slice(&[*program, accounts.len() as u8]);
        m.extend_from_slice(accounts);
        m.push(data.len() as u8);
        m.extend_from_slice(data);
    }
    m.push(1);
    m.extend_from_slice(&TABLE);
    m.extend_from_slice(&[1, 1, 0]);
    m
}

/// The signatures of `messages`, each with its signers, as a statement returns them.
fn signed(messages: &[(&[Key], Vec<u8>)]) -> Vec<SignedItem> {
    messages.iter().flat_map(|(signers, m)| signers.iter().map(move |k| (*k, [0xAA; 64], m.clone()))).collect()
}

/// `base`'s words with the images `accounts` (address, before, after) in the records of changes of the
/// same sides, committed again; and the accounts as a section opens them.
fn commit_images(
    base: &CommittedSlabTable,
    changes: &[ChangeRecords],
    accounts: &[AccountChange],
    rng: &mut XofRng,
) -> (CommittedSlabTable, Vec<OpenedAccount>) {
    let off = base.words_word_offset;
    let mut words = base.table.words().to_vec();
    let mut taken = vec![false; changes.len()];
    let mut opened = Vec::new();
    for (key, pre, post) in accounts {
        let change = (0..changes.len())
            .find(|&i| !taken[i] && (changes[i].old.is_some(), changes[i].new.is_some()) == (pre.is_some(), post.is_some()))
            .expect("the emitted bank step has a change of these sides");
        taken[change] = true;
        let mut head = |at: usize| key.iter().enumerate().for_each(|(i, &b)| words[off + at + i] = b as u64);
        [changes[change].old, changes[change].new].into_iter().flatten().for_each(&mut head);
        if let (Some(at), Some(pre)) = (changes[change].old, pre) {
            words[off + at + 33..off + at + 46].copy_from_slice(&blake3_root_pack13(&pre.simd0215_image()));
        }
        if let (Some(at), Some(post)) = (changes[change].new, post) {
            words[off + at..off + at + 46].copy_from_slice(&post.expected_after_header_words());
        }
        opened.push(OpenedAccount { change, pre: pre.clone(), post: post.clone() });
    }
    let params = base.table.params().clone();
    let layout = Layout::new(&[("committed", params.bit_vars)]).unwrap();
    let mut t = dsig_binfield::BinTranscript::new(b"test-bank-table");
    let mut p = SlabProver::commit_with_params(layout, words, params, b"stmt", &mut t).unwrap();
    // Any run leaves a claim on the whole table at a drawn point, as the word receiver's does on
    // the word segment.
    let mut one = Wiring::default();
    one.fix_word(0, p.words()[0], 64);
    p.run(&one, rng, &mut t).unwrap();
    let words_claim = p.collected_claims()[0].clone();
    let (_, table) = p.open_direct_retaining_table(&mut t).unwrap();
    (CommittedSlabTable { table, words_word_offset: off, words_claim }, opened)
}

fn view<'a>(items: &'a [SignedItem], changes: &[ChangeRecords], circuit: &'a LoadedSlabCircuit, bank: &BankTable) -> BlockView<'a> {
    BlockView { items, changes: changes.to_vec(), circuit, bank: bank.clone() }
}

#[track_caller]
fn refused<T: std::fmt::Debug>(r: Result<T, String>, reason: &str) {
    let e = r.expect_err(reason);
    assert!(e.contains(reason), "refused for another reason: {e:?} does not say {reason:?}");
}

/// The emitted bank step proved on its own witness: its circuit, the records of its changes with the last one taken for a removal, and its table.
fn bank_step(rng: &mut XofRng) -> (LoadedSlabCircuit, Vec<ChangeRecords>, CommittedSlabTable) {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("descriptors");
    let read = |f: &str| std::fs::read(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e} (scripts/emit-all solift/consensus-bank-step)"));
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&read("solana_bank_step_open.slcl")).unwrap();
    let (_, values, _) = placed(&read("solana_bank_step_open.vec"));
    let witness = circuit.run(&read("solana_bank_step_open.slrn"), &values).unwrap();
    let pub_io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let changes = BankRecords::changes(&read("solana_bank_step_open.shape")).unwrap();
    let (_, table) = prove_slab_circuit_transparent_with_table(&circuit, &pub_io, &witness, CONTEXT, Everyday80::BANK, Destination::Offchain, rng).unwrap();
    (circuit, changes, table)
}

#[test]
fn markets_come_to_what_solana_and_their_ledger_say() {
    use ed25519_dalek::{Signer as _, SigningKey};
    use dreggference_wire::pool5::pool5_pk_prf;
    use dsig_binfield::BinZkProfile;
    use dsig_realcrypto::mlkem_diversified::Wallet;
    use dsig_solana_wire::ledger_run::{Crossing, compress};
    use panzk_zkvm::solana_squared::evidence::{Proof, StepChain, VkDesc, World};
    use panzk_zkvm::solana_squared::market_evidence::{Seen, Settled, Shown, Slots, show_ledger};
    use panzk_zkvm::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
    use panzk_zkvm::solana_squared::partition_market::{Basis, Holding, Market, MarketKey, Move, Outcome, To, redeem_together, split_salt};
    use panzk_zkvm::solana_squared::portfolio;
    use panzk_zkvm::solana_squared::shielded_amm::Opening;
    use panzk_zkvm::solana_squared::shielded_note::receive;
    use panzk_zkvm::solana_squared::step::claims::{ClaimBundle, discharge, key_of, vk_of};
    use panzk_zkvm::solana_squared::step::{Auth, Batch, Ledger, Moves, Root, StepLeg, Transaction, short, wide};
    use panzk_zkvm::solana_squared::{Account, NATIVE, VkAccount, solana_key};

    const P: BinZkProfile = BinZkProfile::Everyday80;
    const CLUSTER: Key = [0xC1; 32];
    const VENUE: Key = [0x77; 32];
    let mut rng = XofRng::from_seed([0x43; 32]);

    // --- Solana: a venue's account has a price at byte 8 of its data. Slot 0 writes 700, slot 1 others alone, slot 2 writes 1,000.
    let (circuit, changes, base) = bank_step(&mut rng);
    let at = BankOpenStructure::from_circuit(&circuit).unwrap();
    let venue = |price: u64| account(VENUE, 5_000_000, OWNER, [&[1; 8][..], &price.to_le_bytes(), &[2; 40]].concat());
    let other = |n: u8| (([n; 32], None, Some(account([n; 32], 1_000 + u64::from(n), OWNER, vec![]))) as AccountChange);
    let writes = |price| -> AccountChange { (VENUE, Some(venue(1)), Some(venue(price))) };
    let mut slot = |i: u64, images: &[AccountChange], rng: &mut XofRng| {
        let (table, opened) = commit_images(&base, &changes, images, rng);
        let anchor = LightClientSlotAnchor::from_verified_slot(SLOT + i, [i as u8; 32], BankTable::of_committed(&table), Everyday80::BANK, &circuit).unwrap();
        let record = |k: usize| (changes[opened[k].change].new.unwrap() - at.after_base) / 64;
        (table, anchor, record(0))
    };
    let (t0, a0, r0) = slot(0, &[writes(700), other(1)], &mut rng);
    let (t1, a1, _) = slot(1, &[other(2)], &mut rng);
    let (t2, a2, r2) = slot(2, &[writes(1_000)], &mut rng);
    let wrote = |i: u64, table: &CommittedSlabTable, record, price, rng: &mut XofRng| Box::new(AccountInfoProof::prove(SLOT + i, &at, table, record, venue(price), rng).unwrap());
    let started = Instant::now();
    let silence = SilenceProof::prove(SLOT + 1, &at, &t1, VENUE, &mut rng).unwrap();
    let (made, started) = (started.elapsed(), Instant::now());
    silence.verify(&a1).unwrap();
    println!("silence of a slot of {} records: proved in {made:?}, checked in {:?}, {} bytes", at.after_count, started.elapsed(), silence.to_bytes().len());
    assert_eq!(SilenceProof::from_bytes(&silence.to_bytes()).unwrap(), silence);
    // No silence of a slot that wrote the account: neither its prover makes it, nor does one that leaves the address out or puts another there.
    refused(SilenceProof::prove(SLOT, &at, &t0, VENUE, &mut rng), "the slot changed the account");
    let quiet = SilenceProof::prove(SLOT, &at, &t0, [0x78; 32], &mut rng).unwrap();
    quiet.verify(&a0).unwrap();
    refused(SilenceProof { address: VENUE, ..quiet.clone() }.verify(&a0), "the slot changed the account");
    let mut hidden = SilenceProof { address: VENUE, ..quiet.clone() };
    hidden.changed[r0] = [0x79; 32];
    refused(hidden.verify(&a0), "wiring verify");
    hidden.changed.remove(r0);
    refused(hidden.verify(&a0), "a part of its records");

    let mut slots = Slots::default();
    // With a slot left out nothing would be known of the time between.
    slots.push(a0.clone()).unwrap();
    assert!(slots.push(a2.clone()).is_err());
    [a1, a2].into_iter().for_each(|a| slots.push(a).unwrap());
    let solana = Feed::Solana { chain: CLUSTER, address: VENUE, offset: 8 };
    let shown = vec![
        Shown::Solana { feed: solana.clone(), wrote: wrote(0, &t0, r0, 700, &mut rng), silent: vec![silence.clone()] },
        Shown::Solana { feed: solana.clone(), wrote: wrote(2, &t2, r2, 1_000, &mut rng), silent: vec![] },
    ];
    let price = Read::Whole(Bits { lo: 0, n: 64 });
    let mean = Path { feed: solana.clone(), read: price, window: Window { start: SLOT, every: 1, count: 3 }, stat: Stat::Mean };

    // --- The ledger: a payer, a venue whose key's holder moves its price, and the two markets.
    let of = StepChain { id: solana_key(&[0xc0; 32]), profile: P, solana: None, floors: None };
    let inst = of.instance();
    let mut world = World::default();
    world.add_step(of);
    world.seen = Seen { solana: [(CLUSTER, slots)].into(), ledgers: [(inst, Settled::default())].into(), ..Seen::default() };
    let (payer, holder) = (SigningKey::from_bytes(&[1; 32]), SigningKey::from_bytes(&[2; 32]));
    let desc = |k: &SigningKey| VkDesc::Signer(k.verifying_key().to_bytes());
    let [pays, sells, first, second] = [0x11u8, 0x22, 0x33, 0x44].map(|b| key_of(&[b; 32]));
    // The venue's state is a block beside another: the price is a word of the right one.
    let state = |price: u64| [[7; 4], [0, price, 0, 0]];
    let commits = |price: u64| compress(&state(price)[0], &state(price)[1]);
    let own = Feed::Ledger { inst: Feed::HERE, key: sells, block: 4, way: vec![true] };
    let least = Path { feed: own.clone(), read: Read::Whole(Bits::word(1)), window: Window { start: 1, every: 1, count: 3 }, stat: Stat::Least };
    let key = |rule| MarketKey { basis: Basis::Ranges { cuts: vec![800, 900] }, q: 100, rule, opens: 1, deadline: 1_000, epoch_slots: 1_000, hall: None };
    let mut markets = [Market::new(key(Rule::Path(mean)), &inst, &first, 0), Market::new(key(Rule::Path(least)), &inst, &second, 0)];
    let ends = [first, second];
    let market_desc = |m: &Market| VkDesc::Partition(Box::new(m.key.clone()));
    let new = |d: &VkDesc, commitment: Root| Account::Vk(VkAccount { vk: wide(&vk_of(d)), floor: None, commitment: wide(&commitment), port: vec![(NATIVE, 0)], nonce: 0 });
    let commitment = |m: &Market| short(&m.state.commitment());
    let accounts = vec![
        (pays, new(&desc(&payer), [1; 4])),
        (sells, new(&desc(&holder), commits(850))),
        (first, new(&market_desc(&markets[0]), commitment(&markets[0]))),
        (second, new(&market_desc(&markets[1]), commitment(&markets[1]))),
    ];
    let mut ledger = Ledger::genesis(accounts, &[]).unwrap();
    let claimed = |key, commitment, lamports| StepLeg { key, commitment, moves: Moves::lamports(lamports), auth: Auth::Claimed };
    let mut evidence = vec![];
    // One batch with one transaction, each of whose claims its receiver checks; then the receiver has the ledger's next root.
    let mut run = |world: &mut World, ledger: &mut Ledger, deposit: u64, t: Transaction, proofs: &dyn Fn(&Batch, &Root) -> Vec<Proof>| -> Result<(), String> {
        let mut b = Batch::new(inst, ledger);
        b.tick();
        if deposit != 0 {
            b.deposit(pays, deposit).unwrap();
        }
        let proofs = proofs(&b, &t.digest());
        b.transaction(&t).map_err(|e| format!("{e:?}"))?;
        discharge(world, &of, b.claims(), &ClaimBundle { proofs, pq: None })?;
        *ledger = b.ledger().clone();
        world.seen.ledgers.get_mut(&inst).unwrap().push(ledger.slot, ledger.root())?;
        Ok(())
    };
    let sign = |k: &SigningKey, b: &Batch, tx: &Root, g: &StepLeg| Proof::Signed { desc: desc(k), signature: k.sign(&wide(&b.leg_digest(tx, &g.key, &g.commitment, &g.moves).unwrap())).to_bytes() };

    // Slot 1: four sets of each market, in one transaction that the payer signs once.
    let sk = [40; 32];
    let wallet = Wallet::from_seed(&[1; 32], &pool5_pk_prf(&sk));
    let mine = || wallet.address(&wallet.index(&[3; 8]));
    let splits = [0, 1].map(|i| markets[i].splitting(4, |_| mine(), &[i as u8 + 1; 32]).unwrap());
    let each: Vec<Root> = splits.iter().map(|s| split_salt(&s.records, 9)).collect();
    let opening = Opening { exits: vec![], keys: vec![pays, first, second] };
    let mut legs = vec![claimed(pays, [2; 4], -800)];
    let mut shows = vec![];
    for (i, s) in splits.iter().enumerate() {
        let proof = Box::new(s.prove(P, [i as u8 + 9; 32]).unwrap());
        let made = markets[i].leg(Move::Split { sets: 4, notes: s.records.clone(), proof, nonce: 9, opening: opening.clone(), with: each.clone() }, 1).unwrap();
        legs.push(claimed(ends[i], commitment(&made.after), made.moved));
        shows.push(Proof::Partition(Box::new(made.leg)));
        markets[i] = made.after;
    }
    let pay = legs[0].clone();
    let t = Transaction { salt: portfolio::salt(&each), legs, ..Transaction::default() };
    run(&mut world, &mut ledger, 800, t, &|b, tx| [vec![sign(&payer, b, tx, &pay)], shows.clone()].concat()).unwrap();
    let see = |ledger: &Ledger, price| show_ledger(&own, ledger.slot, ledger, &|x| (*x == commits(price)).then(|| state(price))).unwrap();
    evidence.push(see(&ledger, 850));

    // Slots 2 to 4: the venue's price moves to 820, 870 and 10. The last is after the window.
    for price in [820, 870, 10] {
        let leg = claimed(sells, commits(price), 0);
        let t = Transaction { salt: [price; 4], legs: vec![leg.clone()], ..Transaction::default() };
        run(&mut world, &mut ledger, 0, t, &|b, tx| vec![sign(&holder, b, tx, &leg)]).unwrap();
        evidence.push(see(&ledger, price));
    }

    // Slot 5: anybody resolves both. The mean of 700, 700 and 1,000 is 800, in the middle cell; the least of 850, 820 and 870 is 820, there too.
    let resolves = |markets: &[Market; 2], i: usize, action: Move, ledger: &Ledger| {
        let made = markets[i].leg(action, ledger.slot + 1).unwrap();
        (Transaction { salt: [i as u64 + 50; 4], legs: vec![claimed(ends[i], commitment(&made.after), 0)], ..Transaction::default() }, made)
    };
    for (i, (shown, number)) in [(shown.clone(), 800), (evidence[..3].to_vec(), 820)].into_iter().enumerate() {
        let action = markets[i].resolve(shown, &inst, &world.seen).unwrap();
        assert!(matches!(action, Move::Resolve { number: n, .. } if n == number));
        // Another number, by the same states: the ledger's receiver refuses the batch.
        let Move::Resolve { evidence, .. } = action.clone() else { unreachable!() };
        let (t, made) = resolves(&markets, i, Move::Resolve { number: number + 100, evidence }, &ledger);
        refused(run(&mut world, &mut ledger.clone(), 0, t, &|_, _| vec![Proof::Partition(Box::new(made.leg.clone()))]), "another number");
        let (t, made) = resolves(&markets, i, action, &ledger);
        run(&mut world, &mut ledger, 0, t, &|_, _| vec![Proof::Partition(Box::new(made.leg.clone()))]).unwrap();
        markets[i] = made.after;
        assert_eq!(markets[i].state.outcome, Some(Outcome::Valid(number)));
    }
    // A slot that nobody showed to be silent, and an account that is not the venue's.
    let bare = vec![Shown::Solana { feed: solana.clone(), wrote: wrote(0, &t0, r0, 700, &mut rng), silent: vec![] }, shown[1].clone()];
    let fresh = Market::new(markets[0].key.clone(), &inst, &first, 0);
    assert!(fresh.resolve(bare, &inst, &world.seen).is_err());

    // The next slot: the middle leg of each is worth four sets, and one transaction pays all of it to an address above.
    let notes = splits.each_ref().map(|s| receive(&wallet, &sk, &s.records)[1].1);
    let hold: Vec<Holding> = (0..2).map(|i| Holding { market: &markets[i], at: ends[i], notes: vec![(notes[i], 1, 4)] }).collect();
    let moves = redeem_together(&hold, (To::Above([6; 4]), 0), &mine(), P, [8; 32]).unwrap();
    let Move::Redeem { payout, .. } = &moves[0].0 else { unreachable!() };
    let salt = payout.salt;
    let made: Vec<_> = moves.into_iter().zip(&markets).map(|((a, _), m)| m.leg(a, ledger.slot + 1).unwrap()).collect();
    let legs = made.iter().zip(ends).map(|(m, at)| claimed(at, commitment(&m.after), m.moved)).collect();
    let t = Transaction { salt, legs, exits: vec![Crossing::value([6; 4], 800)], ..Transaction::default() };
    run(&mut world, &mut ledger, 0, t, &|_, _| made.iter().map(|m| Proof::Partition(Box::new(m.leg.clone()))).collect()).unwrap();
    ends.iter().for_each(|k| assert_eq!(ledger.get(k).unwrap().as_vk().unwrap().port, vec![(NATIVE, 0)]));
}

#[test]
fn sections_and_account_proofs_are_received_and_refused_for_their_reasons() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("descriptors");
    let read = |f: &str| {
        std::fs::read(dir.join(f)).unwrap_or_else(|e| panic!("{f}: {e} (scripts/emit-all solift/consensus-bank-step)"))
    };
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&read("solana_bank_step_open.slcl")).unwrap();
    let (_, values, _) = placed(&read("solana_bank_step_open.vec"));
    let witness = circuit.run(&read("solana_bank_step_open.slrn"), &values).unwrap();
    let pub_io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    // The emitted fixture removes no account. The last change with both sides stands for one that does: its
    // new record is not opened by anything below.
    let mut changes = BankRecords::changes(&read("solana_bank_step_open.shape")).unwrap();
    let removes = changes.iter().rposition(|c| c.old.is_some() && c.new.is_some()).unwrap();
    changes[removes].new = None;
    let mut rng = XofRng::from_seed([0x42; 32]);
    let (target, dest) = (Everyday80::BANK, Destination::Offchain);
    let (bank_proof, bank_table) =
        prove_slab_circuit_transparent_with_table(&circuit, &pub_io, &witness, CONTEXT, target, dest, &mut rng).unwrap();
    let at = BankOpenStructure::from_circuit(&circuit).unwrap();
    println!("bank step: {} records, {} opened old sides", at.after_count, at.old_pack_bases.len());

    // The verifier of the bank proof holds the claim its prover kept, and the step's own words open
    // against the two; not against the same commitment with another value for the claim.
    let claim = verify_slab_circuit_transparent_words_claim(&circuit, &pub_io, CONTEXT, target, dest, &bank_proof).unwrap();
    let real = BankTable { commitment: bank_proof.opening.commitment.clone(), words_claim: claim };
    assert_eq!(real, BankTable::of_committed(&bank_table));
    let (params, off) = circuit.transparent_words_placement(target, dest).unwrap();
    assert_eq!(off, bank_table.words_word_offset);
    let rec = at.after_record_word(0).unwrap();
    let slice: [(usize, &[u64]); 1] = [(rec, &witness[rec..rec + 46])];
    let opening = prove_bank_words(&bank_table, &slice, b"test", &mut rng).unwrap();
    verify_bank_words(&params, off, &real, &slice, b"test", &opening).unwrap();
    let mut other_claim = real.clone();
    other_claim.words_claim.1 += dsig_binfield::BinExt::ONE;
    refused(verify_bank_words(&params, off, &other_claim, &slice, b"test", &opening), "pcs verify");
    // A prover that opens another value: no proof of it is accepted.
    let mut lie = witness[rec..rec + 46].to_vec();
    lie[33] ^= 1;
    let lie: [(usize, &[u64]); 1] = [(rec, &lie)];
    if let Ok(p) = prove_bank_words(&bank_table, &lie, b"test", &mut rng) {
        refused(verify_bank_words(&params, off, &real, &lie, b"test", &p), "wiring verify");
    }

    // One transaction with a step of every kind: a budget, a Token-2022 transfer with a fee (its
    // destination, account 2, named through the lookup table), lamports sent to an account that did not
    // exist (6), a token account closed (5). And two SPL Token accounts whose changes match, the source's
    // whole allowance spent (3 and 4): SPL Token clears the delegate's tag and leaves its address.
    let (gross, fee) = (536_489_440u64, 5_364_895u64);
    let tx_fee = 2 * 5_000 + 13; // a price of 60 millionths over a limit of 200,001, rounded up
    let sent = 890_880;
    let payer = |lamports| Some(account(OWNER, lamports, SYSTEM_PROGRAM_ID, vec![]));
    let mut images: Vec<AccountChange> = vec![
        ([1; 32], Some(token(1, OWNER, 4_892_238_600, NONE, Some(0))), Some(token(1, OWNER, 4_892_238_600 - gross, NONE, Some(0)))),
        ([2; 32], Some(token(2, PAYEE, 30_579_640_408, NONE, Some(77_586))), Some(token(2, PAYEE, 30_579_640_408 + gross - fee, NONE, Some(77_586 + fee)))),
        ([3; 32], Some(token(3, OWNER, 1_000, (1, BYSTANDER, 700), None)), Some(token(3, OWNER, 300, (0, BYSTANDER, 0), None))),
        ([4; 32], Some(token(4, PAYEE, 5, NONE, None)), Some(token(4, PAYEE, 705, NONE, None))),
        ([5; 32], Some(token(5, OWNER, 0, NONE, None)), None),
        ([6; 32], None, Some(account([6; 32], sent, SYSTEM_PROGRAM_ID, vec![]))),
        (OWNER, payer(10_000_000), payer(10_000_000 - tx_fee - sent + 2_100_000)),
    ];
    images.sort_by_key(|i| i.0);
    let (table, accounts) = commit_images(&bank_table, &changes, &images, &mut rng);
    let bank = BankTable::of_committed(&table);

    // The account proof of the credited account.
    let anchor = LightClientSlotAnchor::from_verified_slot(SLOT, [0x55; 32], bank.clone(), target, &circuit).unwrap();
    assert_eq!(LightClientSlotAnchor::from_bytes(&anchor.to_bytes()).unwrap(), anchor);
    let credited = images[1].2.clone().unwrap();
    let record = (changes[accounts[1].change].new.unwrap() - at.after_base) / 64;
    let proof = AccountInfoProof::prove(SLOT, &at, &table, record, credited.clone(), &mut rng).unwrap();
    let proof = AccountInfoProof::from_bytes(&proof.to_bytes()).unwrap();
    assert_eq!(proof.verify(&anchor).unwrap(), &credited);
    let mut lamport = proof.clone();
    lamport.account.lamports += 1;
    refused(lamport.verify(&anchor), "wiring verify");
    let mut other_record = proof.clone();
    other_record.after_index = record + 1;
    refused(other_record.verify(&anchor), "wiring verify");

    // The section. Accounts of the message: 0 and 1 sign; 10 is the lookup table's.
    let keys = [OWNER, BYSTANDER, [1; 32], [5; 32], [6; 32], MINT, TOKEN_2022_PROGRAM_ID, SPL_TOKEN_PROGRAM_ID, SYSTEM_PROGRAM_ID, COMPUTE_BUDGET_PROGRAM_ID];
    let signers = [OWNER, BYSTANDER];
    let checked = |amount: u64, decimals: u8| [&[12][..], &amount.to_le_bytes(), &[decimals]].concat();
    let system = |amount: u64| [&[2, 0, 0, 0][..], &amount.to_le_bytes()].concat();
    let instructions: Vec<Ix> = vec![
        (9, vec![], [&[2][..], &200_001u32.to_le_bytes()].concat()),
        (9, vec![], [&[3][..], &60u64.to_le_bytes()].concat()),
        (6, vec![2, 5, 10, 0], checked(gross, 6)),
        (8, vec![0, 4], system(sent)),
        (7, vec![3, 0, 0], vec![9]),
    ];
    let names_3 = message(1, &[BYSTANDER, [3; 32], [7; 32]], &[(2, vec![1], vec![9])]);
    let block = |keys: &[Key], instructions: &[Ix]| signed(&[(&signers, message(2, keys, instructions)), (&signers[1..], names_3.clone())]);
    let truth = block(&keys, &instructions);
    let held = HeldAccounts {
        slot: SLOT - 1,
        images: BTreeMap::from([(MINT, fee_mint(100, 1_000_000_000)), (TABLE, lookup_table_of(&[[8; 32], [2; 32]]))]),
    };

    // What the extractor finds is exactly these accounts and steps.
    let words = &table.table.words()[off..];
    let data = [BlockData { items: &truth, accounts: &images, changes: &changes, words }];
    let section = extract_conservation(&data, SLOT, &held).unwrap();
    let ix = |ix| Step::Instruction { sig: 0, ix };
    let steps = vec![Step::Fee { sig: 0 }, ix(0), ix(1), ix(2), ix(3), ix(4), Step::Pair { sig: 2, src: 2, dst: 3 }];
    assert_eq!(section, Section { seen: vec![], blocks: vec![BlockSection { block: 0, accounts, steps }] });

    let proved = |items: &[SignedItem], section: Section, table: &CommittedSlabTable, held: &HeldAccounts, rng: &mut XofRng| {
        PartialExecProof::prove::<Everyday80>(section, &[ProvedBlock { items, changes: &changes, table }], SLOT, held, rng)
    };
    let honest = proved(&truth, section.clone(), &table, &held, &mut rng).unwrap();
    let bytes = honest.to_bytes();
    let honest = PartialExecProof::from_bytes(&bytes).unwrap();
    let receive_as = |p: &PartialExecProof, items: &[SignedItem], held: &HeldAccounts| p.verify::<Everyday80>(&[view(items, &changes, &circuit, &bank)], SLOT, held);
    let receive = |p: &PartialExecProof| receive_as(p, &truth, &held);
    let stats = receive(&honest).unwrap();
    println!("{stats}; {} B", bytes.len());
    assert_eq!(
        stats,
        PartialVerifyStats {
            covered_accounts: 7,
            steps: 7,
            system_transfers: 1,
            token2022_transfers: 1,
            closes: 1,
            budget_instructions: 2,
            fees: 1,
            balance_pairs: 1,
            fee_withholding_transfers: 1,
            whole_transactions: 1,
            ..Default::default()
        }
    );
    let changed = |edit: &dyn Fn(&mut PartialExecProof)| {
        let mut p = honest.clone();
        edit(&mut p);
        receive(&p)
    };

    // An image, a side and a change that are not the bank step's.
    refused(changed(&|p| p.blocks[0].accounts[1].post.as_mut().unwrap().lamports += 1), "BankOpen binding refused: wiring verify");
    refused(changed(&|p| p.blocks[0].accounts[4].post = p.blocks[0].accounts[4].pre.clone()), "another side after the block");
    refused(changed(&|p| p.blocks[0].accounts[0].change = p.blocks[0].accounts[1].change), "BankOpen binding refused");
    // The steps: one left out, two in another order, one twice, one under another signature.
    refused(changed(&|p| { p.blocks[0].steps.remove(3); }), "is in no step");
    refused(changed(&|p| { p.blocks[0].steps.remove(0); }), "final state");
    refused(changed(&|p| p.blocks[0].steps.swap(3, 4)), "out of order or repeated");
    refused(changed(&|p| p.blocks[0].steps.insert(1, Step::Fee { sig: 0 })), "out of order or repeated");
    refused(changed(&|p| p.blocks[0].steps[0] = Step::Fee { sig: 1 }), "not its transaction's first signature");
    refused(changed(&|p| p.blocks[0].steps[6] = Step::Pair { sig: 0, src: 2, dst: 3 }), "does not name the pair's source");
    refused(changed(&|p| { p.blocks[0].steps.remove(1); }), "Lean circuit proof refused");

    // What the receiver holds: no mint, a mint of another rate, one of other decimals, one held from
    // another epoch, a table with another entry.
    let holding = |edit: &dyn Fn(&mut HeldAccounts)| {
        let mut h = held.clone();
        edit(&mut h);
        receive_as(&honest, &truth, &h)
    };
    refused(holding(&|h| drop(h.images.remove(&MINT))), "no image of the mint");
    refused(holding(&|h| h.slot -= 432_000), "no image of the lookup table");
    refused(holding(&|h| drop(h.images.insert(MINT, fee_mint(101, 1_000_000_000)))), "final state");
    refused(holding(&|h| drop(h.images.insert(MINT, fee_mint(100, fee - 1)))), "final state");
    refused(holding(&|h| h.images.get_mut(&MINT).unwrap().data[44] = 9), "Lean circuit proof refused");
    refused(holding(&|h| drop(h.images.insert(TABLE, lookup_table_of(&[[8; 32], [4; 32]])))), "is not the instruction's program's");

    // Another message signed: each field is read from it. The proof of the true message is not one of
    // these, and no proof of these can be made.
    let with = |i: usize, ix: Ix| {
        let mut all = instructions.clone();
        all[i] = ix;
        block(&keys, &all)
    };
    let mut one_signer = keys;
    one_signer.swap(1, 2);
    for (items, received, made) in [
        (with(2, (6, vec![2, 5, 10, 0], checked(gross, 9))), "Lean circuit proof refused", "breaks a rule"),
        (with(2, (6, vec![2, 5, 10, 0], checked(gross + 1, 6))), "final state", "final state"),
        (with(2, (6, vec![2, 5, 10, 1], checked(gross, 6))), "Lean circuit proof refused", "breaks a rule"),
        (with(2, (6, vec![2, 5, 10, 2], checked(gross, 6))), "authority is not a signer", "authority is not a signer"),
        (with(2, (7, vec![2, 5, 10, 0], checked(gross, 6))), "not the instruction's program's", "not the instruction's program's"),
        (with(2, (6, vec![2, 5, 11, 0], checked(gross, 6))), "names an account the message does not", "names an account the message does not"),
        // A System transfer of more than there is, wrapping; from an account that does not sign.
        (with(3, (8, vec![0, 4], system(u64::MAX))), "final state", "final state"),
        (with(3, (8, vec![4, 0], system(sent))), "authority is not a signer", "authority is not a signer"),
        // A token account closed by another signer.
        (with(4, (7, vec![3, 0, 1], vec![9])), "Lean circuit proof refused", "breaks a rule"),
        // The compute unit limit is part of the fee, and a price without one is not a fee known here.
        (with(0, (9, vec![], [&[2][..], &300_001u32.to_le_bytes()].concat())), "final state", "final state"),
        (with(0, (9, vec![], vec![7, 0])), "no compute unit limit", "no compute unit limit"),
    ] {
        refused(receive_as(&honest, &items, &held), received);
        refused(proved(&items, section.clone(), &table, &held, &mut rng), made);
    }

    // Images the table does hold, which no step explains: one unit less withheld; a closed account with
    // a token left; the delegation's tag left set after the allowance was spent.
    for (account, pre, post, reason) in [
        (1, None, Some(token(2, PAYEE, 30_579_640_408 + gross - fee + 1, NONE, Some(77_586 + fee - 1))), "final state"),
        (4, Some(token(5, OWNER, 1, NONE, None)), None, "breaks a rule"),
        (2, None, Some(token(3, OWNER, 300, (1, BYSTANDER, 0), None)), "final state"),
    ] {
        let mut other = images.clone();
        other[account].1 = pre.or(other[account].1.take());
        other[account].2 = post;
        let (table, accounts) = commit_images(&bank_table, &changes, &other, &mut rng);
        let mut s = section.clone();
        s.blocks[0].accounts = accounts;
        refused(proved(&truth, s, &table, &held, &mut rng), reason);
        let data = [BlockData { items: &truth, accounts: &other, changes: &changes, words: &table.table.words()[off..] }];
        assert!(extract_conservation(&data, SLOT, &held).unwrap().blocks[0].accounts.iter().all(|a| a.pre.as_ref().or(a.post.as_ref()).unwrap().pubkey != other[account].0));
    }

    // Two blocks under one proof: the second reads the mint the first one changed.
    let minted = fee_mint(100, 1_000_000_000);
    let mut before = minted.clone();
    before.lamports += 1;
    let first: Vec<AccountChange> = vec![(MINT, Some(before), Some(minted.clone()))];
    let (first_table, opened) = commit_images(&bank_table, &changes, &first, &mut rng);
    let nothing: Vec<SignedItem> = Vec::new();
    let table_only = HeldAccounts { slot: SLOT - 1, images: BTreeMap::from([(TABLE, held.images[&TABLE].clone())]) };
    let data = [
        BlockData { items: &nothing, accounts: &first, changes: &changes, words: &first_table.table.words()[off..] },
        BlockData { items: &truth, accounts: &images, changes: &changes, words },
    ];
    let two = extract_conservation(&data, SLOT, &table_only).unwrap();
    assert_eq!(two.seen, [SeenAccount { block: 0, change: opened[0].change, image: minted }]);
    let blocks = [ProvedBlock { items: &nothing, changes: &changes, table: &first_table }, ProvedBlock { items: &truth, changes: &changes, table: &table }];
    let span = PartialExecProof::prove::<Everyday80>(two, &blocks, SLOT, &table_only, &mut rng).unwrap();
    let span_bytes = span.to_bytes();
    let first_bank = BankTable::of_committed(&first_table);
    let receive_two = |p: &PartialExecProof, a: &BankTable, b: &BankTable| p.verify::<Everyday80>(&[view(&nothing, &changes, &circuit, a), view(&truth, &changes, &circuit, b)], SLOT, &table_only);
    let got = receive_two(&PartialExecProof::from_bytes(&span_bytes).unwrap(), &first_bank, &bank).unwrap();
    assert_eq!(got, PartialVerifyStats { seen_accounts: 1, ..stats });
    refused(receive_two(&span, &bank, &bank), "block 0: BankOpen binding refused");
    refused(receive_two(&span, &first_bank, &first_bank), "block 1: BankOpen binding refused");
    refused(receive(&span), "not the receipt's in order");
    let mut unseen = span.clone();
    unseen.seen.clear();
    refused(receive_two(&unseen, &first_bank, &bank), "BankOpen");

    // One bit of the commitment, then of the sections' bytes, spread over all their parts.
    let mut other = bank.clone();
    other.commitment.root[0] ^= 1;
    refused(honest.verify::<Everyday80>(&[view(&truth, &changes, &circuit, &other)], SLOT, &held), "BankOpen binding refused");
    for (bytes, two) in [(&bytes, false), (&span_bytes, true)] {
        let n = 61;
        for k in 0..n {
            let mut b = bytes.clone();
            let at = k * bytes.len() / n + 5;
            b[at] ^= 1 << (k % 8);
            let r = PartialExecProof::from_bytes(&b).and_then(|p| if two { receive_two(&p, &first_bank, &bank) } else { receive(&p) });
            assert!(r.is_err(), "byte {at} of {}", bytes.len());
        }
    }
}

/// `SOLANA_BLOCK_DIR` the slot's bank step descriptors, `SOLANA_WIRE` and `SOLANA_SBNK` its files, `SLOT`
/// its number: the section and account proof of a real slot. `PARTIAL_COST` picks one operation (`prove`,
/// `verify`, `rows`, `account-prove`, `account-verify`, `circuit-prove`, `circuit-verify`, or none) and
/// `PARTIAL_REPS` runs it that many times, for counters around the process.
#[test]
#[ignore = "reads a captured mainnet slot"]
fn mainnet_section_costs() {
    let var = |k: &str| std::env::var(k).unwrap_or_else(|_| panic!("{k} required"));
    let dir = PathBuf::from(var("SOLANA_BLOCK_DIR"));
    let read = |f: &str| std::fs::read(dir.join(f)).unwrap();
    let (wire, sbnk) = (std::fs::read(var("SOLANA_WIRE")).unwrap(), std::fs::read(var("SOLANA_SBNK")).unwrap());
    let slot: u64 = std::env::var("SLOT").map_or(SLOT, |v| v.parse().unwrap());
    let cost = std::env::var("PARTIAL_COST").unwrap_or_default();
    let reps: usize = std::env::var("PARTIAL_REPS").map_or(1, |v| v.parse().unwrap());

    let circuit = LoadedSlabCircuit::from_slcl_bytes(&read("solana_bank_step_open.slcl")).unwrap();
    let changes = BankRecords::changes(&read("solana_bank_step_open.shape")).unwrap();
    let (_, values, _) = placed(&read("solana_bank_step_open.vec"));
    let witness = circuit.run(&read("solana_bank_step_open.slrn"), &values).unwrap();
    let pub_io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let mut rng = XofRng::from_seed([0x42; 32]);
    let target = Everyday80::BANK;
    let (bank_proof, table) =
        prove_slab_circuit_transparent_with_table(&circuit, &pub_io, &witness, CONTEXT, target, Destination::Offchain, &mut rng)
            .unwrap();
    let words_claim =
        verify_slab_circuit_transparent_words_claim(&circuit, &pub_io, CONTEXT, target, Destination::Offchain, &bank_proof).unwrap();
    let bank = BankTable { commitment: bank_proof.opening.commitment.clone(), words_claim };

    let items = dsig_sidecar::ed25519::wire_signatures(&wire).unwrap();
    let accounts = parse_sbnk_v2_changes(&sbnk).unwrap();
    let held = HeldAccounts { slot: slot - 1, ..HeldAccounts::default() };
    let t = Instant::now();
    let section = extract_conservation(&[BlockData { items: &items, accounts: &accounts, changes: &changes, words: &witness }], slot, &held).unwrap();
    println!("found in {:.1} ms", t.elapsed().as_secs_f64() * 1e3);
    let block = || [ProvedBlock { items: &items, changes: &changes, table: &table }];
    let view = || [BlockView { items: &items, changes: changes.clone(), circuit: &circuit, bank: bank.clone() }];
    let proof = PartialExecProof::prove::<Everyday80>(section.clone(), &block(), slot, &held, &mut rng).unwrap();
    println!("slot {slot}: {}", proof.verify::<Everyday80>(&view(), slot, &held).unwrap());
    let zk = &proof.conservation_zk;
    let circuit_bytes = zk.word_proof.inner().to_bytes().len()
        + zk.mul_proof.inner().to_bytes().len()
        + zk.wiring_proof.inner().to_bytes().len()
        + zk.opening.to_bytes().len();
    println!(
        "section {} B: bank words {} B, circuit proof {circuit_bytes} B; bank table 2^{} bits",
        proof.to_bytes().len(),
        proof.bank_openings[0].to_bytes().len(),
        table.table.params().bit_vars,
    );

    let at = BankOpenStructure::from_circuit(&circuit).unwrap();
    let anchor = LightClientSlotAnchor::from_verified_slot(slot, [0; 32], bank.clone(), target, &circuit).unwrap();
    let first = section.blocks.iter().flat_map(|b| &b.accounts).find(|a| a.post.is_some()).unwrap();
    let record = (changes[first.change].new.unwrap() - at.after_base) / 64;
    let first = first.post.clone().unwrap();
    let account = AccountInfoProof::prove(slot, &at, &table, record, first.clone(), &mut rng).unwrap();
    account.verify(&anchor).unwrap();
    println!("account proof {} B, anchor {} B", account.to_bytes().len(), anchor.to_bytes().len());

    let ports = proof.ports(&view(), slot, &held).unwrap();
    let profile = dsig_binfield::BinZkProfile::Everyday80;
    let circuit_proof = prove_batched_conservation_zk(&ports, &[&bank.commitment], profile, &mut rng).unwrap();
    let mut ms = Vec::new();
    for _ in 0..reps {
        let t = Instant::now();
        match cost.as_str() {
            "prove" => drop(PartialExecProof::prove::<Everyday80>(section.clone(), &block(), slot, &held, &mut rng).unwrap()),
            "verify" => drop(proof.verify::<Everyday80>(&view(), slot, &held).unwrap()),
            "circuit-prove" => drop(prove_batched_conservation_zk(&ports, &[&bank.commitment], profile, &mut rng).unwrap()),
            "circuit-verify" => verify_batched_conservation_zk(&ports, &[&bank.commitment], profile, &circuit_proof).unwrap(),
            "rows" => ports.iter().for_each(|p| {
                std::hint::black_box(solve_partial_conservation_witness(p).unwrap());
            }),
            "account-prove" => drop(AccountInfoProof::prove(slot, &at, &table, record, first.clone(), &mut rng).unwrap()),
            "account-verify" => drop(account.verify(&anchor).unwrap()),
            "" => {}
            other => panic!("PARTIAL_COST={other}"),
        }
        ms.push(t.elapsed().as_secs_f64() * 1e3);
    }
    ms.sort_by(f64::total_cmp);
    if !cost.is_empty() && reps > 0 {
        println!("{cost}: {} circuit steps, {reps} runs: least {:.3} ms, median {:.3} ms", ports.len(), ms[0], ms[reps / 2]);
    }
}

/// `SOLANA_CAPTURE_ROOT` the slots' captures ([`panzk_zkvm::solana_slot::Capture`]),
/// `SOLANA_BLOCK_DIR` the parent of their bank step descriptors, `SOLANA_SBNK_DIR` their account
/// changes: `SOLANA_SLOT_COUNT` (5) receipts from `SOLANA_START_SLOT` (482,658,247) proved by one
/// prover and received in a chain, each with its section, and the last slot's receipt refused with
/// its parts changed.
#[cfg(feature = "lean-native")]
#[test]
#[ignore = "reads captured mainnet slots; minutes"]
fn mainnet_chain_carries_sections() {
    use panzk_zkvm::solana_slot::stream::{WarmChainReceiver, WarmSlotProver, build_rpc_account_proof_from_slot};
    use panzk_zkvm::solana_slot::{Capture, ReceiptParts, Receiver, SlotReceipt};

    let var = |k: &str| std::env::var(k).unwrap_or_else(|_| panic!("{k} required"));
    let number = |k: &str, d: u64| std::env::var(k).map_or(d, |v| v.parse().unwrap());
    let (root, bank_dirs, sbnk_dir) =
        (PathBuf::from(var("SOLANA_CAPTURE_ROOT")), var("SOLANA_BLOCK_DIR"), PathBuf::from(var("SOLANA_SBNK_DIR")));
    let (start, count) = (number("SOLANA_START_SLOT", 482_658_247), number("SOLANA_SLOT_COUNT", 5));
    let capture =
        |slot: u64| Capture { root: root.clone(), slot, carrier: slot + 1, bank_dirs: bank_dirs.clone() };
    let mut rng = XofRng::from_seed([0x5B; 32]);
    let first = capture(start);
    let mut prover =
        WarmSlotProver::<Everyday80>::initialize(&first, number("SOLANA_BLOCK_GPU", 0) == 1, &mut rng).unwrap();
    let version = first.certificate(first.carrier, prover.ranks).unwrap().shred_version;
    let mut chain = WarmChainReceiver::<Everyday80>::new(first.held(version.into()).unwrap(), prover.ranks);

    for slot in start..start + count {
        let last = slot + 1 == start + count;
        let sbnk = sbnk_dir.join(format!("block-{slot}.bank"));
        let (held, accounts) = (chain.held.clone(), chain.accounts.clone());
        let proved = prover.prove_slot(&capture(slot), Some(&sbnk), last, &mut rng).unwrap();
        let (st, ms, b, stats, anchor) = chain.receive_next_slot(slot, &proved.receipt_bytes).unwrap();
        println!("slot {slot}: {}; prove {:.0} ms, receive {:.0} ms, {} B", stats.map_or("no section".into(), |s| s.to_string()), proved.prove_ms.total(), ms.total(), b.total());
        println!("  section: extract {:.1} ms, prove {:.1} ms, receive {:.2} ms, {} B", proved.prove_ms.partial_zk_extract, proved.prove_ms.partial_zk_prove, ms.partial, b.partial);
        if !last {
            continue;
        }
        // The client's anchor is the prover's, and an account proof checks against it.
        let (theirs, proof) =
            build_rpc_account_proof_from_slot(&proved, &std::fs::read(&sbnk).unwrap(), None, &mut rng).unwrap();
        assert_eq!(theirs, anchor);
        proof.verify(&anchor).unwrap();

        let mut rx = Receiver::<Everyday80>::new(held, prover.ranks).unwrap();
        rx.accounts = accounts;
        let (receipt, layouts) =
            SlotReceipt::<Everyday80>::from_bytes(&proved.receipt_bytes, &prover.epoch, &prover.cert).unwrap();
        let layouts: Vec<_> = layouts.iter().collect();
        let with = |edit: &dyn Fn(&mut PartialExecProof)| {
            let mut r = receipt.clone();
            edit(r.partial.as_mut().unwrap());
            rx.receive_bytes_with_partial(&r.to_bytes(&prover.epoch, &prover.cert, &layouts)).map(|_| ())
        };
        refused(with(&|p| p.blocks[0].accounts.iter_mut().find_map(|a| a.post.as_mut()).unwrap().lamports += 1), "partial-zk");
        refused(with(&|p| { p.blocks[0].steps.pop(); }), "partial-zk");
        let parts = ReceiptParts::read(&proved.receipt_bytes).unwrap();
        let flipped = |part: &[u8]| {
            let mut b = part.to_vec();
            b[part.len() / 2] ^= 1;
            b
        };
        let (cert, bank) = (flipped(parts.cert), flipped(parts.bank));
        refused(rx.receive_bytes(&ReceiptParts { cert: &cert, ..parts.clone() }.write()), "certificate");
        refused(rx.receive_bytes(&ReceiptParts { bank: &bank, ..parts }.write()), "bank");
    }
}
