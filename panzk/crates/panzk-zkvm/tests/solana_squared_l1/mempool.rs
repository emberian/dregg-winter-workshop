// SPDX-License-Identifier: AGPL-3.0-or-later
//! Solana as the mempool (`solana_squared::mempool`, Lean `SolanaSquaredBook/Mempool`). Actions are posted on L1 in the clear and sealed, and a batch of
//! entries alone settles on its proof, brought by somebody with no office. Two parties that read Solana's history and nothing else have one ledger, and an
//! account is brought home after everybody off Solana has gone silent.
use super::*;
use dsig_solana_wire::crossing;
use dsig_solana_wire::sealed::{self, Outcome};
use panzk_zkvm::solana_squared::mempool::{Instance, Next, Queue, Ran, telling};
use panzk_zkvm::solana_squared::sealed_queue::{Holder, Holders, Pad, Read, Shown, holders_of};

/// Slots the holders have to open an entry.
const KEYS: u64 = 40;
const OTHER_HOLDERS: usize = 3;

/// L1, and what Solana keeps of it for whoever reads.
struct Net {
    l: L1,
    history: Vec<Ran>,
    world: World,
    chain: Chain,
    of: StepChain,
    holders: Vec<Holder>,
    known: Holders,
    keys: Vec<(L1Key, panzk_zkvm::sem_vm::SemTileCounts)>,
    salt: u8,
}

fn person(n: u8) -> Keypair {
    Keypair::new_from_array([n; 32])
}

fn at(k: &Keypair) -> Address {
    k.pubkey().to_bytes()
}

/// The rooms whose keys the vault names. Batches here are proved in the first, which has a place for entries and what they do and for nothing else. The second has
/// one for everything, so what keeps other things out of its batches is what L1 counts.
const ROOMS: [&str; 2] = ["queue", "claims"];

impl Net {
    fn new() -> Self {
        let mut world = World::default();
        let id = solana_key(&L1::vault_address().to_bytes());
        let chain = Chain { id, assets: BTreeMap::new(), bridged: Default::default(), programs: Programs { deployed: vec![], token: TOKEN, reserved: Reserved::runtime(), rent: panzk_zkvm::sbpf_zk_exec::cpi::RENT }, profile: E80 };
        let of = StepChain { id, profile: E80, solana: Some(world.add(chain.clone())), floors: None };
        let genesis = StepLedger::genesis(vec![], &[]).unwrap();
        // A key is of its room and names the vault, which is not there yet.
        let made = ROOMS.map(|name| {
            let (counts, programs) = room(name);
            let mut some = Batch::new(of.instance(), &genesis);
            some.deposit([1; 4], 1).unwrap();
            let proof = some.prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap().0;
            let words = proof.key(&programs).unwrap();
            (proof, programs, counts, H.keccak256(&[&[0xFF; 4][..], machine::bytes(&words)].concat()))
        });
        let digests = made.each_ref().map(|m| m.3);
        let holders: Vec<Holder> = (0..OTHER_HOLDERS).map(|i| Holder::new(i, &[0xE0 + i as u8; 32])).collect();
        let known = holders_of(&holders, 2);
        let queue = l1::Mempool { keys: KEYS, holders: sealed::holders_root(&H, known.signers.as_flattened()), n: 3, t: 2, entries: true };
        let mut l = L1::open_queue(&genesis.commitment(), settle::name(&H, &of.instance(), digests.as_flattened()), &queue);
        l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
        (1..=9).for_each(|n| drop(l.svm.airdrop(&person(n).pubkey(), 10_000_000_000).unwrap()));
        let keys = made.into_iter().map(|(proof, programs, counts, _)| (l.seal(&proof, &programs), counts)).collect();
        Net { l, history: Vec::new(), world, chain, of, holders, known, keys, salt: 100 }
    }

    fn slot(&self) -> u64 {
        self.l.svm.get_sysvar::<solana_clock::Clock>().slot
    }

    /// One transaction paid for by `by`, which Solana keeps when it succeeds: its compute units and its bytes.
    fn send(&mut self, by: &Keypair, ixs: &[L1Instruction]) -> Result<(u64, usize), String> {
        self.send_by(&[by], ixs)
    }

    /// The same, which `by` sign, the first of them paying.
    fn send_by(&mut self, by: &[&Keypair], ixs: &[L1Instruction]) -> Result<(u64, usize), String> {
        self.l.svm.expire_blockhash();
        let config = v1::TransactionConfig::empty().with_compute_unit_limit(400_000).with_loaded_accounts_data_size_limit(64 << 20);
        let m = v1::Message::try_compile_with_config(&by[0].pubkey(), ixs, self.l.svm.latest_blockhash(), config).unwrap();
        let tx = VersionedTransaction::try_new(VersionedMessage::V1(m), by).unwrap();
        let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
        let units = match self.l.svm.send_transaction(tx) {
            Ok(m) => m.compute_units_consumed,
            r => return Err(error_of(r)),
        };
        let slot = self.slot();
        self.history.extend(ixs.iter().filter(|i| i.program_id == PROGRAM).map(|i| Ran { slot, accounts: i.accounts.iter().map(|a| a.pubkey.to_bytes()).collect(), data: i.data.clone() }));
        Ok((units, bytes))
    }

    fn to_queue(&self, by: &Keypair, data: Vec<u8>, signers: bool) -> L1Instruction {
        let record = self.l.record(l1::DEPOSIT_SEED, self.l.vault_u64(l1::V_DEPOSITS));
        let mut accounts = vec![AccountMeta::new(by.pubkey(), true), rw(self.l.vault), rw(record), ro(Pubkey::default())];
        if signers {
            accounts.push(AccountMeta::new_readonly(by.pubkey(), true));
        }
        self.l.ix(accounts, data)
    }

    fn deposit(&mut self, by: &Keypair, lamports: u64) -> (u64, usize) {
        let ix = self.to_queue(by, [&[l1::DEPOSIT][..], &lamports.to_le_bytes(), &solana_key(&at(by))].concat(), false);
        self.send(by, &[ix]).unwrap()
    }

    fn post(&mut self, by: &Keypair, lamports: u64, m: &[u8]) -> (u64, usize) {
        let ix = self.to_queue(by, [&[l1::POST][..], &lamports.to_le_bytes(), &at(by), m].concat(), true);
        self.send(by, &[ix]).unwrap()
    }

    fn post_sealed(&mut self, by: &Keypair, lamports: u64, e: &Shown) -> (u64, usize) {
        let ix = self.to_queue(by, [&[sealed::SEAL][..], &lamports.to_le_bytes(), &at(by), &e.commitment, &e.envelope].concat(), true);
        self.send(by, &[ix]).unwrap()
    }

    fn seal(&self, by: &Keypair, k: u8, m: &[u8]) -> Shown {
        self.known.seal(&self.l.vault.to_bytes(), &[at(by)], &[k; 32], m).unwrap()
    }

    /// The person's message: `lamports` from its account below to `to`.
    fn pays(&self, by: &Keypair, nonce: u64, to: Address, lamports: u64) -> Vec<u8> {
        message(&self.chain, nonce, &at(by), &[transfer(at(by), true, to, lamports)])
    }

    /// Resolve the first `n` entries that wait, with the word of the holders `who`, if any: anybody's transaction.
    fn resolve(&mut self, n: usize, outcomes: &[u8], who: &[usize]) -> Result<(u64, usize), String> {
        let first = self.l.vault_u64(l1::V_RESOLVED);
        let mut accounts = vec![rw(self.l.vault), ro(SYSVAR_INSTRUCTIONS)];
        accounts.extend((0..n as u64).map(|i| rw(self.l.record(l1::DEPOSIT_SEED, first + i))));
        let word = sealed::word(&H, &self.l.vault.to_bytes(), first, outcomes).to_vec();
        let keys: &[Address] = if who.is_empty() { &[] } else { &self.known.signers };
        let ix = self.l.ix(accounts, [&[sealed::RESOLVE, 0, keys.len() as u8][..], keys.as_flattened(), outcomes].concat());
        let signed: Vec<_> = who.iter().map(|&i| (self.holders[i].address(), self.holders[i].sign(&word), word.clone())).collect();
        let all: Vec<_> = (!who.is_empty()).then(|| ed25519_ix(&signed)).into_iter().chain([ix]).collect();
        self.send(&person(9), &all)
    }

    /// What a party reads on Solana.
    fn queue(&self) -> Queue {
        let mut q = Queue::new(self.l.vault.to_bytes());
        self.history.iter().for_each(|r| q.read(r).unwrap());
        assert_eq!(q.chain, self.l.vault_32(l1::V_CHAIN), "what is read is what the vault has");
        assert_eq!((q.resolved.len() as u64, q.posted()), (self.l.vault_u64(l1::V_RESOLVED), self.l.vault_u64(l1::V_DEPOSITS)));
        q
    }

    /// Somebody who starts from the vault's first state.
    fn reader(&self) -> Instance {
        Instance::new(self.of.clone(), StepLedger::genesis(vec![], &[]).unwrap(), vec![])
    }

    fn pads(&self, e: &Shown, who: &[usize]) -> Vec<(usize, Pad)> {
        who.iter().filter_map(|&i| Some((i, self.holders[i].pad(&self.known, e)?))).collect()
    }

    /// The header of the batch `n` from `from`.
    fn header(&self, from: &Instance, n: &Next, exits: &[Exit]) -> Header {
        let place = self.l.place();
        let inbox = n.after.ledger.inbox;
        Header {
            instance: place.instance,
            epoch: place.epoch,
            seq: place.seq,
            prev_state: from.ledger.commitment(),
            post_state: n.after.ledger.commitment(),
            zoda: [0; 144],
            inbox,
            inbox_chain: self.l.svm.get_account(&self.l.record(l1::DEPOSIT_SEED, inbox - 1)).unwrap().data[l1::D_CHAIN..l1::D_SUM].try_into().unwrap(),
            exits_root: exit_tree(&place.instance, place.seq, exits).0,
            exits_total: exits.iter().map(|e| e.amount).sum(),
            tip: self.l.next_tip(),
            trail: place.trail,
        }
    }

    /// Prove a batch in the room `at` of [`ROOMS`] and have L1 check the proof and the claims: the check, and what it cost.
    fn check(&mut self, at: usize, b: &Batch, proofs: &[Proof], first: u64, flows: (&[Crossing], &[Crossing])) -> Result<(Pubkey, Spent), String> {
        self.salt += 2;
        let salt = self.salt;
        let made = b.claims().to_vec();
        let script = l1_claims::script(&self.world, &self.of, &made, proofs, &Default::default())?;
        let opening = l1_claims::opening(&self.world, &self.of, &script)?;
        let (proof, _) = b.clone().prove_l1(Opening1::COMMON, &self.keys[at].1, [salt; 32]).map_err(|e| format!("{e:?}"))?;
        let words = proof.words().unwrap();
        let mut all = Spent::default();
        let mut add = |s: Spent| all = Spent { calls: all.calls + s.calls, units: all.units + s.units, most: all.most.max(s.most) };
        let (check, s) = self.l.upload(&self.keys[at].0, &words, salt);
        add(s);
        add(self.l.check(&self.keys[at].0, check, &words)?.0);
        let accounts = vec![AccountMeta::new(self.l.payer.pubkey(), true), ro(self.l.vault), rw(check)];
        for (kind, some) in telling(first, flows.0, flows.1) {
            let mut s = Spent::default();
            for some in some.chunks(FLOWS) {
                let data = [vec![l1::CHECK_FLOWS, kind], some.iter().flat_map(Crossing::to_bytes).collect()].concat();
                s.add(self.l.send_in(&[self.l.ix(accounts.clone(), data)], false, CRANK_LIMIT))?;
            }
            add(s);
        }
        let claims = if made.is_empty() {
            None
        } else {
            let (a, r) = self.l.open_claims(&opening, &script, &[], salt + 1);
            r.map_err(|e| format!("{e:?}"))?;
            for show in &script.shows {
                add(self.l.show(a, &script, show, &[])?);
            }
            Some(a)
        };
        let named: Vec<_> = self.keys.iter().map(|k| k.0.digest).collect();
        add(self.l.settle_check(check, &named, claims)?);
        Ok((check, all))
    }

    /// Ask L1 to settle, as somebody with no office and nobody's signature.
    fn settle(&mut self, h: &Header, check: Pubkey) -> Result<u64, String> {
        let by = person(9);
        let last = self.l.record(l1::DEPOSIT_SEED, h.inbox.wrapping_sub(1));
        let accounts = vec![
            AccountMeta::new(by.pubkey(), true), rw(self.l.vault), rw(self.l.record(l1::BATCH_SEED, h.seq)), ro(last),
            ro(self.l.record(l1::DEPOSIT_SEED, h.inbox)), ro(SYSVAR_INSTRUCTIONS), ro(Pubkey::default()), ro(check),
        ];
        let ix = self.l.ix(accounts, [&[l1::SETTLE][..], &h.to_bytes()].concat());
        self.send(&by, &[ix]).map(|x| x.0)
    }

    /// The next `n` entries, proved from what `from` read and settled.
    fn batch(&mut self, from: &Instance, n: usize) -> (Next, Header, Vec<Exit>, Spent) {
        let next = from.next(&self.world, &self.queue(), n, [self.salt; 32]).unwrap();
        claims::discharge(&self.world, &self.of, next.batch.claims(), &ClaimBundle { proofs: next.proofs.clone(), pq: None }).unwrap();
        let exits: Vec<Exit> = next.batch.exits().iter().map(Exit::of).collect();
        let took: Vec<Crossing> = next.entries.iter().map(|e| e.crossing()).collect();
        let (check, mut spent) = self.check(0, &next.batch, &next.proofs, from.ledger.inbox, (&took, next.batch.exits())).unwrap();
        let h = self.header(from, &next, &exits);
        spent.units += self.settle(&h, check).unwrap();
        spent.calls += 1;
        (next, h, exits, spent)
    }
}

fn outcome(o: Outcome<'_>) -> Vec<u8> {
    let mut b = Vec::new();
    o.write(&mut b);
    b
}

#[test]
fn solana_alone_gives_the_state_and_brings_an_account_home() {
    let mut n = Net::new();
    let [ann, ben, cat, mal] = [1, 2, 3, 4].map(person);
    let shop = [0x5A; 32];

    // In the clear: lamports, and a message.
    let d = n.deposit(&ann, 5_000_000);
    let m = n.pays(&ann, 0, shop, 1_000_000);
    let p = n.post(&ann, 50_000, &m);
    println!("a deposit: {} units, {} B; a message in the clear: {} units, {} B, the message {} B", d.0, d.1, p.0, p.1, m.len());
    // Sealed, by ben; and one behind it in the clear, which has its place and waits.
    let hidden = n.pays(&ben, 0, shop, 700_000);
    let e = n.seal(&ben, 0x11, &hidden);
    let s = n.post_sealed(&ben, 2_000_000, &e);
    println!("a sealed message: {} units, {} B, the envelope {} B", s.0, s.1, e.envelope.len());
    assert!(s.1 <= 4_096);
    let m = n.pays(&ann, 1, shop, 30_000);
    n.post(&ann, 20_000, &m);
    // An envelope that is not sound, and one whose holders will be silent.
    let mut unsound = n.seal(&mal, 0x22, &n.pays(&mal, 0, shop, 1));
    unsound.envelope[1_088] ^= 1;
    n.post_sealed(&mal, 1_000_000, &unsound);
    let late = n.seal(&cat, 0x33, &n.pays(&cat, 0, shop, 5));
    n.post_sealed(&cat, 3_000_000, &late);

    // No account comes down here, not even an empty address, which its key alone could send: no instruction has an account's bytes for who reads.
    let away = person(5);
    let shell = Pubkey::find_program_address(&[crossing::SHELL_SEED, away.pubkey().as_ref()], &PROGRAM).0;
    let mut accounts = vec![AccountMeta::new(away.pubkey(), true), AccountMeta::new_readonly(away.pubkey(), true), AccountMeta::new(ann.pubkey(), true), rw(shell)];
    accounts.extend([rw(n.l.vault), rw(n.l.record(l1::DEPOSIT_SEED, n.l.vault_u64(l1::V_DEPOSITS))), ro(Pubkey::default())]);
    let ix = n.l.ix(accounts, vec![crossing::TAKE]);
    assert!(refused_with(&n.send_by(&[&ann, &away], &[ix]).unwrap_err(), "InstructionError(0, InvalidAccountData)", &[237]));

    // Nobody sees what it says: the transaction has the commitment and the envelope, and one holder's pad opens nothing.
    assert!(!n.history.iter().any(|r| r.data.windows(hidden.len()).any(|w| w == hidden)));
    let q = n.queue();
    let waiting: Vec<_> = q.sealed().map(|u| (u.number, u.shown.clone())).collect();
    assert_eq!(waiting.iter().map(|w| w.0).collect::<Vec<_>>(), [2, 4, 5]);
    assert_eq!(waiting[0].1, e);
    assert!(n.known.open(&e, &n.pads(&e, &[1])).is_err());

    // The first two entries are resolved, and settle while the third waits. Not more of them.
    let mut one = n.reader();
    let (next, h, exits, spent) = n.batch(&one, 2);
    println!("a batch of two entries: {} units in {} transactions", spent.units, spent.calls);
    assert_eq!(n.l.vault_u64(l1::V_INBOX), 2);
    one = next.after;
    assert_eq!(one.account(&shop).unwrap().lamports, 1_000_000);
    assert!(exits.is_empty());
    // The same batch does not settle twice.
    assert!(n.settle(&h, Pubkey::default()).is_err());

    // Two holders open it. Not one, and not ben, who has the key: he would wait to see what comes before.
    let pads = n.pads(&e, &[0, 2]);
    let read = n.known.open(&e, &pads).unwrap();
    assert_eq!(read, Read::Message { key: [0x11; 32], message: hidden.clone() });
    let opened = outcome(read.outcome());
    assert!(refused_with(&n.resolve(1, &opened, &[]).unwrap_err(), "InstructionError(0, InvalidAccountData)", &[147]));
    assert!(refused_with(&n.resolve(1, &opened, &[1]).unwrap_err(), DENIED, &[131]));
    // Another message than the committed one, whoever signs; and no expiry before its time.
    let lie = outcome(Outcome::Opened { key: &[0x11; 32], message: &n.pays(&ben, 0, at(&mal), 700_000) });
    assert!(refused_with(&n.resolve(1, &lie, &[0, 1, 2]).unwrap_err(), DENIED, &[150]));
    assert!(refused_with(&n.resolve(1, &outcome(Outcome::Expired), &[]).unwrap_err(), "InstructionError(0, InvalidAccountData)", &[154]));
    // The unsound envelope is refused by who sees that it is none, with whichever pads.
    assert_eq!(n.known.open(&unsound, &n.pads(&unsound, &[0, 1])), Ok(Read::None));
    let q = n.queue();
    let (count, outs) = q.outcomes(|u| match u.number {
        2 => Some(opened.clone()),
        4 => Some(outcome(Outcome::None)),
        _ => None,
    });
    assert_eq!(count, 3);
    let r = n.resolve(count, &outs, &[0, 2]).unwrap();
    println!("three entries resolved, one opened: {} units, {} B", r.0, r.1);
    // Cat's is nobody's to open in time any more, and then anybody's to void.
    // The holders' time runs from the slot the entry is counted from, a gap after the one before it and not the slot it was sent in.
    let record = n.l.svm.get_account(&n.l.record(l1::DEPOSIT_SEED, 5)).unwrap().data;
    let last = u64::from_le_bytes(record[l1::D_SLOT..l1::DEPOSIT_LEN].try_into().unwrap()) + KEYS;
    n.l.warp(last - n.l.now());
    assert!(refused_with(&n.resolve(1, &outcome(Outcome::Expired), &[]).unwrap_err(), "InstructionError(0, InvalidAccountData)", &[154]));
    n.l.warp(1);
    let after = n.known.open(&late, &n.pads(&late, &[0, 1])).unwrap();
    assert!(n.resolve(1, &outcome(after.outcome()), &[0, 1, 2]).is_err());
    n.resolve(1, &outcome(Outcome::Expired), &[]).unwrap();
    // A message that runs once, posted twice, and one of more than there is.
    let again = n.pays(&ann, 1, shop, 30_000);
    n.post(&ann, 7_000, &again);
    let more = n.pays(&ann, 2, shop, 1 << 40);
    n.post(&ann, 8_000, &more);

    // What the settler may not do. A call that runs has nothing that shows it does not.
    let q = n.queue();
    let ledger = &one.ledger;
    let home = root_of(&at(&ben));
    assert!(l1_claims::stuck(&n.world, &n.of, ledger, &home, 2_000_000, Some(&hidden), &[], &Default::default()).is_none());
    // Something beside the entries: a tick of the clock, for which there is no place in the first room, and in the second it is one action too many.
    let two = one.next(&n.world, &q, 6, [77; 32]).unwrap();
    let took: Vec<Crossing> = two.entries.iter().map(|e| e.crossing()).collect();
    let mut ticked = two.batch.clone();
    ticked.tick();
    assert!(n.check(0, &ticked, &two.proofs, 2, (&took, two.batch.exits())).unwrap_err().contains("larger than the room"));
    let (check, _) = n.check(1, &ticked, &two.proofs, 2, (&took, two.batch.exits())).unwrap();
    let exits: Vec<Exit> = two.batch.exits().iter().map(Exit::of).collect();
    let h = Header { post_state: ticked.ledger().commitment(), ..n.header(&one, &two, &exits) };
    assert!(refused_with(&n.settle(&h, check).unwrap_err(), "InstructionError(0, MissingRequiredSignature)", &[637]));

    // The rest, by somebody else, who has only read. Its three that never run and ann's two go back.
    let (next, h, exits, spent) = n.batch(&one, 6);
    println!("a batch of six entries, four that go back: {} units in {} transactions", spent.units, spent.calls);
    let last = next.after;
    assert_eq!(exits.iter().map(|e| (e.recipient, e.amount)).collect::<Vec<_>>(), [(at(&mal), 1_000_000), (at(&cat), 3_000_000), (at(&ann), 7_000), (at(&ann), 8_000)]);
    assert_eq!(last.account(&shop).unwrap().lamports, 1_730_000);
    // Another reader, from the start and one entry at a time, has the same ledger as the vault.
    let q = n.queue();
    let mut other = n.reader();
    for i in 0..8 {
        other = other.next(&n.world, &q, 1, [i as u8; 32]).unwrap().after;
    }
    assert_eq!(other.ledger.root(), last.ledger.root());
    assert_eq!(n.l.svm.get_account(&n.l.vault).unwrap().data[l1::V_STATE..l1::V_LAST_BATCH], other.ledger.commitment());
    // What went back is paid, by anybody's call.
    let was = n.l.svm.get_balance(&cat.pubkey()).unwrap();
    n.l.claim(&h, &exits, 1, 3_000_000).unwrap();
    assert_eq!(n.l.svm.get_balance(&cat.pubkey()), Some(was + 3_000_000));

    // Everybody off Solana is silent: no holder, no prover. Anybody freezes the vault, and ben is paid what his account has, by a path that a third reader
    // makes from Solana's history.
    assert!(bad_state(n.l.wind_out(), &[583]));
    n.l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    n.l.wind_out().unwrap();
    let q = n.queue();
    let third = n.reader().next(&n.world, &q, 8, [3; 32]).unwrap().after;
    let key = root_of(&at(&ben));
    let has = third.account(&at(&ben)).unwrap().lamports;
    let was = n.l.svm.get_balance(&ben.pubkey()).unwrap();
    n.l.escape(&dsig_solana_wire::ledger_run::bytes(&key), at(&ben), &third.ledger.escape(&key, wind_out::SELF).unwrap(), None, None).unwrap();
    assert_eq!(n.l.svm.get_balance(&ben.pubkey()), Some(was + has));
    assert_eq!(has, 2_000_000 - 700_000 - 5_000);
}

/// A batch that says a call does not run, of one that does, has nothing to show; and one of a vault of entries that asks for a leg waits for nobody.
#[test]
fn a_settler_has_no_choice() {
    let mut n = Net::new();
    let ann = person(1);
    n.deposit(&ann, 5_000_000);
    let m = n.pays(&ann, 0, [0x5A; 32], 1_000_000);
    n.post(&ann, 50_000, &m);
    let (q, one) = (n.queue(), n.reader());
    let took: Vec<Crossing> = q.resolved.iter().map(|e| e.crossing()).collect();
    // The message given back: the batch is a good one of the book, whose claim is false.
    let mut b = Batch::new(n.of.instance(), &one.ledger);
    let me = root_of(&at(&ann));
    b.deposit(me, 5_000_000).unwrap();
    let before = b.ledger().clone();
    b.bounce(me, 50_000, me, l1::message_salt(&m)).unwrap();
    // Evidence of a message that does stop, for the one that runs; and the claim of a call without a message.
    let more = n.pays(&ann, 0, [0x5A; 32], 1 << 40);
    let had = [wallet(at(&ann), 5_000_000)];
    for shown in [Some(&more[..]), None] {
        let p = l1_claims::stuck(&n.world, &n.of, &before, &me, 50_000, shown, &had, &Default::default()).unwrap();
        let e = n.check(0, &b, &[Proof::Stuck(Box::new(p))], 0, (&took, b.exits())).unwrap_err();
        assert!(refused_with(&e, &no(Unchecked::Claims), &[459]), "{e}");
    }
    // An exit told out of its turn, in a batch that is right.
    let next = one.next(&n.world, &q, 1, [4; 32]).unwrap();
    assert!(n.check(0, &next.batch, &next.proofs, 0, (&took, &[])).is_err());
    n.batch(&one, 2);
}

/// `POST` looks at who signs a message and at nothing that it asks for. One that no ledger here could carry out goes back to who sent it, like any that stops, and the entry behind it is taken.
#[test]
fn what_no_ledger_carries_out_goes_back() {
    let mut n = Net::new();
    let (ann, ben, shop) = (person(1), person(2), [0x5A; 32]);
    n.deposit(&ann, 5_000_000);
    let me = at(&ann);
    let asks = |n: &Net, nonce, ix: Instruction| message(&n.chain, nonce, &me, &[ix]);
    let bad = [
        // Lamports of somebody who does not sign; a program that the ledger does not have; the bridge, asked for something that it does not do, and for too little of what it does.
        asks(&n, 0, transfer(at(&ben), false, shop, 1_000)),
        asks(&n, 1, Instruction { program: [0x77; 32], accounts: vec![(me, true, true)], data: vec![1] }),
        asks(&n, 2, Instruction { program: BRIDGE_PROGRAM, accounts: vec![(me, true, true)], data: vec![200] }),
        asks(&n, 3, Instruction { program: BRIDGE_PROGRAM, accounts: vec![], data: panzk_zkvm::solana_squared::evidence::exit_data(1_000, &shop) }),
    ];
    for m in &bad {
        n.post(&ann, 50_000, m);
    }
    let good = n.pays(&ann, 9, shop, 1_000_000);
    n.post(&ann, 50_000, &good);
    let mut one = n.reader();
    // The deposit and a bad one, two bad ones, a bad one and the good one.
    for back in [1, 2, 1] {
        let (next, _, exits, _) = n.batch(&one, 2);
        assert_eq!(exits.len(), back);
        one = next.after;
    }
    assert_eq!((n.l.vault_u64(l1::V_INBOX), one.account(&shop).unwrap().lamports), (6, 1_000_000));
}

/// What an action costs in this kind of vault, in a batch that has as many people act as its room has a place for.
#[test]
#[ignore = "a survey; prints"]
fn what_an_action_costs() {
    let mut n = Net::new();
    let people: Vec<Keypair> = (10..18).map(person).collect();
    people.iter().for_each(|p| drop(n.l.svm.airdrop(&p.pubkey(), 10_000_000_000).unwrap()));
    let kept = |n: &Net, p: &Keypair| n.l.svm.get_balance(&p.pubkey()).unwrap();
    for p in &people {
        n.deposit(p, 5_000_000);
    }
    for (i, p) in people.iter().enumerate() {
        let (was, m) = (kept(&n, p), n.pays(p, 0, [0x5A; 32], 1_000 + i as u64));
        let (units, bytes) = n.post(p, 50_000, &m);
        if i == 0 {
            println!("a message in the clear: {units} units, {bytes} B, {} lamports beside the 50000 it brings", was - kept(&n, p) - 50_000);
        }
    }
    let one = n.reader();
    let t = std::time::Instant::now();
    one.next(&n.world, &n.queue(), 16, [1; 32]).unwrap();
    println!("a reader makes a batch of 16 entries in {:.2?}", t.elapsed());
    let t = std::time::Instant::now();
    let (_, _, _, spent) = n.batch(&one, 16);
    println!("16 entries, 8 of them messages: {} units in {} transactions, at most {} in one; proved, checked and settled in {:.2?} with L1 run here", spent.units, spent.calls, spent.most, t.elapsed());

    // The same action, sealed; and what its holders do.
    let p = &people[0];
    let (was, e) = (kept(&n, p), n.seal(p, 0x44, &n.pays(p, 1, [0x5A; 32], 1)));
    let (units, bytes) = n.post_sealed(p, 50_000, &e);
    let read = n.known.open(&e, &n.pads(&e, &[0, 1])).unwrap();
    let (u, b) = n.resolve(1, &outcome(read.outcome()), &[0, 1]).unwrap();
    println!("a sealed message: {units} units, {bytes} B, {} lamports beside the 50000 it brings; opened by its holders: {u} units, {b} B", was - kept(&n, p) - 50_000);
}
