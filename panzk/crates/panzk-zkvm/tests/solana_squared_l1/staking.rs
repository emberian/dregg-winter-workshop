// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stakers on L1 (Lean `PanZk.Zkvm.Samasika.Slashing` and `Checkpoint`): none waits for another, being away costs nothing, what a staker signed costs it its bond and
//! nobody else's, and whoever has a batch settles it.
use super::*;
use panzk_zkvm::solana_squared::samasika::{SSQ, STAKE_DEPTH, StakeTable, VrfPublicKey};
use dsig_solana_wire::finality::{self, Final};
use samasika::{EMPTY, EPOCH_SLOTS, FULL_DENSITY, LEVELS, SUB_WINDOW_SLOTS, Table, table, table_at};

const HAS: u64 = 10_000;
const SUPPLY: u64 = 1_000_000;
/// The slots an epoch is drawn with a stake that left the table in the first one, or a block certified by it, and then those that it stays at risk.
const OUT: u64 = samasika::CERTIFIES * EPOCH_SLOTS + UNBOND_WINDOW;
/// Slots before the ledger of a vault of the stakers begins.
const BEFORE: u64 = 100;

/// People with `HAS` each, who have not staked, beside the operator, who has.
struct People {
    l: L1,
    w: World,
    n: Node,
    who: Vec<SigningKey>,
}

fn pair(k: &SigningKey) -> Keypair {
    Keypair::new_from_array(k.to_bytes())
}

fn at(k: &SigningKey) -> Pubkey {
    Pubkey::new_from_array(addr(k))
}

/// The token account of a person.
fn purse(k: &SigningKey) -> Pubkey {
    let mut a = addr(k);
    a[31] ^= 0x77;
    Pubkey::new_from_array(a)
}

impl People {
    fn new(n: u8) -> Self {
        Self::on(n, plain())
    }

    /// Beside a vault without a committee, whose ledger has not begun.
    fn certifying(n: u8) -> Self {
        let (w, node, l) = plain();
        let genesis = l.svm.get_account(&l.vault).unwrap().data[l1::V_STATE..l1::V_LAST_BATCH].try_into().unwrap();
        Self::on(n, (w, node, L1::open_by(&genesis, laid(), &l1::Mempool::default(), BEFORE)))
    }

    fn on(n: u8, (w, node, mut l): (World, Node, L1)) -> Self {
        let who: Vec<SigningKey> = (0..n).map(|i| user(150 + i)).collect();
        let mint = SvmAccount { lamports: 10_000_000, data: mint_bytes(SUPPLY), owner: Pubkey::new_from_array(TOKEN), executable: false, rent_epoch: u64::MAX };
        l.svm.set_account(DREGG, mint).unwrap();
        for k in &who {
            l.svm.airdrop(&at(k), 10_000_000_000).unwrap();
            let data = token_bytes(&DREGG.to_bytes(), &addr(k), HAS);
            l.svm.set_account(purse(k), SvmAccount { lamports: 10_000_000, data, owner: Pubkey::new_from_array(TOKEN), executable: false, rent_epoch: u64::MAX }).unwrap();
        }
        People { l, w, n: node, who }
    }

    fn stake(&mut self, i: usize, amount: u64) -> TransactionResult {
        let (k, from) = (pair(&self.who[i]), purse(&self.who[i]));
        self.l.stake(&k, from, amount)
    }

    fn unstake(&mut self, i: usize, amount: u64) -> TransactionResult {
        let k = pair(&self.who[i]);
        self.l.unstake(&k, amount)
    }

    fn release(&mut self, i: usize) -> TransactionResult {
        self.l.release(&at(&self.who[i]), purse(&self.who[i]))
    }

    fn of(&self, i: usize) -> Option<Staker> {
        self.l.staked(&at(&self.who[i]))
    }

    fn vault(&self) -> Vec<u8> {
        self.l.svm.get_account(&self.l.vault).unwrap().data
    }

    /// The vault's table is the one a producer proves its wins against, of what the stakers' accounts say; and its tokens are what they have at risk.
    fn sound(&self) -> Table {
        let (mut proved, mut held) = (StakeTable::default(), 0);
        let all = self.who.iter().map(at).chain([self.l.operator.pubkey()]);
        for s in all.filter_map(|k| self.l.staked(&k)) {
            if s.bonded != 0 {
                assert!(proved.get(s.place).is_none(), "two at one place");
                proved.set(s.place, VrfPublicKey(s.vrf), s.bonded);
            }
            held += s.bonded + s.unbonding;
        }
        let t = table(&self.vault());
        assert_eq!(t, Table { root: proved.root(), total: proved.total() });
        assert_eq!(self.l.dregg(token_account(BOND_ACCOUNT)), held);
        t
    }

    /// `i` stakes `amount` more, all of its stake behind `j`.
    fn back(&mut self, i: usize, amount: u64, j: usize) -> TransactionResult {
        let (k, from, to) = (pair(&self.who[i]), purse(&self.who[i]), at(&self.who[j]));
        self.l.stake_behind(&k, from, amount, &to)
    }

    fn last(&self) -> Final {
        finality::last(&self.vault(), self.l.vault.to_bytes())
    }

    /// The certificate instruction of `f` for signatures by `keys`, each with the account of the staker beside it.
    fn certificate(&self, f: &Final, keys: &[(&SigningKey, Pubkey)]) -> [L1Instruction; 2] {
        let m = f.to_bytes();
        let signed: Vec<_> = keys.iter().map(|(k, _)| (addr(k), k.sign(&m).to_bytes(), m.to_vec())).collect();
        let mut accounts = vec![rw(self.l.vault), ro(SYSVAR_INSTRUCTIONS)];
        accounts.extend(keys.iter().map(|(_, a)| ro(*a)));
        [ed25519_ix(&signed), self.l.ix(accounts, [&[l1::CERTIFY, 0][..], &m].concat())]
    }

    /// `f` with the signatures of `who`, in the order of their keys.
    fn certify(&mut self, f: &Final, who: &[usize]) -> TransactionResult {
        let mut keys: Vec<_> = who.iter().map(|i| self.who[*i].clone()).collect();
        keys.sort_by_key(addr);
        let keys: Vec<_> = keys.iter().map(|k| (k, self.l.staker(&at(k)))).collect();
        let ixs = self.certificate(f, &keys);
        self.l.send(&ixs, false)
    }

    /// The next statement is certified by the stakes of these days.
    fn anew(&mut self) -> TransactionResult {
        let ix = self.l.ix(vec![rw(self.l.vault)], vec![l1::CERTIFY]);
        self.l.send(&[ix], false)
    }

    /// The next batch, in the slot that has begun, what its producer signed of it, and the statement that both are certified.
    fn proposed(&mut self) -> (Node, Header, [u8; 32], Final) {
        let mut n = self.n.clone();
        let (s, _) = tick(&self.w, &mut n, &self.l);
        let h = provable(&s.header);
        let block = [h.seq as u8 + 1; 32];
        let f = self.last().then(&H, h.tip.slot, finality::certified(&H, &block, &h.digest(&H))).unwrap();
        (n, h, block, f)
    }

    /// Settle `h` in a vault of the stakers.
    fn settle(&mut self, h: &Header, block: &[u8; 32]) -> TransactionResult {
        let ix = self.l.settle_ix(h, block, false, &[]);
        self.l.send(&[ix], false)
    }

    /// The next batch, whose last block is in the slot that has begun, settled by the payer, who has staked nothing.
    fn batch(&mut self) -> Header {
        let (s, cert) = tick(&self.w, &mut self.n, &self.l);
        self.l.settle(&s.header, &cert, false).unwrap();
        provable(&s.header)
    }
}

/// No batch settles any more and the vault is frozen. A stake in it leaves by its staker alone, as from any other vault, and nobody adds to it.
#[test]
fn a_stake_leaves_a_dead_vault() {
    let (w, node, l) = plain();
    let genesis = l.svm.get_account(&l.vault).unwrap().data[l1::V_STATE..l1::V_LAST_BATCH].try_into().unwrap();
    // One of a step ledger, for the others never end.
    let mut p = People::on(2, (w, node, L1::open_with(&genesis, [9; 32])));
    p.stake(0, 3_000).unwrap();
    p.stake(1, 2_000).unwrap();
    p.l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    p.l.wind_out().unwrap();
    assert!(bad_state(p.stake(0, 1_000), &[13]), "nothing goes in");
    p.unstake(0, 1_000).unwrap();
    p.unstake(0, 2_000).unwrap();
    let gone = p.of(0).unwrap();
    assert_eq!((gone.bonded, gone.unbonding, p.sound().total), (0, 3_000, BOND + 2_000));
    p.l.warp(gone.release - p.l.now());
    assert!(bad_state(p.release(0), &[758]), "a slot too early");
    p.l.warp(1);
    p.release(0).unwrap();
    assert_eq!(p.l.dregg(purse(&p.who[0])), HAS);
    assert!(p.of(0).is_none() && p.release(0).is_err(), "once");
}

/// One staker takes its stake out and is not heard of again. The others stake, add and take out all the same, and anybody pays it back when its time is over
/// (Lean `others_do_not_matter`, `released_by_anyone`).
#[test]
fn nobody_waits_for_a_staker() {
    let mut p = People::new(4);
    println!("a first stake: {} units", p.stake(0, 3_000).unwrap().compute_units_consumed);
    println!("a second: {} units", p.stake(1, 2_000).unwrap().compute_units_consumed);
    assert_eq!(p.sound().total, BOND + 5_000);
    assert!(bad_state(p.stake(2, BOND - 1), &[736]), "less than the least");
    assert!(bad_state(p.unstake(1, 1_001), &[745]) && bad_state(p.unstake(1, 0), &[744]) && bad_state(p.unstake(1, 2_001), &[744]));

    // The operator, whom L1 had one seat for, takes everything out and never sends a release.
    let operator = p.l.operator.insecure_clone();
    p.l.unstake(&operator, BOND).unwrap();
    let gone = p.l.staked(&operator.pubkey()).unwrap();
    assert_eq!((gone.bonded, gone.unbonding, gone.release), (0, BOND, p.l.vault_u64(l1::V_GENESIS) + OUT));
    p.stake(2, 4_000).unwrap();
    p.stake(1, 500).unwrap();
    println!("taking out: {} units", p.unstake(0, 1_000).unwrap().compute_units_consumed);
    assert_eq!(p.sound().total, 2_000 + 2_500 + 4_000);
    p.batch();

    // It is at risk while an epoch is drawn with it and its window after that, to the last slot. Then whoever sends the release pays it back, to where it said and nowhere else.
    p.l.warp(gone.release - p.l.now());
    assert!(bad_state(p.l.release(&operator.pubkey(), token_account(OPERATOR_TOKENS)), &[758]));
    p.l.warp(1);
    assert!(denied(p.l.release(&operator.pubkey(), token_account(FINDER_TOKENS)), &[754]));
    let lamports = p.l.svm.get_balance(&operator.pubkey()).unwrap();
    println!("a release: {} units", p.l.release(&operator.pubkey(), token_account(OPERATOR_TOKENS)).unwrap().compute_units_consumed);
    assert_eq!(p.l.dregg(token_account(OPERATOR_TOKENS)), 5_000);
    assert!(p.l.staked(&operator.pubkey()).is_none() && p.l.svm.get_balance(&operator.pubkey()).unwrap() > lamports, "the rent of its record");
    assert!(p.l.release(&operator.pubkey(), token_account(OPERATOR_TOKENS)).is_err());

    // Part of a stake: the rest stays in the table. Its place is kept, and the operator's goes to the next who comes.
    p.release(0).unwrap();
    assert_eq!((p.of(0).unwrap().bonded, p.of(0).unwrap().unbonding, p.l.dregg(purse(&p.who[0]))), (2_000, 0, HAS - 2_000));
    p.stake(3, BOND).unwrap();
    assert_eq!((p.of(3).unwrap().place, gone.place), (0, 0));
    assert_eq!(p.sound().total, 2_000 + 2_500 + 4_000 + BOND);

    // Taking more out starts the clock anew for all that is on its way.
    p.unstake(2, 1_000).unwrap();
    p.l.warp(OUT);
    p.unstake(2, 3_000).unwrap();
    p.l.warp(1);
    assert!(bad_state(p.release(2), &[758]));
    // One that has nothing staked may still say where it goes, and with what key it is drawn; not another for it.
    p.stake(2, 0).unwrap();
    let thief = pair(&p.who[3]);
    let accounts = {
        let me = at(&p.who[2]);
        let mut a = vec![AccountMeta::new(thief.pubkey(), true), rw(p.l.vault), rw(p.l.staker(&me)), rw(p.l.staker(&me)), rw(p.l.staker(&me)), rw(purse(&p.who[3])), ro(purse(&p.who[3])), rw(token_account(BOND_ACCOUNT)), ro(Pubkey::new_from_array(TOKEN)), ro(Pubkey::default())];
        a.extend(p.l.pages(p.l.place_of(&me)));
        a
    };
    let ix = p.l.ix(accounts, [&[l1::STAKER_BOND][..], &[0; 40], &addr(&p.who[2])].concat());
    assert!(denied(p.l.send_by(&thief, &[ix]), &[728]));
    p.l.warp(OUT + EPOCH_SLOTS);
    p.release(2).unwrap();
    assert_eq!(p.l.dregg(purse(&p.who[2])), HAS);
    p.sound();
}

/// L1 and the ledger's circuits have the same clock and the same tree.
#[test]
fn l1_counts_as_the_ledger_does() {
    assert_eq!((SSQ.sub_window_slots, SSQ.slots_per_epoch, STAKE_DEPTH), (SUB_WINDOW_SLOTS, EPOCH_SLOTS, LEVELS));
    assert_eq!(SSQ.grace_sub_windows + samasika::WINDOW, samasika::MEASURED_FROM);
    assert_eq!(StakeTable::default().root(), EMPTY[LEVELS]);
}

/// The table when an epoch began is what the next one is drawn with, whatever was staked since.
#[test]
fn epochs_are_drawn_with_an_old_table() {
    let mut p = People::new(3);
    p.stake(0, 3_000).unwrap();
    // The vault's ledger began with its opening, so the first table is empty: who wants to be in it opens the ledger later.
    let empty = Table { root: EMPTY[LEVELS], total: 0 };
    assert_eq!(table_at(&p.vault(), 0), Some(empty));
    let first = p.sound();
    p.l.warp(EPOCH_SLOTS);
    p.stake(1, 2_000).unwrap();
    let second = p.sound();
    p.l.warp(EPOCH_SLOTS);
    p.unstake(0, 3_000).unwrap();
    let third = p.sound();
    p.l.warp(2 * EPOCH_SLOTS);
    p.stake(2, 5_000).unwrap();
    let v = p.vault();
    assert_eq!([1, 2, 3, 4, 5].map(|e| table_at(&v, e)), [Some(first), Some(second), Some(third), Some(third), Some(p.sound())]);
    assert_eq!(table_at(&v, 0), None, "five epochs ago");
    assert_eq!((samasika::drawn_with(0), samasika::drawn_with(1), samasika::drawn_with(2)), (0, 0, 1));
}

/// A staker is away for many epochs while others' batches settle. What it signed before is no evidence, nor what others say it did, and it gets back all of it
/// (Lean `offline_or_ddosed_staker_never_slashed`).
#[test]
fn to_be_away_costs_nothing() {
    let mut p = People::new(2);
    p.stake(0, 3_000).unwrap();
    p.stake(1, 2_000).unwrap();
    let (me, instance) = (p.who[0].clone(), p.l.vault.to_bytes());
    let who = at(&me);
    let block = |by: &SigningKey, slot, digest| {
        let b = Block { instance, slot, digest };
        (b.to_bytes().to_vec(), by.sign(&b.to_bytes()).to_bytes())
    };
    let promise = |by: &SigningKey, slot, seq, digest| {
        let b = Preconf { instance, slot, seq, digest };
        (b.to_bytes().to_vec(), by.sign(&b.to_bytes()).to_bytes())
    };
    // It wins a slot, and so does somebody else, whose block goes on in the chain. Then it makes a promise that is kept, and is gone.
    let won = block(&me, 1, [0xAA; 32]);
    let first = p.batch();
    assert_ne!(first.digest(&H), [0xAA; 32]);
    let (s, cert) = tick(&p.w, &mut p.n, &p.l);
    let kept = promise(&me, s.header.tip.slot, 1, provable(&s.header).digest(&H));
    p.l.settle(&s.header, &cert, false).unwrap();
    for _ in 0..8 {
        p.l.warp(EPOCH_SLOTS);
        p.batch();
    }
    println!("{:?}, the least window has {} blocks", p.l.tip(), samasika::density(&p.vault()));

    let another = block(&p.who[1], 1, [0xBB; 32]);
    let refused = [
        vec![won.clone(), won.clone()],
        vec![won.clone(), block(&me, 2, [0xBB; 32])],
        vec![kept.clone(), kept.clone()],
        // A block and a promise of the same slot are not two of one kind.
        vec![block(&me, s.header.tip.slot, [0xCC; 32]), kept.clone()],
        vec![kept.clone()],
        // Of a number that is still to come.
        vec![promise(&me, 1_000_000, 1_000, [0xCC; 32])],
    ];
    for said in &refused {
        assert!(bad_state(p.l.convict(&who, said, &me, &[]), &[810, 812, 813, 821, 823]));
    }
    // One block is no evidence at all: not of a slot that another's block had.
    assert!(refused_with(&error_of(p.l.convict(&who, &[won.clone()], &me, &[])), "InvalidInstructionData", &[820]));
    // Another's signatures, against it; and its own against another.
    let by = p.who[1].clone();
    assert!(denied(p.l.convict(&who, &[another.clone(), block(&by, 1, [0xCC; 32])], &by, &[]), &[791]));
    let own = block(&me, 1, [0xDD; 32]);
    assert!(denied(p.l.convict(&at(&by), &[won.clone(), own], &me, &[]), &[791]));
    // A vault's evidence does not count in another.
    let elsewhere = |digest| {
        let b = Block { instance: [9; 32], slot: 1, digest };
        (b.to_bytes().to_vec(), me.sign(&b.to_bytes()).to_bytes())
    };
    assert!(denied(p.l.convict(&who, &[elsewhere([1; 32]), elsewhere([2; 32])], &me, &[]), &[793]));

    assert_eq!((p.of(0).unwrap().bonded, p.l.dregg(DREGG)), (3_000, SUPPLY));
    p.unstake(0, 3_000).unwrap();
    p.l.warp(OUT + EPOCH_SLOTS);
    p.release(0).unwrap();
    assert_eq!(p.l.dregg(purse(&me)), HAS);
}

/// Each thing that convicts: nine tenths of the staker's own stake burned, with what was on its way out, a tenth to whoever showed it, and everybody else's as it was
/// (Lean `slash_takes_its_own`, `slash_split`).
#[test]
fn what_a_staker_signed_costs_it_its_bond() {
    let mut p = People::new(5);
    let instance = p.l.vault.to_bytes();
    for i in 0..4 {
        p.stake(i, 2_000).unwrap();
    }
    p.unstake(1, 500).unwrap();
    // On its way out and at risk all the same.
    p.unstake(2, 2_000).unwrap();
    let settled = p.batch();
    let k = p.who.clone();
    let block = |by: usize, slot, digest| {
        let b = Block { instance, slot, digest: [digest; 32] };
        (b.to_bytes().to_vec(), k[by].sign(&b.to_bytes()).to_bytes())
    };
    let promise = |by: usize, slot, seq, digest| {
        let b = Preconf { instance, slot, seq, digest: [digest; 32] };
        (b.to_bytes().to_vec(), k[by].sign(&b.to_bytes()).to_bytes())
    };
    // Published data in which leaf 2 of the rows is not what the last of them says.
    let rows: Vec<[u8; 48]> = (0..4u64).map(|i| dsig_field::binmerkle::bin_hash_leaf(Default::default(), 0xD0, i, &[i as u8; 64])).collect();
    let node = |level, i, l: &[u8; 48], r: &[u8; 48]| dsig_field::binmerkle::bin_hash_node(Default::default(), 0xD0, level, i, l, r);
    let (left, right) = (node(1, 0, &rows[0], &rows[1]), node(1, 1, &rows[2], &rows[3]));
    let strip = |leaf| {
        let s = Strip { instance, slot: 1, tree: 0xD0, index: 2, root: node(2, 0, &left, &right), leaf };
        (s.to_bytes().to_vec(), k[3].sign(&s.to_bytes()).to_bytes())
    };
    let opening = [rows[2], rows[3], left];
    assert!(bad_state(p.l.convict(&at(&k[3]), &[strip(rows[2])], &k[3], opening.as_flattened()), &[833]), "a strip that is the header's");
    assert!(bad_state(p.l.convict(&at(&k[3]), &[strip(rows[1])], &k[3], [rows[0], rows[3], left].as_flattened()), &[835]), "shown by nothing");

    let cases: [(&str, usize, Vec<_>, Vec<_>); 4] = [
        ("two blocks for a slot", 0, vec![block(0, 5, 1), block(0, 5, 2)], vec![]),
        ("two promises for a number, in two slots", 1, vec![promise(1, 7, 3, 1), promise(1, 8, 3, 2)], vec![]),
        ("a broken promise", 2, vec![promise(2, settled.tip.slot, 0, 7)], vec![]),
        ("a false strip", 3, vec![strip(rows[1])], opening.to_vec()),
    ];
    let (mut supply, mut found) = (SUPPLY, 0);
    for (what, i, said, shown) in &cases {
        let others: Vec<_> = (0..4).filter(|j| j != i).map(|j| p.of(j)).collect();
        let done = p.l.convict(&at(&k[*i]), said, &k[*i], shown.as_flattened()).unwrap();
        println!("{what}: {} units", done.compute_units_consumed);
        (supply, found) = (supply - 1_800, found + 200);
        assert_eq!((p.l.dregg(DREGG), p.l.dregg(token_account(FINDER_TOKENS))), (supply, found), "{what}");
        assert_eq!((0..4).filter(|j| j != i).map(|j| p.of(j)).collect::<Vec<_>>(), others, "{what}: another's stake");
        let s = p.of(*i).unwrap();
        assert!(s.convicted && s.at_risk() == Some(0));
        p.sound();
        // Once, and it stakes no more with that key: what it signed stays evidence.
        assert!(bad_state(p.l.convict(&at(&k[*i]), said, &k[*i], shown.as_flattened()), &[844]));
        assert!(denied(p.stake(*i, 2_000), &[727]));
        assert!(bad_state(p.unstake(*i, 1), &[744]) && bad_state(p.release(*i), &[756]));
    }
    // The places are there for others.
    p.stake(4, 2_000).unwrap();
    assert_eq!(p.of(4).unwrap().place, 4);
    p.sound();
}

/// A batch of several blocks settles by whoever has it. L1 takes no slot that has not begun and no tip that blocks do not lead to, and works out the least window
/// itself (Lean `Checkpoint.span_exact`).
#[test]
fn anybody_settles_a_span() {
    let mut p = People::new(0);
    let on = |l: &L1, blocks: &[u64]| blocks.iter().fold(l.tip(), |t, s| t.block(*s).unwrap());
    // The next batch with the tip `tip`, by its certificate.
    let batch = |p: &mut People, tip: Tip| {
        let mut n = p.n.clone();
        let chain = n.chain;
        let mut a = n.propose(&p.w, Vec::new());
        a.act(Action::Tick).unwrap();
        let (s, _) = Settled::new(&p.w, &p.w.chains[&chain], &Place { tip, ..p.l.place() }, a.finish()).unwrap();
        (n, p.l.certificate(&s.header, &[0, 1, 2]), s.header)
    };
    const S: u64 = SUB_WINDOW_SLOTS;
    let now = 4 * S + 44;
    p.l.warp(now);
    let good = on(&p.l, &[3, S + 6, S + 7, 3 * S + 8, now]);
    let bad = [
        ("a slot to come", on(&p.l, &[3, S + 6, S + 7, 3 * S + 8, now + 1])),
        ("a block no count shows", Tip { length: good.length + 1, ..good }),
        ("a count of no block", Tip { length: good.length - 1, ..good }),
        ("no block", p.l.tip()),
    ];
    for (what, tip) in bad {
        let (_, cert, h) = batch(&mut p, tip);
        assert!(bad_state(p.l.settle_now(&h, &cert, false, &[]), &[464, 465, 622]), "{what}");
    }
    let (n, cert, h) = batch(&mut p, good);
    println!("a batch of five blocks: {} units", p.l.settle_now(&h, &cert, false, &[]).unwrap().compute_units_consumed);
    p.n = n;
    assert_eq!((p.l.tip(), p.l.tip().length, p.l.vault_u64(l1::V_SEQ)), (good, 6, 1));
    assert_eq!(samasika::density(&p.vault()), FULL_DENSITY, "no window is measured yet");

    // Five blocks in each of eight sub-windows, four of them in the first window that is measured; then one block so late that the last window before it has two of
    // the eight. The windows between are counted by nobody and known all the same.
    let first = samasika::MEASURED_FROM - 4;
    p.l.warp((first + 17) * S);
    let thick: Vec<u64> = (0..40).map(|i| (first + i / 5) * S + i % 5).collect();
    for (blocks, least) in [(thick, 20), (vec![(first + 16) * S], 10)] {
        let tip = on(&p.l, &blocks);
        let was = (p.l.tip(), samasika::density(&p.vault()));
        let (n, cert, h) = batch(&mut p, tip);
        println!("{} blocks: {} units", blocks.len(), p.l.settle_now(&h, &cert, false, &[]).unwrap().compute_units_consumed);
        p.n = n;
        assert_eq!(samasika::density(&p.vault()), least);
        assert_eq!(Some(samasika::density(&p.vault())), was.0.span(was.1, &tip));
    }
    p.l.warp(3_000 * S);
    p.batch();
    assert_eq!(samasika::density(&p.vault()), 0, "a window went by without a block");
    // A span whose blocks are in more sub-windows than are counted settles in parts.
    let slot = p.l.tip().slot;
    p.l.warp(24 * S);
    let tip = on(&p.l, &[slot + 1, slot + 23 * S]);
    let (_, cert, h) = batch(&mut p, tip);
    assert!(bad_state(p.l.settle_now(&h, &cert, false, &[]), &[465]));
}

/// The bytes of a transaction of these instructions with one signature.
fn size(l: &L1, ixs: &[L1Instruction]) -> usize {
    let config = v1::TransactionConfig::empty().with_compute_unit_limit(400_000).with_loaded_accounts_data_size_limit(64 << 20);
    let m = v1::Message::try_compile_with_config(&l.payer.pubkey(), ixs, l.svm.latest_blockhash(), config).unwrap();
    VersionedMessage::V1(m).serialize().len() + 64
}

/// The stakers certify a batch and it settles, by whoever has it; no other does. Of 9,000 staked, 0 has 3,000 behind it, a third of that another's, 1 has 3,000 and 3 has 2,000
/// (Lean `Finality.Table.Quorum`, `Certify.takes_is_certified`, `Certify.settles_as_certified`).
#[test]
fn stakers_certify_what_settles() {
    let mut p = People::certifying(4);
    p.stake(0, 2_000).unwrap();
    p.stake(1, 3_000).unwrap();
    println!("a stake behind another: {} units", p.back(2, 1_000, 0).unwrap().compute_units_consumed);
    p.stake(3, 2_000).unwrap();
    let early = p.last().then(&H, 1, [1; 32]).unwrap();
    assert!(bad_state(p.certify(&early, &[0, 1, 3]), &[782]), "before the ledger begins");
    p.l.warp(BEFORE + 5);
    assert_eq!((p.sound().total, p.of(0).unwrap().weight(), p.of(2).unwrap().weight()), (9_000, 3_000, 0));

    let (n, h, block, f) = p.proposed();
    let slot = f.slot;
    assert!(denied(p.settle(&h, &block), &[481]), "nobody certified it");
    // Two thirds is no quorum, and what is short of it is not made up by one that signs twice, one whose stake is behind another, or somebody without any.
    assert!(denied(p.certify(&f, &[0, 1]), &[778]) && denied(p.certify(&f, &[0, 1, 2]), &[778]) && denied(p.certify(&f, &[0, 1, 1]), &[763]) && denied(p.certify(&f, &[]), &[778]));
    let k = p.who.clone();
    let own = |p: &People, i: usize| p.l.staker(&at(&k[i]));
    let refused = |p: &mut People, f: &Final, keys: &[(&SigningKey, Pubkey)]| {
        let ixs = p.certificate(f, keys);
        error_of(p.l.send(&ixs, false))
    };
    let mut all = [0, 1, 3].map(|i| (&k[i], own(&p, i)));
    all.sort_by_key(|x| addr(x.0));
    let [a, b, c] = all;
    assert!(refused_with(&refused(&mut p, &f, &[b, a, c]), "MissingRequiredSignature", &[763]), "out of order");
    assert!(refused_with(&refused(&mut p, &f, &[a, (b.0, c.1), c]), "MissingRequiredSignature", &[767]), "another's account");
    let stranger = user(240);
    let nobody = p.l.staker(&at(&stranger));
    assert!(refused_with(&refused(&mut p, &f, &[a, b, c, (&stranger, nobody)]), "InvalidAccountData", &[702]));
    // Signatures of another statement.
    let [sigs, _] = p.certificate(&Final { digest: [9; 32], ..f }, &all);
    let [_, ix] = p.certificate(&f, &all);
    assert!(denied(p.l.send(&[sigs, ix], false), &[765]));
    // What does not follow the last statement, or is of a slot to come.
    for (what, g) in [
        ("another history", Final { before: [8; 32], ..f }),
        ("a number left out", Final { number: 2, ..f }),
        ("the genesis again", p.last()),
        ("a slot to come", Final { slot: slot + 10, ..f }),
        ("another vault", Final { instance: [8; 32], ..f }),
    ] {
        assert!(bad_state(p.certify(&g, &[0, 1, 3]), &[771, 772, 773, 775]), "{what}");
    }

    let ixs = p.certificate(&f, &all);
    println!("a certificate of 3: {} bytes, {} units", size(&p.l, &ixs), p.l.send(&ixs, false).unwrap().compute_units_consumed);
    assert_eq!((p.last(), finality::certified_at(&p.vault(), 0)), (f, Some(f.digest)));
    assert!(bad_state(p.certify(&f, &[0, 1, 3]), &[772]), "once");
    // Another batch of the number, with everything about it sound: not by itself, nor by a committee's word.
    p.l.warp(1);
    let (_, other, _, g) = p.proposed();
    assert_ne!(other.digest(&H), h.digest(&H));
    assert!(denied(p.settle(&other, &block), &[482]) && denied(p.settle(&h, &[7; 32]), &[482]));
    let cert = p.l.certificate(&other, &[0, 1, 2]);
    assert!(refused_with(&error_of(p.l.settle_now(&other, &cert, false, &[])), "InvalidInstructionData", &[480]));
    assert!(bad_state(p.certify(&Final { number: 1, before: f.before, ..g }, &[0, 1, 3]), &[772]), "a second statement of the number");
    // Certification goes ahead of settlement.
    let ahead = f.then(&H, slot + 1, [5; 32]).unwrap();
    p.certify(&ahead, &[0, 1, 3]).unwrap();
    let ix = p.l.settle_ix(&h, &block, false, &[]);
    println!("a batch the stakers certified: {} bytes, {} units", size(&p.l, std::slice::from_ref(&ix)), p.l.send(&[ix], false).unwrap().compute_units_consumed);
    p.n = n;
    assert_eq!((p.l.vault_u64(l1::V_SEQ), p.l.vault_32(l1::V_LAST_BATCH)), (1, h.leaves(&H)));
    assert_eq!(l1::settled_digest(&p.vault(), 0), Some(h.digest(&H)));
    // The next number was certified for another batch.
    p.l.warp(1);
    let (_, h, block, _) = p.proposed();
    assert!(denied(p.settle(&h, &block), &[482]));

    // No committee takes the vault, and a vault with one has no certificates.
    let next = Handoff { epoch: 1, ..p.l.roster };
    assert!(p.l.hand_off(&next, &next.to_bytes(), &[0, 1, 2]).is_err());
    let mut q = People::new(1);
    q.stake(0, 9_000).unwrap();
    q.l.warp(5);
    let f = q.last().then(&H, 3, [1; 32]).unwrap();
    assert!(denied(q.certify(&f, &[0]), &[781]) && denied(q.anew(), &[781]));
}

/// The table is the one that the block certified before is drawn with: a stake counts from there, and until it could have been paid back
/// (Lean `Certify.weight_at_start`, `slashable_while_certifying`).
#[test]
fn a_certificate_is_by_the_table_before() {
    let mut p = People::certifying(3);
    p.stake(0, 4_000).unwrap();
    p.back(2, 1_000, 0).unwrap();
    p.l.warp(BEFORE + 1);
    // Much more than all the others, after the epoch began; and 2 goes over to it.
    p.stake(1, 10_000).unwrap();
    p.back(2, 0, 1).unwrap();
    assert_eq!((p.of(0).unwrap().weight(), p.of(1).unwrap().weight(), p.sound().total), (4_000, 11_000, 16_000));
    let one = p.last().then(&H, 1, [1; 32]).unwrap();
    assert!(denied(p.certify(&one, &[1]), &[778]));
    p.certify(&one, &[0]).unwrap();
    // The table of epoch 0 certifies as long as the last certified block is of epoch 0 or 1, and until epoch 3 begins.
    p.l.warp(3 * EPOCH_SLOTS - 2);
    let begins = p.l.vault_u64(l1::V_GENESIS) + 3 * EPOCH_SLOTS;
    p.l.warp(begins - 1 - p.l.now());
    let two = one.then(&H, 2 * EPOCH_SLOTS + 7, [2; 32]).unwrap();
    assert!(denied(p.certify(&two, &[1]), &[778]) && bad_state(p.anew(), &[784]));
    // Whoever was in it and left at once is at risk for the whole window after that.
    assert_eq!(samasika::released_after(begins - 3 * EPOCH_SLOTS, 1, UNBOND_WINDOW, begins - 3 * EPOCH_SLOTS), begins + UNBOND_WINDOW);
    p.l.warp(1);
    assert!(bad_state(p.certify(&two, &[0]), &[777]), "its time is over");
    println!("the table anew: {} units", p.anew().unwrap().compute_units_consumed);
    assert_eq!((p.last(), finality::table_epoch(&p.vault())), (one, 2));
    assert!(bad_state(p.anew(), &[784]) && denied(p.certify(&two, &[0]), &[778]));
    p.certify(&two, &[1]).unwrap();
    assert_eq!((finality::certified_with(&two), finality::table_epoch(&p.vault())), (1, 2), "the later of the two goes on");
    let three = two.then(&H, 3 * EPOCH_SLOTS, [3; 32]).unwrap();
    p.certify(&three, &[1]).unwrap();
}

/// The staker `i` signed two statements after `before`, by the table of `epoch`: what is shown beside the signatures.
fn after(before: &Final, epoch: u64) -> Vec<u8> {
    [&before.to_bytes()[..], &epoch.to_le_bytes()].concat()
}

/// Two statements of one number take the bond of who signed them, and what stood behind it in the table it signed by. Nobody else loses anything: not who stood there before, or came later
/// (Lean `slash_takes_its_own`, `share_takes_it_all`, `offline_or_ddosed_staker_never_slashed`).
#[test]
fn two_statements_of_a_number() {
    let mut p = People::certifying(6);
    for i in [0, 1, 3] {
        p.stake(i, 2_000).unwrap();
    }
    // 2 stands behind 0 when the ledger begins, 4 does not any more, 5 not yet.
    p.back(2, 4_000, 0).unwrap();
    p.back(4, 1_000, 0).unwrap();
    p.back(4, 0, 1).unwrap();
    p.l.warp(BEFORE + 3);
    p.back(5, 1_500, 0).unwrap();
    // Neither moving nor taking out helps 2.
    p.back(2, 0, 3).unwrap();
    p.unstake(2, 1_000).unwrap();
    let k = p.who.clone();
    let g = p.last();
    let sign = |i: usize, f: Final| (f.to_bytes().to_vec(), k[i].sign(&f.to_bytes()).to_bytes());
    let (f, other) = (g.then(&H, 1, [1; 32]).unwrap(), g.then(&H, 2, [2; 32]).unwrap());
    let next = f.then(&H, 2, [3; 32]).unwrap();
    let who = at(&k[0]);
    // What a staker on the rules signs: one statement a number, however often.
    for said in [vec![sign(0, f), sign(0, f)], vec![sign(0, f), sign(0, next)]] {
        assert!(bad_state(p.l.convict(&who, &said, &k[0], &[]), &[814]) && bad_state(p.l.convict(&who, &said, &k[0], &after(&g, 0)), &[806, 807]));
    }
    assert!(denied(p.l.convict(&who, &[sign(0, f), sign(0, Final { instance: [9; 32], ..other })], &k[0], &[]), &[793]));
    assert!(denied(p.l.convict(&who, &[sign(1, f), sign(1, other)], &k[1], &[]), &[791]));

    // 0 is convicted of less first, by a friend. That takes its own, and spares nobody.
    let said = [sign(0, f), sign(0, other)];
    let others: Vec<_> = (1..6).map(|i| p.of(i)).collect();
    println!("two statements of a number: {} units", p.l.convict(&who, &said, &k[0], &[]).unwrap().compute_units_consumed);
    assert_eq!((p.l.dregg(DREGG), p.l.dregg(token_account(FINDER_TOKENS))), (SUPPLY - 1_800, 200));
    assert_eq!((1..6).map(|i| p.of(i)).collect::<Vec<_>>(), others);
    assert!(p.of(0).unwrap().convicted && p.of(0).unwrap().weight_at(0) == Some(0));
    // It had 6,000 of 12,000 behind it, and 1 has 3,000 of the rest: half, whatever 0 signs.
    assert_eq!(samasika::left_at(&p.vault(), 0), Some(6_000));
    assert!(denied(p.certify(&f, &[0, 1]), &[778]), "what stood behind it counts for nothing");
    assert!(bad_state(p.l.share(&at(&k[2]), &who), &[852]), "by no table so far");
    // By a table that does not measure what follows the genesis, or with another statement before, or two that do not follow it.
    assert!(bad_state(p.l.convict(&who, &said, &k[0], &[]), &[844]));
    assert!(bad_state(p.l.convict(&who, &said, &k[0], &after(&g, 1)), &[803]) && bad_state(p.l.convict(&who, &said, &k[0], &after(&f, 0)), &[806]));
    let apart = [sign(0, f), sign(0, Final { before: [7; 32], ..other })];
    assert!(bad_state(p.l.convict(&who, &apart, &k[0], &after(&g, 0)), &[806]));
    println!("by which table: {} units", p.l.convict(&who, &said, &k[0], &after(&g, 0)).unwrap().compute_units_consumed);
    assert!(bad_state(p.l.convict(&who, &said, &k[0], &after(&g, 0)), &[848]), "once");
    assert_eq!((p.l.dregg(DREGG), (1..6).map(|i| p.of(i)).collect::<Vec<_>>()), (SUPPLY - 1_800, others));

    // 2 cannot do anything with its stake before, nor hide whom it stood behind.
    assert!(bad_state(p.unstake(2, 500), &[710]) && bad_state(p.back(2, 100, 1), &[710]));
    let hidden = {
        let (me, key) = (at(&k[2]), pair(&k[2]));
        let mut a = vec![AccountMeta::new(me, true), rw(p.l.vault), rw(p.l.staker(&me)), rw(p.l.holder(&me))];
        a.extend(p.l.pages(p.l.place_of(&me)));
        let ix = p.l.ix(a, [&[l1::STAKER_UNBOND][..], &500u64.to_le_bytes()].concat());
        error_of(p.l.send_by(&key, &[ix]))
    };
    assert!(refused_with(&hidden, "InvalidInstructionData", &[708]));
    // Whoever did not stand there then owes nothing, and goes on with its stake.
    for i in [1, 3, 4, 5] {
        assert!(bad_state(p.l.share(&at(&k[i]), &who), &[852]), "{i}");
    }
    let spared = [1, 4, 5].map(|i| p.of(i));
    println!("a share of a conviction: {} units", p.l.share(&at(&k[2]), &who).unwrap().compute_units_consumed);
    assert_eq!((p.l.dregg(DREGG), p.l.dregg(token_account(FINDER_TOKENS))), (SUPPLY - 1_800 - 3_600, 200 + 400));
    assert_eq!([1, 4, 5].map(|i| p.of(i)), spared);
    assert_eq!((p.of(2).unwrap().at_risk(), p.of(3).unwrap().weight(), p.sound().total), (Some(0), 2_000, BOND + 2_000 + 2_000 + 1_000 + 1_500));
    assert!(bad_state(p.l.share(&at(&k[2]), &who), &[852]), "once");
    p.unstake(5, 600).unwrap_err();
    p.unstake(5, 1_500).unwrap();
    p.back(4, 100, 3).unwrap();
    // 2 may stake again, or have its account closed when its time is over.
    p.back(2, 1_200, 1).unwrap();
    p.unstake(2, 1_200).unwrap();
    assert!(bad_state(p.release(2), &[758]));
    p.l.warp(OUT + EPOCH_SLOTS);
    p.release(2).unwrap();
    p.release(5).unwrap();
    assert_eq!((p.l.dregg(purse(&k[2])), p.l.dregg(purse(&k[5])), p.of(2)), (HAS - 4_000, HAS, None));
    p.sound();
}

/// A table has its time: evidence by it shares a conviction for the window after the last certificate it could be used for, and then what stood behind takes no part in it. The table that was taken up later
/// has its own (Lean `slashable_while_certifying`).
#[test]
fn a_conviction_is_shared_in_time() {
    let mut p = People::certifying(4);
    p.stake(0, 2_000).unwrap();
    p.stake(1, 1_000).unwrap();
    p.back(2, 4_000, 0).unwrap();
    p.l.warp(BEFORE + 1);
    p.back(3, 3_000, 0).unwrap();
    let genesis = p.l.vault_u64(l1::V_GENESIS);
    // 2 leaves 0 right after the table was taken down.
    p.back(2, 0, 1).unwrap();
    p.l.warp(genesis + 3 * EPOCH_SLOTS - p.l.now());
    p.anew().unwrap();
    let (g, k) = (p.last(), p.who.clone());
    let sign = |f: Final| (f.to_bytes().to_vec(), k[0].sign(&f.to_bytes()).to_bytes());
    let said = [sign(g.then(&H, 1, [1; 32]).unwrap()), sign(g.then(&H, 2, [2; 32]).unwrap())];
    let who = at(&k[0]);
    let last = finality::liable_until(genesis, 1, UNBOND_WINDOW, 0);
    assert_eq!(last, genesis + 3 * EPOCH_SLOTS + UNBOND_WINDOW);
    p.l.warp(last + 1 - p.l.now());
    assert!(bad_state(p.l.convict(&who, &said, &k[0], &after(&g, 0)), &[809]), "a slot too late");
    p.l.convict(&who, &said, &k[0], &after(&g, 2)).unwrap();
    assert!(bad_state(p.l.share(&at(&k[2]), &who), &[852]), "it stood there by the first table alone");
    p.unstake(2, 4_000).unwrap();
    // 3 was there by the second, and stays to be found however late.
    p.l.warp(9 * EPOCH_SLOTS);
    assert!(bad_state(p.unstake(3, 3_000), &[710]));
    p.l.share(&at(&k[3]), &who).unwrap();
    assert_eq!(p.l.dregg(DREGG), SUPPLY - 9 * (2_000 + 3_000) / 10);
    // Nothing is left of its stake: its account closes after its time.
    assert!(bad_state(p.release(3), &[758]));
    p.l.warp(OUT + EPOCH_SLOTS);
    p.release(3).unwrap();
    p.release(2).unwrap();
    assert_eq!((p.of(3), p.l.dregg(purse(&k[3])), p.l.dregg(purse(&k[2]))), (None, HAS - 3_000, HAS));
    assert_eq!(p.sound().total, BOND + 1_000);
}

/// A third of the stake is convicted, and the rest certify the next statement by the same table: they are measured against what is left of it, and need two thirds of that. The lottery's table is as it was
/// (Lean `takes_is_certified`, `conflict_costs_a_third`).
#[test]
fn the_rest_certify_without_the_convicted() {
    let mut p = People::certifying(6);
    // 0 has 3,000 of 9,000 behind it, a third of that another's.
    for (i, n) in [(0, 2_000), (1, 3_000), (3, 1_000), (4, 1_000)] {
        p.stake(i, n).unwrap();
    }
    p.back(2, 1_000, 0).unwrap();
    p.l.warp(BEFORE + 3);
    let (k, g) = (p.who.clone(), p.last());
    let left = |p: &People, e| samasika::left_at(&p.vault(), e).unwrap();
    let one = g.then(&H, 1, [1; 32]).unwrap();
    assert_eq!((p.sound().total, left(&p, 0)), (9_000, 9_000));
    assert!(denied(p.certify(&one, &[1, 3, 4]), &[778]), "5,000 of 9,000");
    let guilty = |by: usize, before: &Final| [[8; 32], [9; 32]].map(|d| {
        let f = before.then(&H, before.slot + 1, d).unwrap();
        (f.to_bytes().to_vec(), k[by].sign(&f.to_bytes()).to_bytes())
    });
    println!("a third is convicted: {} units", p.l.convict(&at(&k[0]), &guilty(0, &g), &k[0], &after(&g, 0)).unwrap().compute_units_consumed);
    let drawn = table_at(&p.vault(), 0).unwrap();
    assert_eq!((drawn.total, left(&p, 0)), (9_000, 6_000), "slots are drawn with the whole table");
    assert!(denied(p.certify(&one, &[1, 3]), &[778]), "two thirds of the rest");
    assert!(denied(p.certify(&one, &[0, 1, 3]), &[778]), "the convicted staker's signature adds nothing");
    println!("the rest certify: {} units", p.certify(&one, &[1, 3, 4]).unwrap().compute_units_consumed);
    // What stood behind it is taken, which was counted with it.
    p.l.share(&at(&k[2]), &at(&k[0])).unwrap();
    assert_eq!(left(&p, 0), 6_000);

    // A later table has none of its stake, and what is convicted since leaves that one too, and the one before.
    let genesis = p.l.vault_u64(l1::V_GENESIS);
    p.l.warp(genesis + 3 * EPOCH_SLOTS - p.l.now());
    p.anew().unwrap();
    assert_eq!((finality::table_epoch(&p.vault()), left(&p, 2), left(&p, 0)), (2, 6_000, 6_000));
    let two = one.then(&H, 5, [2; 32]).unwrap();
    assert!(denied(p.certify(&two, &[1, 3]), &[778]));
    // By signatures that name no table: a conviction all the same.
    p.l.convict(&at(&k[4]), &guilty(4, &one), &k[4], &[]).unwrap();
    assert_eq!([0, 1, 2, 3].map(|e| left(&p, e)), [5_000; 4]);
    assert_eq!([0, 1, 2, 3].map(|e| table_at(&p.vault(), e).unwrap().total), [9_000, 6_000, 6_000, 6_000]);
    p.certify(&two, &[1, 3]).unwrap();
    assert_eq!(p.last(), two);
    // An epoch that begins later starts with nobody convicted since.
    p.l.warp(2 * EPOCH_SLOTS);
    p.stake(5, 1_000).unwrap();
    assert_eq!([2, 3, 4, 5].map(|e| left(&p, e)), [5_000; 4]);
    assert_eq!(p.sound().total, 6_000);
}

/// Who stands behind a staker that is convicted, or has left, waits for nothing (Lean `Certify.nobody_is_held`).
#[test]
fn nobody_is_held_by_whom_it_stands_behind() {
    let mut p = People::certifying(4);
    for i in [0, 1, 3] {
        p.stake(i, 2_000).unwrap();
    }
    p.l.warp(BEFORE + 3);
    p.back(2, 4_000, 0).unwrap();
    let k = p.who.clone();
    let (f, other) = (p.last().then(&H, 1, [1; 32]).unwrap(), p.last().then(&H, 2, [2; 32]).unwrap());
    let sign = |f: Final| (f.to_bytes().to_vec(), k[0].sign(&f.to_bytes()).to_bytes());
    p.l.convict(&at(&k[0]), &[sign(f), sign(other)], &k[0], &after(&p.last(), 0)).unwrap();
    // 2 adds, takes out and moves, and may not name the convicted one again.
    assert!(denied(p.back(2, 100, 0), &[737]));
    p.unstake(2, 1_000).unwrap();
    p.back(2, 500, 1).unwrap();
    assert_eq!((p.of(1).unwrap().weight(), p.of(2).unwrap().bonded, p.sound().total), (5_500, 3_500, BOND + 2_000 + 3_500 + 2_000));
    // 1 leaves for good while 2 stands behind it. Its weight goes with its stake, its account with the release.
    p.unstake(1, 2_000).unwrap();
    assert_eq!((p.of(1).unwrap().behind, p.of(1).unwrap().weight()), (3_500, 0));
    p.l.warp(OUT + EPOCH_SLOTS);
    p.release(1).unwrap();
    assert!(p.of(1).is_none());
    p.unstake(2, 500).unwrap();
    // It comes back under its key, and has behind it what it brings.
    p.stake(1, 1_500).unwrap();
    assert_eq!((p.of(1).unwrap().weight(), p.of(1).unwrap().weight_at(1)), (1_500, Some(0)));
    p.unstake(2, 500).unwrap();
    assert_eq!(p.of(1).unwrap().weight(), 1_500);
    p.back(2, 0, 3).unwrap();
    assert_eq!(p.of(3).unwrap().weight(), 2_000 + 2_500);
    p.l.warp(OUT + EPOCH_SLOTS);
    p.release(2).unwrap();
    p.unstake(2, 2_500).unwrap();
    assert_eq!((p.of(3).unwrap().weight(), p.sound().total), (2_000, BOND + 1_500 + 2_000));
}

/// As many signers as a transaction of 4,096 bytes takes.
#[test]
fn a_certificate_of_many() {
    const N: usize = 32;
    let mut p = People::certifying(N as u8);
    for i in 0..N {
        p.stake(i, 1_000 + i as u64).unwrap();
    }
    p.l.warp(BEFORE + 3);
    let f = p.last().then(&H, 1, [1; 32]).unwrap();
    let k = p.who.clone();
    let mut keys: Vec<_> = k.iter().map(|k| (k, p.l.staker(&at(k)))).collect();
    keys.sort_by_key(|x| addr(x.0));
    let most = (1..=N).take_while(|n| size(&p.l, &p.certificate(&f, &keys[..*n])) <= 4_096).last().unwrap();
    println!("signers in one transaction: {most}");
    let ixs = p.certificate(&f, &keys[..most]);
    println!("a certificate of {most}: {} bytes, {} units", size(&p.l, &ixs), p.l.send(&ixs, false).unwrap().compute_units_consumed);
}
