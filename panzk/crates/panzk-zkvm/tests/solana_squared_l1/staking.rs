// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stakers on L1 (Lean `PanZk.Zkvm.Samasika.Slashing` and `Checkpoint`): none waits for another, being away costs nothing, what a staker signed costs it its bond and
//! nobody else's, and whoever has a batch settles it.
use super::*;
use panzk_zkvm::solana_squared::samasika::{SSQ, STAKE_DEPTH, StakeTable, VrfPublicKey};
use samasika::{EMPTY, EPOCH_SLOTS, FULL_DENSITY, LEVELS, SUB_WINDOW_SLOTS, Table, table, table_at};

const HAS: u64 = 10_000;
const SUPPLY: u64 = 1_000_000;
/// The slots an epoch is drawn with a stake that left the table in the first one, and then those that it stays at risk.
const OUT: u64 = 2 * EPOCH_SLOTS + UNBOND_WINDOW;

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
        let (w, node, mut l) = plain();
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

    /// The next batch, whose last block is in the slot that has begun, settled by the payer, who has staked nothing.
    fn batch(&mut self) -> Header {
        let (s, cert) = tick(&self.w, &mut self.n, &self.l);
        self.l.settle(&s.header, &cert, false).unwrap();
        s.header
    }
}

/// One staker takes its stake out and is not heard of again. The others stake, add and take out all the same, and anybody pays it back when its time is over
/// (Lean `others_do_not_matter`, `released_by_anyone`).
#[test]
fn nobody_waits_for_a_staker() {
    let mut p = People::new(4);
    println!("a first stake: {} units", p.stake(0, 3_000).unwrap().compute_units_consumed);
    println!("a second: {} units", p.stake(1, 2_000).unwrap().compute_units_consumed);
    assert_eq!(p.sound().total, BOND + 5_000);
    assert!(bad_state(p.stake(2, BOND - 1)), "less than the least");
    assert!(bad_state(p.unstake(1, 1_001)) && bad_state(p.unstake(1, 0)) && bad_state(p.unstake(1, 2_001)));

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
    assert!(bad_state(p.l.release(&operator.pubkey(), token_account(OPERATOR_TOKENS))));
    p.l.warp(1);
    assert!(denied(p.l.release(&operator.pubkey(), token_account(FINDER_TOKENS))));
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
    assert!(bad_state(p.release(2)));
    // One that has nothing staked may still say where it goes, and with what key it is drawn; not another for it.
    p.stake(2, 0).unwrap();
    let thief = pair(&p.who[3]);
    let accounts = {
        let me = at(&p.who[2]);
        let mut a = vec![AccountMeta::new(thief.pubkey(), true), rw(p.l.vault), rw(p.l.staker(&me)), rw(purse(&p.who[3])), ro(purse(&p.who[3])), rw(token_account(BOND_ACCOUNT)), ro(Pubkey::new_from_array(TOKEN)), ro(Pubkey::default())];
        a.extend(p.l.pages(p.l.place_of(&me)));
        a
    };
    let ix = p.l.ix(accounts, [&[l1::STAKER_BOND][..], &[0; 40]].concat());
    assert!(denied(p.l.send_by(&thief, &[ix])));
    p.l.warp(3 * EPOCH_SLOTS);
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
    let kept = promise(&me, s.header.tip.slot, 1, s.header.digest(&H));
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
        assert!(bad_state(p.l.convict(&who, said, &me, &[])));
    }
    // One block is no evidence at all: not of a slot that another's block had.
    assert!(error_of(p.l.convict(&who, &[won.clone()], &me, &[])).contains("InvalidInstructionData"));
    // Another's signatures, against it; and its own against another.
    let by = p.who[1].clone();
    assert!(denied(p.l.convict(&who, &[another.clone(), block(&by, 1, [0xCC; 32])], &by, &[])));
    let own = block(&me, 1, [0xDD; 32]);
    assert!(denied(p.l.convict(&at(&by), &[won.clone(), own], &me, &[])));
    // A vault's evidence does not count in another.
    let elsewhere = |digest| {
        let b = Block { instance: [9; 32], slot: 1, digest };
        (b.to_bytes().to_vec(), me.sign(&b.to_bytes()).to_bytes())
    };
    assert!(denied(p.l.convict(&who, &[elsewhere([1; 32]), elsewhere([2; 32])], &me, &[])));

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
    assert!(bad_state(p.l.convict(&at(&k[3]), &[strip(rows[2])], &k[3], &opening)), "a strip that is the header's");
    assert!(bad_state(p.l.convict(&at(&k[3]), &[strip(rows[1])], &k[3], &[rows[0], rows[3], left])), "shown by nothing");

    let cases: [(&str, usize, Vec<_>, Vec<_>); 4] = [
        ("two blocks for a slot", 0, vec![block(0, 5, 1), block(0, 5, 2)], vec![]),
        ("two promises for a number, in two slots", 1, vec![promise(1, 7, 3, 1), promise(1, 8, 3, 2)], vec![]),
        ("a broken promise", 2, vec![promise(2, settled.tip.slot, 0, 7)], vec![]),
        ("a false strip", 3, vec![strip(rows[1])], opening.to_vec()),
    ];
    let (mut supply, mut found) = (SUPPLY, 0);
    for (what, i, said, shown) in &cases {
        let others: Vec<_> = (0..4).filter(|j| j != i).map(|j| p.of(j)).collect();
        let done = p.l.convict(&at(&k[*i]), said, &k[*i], shown).unwrap();
        println!("{what}: {} units", done.compute_units_consumed);
        (supply, found) = (supply - 1_800, found + 200);
        assert_eq!((p.l.dregg(DREGG), p.l.dregg(token_account(FINDER_TOKENS))), (supply, found), "{what}");
        assert_eq!((0..4).filter(|j| j != i).map(|j| p.of(j)).collect::<Vec<_>>(), others, "{what}: another's stake");
        let s = p.of(*i).unwrap();
        assert!(s.convicted && s.at_risk() == Some(0));
        p.sound();
        // Once, and it stakes no more with that key: what it signed stays evidence.
        assert!(bad_state(p.l.convict(&at(&k[*i]), said, &k[*i], shown)));
        assert!(denied(p.stake(*i, 2_000)));
        assert!(bad_state(p.unstake(*i, 1)) && bad_state(p.release(*i)));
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
        assert!(bad_state(p.l.settle_now(&h, &cert, false, &[])), "{what}");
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
    assert!(bad_state(p.l.settle_now(&h, &cert, false, &[])));
}
