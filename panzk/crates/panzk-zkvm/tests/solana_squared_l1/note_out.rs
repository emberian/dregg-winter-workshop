// SPDX-License-Identifier: AGPL-3.0-or-later
//! A note of a shielded account leaves a vault whose committee is gone (Lean `PanZk.Zkvm.ShieldedFrozenExit`, `Moves.note`): its owner proves a spend for the slab
//! verifier program that the account's key names, the vault reads the settled state in a run, and pays on that program's receipt. Both programs are the built ones
//! (`DSIG_SOLANA_SBF_SO` names the verifier's), and the proofs are made here. The vault may be the Rust program or the one that Lean writes (`SOLANA_SQUARED_SBF_SO`): the test is one for both.
use super::*;
use dreggference_wire::pool5::DrgPool5Note;
use dreggference_wire::pool5_banked::{BankedCircuit, banked_sbf_vk};
use dsig_solana_wire::note_out::{self, Refused as No};
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::wprg::VkView;
use panzk_zkvm::solana_squared::shielded_amm::{Leaving, Opening as Named, Owned, Shielded, ShieldedKey, WayOut, note_asset, owner_of};

/// Where the slab verifier program is.
const VERIFIER: Pubkey = Pubkey::new_from_array([98; 32]);
const NOTES: Address = [0xC5; 32];
const TIER: u8 = 1;

/// Whether the program refused with this error: `rust` is what the Rust program says, and `checks` are those of the program that Lean writes
/// (`SolanaLift.Shown.Notes.Leaving`), whose error is the number of the check that failed and one.
fn says(r: &TransactionResult, rust: &str, checks: &[u32]) -> bool {
    r.as_ref().is_err_and(|e| {
        let said = format!("{:?}", e.err);
        let ok = said.ends_with(&format!(", {rust})")) || checks.iter().any(|c| said.ends_with(&format!(", Custom({}))", c + 1)));
        if !ok {
            println!("refused with {said}, not {rust} or a check of {checks:?}");
        }
        ok
    })
}

/// Whether the program refused for this reason.
fn no(r: &TransactionResult, why: No) -> bool {
    let checks: &[u32] = match why {
        No::Ledger => &[1002],
        No::Receipt => &[1063],
        No::Order => &[1064],
        // Outside the gap that is shown, or a gap of another tree.
        No::Spent => &[971, 1042],
        No::Amount => &[1066],
        why => panic!("{why:?} is not asked here"),
    };
    says(r, &format!("Custom({})", why as u32), checks)
}

fn units(r: TransactionResult) -> u64 {
    r.unwrap_or_else(|e| panic!("{:?}: {:?}", e.err, e.meta.logs)).compute_units_consumed
}

impl L1 {
    fn verifier(accounts: Vec<AccountMeta>, data: Vec<u8>) -> L1Instruction {
        L1Instruction { program_id: VERIFIER, accounts, data }
    }

    /// Seal the spend circuit's key in the verifier program: its account, under the digest that a shielded key names.
    fn seal_spend_key(&mut self) -> Pubkey {
        let (payload, digest) = banked_sbf_vk(BankedCircuit::Spend, 12).unwrap();
        self.seal_note_key(&payload, &digest)
    }

    fn seal_note_key(&mut self, payload: &[u8], digest: &[u8; 32]) -> Pubkey {
        let (payer, salt) = (self.payer.pubkey(), [0x5A; 32]);
        let account = Pubkey::find_program_address(&[wire::VK_SEED, payer.as_ref(), &salt], &VERIFIER).0;
        let signer = AccountMeta::new(payer, true);
        let init = [&[wire::OP_INIT_VK][..], &salt, &(payload.len() as u32).to_le_bytes()].concat();
        self.send(&[Self::verifier(vec![signer.clone(), rw(account), ro(Pubkey::default())], init)], false).unwrap();
        for (i, chunk) in payload.chunks(CHUNK).enumerate() {
            let data = [&[wire::OP_WRITE_VK][..], &((i * CHUNK) as u32).to_le_bytes(), chunk].concat();
            self.send(&[Self::verifier(vec![signer.clone(), rw(account)], data)], false).unwrap();
        }
        // The lowering of the circuit is checked a part a call.
        let mut calls = 0;
        while self.svm.get_account(&account).unwrap().data[wire::VK_PHASE] != wire::PHASE_FROZEN {
            self.send_in(&[Self::verifier(vec![signer.clone(), rw(account)], vec![wire::OP_FREEZE_VK])], false, 1_400_000).unwrap();
            calls += 1;
        }
        assert_eq!(self.svm.get_account(&account).unwrap().data[wire::VK_DIGEST..wire::VK_PHASE], digest[..]);
        println!("the withdrawal circuit's key: {} bytes, sealed in {calls} calls", payload.len());
        account
    }

    /// Stage a proof in the verifier program, and have it checked: the stage, which its writer alone can spend.
    fn stage_proof(&mut self, vk: Pubkey, salt: u8, proved: &ProvedSlab) -> Pubkey {
        self.stage_with_key(vk, salt, proved, banked_sbf_vk(BankedCircuit::Spend, 12).unwrap().0)
    }

    fn stage_with_key(&mut self, vk: Pubkey, salt: u8, proved: &ProvedSlab, key: &[u8]) -> Pubkey {
        let (payer, salt, proof) = (self.payer.pubkey(), [salt; 32], &proved.proof_bytes);
        let stage = Pubkey::find_program_address(&[wire::STAGE_SEED, payer.as_ref(), &salt], &VERIFIER).0;
        let signer = AccountMeta::new(payer, true);
        let init = [&[wire::OP_INIT_STAGE][..], &salt, &proved.statements_root, &1u16.to_le_bytes(), &[TIER], &(proof.len() as u32).to_le_bytes()].concat();
        self.send(&[Self::verifier(vec![signer.clone(), ro(vk), rw(stage), ro(Pubkey::default())], init)], false).unwrap();
        // The stage has the verifier's state before the proof and its scratch after, and grows a step a call.
        let tail = VkView::parse(key).unwrap().wprg.scratch_tail_bytes_for_tier(TIER);
        let size = wire::slab_stage_size(TIER, 0, proof.len(), tail).unwrap();
        while self.svm.get_account(&stage).unwrap().data.len() < size {
            self.send(&[Self::verifier(vec![signer.clone(), rw(stage)], vec![wire::OP_WRITE_STAGE, 0, 0, 0, 0])], false).unwrap();
        }
        for (i, chunk) in proof.chunks(CHUNK).enumerate() {
            let data = [&[wire::OP_WRITE_STAGE][..], &((i * CHUNK) as u32).to_le_bytes(), chunk].concat();
            self.send(&[Self::verifier(vec![signer.clone(), rw(stage)], data)], false).unwrap();
        }
        self.send_in(&[Self::verifier(vec![signer, ro(vk), rw(stage)], vec![wire::OP_FREEZE_STAGE])], false, 1_400_000).unwrap();
        let crank = [&[wire::OP_VERIFY_CRANK, u8::MAX][..], &(dsig_solana_wire::meter::METER.budget as u32).to_le_bytes()].concat();
        let (mut calls, mut most) = (0, 0);
        while self.svm.get_account(&stage).unwrap().data[wire::STAGE_PHASE] != wire::PHASE_VERIFIED {
            most = most.max(units(self.send_in(&[Self::verifier(vec![ro(vk), rw(stage)], crank.clone())], false, 1_400_000)));
            calls += 1;
            assert!(calls < 256, "a proof that is not checked");
        }
        println!("a withdrawal proof: {} bytes, checked in {calls} calls of at most {most} CU", proof.len());
        stage
    }

    fn note_run(&self, salt: u64) -> Pubkey {
        Pubkey::find_program_address(&[note_out::RUN_SEED, self.vault.as_ref(), &self.payer.pubkey().to_bytes(), &salt.to_le_bytes()], &PROGRAM).0
    }

    /// Begin a run with a spend, the account's key and its record.
    fn note_open(&mut self, salt: u64, begun: &[u8]) -> TransactionResult {
        self.open_with_op(note_out::OPEN, salt, begun)
    }

    fn open_with_op(&mut self, op: u8, salt: u64, begun: &[u8]) -> TransactionResult {
        let accounts = vec![AccountMeta::new(self.payer.pubkey(), true), ro(self.vault), rw(self.note_run(salt)), ro(Pubkey::default())];
        self.send_in(&[self.ix(accounts, [&[op][..], &salt.to_le_bytes(), begun].concat())], false, 1_400_000)
    }

    /// An item is in the transaction, or, when it has no room for it, in an account.
    fn note_item(&mut self, salt: u64, item: &[u8]) -> TransactionResult {
        let mut accounts = vec![AccountMeta::new(self.payer.pubkey(), true), rw(self.note_run(salt))];
        if item.len() <= 3_000 {
            return self.send_in(&[self.ix(accounts, [&[note_out::ITEMS, 0][..], item].concat())], false, 1_400_000);
        }
        let from = Pubkey::new_from_array([0xF7; 32]);
        let lamports = self.svm.minimum_balance_for_rent_exemption(item.len());
        self.svm.set_account(from, SvmAccount { lamports, data: item.to_vec(), owner: Pubkey::default(), executable: false, rent_epoch: u64::MAX }).unwrap();
        accounts.push(ro(from));
        self.send_in(&[self.ix(accounts, [&[note_out::ITEMS, 1][..], &0u32.to_le_bytes(), &(item.len() as u32).to_le_bytes()].concat())], false, 1_400_000)
    }

    /// A run that reads all of `items`: the units of each call, the first of them the opening.
    fn note_read(&mut self, salt: u64, begun: &[u8], items: &[Vec<u8>]) -> Vec<u64> {
        let mut spent = vec![units(self.note_open(salt, begun))];
        spent.extend(items.iter().map(|i| units(self.note_item(salt, i))));
        spent
    }

    /// Pay by the run `salt` and the checked proof in `stage`.
    fn note_pay(&mut self, salt: u64, account: &Address, to: Address, nfs: &[[u8; 32]; 2], stage: Pubkey) -> TransactionResult {
        let at = |seed: &[u8], last: &[u8]| Pubkey::find_program_address(&[seed, self.vault.as_ref(), account, last], &PROGRAM).0;
        let went = Pubkey::find_program_address(&[l1::WENT_SEED, self.vault.as_ref(), account], &PROGRAM).0;
        let accounts = vec![
            AccountMeta::new(self.payer.pubkey(), true), rw(self.vault), ro(self.note_run(salt)), rw(went), rw(Pubkey::new_from_array(to)),
            rw(at(note_out::MARK_SEED, &nfs[0])), rw(at(note_out::MARK_SEED, &nfs[1])), ro(Pubkey::default()), ro(VERIFIER), rw(stage),
        ];
        self.send_in(&[self.ix(accounts, vec![note_out::OUT])], false, 400_000)
    }
}

/// Start with an authenticated account in genesis. Prove and settle a batch funding its port.
fn funded_port(chain: &mut Child, key: ShieldedKey, s: &Shielded, held: u64) -> (L1, Address, Address, Vec<u8>) {
    let address = root_of(&NOTES);
    let mut accounts: Vec<(Root, Account)> = chain.ledger.accounts().map(|(k, a)| (*k, a.clone())).collect();
    accounts.push((address, step::account(&step::claims::vk_of(&VkDesc::Shielded(key)), &s.commitment())));
    chain.ledger = StepLedger::genesis(accounts, &[]).unwrap();
    let genesis = chain.ledger.clone();
    // What the port has comes in by a batch that settles by its proof: the vault has the name of the instance and of the proof's key.
    let mut b = chain.batch();
    b.deposit(address, held).unwrap();
    let (counts, programs) = room("small");
    let (proof, last) = b.prove_l1(Opening1::COMMON, &counts, [5; 32]).unwrap();
    let digest = H.keccak256(&[&[0xFF; 4][..], machine::bytes(&proof.key(&programs).unwrap())].concat());
    let mut l = L1::open_with(&genesis.commitment(), step_name(chain, &[digest]));
    l.svm.airdrop(&l.payer.pubkey(), 1_000_000_000_000).unwrap();
    let so = std::env::var_os("DSIG_SOLANA_SBF_SO").map_or_else(|| root().join("dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"), Into::into);
    l.svm.add_program(VERIFIER, &std::fs::read(&so).unwrap_or_else(|e| panic!("{}: {e}", so.display()))).unwrap();
    l.deposit(held, at(&address));
    let (key_there, words) = (l.seal(&proof, &programs), proof.words().unwrap());
    let (check, _) = l.upload(&key_there, &words, 50);
    l.check(&key_there, check, &words).unwrap();
    l.tell(check, &[entry(address, held)], &[], &[digest]).unwrap();
    let h = Header { inbox: 1, ..header_of(&l, &genesis.commitment(), last.commitment(), &[]) };
    l.settle_with(&h, &l.certificate(&h, &[0, 1, 2]), true, &[check]).unwrap();
    let record = last.escape(&address, wind_out::ONE_TIME).unwrap()[1..].to_vec();
    (l, digest, dsig_solana_wire::ledger_run::bytes(&address), record)
}

/// Three owners have notes of lamports in a shielded account, one of them spent before the last settlement. The vault is frozen. The first owner leaves with her note,
/// and nobody leaves by it again; the spent one is refused where its block has it; a proof for one recipient pays no other; and no more leaves than the account's port has.
#[test]
fn notes_leave_the_frozen_vault() {
    let vault = L1::vault_address();
    let mut chain = step_ledger(solana_key(&vault.to_bytes()));
    let inst = chain.chain.instance();
    let key = ShieldedKey { asset: USD, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: Some(WayOut::by(VERIFIER.to_bytes(), TIER)) };
    let address = root_of(&NOTES);
    let owner = |n: u8, amount: u64| {
        let (sk, guard) = ([n; 32], [n ^ 0xFF; 32]);
        Owned { note: DrgPool5Note::standard(note_asset(NATIVE), amount, owner_of(&sk, &guard), [n; 24]), key: sk, guard }
    };
    let (ann, ben, cat) = (owner(1, 1_500_000), owner(2, 3_000_000), owner(3, 700_000));
    // The port has less than the notes are worth: a ledger never leaves it so, and the vault pays no more all the same.
    let held = 4_000_000;
    let made = Shielded::new(key, inst, address, 0).shield(vec![ann.note, ben.note, cat.note], 0, Named { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let leaves: Vec<[u8; 32]> = [&ann, &ben, &cat].iter().map(|o| o.note.commitment()).collect();
    // The third note was spent in epoch 2, and somebody's in epoch 5, where the account was when the ledger ended.
    let spent = made.nullifier(&cat).unwrap();
    // It keeps as many roots as an account may: the vault reads them all.
    let older = (made.anchors().len()..note_out::ANCHORS).map(|i| {
        let mut a = [0xA7; 32];
        a[..8].copy_from_slice(&(i as u64).to_le_bytes());
        a
    });
    let anchors: Vec<[u8; 32]> = older.chain(made.anchors().iter().copied()).collect();
    let s = Shielded::restore(key, inst, address, 0, &leaves, anchors.clone(), &[(spent, 2), ([0x99; 32], 5)], 5).unwrap();

    let (mut l, digest, account, record) = funded_port(&mut chain, key, &s, held);

    // What each owner makes on its own device, and what anybody reads of the settled state.
    let (bob, eve) = ([0xB0; 32], [0xE0; 32]);
    let prove = |o: &Owned, n: u64, seed: u8| {
        let t = std::time::Instant::now();
        let x = s.leave(o, &bob, n, [seed; 24], [seed; 32]).unwrap();
        println!("a spend proved for Solana in {:?}", t.elapsed());
        x
    };
    // The vault has a name of the ledger's instance and of the key, and is shown the key and what the instance is made of.
    let of = [&[1][..], &digest, &chain.chain.shown(&World::default()).unwrap()].concat();
    let begun = |x: &Leaving| [of.clone(), x.shown(), s.key_shown(), record.clone()].concat();
    let ann_out = prove(&ann, 1_500_000, 7);
    let items = s.shown_unspent(&ann_out.nullifiers).unwrap();
    let vk = l.seal_spend_key();
    let stage = l.stage_proof(vk, 1, &ann_out.proof);

    // Not before the freeze.
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    assert!(says(&l.note_open(1, &begun(&ann_out)), "InvalidAccountData", &[14]));
    l.wind_out().unwrap();

    // Under the scope of another ledger the spent note's nullifier would be one that no block has: a vault takes its own ledger's parts alone.
    // Neither another key of its proofs, nor another step book, nor no key at all.
    let shown = begun(&ann_out);
    for at in [1, 33] {
        let mut other = shown.clone();
        other[at] ^= 1;
        assert!(no(&l.note_open(1, &other), No::Ledger));
    }
    assert!(no(&l.note_open(1, &[&[0][..], &shown[33..]].concat()), No::Ledger));

    // A proof that has bob paid pays nobody else: the run for eve is whole, and the receipt is not its spend's.
    let to_eve = Leaving { to: eve, ..ann_out.clone() };
    l.note_read(1, &begun(&to_eve), &items);
    assert!(no(&l.note_pay(1, &account, eve, &ann_out.nullifiers, stage), No::Receipt));
    assert!(no(&l.note_pay(1, &account, bob, &ann_out.nullifiers, stage), No::Order));

    // The owner leaves with her note: a run of five calls, and the payment.
    let read = l.note_read(2, &begun(&ann_out), &items);
    // A run that is not whole pays nothing.
    let early = l.note_run(3);
    l.note_open(3, &begun(&ann_out)).unwrap();
    assert!(l.svm.get_account(&early).is_some() && no(&l.note_pay(3, &account, bob, &ann_out.nullifiers, stage), No::Order));
    let had = (l.svm.get_balance(&Pubkey::new_from_array(bob)).unwrap_or(0), l.svm.get_balance(&l.vault).unwrap());
    let paid = units(l.note_pay(2, &account, bob, &ann_out.nullifiers, stage));
    println!("a note out of a frozen vault: the run {read:?} CU ({} blocks), the payment {paid} CU", items.len() - 1);
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)).unwrap(), had.0 + 1_500_000);
    assert_eq!(l.svm.get_balance(&l.vault).unwrap(), had.1 - 1_500_000);

    // The same note again: the proof is checked once more, the port has the lamports, and the vault has the nullifiers.
    let again = l.stage_proof(vk, 2, &ann_out.proof);
    let r = l.note_pay(2, &account, bob, &ann_out.nullifiers, again);
    assert!(says(&r, "InvalidSeeds", &[22]), "{r:?}");

    // A note that was spent before the freeze: its nullifier is in the settled global tree, whatever is shown for it.
    let gone = Leaving { nullifiers: [spent, ann_out.nullifiers[1]], ..ann_out.clone() };
    assert!(s.shown_unspent(&gone.nullifiers).is_err());
    l.note_open(4, &begun(&gone)).unwrap();
    l.note_item(4, &items[0]).unwrap();
    assert!(no(&l.note_item(4, &items[1]), No::Spent));
    // And a second nullifier spent later before settlement: still in the same global tree, refused on the same single openings call.
    let now = Leaving { nullifiers: [ann_out.nullifiers[0], [0x99; 32]], ..ann_out.clone() };
    l.note_open(5, &begun(&now)).unwrap();
    units(l.note_item(5, &items[0]));
    assert!(no(&l.note_item(5, &items[1]), No::Spent));

    // The port has 2,500,000 left. A spend of 3,000,000 is not paid, and one of what is left is.
    let much = prove(&ben, 3_000_000, 8);
    l.note_read(6, &begun(&much), &s.shown_unspent(&much.nullifiers).unwrap());
    let stage = l.stage_proof(vk, 3, &much.proof);
    assert!(no(&l.note_pay(6, &account, bob, &much.nullifiers, stage), No::Amount));
    let rest = prove(&ben, 2_500_000, 9);
    assert_eq!(rest.nullifiers[0], much.nullifiers[0]);
    l.note_read(7, &begun(&rest), &s.shown_unspent(&rest.nullifiers).unwrap());
    let stage = l.stage_proof(vk, 4, &rest.proof);
    units(l.note_pay(7, &account, bob, &rest.nullifiers, stage));
    assert_eq!(l.svm.get_balance(&Pubkey::new_from_array(bob)).unwrap(), had.0 + held);
    assert_eq!(l.svm.get_balance(&l.vault).unwrap(), had.1 - held);
    // Its payer closes a run.
    let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), rw(l.note_run(7))];
    l.send(&[l.ix(accounts, vec![note_out::CLOSE])], false).unwrap();
    assert!(l.svm.get_account(&l.note_run(7)).is_none_or(|a| a.lamports == 0));
}

#[path = "frozen_rights.rs"]
mod frozen_rights;

/// Exercise OPEN_LEG in the Rust proof vault. The pending state is given here,
/// so this tests withdrawal independently of the leg that creates the escrow.
#[test]
fn waiting_order_leaves_a_frozen_proof_vault_once() {
    use panzk_zkvm::solana_squared::{
        flow_curve::{FlowOrderSpec, FlowSide},
        flow_keeper::{FlowClear, FlowLadder, FlowPayee, GRAINS, KeeperFillCap},
        frozen_escape::leg_key,
    };
    let mut chain = step_ledger(solana_key(&L1::vault_address().to_bytes()));
    let pool = [4; 4];
    let key = ShieldedKey {
        asset: USD, pool: step::wide(&pool), slack: [4096; 2], floor: 1_000, epoch_slots: 2,
        out: Some(WayOut::by(VERIFIER.to_bytes(), TIER).for_legs()),
    };
    let owner = |n| owner_of(&[n; 32], &[n ^ 0xff; 32]);
    let mut s = Shielded::new(key, chain.chain.instance(), root_of(&NOTES), 0);
    let ladder = FlowLadder { base: 1_000, step: 100, size: 4_096 };
    let spec = FlowOrderSpec { side: FlowSide::Sell, lot_qty: 2, limit_tick: 50 };
    let collateral_per_lot = ladder.collateral(spec.side, spec.limit_tick).unwrap();
    let cap = KeeperFillCap {
        venue_id: dsig_solana_wire::ledger_run::bytes(&pool), spec, collateral_per_lot, amount: 2 * collateral_per_lot + 5,
        owner: owner(12), salt: [10; 24],
        to: FlowPayee { money_owner: owner(10), goods_owner: owner(11), salt: [72; 24] },
    };
    let escrow = cap.escrow(&note_asset(NATIVE), &note_asset(USD)).commitment();
    let clear = FlowClear::new(&ladder, 60, 100, GRAINS).unwrap();
    s.restore_pending([(escrow, clear), ([22; 32], clear)].into());
    let (mut l, ledger_key, account, record) = funded_port(&mut chain, key, &s, 9_000_000);
    let (bob, eve) = ([0xB0; 32], [0xE0; 32]);
    let x = s.escape_leg(&cap, (&[10; 32], &[245; 32]), &bob, TIER, [8; 32]).unwrap();
    assert_eq!(x.amount, 512 * 7_000);
    let pieces = s.escape_items(&x).unwrap();
    let marks = note_out::leg_ids(&H, &escrow);
    let named = [&[1][..], &ledger_key, &chain.chain.shown(&World::default()).unwrap()].concat();
    let opening = |to: &Address| [&named[..], to, &x.amount.to_le_bytes(), &escrow, &clear.to_bytes(), &s.key_shown(), &record].concat();
    let (payload, digest) = leg_key();
    let vk = l.seal_note_key(payload, digest);
    let stage = l.stage_with_key(vk, 1, &x.proof, payload);
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    assert!(says(&l.open_with_op(note_out::OPEN_LEG, 1, &opening(&bob)), "InvalidAccountData", &[]));
    l.wind_out().unwrap();
    assert!(no(&l.open_with_op(note_out::OPEN_LEG, 1, &opening(&bob)[named.len()..]), No::Ledger));
    let read = |l: &mut L1, salt, to| {
        let mut cu = units(l.open_with_op(note_out::OPEN_LEG, salt, &opening(&to)));
        for piece in &pieces {
            cu += units(l.note_item(salt, piece));
        }
        cu
    };
    read(&mut l, 2, eve);
    assert!(no(&l.note_pay(2, &account, eve, &marks, stage), No::Receipt));
    let cost = read(&mut l, 3, bob);
    let to = Pubkey::new_from_array(bob);
    let before = (l.svm.get_balance(&to).unwrap_or(0), l.svm.get_balance(&l.vault).unwrap());
    let paid = units(l.note_pay(3, &account, bob, &marks, stage));
    println!("frozen escrow, {cost} CU to read, {paid} CU to pay");
    assert_eq!(l.svm.get_balance(&to), Some(before.0 + x.amount));
    assert_eq!(l.svm.get_balance(&l.vault), Some(before.1 - x.amount));

    // A fresh run, verified receipt and enough money left to pay again.
    let again = l.stage_with_key(vk, 2, &x.proof, payload);
    read(&mut l, 4, bob);
    let r = l.note_pay(4, &account, bob, &marks, again);
    assert!(says(&r, "InvalidSeeds", &[]), "{r:?}");
    assert_eq!(l.svm.get_balance(&to), Some(before.0 + x.amount));
    assert_eq!(l.svm.get_balance(&l.vault), Some(before.1 - x.amount));
}

/// The Rust bridge accepts a note opening too large for a legacy packet from an account.
/// Compare both encodings under the same proof-settled root, including a wrong ledger.
#[test]
fn buffered_note_opening_matches_inline() {
    let mut chain = step_ledger(solana_key(&L1::vault_address().to_bytes()));
    let key = ShieldedKey { asset: USD, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: Some(WayOut::by(VERIFIER.to_bytes(), TIER)) };
    let held = 1_500_000;
    let owner = Owned {
        note: DrgPool5Note::standard(note_asset(NATIVE), held, owner_of(&[1; 32], &[2; 32]), [3; 24]),
        key: [1; 32],
        guard: [2; 32],
    };
    let notes = Shielded::new(key, chain.chain.instance(), root_of(&NOTES), 0)
        .shield(vec![owner.note], 0, Named { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let (mut l, digest, _, record) = funded_port(&mut chain, key, &notes, held);
    let spend = notes.leave(&owner, &[0xB0; 32], held, [7; 24], [7; 32]).unwrap();
    let shown = [&[1][..], &digest, &chain.chain.shown(&World::default()).unwrap(), &spend.shown(), &notes.key_shown(), &record].concat();
    l.warp(LEASE_SLOTS + WIND_SLOTS + 1);
    l.wind_out().unwrap();
    l.note_open(1, &shown).unwrap();

    let from = Pubkey::new_from_array([0xF7; 32]);
    let mut other = shown.clone();
    other[1] ^= 1;
    let data = [other, shown.clone()].concat();
    let lamports = l.svm.minimum_balance_for_rent_exemption(data.len());
    l.svm.set_account(from, SvmAccount { lamports, data, owner: Pubkey::default(), executable: false, rent_epoch: u64::MAX }).unwrap();
    let len = shown.len() as u32;
    let accounts = vec![AccountMeta::new(l.payer.pubkey(), true), ro(l.vault), rw(l.note_run(2)), ro(Pubkey::default()), ro(from)];
    let mut buffered = |at: u32| {
        let data = [&[note_out::OPEN][..], &2u64.to_le_bytes(), &[1], &at.to_le_bytes(), &len.to_le_bytes()].concat();
        l.send_in(&[l.ix(accounts.clone(), data)], false, 1_400_000)
    };
    assert!(buffered(len + 1).is_err());
    assert!(no(&buffered(0), No::Ledger));
    buffered(len).unwrap();
    let run = |salt| l.svm.get_account(&l.note_run(salt)).unwrap().data;
    assert_eq!(run(1), run(2));
}
