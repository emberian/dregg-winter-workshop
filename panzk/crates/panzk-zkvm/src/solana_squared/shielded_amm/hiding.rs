// SPDX-License-Identifier: AGPL-3.0-or-later
//! Routed DRGPOOL5 cash, opt-in at account creation. This is a separate account under
//! `VkDesc::HidingShielded`. A clear spend, swap or frozen-vault exit cannot use this key.
//!
//! A receiver seeds `World::hiding` with the public accounts it follows. It checks each leg
//! against the ledger's before and after commitments, advancing a batch-local copy. Retain the
//! snapshots returned by `step::claims::discharge_and_follow` only after settlement.
//! A receiver joining later can replay the public legs.
//! The archive supplies insertion witnesses locally. Only the wallet constructs a history
//! opening, inside the proof. Ingress is public, as for an ordinary shield.
//!
//! A wallet syncs to [`HidingShielded::at_slot`] before proving. The operator takes [`HidingLeg`]
//! alone and calls [`HidingShielded::apply`] on the last settled snapshot at the mining slot.
//! The transaction digest binds the accounts and exits. The circuit binds the amount and asset.

use std::collections::BTreeMap;
use std::sync::Arc;

use super::super::evidence::StepChain;
use super::super::fission;
use super::super::routed_nullifiers::hiding::{Circuit, Held, Input, Ladder, ObliviousHorizonSync, RoutedSpend, Shape, Spending, Trees, born_of};
use super::super::step::{LIMIT, Moves, Root, narrow, short, tx_of, wide};
use super::super::{Asset, Digest, LegStatement, NATIVE};
use super::{ANCHORS, ShieldedKey, bytes, note_asset, scope, shield_salt, words};
use crate::bushel_host::digest50;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN, SparsePool5Tree};
use dsig_binfield::BinZkProfile;

const PROFILE: BinZkProfile = BinZkProfile::Standard128;
const SHAPE: Shape = Shape::L8;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HidingKey {
    pub asset: Asset,
    pub epoch_slots: u64,
}

impl ShieldedKey {
    /// Reuse the asset and epoch schedule for a new routed account. No existing state
    /// is converted. The Solana verifier for ordinary notes cannot verify routed spends.
    pub fn hiding(&self) -> Result<HidingKey, String> {
        if self.out.is_some() {
            return Err("the clear-note way out does not apply to a hiding account".into());
        }
        Ok(HidingKey { asset: self.asset, epoch_slots: self.epoch_slots })
    }
}

impl HidingKey {
    pub fn digest(&self) -> Digest {
        digest50(
            b"solana-squared.vk.hiding-shielded/v1",
            &[Circuit::l8().digest(), &[PROFILE.id()], &self.asset.to_le_bytes(), &self.epoch_slots.to_le_bytes()],
        )
    }

    fn epoch(&self, slot: u64) -> Result<u64, String> {
        let e = slot.checked_div(self.epoch_slots).ok_or("zero slots per hiding epoch")?;
        if e >= 1 << SHAPE.run_bits {
            return Err("past the last hiding epoch".into());
        }
        Ok(e)
    }

    fn movement(&self, asset: &[u8; 32], amount: u64, sign: i64) -> Result<Moves, String> {
        if amount >= LIMIT {
            return Err("amount exceeds the step ledger limit".into());
        }
        let delta = sign * amount as i64;
        if *asset == note_asset(NATIVE) {
            Ok(Moves::lamports(delta))
        } else if *asset == note_asset(self.asset) && amount != 0 {
            Ok(Moves { asset: self.asset, amount: delta, lamports: 0 })
        } else {
            Err("wrong public asset for a hiding account".into())
        }
    }
}

/// No clear nullifier, birth, slot, cover, or insertion witness accompanies a spend.
#[derive(Clone, Debug)]
pub enum HidingLeg {
    /// A single public note in a two-account transaction, payer first.
    Shield { note: DrgPool5Note, payer: Root, nonce: u64 },
    /// Two new commitments and an optional public debit.
    Spend(Box<RoutedSpend>),
}

impl HidingLeg {
    pub fn to_bytes(&self) -> Vec<u8> {
        match self {
            Self::Shield { note, payer, nonce } => [&[0][..], &note.preimage(), &bytes(payer), &nonce.to_le_bytes()].concat(),
            Self::Spend(s) => {
                let mut out = vec![1];
                out.extend(s.to_bytes());
                out
            }
        }
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        match b.split_first()? {
            (0, b) => {
                let (note, b) = b.split_first_chunk::<POOL5_NOTE_PREIMAGE_LEN>()?;
                let (payer, b) = b.split_first_chunk::<32>()?;
                Some(Self::Shield { note: DrgPool5Note::from_preimage(note)?, payer: words(payer), nonce: u64::from_le_bytes(b.try_into().ok()?) })
            }
            (1, b) => Some(Self::Spend(Box::new(RoutedSpend::from_bytes(&SHAPE, b)?))),
            _ => None,
        }
    }
}

/// Every field is public history or derived from it. Spend secrets live in the wallet.
#[derive(Clone, Debug)]
pub struct HidingShielded {
    key: HidingKey,
    inst: Root,
    address: Root,
    notes: SparsePool5Tree,
    anchors: Vec<[u8; 32]>,
    ladder: Ladder,
    trees: Trees,
}

impl HidingShielded {
    pub fn new(key: HidingKey, inst: Root, address: Root, slot: u64) -> Result<Self, String> {
        if key.asset == NATIVE {
            return Err("the second asset must differ from lamports".into());
        }
        let born = key.epoch(slot)?;
        let notes = SparsePool5Tree::new(SHAPE.note_depth).expect("the routed note tree depth");
        Ok(Self {
            key,
            inst,
            address,
            anchors: vec![notes.root()],
            notes,
            ladder: Ladder::starting(SHAPE, scope(&inst, &address), born),
            trees: Trees::starting(SHAPE, born),
        })
    }

    pub fn commitment(&self) -> Root {
        short(&digest50(
            b"solana-squared.hiding-shielded/v1",
            &[&self.key.digest(), &self.notes.len().to_le_bytes(), &self.notes.root(), self.anchors.as_flattened(), &self.ladder.commitment()],
        ))
    }

    pub fn notes(&self) -> &SparsePool5Tree {
        &self.notes
    }

    pub fn nullifiers(&self) -> &Ladder {
        &self.ladder
    }

    pub fn archive(&self) -> &Trees {
        &self.trees
    }

    pub fn scope(&self) -> [u8; 32] {
        scope(&self.inst, &self.address)
    }

    fn binding(&self, tx: &Root) -> [u8; 32] {
        bytes(&short(&digest50(b"solana-squared.hiding-spend/v1", &[&self.key.digest(), &self.scope(), &bytes(tx)])))
    }

    /// The public state to prove against. An idle account closes skipped epochs in
    /// order, including empty blocks. Only a ledger leg publishes a changed commitment.
    pub fn at_slot(&self, slot: u64) -> Result<Self, String> {
        let epoch = self.key.epoch(slot)?;
        if epoch < self.ladder.epoch() {
            return Err("cannot rewind a hiding ladder".into());
        }
        let mut next = self.clone();
        while next.ladder.epoch() < epoch {
            next.ladder.end_epoch();
            next.trees.end_epoch();
        }
        Ok(next)
    }

    /// Start a wallet at this snapshot. For older notes use the wallet's
    /// `hold_back` with whole buckets from [`Self::archive`].
    pub fn wallet(&self) -> ObliviousHorizonSync {
        let table = self.ladder.table();
        ObliviousHorizonSync::joining(SHAPE, self.scope(), self.ladder.epoch(), table.clone(), &table.root()).expect("the account's own table")
    }

    /// Local wallet operation, fetching whole closed buckets independent of which notes it holds.
    pub fn sync(&self, wallet: &mut ObliviousHorizonSync) -> Result<Vec<Held>, String> {
        let now = self.ladder.epoch();
        if !wallet.belongs_to(SHAPE, &self.scope()) || wallet.synced() > now {
            return Err("wrong wallet scope, shape or horizon".into());
        }
        let buckets = wallet.request(now).iter().map(|b| self.trees.bucket(b)).collect::<Option<Vec<_>>>().ok_or("missing closed block")?;
        wallet.absorb(now, &buckets, &self.ladder.table().root())
    }

    /// Prove locally with one or two notes. The circuit permits arbitrary output tags.
    /// Make routed outputs born at this horizon so their recipients can spend them.
    pub fn prove(
        &self,
        wallet: &ObliviousHorizonSync,
        at: &[u64],
        made: [DrgPool5Note; 2],
        out: u64,
        tx: &Root,
        seed: [u8; 32],
    ) -> Result<HidingLeg, String> {
        let h = wallet.synced();
        if !wallet.belongs_to(SHAPE, &self.scope())
            || !(1..=2).contains(&at.len())
            || at.len() == 2 && at[0] == at[1]
            || self.ladder.table_root(h) != Some(wallet.table_root())
            || made.iter().any(|n| born_of(n) != Some(h))
        {
            return Err("need one or two distinct notes, a live horizon and routed outputs".into());
        }
        let asset = made[0].asset_id;
        if made[1].asset_id != asset || (asset != note_asset(NATIVE) && asset != note_asset(self.key.asset)) || out >= LIMIT {
            return Err("invalid output asset or public amount".into());
        }
        let mut inputs = [None, None];
        let mut total = 0u64;
        for (dst, &slot) in inputs.iter_mut().zip(at) {
            let held = *wallet.held().find(|n| n.at == slot).ok_or("note not held")?;
            if held.note.asset_id != asset {
                return Err("input and output asset differ".into());
            }
            total = total.checked_add(held.note.amount).ok_or("input amount overflow")?;
            let (path, _) = self.notes.opening(u32::try_from(slot).map_err(|_| "invalid slot")?).ok_or("missing note")?;
            let cover = wallet.cover_of(slot).ok_or("missing cover or note past renewal horizon")?;
            *dst = Some(Input { held, path, cover });
        }
        if made[0].amount.checked_add(made[1].amount).and_then(|n| n.checked_add(out)) != Some(total) {
            return Err("unbalanced hiding spend".into());
        }
        let s = Spending {
            scope: self.scope(),
            binding: self.binding(tx),
            anchor: self.notes.root(),
            table_root: wallet.table_root(),
            horizon: h,
            inputs,
            asset,
            made,
            out,
        };
        Ok(HidingLeg::Spend(Box::new(s.prove(Circuit::l8(), PROFILE, seed)?)))
    }

    /// Verify and apply atomically. The account, never the sender, selects the scope,
    /// anchors, table root, proof profile and epoch of the values to record.
    pub fn apply(&self, slot: u64, tx: &Root, leg: &HidingLeg) -> Result<(Self, Moves), String> {
        let mut next = self.at_slot(slot)?;
        let moves = match leg {
            HidingLeg::Shield { note, payer, nonce } => {
                let salt = shield_salt(&[*note], *nonce);
                if *payer == self.address
                    || *tx != tx_of(&salt, &[], [*payer, self.address].into_iter())
                    || born_of(note) != Some(next.ladder.epoch())
                    || note.amount == 0
                {
                    return Err("wrong deposit transaction, birth or amount".into());
                }
                let moves = self.key.movement(&note.asset_id, note.amount, 1)?;
                next.notes.insert(note.commitment()).ok_or("cannot append hiding deposit")?;
                moves
            }
            HidingLeg::Spend(s) => {
                let moves = self.key.movement(&s.asset, s.out, -1)?;
                next.ladder.accept(Circuit::l8(), s, &next.anchors, &self.binding(tx), PROFILE).map_err(|e| format!("hiding spend: {e:?}"))?;
                let ws = next.trees.insert(s).ok_or("hiding block full or value already recorded")?;
                next.ladder.commit(s, &ws).map_err(|e| format!("hiding insertion: {e:?}"))?;
                for cm in s.made {
                    next.notes.insert(cm).ok_or("cannot append hiding output")?;
                }
                moves
            }
        };
        next.anchors.push(next.notes.root());
        next.anchors.drain(..next.anchors.len().saturating_sub(ANCHORS));
        Ok((next, moves))
    }
}

/// Receiver snapshots by instance and address. Cloning for a batch shares untouched accounts.
#[derive(Clone, Default)]
pub struct HidingAccounts(BTreeMap<(Root, Root), Arc<HidingShielded>>);

impl HidingAccounts {
    pub fn insert(&mut self, account: HidingShielded) {
        self.0.insert((account.inst, account.address), Arc::new(account));
    }

    pub fn get(&self, inst: Root, address: Root) -> Option<&HidingShielded> {
        self.0.get(&(inst, address)).map(Arc::as_ref)
    }

    pub(crate) fn verify(&mut self, of: &StepChain, vk: &Digest, st: &LegStatement, leg: &HidingLeg) -> Result<(), String> {
        let addr = narrow(&st.key).ok_or("not a step address")?;
        let account = self.get(of.instance(), addr).ok_or("missing hiding account")?;
        if of.profile != PROFILE || wide(&short(&account.key.digest())) != *vk || wide(&account.commitment()) != st.before {
            return Err("wrong hiding profile, key or before state".into());
        }
        let (next, moved) = account.apply(st.slot, &narrow(&st.tx).ok_or("not a step transaction")?, leg)?;
        if wide(&next.commitment()) != st.after || fission::moved(st, account.key.asset)? != [moved.lamports, moved.amount] {
            return Err("wrong hiding after state or port movement".into());
        }
        self.insert(next);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::super::super::evidence::{Proof, VkDesc, World};
    use super::super::super::routed_nullifiers::{
        Block,
        hiding::{GapTree, routed_note, routed_value},
    };
    use super::super::super::step::claims::{Claim, ClaimBundle, discharge, discharge_and_follow, vk_of};
    use super::super::{Shielded, owner_of};
    use super::*;
    use dsig_solana_wire::ledger_run::Crossing;

    const ACCOUNT: Root = [7; 4];
    const PAYER: Root = [8; 4];

    fn terms() -> ShieldedKey {
        ShieldedKey { asset: 11, pool: [1; 50], slack: [0; 2], floor: 1, epoch_slots: 10, out: None }
    }

    fn chain() -> StepChain {
        StepChain { id: [29; 50], profile: PROFILE, solana: None, floors: None }
    }

    fn note(amount: u64, born: u64, salt: u8) -> DrgPool5Note {
        routed_note(note_asset(NATIVE), amount, owner_of(&[3; 32], &[4; 32]), born, [salt; 24])
    }

    fn deposit(n: DrgPool5Note) -> (Root, HidingLeg) {
        let tx = tx_of(&shield_salt(&[n], 12), &[], [PAYER, ACCOUNT].into_iter());
        (tx, HidingLeg::Shield { note: n, payer: PAYER, nonce: 12 })
    }

    #[test]
    fn hiding_deposits_require_the_right_key_epoch_and_payment() {
        let k = terms();
        let inst = chain().instance();
        let a = HidingShielded::new(k.hiding().unwrap(), inst, ACCOUNT, 0).unwrap();
        let clear = Shielded::new(k, inst, ACCOUNT, 0);
        assert_ne!(a.commitment(), clear.commitment());
        assert_ne!(k.digest(), a.key.digest());
        let (tx, leg) = deposit(note(100, 0, 5));
        let wire = leg.to_bytes();
        let read = HidingLeg::from_bytes(&wire).unwrap();
        assert_eq!(read.to_bytes(), wire);
        assert!(HidingLeg::from_bytes(&[wire, vec![0]].concat()).is_none());
        assert!(a.apply(0, &[9; 4], &read).is_err());
        assert!(a.apply(10, &tx, &read).is_err());
        assert!(a.at_slot(10).unwrap().at_slot(9).is_err());
        assert!(a.at_slot(u64::MAX).is_err());
        assert_eq!(a.notes().len(), 0);
        let mut other = HidingShielded::new(a.key, inst, [44; 4], 0).unwrap().wallet();
        assert!(a.sync(&mut other).is_err());
        let (tx, leg) = deposit(DrgPool5Note::standard(note_asset(NATIVE), 100, [1; 32], [1; 24]));
        assert!(a.apply(0, &tx, &leg).is_err());
        let (tx, leg) = deposit(DrgPool5Note { asset_id: note_asset(12), ..note(100, 0, 6) });
        assert!(a.apply(0, &tx, &leg).is_err());
        let (tx, leg) = deposit(DrgPool5Note { asset_id: note_asset(11), ..note(100, 0, 6) });
        assert_eq!(a.apply(0, &tx, &leg).unwrap().1, Moves { asset: 11, amount: 100, lamports: 0 });
    }

    #[test]
    fn standard128_spends_once_across_closed_epochs() {
        let of = chain();
        let inst = of.instance();
        let key = terms().hiding().unwrap();
        let vk = vk_of(&VkDesc::HidingShielded(key));
        let empty = HidingShielded::new(key, inst, ACCOUNT, 0).unwrap();
        let input = Held { note: note(100, 0, 5), sk: [3; 32], guard: [4; 32], at: 0 };
        let (fund_tx, shield) = deposit(input.note);
        let (funded, credit) = empty.apply(0, &fund_tx, &shield).unwrap();
        assert_eq!(credit, Moves::lamports(100));
        let mut wallet = funded.wallet();
        wallet.hold(input).unwrap();
        let mut now = funded.clone();
        for e in 1..=5 {
            now = now.at_slot(e * 10).unwrap();
            assert!(now.sync(&mut wallet).unwrap().is_empty());
            assert_eq!(wallet.table_root(), now.nullifiers().table().root());
        }
        assert_eq!(now.nullifiers().footprint(), (0, 8, 9));
        let private = wallet.cover_of(0).unwrap();
        assert_eq!(private.iter().map(|s| s.block).collect::<Vec<_>>(), [Block { level: 2, run: 0 }, Block { level: 0, run: 4 }]);
        let tx = tx_of(&[55; 4], &[Crossing::value([88; 4], 20)], [ACCOUNT].into_iter());
        let leg = now.prove(&wallet, &[0], [note(65, 5, 6), note(15, 5, 7)], 20, &tx, [61; 32]).unwrap();
        let raw = leg.to_bytes();
        let read = HidingLeg::from_bytes(&raw).unwrap();
        let HidingLeg::Spend(spend) = &read else { unreachable!() };
        let proof = spend.proof.to_bytes();
        let c = Circuit::l8();
        eprintln!(
            "Standard128 L8 counts={:?} public={} advice={} proof={} spend={} leg={}",
            c.counts(),
            SHAPE.public_words(),
            SHAPE.advice_words(),
            proof.len(),
            spend.to_bytes().len(),
            raw.len()
        );
        // A complete byte layout, independent of cover length. In particular no history
        // or insertions follow the proof, even when the account has skipped five epochs.
        assert_eq!(raw.len(), 1 + 144 + 4 * 32 * 9 + proof.len());
        assert_eq!(&raw[1..], &spend.to_bytes());
        assert_eq!(&raw[1297..], &proof);
        assert!(HidingLeg::from_bytes(&raw[..raw.len() - 1]).is_none());
        assert!(HidingLeg::from_bytes(&[&raw[..], &[0]].concat()).is_none());
        let nk = input.key(&funded.scope());
        for secret in [&input.sk, &input.guard, &nk, &input.note.commitment(), &input.note.app_tag] {
            assert!(!raw.windows(32).any(|w| w == secret));
        }
        assert_eq!(spend.values[0].now[0], routed_value(&nk, 0, 5));
        // Rollovers are derived from the claim's slot, even without intervening legs.
        let (after, debit) = funded.apply(50, &tx, &read).unwrap();
        assert_eq!(debit, Moves::lamports(-20));
        assert_eq!(after.notes().len(), 3);
        assert_eq!(after.nullifiers().footprint(), (2, 8, 9));
        let mut world = World::default();
        world.hiding.insert(empty.clone());
        let claims = [
            Claim::Leg {
                tx: fund_tx,
                key: ACCOUNT,
                before: empty.commitment(),
                commitment: funded.commitment(),
                moves: credit,
                vk,
                nonce: 0,
                slot: 0,
            },
            Claim::Leg { tx, key: ACCOUNT, before: funded.commitment(), commitment: after.commitment(), moves: debit, vk, nonce: 1, slot: 50 },
        ];
        let bundle = ClaimBundle { proofs: vec![Proof::HidingShielded(Box::new(shield)), Proof::HidingShielded(Box::new(read.clone()))], pq: None };
        let followed = discharge_and_follow(&world, &of, &claims, &bundle).unwrap();
        assert_eq!(followed.get(inst, ACCOUNT).unwrap().commitment(), after.commitment());
        assert_eq!(world.hiding.get(inst, ACCOUNT).unwrap().commitment(), empty.commitment());
        let refuses = |alter: fn(&mut Claim)| {
            let mut wrong = claims.clone();
            alter(&mut wrong[1]);
            assert!(discharge(&world, &of, &wrong, &bundle).is_err());
        };
        refuses(|c| {
            if let Claim::Leg { tx, .. } = c {
                tx[0] ^= 1
            }
        });
        refuses(|c| {
            if let Claim::Leg { vk, .. } = c {
                *vk = short(&terms().digest())
            }
        });
        refuses(|c| {
            if let Claim::Leg { before, .. } = c {
                before[0] ^= 1
            }
        });
        refuses(|c| {
            if let Claim::Leg { commitment, .. } = c {
                commitment[0] ^= 1
            }
        });
        refuses(|c| {
            if let Claim::Leg { moves, .. } = c {
                moves.lamports -= 1
            }
        });
        let weak = StepChain { profile: BinZkProfile::Everyday80, ..of };
        assert!(discharge(&world, &weak, &claims, &bundle).is_err());
        let mut changed = spend.clone();
        changed.made[0][0] ^= 1;
        assert!(funded.apply(50, &tx, &HidingLeg::Spend(changed)).is_err());
        for slot in [50, 60] {
            assert!(after.apply(slot, &tx, &read).unwrap_err().contains("Spent(5)"));
        }
        assert!(after.apply(70, &tx, &read).unwrap_err().contains("Horizon"));
        // A valid delayed inclusion records the second set of values, not the first.
        let delayed = funded.apply(60, &tx, &read).unwrap().0.at_slot(70).unwrap();
        let six = Block { level: 0, run: 6 };
        let bucket = delayed.archive().bucket(&six).unwrap();
        assert!(bucket.leaves.iter().any(|(lo, _)| *lo == spend.values[0].next[0]));

        let seven = after.at_slot(70).unwrap();
        assert_eq!(seven.nullifiers().footprint(), (0, 11, 9));
        let block = Block { level: 1, run: 2 };
        let bucket = seven.archive().bucket(&block).unwrap();
        let tree = GapTree::of(SHAPE.gap_depth, &bucket.leaves).unwrap();
        assert_eq!(tree.root(), seven.nullifiers().table().get(SHAPE.place(&block)));
        assert!(tree.open(&routed_value(&nk, 1, 2)).is_none());
        let mut fork_wallet = wallet.clone();
        assert_eq!(seven.sync(&mut wallet).unwrap()[0].at, 0);
        assert!(wallet.cover_of(0).is_none());
        // A *fresh* proof against a fork without the epoch-5 spend. The old anchor
        // remains valid on both branches, and neither has active level-0 values.
        let fork = funded.at_slot(70).unwrap();
        assert!(fork.sync(&mut fork_wallet).unwrap().is_empty());
        let again = fork.prove(&fork_wallet, &[0], [note(100, 7, 8), note(0, 7, 9)], 0, &[77; 4], [62; 32]).unwrap();
        let HidingLeg::Spend(retry) = &again else { unreachable!() };
        eprintln!("Standard128 L8 horizon 7 proof={} spend={} leg={}", retry.proof.to_bytes().len(), retry.to_bytes().len(), again.to_bytes().len());
        assert_eq!(fork.apply(70, &[77; 4], &again).unwrap().1, Moves::default());
        assert!(seven.apply(70, &[77; 4], &again).unwrap_err().contains("Proof"));

        // Retain the accepted snapshots for a second batch. Both private outputs
        // of the epoch-5 spend can be used together against nonempty closed roots.
        world.hiding = followed;
        let mut recipient = after.wallet();
        recipient.hold(Held { at: 1, note: note(65, 5, 6), ..input }).unwrap();
        recipient.hold(Held { at: 2, note: note(15, 5, 7), ..input }).unwrap();
        assert!(seven.sync(&mut recipient).unwrap().is_empty());
        let pay = tx_of(&[90; 4], &[], [ACCOUNT].into_iter());
        let renew = seven.prove(&recipient, &[1, 2], [note(75, 7, 10), note(5, 7, 11)], 0, &pay, [63; 32]).unwrap();
        let HidingLeg::Spend(two) = &renew else { unreachable!() };
        eprintln!(
            "Standard128 L8 two real inputs proof={} spend={} leg={}",
            two.proof.to_bytes().len(),
            two.to_bytes().len(),
            renew.to_bytes().len()
        );
        let (renewed, moves) = after.apply(70, &pay, &renew).unwrap();
        assert_eq!(moves, Moves::default());
        let claim = Claim::Leg { tx: pay, key: ACCOUNT, before: after.commitment(), commitment: renewed.commitment(), moves, vk, nonce: 2, slot: 70 };
        let next = ClaimBundle { proofs: vec![Proof::HidingShielded(Box::new(renew))], pq: None };
        let final_accounts = discharge_and_follow(&world, &of, &[claim], &next).unwrap();
        assert_eq!(final_accounts.get(inst, ACCOUNT).unwrap().notes().len(), 5);
    }
}
