// SPDX-License-Identifier: AGPL-3.0-or-later
//! A note of a right leaves a frozen vault, for what the right is worth at its venue (Lean `PanZk.Zkvm.FinancialNonGriefdom`).
//!
//! A right (`DRGRIGHT/v1`) is an asset that one account issues: a ladder's bin, a leg of a market or of a dealer. A shielded pool holds rights for its notes, and the lamports that they are worth are in the venue's account. So a
//! redemption has two finished checks. Under the pool's key: that `amount` of the right is spent out of its notes ([`FrozenSubAssetUnwind::burn_statement`]). Under the venue's: that so many are worth `lamports` in the
//! state it stands in ([`FrozenSubAssetUnwind::worth_statement`]). Each names all of the redemption. [`Frozen::redeem`] counts the lamports at the venue and the rights at the pool, and keeps both nullifiers at both.
//!
//! [`Worth`] is what a venue at rest owes for one of a kind: [`FrozenSubAssetUnwind::claim`] makes the redemption of it.
//!
//! The step book keeps no record of an account that owes rights (`step::record` has no word for less than nothing), so no batch that it settles has a venue with rights out. A record here is read as Lean `rightsIn` reads it, where
//! a debt is a negative word and is no right that anybody has. The program on Solana has no instruction for this.

use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::BinZkProfile;
use dsig_field::keccak::TurboShake256;
use panzk_unimodular_clearing::dark_ladder::DarkLadderVault;
use panzk_unimodular_clearing::scoring_dealer::derive_drg_right_sub_asset;

use super::partition_key::MarketKey;
use super::partition_market::State as MarketState;
use super::shielded_note::{Hash, bytes, note_asset, words};
use super::shielded_spend::Spend;
use super::step::{Root, chain, wide};
use super::{Asset, NATIVE};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refused {
    /// Not the record of an account of a key, or not the account that the redemption names.
    Account,
    /// The pool and the venue have one place.
    OnePlace,
    /// The asset was not opened as this kind of this venue.
    Kind,
    /// The venue has nothing at rest to say what the kind is worth, or it is worth nothing.
    Worthless,
    /// The state shown is not the one the venue stands in.
    State,
    /// A nullifier that was shown before, or two that are one.
    Shown,
    Nothing,
    /// The pool's record has so many of the right left.
    Rights { left: u64 },
    /// The venue has so many lamports left.
    Lamports { left: u64 },
    /// The vault has less than it is to pay. It does not come to this while each account is paid out of what it has.
    Vault,
    /// No finished check of the spend under the pool's key.
    Burn,
    /// No finished check of the worth under the venue's key.
    Proof,
    Overflow,
}

/// An account of the settled ledger, as its six blocks say: address, key, kind and counters, floor, commitment, port. Whoever makes one has opened it under the root (`wind_out::account`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Record(pub [Root; 6]);

/// The place of an address in the ledger's tree.
fn place(k: &Root) -> u64 {
    k[0] & 0xffff_ffff
}

impl Record {
    fn keyed(&self) -> bool {
        matches!(self.0[2][0], 5 | 6)
    }

    /// Lean `lamportsOf`, of an account of a key.
    pub fn lamports(&self) -> u64 {
        if self.keyed() && self.0[5][0] != 0 { self.0[5][1] } else { 0 }
    }

    /// Lean `rightsIn`: how many of `a` it has. A debt is none.
    pub fn rights(&self, a: Asset) -> u64 {
        let port = &self.0[5];
        if self.keyed() && port[0] == 2 && port[2] == a { u64::try_from(port[3].cast_signed()).unwrap_or(0) } else { 0 }
    }
}

/// What finished on L1: a check of a proof of a statement, under a key (Lean `Native.proves`).
pub trait Finished {
    fn proves(&self, key: &Root, statement: &Root) -> bool;
}

/// A venue at rest, by which one of a kind has a price.
#[derive(Clone, Copy, Debug)]
pub enum Worth<'a> {
    /// A ladder: a right is the whole position of a bin, and is paid the prices of the bin's lots under the cursor. What it has of the other asset is no lamports.
    Ladder(&'a DarkLadderVault),
    /// A market that has an outcome, a dealer's among them: a right is one of a leg, and the kind is the leg.
    Market { key: &'a MarketKey, state: &'a MarketState },
}

/// The digest of a ladder's prices (Lean `turboShake1Block32 darkLadderCommitTag`).
fn book_commitment(v: &DarkLadderVault) -> Root {
    let mut ts = TurboShake256::new(0x1F);
    ts.absorb(b"DRGLADDER1");
    for lot in &v.book {
        ts.absorb(&lot.price.to_le_bytes());
    }
    let mut out: Hash = [0; 32];
    ts.squeeze(&mut out);
    words(&out)
}

impl Worth<'_> {
    /// The commitment of the state it is read from. A ladder's is of its prices, and of its cursor and what it holds (Lean `LadderCheck.state`).
    pub fn state(&self) -> Root {
        match self {
            Worth::Ladder(v) => chain(&[book_commitment(v), [v.cursor as u64, v.base_x, v.quote_y, 0]]),
            Worth::Market { state, .. } => words(state.commitment().first_chunk().expect("a digest has 50 bytes")),
        }
    }

    /// Lamports for one right of the kind.
    pub fn rate(&self, kind: u64) -> Result<u64, Refused> {
        let rate = match self {
            Worth::Ladder(v) => {
                if !v.is_backed() {
                    return Err(Refused::State);
                }
                let bin = kind >> 1;
                v.book[..v.cursor].iter().filter(|lot| lot.owner == bin).try_fold(0u64, |a, lot| a.checked_add(lot.price)).ok_or(Refused::Overflow)?
            }
            Worth::Market { key, state } => {
                let outcome = state.outcome.as_ref().ok_or(Refused::Worthless)?;
                let pays = key.pays(outcome).ok_or(Refused::State)?;
                usize::try_from(kind).ok().and_then(|leg| pays.get(leg).copied()).ok_or(Refused::Kind)?
            }
        };
        if rate == 0 { Err(Refused::Worthless) } else { Ok(rate) }
    }
}

/// A redemption: `amount` of the kind `kind` that `venue` issues leave the notes of `pool`, and `to` has `lamports`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrozenSubAssetUnwind {
    pub pool: Root,
    pub venue: Root,
    pub to: Root,
    pub nullifiers: [Root; 2],
    pub kind: u64,
    pub amount: u64,
    pub lamports: u64,
}

impl FrozenSubAssetUnwind {
    /// The redemption of a note of a right, for what `worth` says. `stands` is the state the venue stands in.
    pub fn claim(pool: Root, venue: Root, stands: &Root, to: Root, nullifiers: [Root; 2], kind: u64, amount: u64, worth: &Worth<'_>) -> Result<Self, Refused> {
        if worth.state() != *stands {
            return Err(Refused::State);
        }
        let lamports = worth.rate(kind)?.checked_mul(amount).ok_or(Refused::Overflow)?;
        Ok(FrozenSubAssetUnwind { pool, venue, to, nullifiers, kind, amount, lamports })
    }

    /// The right's asset (Lean `subAsset`).
    pub fn asset(&self) -> Asset {
        derive_drg_right_sub_asset(&wide(&self.venue), self.kind)
    }

    fn statement(&self, tag: u64, vault: &Root, stands: &Root) -> Root {
        let [a, b] = self.nullifiers;
        chain(&[*vault, self.pool, self.venue, self.to, *stands, a, b, [tag, self.kind, self.amount, self.lamports]])
    }

    /// Lean `rightBurn`: what the pool's key proves, of the state that the pool stands in.
    pub fn burn_statement(&self, vault: &Root, stands: &Root) -> Root {
        self.statement(18, vault, stands)
    }

    /// Lean `rightPays`: what the venue's key proves, of the state that the venue stands in.
    pub fn worth_statement(&self, vault: &Root, stands: &Root) -> Root {
        self.statement(19, vault, stands)
    }

    /// Whether `spend` is the burn: of the pool's notes in `scope`, of so many of this right, with these nullifiers, and bound to the burn's statement. Which roots and nullifiers the pool's settled state has is for the caller to
    /// look up, as for every spend.
    pub fn check_burn(&self, vault: &Root, stands: &Root, scope: &Hash, spend: &Spend, profile: BinZkProfile, l1: bool) -> Result<(), String> {
        if spend.nullifiers != self.nullifiers.map(|n| bytes(&n)) {
            return Err("a spend of other notes than the redemption names".into());
        }
        spend.check_of(scope, (&note_asset(self.asset()), self.amount), &bytes(&self.burn_statement(vault, stands)), profile, l1)
    }
}

/// A frozen vault, of what redemptions read and write (Lean `Frozen`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Frozen {
    pub vault: Root,
    pub lamports: u64,
    /// What accounts of the settled ledger may still take together: what batches took in, less the exits and all that left.
    pub accounts_left: u64,
    /// Lamports that left the account at a place.
    pub escaped: BTreeMap<u64, u64>,
    /// Where a proved leg left an account.
    pub went: BTreeMap<u64, Root>,
    /// Nullifiers shown, each at the place of the account it was shown of.
    pub marks: BTreeSet<(u64, Root)>,
    /// Rights redeemed, by asset and the pool's place.
    pub burnt: BTreeMap<(Asset, u64), u64>,
    /// What each right was opened as: its venue and kind (Lean `Config.subAssetOwner`). An asset has 63 bits of a hash, so its id alone does not say.
    pub opened: BTreeMap<Asset, (Root, u64)>,
}

impl Frozen {
    fn stands(&self, r: &Record) -> Root {
        self.went.get(&place(&r.0[0])).copied().unwrap_or(r.0[4])
    }

    /// Whether `x` is one, with everything it leaves behind. Nothing changes where it is refused.
    fn after(&self, x: &FrozenSubAssetUnwind, pool: &Record, venue: &Record, checks: &impl Finished) -> Result<Self, Refused> {
        if !pool.keyed() || !venue.keyed() || pool.0[0] != x.pool || venue.0[0] != x.venue {
            return Err(Refused::Account);
        }
        let (p, h, asset) = (place(&x.pool), place(&x.venue), x.asset());
        if p == h {
            return Err(Refused::OnePlace);
        }
        if asset == NATIVE || self.opened.get(&asset) != Some(&(x.venue, x.kind)) {
            return Err(Refused::Kind);
        }
        if x.amount == 0 || x.lamports == 0 {
            return Err(Refused::Nothing);
        }
        let marks: Vec<_> = [p, h].into_iter().flat_map(|at| x.nullifiers.map(|n| (at, n))).collect();
        if x.nullifiers[0] == x.nullifiers[1] || marks.iter().any(|m| self.marks.contains(m)) {
            return Err(Refused::Shown);
        }
        let rights = pool.rights(asset).saturating_sub(self.burnt.get(&(asset, p)).copied().unwrap_or(0));
        if x.amount > rights {
            return Err(Refused::Rights { left: rights });
        }
        let left = venue.lamports().saturating_sub(self.escaped.get(&h).copied().unwrap_or(0));
        if x.lamports > left {
            return Err(Refused::Lamports { left });
        }
        let mut next = self.clone();
        next.lamports = self.lamports.checked_sub(x.lamports).ok_or(Refused::Vault)?;
        next.accounts_left = self.accounts_left.checked_sub(x.lamports).ok_or(Refused::Vault)?;
        if !checks.proves(&pool.0[1], &x.burn_statement(&self.vault, &self.stands(pool))) {
            return Err(Refused::Burn);
        }
        if !checks.proves(&venue.0[1], &x.worth_statement(&self.vault, &self.stands(venue))) {
            return Err(Refused::Proof);
        }
        next.marks.extend(marks);
        *next.escaped.entry(h).or_default() += x.lamports;
        *next.burnt.entry((asset, p)).or_default() += x.amount;
        Ok(next)
    }

    /// Whether the vault takes the redemption (Lean `FrozenSubAssetUnwind.redeemSubAssetNote`).
    pub fn verify(&self, x: &FrozenSubAssetUnwind, pool: &Record, venue: &Record, checks: &impl Finished) -> Result<(), Refused> {
        self.after(x, pool, venue, checks).map(|_| ())
    }

    /// Take it: whom to pay, and how much.
    pub fn redeem(&mut self, x: &FrozenSubAssetUnwind, pool: &Record, venue: &Record, checks: &impl Finished) -> Result<(Root, u64), Refused> {
        *self = self.after(x, pool, venue, checks)?;
        Ok((x.to, x.lamports))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};
    use crate::solana_squared::partition_key::{Basis, Outcome};
    use crate::solana_squared::shielded_amm::View;
    use panzk_unimodular_clearing::dark_ladder::{EntrySide, LadderLot, bin_sub_asset_kind};

    struct Checks(BTreeSet<(Root, Root)>);

    impl Finished for Checks {
        fn proves(&self, key: &Root, statement: &Root) -> bool {
            self.0.contains(&(*key, *statement))
        }
    }

    const VAULT: Root = [900, 1, 2, 3];
    const LADDER: Root = [1, 0, 0, 0];
    const POOLS: [Root; 2] = [[2, 0, 0, 0], [3, 0, 0, 0]];
    const LADDER_KEY: Root = [70, 0, 0, 0];
    const POOL_KEY: Root = [80, 0, 0, 0];

    /// Bins 7, 8 and 9 at 10, 20 and 30, the cursor after the second.
    fn ladder() -> DarkLadderVault {
        DarkLadderVault::new([(7, 10), (8, 20), (9, 30)].map(|(owner, price)| LadderLot { owner, price }).to_vec(), 2).unwrap()
    }

    fn kind(bin: u64) -> u64 {
        bin_sub_asset_kind(bin, EntrySide::Base)
    }

    fn right(bin: u64) -> Asset {
        derive_drg_right_sub_asset(&wide(&LADDER), kind(bin))
    }

    fn account(address: Root, key: Root, commitment: Root, lamports: u64, other: Option<(Asset, i64)>) -> Record {
        let port = other.map_or([1, lamports, 0, 0], |(a, n)| [2, lamports, a, n.cast_unsigned()]);
        Record([address, key, [5, 0, 0, 0], [0; 4], commitment, port])
    }

    /// The ladder has 30 lamports, and owes a right of each bin. The first pool has the right of bin 7, the second that of bin 8. Others in the vault have 1,000.
    fn start() -> (Frozen, Record, [Record; 2]) {
        let opened = [7, 8, 9].map(|b| (right(b), (LADDER, kind(b)))).into();
        let f = Frozen { vault: VAULT, lamports: 1030, accounts_left: 1030, escaped: BTreeMap::new(), went: BTreeMap::new(), marks: BTreeSet::new(), burnt: BTreeMap::new(), opened };
        let pools = [(POOLS[0], 7), (POOLS[1], 8)].map(|(at, bin)| account(at, POOL_KEY, [5; 4], 0, Some((right(bin), 1))));
        (f, account(LADDER, LADDER_KEY, Worth::Ladder(&ladder()).state(), 30, Some((right(7), -1))), pools)
    }

    fn claim(pool: usize, bin: u64, seed: u64) -> FrozenSubAssetUnwind {
        let v = ladder();
        let w = Worth::Ladder(&v);
        FrozenSubAssetUnwind::claim(POOLS[pool], LADDER, &w.state(), [500 + seed, 0, 0, 0], [[seed, 1, 0, 0], [seed, 2, 0, 0]], kind(bin), 1, &w).unwrap()
    }

    fn proved(xs: &[FrozenSubAssetUnwind]) -> Checks {
        let stands = Worth::Ladder(&ladder()).state();
        Checks(xs.iter().flat_map(|x| [(POOL_KEY, x.burn_statement(&VAULT, &[5; 4])), (LADDER_KEY, x.worth_statement(&VAULT, &stands))]).collect())
    }

    #[test]
    fn everybody_is_paid_in_either_order() {
        let (f, venue, pools) = start();
        let xs = [claim(0, 7, 1), claim(1, 8, 2)];
        let checks = proved(&xs);
        let ends = [[0, 1], [1, 0]].map(|order| {
            let mut f = f.clone();
            for i in order {
                assert_eq!(f.redeem(&xs[i], &pools[i], &venue, &checks), Ok((xs[i].to, [10, 20][i])));
            }
            f
        });
        assert_eq!(ends[0], ends[1]);
        assert_eq!((ends[0].lamports, ends[0].accounts_left, ends[0].escaped[&1]), (1000, 1000, 30));
    }

    #[test]
    fn a_right_is_redeemed_once() {
        let (mut f, venue, pools) = start();
        let (x, again) = (claim(0, 7, 1), claim(0, 7, 3));
        let checks = proved(&[x, again]);
        f.redeem(&x, &pools[0], &venue, &checks).unwrap();
        let kept = f.clone();
        assert_eq!(f.redeem(&x, &pools[0], &venue, &checks), Err(Refused::Shown));
        assert_eq!(f.redeem(&again, &pools[0], &venue, &checks), Err(Refused::Rights { left: 0 }));
        assert_eq!(f, kept);
    }

    /// The payment is the venue's: where it was not counted there, the next one would be out of the thousand that are others'.
    #[test]
    fn a_venue_pays_no_more_than_it_has() {
        let (mut f, venue, pools) = start();
        f.escaped.insert(1, 15);
        let x = claim(1, 8, 2);
        assert_eq!(f.redeem(&x, &pools[1], &venue, &proved(&[x])), Err(Refused::Lamports { left: 15 }));
    }

    #[test]
    fn a_check_is_of_one_redemption() {
        let (f, venue, pools) = start();
        let x = claim(0, 7, 1);
        let checks = proved(&[x]);
        assert_eq!(f.verify(&x, &pools[0], &venue, &checks), Ok(()));
        for other in [
            FrozenSubAssetUnwind { to: [9; 4], ..x },
            FrozenSubAssetUnwind { lamports: 11, ..x },
            FrozenSubAssetUnwind { nullifiers: [[8; 4], [9; 4]], ..x },
        ] {
            assert_eq!(f.verify(&other, &pools[0], &venue, &checks), Err(Refused::Burn));
        }
        assert_eq!(Frozen { vault: [1; 4], ..f.clone() }.verify(&x, &pools[0], &venue, &checks), Err(Refused::Burn));
        // The burn alone says nothing of what it is worth.
        let burn = Checks([(POOL_KEY, x.burn_statement(&VAULT, &[5; 4]))].into());
        assert_eq!(f.verify(&x, &pools[0], &venue, &burn), Err(Refused::Proof));
        // The venue went on since: what was proved of the state before is of no use.
        let mut on = f.clone();
        on.went.insert(1, [6; 4]);
        assert_eq!(on.verify(&x, &pools[0], &venue, &checks), Err(Refused::Proof));
    }

    #[test]
    fn a_right_is_the_kind_it_was_opened_as() {
        let (mut f, venue, pools) = start();
        let x = claim(0, 7, 1);
        f.opened.insert(right(7), (LADDER, kind(8)));
        assert_eq!(f.verify(&x, &pools[0], &venue, &proved(&[x])), Err(Refused::Kind));
    }

    #[test]
    fn what_a_venue_owes_is_nobodys_right() {
        let (_, venue, pools) = start();
        assert_eq!((venue.rights(right(7)), venue.lamports(), pools[0].rights(right(7)), pools[0].rights(right(8))), (0, 30, 1, 0));
        let mint = Record([[4; 4], [0; 4], [3, 7, right(7), 5], [0; 4], [0; 4], [0; 4]]);
        assert_eq!((mint.rights(right(7)), mint.lamports()), (0, 0));
    }

    /// The bins that were bought are paid what was paid for them, whoever left before, and the others nothing.
    #[test]
    fn a_ladder_has_what_its_bins_are_worth() {
        let mut v = ladder();
        let w = Worth::Ladder(&v);
        assert_eq!([7, 8, 9, 10].map(|b| w.rate(kind(b))), [Ok(10), Ok(20), Err(Refused::Worthless), Err(Refused::Worthless)]);
        v.leave_all(7).unwrap();
        assert_eq!(Worth::Ladder(&v).rate(kind(8)), Ok(20));
        // The same prices with another cursor are another state.
        let mut moved = ladder();
        moved.move_cursor(3).unwrap();
        let at = Worth::Ladder(&ladder()).state();
        assert_ne!(Worth::Ladder(&moved).state(), at);
        assert_eq!(FrozenSubAssetUnwind::claim(POOLS[0], LADDER, &at, [9; 4], [[1; 4], [2; 4]], kind(9), 1, &Worth::Ladder(&moved)), Err(Refused::State));
    }

    /// A market of three ranges with a set of 100, and what one of each leg is worth when it came to a number and when nobody could say.
    #[test]
    fn a_market_has_what_its_legs_are_worth() {
        let path = Path { feed: Feed::Solana { chain: [0; 32], address: [9; 32], offset: 64 }, read: Read::Whole(Bits { lo: 0, n: 64 }), window: Window { start: 100, every: 1, count: 3 }, stat: Stat::Last };
        let key = MarketKey { basis: Basis::Ranges { cuts: vec![100, 200] }, q: 100, rule: Rule::Path(path), opens: 200, deadline: 1000, epoch_slots: 100, hall: None };
        let at = |outcome| MarketState { view: View::new(0), sets: 1, outcome, hall: None };
        let rates = |state: &MarketState| [0, 1, 2, 3].map(|leg| Worth::Market { key: &key, state }.rate(leg));
        assert_eq!(rates(&at(None)), [Err(Refused::Worthless); 4]);
        assert_eq!(rates(&at(Some(Outcome::Valid(150)))), [Err(Refused::Worthless), Ok(100), Err(Refused::Worthless), Err(Refused::Kind)]);
        let failed = at(Some(Outcome::Failure));
        assert_eq!(rates(&failed)[..3].iter().map(|r| r.unwrap()).sum::<u64>(), 100);
        assert_eq!(rates(&failed)[3], Err(Refused::Kind));
        assert_ne!(Worth::Market { key: &key, state: &failed }.state(), Worth::Market { key: &key, state: &at(None) }.state());
    }
}
