//! The decisions of the D12 ledger, compiled from dreggference/lean/Dreggference/D12Room.lean by
//! build.rs, for the host ledger of dreggfi_router and for dreggference-program on Solana. The
//! Lean theorems `step64_eq`, `room64_iff`, `split64_iff` and `onward64_iff` relate each export
//! to its statement over natural numbers. Every argument and result is a fixed-width word: every
//! bit pattern is valid and no pointer crosses the boundary.
#![no_std]

unsafe extern "C" {
    safe fn dww_d12_room(leaves: u64, markers: u64, memos: u64, tickets: u64) -> u8;
    safe fn dww_d12_split(balance: u64, amount: u64) -> u64;
    safe fn dww_d12_onward(balance: u64, amount: u64, cap: u64) -> u64;
    safe fn dww_d12_reserved(cap: u64, tickets: u64) -> u64;
    #[allow(clippy::too_many_arguments)]
    safe fn dww_d12_step(
        kind: u8,
        scope: u8,
        root: u8,
        nonzero: u8,
        distinct: u8,
        unspent: u8,
        cms: u8,
        same: u8,
        positive: u8,
        held: u8,
        leaves: u64,
        cap: u64,
        n: u64,
        bal: u64,
        lo: u64,
        hi: u64,
    ) -> u8;
    #[allow(clippy::too_many_arguments)]
    safe fn dww_d12_auction(
        assets: u8,
        nonzero: u8,
        distinct: u8,
        unspent: u8,
        cms: u8,
        same: u8,
        leaves: u64,
        cap: u64,
        n: u64,
        bal0: u64,
        lo0: u64,
        hi0: u64,
        bal1: u64,
        lo1: u64,
        hi1: u64,
    ) -> u8;
}

/// The kind of an append, as `D12Room.Facts` numbers it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Credit = 0,
    Spend = 1,
    Collect = 2,
}

/// `D12Room.Facts`: what the host computes about one append before admitting it. The facts that
/// need the ledger's sets and the appended notes are the host's; the order of the checks and all
/// arithmetic are the compiled Lean's. `same` and `positive` concern a credit's notes (every
/// note of the credited asset, every amount positive), `held` the ticket a spend releases, and
/// `cms` that no new commitment is zero. `n` is the number of new leaves, `cap` the positions the
/// append may fill, `bal` the vault of the asset, and `amount` the debit or the credited total.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Facts {
    pub kind: Kind,
    pub scope: bool,
    pub root: bool,
    pub nonzero: bool,
    pub distinct: bool,
    pub unspent: bool,
    pub cms: bool,
    pub same: bool,
    pub positive: bool,
    pub held: bool,
    pub leaves: u64,
    pub cap: u64,
    pub n: u64,
    pub bal: u64,
    pub amount: u128,
}

/// `D12Room.step64`, the admission of one `D12Ledger.step` append. Zero admits; otherwise the
/// first refused check: 1 zero credit, 2 another scope, 3 unknown root, 4 zero nullifier,
/// 5 repeated nullifier, 6 spent nullifier, 7 full tree, 8 vault below the debit, 9 zero output
/// commitment, 10 vault past `2^64 - 1`, 11 a credited note of another asset, 13 a released
/// ticket not held, 14 a PayWord collection without one or two outputs, 15 an unknown kind.
pub fn admit(f: &Facts) -> u8 {
    let b = u8::from;
    dww_d12_step(
        f.kind as u8,
        b(f.scope),
        b(f.root),
        b(f.nonzero),
        b(f.distinct),
        b(f.unspent),
        b(f.cms),
        b(f.same),
        b(f.positive),
        b(f.held),
        f.leaves,
        f.cap,
        f.n,
        f.bal,
        f.amount as u64,
        (f.amount >> 64) as u64,
    )
}

/// `D12Room.room64`: does a checkpoint of `leaves` positions, `markers` spent nullifiers and
/// `memos` delivery frames keep one whole private spend for each of `tickets`?
pub fn room(leaves: u64, markers: u64, memos: u64, tickets: u64) -> bool {
    dww_d12_room(leaves, markers, memos, tickets) == 1
}

/// `D12Room.split64`: the payer's change when a note worth `balance` pays `amount`. Both the
/// payment and the change must be positive.
pub fn split_change(balance: u64, amount: u64) -> Option<u64> {
    Some(dww_d12_split(balance, amount)).filter(|change| *change != 0)
}

/// `D12Room.onward64`: the same split under an agent's cap, itself a 24-bit Bushel debit.
pub fn onward_change(balance: u64, amount: u64, cap: u64) -> Option<u64> {
    Some(dww_d12_onward(balance, amount, cap)).filter(|change| *change != 0)
}

/// `D12Room.reserved64`: the positions an append to a tree of `cap` positions may fill while
/// `tickets` retained exit tickets are outstanding after it, each keeping one three-output spend
/// (zero when they need more than `cap`).
pub fn reserved(cap: u64, tickets: u64) -> u64 {
    dww_d12_reserved(cap, tickets)
}

/// What the host computes about a funded auction's settlement before `D12Room.auction64`
/// admits it: whether its two assets differ, whether its locks are nonzero, distinct and
/// unconsumed, whether its commitments are nonzero and every note is of one of the two assets,
/// and each asset's vault balance and credited total.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuctionFacts {
    pub assets: bool,
    pub nonzero: bool,
    pub distinct: bool,
    pub unspent: bool,
    pub cms: bool,
    pub same: bool,
    pub leaves: u64,
    pub cap: u64,
    pub n: u64,
    pub balances: [u64; 2],
    pub totals: [u128; 2],
}

/// `D12Room.auction64`, the admission of `D12Ledger.step` for a funded auction: zero admits,
/// otherwise the first refused check.
pub fn admit_auction(f: &AuctionFacts) -> u8 {
    let b = u8::from;
    dww_d12_auction(
        b(f.assets),
        b(f.nonzero),
        b(f.distinct),
        b(f.unspent),
        b(f.cms),
        b(f.same),
        f.leaves,
        f.cap,
        f.n,
        f.balances[0],
        f.totals[0] as u64,
        (f.totals[0] >> 64) as u64,
        f.balances[1],
        f.totals[1] as u64,
        (f.totals[1] >> 64) as u64,
    )
}
