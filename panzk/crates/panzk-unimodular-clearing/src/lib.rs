// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches of orders on baskets of up to 32 goods, cleared at one price a good (Lean `PanZk.Bushel.UnimodularClearing`,
//! `PanZk.Zkvm.BasketMarket`).
//!
//! * [`unimodular`]: orders on one good, a run of consecutive goods or all of them, and the certificate of an equilibrium, checked in time
//!   linear in the orders and the goods; a venue may mint and merge complete sets;
//! * [`solver`]: the equilibrium with the least prices, by an exact flow on the network of prefix sums. It checks its own certificate;
//! * [`order`]: an order's fields, masked, in one field element;
//! * [`bind`]: what a deposit is for ([`bind::Terms`]), and that a slot's masked order is its deposit's own, by the deposit's own holder;
//! * [`slots`]: a committee's admission of slots to a batch. A slot that names somebody else's deposit is never confirmed and displaces
//!   nothing;
//! * [`ticket`]: an order of a market without a committee, and what its owner signs;
//! * [`account`]: the account that holds the deposits, resolves a batch by a certificate it checks, and pays;
//! * [`aside`]: what is over and waits for its owner, under one root of a [`trie`], so that it is in nobody's way;
//! * [`scoring_dealer`]: Q62 integer root-chain Base-2 LMSR `ScoringDealer`, NURBS (`deg 0..=3` with interior multiplicity),
//!   Carathéodory `check_hull_price_cert`, and wash-invariant `κG + κ'R` risk-dispersion fee (`PanZk.Zkvm.ScoringDealer`);
//! * [`dark_ladder`]: reversible min-plus tap-out LP bins (`DarkLadderVault`), bearer `(bin, side)` `"DRGRIGHT/v1"` sub-assets,
//!   and `PrefixOptimalCert` (`PanZk.Zkvm.DarkLadderVenue`);
//! * [`incidence`]: directed network-incidence root systems (`e_i - e_j` spreads), multi-tier piecewise-concave schedules,
//!   and exact rational `RatPrice` weak-duality & Walrasian clearing (`PanZk.Zkvm.DarkLadderVenue`);
//! * [`no_starvation`]: a window of the log cleared so that the clearer has nothing to choose: the price and who gets what follow from
//!   the log and a drawn tie order (`PanZk.Zkvm.NoStarvationClearing`). [`solver::solve_sequenced_window`] clears one and holds it to the
//!   certificate of every other book.
#![forbid(unsafe_code)]

pub mod account;
pub mod aside;
pub mod bind;
pub mod dark_ladder;
pub mod incidence;
pub mod no_starvation;
pub mod order;
pub mod range_ticket;
pub mod scoring_dealer;
pub mod slots;
pub mod solver;
pub mod ticket;
pub mod trie;
pub mod unimodular;

/// 32-byte digest, note commitment or asset identifier.
pub type Hash = [u8; 32];

/// Goods a market may have.
pub const MAX_GOODS: usize = 32;

/// Why something is refused.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClearingError {
    /// No goods, or lists of other lengths.
    InvalidDimensions,
    /// An amount leaves its range.
    ArithmeticOutOfBounds,
    /// Tiers whose limits rise.
    NonConcaveValuation,
    /// A basket of goods the market does not have.
    InvalidBasketRange,
    /// A demand type with a determinant beyond one.
    NonUnimodularDemand { determinant: i128 },
    /// Spreads mixed with runs of goods over too many goods for the determinants to be computed.
    DemandTypeUndecided { goods: usize },
    AllocationExceedsCapacity { order_index: usize },
    /// A claimed indirect utility that is not the order's at the prices.
    DualWitnessMismatch { order_index: usize, got: i128, expected: i128 },
    /// A fill the order does not want at the prices.
    SuboptimalOrderFill { order_index: usize },
    /// Something is left over of a good that has a price.
    ComplementarySlacknessViolation { good: usize },
    /// Sets the venue does not mint or merge at that price.
    VenueFacilityViolation,
    MarketClearingMismatch { good: usize, allocated: i128, supply: i128 },
    StrongDualityGap,
    /// Lower prices clear too.
    NotLeastClearingPrice,
    /// Nothing clears the book: more of `good` is taken away than there is.
    InfeasibleSupply { good: usize },
    InvalidFieldElement,
    InvalidMarketConfig,
    /// Bytes that encode nothing.
    InvalidEncoding,
    /// Terms or an opening that are not the deposit's.
    InvalidNoteOpening,
    /// Shares that are of no polynomial of the degree, or not those committed.
    BindPolynomialInvalid,
    /// The masked order is not the terms' order.
    BindOrderMismatch,
    /// The deposit is not what its order may cost.
    CollateralMismatch,
    /// The slot is not of the deposit's holder.
    SlotHolderMismatch,
    /// No such slot, or one that has its order already.
    InvalidSlot,
    /// The commitment is in the account already.
    DuplicateDeposit,
    /// No such deposit, or one of another batch, or that waits for nothing.
    NoSuchDeposit,
    /// As many orders of its side wait for the batch as it takes, and none has less in it.
    NoRoom,
    /// The part of the account that is shown does not say.
    Unseen,
    /// Before a batch closes, or from its deadline on; or a deposit after its batch closed.
    OutsideWindow,
    /// A deposit that still waits for its batch, or one of another owner than the first.
    NoExit,
    /// A window of the log that is not cleared like this.
    Window(no_starvation::NoStarveRefusal),
}

impl From<no_starvation::NoStarveRefusal> for ClearingError {
    fn from(refusal: no_starvation::NoStarveRefusal) -> Self {
        ClearingError::Window(refusal)
    }
}
