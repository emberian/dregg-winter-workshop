// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verification required for a venue's trades. This is a property of the submission
//! path, not a receipt for a particular order or a claim that it is already final.

use serde::Serialize;
use serde_json::{Value, json};

use crate::book::{DeskState, Env, FlowClearedSummary, address_of};
use crate::claims::{PolytopeCoverRecord, ScoringDealerVault};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum ProofMode {
    L1Proof,
    CircuitChecked,
    CommitteeChecked,
    IndicativeOnly,
}

use ProofMode::*;

impl ProofMode {
    // On a proof vault only the notes' swap may trade with this pool. The
    // batch proof binds the claim digest, and CLAIMS_NOTES and CLAIMS_POOL
    // discharge the corresponding legs (l1_shown::Shown and l1_proof::check).
    // A committee may also run the Solana-compatible circuits locally.
    pub(crate) fn pool(env: &Env) -> Self {
        if env.proved && env.claimless && env.pool.as_ref().is_some_and(|p| p.shielded.on_l1()) {
            L1Proof
        } else {
            CircuitChecked
        }
    }

    // The batch's proof takes in the proof of this pool's orders (`core::inside`), so whoever
    // checks the batch's proof has checked them. A network that settles by proof alone has the pool.
    pub(crate) fn proved_pool(env: &Env) -> Self {
        if env.proved { L1Proof } else { CircuitChecked }
    }

    // Every sweep and flow clearing runs the ladder circuit on each block of four lots (`DarkLadderLeg::step`).
    pub(crate) const LADDER: Self = CircuitChecked;

    // The dealer circuit is of three legs, with the three pure payouts among the market's.
    // Of any other market the members check the fill natively.
    pub(crate) fn dealer(dealer: &ScoringDealerVault) -> Self {
        if panzk_zkvm::solana_squared::venue_circuit::dealer_supported(&dealer.state) {
            CircuitChecked
        } else {
            CommitteeChecked
        }
    }

    // A root book batch that every owner signed moves cash and goods. A clearing of the queue moves nothing.
    pub(crate) fn root_clear(funded: bool) -> Self {
        if funded { CommitteeChecked } else { IndicativeOnly }
    }

    // Cover.bands_sets is committed only after verification against the
    // position's coefficients, binding and posted amount in polytope_cover.
    pub(crate) fn margin(c: &PolytopeCoverRecord) -> Self {
        if c.cover.bands_sets.is_some() { CircuitChecked } else { CommitteeChecked }
    }

    pub(crate) fn clearing(env: &Env, flow: Option<&FlowClearedSummary>) -> Self {
        match flow {
            Some(f) if f.fees.venue.is_some() => CommitteeChecked,
            Some(f) if f.fees.ladder => Self::LADDER,
            _ => Self::pool(env),
        }
    }
}

pub(crate) fn flow_view(env: &Env, flow: &FlowClearedSummary) -> Value {
    let mut v = flow.view();
    v["proofMode"] = json!(ProofMode::clearing(env, Some(flow)));
    v
}

/// Both endpoints publish this small index, even for venues described in
/// detail only on the other endpoint. SwapClear and FlowCurve share an account.
pub(crate) fn venue_proofs(env: &Env, state: &DeskState) -> Vec<Value> {
    let mut rows = Vec::new();
    let mut add = |venue: &str, address: [u8; 32], mode: ProofMode| {
        rows.push(json!({ "venue": venue, "address": hex::encode(address), "proofMode": mode }));
    };
    // Members check every v2 directory step against the Mosaic rows.
    // Notary and owner signatures, table openings, escrow, configuration
    // and the outer studio/doors commitment are still checked natively.
    if state.names.v2.setup.is_some() {
        add("directoryV2", address_of(&crate::names::account()), CommitteeChecked);
    }
    if let Some(pool) = &env.pool {
        let mode = ProofMode::pool(env);
        add("cpmm", address_of(&pool.pool), mode);
        add("swapClear", pool.notes_address, mode);
        add("flowCurve", pool.notes_address, mode);
        if let Some(p) = &pool.proved {
            add("provedPool", address_of(&p.at), ProofMode::proved_pool(env));
        }
    }
    // The contracts check circuit wires and upgrade certificates in their
    // respective evidence handlers. Their ledger transitions remain native.
    for k in state.contracts.keys() {
        add("bounty", address_of(k), CommitteeChecked);
    }
    for k in state.kernel_contracts.keys() {
        add("kernelBounty", address_of(k), CommitteeChecked);
    }
    if let Some((e, m)) = env.markets.as_ref().zip(state.markets.as_ref()) {
        add("clmm", address_of(&e.clmm), CircuitChecked);
        for k in m.books.keys() {
            add("orderbook", address_of(k), CircuitChecked);
        }
        add("hall", address_of(&e.hall), CommitteeChecked);
        add("darkLadder", address_of(&e.dark_ladder), ProofMode::LADDER);
        for (k, h) in &m.claims {
            add("claims", address_of(k), CommitteeChecked);
            if let Some(d) = &h.dealer {
                add("scoringDealer", address_of(&d.address), ProofMode::dealer(d));
            }
        }
        for c in &m.polytope_covers {
            add("polytopeMargin", address_of(&c.escrow().address()), ProofMode::margin(c));
        }
        for k in m.venues.keys() {
            add("autopoieticVenue", address_of(k), CommitteeChecked);
        }
        add("rootBook", e.root_book.venue(), ProofMode::root_clear(true));
        add("rootBookQueue", e.root_book.venue(), ProofMode::root_clear(false));
    }
    rows
}
