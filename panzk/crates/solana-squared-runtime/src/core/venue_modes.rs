// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verification required for a venue's trades. This is a property of the submission
//! path, not a receipt for a particular order or a claim that it is already final.

use std::collections::BTreeSet;

use panzk_zkvm::solana_squared::{Account, Digest};
use panzk_zkvm::solana_squared::step::closed::mosaic;
use panzk_zkvm::solana_squared::step::{Ledger, Root, wide};
use serde::Serialize;
use serde_json::{Value, json};

use crate::book::{DeskState, Env, FlowClearedSummary, address_of};
use crate::claims::{PolytopeCoverRecord, ScoringDealerVault};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum ProofMode {
    L1Proof,
    CircuitChecked,
    /// This route has no verified settlement path in the batch proof.
    Unproved,
}

use ProofMode::*;

fn mosaic_venue_name(venue: mosaic::Venue) -> &'static str {
    match venue {
        mosaic::Venue::ScoringDealer => "scoringDealer",
        mosaic::Venue::DarkLadder => "darkLadder",
        mosaic::Venue::PolytopeMargin => "polytopeMargin",
        mosaic::Venue::KernelBounty => "kernelBounty",
        mosaic::Venue::DirectorySeal | mosaic::Venue::DirectoryEdit => "directoryV2",
    }
}

/// True only when L1 checks proofs in the `venues` room and `key`'s actual on-ledger
/// verifying key is the canonical Mosaic step key for `venue` (discharged via `Proof::Mosaic`).
/// Legacy accounts under `VkDesc::*` / `PolytopeEscrow` have different commitment layouts and
/// do not discharge through `step::mosaic`, so they never receive `L1Proof` here.
pub(crate) fn is_mosaic_account(env: &Env, ledger: &Ledger, key: &Root, venue: mosaic::Venue) -> bool {
    env.proved
        && env.venues
        && ledger
            .get(key)
            .and_then(Account::as_vk)
            .is_some_and(|a| a.vk == wide(&venue.registration().step_key()))
}

/// True only when L1 checks proofs with recursive roots and the dedicated bound
/// credential door account actually holds its pinned two-shape `bound_vk()`
/// (`[credential_word, credential_leg]`, `ClosingBook` lane 18).
pub(crate) fn is_bound_credentials_account(env: &Env, ledger: &Ledger) -> bool {
    env.proved
        && env.code_below().is_ok()
        && env.doors.as_ref().is_some_and(|d| d.has_proved_credentials(ledger))
}

impl ProofMode {
    fn rank(self) -> u8 {
        match self {
            L1Proof => 2,
            CircuitChecked => 1,
            Unproved => 0,
        }
    }

    pub(crate) fn weaker(self, other: Self) -> Self {
        if self.rank() <= other.rank() { self } else { other }
    }

    // On a proof vault only the notes' swap may trade with this pool. The
    // batch proof binds the claim digest, and CLAIMS_NOTES and CLAIMS_POOL
    // discharge the corresponding legs (l1_shown::Shown and l1_proof::check).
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

    pub(crate) fn fission(env: &Env, state: &DeskState, at: &panzk_zkvm::solana_squared::step::Root) -> Self {
        if env.proved && env.markets.as_ref().is_some_and(|e| {
            e.has_proved_key(&state.ledger, at) || state.markets.as_ref().is_some_and(|m| e.known_shared(at,m,&state.ledger)) || state.markets.as_ref()
                .and_then(|m| m.books.get(at))
                .is_some_and(|book| *at != e.book && e.known_listing(at, book, &state.ledger))
        }) {
            L1Proof
        } else {
            CircuitChecked
        }
    }

    // Every sweep and flow clearing runs the ladder circuit on each block of four lots (`DarkLadderLeg::step`).
    // A Mosaic-keyed ladder account on a `venues`-room proof vault discharges in L1 proof.
    pub(crate) const LADDER: Self = CircuitChecked;

    pub(crate) fn ladder(env: &Env, ledger: &Ledger, key: &Root) -> Self {
        if (env.proved && env.markets.as_ref().is_some_and(|e| e.dark_ladder == *key && e.has_proved_ladder(ledger)))
            || is_mosaic_account(env, ledger, key, mosaic::Venue::DarkLadder)
        {
            L1Proof
        } else {
            Self::LADDER
        }
    }

    // The variable-width book checks a legacy dealer locally. The Mosaic
    // key is specific to the old three-pure-payout statement.
    pub(crate) fn dealer(env: &Env, ledger: &Ledger, dealer: &ScoringDealerVault) -> Self {
        if env.proved && env.venues && env.markets.as_ref().and_then(|e| e.dealer_shape).is_some_and(|s| dealer.bound_at(ledger, s)) {
            L1Proof
        } else if !panzk_zkvm::solana_squared::venue_circuit::dealer_supported(&dealer.state) {
            Unproved
        } else if is_mosaic_account(env, ledger, &dealer.address, mosaic::Venue::ScoringDealer)
            && panzk_zkvm::solana_squared::venue_circuit::mosaic_dealer_supported(&dealer.state) {
            L1Proof
        } else {
            CircuitChecked
        }
    }

    pub(crate) fn lp(env: &Env, ledger: &Ledger, at: &Root,
        leg: &panzk_zkvm::solana_squared::autopoietic_venue::AutopoieticLeg) -> Self {
        if env.proved && env.venues && env.markets.as_ref().is_some_and(|e|
            crate::markets::bearer::lp_keyed(e, ledger, at, leg)) { L1Proof } else { Unproved }
    }

    pub(crate) fn partition(env: &Env, ledger: &Ledger, m: &crate::markets::Markets, x: &crate::markets::bearer::Listing) -> Self {
        if env.proved && env.venues && env.markets.as_ref().is_some_and(|e|
            crate::markets::bearer::keyed(e, ledger, m, x)) { L1Proof } else { Unproved }
    }

    pub(crate) const ROOT_BOOK: Self = Unproved;

    pub(crate) fn root_book(env: &Env) -> Self {
        if env.proved && env.world.root_clearing.is_some() { L1Proof } else { Self::ROOT_BOOK }
    }

    pub(crate) fn agent(env: &Env, state: &DeskState, key: &Root, kept: &crate::book::AgentKept) -> Self {
        let Some(shape) = env.world.agents.shape_of(&kept.agent.mind) else { return Unproved };
        let brain = if let panzk_zkvm::solana_squared::agent::Mind::Vk(k) = &kept.agent.mind { state.brains.get(k) } else { None };
        let proved_vk = wide(&panzk_zkvm::solana_squared::step::short(&panzk_zkvm::solana_squared::evidence::agent_vk(&kept.terms, Some(shape))));
        let on_ledger = state.ledger.get(key).and_then(|a| a.as_vk()).is_some_and(|a| a.vk == proved_vk);
        if env.proved && on_ledger && panzk_zkvm::solana_squared::agent::provable(&kept.terms, &kept.agent.mind, brain.map(|b| &**b)).is_ok() {
            L1Proof
        } else {
            Unproved
        }
    }

    // Cover.bands_sets is committed only after verification against the
    // position's coefficients, binding and posted amount in polytope_cover.
    // A Mosaic-keyed margin escrow on a `venues`-room proof vault discharges in L1 proof.
    pub(crate) fn margin(env: &Env, ledger: &Ledger, c: &PolytopeCoverRecord) -> Self {
        if c.cover.bands_sets.is_none() {
            Unproved
        } else if is_mosaic_account(env, ledger, &c.escrow().address(), mosaic::Venue::PolytopeMargin) {
            L1Proof
        } else {
            CircuitChecked
        }
    }

    // Every `proven_contracts` move discharges inside the L1 batch proof via the closing book.
    pub(crate) fn proven_contract(env: &Env) -> Self {
        if env.proved { L1Proof } else { Unproved }
    }

    // A Mosaic-keyed kernel bounty on a `venues`-room proof vault discharges in L1 proof;
    // other kernel contracts lack a proved transition.
    pub(crate) fn kernel_bounty(env: &Env, ledger: &Ledger, key: &Root) -> Self {
        if is_mosaic_account(env, ledger, key, mosaic::Venue::KernelBounty) {
            L1Proof
        } else {
            Unproved
        }
    }

    pub(crate) fn clearing(env: &Env, state: &DeskState, flow: Option<&FlowClearedSummary>) -> Self {
        match flow {
            Some(f) if f.fees.venue.is_some() => {
                let Some((e, m)) = env.markets.as_ref().zip(state.markets.as_ref()) else { return Unproved };
                let Some(pool) = e.residual_pool else { return Unproved };
                let at = dsig_solana_wire::claim_run::shielded::residual_home(pool, e.asset);
                if f.fees.venue.as_ref() != Some(&hex::encode(address_of(&at))) { return Unproved; }
                m.venues.get(&at).map_or(Unproved, |leg| Self::pool(env).weaker(Self::lp(env, &state.ledger, &at, leg)))
            }
            Some(f) if f.fees.ladder => Self::pool(env).weaker(Self::LADDER),
            _ => Self::pool(env),
        }
    }
}

pub(crate) fn flow_view(env: &Env, state: &DeskState, flow: &FlowClearedSummary) -> Value {
    let mut v = flow.view();
    v["proofMode"] = json!(ProofMode::clearing(env, state, Some(flow)));
    v["l1Proved"] = json!(env.proved);
    v
}

/// Both endpoints publish this small index, even for venues described in
/// detail only on the other endpoint. SwapClear and FlowCurve share an account.
pub(crate) fn venue_proofs(env: &Env, state: &DeskState) -> Vec<Value> {
    let mut rows = Vec::new();
    let mut seen: BTreeSet<(&'static str, [u8; 32])> = BTreeSet::new();
    let mut add = |venue: &'static str, address: [u8; 32], mode: ProofMode| {
        if seen.insert((venue, address)) {
            rows.push(json!({ "venue": venue, "address": hex::encode(address), "proofMode": mode, "l1Proved": env.proved }));
        }
    };
    // What the batch's proof takes in with its programs: the members check it where L1 checks no proof.
    let programs = if env.proved { L1Proof } else { CircuitChecked };
    if state.names.v2.setup.is_some() {
        add("directoryV2", address_of(&crate::names::account()), programs);
    }
    if is_bound_credentials_account(env, &state.ledger)
        && let Some(b) = env.doors.as_ref().map(|d| &d.bound)
    {
        add("credentials", address_of(&b.account), programs);
    }
    let b = &env.bound_names;
    if {
        let d = &b.descs;
        d.studio_keys.pin() == b.pins.studio
            && b.key.shapes.get(4) == Some(&d.shapes[4].digest())
            && b.key.shapes.get(5) == Some(&d.shapes[5].digest())
            && d.studio_keys.0[3] == d.move_desc.digest()
            && d.drawings.iter().enumerate().all(|(i, desc)| d.studio_keys.0[i] == desc.digest())
            && d.studio_keys.0.iter().all(|p| *p != [0; 4])
    } {
        add("studio", address_of(&crate::names::account()), programs);
        add("studioMove", address_of(&crate::names::account()), programs);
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
    // respective evidence handlers. Their ledger transitions remain native
    // unless the account is registered under a Mosaic step key in the `venues` room.
    for (k, kept) in &state.agents {
        add("agent", address_of(k), ProofMode::agent(env, state, k, kept));
    }
    for k in state.contracts.keys() {
        add("bounty", address_of(k), Unproved);
    }
    for k in state.proven_contracts.keys() {
        add("provenContract", address_of(k), ProofMode::proven_contract(env));
    }
    for k in state.kernel_contracts.keys() {
        add("kernelBounty", address_of(k), ProofMode::kernel_bounty(env, &state.ledger, k));
    }
    if let Some((e, m)) = env.markets.as_ref().zip(state.markets.as_ref()) {
        add("clmm", address_of(&e.clmm), ProofMode::fission(env, state, &e.clmm));
        if let Some((k,_)) = e.shared.filter(|(k,_)| e.known_shared(k,m,&state.ledger)) {
            add("orderbook", address_of(&k), ProofMode::fission(env,state,&k));
        }
        for k in m.books.keys() {
            add("orderbook", address_of(k), ProofMode::fission(env, state, k));
        }
        add("hall", address_of(&e.hall), Unproved);
        add("darkLadder", address_of(&e.dark_ladder), ProofMode::ladder(env, &state.ledger, &e.dark_ladder));
        for (k, h) in &m.claims {
            add("claims", address_of(k), Unproved);
            if let Some(d) = &h.dealer {
                add("scoringDealer", address_of(&d.address), ProofMode::dealer(env, &state.ledger, d));
            }
        }
        for (&home, record) in &m.margin_positions {
            add("polytopeMargin", address_of(&home), crate::markets::margin::mode(env, m, &state.ledger, home, record));
        }
        for c in &m.polytope_covers {
            add("polytopeMargin", address_of(&c.escrow().address()), ProofMode::margin(env, &state.ledger, c));
        }
        for (k, leg) in &m.venues {
            add("autopoieticVenue", address_of(k), ProofMode::lp(env, &state.ledger, k, leg));
        }
        for x in crate::markets::bearer::visible(e, m) {
            let mode = ProofMode::partition(env, &state.ledger, m, &x);
            add("claims", address_of(&x.issuer), mode);
            if let Some((at, _)) = x.hall { add("hall", address_of(&at), mode); }
        }
        add("rootBook", e.root_book.venue(), ProofMode::root_book(env));
    }
    // Live Mosaic-keyed venue accounts settling directly inside the `venues` L1 proof room.
    if env.proved && env.venues {
        let mosaic_vks: [(mosaic::Venue, Digest); 4] = mosaic::VENUES.map(|v| (v, wide(&v.registration().step_key())));
        for (k, acc) in state.ledger.accounts() {
            let Some(vk_acc) = acc.as_vk() else { continue };
            if let Some((venue, _)) = mosaic_vks.iter().find(|(_, vk)| *vk == vk_acc.vk) {
                add(mosaic_venue_name(*venue), address_of(k), L1Proof);
            }
        }
    }
    rows
}
