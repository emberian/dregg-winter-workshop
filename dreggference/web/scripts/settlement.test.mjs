// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { isCoverVerified, settlementLabel, takesActs, unprovedNotice, venueProofMode, venueSettlement, venueTakesActs } from "../src/lib/settlement.ts";

test("settlement badges distinguish L1 proofs, circuit checks and unproved routes", () => {
  assert.equal(settlementLabel("l1_proof"), "Node reports L1 batch proof support");
  assert.equal(settlementLabel("circuit_checked"), "Node reports a venue circuit check");
  assert.equal(settlementLabel("unproved"), "Outside the L1 batch proof");
  assert.equal(settlementLabel("indicative_only"), "Settlement mode not reported by node");
});

test("unproved L1 vaults never present a venue as proof-settled", () => {
  assert.equal(settlementLabel("circuit_checked", false), "Node reports a venue circuit check (no L1 settlement proof)");
  assert.equal(settlementLabel("unproved", false), "No settlement proof");
  assert.equal(venueSettlement({ kind: "clmm", of: { proofMode: "l1_proof", l1Proved: false } }, true), "No L1 settlement proof");
  // Even a contradictory l1_proof label on an unproved vault is downgraded.
  assert.equal(settlementLabel("l1_proof", false), "No L1 settlement proof");
  assert.equal(
    venueSettlement({ kind: "clmm", of: { proofMode: "circuit_checked", l1Proved: false } }),
    "Node reports a venue circuit check (no L1 settlement proof)",
  );
  assert.equal(
    venueSettlement({ kind: "pool", holds: { proofMode: "l1_proof", l1Proved: false } }),
    "No L1 settlement proof",
  );
  assert.equal(
    venueSettlement({ kind: "dark-ladder", of: { proofMode: "l1_proof", l1Proved: true } }),
    "Node reports L1 batch proof support",
  );
});

test("only this venue's mode is evidence, including on a mixed network", () => {
  const of = { proofMode: "unproved", dealer: { proofMode: "circuit_checked" }, bands4Proven: true };
  for (const kind of ["notes", "clmm", "book", "hall", "claims", "dark-ladder", "scoring-dealer", "polytope-margin", "contract", "kernel"]) {
    assert.equal(venueSettlement({ kind, of }), settlementLabel("unproved"));
    assert.equal(venueSettlement({ kind, of: of.dealer }), settlementLabel("circuit_checked"));
  }
  for (const kind of ["pool", "proved"]) {
    assert.equal(venueSettlement({ kind, holds: of, of: of.dealer }), settlementLabel("unproved"));
    assert.equal(venueSettlement({ kind, holds: null }), settlementLabel(undefined));
  }
  assert.equal(venueSettlement({ kind: "agent", of }), undefined);
});

test("missing and unknown fields never imply verification", () => {
  for (const proofMode of [undefined, null, false, "proof", "committee_checked", "indicative_only", "__proto__", "constructor", ["l1_proof"]]) {
    assert.equal(venueSettlement({ kind: "polytope-margin", of: { proofMode, bands4Proven: true } }), "Settlement mode not reported by node");
  }
});

test("a market whose trades no proof covers is not offered where proofs settle", () => {
  for (const mode of ["unproved", "committee_checked", "circuit_checked", undefined]) assert.equal(takesActs(true, mode), false);
  assert.equal(takesActs(true, "l1_proof"), true);
  assert.equal(takesActs(false, "unproved"), false);
  assert.equal(takesActs(false, "l1_proof"), false);
});

test("venueTakesActs resolves direct mode and venueProofs fallback without enabling unproved writes", () => {
  const addr = "11".repeat(32), other = "22".repeat(32), missing = "33".repeat(32);
  const rows = [
    { venue: "darkLadder", address: addr, proofMode: "l1_proof" },
    { venue: "scoringDealer", address: other, proofMode: "circuit_checked" },
  ];
  assert.equal(venueProofMode("circuit_checked", rows, addr, "darkLadder"), "circuit_checked");
  assert.equal(venueProofMode(undefined, rows, addr, "darkLadder"), "l1_proof");
  assert.equal(venueProofMode(undefined, rows, other, "scoringDealer"), "circuit_checked");
  assert.equal(venueProofMode(undefined, rows, undefined, "darkLadder"), "l1_proof");
  // An unmatched address must never inherit another instance's l1_proof by venue name alone.
  assert.equal(venueProofMode(undefined, rows, missing, "darkLadder"), undefined);
  assert.equal(venueTakesActs(true, undefined, rows, missing, "darkLadder", true), false);
  assert.equal(venueTakesActs(true, "circuit_checked", rows, addr, "darkLadder", true), false);
  assert.equal(venueTakesActs(true, undefined, rows, addr, "darkLadder", true), true);
  assert.equal(venueTakesActs(true, "l1_proof", rows, addr, "darkLadder", false), false);
  assert.equal(venueTakesActs(true, undefined, [], addr, "darkLadder"), false);
  assert.equal(venueTakesActs(false, "circuit_checked", rows, other, "scoringDealer", false), false);
});

test("venueProofMode takes weaker mode on conflict, autopoietic-venue labels, and cover verification", () => {
  const provedAddr = "aa".repeat(32), unprovedAddr = "bb".repeat(32);
  const rows = [
    { venue: "scoringDealer", address: provedAddr, proofMode: "l1_proof" },
    { venue: "autopoieticVenue", address: unprovedAddr, proofMode: "unproved" },
  ];
  assert.equal(venueProofMode(undefined, rows, unprovedAddr, "scoringDealer"), undefined);
  assert.equal(venueTakesActs(true, undefined, rows, unprovedAddr, "scoringDealer", true), false);
  assert.equal(venueProofMode("l1_proof", rows, unprovedAddr, "autopoieticVenue"), "unproved");
  assert.equal(venueTakesActs(true, "l1_proof", rows, unprovedAddr, "autopoieticVenue", true), false);
  assert.equal(venueSettlement({ kind: "autopoietic-venue", of: { proofMode: "unproved", l1Proved: true } }), "Outside the L1 batch proof");
  assert.equal(venueSettlement({ kind: "autopoietic-venue", of: { proofMode: "l1_proof", l1Proved: true } }), "Node reports L1 batch proof support");
  assert.equal(isCoverVerified("l1_proof", true), true);
  assert.equal(isCoverVerified("circuit_checked", true), true);
  assert.equal(isCoverVerified("circuit_checked", true, true), false, "circuit_checked is not verified on a proof network");
  assert.equal(isCoverVerified("l1_proof", true, true), true);
  assert.equal(isCoverVerified("unproved", true), false);
  assert.equal(isCoverVerified("l1_proof", false), false);
  assert.equal(isCoverVerified(undefined, true), false);
  assert.match(unprovedNotice("trading on this venue"), /^Not yet proved on this network.*requires an L1 proof\.$/);
});
