// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { settlementLabel, takesActs, venueSettlement } from "../src/lib/settlement.ts";

test("settlement badges distinguish L1, circuit and committee, and retire indicative_only", () => {
  assert.equal(settlementLabel("l1_proof"), "Settled in L1 batch proof");
  assert.equal(settlementLabel("circuit_checked"), "Verified by venue circuit");
  assert.equal(settlementLabel("committee_checked"), "Committee-checked (not yet in L1 batch proof)");
  assert.equal(settlementLabel("indicative_only"), "Settlement mode not reported by node");
});

test("unproved L1 vaults never present a venue as proof-settled", () => {
  assert.equal(settlementLabel("circuit_checked", false), "Verified by venue circuit (L1 settled by committee, not proof)");
  assert.equal(settlementLabel("committee_checked", false), "Committee-checked (L1 settled by committee, not proof)");
  // Even a contradictory l1_proof label on an unproved vault is downgraded.
  assert.equal(settlementLabel("l1_proof", false), "L1 settled by committee (not proof)");
  assert.equal(
    venueSettlement({ kind: "clmm", of: { proofMode: "circuit_checked", l1Proved: false } }),
    "Verified by venue circuit (L1 settled by committee, not proof)",
  );
  assert.equal(
    venueSettlement({ kind: "pool", holds: { proofMode: "l1_proof", l1Proved: false } }),
    "L1 settled by committee (not proof)",
  );
  assert.equal(
    venueSettlement({ kind: "dark-ladder", of: { proofMode: "l1_proof", l1Proved: true } }),
    "Settled in L1 batch proof",
  );
});

test("only this venue's mode is evidence, including on a mixed network", () => {
  const of = { proofMode: "committee_checked", dealer: { proofMode: "circuit_checked" }, bands4Proven: true };
  for (const kind of ["notes", "clmm", "book", "hall", "claims", "dark-ladder", "scoring-dealer", "polytope-margin", "contract", "kernel"]) {
    assert.equal(venueSettlement({ kind, of }), settlementLabel("committee_checked"));
    assert.equal(venueSettlement({ kind, of: of.dealer }), settlementLabel("circuit_checked"));
  }
  for (const kind of ["pool", "proved"]) {
    assert.equal(venueSettlement({ kind, holds: of, of: of.dealer }), settlementLabel("committee_checked"));
    assert.equal(venueSettlement({ kind, holds: null }), settlementLabel(undefined));
  }
  assert.equal(venueSettlement({ kind: "agent", of }), undefined);
});

test("missing and unknown fields never imply verification", () => {
  for (const proofMode of [undefined, null, false, "proof", "indicative_only", "__proto__", "constructor", ["l1_proof"]]) {
    assert.equal(venueSettlement({ kind: "polytope-margin", of: { proofMode, bands4Proven: true } }), "Settlement mode not reported by node");
  }
});

test("a market whose trades no proof covers is not offered where proofs settle", () => {
  for (const mode of ["committee_checked", "circuit_checked", undefined]) assert.equal(takesActs(true, mode), false);
  assert.equal(takesActs(true, "l1_proof"), true);
  assert.equal(takesActs(false, "committee_checked"), true);
});
