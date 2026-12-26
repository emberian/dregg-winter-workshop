// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { settlementLabel, venueSettlement } from "../src/lib/settlement.ts";

test("settlement badges distinguish L1, circuit, committee and preview", () => {
  assert.equal(settlementLabel("l1_proof"), "Settled in L1 batch proof");
  assert.equal(settlementLabel("circuit_checked"), "Verified by venue circuit");
  assert.equal(settlementLabel("committee_checked"), "Committee-checked (not yet in L1 batch proof)");
  assert.equal(settlementLabel("indicative_only"), "Indicative preview queue — no assets move");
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
  for (const proofMode of [undefined, null, false, "proof", "__proto__", "constructor", ["l1_proof"]]) {
    assert.equal(venueSettlement({ kind: "polytope-margin", of: { proofMode, bands4Proven: true } }), "Settlement mode not reported by node");
  }
});
