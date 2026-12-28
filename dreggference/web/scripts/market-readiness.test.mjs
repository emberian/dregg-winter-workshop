// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { actionReadiness, registrationReadiness, sameDeployment, settlementMethod } from "../wallet-ext/src/readiness.ts";
import { marketReady, networkMethod } from "../src/lib/settlement.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";

const address = "ab".repeat(32), other = "cd".repeat(32);
const row = { address, venue: "directoryV2", proofMode: "l1_proof" };
const state = { venueProofs: [row], slot: "3", batches: "2" };
const names = { key_hex: address, v2: { nextSlot: "3" } };
const net = { vault: address, anchor: "a", instance: "b", sequencer: "http://127.0.0.1:1234" };
const chain = {
  network: () => net, link: () => ({ is: "up" }), status: () => ({ settled_by: "proof" }),
  runs: () => ({ markets: true }), state: () => state,
};

test("a legacy proof status describes settlement without authorizing a venue", () => {
  assert.equal(networkMethod(chain), "proof");
  assert.equal(marketReady(chain, state, "clmm", address, undefined), false);
  assert.equal(networkMethod({ ...chain, link: () => ({ is: "down" }) }), "unknown");
  assert.equal(settlementMethod({}, {}), "unknown");
  assert.equal(settlementMethod({ name: "Playground" }, { settled_by: "committee" }), "unsupported");
  assert.equal(settlementMethod({ settledBy: "proof" }, { l1Proved: false }), "unknown");
  assert.equal(settlementMethod({ settledBy: "committee" }, { settled_by: "proof" }), "unknown");
  assert.equal(settlementMethod({ proved: true }, { settled_by: "future" }), "unknown");
});

test("setup and each service at the directory account have independent evidence", () => {
  assert.equal(registrationReadiness("proof", {}, { ...names, v2: null }), "awaiting_setup");
  assert.equal(registrationReadiness("proof", {}, undefined), "unknown");
  assert.equal(registrationReadiness("proof", {}, names), "unknown");
  assert.equal(registrationReadiness("proof", state, names), "available");
  assert.equal(registrationReadiness("unknown", state, names), "unknown");
  assert.equal(registrationReadiness("unsupported", state, names), "unsupported");
  assert.equal(directoryProof(state, address, "studio"), false);
  for (const rows of [[{ ...row, venue: "studio" }], [{ ...row, address: other }], [row, row],
    [row, { ...row, proofMode: "unproved" }], [{ ...row, l1Proved: false }], [{ ...row, proofMode: "unknown" }]]) {
    assert.equal(registrationReadiness("proof", { venueProofs: rows }, names), "unknown");
  }
  assert.equal(registrationReadiness("proof", { venueProofs: [{ ...row, proofMode: "unproved" }] }, names), "unsupported");
});

test("old deployment responses and different slots cannot unlock an order", () => {
  assert.equal(sameDeployment(net, { ...net }), true);
  for (const key of ["anchor", "vault", "instance", "sequencer"]) assert.equal(sameDeployment(net, { ...net, [key]: "other" }), false);
  const dealer = { ...row, venue: "scoringDealer" };
  const market = { ...state, venueProofs: [dealer] };
  const here = { ...chain, state: () => market };
  const canTrade = (c, m = market) => marketReady(c, m, "scoringDealer", address, dealer);
  assert.equal(canTrade(here), true);
  assert.equal(canTrade(here, { ...market, slot: "2" }), false);
  assert.equal(canTrade({ ...here, status: () => ({ settled_by: "committee" }) }), false);
  assert.equal(canTrade({ ...here, status: () => ({ settled_by: "proof", vault: { frozen: true } }) }), false);
  assert.equal(canTrade({ ...here, light: () => ({ error: "wrong header" }) }), false);
  assert.equal(canTrade({ ...here, state: () => state }), false);
  assert.equal(canTrade(here, { ...market, l1Proved: false }), false);
  assert.equal(canTrade(here, { ...market, venueProofs: [dealer, { ...dealer, proofMode: "unproved" }] }), false);
  assert.equal(actionReadiness("proof", "claims", address, undefined, market), "unknown");
  assert.equal(actionReadiness("proof", "scoringDealer", address, { proofMode: "unproved" }, market), "unknown");
});
