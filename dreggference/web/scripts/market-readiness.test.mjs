// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { actionReadiness, canOpenBook, publicHallReady, registrationReadiness, sameDeployment, settlementMethod, snapshotMethod } from "../wallet-ext/src/readiness.ts";
import { marketReady, networkMethod } from "../src/lib/settlement.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";

const address = "ab".repeat(32), other = "cd".repeat(32);
const row = { address, venue: "directoryV2", proofMode: "l1_proof" };
const state = { venueProofs: [row], slot: "3", batches: "2" };
const names = { key_hex: address, v2: { nextSlot: "3", scope: other, snapshot: address, dirStateCommit: "ee".repeat(50) } };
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
  assert.equal(registrationReadiness("proof", state, { ...names, v2: {} }), "unknown");
  assert.equal(registrationReadiness("proof", state, { ...names, v2: { ...names.v2, nextSlot: -1 } }), "unknown");
  assert.equal(registrationReadiness("proof", state, { ...names, v2: { ...names.v2, nextSlot: 3 } }), "available");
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

test("a public bearer proof cannot stand in for private notes or another dealer", () => {
  const issuer = { ...row, venue: "claims" };
  const dealer = { ...row, venue: "scoringDealer", address: other };
  const mixed = { ...state, venueProofs: [issuer, dealer] };
  const here = { ...chain, state: () => mixed };
  const notes = { of: { address }, dealer };
  assert.equal(marketReady(here, mixed, "scoringDealer", other, dealer), true);
  assert.equal(marketReady(here, mixed, "claims", address, notes), false);
  assert.equal(marketReady(here, mixed, "claims", address, { ...notes, proofMode: "unproved" }), false);
  assert.equal(marketReady(here, mixed, "scoringDealer", other, { ...dealer, address }), false);
  assert.equal(marketReady(here, mixed, "scoringDealer", other, undefined), false);
});

test("a bound direct mode survives on legacy endpoints without an index", () => {
  const direct = { address, proofMode: "l1_proof" };
  assert.equal(actionReadiness("proof", "clmm", address, direct, {}), "available");
  assert.equal(actionReadiness("proof", "clmm", address, direct, { venueProofs: [] }), "unknown");
  assert.equal(actionReadiness("proof", "clmm", address, direct, { l1Proved: false }), "unknown");
  assert.equal(actionReadiness("proof", "clmm", other, direct, {}), "unknown");
});

test("a delayed status or a row for the issuer does not enable a public bid", () => {
  const hall = { ...row, venue: "hall" }, issuer = { ...row, address: other, venue: "claims" };
  const listed = { ...issuer, hall }, market = { ...state, venueProofs: [issuer, hall] };
  const status = { settled_by: "proof", certified_seq: 1, vault: { seq: 0 } };
  const method = snapshotMethod(net, status, state);
  assert.equal(method, "proof");
  assert.equal(snapshotMethod(net, status, {}), "unknown");
  assert.equal(snapshotMethod({ proved: true }, undefined, state), "unknown");
  assert.equal(snapshotMethod(net, { ...status, certified_seq: 2 }, state), "unknown");
  assert.equal(snapshotMethod(net, { ...status, batches: null }, state), "unknown");
  assert.equal(snapshotMethod(net, { ...status, batches: 2, certified_seq: 2 }, state), "proof");
  assert.equal(snapshotMethod(net, { ...status, batches: 1 }, state), "unknown");
  assert.equal(publicHallReady(method, market, market, listed), true);
  for (const rows of [[issuer], [hall, hall], [{ ...hall, venue: "claims" }]]) {
    assert.equal(publicHallReady(method, market, { ...market, venueProofs: rows }, listed), false);
  }
});

test("a first offer uses the creation mode only at an unoccupied address", () => {
  const markets = { ...state, books: [], ownBookProofMode: "circuit_checked",
    openSharedBook: { address: other, proofMode: "l1_proof" } };
  const canOpen = (s, m, shared = true) => canOpenBook("proof", s, m, other, shared);
  assert.equal(canOpen(state, markets), true);
  assert.equal(canOpen(state, markets, false), false);
  assert.equal(canOpen(state, { ...markets, ownBookProofMode: "l1_proof" }, false), true);
  const occupied = [{ venue: "orderbook", address: other, proofMode: "unproved" }];
  assert.equal(canOpen({ ...state, venueProofs: occupied }, markets), false);
  assert.equal(canOpen(state, { ...markets, venueProofs: occupied }), false);
  assert.equal(canOpen(state, { ...markets, books: [{ address: other }] }), false);
  assert.equal(canOpen(state, { ...markets, slot: "4" }), false);
});
