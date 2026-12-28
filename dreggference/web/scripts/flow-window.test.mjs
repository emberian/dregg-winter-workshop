// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { orderStop, readFlowWindow, unavailable } from "../wallet-ext/src/flow-window.ts";

const weighted = { first: "0", endExclusive: "64", required: true };
const proposal = (seq, refused = null) => ({
  seq: String(seq), slot: "499999", flow_window: { first: "0", end_exclusive: "64",
    next_seq: String(seq), covered: seq < 64, refused },
});

test("a weighted market closes on its proposal number, even if the page still shows an earlier batch", () => {
  assert.equal(orderStop(weighted, proposal(63), "62"), undefined);
  assert.match(orderStop(weighted, proposal(64), "63"), /ended at batch 63/);
  assert.match(orderStop(weighted, proposal(79, "no pads"), "59"), /ended at batch 63/);
  assert.match(orderStop(weighted, { seq: "79" }, "62"), /ended at batch 63/);
  assert.match(orderStop(weighted, proposal(34, "another committee"), "34"), /cannot accept/);
  assert.equal(orderStop(weighted, proposal(41), "42"), unavailable);
  assert.equal(orderStop(weighted, { ...proposal(63), seq: "62" }, "60"), unavailable);
  for (const changed of [{ first: "1" }, { end_exclusive: "65" }, { covered: false }, { refused: 0 }]) {
    assert.equal(orderStop(weighted, { ...proposal(63), flow_window: { ...proposal(63).flow_window, ...changed } }, "61"), unavailable);
  }
});

test("equal-seat keys can remain usable outside the share proof interval when the producer admits the proposal", () => {
  for (const w of [{ ...weighted, required: false }, { first: "0", endExclusive: "64" }]) {
    assert.equal(orderStop(w, proposal(71), "70"), undefined);
    assert.match(orderStop(w, proposal(71, "not covered"), "70"), /ended/);
  }
});

test("large counters and the exclusive upper bound survive without numeric rounding", () => {
  const w = readFlowWindow({ first: "9007199254740993", endExclusive: "9007199254740995", required: true });
  assert.match(orderStop(w, { seq: "9007199254740992" }, "1"), /open at batch/);
  assert.equal(orderStop(w, { seq: "9007199254740994" }, "1"), undefined);
  assert.match(orderStop(w, { seq: "9007199254740995" }, "1"), /ended/);
  for (const bad of [null, {}, { first: "00" }, { first: "64" }, { endExclusive: "18446744073709551616" }, { required: 1 }])
    assert.throws(() => readFlowWindow(bad && { ...weighted, ...bad, ...(Object.keys(bad).length ? {} : { first: 0 }) }));
});
