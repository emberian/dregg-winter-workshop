// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { wayOut } from "../src/lib/way_out.ts";

test("nobody is promised a way out before the page knows how their wallet was made", () => {
  for (const into of ["account", "notes"]) {
    assert.doesNotMatch(wayOut(into, "code"), /passkey/);
    assert.match(wayOut(into, undefined), /only if you have the wallet’s recovery code.* passkey made has no code, and no way out yet/);
    assert.match(wayOut(into, "passkey"), /no command takes SOL out .* passkey made yet, or out of its private notes/);
    assert.doesNotMatch(wayOut(into, "passkey"), /can go back to Solana/);
  }
});

test("a trade and a payment link say what has no way out, whatever the wallet is", () => {
  for (const keys of ["code", "passkey", undefined]) {
    assert.match(wayOut("trade", keys), /pool, order book, hall, market, bounty or agent has no way out/);
    assert.match(wayOut("link", keys), /nobody had claimed by the last settled batch/);
  }
  for (const keys of ["passkey", undefined]) assert.match(wayOut("trade", keys), /passkey made has none/);
});
