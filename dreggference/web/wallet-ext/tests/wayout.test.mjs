// SPDX-License-Identifier: AGPL-3.0-or-later
// What a wallet keeps for the day its network is gone. `node --test wallet-ext/tests/`
import assert from "node:assert/strict";
import { test } from "node:test";
import { withPage } from "../src/wayout.ts";

const shown = (seq, path = "aa" + seq) => ({ seq: String(seq), lamports: "5", nonce: "1", account_hex: "00", opening_hex: path, package_hex: "00".repeat(40_000), owner_hex: null, data_hex: null, number: null, escape: { one_time: "01" } });

test("a wallet keeps the account under each of the last batches it saw, the newest first", () => {
  let w;
  // Batches come out of order when two looks cross.
  for (const seq of [1, 2, 4, 3, 5, 6, 7, 8, 9, 10]) w = withPage(w, "v", "a", shown(seq)) ?? assert.fail("nothing new");
  assert.deepEqual(w.kept.map(p => p.seq), ["10", "9", "8", "7", "6", "5", "4", "3"]);
  // Not the header with its sample: Solana has the root.
  assert.ok(JSON.stringify(w).length < 2_000);
  assert.equal(withPage(w, "v", "a", shown(10)), undefined, "the same again is nothing new");
  // Another batch in the place of one that never settled.
  assert.equal(withPage(w, "v", "a", shown(10, "bb")).kept[0].opening_hex, "bb");
  assert.deepEqual(withPage(w, "another vault", "a", shown(1)).kept.map(p => p.seq), ["1"]);
  assert.deepEqual(withPage(w, "v", "another account", shown(1)).kept.map(p => p.seq), ["1"]);
  assert.equal(withPage(undefined, "v", "a", { ...shown(1), opening_hex: undefined }), undefined, "an older node shows no path that can be kept");
});
