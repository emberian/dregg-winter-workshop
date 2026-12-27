// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { NEW_PASSKEY, wayOut } from "../src/lib/way_out.ts";

test("passkey, recovery-code, and unknown wallets all advertise frozen-vault withdrawal for SOL and bridged tokens", () => {
  assert.doesNotMatch(NEW_PASSKEY, /no command takes the SOL out yet/);
  assert.match(NEW_PASSKEY, /origin/);
  for (const into of ["account", "notes"]) {
    assert.match(wayOut(into, "code"), /SOL and bridged tokens.*Frozen exit.*--recovery-code/);
    assert.match(wayOut(into, "passkey"), /SOL and bridged tokens.*Frozen exit.*passkey.*--bundle.*origin/);
    assert.match(wayOut(into, undefined), /SOL and bridged tokens.*Frozen exit/);
    assert.doesNotMatch(wayOut(into, "passkey"), /no command takes SOL out|no way out yet/);
  }
});

test("payment links and trades report truthful frozen-vault recovery status", () => {
  for (const keys of ["code", "passkey", undefined]) {
    assert.match(wayOut("link", keys), /unclaimed payment link.*SOL and bridged tokens.*Frozen exit.*--link/);
    assert.doesNotMatch(wayOut("link", keys), /no command takes out/);
    assert.match(wayOut("trade", keys), /pool, order book, hall, market, bounty or agent — SOL or bridged tokens — has no general way out/);
    assert.match(wayOut("trade", keys), /SOL and bridged tokens/);
  }
  assert.match(wayOut("trade", "passkey"), /passkey signs directly on this origin/);
});
