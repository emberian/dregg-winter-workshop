// SPDX-License-Identifier: AGPL-3.0-or-later
import test from "node:test";
import assert from "node:assert/strict";
import { NEW_PASSKEY, escapeCommand, followerPlace, wayOut } from "../src/lib/way_out.ts";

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

test("where to ask when the network is gone and escape commands name --from", () => {
  assert.match(followerPlace("https://keeper.solsqrd.dregg.pro/"), /https:\/\/keeper\.solsqrd\.dregg\.pro\b.*holding no keys/);
  assert.match(followerPlace(""), /public follower on another machine/);
  assert.match(
    escapeCommand("code", { address: "Acct111", follower: "https://keeper.solsqrd.dregg.pro/" }),
    /^solana-squared escape .*--address Acct111 .*--recovery-code code\.txt --from https:\/\/keeper\.solsqrd\.dregg\.pro$/,
  );
  assert.match(
    escapeCommand("notes", { follower: "https://keeper.solsqrd.dregg.pro" }),
    /^solana-squared escape .*--notes --recovery-code code\.txt --to <your Solana address> --from https:\/\/keeper\.solsqrd\.dregg\.pro$/,
  );
  assert.match(
    escapeCommand("signer", { address: "Ed25519Acct", follower: "http://127.0.0.1:18820" }),
    /^solana-squared escape .*--address Ed25519Acct --signer-key owner\.json --to <your Solana address> --from http:\/\/127\.0\.0\.1:18820$/,
  );
});
