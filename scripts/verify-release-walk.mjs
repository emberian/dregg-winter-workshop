// SPDX-License-Identifier: AGPL-3.0-or-later
// Validate the run's report against the actual launcher and its terminal
// result. The browser walk checks the transactions and the proof instructions.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import { base58 } from "../dreggference/web/wallet-ext/src/wire.ts";

const stages = ["account", "deposit", "name", "swap", "rest", "fill", "collect", "withdraw",
  "no proof, no payment", "then a good proof pays", "damaged proof refused", "then a good proof pays", "all settled by proof"];

function launched(log, pin) {
  assert.match(pin, /^[a-f0-9]{40}$/);
  const networks = log.split("\n").filter(s => s.startsWith("Browser network "));
  assert.equal(networks.length, 1, "expected one local network");
  const network = JSON.parse(networks[0].slice("Browser network ".length));
  assert.equal(network.commit, pin);
  assert.equal(network.settledBy, "proof");
  assert.match(network.vault, /^(?!0{64})[a-f0-9]{64}$/);
  return network;
}

// The isolated private row compares both new payout commitments, the spent
// input and the reopened balances against the reviewed minimum. A session
// that only created a network, or skipped that row, is not a result.
export function verifyPrivate(log, pin) {
  const network = launched(log, pin);
  assert.equal(log.match(/^✔ private: .+$/gm)?.length, 1);
  for (const [key, value] of [["tests", 1], ["pass", 1], ["fail", 0], ["cancelled", 0], ["skipped", 0], ["todo", 0]]) {
    assert.deepEqual(log.match(new RegExp("^ℹ " + key + " .*$", "gm")), ["ℹ " + key + " " + value]);
  }
  return { build: pin, vault: base58(network.vault), journey: "private", passed: 1 };
}

export function verifyWalk(report, log, pin) {
  const network = launched(log, pin);
  assert.equal(report.build, pin);
  assert.equal(report.vault, base58(network.vault));
  assert.equal(report.ok, true);
  assert.deepEqual(report.unwalked, {});
  assert.deepEqual(report.walked.map(s => s.name), stages);
  assert.deepEqual(log.match(/^walk pass .*$/gm), ["walk pass 6"]);
  const [, , name, swap, , fill, collect, withdrawal, missing, first, damaged, second, final] = report.walked;
  assert.equal(name.posts, 1);
  assert.equal(name.interrupted, true);
  assert.ok(BigInt(name.lease) > 0n);
  assert.ok(BigInt(swap.paid) > 0n && BigInt(fill.paid) > 0n);
  assert.equal(BigInt(collect.lamports) + 5000n, BigInt(fill.owed));
  assert.equal(withdrawal.lamports, "100000000");
  assert.equal(first.lamports, "10000000");
  assert.equal(second.lamports, "20000000");
  for (const { to } of [withdrawal, first, second]) assert.match(to, /^[1-9A-HJ-NP-Za-km-z]{32,44}$/);
  assert.equal(new Set([withdrawal.to, first.to, second.to]).size, 3);
  for (const [control, resumed] of [[missing, first], [damaged, second]]) {
    assert.equal(control.paid, "0");
    assert.ok(control.transactions > 0 && control.certified >= control.l1Seq && resumed.batches > control.l1Seq);
  }
  assert.match(damaged.refused, /Custom\(20[2-5]\)/);
  let last = 0, at = 0;
  for (const s of report.walked) {
    assert.ok(Number.isFinite(s.at) && s.at >= at);
    at = s.at;
    if (s.batches !== undefined) {
      assert.ok(Number.isSafeInteger(s.batches) && s.batches >= last);
      last = s.batches;
    }
  }
  assert.ok(Number.isFinite(report.seconds) && report.seconds >= at);
  assert.equal(final.withoutProof, 0);
  assert.ok(Number.isSafeInteger(final.settlementsOnSolana) && final.settlementsOnSolana > 0);
  assert.ok(Number.isSafeInteger(final.batches) && final.batches > 0);
  assert.equal(final.batches, second.batches);
  return { build: pin, vault: report.vault, seconds: report.seconds, batches: final.batches,
    settlements: final.settlementsOnSolana, withoutProof: final.withoutProof, namePosts: name.posts,
    paid: withdrawal.lamports, controls: [missing.paid, damaged.paid], recovered: [first.lamports, second.lamports] };
}

export function verifyEvidence(dir, pin, mode) {
  assert.ok(mode === "private" || mode === "public");
  const log = readFileSync(join(dir, "run.log"), "utf8");
  return mode === "private" ? verifyPrivate(log, pin)
    : verifyWalk(JSON.parse(readFileSync(join(dir, "evidence/walk.json"), "utf8")), log, pin);
}

if (process.argv[1] && resolve(process.argv[1]) === fileURLToPath(import.meta.url)) {
  const [, , dir, pin, mode = "public"] = process.argv;
  const summary = verifyEvidence(dir, pin, mode);
  writeFileSync(join(dir, "verified.json"), JSON.stringify(summary) + "\n", { flag: "wx" });
  console.log("Verified release walk", JSON.stringify(summary));
}
