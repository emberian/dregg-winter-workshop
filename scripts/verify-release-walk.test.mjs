// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import test from "node:test";
import { base58 } from "../dreggference/web/wallet-ext/src/wire.ts";
import { execFileSync } from "node:child_process";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, unlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { verifyPrivate, verifyWalk } from "./verify-release-walk.mjs";

const pin = "14".repeat(20), vault = "bc".repeat(32);
const launch = "Browser network " + JSON.stringify({ commit: pin, vault, settledBy: "proof" });
const log = launch + "\nwalk pass 6\n";
function walk() {
  const steps = [
    ["account"], ["deposit", { batches: 6 }],
    ["name", { posts: 1, interrupted: true, lease: "1000000", batches: 8 }],
    ["swap", { paid: "11238661", batches: 9 }], ["rest", { batches: 10 }],
    ["fill", { paid: "890198", owed: "3996000", batches: 13 }],
    ["collect", { lamports: "3991000", batches: 14 }],
    ["withdraw", { to: base58("01".repeat(32)), lamports: "100000000", batches: 15 }],
    ["no proof, no payment", { transactions: 2, l1Seq: 15, certified: 15, paid: "0" }],
    ["then a good proof pays", { to: base58("02".repeat(32)), lamports: "10000000", batches: 16 }],
    ["damaged proof refused", { transactions: 3, l1Seq: 16, certified: 16, refused: "InstructionError(0, Custom(202))", paid: "0" }],
    ["then a good proof pays", { to: base58("03".repeat(32)), lamports: "20000000", batches: 17 }],
    ["all settled by proof", { batches: 17, settlementsOnSolana: 17, withoutProof: 0 }],
  ];
  return { ok: true, build: pin, vault: base58(vault), unwalked: {}, seconds: 20,
    walked: steps.map(([name, data], at) => ({ name, at, ...data })) };
}

test("a report is for one build, one proof vault and one complete browser exit", () => {
  assert.deepEqual(verifyWalk(walk(), log, pin), {
    build: pin, vault: base58(vault), seconds: 20, batches: 17, settlements: 17, withoutProof: 0,
    namePosts: 1, paid: "100000000", controls: ["0", "0"], recovered: ["10000000", "20000000"],
  });
  for (const other of [launch, log + log, log.replace("6\n", "5\n"), log.replace(pin, "06".repeat(20)),
    log.replace(vault, "da".repeat(32)), log.replace("proof", "committee")])
    assert.throws(() => verifyWalk(walk(), other, pin));
  for (const change of [{ build: "ab".repeat(20) }, { ok: false }, { unwalked: { name: "skipped" } }, { seconds: 0 }])
    assert.throws(() => verifyWalk({ ...walk(), ...change }, log, pin));
});

test("a count alone cannot replace collection, refusal or recovery evidence", () => {
  for (const change of [
    s => s.splice(6, 1), s => s.splice(8, 4), s => s.reverse(),
    s => { s[2].posts++; }, s => { s[2].interrupted = false; }, s => { s[2].lease = "0"; },
    s => { s[3].paid = "0"; }, s => { s[5].owed = "3996001"; }, s => { s[6].batches = 8; },
    s => { s[7].lamports = "0"; }, s => { s[8].paid = "1"; }, s => { s[8].transactions = 0; },
    s => { s[9].batches = 15; }, s => { s[10].refused = "Custom(102)"; }, s => { s[10].paid = "1"; },
    s => { s[11].to = s[7].to; }, s => { s[11].lamports = "10000000"; },
    s => { s[12].withoutProof = 1; }, s => { s[12].settlementsOnSolana = 0; },
  ]) {
    const report = walk();
    change(report.walked);
    assert.throws(() => verifyWalk(report, log, pin));
  }
});

test("the private payment needs a successful isolated browser row, not a skip or a different pass", () => {
  const result = [launch, "✔ private: payout", "ℹ tests 1", "ℹ pass 1", "ℹ fail 0", "ℹ cancelled 0", "ℹ skipped 0", "ℹ todo 0"].join("\n");
  assert.equal(verifyPrivate(result, pin).journey, "private");
  for (const [from, to] of [["✔ private:", "✔ market:"], ["pass 1", "pass 0"], ["skipped 0", "skipped 1"],
    ["tests 1", "tests 2"], ["fail 0", "fail 1"], [pin, "ef".repeat(20)]])
    assert.throws(() => verifyPrivate(result.replace(from, to), pin));
});

test("rotation dispatches each walk once, retains a failure, and refuses a missing result", t => {
  const root = mkdtempSync(join(tmpdir(), "released-walk-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const state = join(root, "watch"), worker = join(root, "work"), current = join(root, "current");
  const watch = fileURLToPath(new URL("./watch-release-walks.sh", import.meta.url));
  const run = (after = "") => execFileSync("bash", [watch, root, state, worker, "0"],
    { env: { ...process.env, RELEASE_WALK_SCOPE: "both", RELEASE_WALK_AFTER: after }, encoding: "utf8" });
  const offer = build => {
    const dir = join(root, build.slice(0, 9));
    mkdirSync(dir);
    writeFileSync(join(dir, "COMMIT"), build + "\n");
    symlinkSync(dir, current);
  };
  writeFileSync(worker, `#!/bin/bash
set -eu
[[ "$(cat "$1/COMMIT")" = "$2" ]]
mkdir "$3"
if [[ $4 == private ]]; then exit 1; fi
if [[ $2 == ${pin} ]]; then
  cp -R "$1/sample/." "$3/"
else
  echo 'not a report' > "$3/verified.json"
fi
`, { mode: 0o700 });
  assert.equal(run(), "");
  offer(pin);
  const sample = join(current, "sample");
  mkdirSync(join(sample, "evidence"), { recursive: true });
  writeFileSync(join(sample, "evidence", "walk.json"), JSON.stringify(walk()));
  writeFileSync(join(sample, "run.log"), log);
  writeFileSync(join(sample, "verified.json"), JSON.stringify(verifyWalk(walk(), log, pin)));
  assert.equal(run(pin), "");
  assert.match(run(), /public\tpassed\t0\n.*private\tfailed\t1/);
  assert.equal(run(), "");
  unlinkSync(current);
  offer("8e".repeat(20));
  assert.match(run(), /public\tfailed\t2\n.*private\tfailed\t1/);
  assert.equal(run(), "");
  assert.equal(readFileSync(join(state, "results.tsv"), "utf8").trim().split("\n").length, 4);
});

test("a different node or module pin stops the release before it can start a network", t => {
  const root = mkdtempSync(join(tmpdir(), "release-pin-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const run = fileURLToPath(new URL("./walk-release.sh", import.meta.url));
  const markers = ["COMMIT", "OF", "webtree/src/wasm/COMMIT"];
  mkdirSync(join(root, "webtree/src/wasm"), { recursive: true });
  for (const bad of markers) {
    for (const m of markers) writeFileSync(join(root, m), m === bad ? "0".repeat(40) : pin);
    assert.throws(() => execFileSync("bash", [run, root, pin, join(root, "unused")],
      { stdio: "pipe" }), e => e.status !== 0 && e.stderr.toString().includes("Wrong build in " + bad));
  }
});

test("a new bundle is reserved while the first job waits and survives rotation", t => {
  const root = mkdtempSync(join(tmpdir(), "rotation-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const state = join(root, "watch"), worker = join(root, "work");
  const watch = fileURLToPath(new URL("./watch-release-walks.sh", import.meta.url));
  const next = "81".repeat(20);
  for (const build of [pin, next]) {
    const dir = join(root, build.slice(0, 9));
    mkdirSync(dir);
    writeFileSync(join(dir, "COMMIT"), build);
  }
  symlinkSync(pin.slice(0, 9), join(root, "current"));
  writeFileSync(worker, `#!/bin/bash
set -eu
root=$(dirname "$0")
[[ "$(cat "$1/COMMIT")" == "$2" ]]
if [[ $2 == ${pin} && $4 == public ]]; then
  ln -sfn ${next.slice(0, 9)} "$root/current"
  for n in {1..100}; do
    if [[ -e "$root/watch/${next}/bundle/COMMIT" ]]; then break; fi
    sleep 0.02
  done
  test -f "$root/watch/${next}/bundle/COMMIT"
  mv "$root/${next.slice(0, 9)}" "$root/retired"
fi
exit 17
`, { mode: 0o700 });
  const output = execFileSync("bash", [watch, root, state, worker, "2"],
    { env: { ...process.env, RELEASE_WALK_SCOPE: "both", RELEASE_WALK_AFTER: "" }, encoding: "utf8" });
  assert.deepEqual(output.trim().split("\n").map(line => line.split("\t").slice(1)),
    [pin, next].flatMap(build => ["public", "private"].map(mode => [build, mode, "failed", "17"])));
  assert.equal(readFileSync(join(root, "retired", "COMMIT"), "utf8"), next);
});

test("public-only observation never schedules or credits another walk", t => {
  const root = mkdtempSync(join(tmpdir(), "public-release-"));
  t.after(() => rmSync(root, { recursive: true, force: true }));
  const state = join(root, "state"), worker = join(root, "work"), offered = join(root, pin.slice(0, 9));
  const watch = fileURLToPath(new URL("./watch-release-walks.sh", import.meta.url));
  mkdirSync(offered);
  writeFileSync(join(offered, "COMMIT"), pin);
  symlinkSync(offered, join(root, "current"));
  writeFileSync(worker, '#!/bin/bash\necho "$4" >> "$(dirname "$0")/runs"\nexit 17\n', { mode: 0o700 });
  const run = scope => execFileSync("bash", [watch, root, state, worker, "0"],
    { env: { ...process.env, RELEASE_WALK_SCOPE: scope, RELEASE_WALK_AFTER: "" }, encoding: "utf8", stdio: "pipe" });
  assert.throws(() => run("typo"), e => e.stderr.toString().includes("RELEASE_WALK_SCOPE"));
  assert.match(run("public"), /public\tfailed\t17/);
  assert.equal(run("public"), "");
  assert.equal(readFileSync(join(root, "runs"), "utf8"), "public\n");
  assert.equal(readFileSync(join(state, "results.tsv"), "utf8").trim().split("\n").length, 1);
});
