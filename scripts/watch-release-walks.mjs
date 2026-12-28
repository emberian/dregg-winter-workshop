// SPDX-License-Identifier: AGPL-3.0-or-later
// Called by watch-release-walks.sh with its state lock held. Detect pointer
// changes even during a long queue or browser run. Never occupy a slot to
// wait for a publication.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { once } from "node:events";
import { appendFileSync, closeSync, existsSync, lstatSync, mkdirSync, mkdtempSync, openSync,
  readFileSync, readdirSync, realpathSync, renameSync, rmSync, statfsSync, watch } from "node:fs";
import { join } from "node:path";
import { verifyEvidence } from "./verify-release-walk.mjs";

const [root, state, worker] = process.argv.slice(2, 5).map(p => realpathSync(p));
const seconds = Number(process.argv[5]);
const scope = process.env.RELEASE_WALK_SCOPE ?? "both";
assert.ok(["both", "public"].includes(scope), "RELEASE_WALK_SCOPE must be public or both");
const modes = scope === "public" ? ["public"] : ["public", "private"];
assert.ok(Number.isSafeInteger(seconds) && seconds >= 0 && seconds <= 2147483);
const revision = /^[a-f0-9]{40}$/;
const ledger = join(state, "results.tsv"), done = new Set(), queued = new Set();
if (existsSync(ledger)) {
  const text = readFileSync(ledger, "utf8");
  for (const row of text.split("\n").slice(0, -1)) {
    const [, pin, mode, result, rc] = row.split("\t");
    if (revision.test(pin) && ["public", "private"].includes(mode) &&
        ["passed", "failed", "interrupted"].includes(result) && /^\d+$/.test(rc)) done.add(pin + "/" + mode);
  }
  if (text && !text.endsWith("\n")) appendFileSync(ledger, "\n");
}

function record(pin, mode, result, code) {
  const line = [new Date().toISOString(), pin, mode, result, code].join("\t");
  appendFileSync(ledger, line + "\n", { flush: true });
  done.add(pin + "/" + mode);
  console.log(line);
}

async function run(pin, base, mode) {
  if (done.has(pin + "/" + mode)) return;
  const dir = join(base, mode);
  if (existsSync(dir)) {
    // An interrupted attempt must be visible and may not post again.
    record(pin, mode, "interrupted", 2);
    return;
  }
  mkdirSync(dir);
  const out = join(dir, "evidence"), log = join(dir, "worker.log");
  const fd = openSync(log, "wx");
  let rc = 2;
  try {
    const child = spawn(worker, [join(base, "bundle"), pin, out, mode], { stdio: ["ignore", fd, fd] });
    const [exit] = await once(child, "exit");
    if (exit === 0) {
      assert.ok(lstatSync(join(out, "verified.json")).isFile());
      const actual = JSON.parse(readFileSync(join(out, "verified.json"), "utf8"));
      assert.deepEqual(actual, verifyEvidence(out, pin, mode));
    }
    rc = exit ?? 2;
  } catch (e) {
    appendFileSync(fd, "Result could not be verified: " + e.message + "\n");
  } finally { closeSync(fd); }
  record(pin, mode, rc === 0 ? "passed" : "failed", rc);
}

let tail = Promise.resolve();
function enqueue(pin) {
  if (queued.has(pin)) return;
  queued.add(pin);
  const base = join(state, pin);
  tail = tail.then(async () => {
    for (const mode of modes) await run(pin, base, mode);
    // Only the private snapshot is released. Results survive rotation.
    rmSync(join(base, "bundle"), { recursive: true, force: true });
  });
}

function inspect() {
  let staging;
  try {
    const dir = realpathSync(join(root, "current"));
    const pin = readFileSync(join(dir, "COMMIT"), "utf8").trim();
    assert.ok(revision.test(pin) && dir === join(root, pin.slice(0, 9)), "inconsistent publication path");
    if (pin === process.env.RELEASE_WALK_AFTER || queued.has(pin) ||
        modes.every(mode => done.has(pin + "/" + mode))) return;
    const base = join(state, pin);
    if (!existsSync(join(base, "bundle"))) {
      const disk = statfsSync(state);
      const mb = Number(process.env.RELEASE_WALK_FREE_MB ?? 0);
      if (disk.bavail * disk.bsize < mb * 1024 * 1024) throw Error("insufficient space to reserve a release");
      mkdirSync(base, { recursive: true });
      staging = mkdtempSync(join(base, ".reserve-"));
      execFileSync("cp", ["-a", "--reflink=auto", dir + "/.", staging]);
      assert.equal(readFileSync(join(staging, "COMMIT"), "utf8").trim(), pin);
      renameSync(staging, join(base, "bundle"));
      staging = undefined;
    }
    enqueue(pin);
  } catch (e) {
    if (staging) rmSync(staging, { recursive: true, force: true });
    if (e.code !== "ENOENT") console.error("Publication not reserved:", e.message);
  }
}

// Recover an already reserved, possibly no longer advertised, revision.
for (const pin of readdirSync(state)) {
  if (revision.test(pin) && existsSync(join(state, pin, "bundle"))) enqueue(pin);
}
const updates = seconds && watch(root, (_, file) => { if (!file || file === "current") inspect(); });
inspect();
if (updates) {
  const fallback = setInterval(inspect, 300000);
  await new Promise(resolve => setTimeout(resolve, seconds * 1000));
  clearInterval(fallback);
  updates.close();
}
await tail;
