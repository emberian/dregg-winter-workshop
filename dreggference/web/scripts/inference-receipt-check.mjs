#!/usr/bin/env node
// Node 22.18+. Never traverse a job directory or echo input in diagnostics.
// Only --export reads stdin. The default checks use public data and parser tests.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { checkInferenceReport, projectionPlan, publishedInference } from "../src/flows/inference-receipt.ts";

const plan = projectionPlan();
function requireLine(ok, message) {
  if (!ok) throw Error(message);
}

// DpwPackedGpuStats is printed after each accepted projection, then once
// at the reference transcript comparison. No timings or log text leave here.
function stats(line, n) {
  const match = /DpwPackedGpuStats \{ ([^{}]+) \}$/.exec(line);
  requireLine(match, "Missing packed counters");
  const fields = new Map();
  for (const field of match[1].split(", ")) {
    const [key, raw] = field.split(": ");
    requireLine(!fields.has(key), "Repeated counter");
    if (/^\d+$/.test(raw)) fields.set(key, Number(raw));
  }
  const expected = {
    staged_ksks: 1, packed_queries: n, multi_barriers: n,
    compact_stream_receipts: n, verified_receipts: n, sk_reads: n,
    rejected_queries: 0, rejected_sk_reads: 0, tab_ticks_released: 0, tab_ticks_blocked: 0,
    ksk_upload_bytes: 118784, query_bytes: plan[n - 1].queryBytes, response_bytes: plan[n - 1].replyBytes,
  };
  for (const [key, count] of Object.entries(expected)) {
    requireLine(fields.get(key) === count, `Unexpected ${key} at answer ${n}`);
  }
  return {
    receipts: fields.get("verified_receipts"), decryptions: fields.get("sk_reads"),
    keyBytes: fields.get("ksk_upload_bytes"), queryBytes: fields.get("query_bytes"),
    replyBytes: fields.get("response_bytes"),
  };
}

function aggregate(log) {
  // private_purchase.rs::serve and private_step.rs::project_rotated log
  // acknowledgements and projections on two processes' stderr. The ack for
  // projection 24 can appear just before or just after its counter line.
  let phase = "funding", n = 0, acknowledged = 0, workerTick, totals, proofBytes, packageBytes, worker, buyer;
  function advance(from, to) {
    requireLine(phase === from, "Missing, repeated or out-of-order purchase event");
    phase = to;
  }
  for (const line of log.split(/\r?\n/)) {
    if (/^fund D12 Everyday80 \S+ reserve=10$/.test(line)) advance("funding", "model");
    else if (line.startsWith("GGUF pin and load ")) advance("model", "scope");
    else if (line === "scope=Decode security=Everyday80 packed_rows=1") advance("scope", "setup");
    else if (line.startsWith("Pool5 startup ")) advance("setup", "answers");
    else if (line.startsWith("ack tick=")) {
      const ack = /^ack tick=([1-4]) after two losses \S+$/.exec(line);
      requireLine(phase === "answers" && ack && Number(ack[1]) === acknowledged + 1, "Unexpected acknowledgement");
      acknowledged++;
      requireLine(n === 24 * acknowledged - 1 || n === 24 * acknowledged, "Voucher outside its window");
    } else if (line.startsWith("remote ")) {
      requireLine(phase === "answers" && n < plan.length && line.startsWith(`remote ${plan[n].name} rows=1 `) &&
        line.includes(" cumulative=DpwPackedGpuStats "), `Wrong or missing matrix at answer ${n + 1}`);
      stats(line, ++n);
    } else if (/^iteration 1 matched \[11751, 13\] ms=\[[^\]]+\] tab_confirmed=None /.test(line)) {
      requireLine(n === plan.length && acknowledged === 4, "Incomplete full run");
      totals = stats(line, n);
      advance("answers", "delivery");
    } else if (line.startsWith("buyer gone elapsed=")) {
      const tick = / worker voucher=108 bytes tick=(\d+)$/.exec(line);
      requireLine(tick, "Missing final voucher");
      workerTick = Number(tick[1]);
      advance("delivery", "claim");
    } else if (line.startsWith("cold prove ")) {
      const claim = / proof=(\d+) B delivery=(\d+) B$/.exec(line);
      requireLine(claim, "Missing claim sizes");
      [proofBytes, packageBytes] = claim.slice(1).map(Number);
      advance("claim", "controls");
    } else if (line === "rejected 16 claim mutations") advance("controls", "close");
    else if (line.startsWith("collection ")) {
      const close = / worker=(\d+) buyer=(\d+) duplicate and timeout refused$/.exec(line);
      requireLine(close, "Missing final split");
      [worker, buyer] = close.slice(1).map(Number);
      advance("close", "complete");
    }
  }
  requireLine(phase === "complete", `Incomplete full run at ${phase}`);
  // The controller checks two identical retries per ack. These two traffic
  // counters are derived from those events. No voucher bytes are imported.
  const report = {
    kind: publishedInference.kind, ...totals,
    voucherBytes: 108 * 3 * acknowledged, replyCount: 3 * acknowledged,
    acknowledged, workerTick, proofBytes, packageBytes, worker, buyer,
  };
  checkInferenceReport(report);
  return report;
}

async function exportSummary() {
  const chunks = [];
  let size = 0;
  for await (const chunk of process.stdin) {
    size += chunk.length;
    requireLine(size <= 8 * 1024 * 1024, "Expected one log of at most 8 MiB");
    chunks.push(chunk);
  }
  const report = aggregate(Buffer.concat(chunks).toString("utf8"));
  process.stdout.write(JSON.stringify(report) + "\n");
}

// Construct parser inputs in memory only. No claims, signatures or job data.
function testParser() {
  const lines = [
    "fund D12 Everyday80 1s reserve=10", "GGUF pin and load 1s",
    "scope=Decode security=Everyday80 packed_rows=1", "Pool5 startup 2ms",
    "provider package PRIVATE-PATH-DO-NOT-COPY",
  ];
  let counters;
  for (const [i, step] of plan.entries()) {
    const n = i + 1;
    counters = `DpwPackedGpuStats { staged_ksks: 1, packed_queries: ${n}, multi_barriers: ${n}, compact_stream_receipts: ${n}, dsketch_hits: 96, rejected_queries: 0, sk_reads: ${n}, rejected_sk_reads: 0, verified_receipts: ${n}, tab_ticks_released: 0, tab_ticks_blocked: 0, ksk_upload_bytes: 118784, query_bytes: ${step.queryBytes}, response_bytes: ${step.replyBytes}, total_scan_ms: 0.0 }`;
    const ack = `ack tick=${n / 24} after two losses 1s`;
    if (n % 48 === 0) lines.push(ack);
    lines.push(`remote ${step.name} rows=1 2ms cumulative=${counters}`);
    if (n % 48 === 24) lines.push(ack);
  }
  lines.push(`iteration 1 matched [11751, 13] ms=[1, 2] tab_confirmed=None ${counters}`,
    "buyer gone elapsed=3s worker voucher=108 bytes tick=4",
    "cold prove 1s proof=266138 B delivery=270697 B", "rejected 16 claim mutations",
    "collection 3ms worker=8 buyer=132 duplicate and timeout refused");
  const log = lines.join("\n");
  assert.deepEqual(aggregate(log), publishedInference);
  assert.throws(() => aggregate(log + "\n" + log));
  for (const token of ["blk.7.attn_q", "verified_receipts: 1", "query_bytes: 15195",
    "ack tick=2", "tab_confirmed=None", "delivery=270697", "worker=8", "rejected 16"]) {
    assert.throws(() => aggregate(log.replace(token, "changed")));
  }
}

function checkPublished() {
  const notes = readFileSync(new URL("../../../docs/notes/compute-log.md", import.meta.url), "utf8");
  const r = publishedInference;
  for (const text of [`${r.keyBytes} / ${r.queryBytes} / ${r.replyBytes} B`,
    `${r.voucherBytes} / ${r.replyCount} B`, `${r.proofBytes} / ${r.packageBytes} B`,
    `Full continuation | ${r.workerTick} | ${r.worker} / ${r.buyer}`]) assert.ok(notes.includes(text));
  assert.deepEqual(checkInferenceReport(r), { ticks: 4, overhead: 4559, payload: 6436640 });
  for (const [key, value] of Object.entries(r)) assert.throws(() => checkInferenceReport({ ...r, [key]: value + 1 }));
  for (const extra of [{ seed: "" }, { worker: "8" }, { proofBytes: 0, packageBytes: 4559 },
    { proofBytes: 655361, packageBytes: 655361 + 4559 }]) assert.throws(() => checkInferenceReport({ ...r, ...extra }));
  checkInferenceReport({ ...r, proofBytes: r.proofBytes + 1, packageBytes: r.packageBytes + 1 });
}

if (process.argv.length === 2) {
  checkPublished();
  testParser();
  console.log("Bonsai full run accounting, export filtering and negative controls passed.");
} else if (process.argv.length === 3 && process.argv[2] === "--export") {
  try { await exportSummary(); }
  catch (e) {
    console.error("No summary exported.", e instanceof Error && e.constructor === Error ? e.message : "Invalid input.");
    process.exitCode = 1;
  }
} else {
  console.error("Usage: node scripts/inference-receipt-check.mjs [--export < full.log]");
  process.exitCode = 2;
}
