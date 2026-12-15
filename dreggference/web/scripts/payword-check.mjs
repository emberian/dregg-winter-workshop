// Browser reads only. Run with node scripts/payword-check.mjs.
import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { DreggFiApi } = await server.ssrLoadModule("/src/api.ts");
  const { describe, watchInference, modelStatus } = await server.ssrLoadModule("/src/payword.ts");
  const report = {checked_unix_s:100, gguf_sha256:"36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa"};
  assert.equal(modelStatus(report, 100), "File matched");
  assert.equal(modelStatus(report, 161), "Unavailable");
  assert.equal(modelStatus({...report, gguf_sha256:"other"}, 100), "Unconfirmed");
  assert.equal(describe(report)[0], "No current client report");
  const sample = {
    model: "Ternary-Bonsai-2-2B", model_commitment: "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e",
    phase: "proving", ready: false, verified_ticks: 2, max_ticks: 4, updated_unix_s: Math.floor(Date.now()/1000),
  };
  assert.equal(describe({...sample, phase:"ready", ready:true})[0], "Ready");
  for (const delta of [{ready:true}, {max_ticks:17}, {model: "another"}, {model_commitment: "changed"}, {verified_ticks: 5},
      {verified_ticks: -1}, {updated_unix_s: sample.updated_unix_s - 61}, {phase: "unknown"}]) {
    assert.deepEqual(describe({...sample, ...delta}), describe({}));
  }
  globalThis.window = globalThis;
  const requests = [];
  let result = sample;
  globalThis.fetch = async (url, options) => {
    requests.push([url, options.method, options.body]);
    return Response.json(result);
  };
  const state = {}, ticks = {}, refresh = {};
  const show = watchInference(new DreggFiApi("http://localhost"), state, ticks, refresh);
  try {
    show(true);
    await new Promise(resolve => setTimeout(resolve, 10));
    assert.equal(state.textContent, "Proving");
    assert.match(ticks.textContent, /2 of 4/);
    result = {phase:"unavailable",ready:false};
    refresh.onclick();
    await new Promise(resolve => setTimeout(resolve, 10));
    assert.equal(state.textContent, "No current client report");
    assert.deepEqual(requests, Array(2).fill(["http://localhost/v1/inference/status", "GET", undefined]));
  } finally { show(false); }
  // Fake clock and manually settled RPCs exercise a stalled event loop.
  const tasks = new Map();
  const pending = [];
  let calls = 0;
  globalThis.window = {
    setTimeout(f, delay) { assert.equal(delay, 15000); tasks.set(++calls, f); return calls; },
    clearTimeout(id) { tasks.delete(id); },
  };
  function nextPoll() {
    const [id, tick] = tasks.entries().next().value;
    tasks.delete(id);
    tick();
  }
  const slow = watchInference({
    inferenceStatus() { return new Promise((resolve, reject) => pending.push({ resolve, reject })); }
  }, state, ticks, refresh);
  slow(true);
  slow(true);
  refresh.onclick();
  // No poll has even been scheduled until this one finishes.
  assert.equal(tasks.size, 0);
  assert.equal(pending.length, 1);
  assert.equal(refresh.disabled, true);
  slow(false);
  assert.equal(refresh.disabled, false);
  slow(true);
  assert.equal(pending.length, 1);
  pending.shift().resolve(sample);
  await Promise.resolve();
  assert.equal(pending.length, 1);
  assert.equal(state.textContent, "Checking client…");
  assert.equal(refresh.disabled, true);
  pending.shift().reject(new Error("timeout"));
  await Promise.resolve();
  assert.equal(refresh.disabled, false);
  assert.equal(state.textContent, "No current client report");
  assert.equal(tasks.size, 1);
  nextPoll();
  pending.shift().resolve(sample);
  await Promise.resolve();
  assert.equal(state.textContent, "Proving");
  assert.equal(tasks.size, 1);
  refresh.onclick();
  assert.equal(tasks.size, 0);
  slow(false);
  pending.shift().resolve({});
  await Promise.resolve();
  assert.equal(refresh.disabled, false);
  assert.equal(tasks.size, 0);
  assert.equal(state.textContent, "Proving");
  console.log("Pinned model, single-flight status, timeout recovery and visibility passed");
} finally { await server.close(); }
