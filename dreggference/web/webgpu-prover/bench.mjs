// SPDX-License-Identifier: AGPL-3.0-or-later
// Commitments and Pool5Spend proofs in headless Chrome, on the CPU and with the GPU. Every GPU answer is compared with the CPU's
// byte for byte. `--tamper`: one bit of the GPU's numbers is flipped, in each job that a Pool5Spend has. `--trace`: the
// prover's phases. `--only=commit` or `--only=spend`.
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { createServer } from "node:http";
import { gzipSync } from "node:zlib";
import { resolve } from "node:path";
import { build } from "esbuild";

const { chromium } = createRequire(import.meta.url)("playwright");
const here = import.meta.dirname;
const flags = new Set(process.argv.slice(2));
const only = process.argv.find((a) => a.startsWith("--only="))?.slice(7);
const rounds = Number(process.argv.find((a) => a.startsWith("--rounds="))?.slice(9) ?? 5);
const PROFILES = ["Everyday80", "Standard128"];

const files = new Map([["/", ["text/html", '<!doctype html><link rel="icon" href="data:,">']]]);
for (const [name, entry] of [["/bench-worker.js", "bench-worker.js"], ["/device.js", "device.js"], ["/thread.js", "thread.js"]]) {
  const { outputFiles } = await build({
    entryPoints: [resolve(here, entry)], bundle: true, format: "esm", minify: true, write: false, loader: { ".wgsl": "text" },
  });
  files.set(name, ["text/javascript", outputFiles[0].contents]);
}
for (const name of ["prover.wasm", "prover-threads.wasm"]) files.set("/" + name, ["application/wasm", await readFile(resolve(here, "dist", name))]);
console.log("bytes (gzip):", [...files].filter(([n]) => n !== "/").map(([n, [, b]]) => `${n.slice(1)} ${b.length} (${gzipSync(b).length})`).join(", "));

const server = createServer((request, response) => {
  const file = files.get(request.url);
  if (!file) return response.writeHead(404).end();
  response.writeHead(200, {
    "Content-Type": file[0], "Cross-Origin-Opener-Policy": "same-origin", "Cross-Origin-Embedder-Policy": "require-corp",
  });
  response.end(file[1]);
});
await new Promise((done) => server.listen(0, "127.0.0.1", done));
const browser = await chromium.launch({ channel: "chrome", headless: true });
const median = (xs) => [...xs].sort((a, b) => a - b)[xs.length >> 1];
const ms = (xs) => `${median(xs).toFixed(1).padStart(7)} (${Math.min(...xs).toFixed(1)})`;
let failed = false;
const verdict = (good, what) => {
  if (!good) failed = true;
  console.log(`${good ? "ok  " : "FAIL"} ${what}`);
};

try {
  const page = await browser.newPage();
  page.on("console", (m) => (flags.has("--trace") || m.type() === "error") && console.log("   ", m.text()));
  page.on("pageerror", (e) => console.error(e));
  await page.goto(`http://127.0.0.1:${server.address().port}/`);
  await page.evaluate(() => {
    let next = 0;
    globalThis.provers = {};
    globalThis.ask = (who, job, rest = {}) => new Promise((resolve, reject) => {
      const id = next++;
      const listen = ({ data }) => {
        if (data.id !== id) return;
        provers[who].removeEventListener("message", listen);
        data.error ? reject(new Error(data.error)) : resolve(data.result);
      };
      provers[who].addEventListener("message", listen);
      provers[who].postMessage({ id, job, ...rest });
    });
  });
  const start = async (who, count, useGpu) => page.evaluate(([who, options]) => {
    provers[who]?.terminate();
    provers[who] = new Worker("/bench-worker.js", { type: "module" });
    return ask(who, "start", options);
  }, [who, { url: count > 1 ? "/prover-threads.wasm" : "/prover.wasm", count, useGpu, trace: flags.has("--trace") }]);
  const call = (who, name, args, tamper) => page.evaluate(([who, rest]) => ask(who, "call", rest), [who, { name, args, tamper }]);
  const answer = (who) => page.evaluate((who) => ask(who, "answer"), who);
  const good = async (who, r) => {
    if (r.status) throw new Error(`${who}: ${(await answer(who)).text}`);
    return r;
  };

  // The least code that goes to the GPU, in elements of GF(2^64).
  const LEAST = Number(process.argv.find((a) => a.startsWith("--least="))?.slice(8) ?? 2 ** 16);
  const modes = [["CPU, 1 thread", 1, 0], ["CPU, 4 threads", 4, 0], ["GPU, 1 thread", 1, LEAST], ["GPU, 4 threads", 4, LEAST]];
  console.log(await browser.version(), await page.evaluate(() => navigator.userAgent));
  for (const [who, count, least] of modes) {
    const adapter = await start(who, count, least > 0);
    if (adapter && count === 1) console.log("adapter:", JSON.stringify(adapter));
  }

  if (flags.has("--tamper")) {
    const [who, , least] = modes[2];
    const spend = async (tamper) => {
      let end;
      try {
        const r = await call(who, "spend", [0, 1, least], tamper);
        const proof = await answer(who);
        end = r.status ? { refused: `the prover: ${proof.text}` } : { proof };
        if (!r.status && (await call(who, "check_spend", [0])).status) end.refused = `the verifier: ${(await answer(who)).text}`;
      } catch (error) {
        // A module that stopped is not used again.
        end = { refused: error.message.split("\n")[0].replace(/^.*?Error: /, "") };
        await start(who, 1, true);
      }
      return end;
    };
    const whole = await spend();
    verdict(!whole.refused, "a spend with nothing flipped verifies");
    for (const [where, at] of [["coefficients", 0], ["coefficients", 100_001], ["tree", 48], ["product", 4_242], ["factors", 77_777]]) {
      const { refused } = await spend({ in: where, at, bit: 5 });
      verdict(refused, `bit 5 of byte ${at} of the ${where}: ${refused ? "refused by " + refused : "NOT refused"}`);
    }
    // The code, and the tree under its root: what the queries open makes the proof wrong, what they do not is not in it.
    let opened = 0;
    const tries = 24;
    for (let i = 0; i < tries; i++) {
      const { refused, proof } = await spend({ in: i % 2 ? "code" : "tree", at: i % 2 ? 87_383 * i : 48 * (2 ** (i / 2 + 1) + i), bit: 5 });
      if (refused) opened++;
      else if (proof.sha256 !== whole.proof.sha256) verdict(false, "a flipped bit changed a proof that verifies");
    }
    verdict(true, `symbols of the code and nodes of the tree: ${opened} of ${tries} were opened and refused, the others left the proof as it was`);
  } else {
    if (only !== "spend") {
      console.log(`\ncommitment: code and TurboSHAKE256 tree, ms, median and best of ${rounds}`);
      for (let v = 14; v <= 18; v++) {
        const roots = new Set(), line = [];
        for (const [who, , least] of modes) {
          await call(who, "table", [v]);
          await good(who, await call(who, "commit_table", [least]));
          const runs = [];
          for (let i = 0; i < rounds; i++) runs.push(await good(who, await call(who, "commit_table", [least])));
          roots.add((await answer(who)).sha256);
          const inside = least ? `, device ${median(runs.map((r) => r.gpu.deviceMs)).toFixed(1)}` : "";
          line.push(`${who}${ms(runs.map((r) => r.ms))}${inside}`);
        }
        console.log(`2^${v} words  ${line.join("  ")}`);
        verdict(roots.size === 1, "the roots are one");
      }
      const proofs = new Set();
      for (const [who, , least] of modes) {
        await good(who, await call(who, "open_table", [least]));
        proofs.add((await answer(who)).sha256);
      }
      verdict(proofs.size === 1, "so are the openings, and they verify");
    }
    if (only !== "commit") {
      const n = Math.max(1, rounds - 2);
      console.log(`\na swap intent's Pool5Spend, ms, median and best of ${n} after one that builds the circuit`);
      for (const [p, profile] of PROFILES.entries()) {
        const digests = new Set();
        for (const [who, , least] of modes) {
          await good(who, await call(who, "spend", [p, 0, least]));
          const runs = [];
          for (let i = 0; i < n; i++) runs.push(await good(who, await call(who, "spend", [p, 7, least])));
          const proof = await answer(who);
          digests.add(proof.sha256);
          verdict((await call(who, "check_spend", [p])).status === 0, `${profile}, ${who}: ${ms(runs.map((r) => r.ms))} ms` +
            (least ? `, ${runs[0].gpu.jobs} GPU jobs ${median(runs.map((r) => r.gpu.ms)).toFixed(1)} ms (device: ${Object.entries(runs.at(-1).gpu.by).map(([job, all]) => `${job} ${all.map((x) => x.toFixed(1)).join(" + ")}`).join(", ")})` : "") +
            `, ${proof.length} bytes, memory ${(runs.at(-1).memory / 2 ** 20).toFixed(0)} MiB, verifies`);
        }
        verdict(digests.size === 1, `${profile}: the proofs are the same bytes`);
      }
    }
  }
} finally {
  await browser.close();
  server.close();
}
process.exitCode = failed ? 1 : 0;
