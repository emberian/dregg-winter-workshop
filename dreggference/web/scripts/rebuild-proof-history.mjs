// Record the captures of one Solana deployment for the site, from dreggference/web:
//
//   node scripts/rebuild-proof-history.mjs CACHE_DIR --fetch --network RUN/solana/network.json \
//     --journeys RUN/journeys.json --leaves RUN/rebuild.json [--rpc URL] [--pace MS] [--dry-run]
//
// --network   the deployment: a description under ops/network by name or a path to one (default
//             devnet). Its solana section names the program, verifier, pool id and genesis, its
//             `network` field the capture directory public/captures/<network>/.
// --journeys  a JSON object of signatures by journey. `joinsplit` (a 103 JoinSplit), `payword`
//             (a 102 PayWord close), `swap` (a funded 98 + 99 swap or a 99 fill) and `inference`
//             (the PayWord close of a recorded inference purchase) are recorded; the others
//             carry no proof and are left out.
// --rpc       where finalized records are read (default: the description's solana.rpc).
// --leaves    a JSON file whose `commitments` are the pool's leaves in order (dreggfi-devnetd
//             rebuild's rebuild.json); the openings of the recorded outputs are computed from them,
//             and their root must be the pool account's.
// --relay     instead of --leaves, a relay origin whose /v1/sync gives the openings.
//             With neither, the captures carry no openings.
// --pace      milliseconds between getTransaction calls (default 1050 on Devnet, else 0).
// --fetch     read from the network; without it, only from CACHE_DIR (to resume after throttling).
// --dry-run   print what would be read and written, then stop.
//
// Every stage is recovered from its signed transactions and replayed in the browser's verifier
// (public/dregg_explorer.wasm); every key is the circuit in crates/dreggference-wire/artifacts,
// checked against the digest the pool account registers. Only then is the capture directory
// replaced, its manifest (captures.json) written by capturePins in scripts/site-deployment.ts,
// which the site build recomputes from the files. CACHE_DIR holds raw RPC replies and lives
// outside the web root; it never holds the relay's memos or association records.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, mkdirSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { join, resolve } from "node:path";
import { parseArgs } from "node:util";
import { setTimeout as wait } from "node:timers/promises";
import { gunzipSync } from "node:zlib";
import { createServer } from "vite";
import { CAPTURE_KEYS, SITE_MODULE, capturePins, capturesDir, descriptionPath, programAddress, solanaSection } from "./site-deployment.ts";

const usage = "usage: node scripts/rebuild-proof-history.mjs CACHE_DIR --journeys FILE [--network NAME|FILE] [--leaves FILE | --relay URL] [--rpc URL] [--pace MS] [--fetch] [--dry-run]";
const { values: flags, positionals } = parseArgs({ allowPositionals: true, options: {
  network: { type: "string", default: "devnet" }, journeys: { type: "string" }, rpc: { type: "string" },
  relay: { type: "string" }, leaves: { type: "string" }, pace: { type: "string" }, fetch: { type: "boolean", default: false },
  "dry-run": { type: "boolean", default: false }, help: { type: "boolean", default: false },
} });
if (flags.help) { console.log(usage); process.exit(0); }
const [cache] = positionals;
if (positionals.length !== 1 || !flags.journeys) throw Error(usage);
if (resolve(cache).startsWith(process.cwd())) throw Error("Expected a cache directory outside the web root");
if (flags.leaves && flags.relay) throw Error("Give the openings' source once: --leaves or --relay");

// The journeys this records, the role each takes on the site and the proof kinds it carries.
const JOURNEYS = { joinsplit: "transfer", payword: "payword", swap: "swap", inference: "inference" };
const descriptionFile = descriptionPath(".", flags.network);
const description = JSON.parse(readFileSync(descriptionFile, "utf8"));
const solana = solanaSection(descriptionFile, description);
const network = description.network;
const rpcUrl = flags.rpc ?? solana.rpc;
const pace = flags.pace === undefined ? (solana.cluster === "devnet" ? 1050 : 0) : Number(flags.pace);
assert.ok(typeof network === "string" && /^[\w-]+$/.test(network), descriptionFile + ": network name");
assert.ok(Number.isSafeInteger(pace) && pace >= 0, "--pace expects milliseconds");
const journeys = JSON.parse(readFileSync(flags.journeys, "utf8"));
const roles = Object.entries(JOURNEYS).filter(([journey]) => journeys[journey] !== undefined)
  .map(([journey, role]) => [role, journeys[journey]]);
for (const [role, sig] of roles) assert.match(sig, /^[1-9A-HJ-NP-Za-km-z]{86,88}$/, role + " signature");
const dir = capturesDir("public", network);
const artifacts = "../crates/dreggference-wire/artifacts/";
console.log("deployment", network, "· program", solana.program, "· verifier", solana.verifier, "· pool", solana.pool_id);
console.log("reading", flags.fetch ? rpcUrl : "the cache only", "·", flags.leaves ? "openings from the leaves in " + flags.leaves
  : flags.relay ? "openings from " + flags.relay + "/v1/sync" : "no openings");
for (const [role, sig] of roles) console.log("  " + role.padEnd(9), sig);
const skipped = Object.keys(journeys).filter(journey => !(journey in JOURNEYS));
if (skipped.length) console.log("  no proof:", skipped.join(", "));
if (flags["dry-run"]) {
  console.log("would replace", dir + "/ with captures.json,",
    [...Object.keys(CAPTURE_KEYS).map(kind => kind + ".wprg.gz"), ...roles.map(([role]) => role + ".json and its proofs")].join(", "));
  process.exit(0);
}

mkdirSync(cache, { recursive: true });
const sha = data => createHash("sha256").update(data).digest("hex");
async function cached(name, read) {
  const file = join(cache, name + ".json");
  if (!existsSync(file)) {
    assert.ok(flags.fetch, name + " is not in the cache; pass --fetch to read it");
    writeFileSync(file, JSON.stringify(await read()), { flag: "wx" });
  }
  return JSON.parse(readFileSync(file));
}
async function rpc(method, ...params) {
  for (let attempt = 0; attempt < 5; attempt++) {
    const r = await fetch(rpcUrl, {
      method: "POST", headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(30000),
    });
    if (r.status === 429) { await wait(1000 * (Number(r.headers.get("retry-after")) || 11)); continue; }
    assert.ok(r.ok, method + " HTTP " + r.status);
    const { id, result } = await r.json();
    assert.ok(id === 1 && result, method + " unavailable");
    return result;
  }
  throw Error("RPC busy. Rerun to resume from the cache.");
}
async function relay(path) {
  const r = await fetch(flags.relay + "/v1/" + path, { signal: AbortSignal.timeout(30000) });
  assert.ok(r.ok, "relay " + path + " HTTP " + r.status);
  return r.json();
}
const finalized = { commitment: "finalized" };
const reader = {
  events: stage => cached("events-" + stage, () => rpc("getSignaturesForAddress", stage, { ...finalized, limit: 1000 })),
  transaction: sig => cached(sig, async () => {
    await wait(pace);
    return rpc("getTransaction", sig, { ...finalized, encoding: "json", maxSupportedTransactionVersion: 1 });
  }),
};

// The recorder's own site module: this description's Solana section, without the
// captures it is about to replace.
const site = "export default " + JSON.stringify({ network, solana }) + ";\n";
const server = await createServer({
  configFile: false, logLevel: "error", server: { middlewareMode: true, hmr: false, ws: false },
  optimizeDeps: { noDiscovery: true },
  plugins: [{ name: "recorder-site", resolveId: id => id === SITE_MODULE ? "\0" + SITE_MODULE : undefined,
    load: id => id === "\0" + SITE_MODULE ? site : undefined }],
});
try {
  const { deployment, poolScope } = await server.ssrLoadModule("/src/pool5-deployment.ts");
  const { recoverProofs, keyPayload } = await server.ssrLoadModule("/src/proof-history.ts");
  const { inspectTransfer, inspect, pathRoot, poolInfo } = await server.ssrLoadModule("/src/coreceipt.ts");
  const { inspectPayword } = await server.ssrLoadModule("/src/payword-statement.ts");
  const { replay } = await server.ssrLoadModule("/src/replay-proof.ts");
  const { bytesToHex, hexToBytes } = await server.ssrLoadModule("/src/encoding.ts");
  const { turboshake256 } = await import("@noble/hashes/sha3-addons.js");
  const wasm = readFileSync("public/dregg_explorer.wasm");

  // The deployment as the relay states it, derived from the description; the pool
  // account read at that address must agree (poolInfo).
  const id = hexToBytes(solana.pool_id, 32);
  const status = {
    network: "solana-" + solana.cluster, pool_id: solana.pool_id,
    pool5_pda: programAddress(solana.program, new TextEncoder().encode("drgpool5"), id),
    pool_scope: bytesToHex(poolScope(id)), dreggfi_program_id: solana.program, dsig_verifier_program_id: solana.verifier,
  };
  const active = deployment(status);
  const pool = await cached("pool-" + status.pool5_pda, () => rpc("getAccountInfo", status.pool5_pda, { ...finalized, encoding: "base64" }));
  const info = poolInfo(pool, active);
  console.log("pool", status.pool5_pda, "·", info.count, "leaves at slot", info.slot);

  // Each registered key: the artifact's circuit, accepted by the verifier as the key
  // whose digest the pool account holds (a mismatched key is refused with -3 before
  // any proof bytes are read).
  const out = new Map(), vks = {};
  const registered = { transfer: info.transferKey, funding: info.fundingKey, fill: info.vk, payword: info.paywordKey };
  for (const [kind, circuit] of Object.entries(CAPTURE_KEYS)) {
    const gz = readFileSync(artifacts + circuit + ".wprg.gz");
    vks[kind] = keyPayload(gunzipSync(gz));
    const probe = Buffer.concat([Buffer.from("PQVERF02"), Buffer.from(registered[kind], "hex"), Buffer.alloc(32),
      Buffer.from([1, 0, 1, 0]), Buffer.from([44, 0, 0, 0])]);
    assert.notEqual(await replay(wasm, probe.toString("hex"), vks[kind], new Uint8Array(44)), -3,
      circuit + " is not the " + kind + " key this pool registered");
    out.set(kind + ".wprg.gz", gz);
  }

  // Merkle openings against the snapshot's root: from the ordered leaves, or from a relay.
  const openings = {};
  if (flags.leaves) {
    const { commitments } = JSON.parse(readFileSync(flags.leaves, "utf8"));
    assert.ok(Array.isArray(commitments) && commitments.every(c => /^[0-9a-f]{64}$/.test(c)), flags.leaves + ": commitments");
    assert.equal(commitments.length, info.count, "the leaves and the pool snapshot differ in count; rerun with a fresh cache");
    // The pool's 4-ary tree of depth 12: TurboSHAKE256("DRGPQN1" || four children), empty
    // subtrees hashed up from a zero leaf (POOL5_QUAD_ZERO_HASHES in dreggference-wire pool5.rs).
    const node = children => bytesToHex(turboshake256(new Uint8Array([...new TextEncoder().encode("DRGPQN1"),
      ...children.flatMap(c => [...hexToBytes(c, 32)])]), { D: 31, dkLen: 32 }));
    const levels = [commitments];
    let zero = "00".repeat(32);
    const zeros = [zero];
    for (let depth = 0; depth < 12; depth++) {
      const below = levels[depth], above = [];
      for (let j = 0; j < Math.ceil(below.length / 4); j++)
        above.push(node([0, 1, 2, 3].map(k => below[4 * j + k] ?? zeros[depth])));
      levels.push(above.length ? above : [node([zero, zero, zero, zero])]);
      zero = node([zero, zero, zero, zero]);
      zeros.push(zero);
    }
    assert.equal(levels[12][0], info.root, flags.leaves + ": the leaves do not hash to the pool's root");
    commitments.forEach((_, index) => {
      openings[index] = levels.slice(0, 12).map((level, depth) => {
        const at = index >> (2 * depth), position = at % 4, first = at - position;
        return { position, siblings: [0, 1, 2, 3].filter(k => k !== position).map(k => level[first + k] ?? zeros[depth]) };
      });
    });
  }
  if (flags.relay) {
    for (let after = 0; after < info.count; after += 64) {
      // Never cache or include the sync feed's memos or association records.
      const { pool_root, pool_scope, paths } = await relay("sync?after=" + after + "&limit=64");
      assert.equal(pool_root, info.root, "the relay's root differs from the pool snapshot; rerun with a fresh cache");
      assert.equal(pool_scope, status.pool_scope);
      for (const [index, path] of Object.entries(paths)) openings[index] = path.map(({ position, siblings }) => ({ position, siblings }));
    }
  }

  const kinds = { transfer: "outputs", payword: "mode", inference: "mode", swap: "buy" };
  for (const [role, sig] of roles) {
    const transaction = await reader.transaction(sig);
    const f = inspectTransfer(transaction, pool, sig, active) ?? inspectPayword(transaction, pool, sig, active)
      ?? inspect(transaction, pool, sig, active);
    assert.ok(kinds[role] in f, role + " " + sig + " is not that kind of settlement");
    const data = { status, transaction, pool };
    const opened = flags.leaves || flags.relay;
    if (opened && f.outputs) {
      data.paths = f.outputs.map((cm, i) => {
        const opening = openings[f.first + i];
        assert.ok(opening && pathRoot(cm, f.first + i, opening) === info.root, role + " output opening");
        return opening;
      });
    } else if (opened) {
      const leaves = Object.keys(openings).map(Number).filter(i => pathRoot(f.proceeds, i, openings[i]) === info.root);
      assert.equal(leaves.length, 1, role + " proceeds opening");
      data.leaf = leaves[0];
      data.path = openings[data.leaf];
    }
    data.stages = [];
    for (const { proof, ...stage } of await recoverProofs(transaction, pool, active, reader)) {
      assert.equal(await replay(wasm, stage.receipt, vks[stage.kind], proof), 0, role + " " + stage.kind + " proof not accepted");
      out.set(role + "-" + stage.kind + ".bin", proof);
      data.stages.push(stage);
      console.log(role, stage.kind, stage.history.length, "transactions,", proof.length, "bytes, accepted");
    }
    out.set(role + ".json", JSON.stringify(data));
  }

  // Replace the capture directory only after every key, opening and replay passed.
  mkdirSync(dir, { recursive: true });
  for (const file of readdirSync(dir)) rmSync(join(dir, file));
  for (const [file, bytes] of out) writeFileSync(join(dir, file), bytes);
  const manifest = await capturePins(dir, network, solana, roles.map(([role]) => role), async path => readFileSync(path));
  writeFileSync(join(dir, "captures.json"), JSON.stringify(manifest, null, 2) + "\n");
  console.log("wrote", dir + "/");
  for (const file of [...out.keys(), "captures.json"]) {
    const bytes = readFileSync(join(dir, file));
    console.log("  " + file.padEnd(24), String(bytes.length).padStart(9), "B", sha(bytes));
  }
} finally { await server.close(); }
