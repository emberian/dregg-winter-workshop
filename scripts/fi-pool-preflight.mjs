#!/usr/bin/env node
// Host-pin versus SBF D12 compatibility. Offline unless --devnet is explicit.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { keccak_256 } from "../dreggference/web/node_modules/@noble/hashes/sha3.js";

// The deployment dreggfi-devnetd provisioned (docs/notes/fi-operations.md). Never accept a
// supplied endpoint, wallet, key file, or a daemon-selected authority.
const genesis = "EtWTRABZaYq6iMfeYKouRu166VU2xqa1wcaWoxPkrZBG";
const program = "4wrNLFWSEBbQPbPRT6rJYJnd7aULW8V62YgtTBh9UW4a";
const verifier = "BjY7RhDXchJM1QKXgnzjV3WWU14EgBDBf9j9ubmTZ1PS";
const pool = "BYu5TXc1CJLw1Z5GjFmAauyXVNuQ7CrpGx6PH4HY5Bwc";
const scope = "704a8d9fd26d31b68595ca13470485450f9576e586709dfe8016873750bd6034";
const registrations = {
  spend: "CFE7Apt3Fmrj7baxrBye3B4b2pDhXRrVifhCCfcszEFT",
  fill: "HEKyT5qaj4S1sdjUJBcu6VHRHSQdNdmoEG6dEjDmtNNq",
  payword: "2RZFKaLtZShjLWHon9o3vGgkQhk4tp2HV8rSKjq1AdE9",
  joinsplit: "7apwVHUgxtMXg9dzPt5By6RhBnSwNoxWhqEk5LyNXUj2",
};
const roles = [
  ["spend", "pool5_spend_d12", 37, 104, "private spend (98)"],
  ["fill", "coreceipt_fill_d12", 50, 136, "order cancel or reclaim (101)"],
  ["payword", "pool5_payword_d12_s16", 26, 168, "collection or refund (102)"],
  ["joinsplit", "pool5_joinsplit_d12", 42, 200, "direct transfer (103) or RFQ (115)"],
];
const limit = 2_790_000;
const hex = bytes => bytes.toString("hex");
const hash = (...parts) => Buffer.from(keccak_256(Buffer.concat(parts.map(p => Buffer.from(p)))));
function check(ok, reason) { if (!ok) throw new Error(reason); }
function address(key) {
  // Only used for the three fixed 32-byte identities above.
  let n = 0n;
  for (const c of key) {
    const d = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz".indexOf(c);
    check(d >= 0, "Invalid address");
    n = n * 58n + BigInt(d);
  }
  return Buffer.from(n.toString(16).padStart(64, "0"), "hex");
}

// dsig-solana-wire/{wprg,prover,keccak}.rs. No shout pairs or table.
function payload(w, inputs) {
  check(w.length >= 36 && w.subarray(0, 4).equals(Buffer.from("WPRG")) &&
    w.readUInt32LE(4) === 1, "Wrong WPRG format");
  const words = w.readUInt32LE(8), rows = w.readUInt32LE(24), terms = w.readUInt32LE(32);
  check(words >= inputs && words <= 16384 && rows > 0 && rows <= 16384 &&
    w.readUInt32LE(12) === inputs && w.readUInt32LE(16) === 0 &&
    w.readUInt32LE(20) === inputs && w.readUInt32LE(28) === 0 &&
    w.length === 40 + rows * 36 + terms * 6, "Wrong D12 circuit shape");
  const start = 36 + rows * 24, end = 40 + rows * 36;
  let previous = 0;
  for (let i = start; i < end; i += 4) {
    const offset = w.readUInt32LE(i);
    check((i !== start || offset === 0) && offset >= previous && offset <= terms,
      "Invalid WPRG row offset");
    previous = offset;
  }
  check(previous === terms, "Incomplete WPRG rows");
  for (let i = end; i < w.length; i += 6) {
    check(w.readUInt32LE(i) < words && w[i + 4] <= 7 && (w[i + 4] || w[i + 5] === 0),
      "Invalid WPRG term");
  }
  const out = Buffer.alloc(w.length + 8);
  out.writeUInt32LE(w.length);
  w.copy(out, 4);
  return out;
}
function digests(bytes) {
  const host = hex(hash(bytes));
  if (bytes.length <= limit) return {host, sbf: host};
  const size = Buffer.alloc(8), mid = Math.floor(bytes.length / 2);
  size.writeBigUInt64LE(BigInt(bytes.length));
  const leaf = i => hash("DRG/SBF/VK/LEAF/v1", size, [i], i ? bytes.subarray(mid) : bytes.subarray(0, mid));
  return {host, sbf: hex(hash("DRG/SBF/VK/ROOT/v1", size, leaf(0), leaf(1)))};
}
function artifacts() {
  return Object.fromEntries(roles.map(([role, name, inputs]) => {
    const path = new URL(`../dreggference/crates/dreggference-wire/artifacts/${name}.wprg.gz`, import.meta.url);
    const bytes = payload(gunzipSync(readFileSync(path), {maxOutputLength: 4194304 - 8}), inputs);
    return [role, {bytes: bytes.length, inputs, ...digests(bytes)}];
  }));
}

function data(account, owner, length) {
  check(account?.owner === owner && account.executable === false && account.data?.[1] === "base64",
    "Wrong account owner, kind or encoding");
  const d = Buffer.from(account.data[0], "base64");
  check(d.length === length && d.toString("base64") === account.data[0], "Wrong account read length");
  return d;
}

// DRGPOOL5, dreggference-wire/src/pool5.rs. The full pool address is pinned.
function poolHeader(account) {
  const d = data(account, program, 240);
  check(account.space === 10128 && d.subarray(0, 8).equals(Buffer.from("DRGPOOL5")) &&
    d[232] === 12 && d[233] === 254 && [1, 2].includes(d[234]) && d[235] === 0 &&
    d.readUInt32LE(236) <= 4 ** 12, "Invalid D12 pool shape or tier");
  check(d.subarray(40, 72).equals(address(genesis)) && d.subarray(72, 104).equals(address(verifier)) &&
    hex(hash("DRGPOOL5/SCOPE/v1", address(program), address(genesis), d.subarray(8, 40))) === scope,
    "Pool genesis, scope or verifier mismatch");
  const pins = Object.fromEntries(roles.map(([role,,, offset]) => [role, hex(d.subarray(offset, offset + 32))]));
  check(Object.values(pins).every(p => p !== "0".repeat(64)) && new Set(Object.values(pins)).size === 4,
    "Zero or duplicate pool key");
  return {pins, leaves: d.readUInt32LE(236), poolMinimum: d[234] === 1 ? "Everyday80" : "Standard128"};
}
function keyHeader({pubkey, account}) {
  const d = data(account, verifier, 84);
  const bytes = d.readUInt32LE(76), written = d.readUInt32LE(80);
  check(d.subarray(0, 8).equals(Buffer.from("WPRGVK01")) && bytes >= 44 && bytes <= 4194304 &&
    account.space === bytes + 84 && written <= bytes && (d[72] === 0 || (d[72] === 1 && written === bytes)),
    "Malformed verifier header");
  return {pubkey, bytes, written, frozen: d[72] === 1, digest: hex(d.subarray(40, 72))};
}

async function read(method, params) {
  check(["getGenesisHash", "getMultipleAccounts", "getProgramAccounts"].includes(method), "Unsupported read");
  const r = await fetch("https://api.devnet.solana.com", {
    method: "POST", redirect: "error", signal: AbortSignal.timeout(12000),
    headers: {"content-type": "application/json"},
    body: JSON.stringify({jsonrpc: "2.0", id: 1, method, params}),
  });
  check(r.ok, `${method} HTTP ${r.status}`);
  const j = await r.json();
  check(j.id === 1 && j.jsonrpc === "2.0" && !j.error && j.result != null, `${method} RPC failed`);
  return j.result;
}
async function devnet() {
  check(await read("getGenesisHash", []) === genesis, "Wrong genesis");
  const opts = {commitment: "finalized", encoding: "base64"};
  const accounts = await read("getMultipleAccounts", [[pool, program, verifier],
    {...opts, dataSlice: {offset: 0, length: 240}}]);
  const slot = accounts.context.slot;
  check(Number.isSafeInteger(slot) && slot > 0 && accounts.value[1]?.executable === true &&
    accounts.value[2]?.executable === true, "Missing executable or invalid slot");
  const header = poolHeader(accounts.value[0]);
  const addresses = Object.values(registrations);
  const keys = await read("getMultipleAccounts", [addresses, {...opts,
    minContextSlot: slot, dataSlice: {offset: 0, length: 84}}]);
  check(Number.isSafeInteger(keys.context.slot) && keys.context.slot >= slot, "Stale VK observation");
  return {pool, program, verifier, slot, ...header, keySlot: keys.context.slot,
    keys: keys.value.flatMap((account, i) => account ? [keyHeader({pubkey: addresses[i], account})] : [])};
}

function compare(local, observed) {
  const result = {};
  for (const [role,,,, operation] of roles) {
    const {host, sbf, bytes} = local[role];
    const pin = observed?.pins[role] ?? host;
    const errors = [], actions = [];
    if (pin !== sbf) errors.push(pin === host ? "flat host pin differs from SBF" : "pool pin differs from both local digests");
    if (pin !== sbf) actions.push("Require a separate pool pinned to the SBF digest before funding.");
    if (observed && !observed.keys.some(k => k.pubkey === registrations[role] && k.frozen && k.digest === sbf && k.bytes === bytes)) {
      errors.push("no frozen SBF key of the required size and digest");
      actions.push("Require a matching frozen key under the pinned verifier.");
    }
    result[role] = {operation, verdict: errors.length ? "blocked" : "pins-match", errors, actions};
  }
  return result;
}

function selfTest(local) {
  // Independent known-answer vectors for the tracked flat WPRGs.
  assert.equal(local.joinsplit.sbf, "17bde09e12a441d03a1390acadcbd5f75397de3ad0b0f03f771ffcfc17c6d43d");
  assert.equal(local.payword.sbf, "aec13b76f22bd2def69b255296540486b7cba8486d6e2242dd02ed4e7a04a3c6");
  assert.equal(local.fill.sbf, local.fill.host);
  assert.equal(compare(local).payword.verdict, "blocked");
  const edge = digests(Buffer.alloc(limit)), over = digests(Buffer.alloc(limit + 1));
  assert.equal(edge.host, edge.sbf);
  assert.notEqual(over.host, over.sbf);
  assert.throws(() => payload(Buffer.alloc(90), 42));
  const asAccount = (owner, d, space) => ({owner, executable: false, space, data: [d.toString("base64"), "base64"]});
  const header = Buffer.alloc(240);
  header.write("DRGPOOL5");
  header.write("5b44915c71bb70797d952473313475f8e4a501cfdc8ca508d14c5358d21b047a", 8, "hex");
  address(genesis).copy(header, 40);
  address(verifier).copy(header, 72);
  header.set([12, 254, 1], 232);
  const keys = roles.map(([role,,, offset]) => {
    const {sbf, bytes} = local[role];
    header.write(sbf, offset, "hex");
    const v = Buffer.alloc(84);
    v.write("WPRGVK01");
    v.write(sbf, 40, "hex");
    v[72] = 1;
    v.writeUInt32LE(bytes, 76);
    v.writeUInt32LE(bytes, 80);
    const decode = () => keyHeader({pubkey: registrations[role], account: asAccount(verifier, v, 84 + bytes)});
    v.writeUInt32LE(bytes - 1, 80);
    assert.throws(decode);
    v.writeUInt32LE(bytes, 80);
    return decode();
  });
  const parse = () => poolHeader(asAccount(program, header, 10128));
  assert.throws(() => poolHeader(asAccount(verifier, header, 10128)));
  assert.throws(() => poolHeader(asAccount(program, header, 10095)));
  const observation = {...parse(), keys};
  assert.ok(Object.values(compare(local, observation)).every(r => r.verdict === "pins-match"));
  assert.equal(compare(local, {...observation, keys: keys.map(k => ({...k, pubkey: "wrong"}))}).spend.verdict, "blocked");
  keys[2].frozen = false;
  assert.equal(compare(local, observation).payword.verdict, "blocked");
  observation.pins.joinsplit = local.joinsplit.host;
  assert.equal(compare(local, observation).joinsplit.verdict, "blocked");
  observation.pins.payword = "3af824279879abaa65e4d5b46a82406a3ea62e36dcf7a7123cb5e0d1b5b78187";
  assert.equal(compare(local, observation).payword.errors.length, 2);
  for (const offset of [0, 8, 40, 72, 232, 233, 234, 235, 239]) {
    header[offset] ^= 0x80;
    assert.throws(parse);
    header[offset] ^= 0x80;
  }
  header.copy(header, 136, 104, 136);
  assert.throws(parse);
}

const args = process.argv.slice(2);
const json = args.includes("--json");
try {
  const usage = "node scripts/fi-pool-preflight.mjs [--devnet | --self-test] [--json]";
  if (args.length === 1 && args[0] === "--help") {
    console.log(usage + "\nOffline by default. --devnet reads the public finalized pool and verifier headers.\nExit 0 matches or controls passed, 1 blocked, 2 unavailable.");
    process.exit(0);
  }
  check(args.every(a => ["--devnet", "--self-test", "--json"].includes(a)) &&
    new Set(args).size === args.length && !(args.includes("--self-test") && args.includes("--devnet")), usage);
  const local = artifacts();
  if (args.includes("--self-test")) {
    selfTest(local);
    console.log(json ? '{"selfTest":"pass"}' : "Offline D12 preflight controls passed.");
  } else {
    const observed = args.includes("--devnet") ? await devnet() : undefined;
    const mode = observed ? "finalized-devnet" : "offline-host-pins";
    const routes = compare(local, observed);
    if (json) console.log(JSON.stringify({mode, local, observed, routes}, null, 2));
    else {
      console.log(observed ? `Devnet pool ${pool} at ${observed.slot}, minimum ${observed.poolMinimum}, VK headers at ${observed.keySlot}`
        : "Offline comparison of a pool initialized with flat host pins against the current SBF rules.");
      for (const [role, {operation, verdict, errors, actions}] of Object.entries(routes)) {
        const {bytes, host, sbf} = local[role];
        console.log(`${role}  ${operation}  ${verdict}  ${bytes} B  host ${host.slice(0, 16)}  SBF ${sbf.slice(0, 16)}` +
          (observed ? "  pool " + observed.pins[role].slice(0, 16) : ""));
        errors.forEach((error, i) => console.log(`  ${error}. ${actions[i]}`));
      }
      console.log("Direct SBF key compatibility only. No proof, transaction, fee capacity or Spine finality was checked.");
    }
    if (Object.values(routes).some(r => r.verdict === "blocked")) process.exitCode = 1;
  }
} catch (e) {
  const reason = e.message;
  console.error(json ? JSON.stringify({verdict: "unknown", reason}) : "Preflight unavailable. " + reason);
  process.exitCode = 2;
}
