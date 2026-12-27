#!/usr/bin/env node
// SPDX-License-Identifier: AGPL-3.0-or-later
// The escrow for orders with Solana, its gate and the forced-inclusion inbox, onto an EVM test chain.
//
//   node deploy-crosschain-escrow.mjs DIR                                              rehearse on a private local node: nothing leaves this machine
//   node deploy-crosschain-escrow.mjs DIR --rpc-url URL                                ask that node what the transactions would do, and send none
//   node deploy-crosschain-escrow.mjs DIR --rpc-url URL --broadcast --account NAME     send them, signed by `cast` with that keystore account
//
// DIR has the `bundle.json` that `evm-crosschain-deploy emit DIR` writes from `DIR/setup.json` (dreggference/lean, Dreggference.Evm.CrosschainDeploy). Every address is a CREATE2
// address of the bytes, so running this again sends only what is missing. `DIR/deployment.json` has the addresses for the page, and says whether the contracts are there.
//
// The private rehearsal registers each batch anchor locally, after the certificate in `DIR/finalize.json` (`evm-crosschain-deploy certificate`). Deployment on a
// test chain still needs a live anchor publisher before future orders can settle, so the bundle keeps `openToNewOrders` false. The gate takes certificates of the one
// epoch whose voters are in `DIR/setup.json`.
import { execFileSync, spawn } from "node:child_process";
import { existsSync, readFileSync, writeFileSync } from "node:fs";
import { homedir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { parseArgs } from "node:util";
import { keccak_256 } from "../web/node_modules/@noble/hashes/sha3.js";

const HERE = dirname(fileURLToPath(import.meta.url));
/** Base Sepolia and Sepolia. */
export const TEST_CHAINS = { 84532: "Base Sepolia", 11155111: "Sepolia" };
const FACTORY = "0x4e59b44847b379578588920ca78fbf26c0b4956c";
const FACTORY_CODE = "0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe03601600081602082378035828234f58015156039578182fd5b8082525050506014600cf3";
/** What one transaction may take (EIP-7825). */
export const MOST_GAS = 1 << 24, MAX_BYTES = 131_072;
export const GAS_LIMIT = "0x" + (MOST_GAS - 1).toString(16);
const ORDER = ["KeccakSlabPcs", "KeccakSlabVerifierJ128", "WhirOrderGate", "OrderEscrow", "ForcedInclusionInbox", "AlpenglowCertVerifier"];

export const bytes = hex => { if (!/^0x([0-9a-f]{2})*$/.test(hex)) throw new Error(`not hex: ${String(hex).slice(0, 40)}`); return Uint8Array.from(Buffer.from(hex.slice(2), "hex")); };
export const hex = b => "0x" + Buffer.from(b).toString("hex");
export const keccak = (...parts) => hex(keccak_256(Buffer.concat(parts.map(p => typeof p === "string" ? bytes(p) : p))));
const need = (ok, what) => { if (!ok) throw new Error(what); };

/** Upper bound before signing, matching SendRun.signedSizeBound. A type-2 call
 * has six 256-bit scalars (chain, fees, value, r, s), nonce, gas limit, recipient,
 * empty access list and parity. Each of the data and outer RLP headers needs at
 * most four bytes for a transaction below 128 KiB. */
export function checkSize(data) {
  const calldata = bytes(data).length;
  const signed = 1 + 4 + 6 * 33 + 9 + 4 + 21 + 1 + 1 + 4 + calldata;
  need(calldata < MAX_BYTES && signed < MAX_BYTES, `${calldata} calldata bytes, up to ${signed} signed bytes (limit < ${MAX_BYTES}).`);
  return { calldata, signed };
}

function checkGas(name, gas) {
  need(BigInt(gas) < BigInt(MOST_GAS), `${name} took ${gas} gas (limit < ${MOST_GAS}).`);
}

/** Inspect the actual encoding as well as reserving full signature widths.
 * A local node can encode impersonated accounts with short signatures. */
async function checkMined(rpc, receipt, data) {
  const { calldata, signed } = checkSize(data);
  checkGas(receipt.transactionHash, receipt.gasUsed);
  const raw = bytes(await rpc("eth_getRawTransactionByHash", receipt.transactionHash));
  need(raw.length > calldata && raw.length <= signed && raw.length < MAX_BYTES, `Unexpected transaction size: ${raw.length}.`);
  return raw.length;
}

/** The bundle, once everything in it that follows from its bytes has been computed again here. */
export function readBundle(dir) {
  const b = JSON.parse(readFileSync(join(dir, "bundle.json"), "utf8"));
  need(b.format === "dregg-crosschain-evm/v1", "Not a bundle of this format.");
  need(b.factory === FACTORY, "The bundle is for another factory.");
  need(b.contracts.map(c => c.name).join() === ORDER.join(), "The bundle has other contracts.");
  for (const c of b.contracts) {
    need(keccak(c.runtime) === c.codeHash && keccak(c.initCode) === c.initCodeHash, `${c.name}: a hash is not of its bytes.`);
    need(c.initCode.endsWith(c.runtime.slice(2)) && bytes(c.runtime).length === c.runtimeBytes && bytes(c.initCode).length === c.initBytes, `${c.name}: the creation code is not of the runtime.`);
    need(c.runtimeBytes <= 24_576 && c.initBytes <= 49_152, `${c.name}: longer than a chain takes.`);
    need("0x" + keccak("0xff", FACTORY, b.salt, c.initCodeHash).slice(26) === c.address, `${c.name}: its address is not the factory's for these bytes.`);
    for (const f of c.functions) need(keccak(Buffer.from(f.signature)).slice(0, 10) === f.selector, `${f.signature}: another selector.`);
  }
  const [pcs, verifier, gate, escrow, , certificates] = b.contracts;
  // What one is built with is in its bytes, without the zeros in front.
  const has = (c, code, name, value) => need(c.built[name] === value && code.includes(value.slice(2).replace(/^(00)+/, "")), `${c.name} is not built with that ${name}.`);
  has(verifier, verifier.initCode, "pcs", pcs.address);
  need(verifier.functions.some(f => f.signature === STAGE), "Re-emit the bundle for the split stageFront ABI.");
  has(gate, gate.runtime, "verifier", verifier.address);
  has(gate, gate.runtime, "vkDigest", b.records.vkDigest);
  const { anchorAuthority } = gate.built;
  need(bytes(anchorAuthority).length === 20 && BigInt(anchorAuthority) !== 0n, "The gate needs a nonzero anchor authority.");
  has(gate, gate.runtime, "anchorAuthority", anchorAuthority);
  has(gate, gate.runtime, "certificates", certificates.address);
  has(certificates, certificates.runtime, "table", certificates.built.table);
  for (const { anchor, statementsRoot } of b.records.batches) {
    need(bytes(anchor).length === 32 && BigInt(anchor) !== 0n, "Invalid batch anchor.");
    need(bytes(statementsRoot).length === 32, "Invalid statements root.");
  }
  has(escrow, escrow.runtime, "gate", gate.address);
  for (const k of ["origin", "target"]) has(escrow, escrow.runtime, k, b[k]);
  for (const c of [gate, escrow]) for (const k of ["program", "genesis"]) has(c, c.runtime, k, b[k]);
  if (b.originIsDerived) {
    const word = Buffer.alloc(32), chain = BigInt(b.chainId).toString(16);
    word.write(chain.padStart(64, "0"), "hex");
    need(keccak(Buffer.from("DRGXC/ORIGIN/v1"), word, "0x" + "00".repeat(12) + gate.address.slice(2)) === b.origin, "The escrow's name is not of its chain and its gate.");
  }
  return b;
}

export const node = url => async (method, ...params) => {
  const r = await fetch(url, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });
  const a = await r.json();
  if (a.error) throw Object.assign(new Error(`${method}: ${a.error.message}`), { data: a.error.data });
  return a.result;
};

/** The transactions, in order. Each calls the factory with the salt and a creation code. */
export const transactions = b => b.contracts.map(c => ({ name: c.name, to: FACTORY, value: "0x0", data: b.salt + c.initCode.slice(2), creates: c.address }));

/** What is at an address of the bundle: nothing yet, or its runtime. */
async function there(rpc, c) {
  const code = await rpc("eth_getCode", c.address, "latest");
  if (code === "0x") return false;
  need(keccak(code) === c.codeHash, `${c.name}: other bytes are at ${c.address}.`);
  return true;
}

/** Send what is missing by `send`, which returns a receipt, and look at all of it afterwards. */
export async function deploy(rpc, b, send) {
  need(BigInt(await rpc("eth_chainId")) === BigInt(b.chainId), `The bundle is for the chain ${b.chainId}, and the node is on another.`);
  need((await rpc("eth_getCode", FACTORY, "latest")) === FACTORY_CODE, "The factory is not on this chain.");
  const gas = {};
  for (const [i, tx] of transactions(b).entries()) {
    if (await there(rpc, b.contracts[i])) continue;
    checkSize(tx.data);
    const r = await send(tx);
    need(BigInt(r.status) === 1n, `${tx.name}: its transaction failed.`);
    checkGas(tx.name, r.gasUsed);
    gas[tx.name] = Number(BigInt(r.gasUsed));
    console.log(`${tx.name}: created with ${gas[tx.name]} gas, ${bytes(tx.data).length} calldata bytes${r.rawBytes ? `, ${r.rawBytes} bytes including transaction envelope` : ""}`);
  }
  for (const c of b.contracts) {
    need(await there(rpc, c), `${c.name} is not at ${c.address}.`);
    for (const [slot, value] of c.storage) need((await rpc("eth_getStorageAt", c.address, slot, "latest")) === value, `${c.name}: slot ${slot}.`);
  }
  return gas;
}

/** A private node on this machine, on the chain `chainId`. Anybody's address sends there. */
export async function localNode(chainId, { timestamp } = {}) {
  // Enforce the same budget on a Prague rehearsal as on the Osaka replay.
  const anvil = [process.env.ANVIL, join(homedir(), ".foundry/bin/anvil")].find(p => p && existsSync(p)) ?? "anvil";
  // It takes a free port and says which.
  const child = spawn(anvil, ["--host", "127.0.0.1", "--port", "0", "--hardfork", "prague", "--gas-limit", "1000000000", "--chain-id", String(chainId), ...(timestamp ? ["--timestamp", String(timestamp)] : [])], { stdio: ["ignore", "pipe", "inherit"] });
  const url = await new Promise((resolve, reject) => {
    let said = "";
    const late = setTimeout(() => { child.kill(); reject(new Error("anvil did not start in 20 seconds.")); }, 20_000);
    child.once("error", e => { clearTimeout(late); reject(new Error(`anvil does not run (${e.message}); install Foundry or name it in ANVIL.`)); });
    child.stdout.on("data", d => { said += d; const m = said.match(/Listening on (127\.0\.0\.1:\d+)/); if (m) { clearTimeout(late); resolve(`http://${m[1]}`); } });
  });
  const rpc = node(url);
  const send = async tx => {
    checkSize(tx.data);
    await rpc("anvil_impersonateAccount", tx.from);
    const { name: _, creates: __, ...call } = tx;
    const hash = await rpc("eth_sendTransaction", { ...call, gas: GAS_LIMIT });
    for (let i = 0; i < 200; i++) {
      const r = await rpc("eth_getTransactionReceipt", hash);
      if (r) return { ...r, rawBytes: await checkMined(rpc, r, tx.data) };
      await new Promise(f => setTimeout(f, 25));
    }
    throw new Error("a transaction was not mined");
  };
  return { url, rpc, send, stop: () => child.kill() };
}

const word = n => { const w = Buffer.alloc(32); w.write(BigInt(n).toString(16).padStart(64, "0"), "hex"); return w; };
const padded = e => Buffer.concat([e, Buffer.alloc((32 - e.length % 32) % 32)]);
const selector = s => bytes(keccak(Buffer.from(s)).slice(0, 10));
/** The words that the front hands to the opening, and the selector of the call that takes them. */
const STATE_WORDS = 64, OPENING = "pcsVerify(uint256[64],bytes)";
const STAGE = "stageFront(bytes32,bytes32,bytes,bytes32)";
export const stageFront = (vk, statementsRoot, front, digest) => hex(Buffer.concat([
  selector(STAGE), bytes(vk), bytes(statementsRoot), word(128), bytes(digest), word(front.length), padded(front)
]));

/** The prefix ends after the format-3 outer and inner sumchecks. Keep the
 * 44-byte header for the commitment root at offset 12. The verifier checks
 * the cut against the actual cursor and returns a state rebased to 44. */
export async function prepareAdmission(rpc, from, verifier, vk, statementsRoot, envelope) {
  const e = Buffer.from(envelope), start = 4 + e.readUInt32BE(0), proof = e.subarray(start);
  need(proof.length >= 44 && proof[4] === 3, "Missing format-3 proof.");
  const outer = 5 + 3 * (7 + proof[7]), inner = 3 + 2 * (7 + proof[6]);
  const cursor = 44 + proof.readUInt16LE(10) + 24 * (outer + inner);
  need(cursor < proof.length, "Missing PCS opening.");
  const prefix = e.subarray(0, start + cursor);
  const opening = Buffer.concat([proof.subarray(0, 44), proof.subarray(cursor)]);
  const preview = stageFront(vk, statementsRoot, prefix, hex(word(0)));
  checkSize(preview);
  const state = bytes(await rpc("eth_call", { from, to: verifier, data: preview, gas: GAS_LIMIT }, "latest"));
  need(state.length === 32 * STATE_WORDS && hex(state.slice(-32)) === hex(word(44)), "Invalid opening state or cursor.");
  const packet = Buffer.concat([selector(OPENING), state, word(32 * (STATE_WORDS + 1)), word(opening.length), padded(opening)]);
  const front = stageFront(vk, statementsRoot, prefix, keccak(packet));
  return { prefix, packet, front };
}

/** The call that admits a batch, by a staged receipt or by a whole envelope. */
export const admitBatch = (root, seq, anchor, e) => hex(Buffer.concat([
  bytes(keccak(Buffer.from("admitBatch(bytes32,uint64,bytes32,bytes)")).slice(0, 10)),
  bytes(root), word(seq), bytes(anchor), word(128), word(e.length), padded(e)
]));
export const setAnchorData = ({ anchor, seq, root, bankHash }) => hex(Buffer.concat([selector("setAnchor(bytes32,uint64,bytes32,bytes32)"), bytes(anchor), word(seq), bytes(root), bytes(bankHash)]));
/** The call of `finalize()` that anybody sends before the anchor of its slot, from `evm-crosschain-deploy certificate`. */
export const readCertificate = dir => { const at = join(dir, "finalize.json"); return existsSync(at) ? JSON.parse(readFileSync(at, "utf8")) : undefined; };

/** Deploy the bundle on a private node and admit its batches there by the proofs in `dir`: what each transaction takes. */
async function rehearse(b, dir) {
  const n = await localNode(b.chainId), from = "0x" + "d0".repeat(20);
  try {
    const gate = b.contracts[2], { anchorAuthority } = gate.built;
    for (const a of [from, anchorAuthority]) await n.rpc("anvil_setBalance", a, "0x3635c9adc5dea00000");
    const gas = await deploy(n.rpc, b, tx => n.send({ ...tx, from }));
    need(Object.keys(await deploy(n.rpc, b, () => { throw new Error("sent twice"); })).length === 0, "Running it again sends something.");
    const certificate = readCertificate(dir);
    for (const [i, batch] of b.records.batches.entries()) {
      const { root, seq, anchor, statementsRoot } = batch;
      need(certificate?.slot === seq && certificate.bankHash === batch.bankHash, `There is no certificate of slot ${seq} here, and the gate takes no anchor without one.`);
      checkSize(certificate.data);
      const finalized = await n.send({ from, to: b.contracts[5].address, value: "0x0", data: certificate.data });
      need(BigInt(finalized.status) === 1n, `The certificate of slot ${seq} is refused.`);
      gas[`finalize ${seq}`] = Number(BigInt(finalized.gasUsed));
      const registered = await n.send({ from: anchorAuthority, to: gate.address, value: "0x0", data: setAnchorData(batch) });
      need(BigInt(registered.status) === 1n, `The gate refuses the anchor of batch ${seq}.`);
      gas[`setAnchor ${seq}`] = Number(BigInt(registered.gasUsed));
      const at = join(dir, `records.batch${i}.j128.env`);
      if (!existsSync(at)) { console.log(`Batch ${seq} has no proof here, so what admitting it takes is not known.`); continue; }
      const verifier = b.contracts[1].address;
      const { front, packet } = await prepareAdmission(n.rpc, from, verifier, b.records.vkDigest, statementsRoot, readFileSync(at));
      const data = admitBatch(root, seq, anchor, packet);
      checkSize(data);
      const staged = await n.send({ from, to: verifier, value: "0x0", data: front });
      need(BigInt(staged.status) === 1n, `The verifier refuses the front of batch ${seq}.`);
      gas[`stageFront ${seq}`] = Number(BigInt(staged.gasUsed));
      const r = await n.send({ from, to: gate.address, value: "0x0", data });
      need(BigInt(r.status) === 1n, `The gate refuses the proof of batch ${seq}.`);
      gas[`admitBatch ${seq}`] = Number(BigInt(r.gasUsed));
      console.log(`Batch ${seq}: stageFront ${staged.rawBytes} bytes, admitBatch ${r.rawBytes} bytes including transaction envelopes.`);
    }
    return gas;
  } finally { n.stop(); }
}
/** What the page and an operator's file have of it. */
export const deployment = (b, sent, more = {}) => {
  const [pcs, verifier, gate, escrow, inbox, certificates] = b.contracts.map(c => c.address);
  return { chainId: b.chainId, deployed: sent, escrowAddress: escrow, gateAddress: gate, inboxAddress: inbox, certificatesAddress: certificates, verifierAddress: verifier, commitmentAddress: pcs,
    origin: b.origin, vaultScope: b.target, inboxGap: b.gap, openToNewOrders: b.openToNewOrders, anchorAuthority: b.contracts[2].built.anchorAuthority,
    admits: b.records.batches.map(({ seq, root, anchor }) => ({ seq, root, anchor })), ...more };
};

async function main() {
  const { values: o, positionals } = parseArgs({ allowPositionals: true, options: { "rpc-url": { type: "string" }, broadcast: { type: "boolean" }, account: { type: "string" } } });
  if (positionals.length !== 1) throw new Error("usage: deploy-crosschain-escrow.mjs DIR [--rpc-url URL [--broadcast --account NAME]]");
  const dir = positionals[0], b = readBundle(dir), write = d => { const at = join(dir, "deployment.json"); writeFileSync(at, JSON.stringify(d, null, 2) + "\n"); console.log(JSON.stringify(d, null, 2)); };
  for (const c of b.contracts) console.log(`${c.name}  ${c.address}  ${c.runtimeBytes} bytes  code hash ${c.codeHash}`);
  console.log(`The bundle contains ${b.records.batches.length} batch(es). New orders stay closed until a live authority publishes anchors.`);

  if (o.broadcast) {
    need(o["rpc-url"], "--broadcast needs --rpc-url.");
    need(o.account, "--broadcast needs --account, a keystore account of cast.");
    need(TEST_CHAINS[b.chainId], `${b.chainId} is no test chain. Orders need a live anchor publisher to settle.`);
    need(b.originIsDerived, "The escrow has a name given by hand, which is for local runs: another escrow could have it too.");
    const git = (...a) => execFileSync("git", ["-C", HERE, ...a], { encoding: "utf8" }).trim();
    need(git("status", "--porcelain") === "", "The working tree has changes that are in no commit. What is deployed has to be of a commit.");
    // Everything that the chain will be asked to take, taken here first.
    const tried = await rehearse(b, dir);
    need(b.records.batches.every(x => tried[`admitBatch ${x.seq}`] !== undefined), "Every batch needs its proof here before the gate is worth sending.");
    const url = o["rpc-url"], rpc = node(url), commit = git("rev-parse", "HEAD");
    const send = async tx => {
      console.log(`${tx.name}: sending`);
      return JSON.parse(execFileSync("cast", ["send", "--json", "--gas-limit", String(MOST_GAS - 1), "--rpc-url", url, "--account", o.account, tx.to, tx.data], { encoding: "utf8", stdio: ["inherit", "pipe", "inherit"], maxBuffer: 1 << 26 }));
    };
    const gas = await deploy(rpc, b, send);
    return write(deployment(b, true, { commit, gas }));
  }

  if (o["rpc-url"]) {
    const rpc = node(o["rpc-url"]);
    need(BigInt(await rpc("eth_chainId")) === BigInt(b.chainId), `The bundle is for the chain ${b.chainId}, and the node is on another.`);
    need((await rpc("eth_getCode", FACTORY, "latest")) === FACTORY_CODE, "The factory is not on this chain.");
    const gas = {};
    for (const [i, { name, creates, ...call }] of transactions(b).entries()) {
      if (await there(rpc, b.contracts[i])) { console.log(`${name}: there already`); continue; }
      checkSize(call.data);
      need((await rpc("eth_call", { ...call, gas: GAS_LIMIT }, "latest")) === creates, `${name}: the factory would make something else.`);
      gas[name] = Number(BigInt(await rpc("eth_estimateGas", call)));
      checkGas(name, gas[name]);
    }
    console.log("Nothing was sent.");
    return write(deployment(b, Object.keys(gas).length === 0, { gas }));
  }

  const gas = await rehearse(b, dir);
  console.log("Rehearsed on a private node. Nothing left this machine.");
  write(deployment(b, false, { settles: b.records.batches.every(x => gas[`admitBatch ${x.seq}`] !== undefined), gas }));
}

if (process.argv[1] && fileURLToPath(import.meta.url) === process.argv[1]) main().catch(e => { console.error(e.message); process.exitCode = 1; });
