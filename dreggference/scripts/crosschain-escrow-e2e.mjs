#!/usr/bin/env node
// SPDX-License-Identifier: AGPL-3.0-or-later
// One order each way through the compiled contracts, on a private local node.
//
//   evm-crosschain-deploy certificate REPOSITORY DIR   DIR/voters.json and DIR/finalize.json
//   node crosschain-escrow-e2e.mjs prepare DIR      the calls, and DIR/setup.json for `evm-crosschain-deploy emit DIR`
//   node crosschain-escrow-e2e.mjs run DIR          with DIR/bundle.json and the proof DIR/records.batch0.j128.env
//
// The calls are `panzk-zkvm/tests/data/evm_crosschain_calls.json`. `prepare` makes them by the page's own code (`web/src/evm_onboarding.ts`) and, with `--write`, writes the file; the
// Rust test `evm_crosschain_calls_are_the_recorded_ones` makes them by the crates. `run --write` writes the node's inbox for the Rust test that moves a vault's cursor by it.
import assert from "node:assert/strict";
import { copyFileSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { GAS_LIMIT, MAX_BYTES, MOST_GAS, admitBatch, bytes, checkSize, deploy, hex, keccak, localNode, prepareAdmission, readBundle, readCertificate, setAnchorData, stageFront } from "./deploy-crosschain-escrow.mjs";
import * as onboarding from "../web/src/evm_onboarding.ts";

const DATA = fileURLToPath(new URL("../../panzk/crates/panzk-zkvm/tests/data/", import.meta.url)), CALLS = join(DATA, "evm_crosschain_calls.json");
const [, , what, dir] = process.argv, writes = process.argv.includes("--write");
const of = (n, b) => new Uint8Array(n).fill(b), text = s => new TextEncoder().encode(s), cat = (...p) => Uint8Array.from(Buffer.concat(p.map(x => Buffer.from(x))));
const word = n => { const w = Buffer.alloc(32); w.write(BigInt(n).toString(16).padStart(64, "0"), "hex"); return w; };
const PROGRAM = of(32, 0x11), GENESIS = of(32, 0x22), VAULT = of(32, 0x33);

function calls() {
  const v = JSON.parse(readFileSync(join(DATA, "evm_onboarding.json"), "utf8")), un = k => bytes("0x" + v[k]);
  const filled = onboarding.read(un("terms"), un("invoice"), un("memo")), late = { ...filled, nullifier: of(32, 0x67) };
  const settle = (p, kind, time, payee) => {
    const at = Buffer.alloc(8); at.writeBigUInt64BE(time);
    const outcome = cat(text("JSP2REV1"), onboarding.orderId(p), [kind], at, of(32, 3), payee);
    assert.equal(onboarding.record(p, PROGRAM, { owner: PROGRAM, data: outcome }).kind, kind === 1 ? "filled" : "expired");
    return cat(bytes("0x11da60b4"), text("DRGXC/TERMS/v1"), onboarding.terms(p), text("JSP2REV1/ACCOUNT/v1"), PROGRAM, GENESIS, of(32, 0xad), outcome);
  };
  const payee = of(20, 0xee), recipient = of(20, 0xb1), payload = text("a trade"), rest = Buffer.alloc(32 - payload.length);
  const wei = Buffer.alloc(16); wei.write(filled.wei.toString(16).padStart(32, "0"), "hex");
  const all = { maker: filled.maker, wei, payee, fund: onboarding.fundCall(filled), settle: settle(filled, 1, filled.expiry, payee), fundLate: onboarding.fundCall(late),
    settleLate: settle(late, 2, late.expiry + 1n, of(20, 0)), user: of(20, 0xb0), recipient, payload,
    force: cat(bytes("0xb3c34f3d"), word(1), Buffer.alloc(12), recipient, word(96), word(payload.length), payload, rest) };
  return JSON.stringify({ ...Object.fromEntries(Object.entries(all).map(([k, b]) => [k, hex(b)])), now: 1_799_990_000 }, null, 1) + "\n";
}

function prepare() {
  // The bytes of a transaction close to the cap include more than the calldata.
  assert.throws(() => checkSize(hex(of(MAX_BYTES - 1, 1))), /signed bytes/);
  const made = calls();
  if (writes) writeFileSync(CALLS, made);
  assert.equal(readFileSync(CALLS, "utf8"), made, "the calls that Rust is held to");
  copyFileSync(CALLS, join(dir, "calls.json"));
  const c = JSON.parse(made), leaf = settle => keccak(bytes(settle).slice(394));
  // The orders are for an escrow with this name, on Base's chain id so that the vault's rule for Base reads the inbox. The bank hash is that of the certified slot of
  // Solana's mainnet, and the records are not of that bank: nothing here looks, which is why the gate has an authority.
  const certificate = readCertificate(dir);
  assert.ok(certificate, "evm-crosschain-deploy certificate comes first");
  const setup = { chainId: 8453, salt: hex(of(32, 0)), program: hex(PROGRAM), genesis: hex(GENESIS), vault: hex(VAULT), origin: "0x" + c.fund.slice(2 + 36, 2 + 36 + 64), gap: 12, minSlot: 1,
    anchorAuthority: hex(of(20, 0xa4)), voters: JSON.parse(readFileSync(join(dir, "voters.json"), "utf8")),
    batches: [{ seq: certificate.slot, bankHash: certificate.bankHash, leaves: [leaf(c.settle), leaf(c.settleLate)] }] };
  writeFileSync(join(dir, "setup.json"), JSON.stringify(setup, null, 2) + "\n");
}

/** RLP of a list of byte strings. */
function rlp(items) {
  const head = (short, n) => n < 56 ? [short + n] : (l => [short + 55 + l.length / 2, ...Buffer.from(l, "hex")])(((h) => h.length % 2 ? "0" + h : h)(n.toString(16)));
  const body = cat(...items.map(b => b.length === 1 && b[0] < 128 ? b : cat(head(0x80, b.length), b)));
  return cat(head(0xc0, body.length), body);
}

/** The header's bytes, from the fields that a node answers. They have the block's hash, or this node counts another field. */
function header(b) {
  const n = x => { const h = BigInt(x).toString(16); return x === "0x0" ? new Uint8Array() : bytes("0x" + (h.length % 2 ? "0" + h : h)); };
  const raw = rlp([bytes(b.parentHash), bytes(b.sha3Uncles), bytes(b.miner), bytes(b.stateRoot), bytes(b.transactionsRoot), bytes(b.receiptsRoot), bytes(b.logsBloom), n(b.difficulty), n(b.number), n(b.gasLimit),
    n(b.gasUsed), n(b.timestamp), bytes(b.extraData), bytes(b.mixHash), bytes(b.nonce), n(b.baseFeePerGas), bytes(b.withdrawalsRoot), n(b.blobGasUsed), n(b.excessBlobGas), bytes(b.parentBeaconBlockRoot), bytes(b.requestsHash)]);
  assert.equal(keccak(raw), b.hash, "the header's fields");
  return raw;
}

async function run() {
  const b = readBundle(dir), c = JSON.parse(readFileSync(CALLS, "utf8")), [batch] = b.records.batches;
  const [, verifier, gate, escrow, inbox, certificates] = b.contracts, wei = BigInt(c.wei), anyone = "0x" + "a0".repeat(20), gas = {};
  const n = await localNode(b.chainId, { timestamp: c.now });
  try {
    const { rpc } = n, balance = async a => BigInt(await rpc("eth_getBalance", a, "latest")), selector = s => keccak(text(s)).slice(0, 10);
    for (const a of [anyone, c.maker, c.user, gate.built.anchorAuthority]) await rpc("anvil_setBalance", a, "0x56bc75e2d63100000");
    Object.assign(gas, await deploy(rpc, b, tx => n.send({ ...tx, from: anyone })));
    // Fees are paid from the sender's ether: the checks of the maker's balance leave them out.
    const does = async (name, from, to, data, value = 0n) => {
      const r = await n.send({ from, to: to.address, data, value: "0x" + value.toString(16) });
      assert.equal(r.status, "0x1", `${name} was refused`);
      gas[name] = Number(BigInt(r.gasUsed));
      assert.ok(gas[name] < MOST_GAS && r.rawBytes < MAX_BYTES, `${name} exceeds transaction limits`);
      console.log(`${name}: ${bytes(data).length} calldata bytes, ${r.rawBytes} bytes including transaction envelope`);
      return r;
    };
    // A call that reverts with the number of its reason, as the contracts write it: four bytes or a SlabReject.
    const refuses = async (name, from, to, data, value = 0n) => {
      checkSize(data);
      await assert.rejects(rpc("eth_call", { from, to: to.address, data, value: "0x" + value.toString(16), gas: GAS_LIMIT }, "latest"), e => /revert/i.test(e.message), `${name} was taken`);
    };
    const asks = (to, data) => rpc("eth_call", { to: to.address, data }, "latest");

    // The inbox, which needs no proof.
    const r = await does("force", c.user, inbox, c.force), block = await rpc("eth_getBlockByNumber", r.blockNumber, false);
    const head = bytes(await asks(inbox, selector("head()")));
    assert.equal(BigInt(hex(head.slice(0, 32))), 1n);
    // The words that the vault's rule reads: how many entries there are, and the chain after the first.
    const slots = [4, 8].map(k => hex(word(k))), proof = await rpc("eth_getProof", inbox.address, slots, r.blockNumber);
    const nodes = l => l.map(x => x.slice(2)).join(" "), eight = x => BigInt(x).toString(16).padStart(16, "0");
    const seen = [["chain", eight(b.chainId)], ["inbox", inbox.address.slice(2)], ["time", eight(block.timestamp)], ["hash", block.hash.slice(2)], ["head", hex(head.slice(32)).slice(2)], ["header", hex(header(block)).slice(2)],
      ["account", nodes(proof.accountProof)], ["len", nodes(proof.storageProof[0].proof)], ["last", nodes(proof.storageProof[1].proof)]].map(l => l.join(" ")).join("\n") + "\n";
    writeFileSync(join(dir, "inbox.txt"), seen);
    if (writes) writeFileSync(join(DATA, "evm_crosschain_inbox.txt"), seen);

    // Nobody gives the verifier another commitment contract.
    assert.equal(await asks(verifier, selector("pcs()")), hex(cat(Buffer.alloc(12), bytes(b.contracts[0].address))));
    await refuses("initialize", anyone, verifier, selector("initialize(address)") + "00".repeat(12) + anyone.slice(2));

    assert.equal(bytes(c.fund).length, 394);
    await refuses("fund, from another than the maker", anyone, escrow, c.fund, wei);
    await refuses("fund, with less", c.maker, escrow, c.fund, wei - 1n);
    await does("fund", c.maker, escrow, c.fund, wei);
    assert.equal(BigInt(await rpc("eth_getStorageAt", escrow.address, keccak(bytes(c.fund).slice(4)), "latest")), 1n);
    await refuses("fund, twice", c.maker, escrow, c.fund, wei);
    await does("fund, the order nobody fills", c.maker, escrow, c.fundLate, wei);
    assert.equal(await balance(escrow.address), 2n * wei);

    const opens = r => selector("proveLeaf(bytes32,bytes32,uint256,bytes32[16])") + [batch.root, r.leaf, hex(word(r.index)), ...r.siblings].map(w => w.slice(2)).join("");
    const envelope = new Uint8Array(readFileSync(join(dir, "records.batch0.j128.env")));
    const { front, prefix, packet } = await prepareAdmission(rpc, anyone, verifier.address, b.records.vkDigest, batch.statementsRoot, envelope);
    const changed = Uint8Array.from(packet), moved = Uint8Array.from(packet);
    changed[changed.length - 1] ^= 1; moved[4 + 32 * 61] ^= 1;
    await refuses("settle, before the batch", anyone, escrow, c.settle);
    await refuses("admitBatch, before setAnchor", anyone, gate, admitBatch(batch.root, batch.seq, batch.anchor, packet));
    await refuses("setAnchor, before the certificate", gate.built.anchorAuthority, gate, setAnchorData(batch));
    await does("finalize", anyone, certificates, readCertificate(dir).data);
    await refuses("setAnchor, from another than the authority", anyone, gate, setAnchorData(batch));
    await refuses("setAnchor, another bank hash", gate.built.anchorAuthority, gate, setAnchorData({ ...batch, bankHash: hex(of(32, 5)) }));
    await refuses("setAnchor, another root", gate.built.anchorAuthority, gate, setAnchorData({ ...batch, root: hex(of(32, 5)) }));
    await does("setAnchor", gate.built.anchorAuthority, gate, setAnchorData(batch));
    assert.equal(BigInt(await asks(gate, selector("anchored(bytes32)") + batch.anchor.slice(2))), 1n);
    await refuses("admitBatch, before stageFront", anyone, gate, admitBatch(batch.root, batch.seq, batch.anchor, packet));
    await refuses("stageFront, another statement", anyone, verifier, stageFront(b.records.vkDigest, hex(of(32, 5)), prefix, keccak(packet)));
    await refuses("stageFront past the cursor", anyone, verifier, stageFront(b.records.vkDigest, batch.statementsRoot, cat(prefix, [0]), keccak(packet)));
    await does("stageFront", anyone, verifier, front);
    assert.equal(BigInt(await asks(gate, selector("latest()"))), 0n);
    await refuses("admitBatch, another root", anyone, gate, admitBatch(hex(of(32, 5)), batch.seq, batch.anchor, packet));
    await refuses("admitBatch, a changed transcript", anyone, gate, admitBatch(batch.root, batch.seq, batch.anchor, moved));
    await refuses("admitBatch, another number", anyone, gate, admitBatch(batch.root, batch.seq + 1, batch.anchor, packet));
    await refuses("admitBatch, a changed proof", anyone, gate, admitBatch(batch.root, batch.seq, batch.anchor, changed));
    await does("admitBatch", anyone, gate, admitBatch(batch.root, batch.seq, batch.anchor, packet));
    await refuses("settle, before its record is opened", anyone, escrow, c.settle);
    await does("proveLeaf", anyone, gate, opens(batch.records[0]));
    await does("settle, filled", anyone, escrow, c.settle);
    assert.deepEqual([await balance(c.payee), await balance(escrow.address)], [wei, wei]);
    await refuses("settle, twice", anyone, escrow, c.settle);
    await does("proveLeaf, the expiry", anyone, gate, opens(batch.records[1]));
    const before = await balance(c.maker);
    await does("settle, expired", anyone, escrow, c.settleLate);
    assert.deepEqual([await balance(c.maker), await balance(escrow.address)], [before + wei, 0n]);
    await refuses("settle the expired one twice", anyone, escrow, c.settleLate);

    writeFileSync(join(dir, "gas-node.json"), JSON.stringify(gas, null, 2) + "\n");
    for (const [k, v] of Object.entries(gas)) { assert.ok(v < MOST_GAS, `${k} took ${v} gas`); console.log(`${k}: ${v} gas`); }
    console.log("ok: an order filled, an order expired and a forced entry");
  } finally { n.stop(); }
}

if (!dir || !["prepare", "run"].includes(what)) { console.error("usage: crosschain-escrow-e2e.mjs prepare|run DIR [--write]"); process.exitCode = 2; }
else await (what === "prepare" ? prepare() : run());
