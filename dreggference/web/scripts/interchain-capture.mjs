// SPDX-License-Identifier: AGPL-3.0-or-later
// Take the proofs that `src/interchain_atomic.ts` checks from public nodes, into `src/interchain_capture.json`: node scripts/interchain-capture.mjs [<directory for what is taken on the way>]
//
// Base's nodes keep the state of the block that its anchor names. Robinhood Chain's keep about the last 128 blocks, and an assertion on Ethereum is of a block some minutes old. So its state
// is taken every five seconds until an assertion passes it, and the headers from the asserted block down to the nearest one taken join the two. That takes up to an hour, and Ethereum's
// finality after it a quarter of one. What was taken before in the directory is used again.
import { appendFileSync, existsSync, mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";

const DIR = (process.argv[2] ?? "node_modules/.cache/interchain").replace(/\/?$/, "/"), OUT = new URL("../src/interchain_capture.json", import.meta.url);
mkdirSync(DIR, { recursive: true });
const ETHEREUM = "https://ethereum-rpc.publicnode.com", BEACON = "https://ethereum-beacon-api.publicnode.com", BASE = "https://base.drpc.org", ROBINHOOD = "https://rpc.mainnet.chain.robinhood.com";
const REGISTRY = "0x909f6cf47ed12f010a796527f562bfc26c7f4e72", ROLLUP = "0x23a19d23e89166adedbdcb432518ab01e4272d94", ASSERTION_CREATED = "0x901c3aee23cf4478825462caaab375c606ab83516060388344f0650340753630";
const WETH = "0x4200000000000000000000000000000000000006", WETH_USDC = "0xd0b53D9277642d899DF5C87A3966A349A798F224", WETH_USDC_30 = "0x6c561B446416E1A00E8E93E221854d6eA4171372";
const NVDA = "0xd0601CE157Db5bdC3162BbaC2a2C8aF5320D9EEC", NVDA_USD = "0xC9d16E4f2569b9E3ea0468fD85844953713DC2a2", HOLDERS = ["0x8366a39cc670b4001a1121b8f6a443a643e40951", "0x39adb8acd07427d338b5f1afab436a04abfdb7c4"];
/** Where OpenZeppelin 5 keeps an ERC-20's balances. */
const ERC20 = 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00n;

const un = h => { const s = h.replace(/^0x/, ""); return Uint8Array.from(Buffer.from(s.length % 2 ? "0" + s : s, "hex")); }, hx = b => Buffer.from(b).toString("hex"), bare = h => h.replace(/^0x/, "").toLowerCase();
const keccak = (...p) => keccak_256(Buffer.concat(p.map(x => Buffer.from(x)))), word = n => un(BigInt(n).toString(16).padStart(64, "0")), mapping = (key, slot) => "0x" + hx(keccak(word(key), word(slot))), hexNumber = n => "0x" + n.toString(16);
const sleep = ms => new Promise(r => setTimeout(r, ms));
async function rpc(url, method, ...params) {
  for (let i = 0; ; i++) {
    try {
      const r = await (await fetch(url, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), signal: AbortSignal.timeout(20_000) })).json();
      if (r.error) throw new Error(`${method}: ${JSON.stringify(r.error).slice(0, 200)}`);
      return r.result;
    } catch (e) { if (i === 4) throw e; await sleep(800 * (i + 1)); }
  }
}
const size = (n, short) => n < 56 ? [short + n] : (b => [short + 55 + b.length, ...b])([...un(n.toString(16))]);
const bytes = b => b.length === 1 && b[0] < 128 ? b : Uint8Array.from([...size(b.length, 128), ...b]), number = h => BigInt(h) === 0n ? new Uint8Array() : un(BigInt(h).toString(16));
/** The header of a block that a node told of, whose hash is the one it told. */
function header(b) {
  const f = [un(b.parentHash), un(b.sha3Uncles), un(b.miner), un(b.stateRoot), un(b.transactionsRoot), un(b.receiptsRoot), un(b.logsBloom), number(b.difficulty), number(b.number), number(b.gasLimit), number(b.gasUsed), number(b.timestamp), un(b.extraData), un(b.mixHash), un(b.nonce)];
  for (const [name, of] of [["baseFeePerGas", number], ["withdrawalsRoot", un], ["blobGasUsed", number], ["excessBlobGas", number], ["parentBeaconBlockRoot", un], ["requestsHash", un]]) if (b[name] != null) f.push(of(b[name]));
  const body = Buffer.concat(f.map(bytes)), raw = Uint8Array.from([...size(body.length, 192), ...body]);
  if ("0x" + hx(keccak(raw)) !== b.hash) throw new Error(`The header of block ${Number(b.number)} has another hash.`);
  return hx(raw);
}
/** The path of a slot, by its key: a node's answer is not trusted to be in the order that was asked. */
const path = (proof, slot) => { const found = proof.storageProof.find(p => BigInt(p.key) === BigInt(slot)); if (!found) throw new Error(`No path of slot ${slot} was given.`); return found; };
const nodes = (name, proof) => Object.fromEntries(proof.map((n, i) => [`${name}[${i}]`, bare(n)]));

// --- Robinhood Chain, until an assertion passes what was taken ---
const taken = DIR + "taken.jsonl", asserted = DIR + "assertion.json";
if (!existsSync(asserted)) {
  const from = await rpc(ETHEREUM, "eth_blockNumber"); let first, looked = 0;
  for (; ;) {
    const t0 = Date.now();
    try {
      const { number: at, hash } = await rpc(ROBINHOOD, "eth_getBlockByNumber", "latest", false), latest = BigInt(await rpc(ROBINHOOD, "eth_getStorageAt", NVDA_USD, "0xd", at)), round = latest >> 48n & 0xffff_ffffn;
      const [token, oracle] = await Promise.all([rpc(ROBINHOOD, "eth_getProof", NVDA, HOLDERS.map(a => mapping(a, ERC20)), at), rpc(ROBINHOOD, "eth_getProof", NVDA_USD, ["0xd", mapping(round, 17n)], at)]);
      appendFileSync(taken, JSON.stringify({ number: at, hash, token, oracle }) + "\n"); first ??= Number(at);
    } catch (e) { console.log(String(e).slice(0, 200)); }
    if (Date.now() - looked > 60_000 && first) {
      looked = Date.now();
      const logs = await rpc(ETHEREUM, "eth_getLogs", { address: ROLLUP, fromBlock: from, toBlock: "latest", topics: [ASSERTION_CREATED] }); let done = false;
      for (const event of logs) { const block = await rpc(ROBINHOOD, "eth_getBlockByHash", "0x" + event.data.slice(2 + 64 * 13, 2 + 64 * 14), false); if (Number(block.number) >= first) { writeFileSync(asserted, JSON.stringify({ event, block })); done = true; break; } }
      if (done) break;
    }
    await sleep(Math.max(0, 5000 - (Date.now() - t0)));
  }
}
const { event, block: top } = JSON.parse(readFileSync(asserted, "utf8")), words = event.data.slice(2).match(/.{64}/g);
const near = readFileSync(taken, "utf8").trim().split("\n").map(l => JSON.parse(l)).filter(c => Number(c.number) <= Number(top.number)).at(-1), many = Number(top.number) - Number(near.number) + 1;
console.log(`Robinhood Chain: block ${Number(top.number)} is asserted, and the state of ${Number(near.number)} was taken: ${many} headers`);

// --- Ethereum, at a final block that knows the assertion ---
let light;
for (; ;) {
  light = (await (await fetch(BEACON + "/eth/v1/beacon/light_client/finality_update", { signal: AbortSignal.timeout(20_000) })).json()).data.finalized_header;
  if (Number(light.execution.block_number) >= Number(event.blockNumber)) break;
  console.log(`Ethereum's final block is ${light.execution.block_number}, and the assertion is in ${Number(event.blockNumber)}`); await sleep(60_000);
}
const le = (n, k) => hx(Uint8Array.from({ length: k }, (_, i) => Number(BigInt(n) >> BigInt(8 * i) & 255n))), x = light.execution, b = light.beacon, at = hexNumber(Number(x.block_number));
const beacon = le(b.slot, 8) + le(b.proposer_index, 8) + bare(b.parent_root) + bare(b.state_root) + bare(b.body_root);
const payload = bare(x.parent_hash) + bare(x.fee_recipient) + bare(x.state_root) + bare(x.receipts_root) + bare(x.logs_bloom) + bare(x.prev_randao) + le(x.block_number, 8) + le(x.gas_limit, 8) + le(x.gas_used, 8) + le(x.timestamp, 8) + le(584, 4)
  + le(x.base_fee_per_gas, 32) + bare(x.block_hash) + bare(x.transactions_root) + bare(x.withdrawals_root) + le(x.blob_gas_used, 8) + le(x.excess_blob_gas, 8) + bare(x.extra_data);
const l1 = (address, ...slots) => rpc(ETHEREUM, "eth_getProof", address, slots, at);

const name = event.topics[1], rollup = await l1(ROLLUP, mapping(name, 117n)), headers = {};
for (let i = 0; i < many; i += 8) await Promise.all(Array.from({ length: Math.min(8, many - i) }, async (_, j) => { headers[`header[${i + j}]`] = header(await rpc(ROBINHOOD, "eth_getBlockByNumber", hexNumber(Number(top.number) - i - j), false)); }));
const robinhood = { chainId: 4663, name: "Robinhood Chain", anchor: bare(ROLLUP), token: { address: bare(NVDA), symbol: "NVDA", codeHash: bare(near.token.codeHash) }, from: { address: bare(HOLDERS[0]), slot: mapping(HOLDERS[0], ERC20) }, to: { address: bare(HOLDERS[1]), slot: mapping(HOLDERS[1], ERC20) }, oracle: bare(NVDA_USD),
  parts: { ...nodes("l1.rollup", rollup.accountProof), ...nodes("l1.assertion", path(rollup, mapping(name, 117n)).proof), assertion: bare(name), "assertion.parent": bare(event.topics[2]), "assertion.state": words.slice(13, 19).join(""), "assertion.inbox": words[19],
    ...Object.fromEntries(Array.from({ length: many }, (_, i) => [`header[${i}]`, headers[`header[${i}]`]])),
    ...nodes("l2.token", near.token.accountProof), ...nodes("l2.from", path(near.token, mapping(HOLDERS[0], ERC20)).proof), ...nodes("l2.to", path(near.token, mapping(HOLDERS[1], ERC20)).proof), ...nodes("l2.oracle", near.oracle.accountProof), ...nodes("l2.round", path(near.oracle, "0xd").proof), ...nodes("l2.price", path(near.oracle, mapping(BigInt(path(near.oracle, "0xd").value) >> 48n & 0xffff_ffffn, 17n)).proof) } };

// --- Base, at the block of its anchor ---
const registry = await l1(REGISTRY, "0x2"), game = "0x" + BigInt(path(registry, "0x2").value).toString(16).padStart(40, "0"), [account, code] = await Promise.all([l1(game), rpc(ETHEREUM, "eth_getCode", game, at)]);
const anchor = hexNumber(BigInt("0x" + bare(code).slice(2 * (98 + 84), 2 * (98 + 116)))), head = await rpc(BASE, "eth_getBlockByNumber", anchor, false);
const [weth, pool] = await Promise.all([rpc(BASE, "eth_getProof", WETH, [WETH_USDC_30, WETH_USDC].map(a => mapping(a, 3n)), anchor), rpc(BASE, "eth_getProof", WETH_USDC, ["0x0"], anchor)]);
const base = { chainId: 8453, name: "Base", anchor: bare(REGISTRY), token: { address: bare(WETH), symbol: "WETH", codeHash: bare(weth.codeHash) }, from: { address: bare(WETH_USDC_30), slot: mapping(WETH_USDC_30, 3n) }, to: { address: bare(WETH_USDC), slot: mapping(WETH_USDC, 3n) }, oracle: bare(WETH_USDC),
  parts: { ...nodes("l1.registry", registry.accountProof), ...nodes("l1.anchor", path(registry, "0x2").proof), ...nodes("l1.game", account.accountProof), code: bare(code), output: "00".repeat(32) + bare(head.stateRoot) + bare(head.withdrawalsRoot) + bare(head.hash), "header[0]": header(head),
    ...nodes("l2.token", weth.accountProof), ...nodes("l2.from", path(weth, mapping(WETH_USDC_30, 3n)).proof), ...nodes("l2.to", path(weth, mapping(WETH_USDC, 3n)).proof), ...nodes("l2.oracle", pool.accountProof), ...nodes("l2.price", path(pool, "0x0").proof) } };

// The beacon block's root is what the page takes for final, so it is made here from the header that the node gave, and compared by whoever wants to with a node of their own.
const { beaconRoot } = await import("../src/interchain_atomic.ts");
writeFileSync(OUT, JSON.stringify({ taken: new Date(Number(x.timestamp) * 1000).toISOString(), beaconRoot: hx(beaconRoot(un(beacon))), shared: { beacon, payload, branch: light.execution_branch.map(bare).join("") }, chains: { base, robinhood } }, null, 1) + "\n");
console.log(`Ethereum block ${x.block_number}, Base block ${Number(anchor)}, Robinhood Chain block ${Number(near.number)}`);
