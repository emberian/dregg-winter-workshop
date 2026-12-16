// Local Osaka and LiteSVM. The restarted browser needs no solver event,
// RPC history or precomputed spend.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { createECDH, createPublicKey, randomBytes, verify } from "node:crypto";
import { once } from "node:events";
import { mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { createInterface } from "node:readline";
import { fileURLToPath } from "node:url";
import { keccak_256 } from "@noble/hashes/sha3.js";

function decode(hex, length) {
  assert.match(hex, /^(?:[a-f0-9]{2})+$/);
  const bytes = Buffer.from(hex, "hex");
  if (length !== undefined) assert.equal(bytes.length, length);
  return bytes;
}

// Check exactly the SDK's single-instruction SIMD-0385 funding transaction.
// The local bank remains trusted for inclusion and independently checks the PDA.
function checkFunding(funding, order, adapter) {
  const maker = funding.subarray(0, 32), message = funding.subarray(96);
  assert.deepEqual(maker, order.subarray(444, 476), "Wrong maker for this order");
  const key = createPublicKey({format:"der", type:"spki",
    key:Buffer.concat([Buffer.from("302a300506032b6570032100","hex"), maker])});
  assert.ok(verify(null, message, key, funding.subarray(32, 96)), "Bad funding signature");
  // One signer, two read-only keys, inline CU and loaded-account limits.
  assert.deepEqual(message.subarray(0, 8), Buffer.from([0x81, 1, 0, 2, 12, 0, 0, 0]));
  assert.deepEqual(message.subarray(40, 42), Buffer.from([1, 4]));
  const account = i => message.subarray(42 + 32*i, 74 + 32*i);
  assert.deepEqual(account(0), maker);
  const ix = message.subarray(42 + 4*32 + 8);
  assert.equal(ix.length, 7 + 605);
  assert.deepEqual([ix[0], ix[6]].sort(), [2, 3]);
  assert.deepEqual(ix.subarray(1, 6), Buffer.from([3, 605 & 255, 605 >> 8, 1, 0]));
  assert.deepEqual(account(ix[0]), order.subarray(0, 32));
  assert.deepEqual(account(ix[6]), Buffer.alloc(32)); // system program
  assert.deepEqual(ix.subarray(7, -40), Buffer.concat([Buffer.from([109]),
    order.subarray(220), order.subarray(188, 220), order.subarray(32, 188)]));
  assert.deepEqual(ix.subarray(-40, -8), adapter, "Wrong checkpoint adapter");
  assert.deepEqual(ix.subarray(-8), Buffer.alloc(8)); // proof-based refund
}

async function settle({request, first, scope, rpc, port, position, delivery}) {
  const test = process.env.SOLANA_ORIGIN_TEST_BINARY;
  const args = ["--exact", "origin_ipc::signed_named_forward", "--ignored", "--nocapture", "--test-threads=1"];
  const cargo = ["test", "--offline", "--locked", "-j2", "-p", "dreggference-sdk", "--test", "solana_origin", "--"];
  const bank = spawn(test || "cargo", test ? args : [...cargo, ...args], {
    stdio:["pipe", "pipe", "inherit"], env:{...process.env, DSIG_THREADS:"2"}});
  await once(bank, "spawn");
  const completion = once(bank, "close");
  const lines = createInterface({input:bank.stdout});
  const stdout = lines[Symbol.asyncIterator]();
  async function receive(tag) {
    for (;;) {
      const {done, value} = await stdout.next();
      if (done) throw new Error("Origin stopped before " + tag);
      if (value.startsWith(tag + " ")) return value.split(" ").slice(1);
      console.log(value);
    }
  }
  try {
    // Pin the bank's deployment before requesting an order. The adapter
    // is outside the 596-byte order but inside the signed reserve instruction.
    const [program, genesis, adapter] = (await receive("deployment")).map(h => decode(h, 32));
    for (const key of [program, genesis, adapter]) assert.ok(key.some(Boolean));
    assert.notDeepEqual(program, adapter);
    const {descriptor, vault, pool, chainId, now, lamports, wei, expiry} = request;
    bank.stdin.write(["reserve", descriptor, vault, pool, chainId, now, lamports, wei, expiry].join(" ") + "\n");
    const [retained, payout, approval, signed] = await receive("funded");
    const order = decode(retained, 596);
    assert.deepEqual(order.subarray(0, 32), program);
    assert.deepEqual(order.subarray(32, 64), genesis);
    decode(payout, 32);
    decode(approval, 32);
    const funding = decode(signed);
    checkFunding(funding, order, adapter);
    // A valid signed transaction for another order or a corrupt signature
    // must stop the solver before any ETH is sent.
    const other = Buffer.from(order);
    other[188] ^= 1; // order salt
    assert.throws(() => checkFunding(funding, other, adapter), assert.AssertionError);
    assert.throws(() => checkFunding(funding, order, program), /Wrong checkpoint adapter/);
    const corrupt = Buffer.from(funding);
    corrupt[32] ^= 1; // signature
    assert.throws(() => checkFunding(corrupt, order, adapter), /Bad funding signature/);
    // Review the funded order against the original request and actual deployment.
    const field = (i, end) => order.subarray(i, end).toString("hex");
    assert.equal(order.readBigUInt64BE(96), chainId);
    assert.equal(field(104,124), vault);
    assert.equal(field(124,156), pool);
    assert.equal(field(252,284), scope);
    assert.deepEqual(order.subarray(316,348), Buffer.alloc(32)); // native SOL
    assert.equal(BigInt("0x" + field(348,364)), lamports);
    assert.equal(BigInt("0x" + field(396,412)), wei);
    assert.equal(order.readBigUInt64BE(508), expiry);
    const intent = await first.page.evaluate(async ({retained, delivery, payout}) => {
      const {vault, ownerRoot} = window.fixture;
      const {bytesToHex, hexToBytes} = await import("/src/encoding.ts");
      const {decodeSolanaOrder} = await import("/src/solana-opening.ts");
      const {order, terms} = decodeSolanaOrder(hexToBytes(retained));
      const fill = await vault.evmTargetFill(terms, order, delivery, hexToBytes(payout));
      if (bytesToHex(fill.note.ownerRoot) !== bytesToHex(ownerRoot) || fill.value !== delivery)
        throw new Error("The funded order does not pay this wallet in ETH.");
      return bytesToHex(fill.intentId);
    }, {retained, delivery, payout});
    await first.page.context().close();

    const directory = mkdtempSync(join(tmpdir(), "solana-exit-"));
    console.log(JSON.stringify({directory, intent, fundingVerified:true}));
    const approved = join(directory, "approved.bin");
    writeFileSync(approved, order);
    const generator = fileURLToPath(new URL("../../scripts/solana_fill_evidence.py", import.meta.url));
    const links = Number(process.env.SOLANA_HISTORY_LINKS ?? 64);
    assert.ok(Number.isInteger(links) && links >= 0 && links <= 64);
    const transfers = process.env.SOLANA_HISTORY_EMPTY !== "1";
    execFileSync("python3", ["-B", generator, directory, "--order", approved,
      "--position", String(position), "--anvil-port", String(port), "--payout", payout,
      "--delivery", String(delivery), process.env.SOLANA_DELAYED === "1" ? "--delayed" : "--atomic", "--history-links", String(links),
      ...(transfers ? ["--history-transfers"] : [])], {stdio:"inherit"});
    // The paying branch reads its own head from the running bank before
    // opening the archive. The gap branch is a discarded local test fork.
    const head = await rpc("eth_getBlockByNumber", "latest", false);
    const code = readFileSync(new URL("../../evm/artifacts/DreggFiVault.bin", import.meta.url));
    assert.equal(await rpc("eth_getCode", "0x" + vault, head.number), "0x" + code.toString("hex"));
    const policy = field(96,124) + Buffer.from(keccak_256(code)).toString("hex");
    const pin = head.hash.slice(2) + policy;
    const evidence = name => readFileSync(join(directory, name + ".bin")).toString("hex");
    if (links) {
      const gap = readFileSync(join(directory, "reader", "empty"));
      assert.equal(gap.length, 40);
      const emptyPin = gap.subarray(0,32).toString("hex") + policy;
      bank.stdin.write(`tips ${pin} ${BigInt(head.number)} ${emptyPin} ${gap.readBigUInt64BE(32)}\n`);
      for (const name of ["fill", "empty"]) {
        const headers = Array.from({length:links}, (_,i) =>
          readFileSync(join(directory, "archive", name, String(i))).toString("hex"));
        console.log(JSON.stringify({name, links, transfers, headerBytes:headers.join("").length/2}));
        bank.stdin.write(["archive", evidence(name), ...headers].join(" ") + "\n");
      }
      bank.stdin.end();
    } else {
      assert.equal(evidence("pin"), pin);
      bank.stdin.end("claim " + ["pin","fill","empty-pin","empty"].map(evidence).join(" ") + "\n");
    }
    const decisions = {};
    for (const branch of ["paid","refunded"]) {
      const [label, scoped, decision, amount, ...values] = await receive("confirmed");
      assert.equal(label, branch);
      assert.equal(scoped, intent);
      decode(decision, 32);
      assert.equal(BigInt(amount), lamports);
      assert.equal(values.length, 7);
      const [packets, bytes, cu, peakBytes, peakCu, fees, rent] = values.map(Number);
      assert.ok(values.every(v => Number.isSafeInteger(Number(v)) && Number(v) > 0));
      assert.ok(peakBytes <= 4096 && peakCu <= 1_400_000);
      decisions[branch] = {decision, packets, bytes, cu, peakBytes, peakCu, fees, rent};
    }
    assert.notEqual(decisions.paid.decision, decisions.refunded.decision);
    const [opening] = await receive("opening");
    const cold = decode(opening, 1588);
    const [codeExit] = await completion;
    assert.equal(codeExit, 0, "Origin settlement failed");
    return {cold, order, intent, decisions, links};
  } finally {
    lines.close();
    if (bank.exitCode === null) bank.kill();
  }
}

export async function runExit({rpc, port, rows, reopen, tier, schedule, vault, sig}) {
  const position = Number(process.env.SOLANA_ETH_POSITION ?? 5);
  assert.ok(Number.isInteger(position) && position >= 0 && position <= 4096);
  const lamports = BigInt(process.env.SOLANA_ETH_LAMPORTS ?? 5_000_000_000);
  const wei = BigInt(process.env.SOLANA_ETH_WEI ?? 99);
  const delivery = BigInt(process.env.SOLANA_ETH_DELIVERY ?? wei + 1n);
  assert.ok(0n < lamports && lamports < 2n**64n && 0n < wei && wei <= delivery && delivery < 2n**128n);
  // Ephemeral test passkey PRF. No credential or browser state goes to the bank.
  const prf = [...randomBytes(32)];
  const first = await reopen(prf);
  const descriptor = await first.page.evaluate(async () => {
    const {bytesToHex} = await import("/src/encoding.ts");
    return bytesToHex((await window.fixture.vault.descriptor()).raw);
  });
  const view = async method => (await rpc("eth_call", {to:vault, data:sig(method)}, "latest")).slice(2);
  const pool = await view("poolId()");
  const scope = await view("poolScope()");
  const chainId = BigInt(await rpc("eth_chainId"));
  const now = BigInt((await rpc("eth_getBlockByNumber", "latest", false)).timestamp);
  const expiry = now + BigInt(process.env.SOLANA_ETH_TTL ?? 3600);
  assert.ok(expiry > now);
  const request = {descriptor, vault:vault.slice(2).toLowerCase(), pool, chainId, now, lamports, wei, expiry};
  const {cold, order, intent, decisions, links} = await settle({request, first, scope, rpc, port, position, delivery});
  assert.equal(cold.readUInt32BE(48), position);
  assert.equal(BigInt("0x" + cold.subarray(32,48).toString("hex")), delivery);

  // Keep custody of the throwaway local EOA through withdrawal.
  const receiver = createECDH("secp256k1");
  receiver.generateKeys();
  const destination = keccak_256(receiver.getPublicKey().subarray(1)).slice(-20);
  const {page, owner} = await reopen(prf);
  prf.fill(0);
  assert.equal(first.owner, owner);
  const result = await page.evaluate(async ({raw, retained, recipient, schedule}) => {
    const {vault, ownerRoot} = window.fixture;
    // Make the no-history condition executable even if a later helper
    // starts trying to use the shared browser harness's snapshot reader.
    window.snapshotRpc = () => { throw new Error("Cold recovery must not consult the RPC"); };
    const {bytesToHex, randomBytes} = await import("/src/encoding.ts");
    const {decodeSolanaOrder, recoverSolanaOpening} = await import("/src/solana-opening.ts");
    const {order, terms} = decodeSolanaOrder(new Uint8Array(retained));
    const packet = new Uint8Array(raw);
    const recover = (b, owner = ownerRoot) => recoverSolanaOpening(vault, order, terms, owner, b);
    const {asset, poolScope, root, input:received} = await recover(packet);
    const refuse = async (bytes, owner) => {
      try { await recover(bytes, owner); } catch { return; }
      throw new Error("Accepted an invalid opening");
    };
    await refuse(packet.slice(1));
    await refuse(packet, new Uint8Array(32));
    for (const offset of [0, 47, 51, 52, packet.length - 1]) {
      const altered = packet.slice();
      altered[offset] ^= 1;
      await refuse(altered);
    }
    const empty = () => ({amount:0n, ownerRoot, salt:randomBytes(24)});
    const input = {
      asset, poolScope, root,
      inputs:[received, {index:0, path:new Uint8Array(received.path.length), note:empty(), dummy:true}],
      outputs:[empty(),empty(),empty()], withdrawal:received.note.amount,
      recipient:new Uint8Array(recipient), memoHash:randomBytes(32),
    };
    const start = performance.now();
    const {statement, digest, proofBytes} = await vault.proveEvm(input, schedule, true);
    return {proofMs:performance.now()-start, statement:bytesToHex(statement),
      digest:"0x"+bytesToHex(digest), proof:bytesToHex(proofBytes)};
  }, {raw:[...cold], retained:[...order], recipient:[...destination], schedule});
  await page.context().close();

  assert.equal(result.statement.slice(64,128), cold.subarray(0,32).toString("hex"));
  const address = "0x" + Buffer.from(destination).toString("hex");
  const balance = async account => BigInt(await rpc("eth_getBalance", account, "latest"));
  const before = await balance(address);
  const held = await balance(vault);
  assert.equal(held, BigInt(position * (position + 1) / 2) + delivery);
  const withdrawal = await rows.spend(vault, result);
  const restored = createECDH("secp256k1");
  restored.setPrivateKey(receiver.getPrivateKey());
  assert.deepEqual(keccak_256(restored.getPublicKey().subarray(1)).slice(-20), destination);
  assert.equal(await balance(address) - before, delivery);
  assert.equal(held - await balance(vault), delivery);
  const report = {tier, index:position, paidWei:String(delivery), openingBytes:cold.length,
    proofMs:result.proofMs, proofBytes:result.proof.length/2, withdrawal};
  console.log(JSON.stringify(report));
  // Local run summary, not a certificate. These are alternate bank forks.
  if (process.env.SOLANA_RUN_SUMMARY) {
    const summary = {schema:"dww/solana-order-run/v1", environment:"local", trustedCheckpoint:true,
      publication:process.env.SOLANA_DELAYED === "1" ? "adjacent" : "atomic",
      intent, reservedLamports:String(lamports), minimumWei:String(wei), links,
      alternativeForks:decisions, paid:{tier,index:position,deliveredWei:String(delivery),
        withdrawnWei:String(await balance(address)-before), openingBytes:cold.length,
        proofBytes:report.proofBytes, transactions:withdrawal.transactions, gas:withdrawal.gas}};
    writeFileSync(process.env.SOLANA_RUN_SUMMARY, JSON.stringify(summary,null,2)+"\n",{flag:"wx"});
  }
}
