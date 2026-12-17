// Run from web/ with Playwright, Chrome, Anvil and cast installed. No live RPC.
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { randomInt } from "node:crypto";
import { readFileSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname } from "node:path";
import { createServer as listen } from "node:net";
import { setTimeout as wait } from "node:timers/promises";
import { createServer } from "vite";

const native = process.argv.includes("--native");
const noon = native && process.env.P3_NOON === "1";
const service = process.argv.includes("--service");
const stream = process.argv.includes("--stream");
const layers = process.argv.includes("--layers");
if (stream && layers) throw new Error("--stream already includes the layer reduction.");
const rfq = process.argv.includes("--rfq");
const solanaExit = process.argv.includes("--solana-exit");
const settle = solanaExit || rfq || process.argv.includes("--settle");
if (service && (stream || layers || rfq || !settle || process.env.EVM_CAPITAL_OUT)) {
  throw new Error("Use --service only with --settle in the isolated local test.");
}
const rowLab = settle || process.argv.includes("--row");
const withdrawFill = process.argv.includes("--withdraw-fill");
const standard = process.argv.includes("--standard128");
const schedule = standard ? "quarter" : "quarter-everyday";
if (native && (!settle || (rfq && solanaExit) || stream || layers || service || standard
    || !process.env.P3_NATIVE_INIT || !process.env.P3_NATIVE_WASM)) {
  throw new Error("Launch the direct payment via p3_native.py with the matching WASM and verifier.");
}
const tier = native ? "DirectP3Lab" : standard ? "Standard128" : "Everyday80";
const fillOnly = settle || process.argv.includes("--fill-only");
const terminalOnly = process.argv.includes("--terminal-only");
if ((layers || stream) && !settle) throw new Error("--layers requires --settle or --rfq.");
if (settle && withdrawFill) throw new Error("--settle exercises payment and exit together.");
if (terminalOnly && (rowLab || withdrawFill)) throw new Error("Row and withdrawal checks require the browser.");
if (fillOnly && terminalOnly) throw new Error("Choose either --fill-only or --terminal-only.");

const port = await new Promise((resolve, reject) => {
  const server = listen().once("error", reject);
  server.listen(0, "127.0.0.1", () => {
    const {port} = server.address();
    server.close(() => resolve(port));
  });
});
const local = spawn("anvil", ["--host", "127.0.0.1", "--port", String(port), "--hardfork", "osaka", "--silent"]);
const rpc = async (method, ...params) => {
  const r = await fetch(`http://127.0.0.1:${port}`, {
    method: "POST", headers: {"content-type": "application/json"},
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }),
  });
  const {result, error} = await r.json();
  if (error) throw new Error(error.message);
  return result;
};
const sig = s => execFileSync("cast", ["sig", s], {encoding: "utf8"}).trim();
const word = n => BigInt(n).toString(16).padStart(64, "0");
const tail = hex => word(hex.length / 2) + hex.padEnd(Math.ceil(hex.length / 64) * 64, "0");
const evmHex = path => readFileSync(new URL("../../evm/" + path, import.meta.url)).toString("hex");
let capital, phase;
let to;
let vite, browser;
try {
  for (let i=0; i<100; i++) {
    if (local.exitCode !== null) throw new Error("Anvil did not start");
    try { if (await rpc("eth_chainId") === "0x7a69") break; } catch {}
    await wait(40);
  }
  assert.equal(local.exitCode, null);
  assert.match(await rpc("web3_clientVersion"), /anvil/i);
  const [from] = await rpc("eth_accounts");
  // Move CREATE off the deterministic Anvil address in the named route.
  if (solanaExit || (native && rfq && process.env.P3_NATIVE_FORMAT === "DWWP3S03")) await rpc("anvil_setNonce", from, "0x" + randomInt(1, 2 ** 46).toString(16));
  const transact = async (data, value, target, sender = from, expectedStatus = "0x1", budget) => {
    const hash = await rpc("eth_sendTransaction", { from:sender, ...(target ? {to:target} : {}), data, value, gas: settle ? "0x1000000" : "0x700000", ...(budget??{}) });
    for (let attempt = 0; attempt < 100; attempt++) {
      const receipt = await rpc("eth_getTransactionReceipt", hash);
      if (receipt) {
        assert.equal(receipt.status, expectedStatus, hash);
        if (capital) await capital.record(phase,receipt,data);
        return receipt;
      }
      await wait(20);
    }
    throw new Error("Anvil receipt timed out");
  };
  const send = async (data, value="0x0", target=to) => {
    assert.ok(target);
    return Number(BigInt((await transact(data, value, target)).gasUsed));
  };
  const deploy = async name => {
    const receipt = await transact("0x" + evmHex(`artifacts/${name}.init.bin`), "0x0");
    const address = receipt.contractAddress;
    assert.ok(address);
    assert.equal(await rpc("eth_getCode", address, "latest"), "0x" + evmHex(`artifacts/${name}.bin`));
    console.log(JSON.stringify({localDeployment:name, address, gas:Number(BigInt(receipt.gasUsed))}));
    return address;
  };
  const fixed = native ? "" : evmHex("test/fixtures/jsp2-statement.bin");
  const descriptor = fixed.slice(445 * 2, 477 * 2);
  if (!fillOnly) await terminalChecks(send, descriptor, fixed, deploy);
  if (!terminalOnly) await browserChecks(send, descriptor, deploy, transact);
} finally {
  local.kill();
  await browser?.close();
  await vite?.close();
}

// Compare two subclaims on the same local fork, with separate receipts.
// Neither call enters the vault. Never count these as spend receipts.
async function terminalChecks(send, descriptor, fixed, deploy) {
  const pub = fixed.slice(89 * 2, 441 * 2);
  const digest = fixed.slice(477 * 2);
  const whir = evmHex("test/fixtures/jsp2-whir.bin");
  const key = "8b49463576cf6f8f3bdff7748225c24e6e4081c23c7e2b4f731085a165752459";
  const label = Buffer.from("jsp2/u32/v1").toString("hex").padEnd(64, "0");
  const context = (await rpc("web3_sha3", "0x" + label + descriptor + digest + key)).slice(2);
  const checks = [
    ["WhirOpeningOnly", sig("verifyWhirOpening(bytes32,bytes32,bytes)") + key + context + word(96) + tail(whir)],
    ["Jsp2WhirPublic", sig("jsp2WhirPublic(bytes32,bytes)") + digest + word(64) + tail(pub + whir)],
  ];
  const target = await deploy("Jsp2WhirPublic");
  let openingDigest;
  for (const [name, data] of checks) {
    const got = await rpc("eth_call", {to:target, data}, "latest");
    assert.equal(got.length, 66);
    openingDigest ??= got;
    assert.equal(got, openingDigest);
    const gas = await send(data, "0x0", target);
    console.log(JSON.stringify({osakaSubcheck:name, bytes:(data.length-2)/2, gas}));
  }
}

async function browserChecks(send, descriptor, deploy, transact) {
  const { chromium } = createRequire(import.meta.url)("playwright");
  to = await deploy("DreggFiVault");
  const rows = native
    ? await (await import("./p3-settle.mjs")).deployDirect({rpc,sig,word,tail,pool:to,transact})
    : settle && await (await import("./row-settle.mjs")).deployRows({
    tier,deploy,transact,rpc,sig,word,tail,pool:to,layers,stream,service
  });
  await send(sig("initialize(bytes32,address,address,bytes32,bytes32,uint64)") + [123,rows.verifier || 456,789,rows.vk || 1,2,3600].map(word).join(""));
  // These tests load wallet modules lazily. Prevent an unrelated dev
  // dependency refresh from reloading a context during proof generation.
  vite = await createServer({
    ...(native ? {optimizeDeps:{noDiscovery:true},cacheDir:dirname(process.env.P3_NATIVE_INIT)+"/vite-local"} : {}),
    server:{port:0,host:"127.0.0.1",strictPort:false,hmr:false},
  });
  await vite.listen();
  browser = await chromium.launch({ channel: process.env.CHROME_CHANNEL || "chrome" });
  // Reproduce a test passkey PRF after closing the entire browser context.
  // No live wallet material or browser storage is transferred.
  const order = { program:Buffer.alloc(32,1), genesis:Buffer.alloc(32,2), originPool:Buffer.alloc(32,3),
    chainId:31337n, vault:Buffer.from(to.slice(2),"hex"), targetPool:Buffer.from(word(123),"hex"),
    spineScope:Buffer.alloc(32,4), salt:Buffer.alloc(32,5) };
  const orderBytes = Object.values(order).map(x => typeof x === "bigint"
    ? Buffer.from(word(x).slice(-16),"hex") : x);
  const reopen = async (key, terms = []) => {
    const prf = Array.isArray(key) ? key : Array(32).fill(key);
    const page = await browser.newPage();
    const threads = native ? await (await import("./p3-native-browser.mjs")).installNativeVault(page,process.env.P3_NATIVE_WASM,noon || !!rows.quoteS03) : 1;
    await page.exposeFunction("snapshotRpc", async ({method, params}) => {
      assert.ok(["eth_chainId", "eth_blockNumber", "eth_getBlockByNumber", "eth_call", "eth_getLogs"].includes(method));
      return rpc(method, ...params);
    });
    await page.goto(`http://127.0.0.1:${vite.httpServer.address().port}/#lab/prover`);
    const workloads = page.locator("#prover-bench-workload");
    assert.equal(await workloads.inputValue(), "js-1-12");
    if (!native) {
      await workloads.selectOption("evm-transfer-" + schedule);
      assert.ok((await workloads.locator("option:checked").textContent()).includes(tier));
    }
    const owner = await page.evaluate(async ({prf, terms, fields, threads}) => {
      const { VaultWasm } = await import("/src/vault.ts");
      const { bytesToHex } = await import("/src/encoding.ts");
      const vault = await VaultWasm.load({threads});
      if (threads === 2 && vault.prover.mode !== "mt") throw new Error("Threaded prover unavailable");
      const { ownerRoot } = await vault.open(new Uint8Array(prf));
      if (!fields) {
        window.fixture = {vault, ownerRoot};
        return bytesToHex(ownerRoot);
      }
      const [program,genesis,originPool,,address,targetPool,spineScope,salt] = fields.map(f => new Uint8Array(f));
      const order = {program,genesis,originPool,chainId:31337n,vault:address,targetPool,spineScope,salt};
      window.fixture = {vault, ownerRoot, terms:new Uint8Array(terms), order};
      return bytesToHex(ownerRoot);
    }, {prf, terms, threads, fields:solanaExit ? null : orderBytes.map(b => [...b])});
    return {page, owner};
  };
  if (noon) {
    assert.ok(rows.delivery && rows.salted && !rows.batch && !rfq && !solanaExit);
    return (await import("./noon-wallet.mjs")).runNoon({rpc,transact,rows,reopen,vault:to,sig,word});
  }
  if (native && rows.delivery && !rows.batch && !rfq) {
    return (await import("./p3-delivery-wallet.mjs")).runDelivery({rpc,transact,rows,reopen,vault:to,sig,word,schedule});
  }
  if (native && rows.batch) {
    return (await import("./p3-batch-wallet.mjs")).runBatch({rpc,transact,rows,reopen,vault:to,sig,word,schedule});
  }
  if (solanaExit) {
    assert.ok(!rfq && !service && !layers && !stream);
    return (await import("./solana-exit.mjs")).runExit({rpc, port, rows, reopen, tier, schedule, vault:to, sig});
  }
  if (rfq) {
    const { runQuote } = await import("./rfq-wallet.mjs");
    return runQuote({ rpc, transact, sig, word, tail, rows, reopen, tier, schedule, vault:to });
  }
  let {page, owner} = await reopen(17);
  const recipient = await reopen(23);
  assert.notEqual(recipient.owner, owner);
  // The recipient retains the invoice it issued before the sender proved.
  const invoiceSalt = await recipient.page.evaluate(() => [...crypto.getRandomValues(new Uint8Array(24))]);
  await recipient.page.context().close();
  const deposit = async (i, publish = false) =>
    send(sig(`depositEth${publish ? "AndCommit" : ""}(bytes32,bytes32,bytes24)`) + owner + word(0)
      + i.toString(16).padStart(2, "0").repeat(24) + "00".repeat(8), "0x64");
  const depositGas = await deposit(1);
  const state = index => page.evaluate(async ({address,index}) => {
    const { readEvmSnapshot } = await import("/src/evm-snapshot.ts");
    return (await readEvmSnapshot({request:window.snapshotRpc}, window.fixture.vault, address, 0n, [index,index])).state;
  }, {address:to,index});
  assert.equal(await state(0), "pending");
  const depositPublishGas = await send(sig("commitRoot()"));
  assert.equal(await state(0), "verified");
  // Real target execution against a synthetic Solana origin. No SOL is locked.
  const scope = await rpc("eth_call", {to, data:sig("poolScope()")}, "latest");
  const block = await rpc("eth_getBlockByNumber", "latest", false);
  const fill = await page.evaluate(async ({scope, expiry, destination}) => {
    const {vault} = window.fixture;
    const {hexToBytes, bytesToHex} = await import("/src/encoding.ts");
    const bytes = (n, byte) => new Uint8Array(n).fill(byte);
    const uint = (x, n) => hexToBytes(x.toString(16).padStart(n * 2, "0"), n);
    const origin = await vault.solanaPoolScope(bytes(32,1), bytes(32,2), bytes(32,3));
    const target = hexToBytes(scope, 32);
    const packed = Uint8Array.from([
      origin, target, bytes(32,0x88), bytes(32,0), uint(5_000_000_000n,16),
      bytes(32,0), uint(90n,16), new Uint8Array(destination), bytes(32,0xbb), bytes(32,0),
      uint(BigInt(expiry),8), bytes(48,0x44), await vault.solanaOrderNonce(window.fixture.order),
    ].flatMap(v => Array.from(v)));
    const f = await vault.evmTargetFill(packed, window.fixture.order, 100n, bytes(32,0x12));
    window.fixture.terms = packed; // recipient keeps only the order, no solver output
    return {data:"0x"+bytesToHex(f.data), value:"0x"+f.value.toString(16),
      expected:"0x"+bytesToHex(f.intentId)+bytesToHex(f.fillKey)+bytesToHex(f.commitment)};
  }, {scope, destination:[...Buffer.from(withdrawFill ? recipient.owner : owner,"hex")], expiry:(BigInt(block.timestamp)+3600n).toString()});
  assert.equal(fill.value, "0x64");
  assert.equal(await rpc("eth_call", {to, data:fill.data, value:fill.value}, "latest"), fill.expected);
  const fillGas = await send(fill.data, fill.value);
  assert.equal(await state(1), "pending");
  const retainedOrder = await page.evaluate(() => Array.from(window.fixture.terms));
  await page.context().close();
  const restored = await reopen(withdrawFill ? 23 : 17, retainedOrder);
  assert.equal(restored.owner, withdrawFill ? recipient.owner : owner);
  page = restored.page;
  const events = await rpc("eth_getLogs", {address:to, fromBlock:"0x0", toBlock:"latest",
    topics:[await rpc("web3_sha3", "0x"+Buffer.from(
      "SolanaIntentFilledOnTarget(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint64)"
    ).toString("hex"))]});
  assert.equal(events.length, 1);
  const [event] = events;
  const publishGas = await send(sig("commitRoot()"));
  await deposit(3); // unpublished tail must not affect either path
  const result = await page.evaluate(async ({address, event, payee, schedule, rowLab, withdrawFill, invoiceSalt}) => {
    const { readEvmSnapshot, recoverEvmTargetNote } = await import("/src/evm-snapshot.ts");
    const { bytesToHex, randomBytes } = await import("/src/encoding.ts");
    const { vault, ownerRoot } = window.fixture;
    try {
      const read = request => readEvmSnapshot({request}, vault, address, 0n, [0,1]);
      const started = performance.now();
      const s = await read(window.snapshotRpc);
      if (s.state !== "verified" || s.count !== 2n || s.total !== 3n) throw new Error("Wrong prefix");
      const recover = (position, log) => recoverEvmTargetNote(vault, window.fixture.order, window.fixture.terms, s, position, log);
      const received = await recover(1, event);
      if (bytesToHex(received.payout) !== "12".repeat(32)) throw new Error("Truncated payout");
      const recoveryMs = performance.now() - started;
      if (received.note.amount !== 100n) throw new Error("Incorrect fill amount");
      for (const [position, log] of [[0, event],
          [1, {...event, data:"0x" + "00".repeat(32) + event.data.slice(66)}],
          [1, {...event, topics:["0x"+"00".repeat(32),...event.topics.slice(1)]}],
          [1, {...event, data:event.data.slice(0,-64) + "f".repeat(64)}], [1, {...event, data:event.data.slice(0,66)
          + "0".repeat(62) + "63" + event.data.slice(130)}]]) {
        let rejected = false;
        try { await recover(position, log); } catch { rejected = true; }
        if (!rejected) throw new Error("Accepted inconsistent fill");
      }
      for (const change of ["duplicate", "missing", "changed"]) {
        let rejected = false;
        try {
          await read(async req => {
            const out = await window.snapshotRpc(req);
            if (req.method === "eth_getLogs") {
              if (change === "duplicate") out.push(out[0]);
              if (change === "missing") out.shift();
              if (change === "changed") out[0].topics[2] = "0x" + "ff".repeat(32);
            }
            return out;
          });
        } catch { rejected = true; }
        if (!rejected) throw new Error("Accepted " + change + " logs");
      }
      const note = (amount, salt) => ({amount, ownerRoot, salt:new Uint8Array(24).fill(salt)});
      const proofStart = performance.now();
      const {statement, digest, proofBytes} = await vault.proveEvm({
        poolScope: s.poolScope, root: s.root, asset: received.asset,
        ...(withdrawFill ? {
          inputs:[{index:1,path:s.paths[1],note:received.note},
            {index:0,path:s.paths[0],note:note(0n,7),dummy:true}],
          outputs:[note(0n,4),note(0n,5),note(0n,6)],
          recipient:new Uint8Array(20).fill(0x56), withdrawal:100n,
        } : {
          inputs: s.paths.map((path, index) => ({ index, path, note:index === 0 ? note(100n,1) : received.note })),
          outputs:[{...note(150n,4), salt:new Uint8Array(invoiceSalt), ownerRoot:new Uint8Array(payee)},note(45n,5),note(5n,6)],
          recipient:new Uint8Array(20), withdrawal:0n,
        }), memoHash: randomBytes(32),
      }, schedule, rowLab);
      return {candidate:bytesToHex(received.leaf), recoveryMs, proofMs:performance.now()-proofStart, statement:bytesToHex(statement), proof:bytesToHex(proofBytes), digest:"0x"+bytesToHex(digest), bytes:proofBytes.length};
    } finally { await vault.clear(); vault.dispose(); }
  }, {address:to, event, schedule, rowLab, withdrawFill, invoiceSalt, payee:Array.from(Buffer.from(recipient.owner, "hex"))});
  if (process.env.SOLANA_FILL_OUT) {
    writeFileSync(process.env.SOLANA_FILL_OUT, Buffer.concat([...orderBytes, Buffer.from(retainedOrder),
      ...[...event.topics,event.data].map(x => Buffer.from(x.slice(2),"hex"))]), {flag:"wx"});
  }
  const data = sig("spendStatementsRoot((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32))") + result.statement.slice(64);
  assert.equal(await rpc("eth_call", {to,data}, "latest"), result.digest);
  assert.ok(result.bytes <= 96200);
  await deposit(2, true); // publish both the pending tail and the new deposit
  assert.equal(await rpc("eth_call", {to,data:sig("committedLeafCount()")}, "latest"), "0x" + word(4));
  if (!native) {
    // Independently reconstruct the JSP2 transcript input inside the EVM.
    // The raw statement result cannot be used as a vault receipt.
    const front = rows.front || await deploy((rowLab ? "RowStatement" : "Jsp2Statement") + (standard ? "" : "Everyday"));
    const vk = descriptor;
    const envelope = result.statement + result.proof;
    const input = sig("jsp2Statement(bytes32,bytes32,bytes)") + vk + result.digest.slice(2)
      + word(96) + tail(envelope);
    const statement = await rpc("eth_call", {to:front, data:input}, "latest");
    // Each front pins both the outer tag and the binary slab profile.
    for (const [index, delta] of [[3, 0x51 ^ 0x45], [21_672 + 8, 1]]) {
      const altered = Buffer.from(input.slice(2), "hex");
      altered[132 + 352 + index] ^= delta;
      await assert.rejects(() => rpc("eth_call", {to:front, data:"0x" + altered.toString("hex")}, "latest"), /revert/i);
    }
    assert.equal(statement.length, 2 + 509 * 2);
    assert.equal(statement.slice(2 + 2 * 89), result.statement + "40000000" + vk + result.digest.slice(2));
    if (process.env.ROW_BROWSER_ENVELOPE && rowLab) {
      writeFileSync(process.env.ROW_BROWSER_ENVELOPE, Buffer.from(envelope,"hex"), {flag:"wx"});
    }
  }
  if (settle) {
    await page.context().close();
    if (process.env.EVM_CAPITAL_OUT) {
      capital = await (await import("./evm-capital.mjs")).capture(rpc,to,rows.verifier);
    }
    phase = "Transfer";
    const transfer = await rows.spend(to,result);
    phase = "Publish root";
    const publish = sig("commitRoot()");
    const publication = await send(publish);
    const publicationWire = {method:"commitRoot()", input:publish, bytes:4, zeros:0,
      intrinsic:21064, floor:21160, gas:publication};
    console.log(JSON.stringify({tier,transfer,publication}));
    const buyer = await reopen(23);
    assert.equal(buyer.owner,recipient.owner);
    const {exit, recovery} = await buyer.page.evaluate(async ({address,invoiceSalt,schedule,archive})=>{
      const {readEvmSnapshot} = await import("/src/evm-snapshot.ts");
      const {bytesToHex,randomBytes} = await import("/src/encoding.ts");
      const {vault,ownerRoot} = window.fixture;
      const asset=new Uint8Array(32);
      const note={ownerRoot,amount:150n,salt:new Uint8Array(invoiceSalt)};
      const cm=await vault.evmCommitment(asset,note);
      // Only the synthetic recipient's public lookup. Never export the
      // invoice salt, wallet material, or an unrestricted browser trace.
      const reads = [];
      const request = async query => {
        const result = await window.snapshotRpc(query);
        if (archive) {
          let value = result;
          if (query.method === "eth_getBlockByNumber") value = {hash:result.hash};
          if (query.method === "eth_getLogs") {
            value = result.map(({address,topics,removed}) => ({address,topics,removed}));
          }
          reads.push({...query,result:value});
        }
        return result;
      };
      const s = await readEvmSnapshot({request},vault,address,0n,{invoice:cm});
      if (s.state!=="verified") throw new Error("Expected a published payment");
      if (bytesToHex(cm)!==bytesToHex(s.commitments[0])) throw new Error("Wrong invoice");
      const empty=()=>({ownerRoot,amount:0n,salt:randomBytes(24)});
      const beginExit=performance.now();
      const {statement,digest,proofBytes}=await vault.proveEvm({
        poolScope:s.poolScope,root:s.root,asset,
        inputs:[{index:s.indices[0],path:s.paths[0],note},{index:0,path:s.paths[1],note:empty(),dummy:true}],
        outputs:[empty(),empty(),empty()],withdrawal:150n,
        recipient:new Uint8Array(20).fill(0x56),memoHash:randomBytes(32),
      },schedule,true);
      return {
        exit:{proofMs:performance.now()-beginExit,statement:bytesToHex(statement),proof:bytesToHex(proofBytes),digest:"0x"+bytesToHex(digest)},
        recovery:archive ? {address,invoice:bytesToHex(cm),reads} : null,
      };
    },{address:to,invoiceSalt,schedule,archive:!!process.env.EVM_RECOVERY_OUT});
    await buyer.page.context().close();
    const destination="0x"+"56".repeat(20);
    const balance = async a=>BigInt(await rpc("eth_getBalance",a,"latest"));
    const before=await balance(destination);
    const held=await balance(to);
    phase = "Withdrawal";
    const withdrawal=await rows.spend(to,exit);
    assert.equal(await balance(destination)-before,150n);
    assert.equal(held-await balance(to),150n);
    if (recovery) {
      writeFileSync(process.env.EVM_RECOVERY_OUT, JSON.stringify({tier,...recovery},null,2)+"\n",{flag:"wx"});
    }
    if (capital) {
      const {rows} = capital;
      assert.equal(rows.reduce((n,r)=>n+r.gas,0),transfer.gas+publication+withdrawal.gas);
      assert.equal(rows.reduce((n,r)=>n+r.verifier.added-r.verifier.cleared,0),0);
      writeFileSync(process.env.EVM_CAPITAL_OUT, JSON.stringify({tier,proofBytes:[result.bytes,exit.proof.length/2],rows},null,2)+"\n",{flag:"wx"});
    }
    console.log(JSON.stringify({tier,settled:true,conditional:service,paidWei:150,transfer,publication,publicationWire,withdrawal,
      gas:transfer.gas+publication+withdrawal.gas,proofBytes:[result.bytes,exit.proof.length/2]}));
    return;
  }
  console.log(JSON.stringify({chrome:browser.version(), tier, schedule, rowLab, withdrawFill, syntheticSolanaOrigin:true, reopened:true, independentPayee:true, depositGas, depositPublishGas,
    candidate:result.candidate, fillGas, publishGas, recoveryMs:result.recoveryMs, proofMs:result.proofMs, threads:1,
    verifiedDigest:result.digest, proofBytes:result.bytes, settled:false}));
  if (fillOnly || rowLab || withdrawFill) return;
  const runs = ["transfer","single","fee","withdraw"].map(action => [action,schedule]);
  if (standard) runs.push(["transfer","small"],["transfer","fast"]);
  for (const [action, schedule] of runs) {
    const report = await page.evaluate(async ({action,schedule,threads}) => {
      const {runProverBench} = await import("/src/prover-bench.ts");
      return runProverBench({workload:{kind:"evm",action,schedule},threads,repetitions:action==="transfer"?3:1});
    }, {action,schedule,threads:Number(process.env.DSIG_THREADS ?? 3)});
    console.log(JSON.stringify(report));
  }
}
