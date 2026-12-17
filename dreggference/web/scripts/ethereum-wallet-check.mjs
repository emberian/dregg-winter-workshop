// Run from web/ with Playwright, Chrome and Foundry. scripts/check-pool5-preproduction
// builds the inputs: a chain-31337 plan from cargo pool5-plan, the wallet Wasm,
// the Lean S03/ExitP modules and the gateway executable.
// node scripts/ethereum-wallet-check.mjs --fi-demo plan.json wasm-directory modules gateway
import assert from "node:assert/strict";
import { execFileSync, spawn } from "node:child_process";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync } from "node:fs";
import { createRequire } from "node:module";
import { createServer as listen } from "node:net";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { setTimeout as wait } from "node:timers/promises";
import { keccak_256 } from "@noble/hashes/sha3.js";

const { chromium } = createRequire(import.meta.url)("playwright");
assert.equal(process.argv[2],"--fi-demo","usage: ethereum-wallet-check.mjs --fi-demo plan.json wasm-directory modules gateway");
const [planFile, wasmDirectory = process.env.DREGGFI_WASM_OUT, third, gateway] = process.argv.slice(3);
assert.ok(planFile && wasmDirectory && third && gateway,"Expected local plan, Wasm directory, ExitP modules and gateway executable");
const tmp = mkdtempSync(join(tmpdir(), "ethereum-wallet-"));
const port = await new Promise((resolve, reject) => {
  const socket = listen().once("error", reject);
  socket.listen(0, "127.0.0.1", () => {
    const {port} = socket.address();
    socket.close(() => resolve(port));
  });
});
const endpoint = "http://127.0.0.1:" + port;
const anvil = spawn("anvil", ["--host", "127.0.0.1", "--port", String(port),
  "--chain-id", "31337", "--hardfork", "osaka", "--enable-tx-gas-limit", "--silent"]);
const quantity = n => "0x" + BigInt(n).toString(16);
const hex = bytes => "0x" + Buffer.from(bytes).toString("hex");
const bytes = value => Buffer.from(value.slice(2), "hex");
const digest = value => hex(keccak_256(value));
const selector = signature => digest(Buffer.from(signature)).slice(0,10);
const read = path => JSON.parse(readFileSync(path, "utf8"));

async function rpc(method, ...params) {
  const response = await fetch(endpoint, {
    method: "POST", redirect:"error", signal:AbortSignal.timeout(30_000),
    headers: {"Content-Type":"application/json"},
    body: JSON.stringify({jsonrpc:"2.0", id:1, method, params}),
  });
  const {result, error} = await response.json();
  if (error) throw new Error(method + ": " + error.message);
  return result;
}
const balance = async account => BigInt(await rpc("eth_getBalance", account, "latest"));
async function mined(hash) {
  for (let i = 0; i < 100; i++) {
    const receipt = await rpc("eth_getTransactionReceipt", hash);
    if (receipt) {
      assert.equal(receipt.status, "0x1", hash);
      assert.equal(receipt.transactionHash, hash);
      return receipt;
    }
    await wait(50);
  }
  assert.fail("Unmined transaction " + hash);
}

async function provision(file = planFile, name = "deployment") {
  for (let i = 0; i < 125; i++) {
    assert.equal(anvil.exitCode, null, "Unable to start Anvil");
    if (await rpc("eth_chainId").catch(() => null)) break;
    await wait(40);
  }
  assert.match(await rpc("web3_clientVersion"), /anvil/i);
  assert.equal(await rpc("eth_chainId"), "0x7a69");
  const {installDemo}=await import("./fi-local-demo.mjs");
  return installDemo({plan:read(file),modules:third,rpc,mined,digest,bytes,dir:join(tmp,name)});
}

// Decode the transaction independently of the wallet.
async function checkSpend(receipt, payout, recipient, change = false, scan = false, exitP = false) {
  const {to, input:data} = await rpc("eth_getTransactionByHash", receipt.transactionHash);
  assert.equal(data.slice(0,10), selector(exitP ? "exitPrivate(bytes,bytes)" : "spendDelivered(bytes,bytes,bytes)"));
  const abi = bytes(data).subarray(4);
  const word = at => Number(BigInt(hex(abi.subarray(at, at+32))));
  const field = i => {
    const start = word(32*i);
    return abi.subarray(start+32, start+32+word(start));
  };
  const [statement, memo, proof] = exitP ? [field(0),Buffer.alloc(0),field(1)] : [0,1,2].map(field);
  assert.equal(statement.length, 352);
  assert.equal(memo.length, payout && !change ? 0 : 6386);
  if (!exitP) assert.equal(proof.subarray(0,8).toString(), "DWWP3S03");
  assert.equal(BigInt(hex(statement.subarray(256,288))), payout);
  assert.equal(BigInt(hex(statement.subarray(288,320))), BigInt(recipient));
  if (memo.length) {
    for (const start of [8,2134,4260]) {
      assert.equal(memo.subarray(start,start+8).toString(),scan ? "DRGSCAN1" : "DRGDISC2");
      if (scan) assert.equal(memo.readUInt16BE(start+8),0);
    }
  }
  const memoHash = digest(memo);
  assert.equal(hex(statement.subarray(320)), memoHash);
  // Cash-out proves canonical empty preimages but publishes absent outputs.
  const published = Buffer.from(statement);
  if (payout && !change) published.fill(0, 128, 224);
  const statementHash = digest(Buffer.concat([Buffer.from("DRGPOOL5/EVM/SPEND/v1"),
    published.subarray(0,256), published.subarray(272,288), published.subarray(300)]));
  const events = receipt.logs.filter(log => log.address === to);
  assert.equal(events.length, 1);
  assert.deepEqual(events[0].topics,
    [digest(Buffer.from("Delivery(bytes32,bytes32,bytes)")), statementHash, memoHash]);
  assert.deepEqual(bytes(events[0].data).subarray(64,64+352+memo.length), Buffer.concat([published,memo]));
  return proof.length;
}

const reads = new Set(["eth_chainId", "eth_blockNumber", "eth_getBlockByNumber", "eth_getCode",
  "eth_call", "eth_getLogs", "eth_getTransactionByHash", "eth_getTransactionReceipt",
  "eth_getBalance", "eth_estimateGas", "eth_gasPrice"]);
const errors = [];
let browser, server, lease;

// Two independently permissioned EIP-1193 providers and virtual authenticators.
// The adapter never receives a private key, vault instance or proof witness.
async function device(origin, deployment, owner) {
  const {vault, verifier} = deployment;
  const page = await browser.newPage({viewport:{width:390,height:844}});
  const cdp = await page.context().newCDPSession(page);
  await cdp.send("WebAuthn.enable");
  const {authenticatorId} = await cdp.send("WebAuthn.addVirtualAuthenticator", {options:{
    protocol:"ctap2", transport:"internal", hasResidentKey:true, hasUserVerification:true,
    isUserVerified:true, hasPrf:true,
  }});
  // Count Chrome's device events, including after navigation. Never copy
  // credential material to the next document or into the provider.
  let creations = 0, assertions = 0;
  cdp.on("WebAuthn.credentialAdded", ({authenticatorId:id}) => { if (id === authenticatorId) creations++; });
  cdp.on("WebAuthn.credentialAsserted", ({authenticatorId:id}) => { if (id === authenticatorId) assertions++; });
  const wallet = {account:owner, authorized:false, sends:[], hashes:[], history:[]};
  page.on("pageerror", error => errors.push(error.message));
  await page.route("**/*", route => {
    const request = route.request();
    const url = new URL(request.url());
    if (url.origin !== origin || request.method() !== "GET") return route.abort();
    return route.continue();
  });
  await page.exposeFunction("anvilRequest", async ({method, params = []}) => {
    if (method === "eth_requestAccounts") wallet.authorized = true;
    if (method === "eth_accounts" || method === "eth_requestAccounts")
      return wallet.authorized ? [wallet.account] : [];
    if (method === "wallet_switchEthereumChain") {
      assert.deepEqual(params, [{chainId:"0x7a69"}]);
      return rpc("anvil_setChainId", 31337);
    }
    if (method === "eth_sendTransaction") {
      const [tx] = params;
      wallet.sends.push(tx);
      assert.ok(wallet.authorized);
      assert.equal(wallet.account, owner);
      assert.equal(tx.from, owner);
      assert.equal(tx.chainId, "0x7a69");
      if (wallet.lease) {
        assert.equal(tx.to,wallet.lease.escrow);
        assert.equal(BigInt(tx.value),wallet.lease.value);
        delete wallet.lease;
      } else {
        assert.ok(tx.to === vault || tx.to === verifier);
        assert.ok(BigInt(tx.value) <= (tx.to === vault ? 10n ** 15n : 0n));
      }
      assert.equal(await rpc("eth_chainId"), "0x7a69");
      const hash = await rpc(method, tx);
      wallet.hashes.push(hash);
      if (wallet.loseReply) {
        wallet.loseReply = false;
        throw new Error("Provider lost its reply after broadcast");
      }
      return hash;
    }
    if (method === "eth_getLogs" || method === "eth_getTransactionByHash") wallet.history.push(method);
    assert.ok(reads.has(method), "Unexpected wallet request " + method);
    return rpc(method, ...params);
  });
  await page.addInitScript(() => {
    // Keep the copy check entirely inside this test page.
    Object.defineProperty(navigator, "clipboard", {value:{writeText:async text => { window.copiedCode = text; }}});
    const events = new EventTarget();
    window.ethereum = {
      request: args => window.anvilRequest(args), on: events.addEventListener.bind(events),
      removeListener: events.removeEventListener.bind(events),
      emit: name => events.dispatchEvent(new Event(name)),
    };
  });
  const cold = async () => {
    // Destroy the page, its workers and all site storage. Chrome keeps the
    // resident credential associated with the virtual device on this tab.
    await page.goto("about:blank");
    await cdp.send("Storage.clearDataForOrigin", {origin, storageTypes:"all"});
  };
  async function expect(selector, timeout = 30_000) {
    await page.waitForSelector(selector + ", #eth-error:not(:empty):visible", {timeout});
    if (await page.isVisible("#eth-error:not(:empty)")) throw new Error(await page.innerText("#eth-error"));
  }
  const ready = () => expect("#eth-deposit:enabled");
  const checkBalance = async expected => {
    await ready();
    assert.equal(await page.innerText("#eth-balance"), expected + " ETH");
  };
  let descriptor;
  async function unlock() {
    const before = assertions;
    await page.click(descriptor ? "#eth-unlock" : "#eth-create");
    await expect("#eth-scan-code");
    assert.equal(creations, 1, "Expected a single resident passkey per device");
    assert.equal(assertions, before+1, "Expected a fresh passkey assertion");
  }
  async function open(expected) {
    await page.goto(origin + "/#sepolia");
    await expect("#eth-create:enabled");
    if (!wallet.authorized) await page.click("#eth-connect");
    await unlock();
    await checkBalance(expected);
    const address = await page.inputValue("#eth-descriptor");
    assert.match(address, /^dreggfi5:[A-Za-z0-9_-]{2304}$/);
    if (descriptor) assert.equal(address, descriptor);
    else descriptor = address;
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
    return descriptor;
  }
  async function review(action, amount, recipient, {first, second, change, autoPair, preferPair, exitP = false, extra = []} = {}) {
    await page.click("#eth-" + action);
    const select = async (id, value) => {
      const option = page.locator(id + " option").filter({hasText:value + " ETH"});
      await page.selectOption(id, await option.getAttribute("value"));
    };
    if (action === "send") assert.equal(await page.inputValue("#eth-note"), "-1");
    if (preferPair) await page.selectOption("#eth-note","-2");
    if (action === "withdraw") assert.notEqual(await page.inputValue("#eth-note"), "-1");
    if (first || action === "withdraw") await select("#eth-note", first ?? amount);
    if (second) {
      assert.equal(await page.inputValue("#eth-note-extra"), "-1");
      const main = await page.inputValue("#eth-note");
      assert.equal(await page.locator('#eth-note-extra option[value="'+main+'"]').count(), 0);
      await select("#eth-note-extra", second);
    }
    if (amount && (action !== "withdraw" || first)) await page.fill("#eth-amount", amount);
    if (recipient) await page.fill("#eth-recipient", recipient);
    for (const [i,[code,value]] of extra.entries()) {
      await page.click("#eth-add-recipient");
      await page.fill("#eth-recipient-"+(i+2),code);
      await page.fill("#eth-amount-"+(i+2),value);
    }
    if (action === "withdraw" && change && change !== "0")
      assert.equal(await page.inputValue("#eth-change-mode"), "scan");
    if (exitP) await page.check("#eth-exitp");
    if (action !== "publish") await page.click("#eth-review");
    await expect("#eth-confirm:enabled");
    if (exitP) assert.equal(await page.innerText("#eth-reviewed-proof"), "ExitP");
    const summary = await page.locator(".eth-edit dl").innerText();
    assert.ok(summary.includes(owner));
    assert.ok(summary.includes(action === "withdraw" || action === "send" ? verifier : vault));
    if (amount) assert.ok(summary.includes(amount + " ETH"));
    if (recipient) assert.equal(await page.innerText("#eth-delivery-mode"),
      recipient.startsWith("dreggfi5-scan:") ? "Local scan without routing hints" : "Standard routing hints");
    if (extra.length) {
      assert.equal(await page.locator(".eth-review-recipient").count(),1+extra.length);
      for (const [i,value] of [amount,...extra.map(([,v])=>v)].entries())
        assert.ok((await page.locator(".eth-review-recipient").nth(i).innerText()).includes(value+" ETH"));
    }
    if (recipient || (change && change !== "0")) assert.match(await page.innerText("#eth-publication"),
      deployment.atomicPublication ? /This transaction/ : /second transaction/);
    if (second || autoPair || preferPair) assert.match(summary, /Leaf [0-9]+ and leaf [0-9]+/);
    if (change != null) assert.equal(await page.innerText("#eth-reviewed-change"), change + " ETH");
    if (action === "withdraw" && change && change !== "0")
      assert.equal(await page.innerText("#eth-delivery-mode"), "Local scan without routing hints");
    assert.ok(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth));
  }
  async function confirm({pending = false, loseReply = false} = {}) {
    const start = performance.now();
    const count = wallet.sends.length;
    wallet.loseReply = loseReply;
    if (pending) await rpc("evm_setAutomine", false);
    await page.click("#eth-confirm");
    if (pending) {
      await expect("#eth-tx");
      assert.equal(await rpc("eth_getTransactionReceipt", wallet.hashes[count]), null);
      await page.reload();
      await expect("#eth-unlock:enabled");
      await unlock();
      await expect("#eth-deposit:disabled");
      await expect("#eth-refresh:enabled");
      assert.equal(await page.isDisabled("#eth-deposit"), true);
      await rpc("evm_mine");
      await rpc("evm_setAutomine", true);
      await page.click("#eth-refresh");
    } else if (loseReply) {
      await page.locator("#eth-error").filter({hasText:/No confirmed reply/i}).waitFor({timeout:180_000});
      await page.reload();
      await expect("#eth-unlock:enabled");
      await unlock();
    }
    await expect("#eth-result:has-text('included')", 180_000);
    await ready();
    assert.equal(wallet.sends.length, count + 1);
    assert.equal(wallet.hashes.length, count + 1);
    assert.equal(await page.innerText("#eth-tx"), wallet.hashes[count]);
    const r = await mined(wallet.hashes[count]);
    assert.equal(r.from, owner);
    assert.equal(r.to, wallet.sends[count].to);
    if (deployment.atomicPublication && r.to === verifier) {
      const eventCount = signature => r.logs.filter(l => l.address === vault &&
        l.topics[0] === digest(Buffer.from(signature))).length;
      const n = eventCount("NoteInserted(uint32,bytes32)");
      assert.ok(n === 0 || n === 3);
      assert.equal(eventCount("RootCommitted(uint64,bytes32,uint64)"), n ? 1 : 0);
      assert.equal(await page.isVisible("#eth-publish"),false);
    }
    console.log(await page.innerText("#eth-result"), Number(r.gasUsed), "gas,",
      Math.round(performance.now()-start), "ms since confirmation");
    return r;
  }
  return {page, wallet, cold, open, review, confirm, checkBalance};
}

async function demoWallet(origin, manifest, alice, bob) {
  const unit=10n**14n;
  async function reserve(units) {
    const data=selector("vaultLiability(bytes32)")+"00".repeat(32);
    assert.equal(BigInt(await rpc("eth_call",{to:manifest.vault,data},"latest")),units*unit);
    assert.equal(await balance(manifest.vault),units*unit);
  }
  await reserve(0n);
  const destination=await bob.open("0");
  const scanCode=await bob.page.inputValue("#eth-scan-code");
  assert.match(scanCode,/^dreggfi5-scan:/);
  await bob.cold();
  assert.notEqual(await alice.open("0"),destination);
  await alice.review("deposit","0.001");
  const deposit=await alice.confirm();
  await reserve(10n);
  await alice.checkBalance("0.001");
  await alice.review("send","0.0006",scanCode);
  const sent=await alice.confirm();
  const packet=await checkSpend(sent,0n,0n,false,true);
  await alice.checkBalance("0.0004");
  await alice.cold();
  console.log("Sender offline. Reopening recipient with only the resident passkey and chain history.");
  await bob.open("0.0006");
  assert.ok(bob.wallet.history.includes("eth_getLogs"));
  await bob.review("withdraw","0.0006",undefined,{exitP:true});
  const payer=bob.wallet.account, amount=6n*unit;
  const before=await balance(payer);
  const receipt=await bob.confirm();
  assert.equal(receipt.to,manifest.verifier);
  assert.equal(await balance(payer)-before+BigInt(receipt.gasUsed)*BigInt(receipt.effectiveGasPrice),amount);
  const exitBody=await checkSpend(receipt,amount,payer,false,false,true);
  await reserve(4n);
  await bob.checkBalance("0");
  await bob.cold();
  await bob.open("0");
  await alice.open("0.0004");
  console.log(JSON.stringify({depositGas:Number(deposit.gasUsed),transferGas:Number(sent.gasUsed),
    exitGas:Number(receipt.gasUsed),packet,exitBody,payoutWei:String(amount),remainingWei:String(4n*unit)}));
  if (lease) {
    const {fundLocalLease}=await import("./fi-local-lease.mjs");
    await bob.page.click("#eth-compute");
    await bob.page.waitForSelector("#eth-compute-wallet");
    assert.ok(await bob.page.isVisible(".cp-terms"));
    console.log("Wallet → Compute. Funding the separate public lease from the recipient account.");
    const order=await fundLocalLease({rpc,mined,receipt,before,payer,amount,bob,pins:lease.pins});
    console.log(JSON.stringify(order));
    const feed=JSON.parse(execFileSync(join(gateway,"..","eth-activity"),[
      "--local-anvil",String(port),join(tmp,"deployment","ethereum-deployment.json"),join(tmp,"inference-deployment.json")],
      {encoding:"utf8",timeout:30000}));
    assert.equal(feed.chain_id,31337);
    assert.equal(feed.partial,false);
    const rows=feed.transactions.reverse();
    assert.deepEqual(rows.map(r=>r.name),["Deposit","Transfer","Withdraw","Open lease","Refund"]);
    assert.deepEqual(rows.map(r=>r.hash),[deposit.transactionHash,sent.transactionHash,receipt.transactionHash,order.tx,order.refundTx]);
    assert.equal(rows[2].paid_wei,String(amount));
    assert.equal(rows[3].value,order.deposit);
    assert.equal(rows[4].paid_wei,order.deposit);
    assert.equal(rows[4].channel,order.channel);
    console.log("Rust activity reader matched all five receipts:",rows.map(r=>r.name).join(" → "));
    console.log("Receipt gas",JSON.stringify(Object.fromEntries(rows.map(r=>[r.name,r.gas]))));
    await bob.page.click("#eth-compute-wallet");
    await bob.checkBalance("0");
  }
}

const manifestBytes = () => readFileSync(join(tmp, "deployment", "ethereum-deployment.json"));
try {
  const {manifest, alice, bob} = await provision();
  const pin = createHash("sha256").update(manifestBytes()).digest("hex");
  const {serveDemo}=await import("./fi-local-demo.mjs");
  const {installLease}=await import("./fi-local-lease.mjs");
  lease=await installLease({rpc,mined});
  server=await serveDemo({gateway,tmp,wasmDirectory,pin,lease});
  const origin=server.origin;
  browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome",
    args:["--host-resolver-rules=MAP localhost 127.0.0.1, MAP * ~NOTFOUND", "--no-proxy-server"]});
  await demoWallet(origin, manifest, await device(origin, manifest, alice), await device(origin, manifest, bob));
  assert.deepEqual(errors, []);
} finally {
  anvil.kill();
  await browser?.close();
  await server?.close();
  rmSync(tmp, {recursive:true, force:true});
}
