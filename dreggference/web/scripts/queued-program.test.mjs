// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { Core } from "../wallet-ext/src/core.ts";
import { CleanVault } from "../wallet-ext/src/custody.ts";
import { digest50Framed } from "../wallet-ext/src/polytope.ts";
import { Node } from "../wallet-ext/src/node.ts";
import { instruction, position, preflight, queuedCalls, submit } from "../wallet-ext/src/program_queue.ts";
import { base58, hex } from "../wallet-ext/src/wire.ts";

const key = n => Buffer.alloc(32, n).toString("hex");
const deployed = { address_hex: key(71), name_hex: key(72), version: 0, lacks: [], bytes: 400, lamports: "0" };
const opened = { under: hex(digest50Framed("solana-squared.vk.deployed-program/v1", []).slice(0, 32)),
  commitment: deployed.name_hex + "00".repeat(18) };
const network = { proved: true, l1Proofs: { room: "custody-span" }, solana: "21".repeat(50), sequencer: "http://127.0.0.1:18902",
  rpc: "http://127.0.0.1:18900", programs: [key(49)], bridge: key(69), vault: key(70) };
const view = { runs: true, queuedCalls: true, calls: false, programs: [deployed], lifetime_hex: network.solana.slice(0, 48) };
const input = { assign: false, accounts: key(31) + ":w\npayer:s", data: "09", lamports: "5000000" };
const make = (patch = {}, payer = key(32)) => instruction(network, view, deployed, payer, { ...input, ...patch });
const assign = { assign: true, lamports: "5005000" };
const after = (payer, assigning) => ({ units: 150, fee: 5000, accounts: assigning
  ? [{ address: payer, owner: deployed.address_hex, lamports: 5000000, data_hex: "" }]
  : [{ address: payer, owner: key(0), lamports: 4995000, data_hex: "" },
     { address: key(31), owner: deployed.address_hex, lamports: 5000000, data_hex: "09" + "00".repeat(15) }] });

test("direct calls, absent capability, other network and mismatched lifetime never open the queue", () => {
  assert.equal(queuedCalls(network, view), true);
  for (const patch of [{ calls: true, queuedCalls: undefined }, { queuedCalls: false }, { queuedCalls: 1 }, { runs: false }, { lifetime_hex: key(1) }])
    assert.equal(queuedCalls(network, { ...view, ...patch }), false);
  for (const patch of [{ rpc: "https://rpc.example" }, { sequencer: "https://localhost.example" }, { proved: false }, { l1Proofs: { room: "custody" } }])
    assert.equal(queuedCalls({ ...network, ...patch }, view), false);
  for (const lamports of ["0", "-1", "1.25", "10e3", "9007199254740993"]) assert.throws(() => make({ lamports }));
  assert.throws(() => make({ accounts: key(31) + ":s" }));
  assert.throws(() => make({ accounts: "payer\n".repeat(128) }));
  assert.throws(() => make({ data: "11".repeat(3584) }));
});

test("the two messages match deploy_call_live including payer, permissions and account order", () => {
  const a = make(assign, key(31)), b = make();
  assert.equal(a.amount, 5005000n);
  assert.equal(a.message.slice(0, -16 - 82), "01000102" + key(31) + key(0) + view.lifetime_hex);
  assert.ok(a.message.endsWith("010101002401000000" + deployed.address_hex));
  assert.equal(b.amount, 5000000n);
  assert.equal(b.message.slice(0, -16 - 14), "01000103" + key(32) + key(31) + deployed.address_hex + view.lifetime_hex);
  assert.ok(b.message.endsWith("01020201000109"));
  assert.deepEqual(b.accounts, [{ address: key(31), signer: false, writable: true }, { address: key(32), signer: true, writable: true }]);
  assert.ok(make({ accounts: key(31) + "\n" + key(31) + ":w" }).accounts.every(a => a.writable));
});

test("preflight sends the exact bytes and numeric lamports, and a preview never authorizes a changed entry", async t => {
  const i = make(), requests = [];
  let seq = "3", result = after(i.payer, false), sends = 0;
  t.mock.method(globalThis, "fetch", async (url, { body }) => {
    if (url === network.sequencer + "/solana/programs") return Response.json({ ok: view });
    assert.equal(url, network.sequencer + "/messages/check");
    requests.push(JSON.parse(body));
    return Response.json({ ok: result });
  });
  const c = { node: new Node(network.sequencer), network, deployed, ledger: { accountAt: async address => address === deployed.address_hex ? opened : {} }, vault: {
    programEntry: async () => ({ fee: 5n, rent: 123n, inboxSeq: seq, inbox: key(4), balance: 9999999n }),
    postProgram: async post => { sends++; assert.equal(post.message, i.message); assert.equal(post.amount, i.amount); },
  } };
  await assert.rejects(preflight(c, make(assign)), /fresh wallet/);
  await assert.rejects(preflight({ ...c, ledger: { accountAt: async () => ({ ...opened, commitment: key(9) }) } }, i), /verify/);
  const q = await preflight(c, i);
  assert.deepEqual(requests, [{ message_hex: i.message, lamports: 5000000 }]);
  assert.equal(q.total, 5005128n);
  const send = () => submit(c, i, q, () => {}, () => {});
  for (const changed of [{ message: i.message.slice(0, -2) + "0a" }, { payer: key(5) }, { amount: i.amount + 1n }, { program: key(99) }])
    await assert.rejects(submit(c, { ...i, ...changed }, q, () => {}, () => {}), /instruction changed/);
  seq = "4"; await assert.rejects(send(), /changed/); seq = "3";
  result.units++; await assert.rejects(send(), /changed/); result.units--;
  result.accounts[0].address = key(9); await assert.rejects(send(), /inconsistent/);
  result = after(i.payer, false);
  await assert.rejects(submit(c, i, q, () => { throw Error("signed out"); }, () => {}), /signed out/);
  assert.equal(sends, 0);
  await send();
  assert.equal(sends, 1);
  assert.ok(requests.every(r => r.message_hex === i.message));
});

test("a node cannot declare settlement ahead of the pinned vault", () => {
  const head = { consumedSeq: "1", frozen: false }, node = { entry: 1, status: "in a batch", taken_through: 2 };
  assert.equal(position(1n, head), "waiting");
  assert.equal(position(1n, head, node), "in a batch");
  assert.equal(position(1n, head, { ...node, entry: 0 }), "waiting");
  assert.equal(position(1n, head, { ...node, status: "settled" }), "waiting");
  assert.equal(position(1n, { ...head, frozen: true }), "frozen");
  assert.equal(position(1n, { ...head, consumedSeq: "2" }), "settled");
});

// With the release module, verify the local wallet ABI, signature and whole
// kind-1 payload. Only the loopback RPC is simulated.
if (process.env.WALLET_WASM) test("the vault receives only the exact signed transaction", async t => {
  const { Wallet } = await import("../wallet-ext/src/wallet.ts");
  const { createWallet, approved } = await import("../wallet-ext/src/provider.ts");
  const { backupOf } = await import("../wallet-ext/src/vault.ts");
  const net = { ...network, name: "Test", instance: key(2), chain: "12".repeat(50), anchor: "01".repeat(156),
    oneTime: true, notes: false, tickets: null, sealers: null };
  const raw = Buffer.alloc(424);
  raw.write("SSQVAULT"); raw.fill(1, 8, 40); raw.fill(2, 40, 72); raw[383] = 128;
  for (let bump = 255; bump >= 0; bump--) {
    const h = sha256(Buffer.concat([raw.subarray(0, 72), Buffer.of(bump), Buffer.alloc(32, 69), Buffer.from("ProgramDerivedAddress")]));
    if (!ed25519.utils.isValidPublicKey(h)) { net.vault = hex(h); raw[408] = bump; break; }
  }
  const wasm = await readFile(process.env.WALLET_WASM);
  let i, payer, assigned, sent = 0;
  t.mock.method(globalThis, "fetch", async (url, { body }) => {
    if (url.endsWith("/relays")) return Response.json({ ok: { relays: 0 } });
    assert.equal(url, net.rpc);
    const { method, params } = JSON.parse(body);
    if (method === "sendTransaction") {
      sent++;
      const tx = Buffer.from(params[0], "base64"), amount = Buffer.alloc(8);
      amount.writeBigUInt64LE(i.amount);
      const payload = "02" + key(0) + hex(amount) + payer + payer + "0100000000000000" + i.message;
      assert.equal(hex(tx.subarray(69, 101)), payer);
      assert.ok(hex(tx).endsWith(payload));
      raw.writeBigUInt64LE(BigInt(sent), 312);
      assert.ok(ed25519.verify(tx.subarray(1, 65), tx.subarray(65), Buffer.from(payer, "hex")));
      return Response.json({ result: base58(hex(tx.subarray(1, 65))) });
    }
    const values = { getGenesisHash: "local", getBalance: { value: 100000000 }, getMinimumBalanceForRentExemption: 12345,
      getAccountInfo: { value: { owner: base58(net.bridge), lamports: 1, data: [raw.toString("base64"), "base64"] } },
      getLatestBlockhash: { value: { blockhash: base58(key(9)) } }, getSignatureStatuses: { value: [{ confirmationStatus: "finalized", err: null }] } };
    assert.ok(method in values, method);
    return Response.json({ result: values[method] });
  });
  // Separate keyless page and signing cores. All wallet state is ephemeral.
  for (const assigning of [true, false]) {
    const memory = new Map([["network", net]]);
    const store = { get: async k => memory.get(k), set: async (k, v) => memory.set(k, v) };
    let approvals = 0, tamper = "message";
    const ask = async (kind, { review }) => {
      if (kind === "permission") return true;
      assert.equal(kind, "intent");
      assert.equal(review.refused, null);
      assert.ok(review.effects.some(e => e.label === (assigning ? "System Assign" : "Calls a program")));
      approvals++;
      return review.shown;
    };
    const signer = new Wallet(await Core.load(wasm), store, ask, assert.fail, () => {}, true);
    const random = () => crypto.getRandomValues(new Uint8Array(32));
    await signer.create(await backupOf(random()), hex(random()));
    const provider = createWallet({ request: r => signer.serve(net.sequencer, r) });
    await provider.features["standard:connect"].connect();
    const wallet = { account: signer.account, core: await Core.load(wasm), network: () => signer.network(), approve: async request => {
      const answer = await approved(provider, request), wire = answer.signedTransaction;
      if (tamper === "message") answer.signedTransaction = wire.slice(0, -2) + "ff";
      if (tamper === "signature") answer.signedTransaction = wire.slice(0, 2) + "00".repeat(64) + wire.slice(130);
      return answer;
    } };
    payer = wallet.account.publicKey;
    if (assigning) assigned = payer;
    else assert.notEqual(payer, assigned);
    i = make(assigning ? assign : { accounts: assigned + ":w\npayer:s" }, payer);
    const vault = new CleanVault(wallet, net);
    const q = await vault.programEntry(payer, i.message.length / 2);
    assert.equal(q.inboxSeq, String(sent));
    const send = () => vault.postProgram({ ...i, inbox: q.inbox }, () => {}, () => {});
    await assert.rejects(send(), /changed/);
    tamper = "signature";
    await assert.rejects(send(), /did not sign/);
    assert.equal(sent, assigning ? 0 : 1);
    tamper = ""; await send();
    assert.equal(sent, assigning ? 1 : 2);
    assert.equal(approvals, 3);
    // A stale reviewed position cannot be reused, even with the same payer.
    await assert.rejects(send(), /queue or payer changed/);
    raw[383] = 0;
    await assert.rejects(vault.programEntry(payer, 200), /closed/);
    raw[383] = 128;
    memory.set("network", { ...net, l1Proofs: { room: "custody" } });
    await assert.rejects(signer.serve(net.sequencer, { method: "sign", account: wallet.account.address,
      chain: "solana:localnet", request: { custody: { operation: { postProgram: {} } } } }), /local custody span/);
    assert.equal(approvals, 3);
    signer.lock();
    memory.clear();
  }
});

// Mount the existing route on loopback. Mock only the node and the wallet
// boundary, so neither a public network nor a stored key is involved.
if (process.env.PLAYWRIGHT) test("browser reviews Assign and a separate call before signing, then follows the entry", async t => {
  const { chromium } = await import(process.env.PLAYWRIGHT);
  const { build } = await import("vite"), solid = (await import("vite-plugin-solid")).default;
  const entry = process.cwd() + "/queued-program-test.tsx";
  const { output } = await build({
    configFile: false, logLevel: "error",
    plugins: [{ name: "program-queue-test", enforce: "pre",
      resolveId(id) { if (id === entry) return id; },
      load(id) {
        if (id !== entry) return;
        return `
          import { render } from "solid-js/web";
          import { SolanaPrograms } from "./src/views/solana_programs";
          import "./src/style.css";
          const { network, deployed, view, payer, result } = window.fixture;
          const me = { publicKey: payer }, checks = window.checks = [], posts = window.posts = [];
          const vault = {
            programEntry: async () => ({ inboxSeq: "1", inbox: "${key(42)}", fee: 0n, rent: 12345n, balance: 9999999n }),
            postProgram: async (post, current, sending) => {
              current(); posts.push(post.message); sending("local-signature");
              if (window.fixture.mode === "reject") throw Error("Solana: rejected by local vault");
              if (window.fixture.mode === "lost") throw Error("lost reply");
            },
            head: async () => ({ frozen: false, consumedSeq: window.settled ? "2" : "1" }),
          };
          const ledger = { wallet: { account: me }, accountAt: async k => k === deployed.address_hex ? window.fixture.opened : null, custody: async () => vault };
          const session = { me: () => me, ledger: () => ledger, hasExtension: () => false };
          const node = { url: network.sequencer, programs: async () => view, program: async () => deployed,
            checkMessage: async (message, amount) => { checks.push([message, String(amount)]); return result; },
            messageStatus: async entry => ({ entry: Number(entry), status: "in a batch", taken_through: 2 }) };
          const chain = { node: () => node, network: () => network, url: () => node.url, state: () => ({batches:"2"}),
            status: () => ({ vault: { frozen: false } }) };
          render(() => <main><SolanaPrograms chain={chain} session={session} at={deployed.address_hex} /></main>, document.body);
        `;
      },
    }, solid({ hot: false })],
    build: { write: false, target: "es2022", minify: false, cssCodeSplit: false,
      rollupOptions: { input: entry, output: { format: "iife", inlineDynamicImports: true } } },
  });
  const browser = await chromium.launch({ executablePath: process.env.CHROMIUM, args: ["--disable-gpu"] });
  t.after(() => browser.close());
  for (const mode of ["disabled", "assign", "call", "reject", "lost"]) {
    const page = await browser.newPage({ viewport: { width: 390, height: 850 } });
    const errors = [];
    page.on("pageerror", e => { errors.push(e.message); t.diagnostic(mode + " " + e.stack); });
    page.setDefaultTimeout(12000);
    await page.route("**/*", r => r.request().isNavigationRequest() ? r.fulfill({ contentType: "text/html", body: "<!doctype html><body></body>" }) : r.abort());
    await page.goto("http://127.0.0.1:18902/");
    const assigning = mode === "assign", payer = key(assigning ? 31 : 32);
    if (mode === "lost") {
      await page.route(network.sequencer + "/relays", r => r.fulfill({ json: { ok: { relays: 0 } } }));
      await page.route(network.rpc + "/", r => {
        const { method, params } = r.request().postDataJSON();
        assert.equal(method, "getSignatureStatuses");
        assert.deepEqual(params[0], ["local-signature"]);
        return r.fulfill({ json: { result: { value: [{ err: null, confirmationStatus: "finalized" }] } } });
      });
    }
    await page.evaluate(f => { window.fixture = f; },
      { network, deployed, opened, view: { ...view, queuedCalls: mode !== "disabled" }, payer, result: after(payer, assigning), mode });
    await page.addStyleTag({ content: output.find(o => o.fileName.endsWith(".css")).source });
    await page.addScriptTag({ content: output.find(o => o.type === "chunk").code });
    const panel = page.getByRole("region", { name: "Call it" });
    await panel.waitFor().catch(async e => { t.diagnostic(mode + " " + await page.locator("body").innerText()); throw e; });
    if (mode === "disabled") {
      assert.equal(await panel.getByRole("button").count(), 0);
      assert.match(await panel.innerText(), /does not take calls/);
      await page.close(); continue;
    }
    if (assigning) await panel.getByRole("checkbox").check();
    else {
      await panel.getByLabel("Accounts").fill(input.accounts);
      await panel.getByLabel("Data").fill(input.data);
    }
    const amount = panel.getByLabel("Send with instruction");
    await amount.fill(assigning ? assign.lamports : input.lamports);
    const check = panel.getByRole("button", { name: "Check instruction" });
    const sign = panel.getByRole("button", { name: "Sign and enqueue" });
    await check.click(); await sign.waitFor();
    assert.equal(await page.evaluate(() => window.posts.length), 0);
    assert.ok((await panel.innerText()).includes(base58(payer)));
    assert.ok((await panel.innerText()).includes(base58(deployed.address_hex)));
    assert.equal(await page.evaluate(() => document.documentElement.scrollWidth <= innerWidth), true);
    await amount.fill("1000000");
    assert.equal(await sign.count(), 0);
    await amount.fill(assigning ? assign.lamports : input.lamports);
    await check.click(); await sign.click();
    if (mode === "reject") await panel.getByRole("alert").filter({ hasText: /Rejected/ }).waitFor();
    else {
      await panel.getByText(/Pending settlement/).waitFor();
      await page.evaluate(() => { window.settled = true; });
      await panel.getByText(/Entry settled/).waitFor();
    }
    const { checks, posts } = await page.evaluate(() => ({ checks: window.checks, posts: window.posts }));
    assert.deepEqual(posts, [checks[1][0]]);
    assert.deepEqual(checks[1], checks[2]);
    assert.equal(checks[2][1], assigning ? assign.lamports : input.lamports);
    assert.deepEqual(errors, []);
    await page.close();
  }
});
