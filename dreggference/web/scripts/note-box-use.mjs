// SPDX-License-Identifier: AGPL-3.0-or-later
// Optional second stage of note-box-e2e.mjs. The localnet has no maker or
// other notes. Do not use this single-input test on a shared network.
import assert from "node:assert/strict";
import { randomBytes } from "node:crypto";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { sol } from "../src/format.ts";
import { base58, concat, hex, unhex } from "../wallet-ext/src/wire.ts";
import { compressStep, digest50Framed, stepChain, stepWord } from "../wallet-ext/src/polytope.ts";
import { snapshotMethod } from "../wallet-ext/src/readiness.ts";
import { evidence, steps } from "../wallet-ext/src/tape.ts";
import { openDialogs } from "./demo-checks.mjs";

const sent = 750000n;
const spendKey = "79950138635919513c656faa470b91ff52be1c9fdeba1b11b9b7acd1fb142ec9";

// DRGPOOL5, depth 12. This walk has exactly one leaf before the payment
// and one full quad after it. Bind both to the signed account's last root.
export function root(leaves) {
  assert.ok(leaves.length === 1 || leaves.length === 4);
  assert.equal(new Set(leaves).size, leaves.length);
  for (const cm of leaves) assert.match(cm, /^(?!0{64})[0-9a-f]{64}$/);
  const quad = children => turboshake256(concat([Buffer.from("DRGPQN1"), ...children]), { D: 0x1f, dkLen: 32 });
  let row = leaves.map(unhex), empty = new Uint8Array(32);
  for (let i = 0; i < 12; ++i) {
    while (row.length < 4) row.push(empty);
    row = [quad(row)];
    empty = quad([empty, empty, empty, empty]);
  }
  return hex(row[0]);
}

export function checkPool(core, n, address, state, status, b, raw, seq) {
  const of = state.of;
  assert.equal(snapshotMethod(n, status, state), "proof");
  assert.ok(state.l1Proved && of?.l1Proved === true && of.proofMode === "l1_proof" &&
    of.exit?.legs === true && of.exit.key === spendKey, "This pool does not report proof support for the wallet's ordinary note spend.");
  assert.equal(of.account, address);
  assert.equal(of.recordsWhole, true);
  const { package: p, data } = evidence(raw);
  const head = core.call({ verifyBatch: { anchor: n.anchor, light: p.length } }, concat([p, data]));
  assert.equal(head.instance, n.vault);
  assert.equal(head.seq, String(seq));
  assert.equal(state.batches, String(seq + 1));
  assert.equal(head.postState, state.commitment);
  const proof = unhex(b.account.package_hex);
  assert.equal(core.call({ verifyLight: { anchor: n.anchor } }, proof).digest, head.digest);
  const account = { address, opening: b.account.escape.self, held: null };
  const pool = core.call({ verifyAccount: { anchor: n.anchor, account } }, proof);
  // Check the full public nullifier log and notes_hex independently. The
  // browser wallets separately run syncedNotes with their own private keys.
  const batch = { anchor: n.anchor, account, first: b.first_epoch, from: b.from, epoch: b.epoch, buckets: b.buckets, notes: b.notes_hex };
  assert.equal(batch.from, batch.first);
  const scope = hex(digest50Framed("solana-squared.shielded-scope/v1", [unhex(n.instance), unhex(address)]).slice(0, 32));
  core.call({ syncBuckets: { batch, holdings: [], scope } }, proof);
  assert.deepEqual(b.buckets.flat(), of.spent);
  // View::shown = growing[50], count:u16, roots, nullifier commitment[66].
  const shown = Buffer.from(b.notes_hex, "hex"), count = shown.readUInt16LE(50);
  assert.ok(count > 0 && shown.length === 52 + 32 * count + 66);
  assert.equal(shown.subarray(-98, -66).toString("hex"), root(of.leaves));
  return { head, pool, of, tape: steps(raw.data_hex, key => core.call({ accountAt: { key } })) };
}

export function checkRenewal(before, after, { spend, kept, rest }) {
  const { head, pool, of, tape } = after;
  assert.equal(head.prevState, before.head.postState);
  assert.equal(pool.under, before.pool.under);
  assert.equal(pool.lamports, before.pool.lamports);
  assert.equal(pool.tokens, before.pool.tokens);
  const nonce = BigInt(before.pool.nonce);
  assert.equal(pool.nonce, String(nonce + 1n));
  const salt = stepWord(nonce, Buffer.from("ssq-renw").readBigUInt64LE());
  const tx = hex(stepChain(compressStep(salt, stepWord()), unhex(of.account)));
  const touching = tape.filter(t => t.items.some(l => l.is === "leg" && l.account === of.account));
  assert.equal(touching.length, 1);
  const [leg, fee] = touching[0].items;
  assert.equal(touching[0].digest, tx);
  assert.equal(touching[0].salt, hex(salt));
  assert.equal(touching[0].items.length, 2);
  assert.ok(leg.is === "leg" && leg.key === pool.under && !leg.signed && leg.nonce === nonce &&
    leg.lamports === 0n && leg.amount === 0n && leg.asset === "0");
  assert.deepEqual(fee, { is: "fee", lamports: 0n });

  // Spend::to_bytes has six public words then the SLAB proof. The second
  // nullifier is padding on this one-input spend. Both are consumed once.
  assert.ok(typeof spend === "string" && spend.length > 392 && spend.slice(384, 392) === "534c4142");
  const [anchor, first, second, paid, change, pad] = spend.slice(0, 384).match(/.{64}/g);
  assert.equal(anchor, root(before.of.leaves));
  assert.notEqual(first, second);
  assert.deepEqual(of.spent, [first, second]);
  assert.deepEqual(of.leaves, [...before.of.leaves, paid, change, pad]);
  assert.equal(kept.commitment, paid);
  assert.equal(rest.commitment, change);
  assert.deepEqual(of.records, [...before.of.records, { ...kept, leafIndex: "1" }, { ...rest, leafIndex: "2" }]);
  return { tx, paid, change };
}

const press = (p, name) => p.getByRole("button", { name, exact: true }).click();
async function checkRows(page, expected) {
  const rows = page.locator("ul.notes > li");
  await rows.filter({ hasText: expected.at(-1).amount }).first().waitFor();
  assert.deepEqual(await rows.evaluateAll(items => items.map(item => ({
    cm: item.querySelector("details button.copy")?.title,
    amount: item.querySelector("strong")?.textContent,
    spent: item.hasAttribute("data-spent"),
    label: item.querySelector("span")?.textContent,
  }))), expected);
}
const row = (cm, amount, index, spent = false) => ({
  cm, amount: sol(amount), spent, label: "note " + index + (spent ? ", spent" : ""),
});

export async function useNote({ page, browser, site, url, node, n, core, notes, cm, netNote, landing, final, until, proofTimeout }) {
  assert.equal(url, site + "/node");
  assert.match(site, /^http:\/\/localhost:\d+$/);
  assert.match(n.rpc, /^http:\/\/127\.0\.0\.1:\d+$/);
  assert.equal(netNote, 2000001n);
  const ctx = await browser.newContext();
  const errors = [], posts = [];
  const observe = r => {
    if (r.method() === "POST" && r.url().startsWith(url + "/")) posts.push(r.url().slice(url.length));
  };
  page.context().on("request", observe);
  ctx.on("request", observe);
  // Public verification above needs an open instance for syncBuckets. It
  // never receives either participant's keys or supplies the spend.
  core.open(new Uint8Array(randomBytes(32)));
  try {
    await ctx.route(/^https?:/, route => ["localhost", "127.0.0.1"].includes(new URL(route.request().url()).hostname)
      ? route.continue() : route.abort());
    await ctx.addInitScript(node => localStorage.setItem("solana2/node", node), url);
    await ctx.addInitScript(openDialogs);
    const receiver = await ctx.newPage();
    receiver.on("pageerror", e => errors.push(e.message));
    const snapshot = async seq => {
      const [state, status, buckets, batch] = await Promise.all([node.state(), node.status(), node.buckets("0"), node.batch(BigInt(seq))]);
      return checkPool(core, n, notes, state, status, buckets, batch, seq);
    };
    const before = await snapshot(landing);
    assert.equal(await final(landing), before.head.digest);
    assert.deepEqual(before.of.leaves, [cm]);
    assert.deepEqual(before.of.spent, []);
    assert.equal(before.of.records.length, 1);
    assert.equal(before.of.records[0].commitment, cm);

    const link = page.getByRole("link", { name: "Open in Your notes", exact: true });
    assert.equal(await link.getAttribute("href"), "#/you/notes");
    await link.click();
    await page.waitForURL(site + "/#/you/notes");
    const selection = async (spent, seq) => {
      await page.getByText("Saved invoice · Note 0 is listed as " + (spent ? "spent" : "unspent") +
        " in your wallet at batch " + seq + ".", { exact: true }).waitFor();
      const match = page.locator("ul.notes > li").filter({ hasText: "From this invoice" });
      assert.equal(await match.locator("button.copy").getAttribute("title"), cm);
    };
    await selection(false, landing);
    await checkRows(page, [row(cm, netNote, 0)]);
    console.log("Recovered the only eligible note", { cm, landing, amount: String(netNote) });

    // The second browser needs a local key and a fresh payment address.
    // Opening a funded ledger account or another name is unnecessary.
    await receiver.goto(site + "/#/you/notes");
    await press(receiver, "Receive");
    await press(receiver, "Open a wallet to start");
    await press(receiver, "New address");
    await receiver.getByText("Address for one payer", { exact: true }).click();
    const address = await receiver.locator("details").filter({ has: receiver.getByText("Address for one payer", { exact: true }) }).locator("p.code").innerText();
    assert.match(address, /^[0-9a-f]{3168}$/);
    await receiver.getByText(/^No notes yet\./).waitFor();

    await press(page, "Pay privately");
    const form = page.getByRole("region", { name: "Manage private notes" });
    const asset = form.getByLabel("Asset and available balance");
    await asset.selectOption("0");
    assert.equal(await asset.locator("option:checked").innerText(), sol(netNote));
    await form.getByLabel(/^Amount/).fill(String(sent));
    await form.getByLabel("Recipient’s shielded address").fill(address);
    await press(form, "Review payment");
    const dialog = page.locator("dialog main");
    await dialog.getByText("Pay somebody privately", { exact: true }).waitFor();
    const effect = label => dialog.locator("dt").filter({ hasText: label }).locator("xpath=following-sibling::dd[1]").innerText();
    assert.equal(await effect(/^Pays$/), sol(sent));
    assert.equal(await effect(/^Spends$/), "a note of " + sol(netNote) + "; " + sol(netNote - sent) + " comes back to a new address of this wallet");
    assert.equal(await effect(/^Fee$/), "none");
    assert.equal(await effect(/^Shielded account$/), base58(notes));
    const id = digest50Framed("solana2-wallet/address/v1", [unhex(address)]).slice(0, 16);
    assert.equal(await effect(/^Paid to somebody else$/), "the payment address " + hex(id));
    const writes = () => posts.filter(p => ["/renew", "/consolidate", "/submit", "/names/v2/submit", "/faucet", "/exit"].includes(p));
    assert.deepEqual(writes(), []);
    const reviewed = await dialog.locator("code.digest").innerText();
    assert.match(reviewed, /^[a-f0-9]{100}$/);
    await press(dialog, "Decline");
    await form.getByText("The request was declined.", { exact: true }).waitFor();
    assert.deepEqual(writes(), []);
    await checkRows(page, [row(cm, netNote, 0)]);
    await press(form, "Review payment");
    assert.equal(await dialog.locator("code.digest").innerText(), reviewed);
    let posted;
    const observeReply = r => { if (r.url() === url + "/renew" && r.request().method() === "POST") posted = r; };
    page.on("response", observeReply);
    console.log("Reviewed payment, change, recipient and zero fee. Decline sent nothing. Same approval digest on retry.");
    await press(dialog, "Approve");
    await until("the wallet's /renew response", () => posted, proofTimeout);
    page.off("response", observeReply);
    const reply = await posted.json();
    assert.ok(posted.ok() && reply.ok, "Public /renew refused the spend. " + JSON.stringify(reply.error));
    const body = posted.request().postDataJSON();
    const seq = landing + 1;
    if (reply.ok.seq !== undefined) assert.equal(reply.ok.seq, seq);
    await until("the payment batch", async () => Number((await node.state()).batches) > seq, proofTimeout);
    await until("the certified account and network status", async () => {
      const [state, status] = await Promise.all([node.state(), node.status()]);
      return state.batches === String(seq + 1) && snapshotMethod(n, status, state) === "proof";
    });
    const after = await snapshot(seq);
    const { tx, paid, change } = checkRenewal(before, after, body);
    console.log("Checked the renewed notes under the certified header", { seq, tx, proofBytes: body.spend.length / 2 - 192 });
    await selection(true, seq);
    const senderRows = [row(cm, netNote, 0, true), row(change, netNote - sent, 2)];
    await checkRows(page, senderRows);
    await asset.selectOption("0");
    assert.equal(await asset.locator("option:checked").innerText(), sol(netNote - sent));
    await form.getByLabel(/^Amount/).fill(String(netNote));
    await form.getByLabel("Recipient’s shielded address").fill(address);
    assert.ok(await form.getByRole("button", { name: "Review payment" }).isDisabled(), "cannot spend the original amount again");
    const digest = await until("the finalized payment", async () => {
      const d = await final(seq);
      if (d) assert.equal(d, after.head.digest);
      return d;
    }, proofTimeout);
    await Promise.all([page.reload(), receiver.reload()]);
    await checkRows(page, senderRows);
    await checkRows(receiver, [row(paid, sent, 1)]);
    assert.deepEqual(writes(), ["/renew"]);
    assert.deepEqual(errors, []);
    console.log("Finalized invoice note spend and reopened both wallets", { seq, tx, digest, cm, paid, change,
      recipient: String(sent), remaining: String(netNote - sent), renewals: 1 });
  } finally {
    core.lock();
    page.context().off("request", observe);
    await ctx.close();
  }
}
