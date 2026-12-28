// SPDX-License-Identifier: AGPL-3.0-or-later
// Read the exact payment from the batch named by the restored wallet.
import assert from "node:assert/strict";
import { Node } from "../wallet-ext/src/node.ts";
import { address32, base58 } from "../wallet-ext/src/wire.ts";
import { money, sol } from "../src/format.ts";
import { actionFee, liveOpening, lpOrder, readGauge } from "../src/lib/venue.ts";
import { proofNetwork, waitForSettlement } from "./demo-checks.mjs";
import { waitForProof } from "./kept-settlement.mjs";
import { settledBatches, settledKey, signedAction } from "./settled-action.mjs";

const button = (root, name) => root.getByRole("button", { name, exact: true });
const account = async page => address32(await page.locator('main button[aria-label^="Copy your Solana² address:"]').first().getAttribute("title"));
const fact = (root, label) => root.locator("dt").filter({ hasText: new RegExp("^" + label + "$") }).locator("xpath=following-sibling::dd[1]");

async function press(v, desk, name, until) {
  await button(desk, name).click();
  return until(name + " receipt", async () => {
    await v.noFailure();
    const outcome = desk.locator(".outcome:is([data-is=done],[data-is=unconfirmed])").last();
    if (!await outcome.isVisible()) return;
    const text = await outcome.innerText();
    assert.equal(await outcome.getAttribute("data-is"), "done", text);
    return text;
  });
}

async function funded({ v, ask, net }) {
  const manifest = await ask("/manifest");
  proofNetwork(net, manifest, await ask("/status"));
  const balance = await v.account();
  return { balance, owner: await account(v.page), execution: manifest.execution };
}

async function restored({ t, v, ask, net, node, timeout, until }, user, title, detail, delta, venue) {
  t.diagnostic(title + " · on page · " + detail);
  await v.go("you");
  await v.page.reload();
  user.balance += delta;
  await until(title + " balance after reload", () => v.holds(user.balance));
  assert.equal(await account(v.page), user.owner);
  const row = v.page.locator(".activity > li[data-is=done]").filter({ has: v.page.getByText(title, { exact: true }) });
  await row.getByText(detail, { exact: true }).waitFor();
  await row.getByText((delta > 0n ? "+" : "") + sol(delta), { exact: true }).waitFor();
  const link = row.getByRole("link", { name: /^batch [0-9]+$/ });
  const seq = BigInt((await link.innerText()).split(" ")[1]);
  assert.equal(await link.getAttribute("href"), "#/network/batch/" + seq);
  await waitForProof(node, seq, user.execution, timeout);
  await row.locator("small").filter({ hasText: /^Settled on Solana,/ }).waitFor({ timeout });
  const hits = [];
  for await (const { head, tape } of settledBatches(ask, net, seq)) {
    if (BigInt(head.seq) !== seq) continue;
    for (const tx of tape) {
      const holder = tx.items.find(i => i.is === "leg" && i.account === user.owner);
      const market = tx.items.find(i => i.is === "leg" && i.account === venue);
      if (!holder || !market) continue;
      assert.deepEqual([holder.lamports, market.lamports, tx.items.at(-1)], [delta, -delta - actionFee, { is: "fee", lamports: actionFee }]);
      hits.push({ tx, holder, seq });
    }
  }
  assert.equal(hits.length, 1, "one settled payment by this holder at this venue");
  t.diagnostic(title + " · " + detail + " · " + delta + " lamports · proof batch " + seq + " · tx " + hits[0].tx.digest);
  return hits[0];
}

export async function walkLadder(ctx, before) {
  const { v, ask, until } = ctx, desk = v.panel("Sweep lots"), user = await funded(ctx);
  const price = BigInt(before.bins.find(b => BigInt(b.openLots) > 0n).price);
  const lot = BigInt(before.lotSize), token = money(before.asset, lot, (await ask("/state")).of?.asset);
  assert.ok(price > actionFee && user.balance >= price + actionFee, "the faucet must cover one lot and its fee");
  for (const buy of [true, false]) {
    await v.go("markets/dark-ladder/" + base58(before.address));
    await button(desk, buy ? "Buy base" : "Sell base").click();
    assert.equal(await v.page.getByRole("button", { name: /^(Post limit|Tap out|Tap out one|Exit all|Submit signed action)$/ }).count(), 0,
      "proved darkLadder offers sweeps only");
    await desk.getByLabel("Lots to sweep").fill("1");
    const act = buy ? "Buy these lots" : "Sell these lots";
    await button(desk, act).waitFor();
    assert.ok(await button(desk, act).isDisabled(), "an unquoted sweep cannot be submitted");
    await button(desk, "Quote sweep").click();
    const from = before.cursor + (buy ? 0 : 1), to = before.cursor + (buy ? 1 : 0);
    assert.equal(await fact(desk, buy ? "Maximum cost" : "Minimum payout").innerText(), sol(price));
    assert.equal(await fact(desk, "Cursor after").innerText(), String(to));
    const detail = (buy ? "Got " : "Gave ") + token + ".";
    assert.equal(await press(v, desk, act, until), "Done. " + detail);
    const d = (await ask("/markets")).darkLadder, clear = d.lastClear;
    const lots = buy ? 1n : -1n, cost = price * lots;
    assert.deepEqual([d.address, d.cursor, d.backed, clear.certValid, clear.cursorBefore, clear.cursorAfter,
      BigInt(clear.netBaseOut), BigInt(clear.netQuoteIntoVault)], [before.address, to, true, true, from, to, lots, cost]);
    assert.equal(BigInt(d.quoteLamports), BigInt(before.quoteLamports) + (buy ? price : 0n));
    const { holder, seq } = await restored(ctx, user, buy ? "Bought from the price ladder" : "Sold to the price ladder",
      detail, -cost - actionFee, before.address);
    assert.deepEqual([holder.signed, holder.asset, holder.amount, seq], [true, before.asset, lots * lot, BigInt(clear.seq)]);
    if (buy) assert.equal(await fact(v.page, "Tokens").innerText(), token);
    else assert.equal(await v.page.locator("dt").filter({ hasText: /^Tokens$/ }).count(), 0);
  }
}

export async function walkLiquidity(ctx, before) {
  const { v, ask, node, until } = ctx, { page } = v, desk = v.panel("$DREGG Liquidity & Dependency Gauges");
  const user = await funded(ctx), path = "markets/autopoietic-venue/" + base58(before.address);
  const gauge = readGauge(await new Node(node).marketQuote({ venue: "autopoietic_venue", address: before.address, opening: true }), before.address);
  const opening = liveOpening(gauge);
  // The demo faucet pays SOL only. Start an empty venue with all bins filled:
  // its quote reserve is then the sum of the prices and it needs no base tokens.
  const cursor = opening.vault.depth ? null : opening.key.prices.length;
  const { order } = lpOrder(gauge, opening, 1n, false, cursor ?? 0);
  ctx.t.diagnostic("LP deposit · opening cursor " + cursor + " · " + sol(-order.cash) + " before fee");
  assert.ok(!order.token && user.balance >= -order.cash + actionFee, "the grant must cover the LP reserves and fee");
  await v.go(path);
  await desk.getByLabel(/Shares to mint/).fill("1");
  if (cursor !== null) await desk.getByLabel(/Opening cursor/).fill(String(cursor));
  await desk.locator(".desk-line").filter({ hasText: "You deposit" }).getByText(sol(-order.cash), { exact: true }).waitFor();
  const quotes = [], writes = [];
  const observe = res => {
    const req = res.request();
    if (!res.ok() || req.method() !== "POST") return;
    if (req.url().endsWith("/markets/quote") && req.postDataJSON().venue === "venue_order") quotes.push(res);
    if (req.url().endsWith("/market") && req.postDataJSON().act === "venue_order") writes.push(res);
  };
  page.on("response", observe);
  const receipt = await press(v, desk, "Buy these shares", until);
  page.off("response", observe);
  assert.equal(writes.length, 1, "one accepted LP order");
  const signed = signedAction(writes[0]), { ok: q } = await quotes.at(-1).json();
  assert.deepEqual([signed.owner, signed.action.order.address, signed.action.order.action, signed.action.order.fee],
    [user.owner, before.address, { do: "lock", shares: 1n, open_at: cursor === null ? null : BigInt(cursor) }, actionFee]);
  assert.deepEqual([q.proofMode, q.holder, q.home, q.amount, q.lamports], ["l1_proof", user.owner, before.address, "0", String(order.cash - actionFee)]);
  assert.equal(q.rights.length, 1);
  const [right] = q.rights, epoch = BigInt(q.slot) / BigInt(gauge.epochSlots);
  assert.deepEqual([right.balance, right.change, BigInt(right.kind)], ["0", "1", (1n << 62n) + epoch]);
  const detail = "Bought 1 LP share in epoch " + epoch + ".";
  assert.equal(receipt, "Done. " + detail);
  const { tx, holder, seq } = await restored(ctx, user, "Buy these shares", detail, order.cash - actionFee, before.address);
  assert.deepEqual([tx.digest, holder.nonce, holder.amount], [q.tx, signed.nonce, 0n]);
  assert.deepEqual(tx.items.slice(0, -1).map(i => i.account), q.keys);
  // The exit form quotes any cohort, even for a non-holder. The third leg
  // of the signed rights issue is this wallet's OwingPort. Its committed
  // state has the balance followed by the last three words of the owner.
  const cell = tx.items[2].account, openingAt = await ask("/light/account/" + cell);
  assert.ok(BigInt(openingAt.seq) >= seq);
  await waitForSettlement(node, BigInt(openingAt.seq) + 1n, ctx.timeout);
  const held = await settledKey(ctx.net, cell, openingAt);
  assert.equal(held.commitment.slice(0, 64), "0100000000000000" + user.owner.slice(16));
  ctx.t.diagnostic("One settled LP share in holder cell " + cell + " at batch " + held.seq);
  const venue = (await ask("/markets")).autopoieticVenues.find(r => r.address === before.address);
  assert.ok(BigInt(venue.totalShares) > BigInt(before.totalShares));
  await v.go(path);
  await desk.locator('.cohort-table td[data-name="Epoch"]').filter({ hasText: new RegExp("^" + epoch + "$") }).waitFor();
  await button(desk, "Exit shares").click();
  await desk.getByLabel(/Issue epoch/).selectOption(String(epoch));
  await desk.getByLabel(/Shares to redeem/).fill("1");
  await desk.getByText(/^(Redeemable|Locked until epoch [\d,]+)$/).waitFor();
}
