// SPDX-License-Identifier: AGPL-3.0-or-later
// Only the L1 funding step is outside the page. The visitor's payments,
// deposit instructions and private note come from the wallet itself.
import assert from "node:assert/strict";
import { setTimeout as sleep } from "node:timers/promises";

const sol = n => (n / 1_000_000_000n + "." + String(n % 1_000_000_000n).padStart(9, "0")).replace(/\.?0+$/, "") + " SOL";

export async function liveClicks({ page, url, fund, step, snap }) {
  const button = (at, name) => at.getByRole("button", { name, exact: true });
  const region = name => page.getByRole("region", { name, exact: true });
  const go = name => page.getByRole("navigation", { name: "You", exact: true }).getByRole("link", { name, exact: true }).click();
  // A background balance read can time out and retry independently of the
  // action. Only abort on the outcome of the action we are waiting for.
  const until = async (what, read, scope = page.locator("main")) => {
    const failure = scope.locator(".outcome:is([data-is=failed],[data-is=unconfirmed]):not(:empty):visible").first();
    for (const end = Date.now() + 180_000; Date.now() < end; await sleep(200)) {
      if (await failure.isVisible()) throw new Error(what + ": " + await failure.innerText());
      const found = await read();
      if (found) return found;
    }
    throw new Error("The page did not show " + what + " in 180 s");
  };
  const is = (el, expected, scope) => until(expected, async () => (await el.allInnerTexts()).includes(expected), scope);

  await page.goto(url + "/#/you");
  let paid;
  const faucet = r => {
    if (r.request().method() === "POST" && new URL(r.url()).pathname.endsWith("/faucet")) paid = r;
  };
  page.on("response", faucet);
  await button(page, "Open an account with a passkey").click();
  const response = await until("the public faucet's receipt", () => paid);
  page.off("response", faucet);
  assert.ok(response.ok(), "the public faucet accepted the newly opened account");
  const { ok } = await response.json(), gift = BigInt(ok.lamports);
  assert.ok(gift > 0n && ok.signature, "the faucet made a real deposit");
  await is(page.locator("main p.balance"), sol(gift));
  const address = await page.getByRole("button", { name: /^Copy your Solana address:/ }).getAttribute("title");
  assert.match(address, /^[1-9A-HJ-NP-Za-km-z]{32,44}$/);
  step(`A passkey opened the account. The network's faucet deposited ${gift} lamports.`);
  await snap(page, "signup");
  await fund(address);

  await go("Move SOL");
  const moves = page.locator("main .moves"), account = region("On Solana²").locator("p.amount");
  await is(account, sol(gift), region("On Solana²"));
  const there = region("On Solana");
  await button(there, "Refresh balance").click();
  await until("SOL available on Solana", async () => (await there.locator("p.amount").allInnerTexts()).some(t => /^\d/.test(t) && t !== "0 SOL"), there.locator("header"));
  await moves.getByLabel("Amount").fill("2");
  await button(moves, "Deposit to Solana²").click();
  const deposited = gift + 2_000_000_000n;
  await is(account, sol(deposited), moves);
  step("Deposited 2 SOL from the passkey wallet on Solana.");
  await snap(page, "deposit-sol");

  const tokens = region("Deposit bridged tokens");
  await button(tokens, "Check token balance").click();
  const send = button(tokens, "Deposit all 13 tokens");
  await until("13 tokens to deposit", () => send.isVisible(), tokens);
  await send.click();
  await is(tokens.locator(".outcome[data-is=done]"), "Deposited 13 tokens.", tokens);
  step("Moved the wallet's entire associated token account with 13 tokens to Solana².");
  await snap(page, "deposit-token");

  await go("Payments");
  const pay = region("Pay and be paid");
  await pay.getByLabel("Amount", { exact: true }).fill("0.25");
  await button(pay, "Make the link").click();
  await until("the payment link", () => pay.getByRole("heading", { name: "Your link is ready" }).isVisible(), pay);
  const link = 250_000_000n, note = 500_000_000n, fee = 5_000n;
  await is(page.locator("main p.balance"), sol(deposited - link - fee), pay);
  // Leave the link unopened. It must be found in the wallet's own journal.
  await go("Notes");
  step("Paid 0.25 SOL by link. Nobody has taken the payment.");
  const notes = region("Manage private notes");
  await button(notes, "Add SOL").click();
  await notes.getByLabel("Amount", { exact: true }).fill("0.5");
  await button(notes, "Add to your private balance").click();
  await is(page.locator("ul.notes > li:not([data-spent]) strong"), sol(note), notes);
  step("The wallet found the new 0.5 SOL note.");
  await snap(page, "private-note");

  await go("Accounts");
  const balance = deposited - link - note - 2n * fee;
  await is(page.locator("main p.balance"), sol(balance));
  await snap(page, "before-freeze");
  step(`Expect ${balance} public, ${link} in the link, ${note} in the note, and 13,000,000 token units.`);
  return { lamports: balance + link + note, units: 13_000_000n, address };
}
