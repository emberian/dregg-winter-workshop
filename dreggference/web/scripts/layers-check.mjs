// SPDX-License-Identifier: AGPL-3.0-or-later
// The child ledger and interchain demonstrations as a visitor uses them, in Chromium, against a network that runs the demonstration (`solana-squared localnet up --layers`) with the built app in front of it:
//   node scripts/layers-check.mjs http://127.0.0.1:8080 [directory for screenshots]
import { optionalLine, refusals, readyNode } from "./demo-checks.mjs";
import { join } from "node:path";
const { chromium } = await import(process.env.PLAYWRIGHT ?? "playwright");

const [at, shots] = process.argv.slice(2);
if (!at) throw new Error("Name the address of the app.");
await readyNode(at);
const browser = await chromium.launch(), page = await browser.newPage({ viewport: { width: 1280, height: 900 } });
const errors = refusals(page);
page.on("pageerror", e => errors.push(String(e)));
page.on("console", m => { if (m.type() === "error" && !optionalLine(m)) errors.push(m.text()); });
const begun = Date.now(), say = what => console.log(((Date.now() - begun) / 1000).toFixed(1).padStart(6) + " s  " + what);
const panel = title => page.getByRole("region", { name: title, exact: true });
const press = async (p, name) => { await p.getByRole("button", { name, exact: true }).click(); };
const sees = (p, text) => p.getByText(text).first().waitFor({ timeout: 90_000 });
const shot = async name => { if (shots) await page.screenshot({ path: join(shots, name + ".png"), fullPage: true }); };

try {
  await page.goto(at + "/#/apps");
  await page.locator('.object-list a[href^="#/apps/child/"]').first().click();
  const trip = panel("A counter that travels");
  await press(trip, "Send a counter from Solana");
  await sees(trip, "Made on Solana, counted to 3 there"); say("the counter is on Solana²");
  await press(trip, "Send it down");
  await sees(trip, "A shell, departure"); say("it is in the child network, and its shell is here");
  await press(trip, "Try to count it on Solana²");
  await sees(trip, "Solana² refused to count it"); say("nobody counts the shell");
  await press(trip, "Count by 5 down there");
  await sees(trip, "to 8"); say("counted below");
  await shot("below");
  await press(trip, "Bring it home");
  await sees(trip, "Came home to Solana²"); say("home");
  await press(trip, "Send it down");
  await trip.getByRole("button", { name: "Pretend the operator is gone" }).waitFor({ timeout: 90_000 });
  await press(trip, "Count by 5 down there");
  await sees(trip, "to 13");
  await press(trip, "Pretend the operator is gone");
  await sees(trip, "You stopped using the child's operator");
  await press(trip, "Bring it home without the operator");
  await sees(trip, "Came home without the child's operator"); say("home without the operator");
  await shot("home");

  {
    const swap = panel("Alice's ticket for Bo's coins");
    for (const [how, ends] of [["Both keep their word", "Alice took the 600 coins"], ["Bo walks away", "Alice has the ticket back"], ["One network lies", "Bo has the 600 coins back"]]) {
      await press(swap, how);
      await press(swap, "Start");
      for (;;) {
        const next = swap.locator(".steps button.primary");
        await swap.getByRole("button", { name: "Start another" }).waitFor({ timeout: 60_000 });
        if (!await next.count()) break;
        const notes = await swap.locator(".log li").count();
        await next.click();
        await page.waitForFunction(([sel, n]) => document.querySelectorAll(sel).length > n, ["section[aria-label=\"Alice's ticket for Bo's coins\"] .log li", notes], { timeout: 60_000 });
      }
      await sees(swap, ends); say(how + ": " + ends);
      if (how === "One network lies") await shot("swap");
      await press(swap, "Start another");
    }
  }

  await page.getByRole("link", { name: "simulate an atomic trade", exact: true }).click();
  const order = panel("Order from Ethereum");
  await order.getByLabel(/^Deposit/).fill("0.05");
  await press(order, "Make an order");
  await press(order, "Record that it expired");
  await sees(order, "Expire: refused by the vault program");
  await press(order, "Fill it");
  await sees(order, "Fill: recorded on Solana"); say("an order is filled");
  await order.locator('dt:text-is("Arrived on Solana²") + dd').filter({ hasText: /^0\.05 SOL$/ }).waitFor({ timeout: 60_000 }); say("its SOL is on Solana²");
  await press(order, "Try to fill it again");
  await sees(order, "Fill: refused by the vault program"); say("once");
  await order.getByText("The calls to the escrow on Ethereum").click();
  await sees(order, "0x11da60b4");
  await shot("order");
  await page.setViewportSize({ width: 390, height: 844 });
  const wide = await page.evaluate(() => document.documentElement.scrollWidth - innerWidth);
  if (wide > 0) throw new Error(`The page is ${wide} pixels wider than a phone.`);
  await shot("phone");
  // What the page is refused on purpose is an answer of 200 with the reason in it.
  if (errors.length) throw new Error("The page said: " + errors.join("\n"));
  say("done");
} finally { await browser.close(); }
