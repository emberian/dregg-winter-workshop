// SPDX-License-Identifier: AGPL-3.0-or-later
// Shared by the two-wallet reflex and installed rebalancer walks. Both
// callers validate a fresh loopback proof network before passing in pages.
import assert from "node:assert/strict";
import { setTimeout as delay } from "node:timers/promises";
import { base58 } from "../wallet-ext/src/wire.ts";
import { directoryProof } from "../src/lib/directory_proof.ts";
import { watchChange, waitForProof, proofBudget } from "./kept-settlement.mjs";

const clock = (event, start) => console.log(new Date().toISOString(), event, Math.round(performance.now() - start), "ms");
const button = (p, name) => p.getByRole("button", { name, exact: true });
const panel = (p, name) => p.getByRole("region", { name, exact: true });

async function inspect(page, who, { route, address, T }) {
  const start = performance.now(), target = panel(page, "Checked destination");
  const problem = page.locator('main fieldset [data-is="failed"],main fieldset [data-is="unconfirmed"]');
  await button(page, "Check agent").click();
  await target.or(problem).first().waitFor({ timeout: T });
  if (await problem.count()) throw new Error(who + ": " + await problem.first().innerText());
  await target.getByText(route, { exact: true }).waitFor();
  await target.getByText(base58(address), { exact: true }).waitFor();
  clock(who + " checked the name and agent", start);
  return target;
}

export async function inviteAgent(a, { site, node, ask, execution, address, T }) {
  const name = "mail-" + address.slice(0, 10), route = "@" + name + "/agent";
  await a.goto(site + "/#/apps/names");
  const take = panel(a, "Take a name");
  await take.locator("input:not([type=checkbox])").first().fill(name);
  const leased = await watchChange(node, "directoryV2", T);
  const changes = [];
  const observe = r => {
    if (r.method() === "POST" && [node + "/submit", node + "/names/v2/submit"].includes(r.url()))
      changes.push(new URL(r.url()).pathname);
  };
  a.on("request", observe);
  const leaseStart = performance.now();
  await button(take, "Register @" + name).click();
  const own = panel(a, "Your name");
  const mine = own.locator(".rows strong").filter({ hasText: "@" + name }).first();
  const recheck = button(a, "Check registration for @" + name);
  await mine.or(recheck).first().waitFor({ timeout: T });
  clock(await mine.isVisible() ? "Lease shown by wallet" : "Lease unconfirmed in wallet", leaseStart);
  await leased();
  clock("Lease proved at vault", leaseStart);
  if (!await mine.isVisible()) {
    // A lost reply leaves the signed payment in the local journal. Check
    // the original against the new directory, never resubmit the lease.
    // An automatic check that started on certification may still be running.
    await mine.or(recheck).first().waitFor({ timeout: T });
    if (!await mine.isVisible()) await recheck.click({ timeout: T });
    await mine.waitFor({ timeout: T });
    clock("Found original registration without signing", leaseStart);
  }
  await own.getByText(/Lease payment of 0.001 SOL in batch/).first().waitFor();
  assert.deepEqual(changes, ["/node/names/v2/submit"], "the original lease must have exactly one submission");
  console.log("Lease settled", name);
  if (!await button(own, "Close @" + name).count()) await button(own, "Manage @" + name).click();
  const namesUnder = panel(a, "Names under @" + name);
  await namesUnder.getByText("Agent and custody", { exact: true }).click({ timeout: T });
  const editor = await namesUnder.elementHandle();
  await namesUnder.getByLabel(/An agent’s address/).fill(base58(address));
  const prior = await ask("/names");
  const editStart = performance.now();
  await button(namesUnder, "Name the agent").click();
  const published = namesUnder.getByText(route + " leads to it.", { exact: true });
  const problem = namesUnder.locator('[data-is="failed"], [data-is="unconfirmed"]');
  for (;;) {
    if (!await editor.evaluate(e => e.isConnected)) throw new Error("The name editor closed before the update finished.");
    if (await problem.count()) throw new Error(await problem.first().innerText());
    if (await published.isVisible()) break;
    if (performance.now() - editStart > T) throw new Error("No response to agent publication.");
    await delay(300);
  }
  assert.deepEqual(changes, ["/node/names/v2/submit", "/node/names/v2/submit"]);
  a.off("request", observe);
  clock("Name update shown by wallet", editStart);
  // Updating a record changes the directory commitment while preserving its size.
  const updated = await ask("/names");
  assert.equal(updated.key_hex, prior.key_hex);
  assert.equal(updated.account.key_hex, prior.key_hex);
  assert.equal(updated.v2.count, prior.v2.count);
  assert.ok(updated.v2.dirStateCommit && updated.v2.dirStateCommit !== prior.v2.dirStateCommit);
  assert.match(updated.account.commitment_hex, /^(?!0{64}$)[0-9a-f]{64}$/);
  assert.notEqual(updated.account.commitment_hex, prior.account.commitment_hex);
  assert.ok(BigInt(updated.account.seq) > BigInt(prior.account.seq));
  assert.ok(directoryProof(await ask("/state"), updated.key_hex, "directoryV2"));
  await waitForProof(node, BigInt(updated.account.seq), execution, proofBudget(node, "directoryV2", T));
  clock("Name update proved at vault", editStart);
  console.log("Agent name settled", route, address);

  await a.goto(site + "/#/apps");
  await a.getByRole("link", { name: "Write to an agent by name", exact: true }).click();
  await a.getByLabel("Public name").fill("@" + name);
  const checked = await inspect(a, "Publisher", { route, address, T });
  await a.context().grantPermissions(["clipboard-read", "clipboard-write"], { origin: site });
  await checked.getByText("Invite someone to write", { exact: true }).click();
  await button(checked, "Copy agent invitation").click();
  await button(checked, "Copied").waitFor();
  const link = new URL(await a.evaluate(() => navigator.clipboard.readText()));
  assert.equal(link.origin, site);
  assert.ok(link.hash.startsWith("#/apps/named-agent/v1/") && link.hash.endsWith("/" + route));
  return { link, name, route, address, T };
}

export async function followAgent(b, invitation) {
  await b.goto(invitation.link.href);
  await b.getByText(/Invitation to/).waitFor();
  await b.getByText("Check agent", { exact: true }).waitFor();
  await b.waitForFunction(() => document.querySelector('a.account-link') !== null);
  await inspect(b, "Recipient", invitation);
  return panel(b, "Public letter");
}
