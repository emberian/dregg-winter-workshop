// SPDX-License-Identifier: AGPL-3.0-or-later
// Run via relay-split.mjs --rebalancer on a fresh proof-only localnet.
// The observation is supplied by the requester. It is not a price feed.
import assert from "node:assert/strict";
import { base58 } from "../wallet-ext/src/wire.ts";
import { brainHome } from "../src/lib/reflex_home.ts";
import { encodeBrainTermsHex, encodeMindVkHex, rebalancerPin } from "../src/lib/agent_brain.ts";
import { doneAgain } from "./demo-checks.mjs";

export async function rebalancerWalk({ site, net, ask, visitor, submit, agents, policies,
    opening, prove, onAgent, move, fund, until, log, T }) {
  const pin = rebalancerPin(net);
  assert.ok(pin, "no installed rebalancer on this network");
  const keeper = await visitor("creator"), writer = await visitor("requester");
  assert.notEqual(keeper.address, writer.address);
  const { page } = keeper;
  await page.goto(site + "/#/apps/agent/new");
  const create = keeper.panel("Threshold rebalancer");
  const fee = 5000n, amount = 100000n, deposit = 2000000n, observation = 187420000n;
  const terms = encodeBrainTermsHex({ least: fee, reserve: 1000000n, epochCap: 500000n, epochSlots: 100n,
    bounty: fee, room: 8n, words: 8n, lapse: 3600n, delay: 20n, assetCaps: [], beacon: net.agentBeacon });
  await create.getByRole("button", { name: "Review rebalancer" }).click();
  const reviewed = await create.locator("details pre").textContent();
  const draft = JSON.parse(reviewed, (_, v, ctx) => typeof v === "number" ? BigInt(ctx.source) : v);
  assert.deepEqual(draft, { kind: "agent_create", terms_hex: terms, mind_hex: encodeMindVkHex(pin), number: draft.number, brain: null });
  const address = brainHome(terms, pin, draft.number, net.agentBrainShape);
  const a = { name: "rebalancer", draft, address, public: base58(address), pin };
  await create.locator('button[title="' + a.public + '"]').waitFor();
  const open = create.getByRole("link", { name: "Open agent to fund it or send a letter" });
  assert.equal(await open.count(), 0);
  const { raw, seq } = await submit(keeper, create.getByRole("button", { name: "Send to node" }));
  assert.equal(raw, reviewed);
  await until("created rebalancer", async () => (await ask("/state")).agents.some(x => x.address === address));
  agents.push(a);
  await policies();
  await opening(a);
  assert.deepEqual([a.at.lamports, a.at.agent.inbox, a.at.agent.memory, a.at.agent.dues], ["0", [], [], []]);
  await prove("rebalancer created", [a.at], seq);
  await open.waitFor({ timeout: 45_000 });
  assert.equal(await open.getAttribute("href"), "#/apps/agent/" + a.public);
  await open.click();
  log("opened from receipt", { address });
  await fund(keeper, a, deposit, "0.002");
  await onAgent(writer, a);
  const box = writer.panel("Write a letter");
  await box.getByLabel(/Public observation/).fill(String(observation));
  await box.getByLabel(/Ask for/).fill("0.0001");
  await move(writer, a, box.getByRole("button", { name: /^Send for / }),
    { move: "mail", words: [1n, observation, amount], fee }, writer, fee);
  const inbox = [{ from: writer.address, words: ["1", String(observation), String(amount)], fee: String(fee) }];
  assert.deepEqual(a.at.agent.inbox, inbox);
  const next = keeper.panel("Next episode");
  await move(keeper, a, next.getByRole("button", { name: "Cut off the letters" }), { move: "cut" }, null, 0n);
  const cut = a.at.agent.cut;
  assert.deepEqual(cut.letters, inbox);
  assert.equal(cut.reward, String(fee));
  await move(keeper, a, next.getByRole("button", { name: /^Run the episode for / }), { move: "crank" }, keeper, -fee);
  await keeper.panel("Episode 1").waitFor();
  const result = a.at.agent;
  assert.deepEqual([result.episodes, result.memory, result.spent], ["1", ["1", String(observation)], String(amount)]);
  assert.deepEqual(result.dues, [{ way: "here", to: writer.address, lamports: String(amount),
    last_slot: String(BigInt(cut.slot) + 3600n), ask: null, words: null }]);
  const payments = writer.panel("Payments to collect");
  const find = payments.getByRole("button", { name: "Find my payments" });
  const collect = payments.getByRole("button", { name: "Collect 0.0001 SOL", exact: true });
  await find.or(collect).first().waitFor({ timeout: T });
  if (await find.isVisible()) await find.click();
  await move(writer, a, collect, { move: "collect", place: 0n }, writer, -amount);
  assert.deepEqual(a.at.agent.dues, []);
  assert.deepEqual([a.at.lamports, keeper.at.lamports, writer.at.lamports], ["1900000", "18005000", "20095000"]);
  for (const v of [keeper, writer]) {
    assert.deepEqual(v.refused.filter(r => !doneAgain(r)), []);
    assert.deepEqual(v.errors, []);
  }
  log("PASS installed rebalancer", { address, keeper: keeper.at.lamports, requester: writer.at.lamports, held: a.at.lamports });
}
