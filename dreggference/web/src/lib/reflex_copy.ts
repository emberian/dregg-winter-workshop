// SPDX-License-Identifier: AGPL-3.0-or-later
// Local drafts from the public program of a single agent on this network.
// Never carry over balances, inbox contents, pending payments or rule counters.
import type { Agent, AgentBeacon, NodeState } from "../../wallet-ext/src/node.ts";
import { address32, base58 } from "../../wallet-ext/src/wire.ts";
import { type Instruction, reflexView } from "./agent_reflex_view.ts";
import { fixedPayout, timedDefaults } from "./relay_budget.ts";
import { agentProof } from "./agent_proof.ts";
import { type Action, type Policy, compileRules, reflexRequest, template } from "./reflex.ts";

function solInput(n: bigint) {
  const fraction = String(n % 1000000000n).padStart(9, "0").replace(/0+$/, "");
  return String(n / 1000000000n) + (fraction && "." + fraction);
}

function action(a: Instruction): Action {
  if (a.kind === "wake") return { kind: "wake", after: String(a.after) };
  if (a.kind === "pay" && a.to === null) {
    if (!a.fromWord) return { kind: "grant", amount: solInput(a.n) };
    if (a.n === 1n) return { kind: "request" };
  }
  if (a.to !== null && !a.fromWord) {
    if (a.kind !== "write") return { kind: a.kind, to: a.to, amount: solInput(a.n) };
    if (a.words.length === 2) return { kind: "write", to: a.to, tag: a.words[0]!,
      request: solInput(BigInt(a.words[1]!)), fee: solInput(a.n) };
  }
  throw new Error("This rule uses a recipient, word or message format outside this editor.");
}

export function copyRules(a: Agent, beacon: AgentBeacon) {
  const view = reflexView(a), mind = a.mind;
  if (!view?.simple || mind.is !== "reflex" || !("terms_hex" in a) || typeof a.terms_hex !== "string" ||
      a.terms_hex.length > 2048 || view.rules.some((rule, i) => Number(rule.odds) !== mind.rules[i]?.odds))
    throw new Error("The node did not return a consistent public program.");
  const money = (n: string) => {
    if (!/^\d{1,20}$/.test(n)) throw new Error("Missing spending limits.");
    return solInput(BigInt(n));
  };
  const policy: Policy = {
    reserve: money(a.reserve), cap: money(a.epoch_cap), epoch: a.epoch_slots,
    bounty: money(a.bounty), fee: money(a.least_fee), lapse: a.lapse,
    rules: view.rules.map(r => ({ tag: r.tag, odds: String(r.odds), times: r.times, actions: r.actions.map(action) })),
  };
  // The summary omits fields such as delay. Refuse any lossy conversion,
  // including when the original agent uses another network's beacon.
  const { draft } = reflexRequest(policy, beacon, "0");
  if (draft.mind_hex !== view.mindHex || draft.terms_hex !== a.terms_hex)
    throw new Error("These terms or rules cannot be reproduced exactly by this editor.");
  return policy;
}

/** Only propose a recurring relay for a tag that cannot pay the keyless
 * sender. Look at every rule for that tag, including probabilistic fallbacks. */
export function relayTags(a: Agent, policy: Policy) {
  const tags = new Set<string>();
  for (const [i, rule] of policy.rules.entries()) {
    if (rule.tag === null) continue;
    const used = a.memory[i] ?? "0";
    if (/^\d{1,20}$/.test(used) && BigInt(used) < BigInt(rule.times)) tags.add(rule.tag);
  }
  for (const rule of policy.rules) {
    if (rule.tag !== null && rule.actions.some(v => v.kind === "request" || v.kind === "grant")) tags.delete(rule.tag);
  }
  return [...tags];
}

export function draftFromAgent(path: string, state: NodeState, beacon: AgentBeacon) {
  const [mode, text, tag, ...extra] = path.split("/");
  if (!text || text.length > 44 || extra.length ||
      !(mode === "copy" && tag === undefined || mode === "relay" && tag !== undefined))
    throw new Error("Open an agent and select a rule to use.");
  const id = address32(text);
  const agents = state.agents?.filter(a => a.address === id);
  if (agents?.length !== 1 || !agentProof(state, id))
    throw new Error("The selected agent is missing or its proof policy is unavailable on this network.");
  const a = agents[0]!, original = copyRules(a, beacon);
  if (mode === "copy") return { id, policy: original, tag: undefined, path, target: undefined };
  if (!tag || !relayTags(a, original).includes(tag)) throw new Error("Choose an active tag that does not pay its sender.");
  const policy = template("Recurring payment");
  policy.rules[1]!.actions[0] = { kind: "write", to: base58(id), tag, fee: original.fee, request: "0" };
  const plan = compileRules(policy);
  if (BigInt(a.least_fee) + plan.bounty > plan.epochCap)
    throw new Error("This letter and wake reward exceed the example cap. Build a custom relay with your own limits.");
  const target = fixedPayout(a, original, tag);
  return { id, policy: target ? timedDefaults(policy, target) : policy, tag, path, target };
}

/** A ready-to-copy command contains only the fixed executable and flags,
 * a validated public address and a bounded scan count. The node address
 * comes from the operator's own manifest. See agent.rs LetterKeeper. */
export function deliveryCommand(a: Agent, rounds: string) {
  if (!/^(?!0{64}$)[0-9a-f]{64}$/.test(a.address) ||
      !/^[1-9][0-9]{0,3}$/.test(rounds) || Number(rounds) > 3600) return;
  const view = reflexView(a);
  if (!view?.simple || a.next_mind || a.dues.some(d => d.way === "above")) return;
  const actions = view.rules.flatMap(r => r.actions);
  if (actions.some(v => v.kind === "send") || !actions.some(v => v.kind === "write")) return;
  return '"${SOLANA_SQUARED_BIN:-solana-squared}" agent deliver --network "${SSQ_NETWORK:?Set SSQ_NETWORK to this network.toml}" --agent ' + a.address + " --rounds " + rounds;
}
