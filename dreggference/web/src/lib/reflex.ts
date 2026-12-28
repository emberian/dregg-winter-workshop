// SPDX-License-Identifier: AGPL-3.0-or-later
// Public source for a lamport-only agent. All monetary inputs are decimal SOL.
// Wire tags and field order come from panzk-ledger's agent.rs Bytes, not from the VM heap.
import type { AgentBeacon } from "../../wallet-ext/src/node.ts";
import { units } from "../../wallet-ext/src/wire.ts";
import { encodeBrainTermsHex, u64LeHex as le } from "./agent_brain.ts";
import { parseAgentBeacon } from "./agent_proof.ts";
import { address, prepare } from "./protocol_actions.ts";

export type Action =
  | { kind: "request" } // the amount in word 1, paid to the writer
  | { kind: "grant"; amount: string }
  | { kind: "pay" | "send"; amount: string; to: string }
  | { kind: "write"; to: string; tag: string; request: string; fee: string }
  | { kind: "wake"; after: string };

export type Rule = { tag: string | null; times: string; odds: string; actions: Action[] };
export type Policy = {
  reserve: string; cap: string; epoch: string; fee: string; bounty: string; lapse: string;
  rules: Rule[];
};
export const TEMPLATES = ["Grants", "Split payment", "Relay", "Recurring payment"] as const;

export function actionOf(kind: Action["kind"]): Action {
  switch (kind) {
    case "request": return { kind };
    case "grant": return { kind, amount: "0.001" };
    case "pay": case "send": return { kind, amount: "0.001", to: "" };
    case "write": return { kind, to: "", tag: "1", request: "0.001", fee: "0.000005" };
    case "wake": return { kind, after: "100" };
  }
}
export function ruleOf(tag: string | null, ...actions: Action[]): Rule {
  return { tag, odds: "256", times: "10", actions };
}
export function template(name: typeof TEMPLATES[number]): Policy {
  const rules: Rule[] = [];
  switch (name) {
    case "Grants": rules.push(ruleOf("1", actionOf("grant"))); break;
    case "Split payment": rules.push(ruleOf("1", actionOf("pay"), actionOf("pay"))); break;
    case "Relay": rules.push(ruleOf("1", actionOf("write"))); break;
    case "Recurring payment":
      rules.push({ ...ruleOf("1", actionOf("wake")), times: "1" },
        ruleOf(null, actionOf("pay"), actionOf("wake")));
      break;
  }
  return { fee: "0.000005", bounty: "0.000005", reserve: "0", cap: "0.01", epoch: "1000", lapse: "3600", rules };
}

const LIMIT = 1n << 62n, HORIZON = 1n << 32n;
function whole(text: string, name: string, min: bigint, max = (1n << 64n) - 1n) {
  if (!/^\d{1,20}$/.test(text) || BigInt(text) < min || BigInt(text) > max)
    throw new Error(`${name} must be a whole number from ${min} to ${max}.`);
  return BigInt(text);
}
function money(text: string, name: string, zero = false) {
  const n = units(text, 9);
  if (n === undefined || n >= LIMIT || (!zero && n === 0n))
    throw new Error(`Enter ${zero ? "a" : "a positive"} SOL amount below 2⁶² lamports for ${name}, with at most nine decimal places.`);
  return n;
}

type Effect =
  | { kind: "pay" | "send"; recipient: string; amount: bigint | "requested" }
  | { kind: "write"; recipient: string; amount: bigint; tag: bigint; request: bigint }
  | { kind: "wake"; after: bigint };
const recipient = (to: string) => {
  const key = address(to, "Recipient");
  if (/^0+$/.test(key)) throw new Error("Choose a nonzero recipient.");
  return key;
};

function effect(a: Action, waking: boolean): Effect {
  switch (a.kind) {
    case "request": case "grant":
      if (waking) throw new Error("A wakeup has no sender. Choose a fixed recipient instead.");
      return { kind: "pay", recipient: "sender", amount: a.kind === "request" ? "requested" : money(a.amount, "the grant") };
    case "pay": case "send":
      return { kind: a.kind, recipient: recipient(a.to), amount: money(a.amount, "a payment") };
    case "write":
      return { kind: "write", recipient: recipient(a.to), tag: whole(a.tag, "Remote tag", 0n),
        request: money(a.request, "the forwarded request", true), amount: money(a.fee, "the forwarded letter fee") };
    case "wake":
      return { kind: "wake", after: whole(a.after, "Wake delay", 1n, HORIZON) };
    default: throw new Error("Unknown reflex action.");
  }
}

function encodeEffect(a: Effect) {
  if (a.kind === "wake") return le(3n) + le(a.after);
  // Whom::Lit holds a 50-byte Key, with a 32-byte address in its low words.
  const to = a.recipient === "sender" ? le(0n) : le(1n) + a.recipient + "00".repeat(18);
  const amount = a.amount === "requested" ? le(1n) + le(1n) : le(0n) + le(a.amount);
  if (a.kind === "write") return le(2n) + to + le(2n) + le(a.tag) + le(a.request) + amount;
  return le(a.kind === "pay" ? 0n : 1n) + to + amount;
}

export function compileRules(p: Policy) {
  const reserve = money(p.reserve, "the reserve", true), epochCap = money(p.cap, "the spending cap");
  const least = money(p.fee, "the letter fee"), bounty = money(p.bounty, "the wake reward", true);
  const epochSlots = whole(p.epoch, "Epoch length", 1n, HORIZON);
  const lapse = whole(p.lapse, "Collection window", 16n, HORIZON);
  if (!p.rules.length || p.rules.length > 8) throw new Error("Choose one to eight rules.");
  const rules = p.rules.map((r, i) => {
    const tag = r.tag === null ? null : whole(r.tag, "Letter tag", 0n);
    const times = whole(r.times, "Uses per rule", 1n), odds = whole(r.odds, "Winning draws", 1n, 256n);
    if (!r.actions.length || r.actions.length > 3) throw new Error(`Rule ${i+1} needs one to three actions.`);
    const actions = r.actions.map(a => effect(a, tag === null));
    if (actions.filter(a => a.kind === "wake").length > 1) throw new Error("Schedule only one wakeup in each rule.");
    return { tag, times, odds, actions };
  });
  const schedules = (r: typeof rules[number]) => r.actions.some(a => a.kind === "wake");
  if (!rules.some(r => r.tag !== null)) throw new Error("Add a letter rule to start the agent.");
  const wakes = rules.some(r => r.tag === null);
  if (wakes && !rules.some(r => r.tag !== null && schedules(r)))
    throw new Error("Add a wakeup action to a letter rule so the timer can start.");
  if (!wakes && rules.some(schedules)) throw new Error("Add a rule that runs on waking.");
  if (wakes && (!bounty || bounty > epochCap)) throw new Error("A wakeup needs a positive keeper reward within the epoch cap.");
  return { reserve, epochCap, least, bounty, epochSlots, lapse, rules };
}
export type Plan = ReturnType<typeof compileRules>;

/** A complete, unprivileged creation. This sends nothing and sets no balance. */
export function reflexRequest(p: Policy, beacon: AgentBeacon, number: string) {
  const plan = compileRules(p), b = parseAgentBeacon(beacon);
  if (!b || b.depth > 24 || b.roots.some(r => /^0+$/.test(r))) throw new Error("The network has no usable agent beacon.");
  const { reserve, epochCap, least, bounty, epochSlots, lapse, rules } = plan;
  const terms_hex = encodeBrainTermsHex({ least, reserve, epochCap, epochSlots, bounty, room: 8n, words: 16n,
    lapse, delay: epochSlots, assetCaps: [], beacon: b });
  const mind_hex = le(0n) + le(BigInt(rules.length)) + rules.map(r =>
    (r.tag === null ? le(0n) : le(1n) + le(r.tag)) + le(r.odds) + le(r.times) +
    le(BigInt(r.actions.length)) + r.actions.map(encodeEffect).join("")).join("");
  if (mind_hex.length > 4096 * 2) throw new Error("The agent rules exceed the 4 KiB mind limit.");
  const draft = { terms_hex, mind_hex, number: String(whole(number, "Instance number", 0n)) };
  return { plan, draft, request: prepare("agent_create", draft) };
}

/** One episode with one input. Counts are lifetime counters, even when a payment is refused.
 * The user supplies a possible draw. This is a local illustration, never the network's draw. */
export function preview(plan: Plan, input: {
  tag: string | null; ask: string; draw: string; balance: string; spent: string; counts?: bigint[];
}) {
  const tag = input.tag === null ? null : whole(input.tag, "Example tag", 0n);
  const requested = tag === null ? 0n : money(input.ask, "the example request", true);
  const draw = whole(input.draw, "Example draw", 0n, 255n);
  let balance = money(input.balance, "the example treasury", true);
  let spent = money(input.spent, "prior spending", true);
  const counts = plan.rules.map((_, i) => input.counts?.[i] ?? 0n);
  const refusal = (cost: bigint) => cost === 0n ? "Zero amount" :
    spent + cost > plan.epochCap ? "Over the epoch cap" : balance < cost + plan.reserve ? "Insufficient spendable balance" : "";
  if (tag === null) {
    if (refusal(plan.bounty)) throw new Error("The treasury cannot cover this wakeup’s keeper reward.");
    balance -= plan.bounty; spent += plan.bounty;
  }
  const index = plan.rules.findIndex((r, i) => r.tag === tag && counts[i]! < r.times && draw < r.odds);
  const rule = plan.rules[index];
  if (rule) counts[index] = counts[index]! + 1n;
  const results = (rule?.actions ?? []).map(action => {
    if (action.kind === "wake") return { action, cost: 0n, refused: "" };
    const cost = action.amount === "requested" ? requested : action.amount;
    const refused = refusal(cost);
    if (!refused) { balance -= cost; spent += cost; }
    return { action, cost, refused };
  });
  return { index, results, balance, spent, counts };
}

/** Follow one starter letter through the empty inbox wakeups it schedules.
 * Assume prompt execution and that each recipient collects before the next cut. */
export function schedule(plan: Plan, input: {
  tag: string; ask: string; draw: string; balance: string; spent: string; slot: string;
}, lastCutSlot?: bigint) {
  const amount = (n: bigint) => String(n / 1000000000n) + "." + String(n % 1000000000n).padStart(9, "0");
  let slot = whole(input.slot, "Starting slot", 0n);
  if (lastCutSlot !== undefined && slot > lastCutSlot) throw new Error("The starting slot is past the last draw.");
  let step = preview(plan, input);
  const rows = [{ slot, step }];
  let stop = "";
  for (;;) {
    const timer = step.results.find(r => r.action.kind === "wake")?.action;
    if (timer?.kind !== "wake") break;
    const next = slot + timer.after;
    if (lastCutSlot !== undefined && next > lastCutSlot) {
      stop = "No draw is available for the next wakeup at slot " + next + ".";
      break;
    }
    if (rows.length >= 13) { stop = "Showing the first 12 wakeups. The next is due at slot " + next + "."; break; }
    try {
      step = preview(plan, { tag: null, ask: "0", draw: input.draw, balance: amount(step.balance),
        spent: next / plan.epochSlots === slot / plan.epochSlots ? amount(step.spent) : "0", counts: step.counts });
    } catch (e) {
      stop = "Slot " + next + " · " + (e instanceof Error ? e.message : String(e));
      break;
    }
    slot = next;
    rows.push({ slot, step });
  }
  return { rows, stop };
}

