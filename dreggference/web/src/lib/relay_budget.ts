// SPDX-License-Identifier: AGPL-3.0-or-later
// An estimate for a timer that writes to exactly one deterministic payout
// rule. No state is changed and neither agent grants the other spending rights.
import type { Agent } from "../../wallet-ext/src/node.ts";
import { compileRules, type Plan, type Policy } from "./reflex.ts";

type Transfer = { recipient: string; kind: "pay" | "send"; amount: bigint };
export function fixedPayout(agent: Agent, policy: Policy, tag: string) {
  const plan = compileRules(policy);
  const indices = plan.rules.flatMap((r, i) => r.tag === BigInt(tag) ? [i] : []);
  if (indices.length !== 1) return;
  const index = indices[0]!, rule = plan.rules[index]!;
  if (rule.odds !== 256n) return;
  const payments: Transfer[] = [];
  for (const a of rule.actions) {
    if (a.kind === "wake" || a.kind === "write" || a.recipient === "sender" || a.amount === "requested") return;
    payments.push({ recipient: a.recipient, kind: a.kind, amount: a.amount });
  }
  const used = agent.memory[index] ?? "0";
  if (!/^\d{1,20}$/.test(used) || !/^\d{1,20}$/.test(agent.treasury) || BigInt(used) >= rule.times) return;
  return {
    address: agent.address, tag: BigInt(tag), remaining: rule.times - BigInt(used),
    reserve: plan.reserve, cap: plan.epochCap, slots: plan.epochSlots, fee: plan.least,
    treasury: BigInt(agent.treasury), payments, perLetter: payments.reduce((sum, a) => sum + a.amount, 0n),
  };
}

type Target = NonNullable<ReturnType<typeof fixedPayout>>;

// For any placement relative to epoch boundaries, at most ceil(slots/gap)
// evenly spaced cuts can occur in an epoch. Real delivery can be delayed.
function interval(cap: bigint, slots: bigint, cost: bigint, n: bigint, final = 0n) {
  if (n * cost + final <= cap) return 1n;
  const count = cap / cost;
  return count === 0n ? undefined : (slots + count - 1n) / count;
}

function cadence(plan: Plan, fee: bigint, target: Target, n: bigint) {
  // Even one delivery can need a gap before the last keeper-only wake.
  // That wake costs at most one full turn, so spacing full turns suffices.
  const sender = interval(plan.epochCap, plan.epochSlots, fee + plan.bounty, n, plan.bounty);
  const receiver = interval(target.cap, target.slots, target.perLetter, n);
  return sender && receiver ? (sender > receiver ? sender : receiver) : undefined;
}

/** Adjust the starter template only. User edits never get overwritten. */
export function timedDefaults(policy: Policy, target: Target) {
  const plan = compileRules(policy);
  const n = target.remaining < plan.rules[1]!.times ? target.remaining : plan.rules[1]!.times;
  const gap = cadence(plan, target.fee, target, n);
  if (!gap) throw new Error("A full payout cannot fit the receiving agent’s epoch cap. Choose another tag.");
  return { ...policy, rules: policy.rules.map(r => ({ ...r,
    times: r.tag === null && target.remaining < BigInt(r.times) ? String(target.remaining) : r.times,
    actions: r.actions.map(a => a.kind === "wake" && BigInt(a.after) < gap ? { ...a, after: String(gap) } : a),
  })) };
}

/** Totals if all requested deliveries and collections take place. For the
 * template's final Wake, the keeper is paid once even after the rule is spent. */
export function relayBudget(policy: Policy, target: Target, slot: bigint, lastCut: bigint) {
  const plan = compileRules(policy);
  const [start, loop] = plan.rules;
  if (!start || !loop || plan.rules.length !== 2 || start.tag === null || start.times !== 1n ||
      start.odds !== 256n || loop.tag !== null || loop.odds !== 256n || start.actions.length !== 1 || loop.actions.length !== 2) return;
  const initial = start.actions[0], write = loop.actions.find(a => a.kind === "write"), timer = loop.actions.find(a => a.kind === "wake");
  if (initial?.kind !== "wake" || !write || !timer || write.recipient !== target.address || write.tag !== target.tag) return;
  const n = loop.times;
  const messages = n * write.amount, keepers = (n + 1n) * plan.bounty;
  const receiver = n * target.perLetter + target.reserve;
  const sender = keepers + messages + plan.reserve;
  const extra = receiver > target.treasury ? receiver - target.treasury : 0n;
  const spacing = cadence(plan, write.amount, target, n);
  const warnings: string[] = [];
  if (write.amount < target.fee) warnings.push("The receiving agent will refuse this letter fee.");
  if (n > target.remaining) warnings.push("The requested deliveries exceed the receiving rule’s remaining uses.");
  if (!spacing) warnings.push("At least one full payment cannot fit its epoch cap.");
  else if (timer.after < spacing) warnings.push(n === 1n ?
    "The final keeper reward can exceed the relay’s epoch cap at this interval." :
    "A full payout can exceed an epoch cap at this interval.");
  if (slot + initial.after + (n - 1n) * timer.after > lastCut)
    warnings.push("The beacon runs out before all the letters can be sent.");
  else if (slot + initial.after + n * timer.after > lastCut)
    warnings.push("The final wakeup is beyond the last draw.");
  if (sender >= 1n << 62n || receiver >= 1n << 62n) warnings.push("The full schedule cannot be funded up front in one treasury.");
  return { n, sender, receiver, messages, keepers, extra, spacing, warnings,
    payments: target.payments.map(payment => ({ ...payment, total: payment.amount * n })) };
}
