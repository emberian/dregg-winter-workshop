// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Agent } from "../../wallet-ext/src/node.ts";
import { Reader, base58 } from "../../wallet-ext/src/wire.ts";

type Due = Agent["dues"][number];
export type RuleView = { tag: string | null; odds: bigint; times: string; does: string[] };
export type Instruction =
  | { kind: "wake"; after: bigint }
  | { kind: "pay" | "send" | "write"; to: string | null; words: string[]; fromWord: boolean; n: bigint };
type ReflexView = { simple: boolean; mindHex: string; rules: (RuleView & { actions: Instruction[] })[]; letters: (string[] | null)[] };

/** Rust agent::shown omits Write words from the rule text and reports due
 * words as JSON numbers. Read the exact words from Agent::to_bytes for
 * SovereignBook reflexes. These are display data, never a new Mail deed. */
export function reflexView(a: Agent): ReflexView | undefined {
  if (a.mind.is !== "reflex" || !("agent_hex" in a) || typeof a.agent_hex !== "string" || a.agent_hex.length > 262144) return;
  try {
    const r = new Reader(a.agent_hex);
    function index(max: number) {
      const n = r.u64();
      if (n > BigInt(max)) throw new Error("Outside the reflex format.");
      return Number(n);
    }
    const list = <T>(max: number, read: () => T) => Array.from({ length: index(max) }, read);
    const words = () => list(512, () => String(r.u64())); // the mind fits in 4096 bytes
    const key = () => {
      const address = r.hex(32);
      if (r.hex(18) !== "00".repeat(18)) throw new Error("Outside a ledger address.");
      return address;
    };
    function act(): Instruction {
      const kind = index(3);
      if (kind === 3) return { kind: "wake", after: r.u64() };
      return { kind: kind === 0 ? "pay" : kind === 1 ? "send" : "write",
        to: index(1) ? base58(key()) : null, words: kind === 2 ? words() : [], fromWord: !!index(1), n: r.u64() };
    }
    index(0); // Mind::Reflex
    const rules = list(8, () => {
      const tag = index(1) ? String(r.u64()) : null, odds = r.u64(), times = String(r.u64()), actions = list(3, act);
      return { tag, odds, times, actions, does: actions.map(describe) };
    });
    const mindHex = a.agent_hex.slice(0, 2 * r.at);
    const reported = a.mind.rules;
    if (reported.length !== rules.length || rules.some((rule, i) => {
      const row = reported[i]!;
      return rule.tag !== row.tag || rule.times !== row.times || rule.does.length !== row.does.length;
    })) return;

    // Skip memory, episode, inbox, optional cut, balances and optional wake.
    const skipLetters = () => list(8, () => { r.take(50); r.take(8 * index(16)); r.u64(); });
    r.take(8 * index(16));
    r.u64();
    skipLetters();
    if (index(1)) {
      r.u64();
      skipLetters();
      r.take(4 * 8); // woke, reward, budget, places
      index(0); index(0); r.u64(); // no asset budgets in SovereignBook
    }
    r.take(3 * 8);
    if (index(1)) r.u64();
    const letters = list(8, () => {
      const to = key(), lamports = String(r.u64()), way = ["here", "above", "letter"][index(2)];
      const payload = way === "letter" ? words() : null;
      return { to, lamports, way, words: payload, last_slot: String(r.u64()) };
    });
    if (letters.length !== a.dues.length || letters.some((d, i) => {
      const row = a.dues[i]!;
      return d.way !== row.way || d.to !== row.to || d.lamports !== row.lamports || d.last_slot !== row.last_slot;
    })) return;
    // The simple editor only rebuilds immutable reflexes, with no pending
    // mind, asset vaults or asset dues. Reading other agents still works.
    const simple = r.left === 24 && r.u64() === 0n && r.u64() === 0n && r.u64() === 0n;
    return { simple, mindHex, rules, letters: letters.map(d => d.words) };
  } catch {
    // Other minds and older nodes still have their ordinary rule summaries.
    return;
  }
}

function describe(a: Instruction) {
  if (a.kind === "wake") return "Wake " + (a.after > 1n << 32n ? 1n << 32n : a.after) + " slots after the cut";
  const to = a.to ?? "the sender";
  const amount = !a.fromWord ? a.n + " lamports" : a.n === 1n ? "the requested amount" : "the lamports in word " + a.n;
  if (a.kind === "write") return "Write to " + to + " with " + describeWords(a.words) + " and a fee of " + amount;
  return a.kind === "pay" ? "Pay " + amount + " to " + to + " here" : "Send " + amount + " to " + to + " on Solana";
}

export function dueWords(due: Due, place: number, view?: ReflexView): string[] | undefined {
  if (due.way !== "letter") return;
  const exact = view?.letters[place];
  if (exact) return exact;
  if (due.words?.every(n => Number.isSafeInteger(n) && n >= 0)) return due.words.map(String);
}

export function describeWords(words: readonly string[]) {
  if (!words.length) return "no words";
  const request = words.length >= 2 ? ", request " + words[1] + " lamports" : "";
  return "tag " + words[0] + request + (words.length > 2 ? ", further words " + words.slice(2).join(" ") : "");
}
