// SPDX-License-Identifier: AGPL-3.0-or-later
// Public snapshots have an append-only backing store. Keep that store private:
// arbitrary page inputs and structured clones must go through a full read.
import type { NodeState } from "./node.ts";

type Of = NonNullable<NodeState["of"]>;
type Counts = [number, number, number];
type History = { leaves: unknown[]; spent: string[]; records: unknown[] };
type Frame = { data: History; end: Counts; header: Record<string, unknown> };
type Reply = NodeState & { recordPrefix?: { skipped: string; next: string; count: number } | null };
const frames = new WeakMap<object, Frame>();
const latest = new Map<string, Frame & { next: string | undefined }>();
const overlap = (n: number) => Math.max(n - 2, 0);
// Servers without archive digests speak the original one-row protocol.
const start = (n: number, next?: string) => next === undefined ? Math.max(n - 1, 0) : overlap(n);
const lists = ["leaves", "spent", "records"] as const;

function matches(old: Frame, of: Of & History, range: Reply["recordPrefix"], next: string | undefined) {
  if (of.account !== old.header.account || of.asset !== old.header.asset || of.pool !== old.header.pool
    || of.recordsWhole !== old.header.recordsWhole || next !== range?.skipped) return false;
  if (range && range.count !== overlap(old.end[2]) + of.records.length) return false;
  return lists.every((name, i) => {
    const from = start(old.end[i]!, next);
    for (let j = from; j < old.end[i]!; j++) {
      if (JSON.stringify(old.data[name][j]) !== JSON.stringify(of[name][j - from])) return false;
    }
    return true;
  });
}

export async function readState(url: string, get: (path: string) => Promise<Reply>): Promise<NodeState> {
  let old = latest.get(url);
  // A partial archive can gain records in the middle as missing batches arrive.
  if (old?.header.recordsWhole === false) old = undefined;
  let state = await get(old ? "/state?" + lists.map((k, i) => k + "=" + start(old!.end[i]!, old!.next)).join("&") : "/state");
  if (old && state.of && (latest.get(url) !== old || !matches(old, state.of as Of & History, state.recordPrefix, old.next))) {
    old = undefined;
    state = await get("/state");
  }
  if (!state.of) { latest.delete(url); return state; }
  const { leaves, spent, records, ...header } = state.of as Of & History;
  if (!Array.isArray(leaves) || !Array.isArray(spent) || !Array.isArray(records)) throw new Error("Incomplete payment history.");
  const data = old?.data ?? { leaves: [], spent: [], records: [] };
  const append = <T>(list: T[], tail: T[]) => {
    for (let i = list.length - start(list.length, old?.next); i < tail.length; i++) list.push(Object.freeze(tail[i]!));
  };
  append(data.leaves, leaves);
  append(data.spent, spent);
  append(data.records, records);
  const end: Counts = [data.leaves.length, data.spent.length, data.records.length];
  const frame = { data, end, header, next: state.recordPrefix?.next };
  // Preserve each older snapshot even after the next poll. Materialize a
  // whole array only for a consumer that actually asks for one.
  const of = { ...header } as Of;
  lists.forEach((name, i) => {
    let value: readonly unknown[] | undefined;
    Object.defineProperty(of, name, { enumerable: true, get: () => value ??= Object.freeze(data[name].slice(0, end[i])) });
  });
  Object.freeze(of);
  frames.set(of, frame);
  latest.set(url, frame);
  return { ...state, of };
}

export type Resume = { from: Counts; prefix: string | null };

/** Each worker (or local module) acknowledges a particular snapshot. The
 * digest comes from the module, independently of the node's archive hint. */
export class RecordCursor {
  #last: { frame: Frame; digest: string } | undefined;

  prepare(of: Record<string, unknown>, reset = false) {
    const frame = frames.get(of);
    if (!frame) return;
    const { data, end, header } = frame, last = this.#last;
    const reuse = !reset && last?.frame.data === data && last.frame.end.every((n, i) => n <= end[i]!);
    const from: Counts = reuse ? [overlap(last.frame.end[0]), overlap(last.frame.end[1]), overlap(last.frame.end[2])] : [0, 0, 0];
    return {
      of: { ...header, leaves: data.leaves.slice(from[0], end[0]), spent: data.spent.slice(from[1], end[1]), records: data.records.slice(from[2], end[2]) },
      sync: { from, prefix: reuse ? last.digest : null },
      accept: (digest: string) => { this.#last = { frame, digest }; },
    };
  }
}
