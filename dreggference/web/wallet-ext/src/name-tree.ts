// SPDX-License-Identifier: AGPL-3.0-or-later
// Names under names, and receipts of look-ups, as `names-wasm` (`tree.rs`) says them. A number of 64 bits is a decimal string.

/** What a name's record has: where it is paid, who is under it, and what it opens. `allowed` is what the path that led to the record allows there, "0" for nothing. */
export type Slot = { allowed: string } & (
  | { slot: "pay"; address: string; detectionTag: string; pool: string }
  | { slot: "custody"; charter: string; digest: string }
  | { slot: "chain"; chain: string; scheme: string; address: string; verifier: string }
  | { slot: "agent"; agent: string; verifier: string; operations: string }
  | { slot: "guard"; commitment: string }
  | { slot: "mount"; segment: string; child: string; path: string; operations: string });
/** A slot that an owner writes into a record. The payment address and the two addresses on this ledger and on Solana are the wallet's to write. */
export type Written = Slot extends infer S ? S extends { slot: "pay" } ? never : Omit<S, "allowed"> : never;
export type Place = {
  /** The original registration row, omitted by older readers. The directory clock is separate. */
  slotIndex?: string;
  key: string; mode: number; owner: string; sequence: string; expiry: string; authority: string; slots: Slot[];
  /** The addresses that the path allows. */
  solana: string | null; account: string | null; payment: string | null;
};
export type Ended = { at: number; why: "absent" | "lapsed" | "unreadable" | "noMount" | "notAllowed" };
export type Walked = { step: "walked" } & ({ /** Who owns the name that the path begins with. */ root: string; place: Place; end: Slot | null; ended?: undefined;
  /** Of a handle by itself: what its owner calls themselves, what the user calls them, and why not to go by what the user saved. */
  edgeLabel?: string | null; petname?: string | null; warning?: string | null } | { ended: Ended; place?: undefined });

/** What a look-up is of: a handle, or a path of an owner's own, then the children to go through, and the slot. */
export type Asked = { root: { handle: string } | { owner: string; path: string }; path: string[]; slot: string };
/** A look-up that somebody can be shown: under the state after `batch`. */
export type Shown = { batch: string; bytes: Uint8Array };

export type CheckedMount = Pick<Place, "owner" | "key" | "sequence" | "expiry" | "authority"> &
  Pick<Extract<Slot, { slot: "mount" }>, "segment" | "child" | "path" | "operations">;

export type CheckedReceipt = {
  instance: string; batch: string; header: string; state: string; directorySlot: string;
  name: { key: string } | { owner: string; path: string } | { handle: string } | { origin: string; handle: string };
  path: string[]; slot: string;
  /** Only on a completed path. Older readers return just the effective final authority. */
  mounts?: CheckedMount[];
  place?: Place; end?: Slot | null; ended?: Ended;
  /** Of a key alone: its entry, or that it has none. */
  entry?: { owner: string; sequence: string; expiry: string; sealed: string } | null;
};

const SLOTS = ["pay", "custody", "agent", "guard", "sol", "account", "evm"];
const LABEL = /^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?$/;
export const isSlotName = (s: string) => SLOTS.includes(s);
export const isLabel = (s: string) => LABEL.test(s);

/** `@org/team/alice/pay`: the last segment is a slot if it is a slot's name, for no child has one of those. */
export function asked(owner: string, segments: string[]): Asked {
  const last = segments.at(-1), slot = last !== undefined && isSlotName(last) ? last : "", path = slot ? segments.slice(0, -1) : segments;
  if (/^[0-9a-f]{64}$/.test(owner)) {
    if (!path.length) throw new Error("Write the path of the owner's record after the owner.");
    return { root: { owner, path: path[0]! }, path: path.slice(1), slot };
  }
  return { root: { handle: owner }, path, slot };
}

/** The name that a path begins with, and each segment after it. */
export const frontAndPath = (a: Asked) => ["handle" in a.root ? a.root.handle : a.root.owner + "/" + a.root.path, ...a.path];
export const nameOf = (a: Asked) => frontAndPath(a).join("/");

/** Why a path of `names` (the first, then each segment) ends. */
export function why(names: readonly string[], e: Ended): string {
  const upTo = "@" + names.slice(0, e.at + 1).join("/"), before = "@" + names.slice(0, e.at).join("/");
  switch (e.why) {
    case "absent": return e.at ? before + " has “" + names[e.at] + "”, who has no record in the directory." : "Nobody has " + upTo + ".";
    case "lapsed": return "The lease of " + upTo + " is over.";
    case "unreadable": return "The record of " + upTo + " does not read. Its owner sealed it wrongly.";
    case "noMount": return before + " has nobody at “" + names[e.at] + "”.";
    case "notAllowed": return before + " does not let anybody through to “" + names[e.at] + "”.";
  }
}

// --- What a parent lets through ---

/** Bit 63 less the kind of a slot (Lean `PanZk.Authmesh.Decision.routeRight`). The 58 bits below are the operations of an agent's port. */
export const RIGHTS = { pay: 1n << 63n, custody: 1n << 62n, chain: 1n << 61n, agent: 1n << 60n, guard: 1n << 59n, mount: 1n << 58n } as const;
export type Right = keyof typeof RIGHTS;
export const OPERATIONS = (1n << 58n) - 1n;
/** A mask with these rights. Whoever may use an agent's port may use what the port itself allows. */
export const mask = (rights: Iterable<Right>): string => { let m = 0n; for (const r of rights) m |= RIGHTS[r] | (r === "agent" ? OPERATIONS : 0n); return String(m); };
export const rightsOf = (m: string): Right[] => (Object.keys(RIGHTS) as Right[]).filter(r => (BigInt(m) & RIGHTS[r]) !== 0n);

const written = (s: Slot): Written[] => { if (s.slot === "pay") return []; const { allowed: _, ...w } = s; return [w as Written]; };
/** What an owner keeps of a record when it is written again: all but what the wallet writes itself. */
export const keeps = (p: Place): Written[] => p.slots.filter(s => !(s.slot === "chain" && s.chain === "501" && (s.scheme === "1" || s.scheme === "2"))).flatMap(written);

/** `@<64 hex>/<path>`, as the child's owner gives it. */
export function childOf(address: string): { child: string; path: string } {
  const m = /^@?([0-9a-f]{64})\/([a-z0-9/-]{1,255})$/.exec(address.trim().toLowerCase());
  if (!m || !m[2]!.split("/").every(isLabel)) throw new Error("Paste the owner path that the child's owner has from registering it: @ and 64 digits, then /name.");
  return { child: m[1]!, path: m[2]! };
}
