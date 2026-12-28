// SPDX-License-Identifier: AGPL-3.0-or-later
// Read markets::shared::view under the same light header as the account.
// This checks one certified snapshot. Only the settled tape proves a fill.
import type { Core } from "./core.ts";
import type { Markets, Node, NodeState } from "./node.ts";
import { offerReturns } from "./book-receipt.ts";
import { compressStep as h, stepBoundKey, stepChain, stepHomeOf, stepWord as word } from "./polytope.ts";
import { hex, Reader, unhex } from "./wire.ts";

const LIMIT = 1n << 62n, MAX = (1n << 64n) - 1n, CAPACITY = 256, TAG = 0x31626f6c63647373n;
// Descriptor::digest of verifier/lob-shared/verifier.desc (SHA-256
// 883529952460e0d57648502287fc5a61eecd602e5e176d368333a51541ca69e0).
// The asset and fee are bound even when the account holds only lamports.
const shape = unhex("0adf062327611637ce992045092d098e4f9030d99dee268d97aec48f4b6409e7");
type Book = Markets["books"][number] & {
  minQuote?: string; minBase?: string; capacity?: number; ordersRoot?: string; fillsRoot?: string;
  reserves?: { lamports: string; tokens: string; fees: string; withheld: string };
};
type Slot = Book["slots"][number] & { postingNonce?: string };
type Shown = { seq: string; under: string | null; commitment: string | null; lamports: string; asset: string; tokens: string };
const invalid = "The shared book does not match its account. Refresh before signing.";
function check(ok: unknown): asserts ok {
  if (!ok) throw new Error(invalid);
}
function number(s: unknown, max = LIMIT - 1n) {
  check(typeof s === "string" && /^(0|[1-9][0-9]{0,19})$/.test(s) && BigInt(s) <= max);
  return BigInt(s);
}

type Best = readonly [bigint, bigint];
const absent: Best = [MAX, MAX];
type Branch = { ask: Best; bid: Best; orders: Uint8Array; fills: Uint8Array };
function best(n: Branch) { return word(...n.ask, ...n.bid); }
function earlier(a: Best, b: Best) {
  return a[0] < b[0] || (a[0] === b[0] && a[1] < b[1]) ? a : b;
}
function fork(l: Branch, r: Branch): Branch {
  return { ask: earlier(l.ask, r.ask), bid: earlier(l.bid, r.bid),
    orders: h(h(best(l), l.orders), h(best(r), r.orders)), fills: h(l.fills, r.fills) };
}

// Reuse each all-free subtree. A free leaf still hashes its owner and order.
const empty: Branch[] = [];
function free(height: number): Branch {
  if (!empty[0]) empty.push({ ask: absent, bid: absent, orders: h(word(), word()), fills: word() });
  while (empty.length <= height) {
    const n = empty.at(-1)!;
    empty.push(fork(n, n));
  }
  return empty[height]!;
}
function bind(reserves: Uint8Array, next: bigint, quote: bigint, base: bigint, root: Branch) {
  return stepChain(reserves, word(next, quote, base, TAG), best(root), root.orders, root.fills);
}

/** markets::shared::home, including the initial commitment. There is no
 * account to open for the first offer. This does not prove its absence. */
export function sharedTerms(m: Markets, address: string) {
  const asset = number(m.asset, MAX), fee = number(m.feeParts, 10000n);
  const quote = number(m.sharedMinimum?.quote), base = number(m.sharedMinimum?.base);
  check(asset && quote && base && address !== m.clmm?.address);
  const vk = stepBoundKey(shape, word(fee, LIMIT), asset);
  check(address === hex(stepHomeOf(vk, bind(word(), 0n, quote, base, free(8)))));
  return { under: hex(vk), quote, base };
}

export function hasOpening(b: Book) {
  return !!b.reserves && Array.isArray(b.slots) && b.slots.length === CAPACITY &&
    b.slots.every((s: Slot) => s && (!s.maker || s.postingNonce !== undefined));
}

/** fission_lob::shared::{Book::ok, Receipt::node, Book::bind} and the
 * canonical redundant fields of open_view. Never compact by order number. */
export function readSharedBook(m: Markets, address: string, a: Shown) {
  const rows = m.books.filter(b => b.address === address);
  const b: Book | undefined = rows[0];
  check(rows.length === 1 && b?.shared === true && !m.openSharedBook && m.books.filter(x => x.shared).length === 1);
  if (!hasOpening(b)) throw new Error("This node cannot open the shared book. Use a node with reserves and posting nonces.");
  const { under, quote, base } = sharedTerms(m, address);
  check(a.under === under && b.minQuote === String(quote) && b.minBase === String(base));
  check(b.house === false && b.takersOnly === false && b.l1Proved === true && b.proofMode === "l1_proof" &&
    Object.keys(b).length === 16 && b.batchStepLimit === 3 && b.capacity === CAPACITY && Array.isArray(b.makers) && b.makers.length <= CAPACITY);
  const next = number(b.nextOrderId) - 1n;
  check(next >= 0n);
  const p = b.reserves!, cash = number(p.lamports), tokens = number(p.tokens);
  const fees = number(p.fees), withheld = number(p.withheld);
  check(Object.keys(p).length === 4 && cash + fees < LIMIT && tokens + withheld < LIMIT && a.lamports === String(cash + fees) &&
    a.tokens === String(tokens + withheld) && (a.asset === m.asset || (a.asset === "0" && a.tokens === "0")));

  const ids = new Set<bigint>(), owners = new Map<string, number>();
  let locked = 0n, held = 0n;
  let level = b.slots.map((s: Slot): Branch => {
    check(Number.isSafeInteger(s.maker) && s.maker >= 0 && s.maker <= b.makers.length && typeof s.ask === "boolean");
    const id = number(s.orderId), price = number(s.price), qty = number(s.qty), owed = number(s.owed), seq = number(s.seq);
    if (!s.maker) {
      check(!id && !price && !qty && !owed && !seq && !s.ask && !("postingNonce" in s) && Object.keys(s).length === 7);
      return free(0);
    }
    const owner = b.makers[s.maker - 1];
    check(typeof owner === "string" && /^[0-9a-f]{64}$/.test(owner));
    if (!owners.has(owner)) owners.set(owner, owners.size + 1);
    check(owners.get(owner) === s.maker && Object.keys(s).length === 8);
    check(price && (qty || owed) && seq < next && id === seq + 1n && !ids.has(id));
    ids.add(id);
    const due = offerReturns(s);
    locked += due.cash;
    held += due.tokens;
    const priority = seq * 2n + BigInt(s.ask);
    return { ask: s.ask && qty ? [price, priority] : absent, bid: !s.ask && qty ? [MAX - price, priority] : absent,
      orders: h(unhex(owner), word(id, price, qty, priority)), fills: word(owed, number(s.postingNonce, MAX)) };
  });
  check(owners.size === b.makers.length && locked <= cash && held <= tokens);
  for (let height = 0; level.length > 1; height++) {
    const up: Branch[] = [];
    for (let i = 0; i < level.length; i += 2) {
      const l = level[i]!, r = level[i + 1]!;
      up.push(l === free(height) && r === l ? free(height + 1) : fork(l, r));
    }
    level = up;
  }
  const root = level[0]!;
  check(MAX - root.bid[0] < root.ask[0] && b.ordersRoot === hex(root.orders) && b.fillsRoot === hex(root.fills));
  const commitment = bind(word(cash, tokens, fees, withheld), next, quote, base, root);
  check(a.commitment === hex(commitment) + "00".repeat(18));
  return b;
}

export async function verifySharedBook(core: Pick<Core, "call">, anchor: string, node: Pick<Node, "account">,
  state: NodeState, m: Markets, address: string) {
  check(state.slot === m.slot && (!state.of || state.of.asset === m.asset));
  const a = await node.account(address);
  const opening = a?.escape?.self ?? a?.escape?.signer ?? a?.escape?.one_time ?? a?.escape?.owner;
  check(a?.package_hex && opening && a.owner_hex === null);
  const bytes = unhex(a.package_hex);
  const header = core.call<{ postState: string; seq: string }>({ verifyLight: { anchor } }, bytes);
  check(header.postState === state.commitment && String(number(header.seq, MAX) + 1n) === state.batches);
  const shown = core.call<Shown>({ verifyAccount: { anchor, account: { address, opening, held: null } } }, bytes);
  // wind_out::account_at binds the ledger slot inside this exact opening.
  // Skip the escape kind, done and registry roots, vault and fees.
  const r = new Reader(opening);
  r.take(1 + 64 + 16);
  check(String(r.u64()) === state.slot && shown.seq === header.seq);
  return readSharedBook(m, address, shown);
}

