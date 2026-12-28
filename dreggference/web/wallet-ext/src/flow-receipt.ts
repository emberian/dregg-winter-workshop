// SPDX-License-Identifier: AGPL-3.0-or-later
// The signing wallet keeps just the approval and public spend statement after
// acknowledgement. Neither the receipt id nor an order selector leaves it.
import type { Core } from "./core.ts";
import type { Network } from "./wallet.ts";
import { Node, Solana, behindRelays } from "./node.ts";
import { base58, unhex } from "./wire.ts";

export type Terms = {
  sell: boolean; amount: string; least: string; until: string; to?: string;
  tradeNow: boolean; useKeeper: boolean; collectForMe: boolean; recursiveSpend?: boolean;
};
export type SavedFlow = {
  pins: Record<string, unknown>; account: string; before: number; statement: string;
  order: Terms; shown: string; two: boolean; fee: string; pendingKey: string; keeperPin?: string;
};
type Credit = { commitment: string; amount: string; spent: boolean | null };
export type FlowOutcome = {
  state: "unspent" | "ambiguous" | "entitled" | "credited";
  intent: string; asset: string; debit: string; fee: string;
  change: Credit | null; money: Credit | null; goods: Credit | null;
  settlements: string; certifiedNext: string; consumed: string; root: string;
};

export async function readFlow(core: Core, n: Network, saved: SavedFlow): Promise<FlowOutcome> {
  const { pins, account, order, statement, shown, two, fee, before } = saved;
  if (!/^[0-9a-f]{384}$/.test(statement) || !/^[0-9a-f]{100}$/.test(shown) || !Number.isSafeInteger(before))
    throw new Error("This order has no complete local spend statement.");
  // Keep the original step instance and market through rotation. The network
  // can advance its keys, but cannot redirect this reading to a different vault.
  if (n.vault !== pins.vault || n.bridge !== pins.bridge || n.anchor !== pins.anchor)
    throw new Error("Return to the original vault and committee anchor.");
  // A fallback through the front would ask the same party to supply both
  // answers. A list of available relays can accompany a direct connection.
  // Never bypass a configured gateway, active local relay or mirror set.
  if (n.onionGateway || n.relays?.gateway || n.syncMirrors?.length || new URL(n.rpc).origin === new URL(n.sequencer).origin ||
      await behindRelays(n.sequencer)) throw new Error("An independent Solana RPC is required.");
  const node = new Node(n.sequencer);
  const [s, b] = await Promise.all([node.state(), node.buckets("0")]);
  const { flowReserve } = s as typeof s & { flowReserve?: [string, string] };
  if (s.of?.account !== account || !b.account?.escape?.self || !s.light || !s.flowPendingBase || !s.pendingFlowSettles)
    throw new Error("Missing shielded account evidence.");
  const head = (pkg: string) => core.call<{ digest: string; postState: string; seq: string }>({ verifyLight: { anchor: pins.anchor } }, unhex(pkg));
  const tip = head(s.light);
  if (tip.digest !== head(b.account.package_hex).digest || tip.postState !== s.commitment || BigInt(tip.seq) + 1n !== BigInt(s.batches))
    throw new Error("The account and state are from different headers.");
  const vault = await new Solana(n.rpc).account(base58(n.vault), "finalized");
  if (!vault || vault.owner !== base58(n.bridge)) throw new Error("The pinned vault did not open on Solana.");
  const proof = { account: { address: account, opening: b.account.escape.self, held: null }, package: b.account.package_hex,
    notes: b.notes_hex, base: s.flowPendingBase, entries: s.pendingFlowSettles };
  return core.call<FlowOutcome>({ readFlow: { pins, receipt: {
    order: { ...order, of: s.of }, statement, shown, two, fee, before, proof, reserve: flowReserve,
  } } }, vault.data);
}

export function describeFlow(r: FlowOutcome, { sell, to }: Terms): string {
  const at = "At " + r.settlements + " finalized vault settlements";
  if (r.state === "unspent") return "Solana had finalized " + r.settlements + " batches, and none of them has this order. A later one may. Do not send it again.";
  if (r.state === "ambiguous" && !r.change) return at + ", the evidence did not match a complete order outcome. Do not resubmit.";
  const units = (goods: boolean) => goods ? " units of asset " + r.asset : " lamports";
  const note = (x: Credit, goods: boolean) => x.amount + units(goods) + (x.spent ? " (later spent)" : "");
  const spent = at + ", inputs of " + r.debit + units(sell) + " were spent. Approved clearing fee " + r.fee + " lamports. Change " + note(r.change!, sell) + ". ";
  if (r.state === "ambiguous") return spent + "The evidence does not establish both payouts. Do not resubmit.";
  const pair = note(r.money!, false) + " and " + note(r.goods!, true);
  const who = to ? "the approved recipient" : "your wallet";
  return spent + (r.state === "entitled" ? "Waiting for collection of " + pair + " for " + who + "." :
    "Credited " + pair + " to " + who + ".");
}
