// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Core, Review } from "./core.ts";
import { Solana } from "./node.ts";
import type { Opening, Turn, Wallet } from "./port.ts";
import type { Network, Store } from "./wallet.ts";
import { base58, concat, hex, unhex } from "./wire.ts";

export type Exit = Wallet & {
  state: Opening; vault: string; root: string; inbox: string; opening: string; signatures: Turn["signatures"];
};
export type Check = { account: string; commitment: string; nonce: string; lamports: string; message: string; payload: string };
export type PortRequest = { exit: Exit; device: string; payer: string };

export function receiptNetwork(n: Network | undefined) {
  if (!n?.escape?.circuit || n.escape.direct || n.escape.verifier === n.bridge)
    throw new Error("This network has no pinned escape receipt verifier.");
  return { ...n, escape: { ...n.escape, circuit: n.escape.circuit } };
}

/** Fetch independently in the wallet, even when the page already read it.
 * The node and the handoff have no say in the final vault bytes. */
export async function portVault(n: Network): Promise<Uint8Array> {
  const { value } = await new Solana(n.rpc).ask<{ value: { owner: string; data: [string, string] } | null }>(
    "getAccountInfo", base58(n.vault), { commitment: "finalized", encoding: "base64" });
  if (!value || value.owner !== base58(n.bridge) || value.data[1] !== "base64")
    throw new Error("The pinned bridge does not own this vault on Solana.");
  return Uint8Array.from(atob(value.data[0]), c => c.charCodeAt(0));
}

/** What the receipt program pays now, of the recorded balance: what it issued a receipt for before (`SSQETAKN`), or the balance
 * without what its count of this account has (`SSQECNT0`), which the turns of one or two devices are on too. */
export function portLeft(balance: string, share: Uint8Array | undefined, count: Uint8Array | undefined): string {
  const word = (d: Uint8Array, at: number) => new DataView(d.buffer, d.byteOffset, d.byteLength).getBigUint64(at, true);
  const is = (d: Uint8Array, size: number, tag: string) => {
    if (d.length !== size || new TextDecoder().decode(d.subarray(0, 8)) !== tag) throw new Error("The receipt program keeps something else for this wallet.");
  };
  if (share?.length) { is(share, 48, "SSQETAKN"); return String(word(share, 40)); }
  if (!count?.length) return balance;
  is(count, 16, "SSQECNT0");
  const left = BigInt(balance) - word(count, 8);
  if (left < 0n) throw new Error("The receipt program counts more than this wallet had.");
  return String(left);
}

/** An old deployment has the same circuit ID. Check the receipt handler
 * before a permanent freeze or a signature. The only possible result of
 * this unsigned simulation on a compatible program is its shape error.
 * The funded address is for simulation only. It grants no authority. */
export async function requirePortHandler(network: Network, payer: string): Promise<void> {
  if (typeof payer !== "string" || !/^[0-9a-f]{64}$/.test(payer)) throw new Error("Choose a funded fee payer.");
  const n = receiptNetwork(network), rpc = new Solana(n.rpc);
  // Legacy transaction. One blank signature, two keys, one instruction
  // to the pinned receipt program with payer and only the opcode.
  const wire = concat([Uint8Array.of(1), new Uint8Array(64), Uint8Array.of(1, 0, 1, 2),
    unhex(payer), unhex(n.escape.verifier), new Uint8Array(32), Uint8Array.of(1, 1, 1, 0, 1, 39)]);
  const { value } = await rpc.ask<{ value: { err: unknown } }>("simulateTransaction", btoa(String.fromCharCode(...wire)),
    { encoding: "base64", sigVerify: false, replaceRecentBlockhash: true, commitment: "finalized" });
  // Solana RPC returns JSON. The workshop's local LiteSVM RPC uses Debug.
  const refused = (code: number) => value.err === `InstructionError(0, Custom(${code}))` ||
    JSON.stringify(value.err) === JSON.stringify({ InstructionError: [0, { Custom: code }] });
  if (refused(9)) throw new Error("This receipt program predates three-device withdrawals. Nothing was signed.");
  if (!refused(1411)) throw new Error("Could not confirm three-device withdrawal support. Check that the fee payer has SOL and try again.");
}

const LAST = "1023"; // ledger_run::LAST_KEY, never a live turn or a change of keys
type Log = Record<string, Record<string, string>>;

/** Run before review, then again under the same Web Lock as every other
 * writer of 'signed'. A failed write cannot reach authorize. If the worker
 * dies between reservation and signing only the same digest can resume. */
export async function preparePortExit(
  core: Core, store: Store, net: Network | undefined, pins: Record<string, unknown>, input: PortRequest, current: () => Promise<void>, approved?: string,
) {
  const n = receiptNetwork(net), { device, exit } = input;
  if (n.vault !== pins.vault || n.bridge !== pins.bridge || n.escape.verifier !== pins.escape || exit.vault !== n.vault)
    throw new Error("The pinned vault changed. Review the withdrawal again.");
  if (typeof device !== "string" || !/^[0-9a-f]{64}$/.test(device)) throw new Error("Invalid device key.");
  const at = n.vault + "/" + device;
  const [vaultData, trees, log] = await Promise.all([
    portVault(n), store.get("devices") as Promise<Record<string, string> | undefined>, store.get("signed") as Promise<Log | undefined>,
  ]);
  const tree = trees?.[at], uses = log?.[at];
  if (!tree || !log || !uses || typeof uses !== "object" || Array.isArray(uses))
    throw new Error("This device needs its original tree and signing history. A recovery code alone cannot restore them.");
  if (core.call({ portDevice: { vault: n.vault, tree } }) !== device) throw new Error("This device key belongs to another wallet.");
  const portExit = { device, exit, tree, signed: Object.entries(uses), vaultData: hex(vaultData), circuit: n.escape.circuit };
  const review = core.call<Review>({ review: { request: { portExit }, pins } });
  if (review.refused !== null) throw new Error(review.refused);
  await requirePortHandler(n, input.payer);
  if (approved !== undefined) {
    if (review.shown !== approved || !/^[0-9a-f]{64}0{36}$/.test(approved)) throw new Error("The withdrawal changed after review.");
    const digest = approved.slice(0, 64);
    if (uses[LAST] !== undefined && uses[LAST] !== digest) throw new Error("This device already reserved a different withdrawal.");
    await current();
    uses[LAST] = digest;
    await store.set("signed", log);
    portExit.signed = Object.entries(uses);
  }
  return { portExit, review };
}
