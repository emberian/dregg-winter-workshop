// SPDX-License-Identifier: AGPL-3.0-or-later
// A local recipient's first NoteBox credit. The escrow, billing signature,
// source amount and deadline are outside the ledger's landing statement.
import type { Chain, Checked } from "../chain.ts";
import type { Session } from "../session.ts";
import type { Person } from "./naming_book.ts";
import type { CheckedReceipt } from "../../wallet-ext/src/name-tree.ts";
import type { Step } from "../../wallet-ext/src/tape.ts";
import type { PageStore } from "../../wallet-ext/src/page-records.ts";
import type { Network } from "../../wallet-ext/src/wallet.ts";
import { snapshotMethod } from "../../wallet-ext/src/readiness.ts";
import { behindRelays, Solana } from "../../wallet-ext/src/node.ts";
import { base58, encode, hex, unhex } from "../../wallet-ext/src/wire.ts";
import { firstLanding, namedInvoice, type DiscoveryRecord, type InvoiceRequest, type NamedCrosschainInvoice } from "./named_invoice.ts";

const list = "note-box-receipts-v1";
type Terms = Omit<InvoiceRequest, "amount" | "lamports" | "fee" | "expiry" | "minRecordSeq"> &
  Record<"amount" | "lamports" | "fee" | "expiry" | "minRecordSeq", string>;
type Pin = Pick<Network, "bridge" | "vault" | "anchor" | "instance" | "chain" | "rpc">;
export type Tracked = {
  network: Pin; holder: string; request: Terms; message: string; record: DiscoveryRecord;
  directoryKey: string; lease: string; after: string;
};

export function track(n: Network, holder: string, request: InvoiceRequest, record: DiscoveryRecord,
  bill: NamedCrosschainInvoice, person: Person): Tracked {
  const { bridge, vault, anchor, instance, chain, rpc } = n;
  if (!n.proved || !person.place || !person.receipt || request.name.toLowerCase() !== "@" + person.name ||
      request.owner !== person.owner || person.warning || person.slot || !person.payment || person.changes !== String(request.minRecordSeq))
    throw new Error("Use a new preview for a verified public handle on a proof network.");
  return { network: { bridge, vault, anchor, instance, chain, rpc }, holder, request: encode(request) as Terms,
    record, message: hex(bill.message), directoryKey: person.place.key, lease: person.place.expiry, after: person.receipt.batch };
}

/** The directory's actual key comes from its checked receipt. The billing
 * protocol also has a name key. They are not interchangeable. */
export function reopen(t: Tracked, n: Network, holder: string, person: Person, checked: CheckedReceipt, digest: string) {
  const r = t.request, place = checked.place;
  if (holder !== t.holder || !n.proved || Object.entries(t.network).some(([k, v]) => n[k as keyof Pin] !== v) ||
      r.route.program !== n.bridge || r.route.vault !== n.vault || checked.instance !== n.instance || checked.header !== digest ||
      checked.batch !== person.receipt?.batch || BigInt(checked.batch) < BigInt(t.after))
    throw new Error("Return to the wallet, network and directory of the original request.");
  if (!place || checked.ended || !("handle" in checked.name) || "origin" in checked.name || checked.path.length ||
      checked.slot || place.mode !== 2 || place.key !== t.directoryKey || place.expiry !== t.lease ||
      checked.name.handle !== person.name || "@" + person.name !== r.name.toLowerCase() || person.warning ||
      place.owner !== r.owner || person.owner !== r.owner || place.sequence !== r.minRecordSeq || person.changes !== place.sequence ||
      !person.payment || place.payment !== person.payment ||
      !place.slots.some(s => s.slot === "pay" && s.address === person.payment && s.pool === r.route.notes))
    throw new Error("The directory no longer verifies this handle, owner and payment address.");
  // Historical credits remain readable after the source order expires.
  const bill = namedInvoice({ ...r, amount: BigInt(r.amount), lamports: BigInt(r.lamports), fee: BigInt(r.fee),
    expiry: BigInt(r.expiry), minRecordSeq: BigInt(r.minRecordSeq) }, person.payment, t.record, 0n);
  if (hex(bill.message) !== t.message) throw new Error("The saved invoice terms or payment address changed.");
  return bill;
}

type Landing = ReturnType<typeof firstLanding>;
export function checkLanding(batch: Step[], expected: Landing, bill: NamedCrosschainInvoice) {
  const matching = batch.filter(t => t.digest === expected.tx);
  const tx = matching[0], [box, notes, fee] = tx?.items ?? [];
  if (!tx || matching.length !== 1 || tx.salt !== expected.salt || tx.items.length !== 3 ||
      box?.is !== "leg" || box.account !== expected.box || box.key !== expected.vk || box.nonce !== 0n ||
      box.floor !== null || box.signed || box.lamports !== -bill.plan.lamports || box.amount !== 0n || box.asset !== "0" ||
      notes?.is !== "leg" || notes.signed || notes.account !== expected.notes || notes.lamports !== bill.lamports ||
      notes.amount !== 0n || notes.asset !== "0" || fee?.is !== "fee" || fee.lamports !== bill.fee)
    throw new Error("This batch does not show the first landing of this exact note and fee.");
}

// Record and leaf positions are discovery hints only. The paired program
// establishes the shield, the wallet establishes who can open it.
export function published(of: { account: string; records: unknown[]; leaves?: unknown }, expected: Landing, r: DiscoveryRecord) {
  const leaves = of.leaves;
  const rows = of.records.filter((x): x is DiscoveryRecord & { leafIndex: string; sealed: unknown } =>
    !!x && typeof x === "object" && "commitment" in x && x.commitment === r.commitment);
  const row = rows[0];
  if (of.account !== expected.notes || !Array.isArray(leaves) || rows.length !== 1 || !row ||
      row.sealed !== null || row.body !== r.body || row.ciphertext !== r.ciphertext ||
      !/^(0|[1-9]\d*)$/.test(row.leafIndex) || leaves.indexOf(r.commitment) !== Number(row.leafIndex) ||
      leaves.lastIndexOf(r.commitment) !== Number(row.leafIndex))
    throw new Error("No unique regular discovery record and leaf for this note.");
  return row;
}

export async function owned(session: Pick<Session, "scanNotes">, payment: string, t: Tracked, scope: string, leafIndex: string) {
  const { commitment, ciphertext, body } = t.record;
  // wallet.wasm writes camelCase, including for the raw scan feature.
  const found: readonly unknown[] = await session.scanNotes([{ commitment, ciphertext, body, leafIndex, sealed: null }], scope);
  const note = found[0] as { commitment: string; ownerRoot: string; asset: string; amount: string; leafIndex: string } | undefined;
  if (found.length !== 1 || !note || note.commitment !== commitment || note.ownerRoot !== payment.slice(-64) ||
      note.asset !== "00".repeat(32) || note.amount !== t.request.lamports || note.leafIndex !== leafIndex)
    throw new Error("This wallet cannot open the requested native note for that payment address.");
}

export async function tracked(store: PageStore): Promise<Tracked[]> {
  return (await store.get(list) ?? []) as Tracked[];
}
export async function remember(store: PageStore, t: Tracked) {
  const previous = await tracked(store);
  if (previous.some(p => p.record.commitment === t.record.commitment || p.request.nullifier === t.request.nullifier))
    throw new Error("Already saved. Check the original request.");
  await store.set(list, [t, ...previous]);
  if (!(await tracked(store)).some(p => p.message === t.message)) throw new Error("Could not save this request.");
}

export const RECENT_BATCHES = 128;

// Read only public batches by number. Never send a billing digest, note
// opening or transaction id to an index. A hit still needs the two legs,
// the original recipient, box opening and the finalized vault below.
export async function recentLanding(head: Checked, after: bigint, expected: Landing,
  read: (seq: number) => Promise<Checked>, current: () => void) {
  if (!Number.isSafeInteger(head.seq) || BigInt(head.seq) <= after)
    throw new Error("No newer batch to check yet. Try again after the payment lands.");
  const first = Math.max(head.seq - RECENT_BATCHES + 1, Number(after + 1n));
  let batch = head;
  for (;;) {
    current();
    if (batch.steps.some(step => step.digest === expected.tx)) return batch;
    if (batch.seq === first) break;
    const older = await read(batch.seq - 1);
    if (older.seq !== batch.seq - 1 || older.header.instance !== head.header.instance ||
        older.header.postState !== batch.header.prevState)
      throw new Error("The landing and finalized state are on different histories.");
    batch = older;
  }
  throw new Error("No matching credit found in batches " + first + "–" + head.seq +
    ". Try again later. Older credits require the exact batch and retained vault history.");
}

export async function checkCredit(session: Session, chain: Chain, t: Tracked, selected: number | undefined,
  trustedRpc: string, stillHere: () => boolean = () => true) {
  const ledger = session.ledger(), wallet = ledger.wallet, n = await wallet.network(), holder = session.me()?.address;
  const current = () => {
    if (!stillHere()) throw new Error("The request changed. Check again.");
    if (!n || session.elsewhere() || session.ledger() !== ledger || session.me()?.address !== holder || chain.network()?.anchor !== n.anchor ||
        chain.network()?.vault !== n.vault || holder !== t.holder) throw new Error("Wallet or network changed.");
  };
  current();
  if (!n || !holder || (selected !== undefined && (!Number.isSafeInteger(selected) || BigInt(selected) <= BigInt(t.after))))
    throw new Error("Enter the landing batch after the request was made.");
  if (trustedRpc.replace(/\/+$/, "") !== n.rpc || n.onionGateway || n.relays?.gateway || n.syncMirrors?.length || new URL(n.rpc).origin === new URL(chain.url()).origin ||
      new URL(n.rpc).origin === new URL(n.sequencer).origin || await behindRelays(chain.url()) || await behindRelays(n.sequencer))
    throw new Error("This check requires an independent, direct Solana RPC.");
  const person = await session.find(t.request.name);
  if (!person?.receipt || !person.payment) throw new Error("No verified recipient.");
  const head = await chain.batch(Number(person.receipt.batch));
  const receipt = await session.checkReceipt(head.raw.header_hex, person.receipt.bytes);
  const bill = reopen(t, n, holder, person, receipt, head.digest), expected = firstLanding(bill, n.instance);
  current();
  if (head.header.instance !== n.vault || head.seq !== Number(person.receipt.batch) ||
      (selected !== undefined && selected > head.seq)) throw new Error("Wrong landing header.");
  const finalized = async () => {
    const vault = await new Solana(n.rpc).account(base58(n.vault), "finalized");
    current();
    if (!vault || vault.owner !== base58(n.bridge)) throw new Error("The pinned vault did not open on Solana.");
    return vault.data;
  };
  // Only a direct vault can answer a distant lookup from two retained
  // digests. Detect custody before requesting an old batch or opening notes.
  const distant = selected !== undefined && head.seq - selected > RECENT_BATCHES ? await finalized() : undefined;
  if (distant?.length === 424)
    throw new Error("This custody vault check can follow at most " + RECENT_BATCHES + " later batches. The payment is outside that range.");
  const batch = selected === undefined
    ? await recentLanding(head, BigInt(t.after), expected, seq => chain.batch(seq), current)
    : selected === head.seq ? head : await chain.batch(selected);
  current();
  const seq = batch.seq;
  if (batch.header.instance !== n.vault || (selected !== undefined && seq !== selected)) throw new Error("Wrong landing header.");
  checkLanding(batch.steps, expected, bill);
  const node = chain.node(), [state, account] = await Promise.all([node.state(), node.account(expected.box)]);
  if (snapshotMethod(n, chain.status(), state) !== "proof") throw new Error("Wait for a current proof network snapshot.");
  if (!state.of || !account?.escape.self) throw new Error("Waiting for the box and notes account.");
  const row = published(state.of, expected, t.record);
  const packageBytes = unhex(account.package_hex), core = wallet.core;
  const tip = core.call<{ digest: string }>({ verifyLight: { anchor: n.anchor } }, packageBytes);
  const box = core.call<{ nonce: string; under: string; commitment: string; lamports: string }>({
    verifyAccount: { anchor: n.anchor, account: { address: expected.box, opening: account.escape.self, held: null } },
  }, packageBytes);
  if (tip.digest !== head.digest || state.commitment !== head.header.postState || BigInt(state.batches) !== BigInt(head.seq) + 1n)
    throw new Error("The ledger moved during the check. Check again.");
  checkBox(expected, box);
  current();
  const vault = distant ?? await finalized();
  // V3 counts proofs, not logical batches. Authenticate the exact box
  // opening and directory at the finalized root and consumed inbox.
  if (vault.length === 424) {
    const pins = await wallet.pins();
    // Check continuity to the finalized head, never compare a logical
    // sequence to the number of custody proofs.
    // A search has already followed this same path backwards. An explicit
    // batch still needs every intervening checked header.
    if (selected !== undefined) {
      let prior = batch;
      for (let i = seq + 1; i <= head.seq; i++) {
        current();
        const next = i === head.seq ? head : await chain.batch(i);
        if (next.header.instance !== n.vault || next.seq !== i || next.header.prevState !== prior.header.postState)
          throw new Error("The landing and finalized state are on different histories.");
        prior = next;
      }
      if (prior.digest !== head.digest) throw new Error("The landing header changed.");
    }
    const v = core.call<{ stateRoot: string; consumedSeq: string }>({ vaultV3: { pins } }, vault);
    checkRoot(head.header, v);
  } else {
    // bridge_vault::settled_digest checks membership in the settled
    // history at an exact sequence. Use one finalized vault image for both
    // headers and reject digests that have rotated out of its retained range.
    for (const b of [batch, head]) {
      if (core.call({ settledDigest: { seq: String(b.seq) } }, vault) !== b.digest)
        throw new Error("Solana has not confirmed these exact headers in the vault history.");
    }
  }
  current();
  await owned(session, person.payment, t, expected.scope, row.leafIndex);
  current();
  return { ...expected, seq, digest: batch.digest };
}

export function checkBox(expected: Landing, box: { nonce: string; under: string; commitment: string; lamports: string }) {
  if (box.nonce !== "1" || box.under !== expected.vk || box.commitment !== expected.state.padEnd(100, "0") || box.lamports !== "0")
    throw new Error("The box does not show exactly one use with no balance left.");
}
export function checkRoot(header: Pick<Checked["header"], "postState" | "inbox">, v: { stateRoot: string; consumedSeq: string }) {
  if (v.stateRoot !== header.postState.slice(0, 64) || v.consumedSeq !== String(header.inbox))
    throw new Error("Waiting for the finalized vault to match the checked state and inbox.");
}
