// SPDX-License-Identifier: AGPL-3.0-or-later
// A withdrawal is handed to the next signer with its evidence. Only the
// first device needs the last ledger. The payer can be a fourth wallet.
import { type Check, type Exit, portLeft, portVault, receiptNetwork, requirePortHandler } from "../wallet-ext/src/frozen-port";
import { Node, Solana } from "../wallet-ext/src/node";
import { type Kept, type Ports, readWalletText } from "../wallet-ext/src/port";
import type { PageStore } from "../wallet-ext/src/page-records";
import type { Network } from "../wallet-ext/src/wallet";
import { base58 } from "../wallet-ext/src/wire";
import {
  type PlanAccountOutput, type PlannedTx, type TrackedBuffer, type TxSigner, type VaultV3Info,
  escapeCall, openingOf, reclaimEscapeRent, replayZodaEvidence, sendPlanned,
} from "./escape";
import { exitFile } from "./lib/exit_file";

type Rent = {
  payerHex: string; openAccountRuns: string[]; openConsentRuns: string[]; openBuffers: TrackedBuffer[];
  openStages: []; openNoteRuns: [];
};
export type Withdrawal = { exit: Exit; payer: string; check: Check; /** What the vault pays now, or paid. */ left: string; frozen: boolean; paid: boolean; rent?: Rent };
type Saved = Record<string, { exit: Exit; payer: string; rent?: Rent }>;
const journal = "frozen-ports";
export const savedExits = async (store: PageStore) => (await store.get(journal) ?? {}) as Saved;
export async function remember(store: PageStore, x: Withdrawal) {
  await navigator.locks.request("solana2-frozen-ports", async () => {
    const all = await savedExits(store), { exit, check: { account } } = x;
    const old = all[account];
    if (old && old.exit.root !== exit.root && old.exit.signatures.some(Boolean))
      throw new Error("Another root was signed here. Keep that withdrawal.");
    if (old?.exit.root === exit.root) {
      old.exit.signatures.forEach((s, i) => { if (s) exit.signatures[i] ??= s; });
    }
    all[account] = { exit, payer: x.payer, ...(x.rent ? { rent: x.rent } : {}) };
    await store.set(journal, all);
  });
}

const pins = (n: Network) => ({
  instance: n.instance, exitVerifier: n.escape?.exitVerifier ?? "00".repeat(32), tier: n.escape?.exitTier ?? 1,
});
async function head(network: Network) {
  const n = receiptNetwork(network), { instance, exitVerifier, tier } = pins(n);
  const [raw, info] = await Promise.all([portVault(n), escapeCall<{ circuitIdHex: string }>({
    info: { instanceHex: instance, exitVerifierHex: exitVerifier, exitTier: tier },
  })]);
  const v = await escapeCall<VaultV3Info>({ vaultV3: {} }, raw);
  if (info.circuitIdHex !== n.escape.circuit || !Number.isSafeInteger(v.inbox))
    throw new Error("The withdrawal circuit or inbox does not match this network.");
  return { n, raw, v, solana: new Solana(n.rpc) };
}

/** The wallet text can recover both policy and state without calling the
 * live Ports.add route, which needs the committee's most recent header. */
export async function recover(network: Network, ports: Ports, wallet: Kept | string, upload?: Uint8Array, light?: string): Promise<Exit> {
  const { n, v } = await head(network);
  const w = typeof wallet === "string" ? readWalletText(wallet) : wallet;
  const { address } = ports.account(w);
  const saved = !upload && !light ? (await exitFile(n).catch(() => undefined))?.file : undefined;
  const file = upload ?? saved;
  let opening: string | undefined;
  // One settlement can take several batches, so no count is compared: only the root and the inbox say whether this is the vault's state.
  const replay = file && await replayZodaEvidence(file, [address], []).catch(e => { if (upload) throw e; return undefined; });
  if (replay && replay.stateRootHex === v.stateRootHex && replay.inbox === v.inbox) {
    opening = replay.accounts.find(a => a.addressHex === address)?.openingHex;
  } else if (upload) {
    throw new Error("Choose the exit.ssq that matches the vault on Solana.");
  } else {
    const a = await new Node(light || n.sequencer).lightAccount(address);
    opening = a && openingOf(a);
  }
  if (!opening) throw new Error("No ledger opening for this wallet. Choose the final exit.ssq or a surviving light client.");
  return ports.recoverExit(w, { vault: n.vault, root: v.stateRootHex, inbox: String(v.inbox), opening });
}

export async function inspect(network: Network, ports: Ports, exit: Exit, payer: string): Promise<Withdrawal> {
  const check = ports.checkExit(exit), { n, v, solana } = await head(network);
  if (exit.vault !== n.vault || exit.root !== v.stateRootHex || exit.inbox !== String(v.inbox))
    throw new Error("This withdrawal belongs to another vault or state.");
  const pdas = await escapeCall<{ accounts: { pdaBase58: string }[] }>({
    receiptPdas: { vaultHex: n.vault, bridgeHex: n.bridge, toHex: exit.terms.payee, accounts: [check.account] },
  });
  const mark = await solana.account(pdas.accounts[0]!.pdaBase58);
  const paid = !!mark && mark.owner === base58(n.bridge) && mark.data.length === 16;
  const at = await escapeCall<{ share: string; count: string }>({ portRecords: { vault: n.vault, root: exit.root, verifier: n.escape.verifier, account: check.account } });
  const [share, count] = await solana.accounts([at.share, at.count]);
  const left = portLeft(check.lamports, share?.data, count?.data);
  const old = (await savedExits(ports.by.lists()))[check.account];
  if (old) {
    if (ports.checkExit(old.exit).message !== check.message) throw new Error("Another withdrawal was saved for this account.");
    old.exit.signatures.forEach((s, i) => { if (s) exit.signatures[i] ??= s; });
    ports.checkExit(exit);
  }
  return { exit, check, left, payer, frozen: v.frozen, paid, ...(old?.rent ? { rent: old.rent } : {}) };
}

export async function freeze(network: Network, x: Withdrawal, payer: string, sign: TxSigner) {
  const { n, raw, v, solana } = await head(network);
  if (v.frozen || x.exit.vault !== n.vault || x.exit.root !== v.stateRootHex) throw new Error("The vault changed. Inspect it again.");
  await requirePortHandler(n, payer);
  const slot = String(await solana.ask<number>("getSlot", { commitment: "finalized" }));
  const tx = await escapeCall<PlannedTx>({ freezePort: { vault: n.vault, bridge: n.bridge, payer, slot } }, raw);
  await sendPlanned(solana, sign, tx);
}

export async function withdraw(network: Network, ports: Ports, exit: Exit, payer: string, sign: TxSigner, progress: (s: string) => void) {
  const n = receiptNetwork(network);
  const store = ports.by.lists();
  return navigator.locks.request("solana2-port-payer/" + n.vault, async () => {
    const x = await inspect(n, ports, exit, payer);
    if (!x.frozen || !exit.signatures.every(Boolean)) throw new Error("A frozen vault and all three signatures are required.");
    const clean = async () => {
      if (!x.rent) return;
      if (x.rent.payerHex !== payer) throw new Error("Reconnect the original fee payer to reclaim temporary rent.");
      await reclaimEscapeRent({ network: n, session: x.rent, signTx: sign, onProgress: progress });
      delete x.rent;
      await remember(store, x);
    };
    await clean();
    if (x.paid) return x;
    if (x.left === "0") throw new Error("Nothing is left of this wallet’s balance.");
    await requirePortHandler(n, payer);
    const solana = new Solana(n.rpc);
    const salt = Number(crypto.getRandomValues(new BigUint64Array(1))[0]! & ((1n << 52n) - 1n));
    const plan = await escapeCall<PlanAccountOutput>({ planPort: {
      ...pins(n), bridge: n.bridge, verifier: n.escape.verifier, vault: n.vault, root: exit.root,
      inbox: exit.inbox, account: x.check.account, payload: x.check.payload, signatures: exit.signatures, salt, payer,
    } }, await portVault(n));
    x.rent = { payerHex: payer, openAccountRuns: plan.receiptRuns, openConsentRuns: plan.consentRuns, openBuffers: plan.buffers, openStages: [], openNoteRuns: [] };
    await remember(store, x);
    for (const [i, tx] of plan.txs.entries()) {
      progress(`${i + 1} of ${plan.txs.length} · ${tx.label}`);
      await sendPlanned(solana, sign, tx);
    }
    // How much it was, as the program recorded it: a turn of one device may have come just before.
    x.left = (await inspect(n, ports, exit, payer)).left;
    x.paid = true;
    progress("The vault paid the wallet’s address. Reclaiming temporary rent…");
    await clean();
    return x;
  });
}
