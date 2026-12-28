// SPDX-License-Identifier: AGPL-3.0-or-later
// A direct proof vault holds classic SPL tokens in its reserve while the
// account is away. The return always restores that same Solana account.
import { escapeCall, sendPlanned, type PlannedTx, type TrackedBuffer, type TxSigner } from "./escape.ts";
import { Solana } from "../wallet-ext/src/node.ts";
import { acceptsTokenAccounts } from "../wallet-ext/src/programs.ts";
import type { Network } from "../wallet-ext/src/wallet.ts";
import { base58, concat, hex } from "../wallet-ext/src/wire.ts";

type Addresses = { ata: string; shell: string; program: string };
type Plan = { amount: string; txs: PlannedTx[] };
export type CrossedToken = { ata: string; amount: bigint; mintHex: string; openingHex?: string };

function plan<T>(network: Network, ownerHex: string, mintHex: string, action: "addresses" | "deposit" | "recover",
    bytes?: Uint8Array, payerHex = ownerHex, openingHex?: string): Promise<T> {
  return escapeCall<T>({ crossToken: {
    action, bridgeHex: network.bridge, vaultHex: network.vault, ownerHex, mintHex, payerHex, openingHex,
  } }, bytes);
}

/** Include this address in the account openings requested of the follower or saved ledger. */
export async function tokenAddress(network: Network, ownerHex: string, mintHex: string): Promise<string> {
  return (await plan<Addresses>(network, ownerHex, mintHex, "addresses")).ata;
}

async function deposit(network: Network, ownerHex: string, mintHex: string) {
  if (!acceptsTokenAccounts(network)) throw new Error("This network cannot accept token accounts from Solana.");
  const registered = network.bridgedMints?.find(m => m.mint === mintHex);
  if (!registered) throw new Error("Choose a mint registered on this network.");
  const solana = new Solana(network.rpc);
  const { ata, program } = await plan<Addresses>(network, ownerHex, mintHex, "addresses");
  const [vault, source, mint] = await solana.accounts([network.vault, ata, mintHex].map(base58));
  if (!vault || vault.owner !== base58(network.bridge)) throw new Error("Solana did not return the pinned vault.");
  if (!mint || mint.owner !== base58(program) || mint.data.length !== 82 ||
      mint.data[45] !== 1 || mint.data[44] !== registered.decimals) {
    throw new Error("The SPL mint on Solana does not match the network’s registered mint.");
  }
  if (!source || source.owner !== mint.owner) throw new Error("This wallet has no associated SPL account for the mint.");
  const { amount, txs } = await plan<Plan>(network, ownerHex, mintHex, "deposit", concat([vault.data, source.data]));
  return { ata, amount: BigInt(amount), program, solana, tx: txs[0]! };
}

export async function tokenSource(network: Network, ownerHex: string, mintHex: string) {
  const { amount, ata, program } = await deposit(network, ownerHex, mintHex);
  return { amount, ata, program };
}

/** The instruction always sends the full balance. Re-read it after the user reviews the amount. */
export async function crossToken(network: Network, payerHex: string, mintHex: string, signTx: TxSigner,
    expectedAmount?: bigint): Promise<string> {
  let next = await deposit(network, payerHex, mintHex);
  const agreed = expectedAmount ?? next.amount;
  for (let tries = 1; ; tries++) {
    if (next.amount === 0n || next.amount !== agreed) {
      throw new Error("The token balance changed or is empty. Check it again before depositing.");
    }
    try {
      return await sendPlanned(next.solana, signTx, next.tx);
    } catch (e) {
      // A competing deposit can take this queue number. Retry only a
      // definite execution refusal with a new record PDA, never an
      // ambiguous submission, user cancellation or change of balance.
      const prefix = next.tx.label + ": Solana";
      if (tries >= 4 || !(e instanceof Error) || !e.message.startsWith(prefix) ||
          !/^( refused the transaction:|: (InstructionError|Transaction simulation failed))/.test(e.message.slice(prefix.length))) throw e;
      const fresh = await deposit(network, payerHex, mintHex);
      // The blockhash is zero until signed. Only the deposit record
      // changes in SEND_TOKEN for the same vault, wallet and mint.
      if (fresh.tx.wireHex === next.tx.wireHex) throw e;
      next = fresh;
    }
  }
}

async function recovery(network: Network, ownerHex: string, payerHex: string, mintHex: string, openingHex?: string) {
  const solana = new Solana(network.rpc);
  const { ata, shell } = await plan<Addresses>(network, ownerHex, mintHex, "addresses");
  const [vault, held] = await solana.accounts([network.vault, shell].map(base58));
  if (!vault || vault.owner !== base58(network.bridge)) throw new Error("Solana did not return the pinned vault.");
  if (!held) return;
  if (held.owner !== vault.owner) throw new Error("Solana returned a token shell owned by another program.");
  const { amount, txs } = await plan<Plan>(network, ownerHex, mintHex, "recover",
    concat([vault.data, held.data]), payerHex, openingHex);
  return { ata, amount: BigInt(amount), solana, txs };
}

/** Verify the shell's account bytes against the settled root before showing a recoverable amount. */
export async function inspectCrossedToken(network: Network, ownerHex: string, mintHex: string,
    openingHex?: string): Promise<CrossedToken | undefined> {
  const held = await recovery(network, ownerHex, ownerHex, mintHex, openingHex);
  if (!held) return;
  return { ata: held.ata, amount: held.amount, mintHex, ...(openingHex ? { openingHex } : {}) };
}

export async function recoverCrossedToken(network: Network, ownerHex: string, payerHex: string,
    crossed: CrossedToken, signTx: TxSigner, onTrackBuffer?: (buffer: TrackedBuffer) => void): Promise<string[]> {
  const held = await recovery(network, ownerHex, payerHex, crossed.mintHex, crossed.openingHex);
  const signatures: string[] = [];
  if (held) {
    if (held.ata !== crossed.ata || held.amount !== crossed.amount) throw new Error("The token account changed. Inspect it again.");
    for (const tx of held.txs) {
      if (tx.initializeBuffer) onTrackBuffer?.({ pdaHex: tx.initializeBuffer.address, salt: 0 });
      const signature = await sendPlanned(held.solana, signTx, tx);
      if (signature) signatures.push(signature);
    }
  }

  // FETCH_TOKEN closes the shell, including on a retry after an interrupted
  // confirmation. Check the actual recipient account even when no shell
  // remains. Other deposits may have arrived while this account was away.
  const { ata, program } = await plan<Addresses>(network, ownerHex, crossed.mintHex, "addresses");
  const restored = await new Solana(network.rpc).account(base58(ata));
  const data = restored?.data;
  if (ata !== crossed.ata || restored?.owner !== base58(program) || !data || data.length !== 165 ||
      hex(data.subarray(0, 32)) !== crossed.mintHex || hex(data.subarray(32, 64)) !== ownerHex ||
      new DataView(data.buffer, data.byteOffset, data.byteLength).getBigUint64(64, true) < crossed.amount) {
    throw new Error("Solana has not confirmed the return of this token balance to the wallet. Check again.");
  }
  return signatures;
}
