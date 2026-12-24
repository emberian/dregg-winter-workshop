// SPDX-License-Identifier: AGPL-3.0-or-later
// Where things are elsewhere: Solana's explorer, and the addresses of this app's own pages that people send each other.
import { type JSX, Show } from "solid-js";
import type { Chain } from "../chain";
import { base58, units } from "../format";

const page = (at: string) => location.origin + location.pathname + "#/" + at;
export const linkTo = (seed: string) => page("take/" + seed);
/** A request to be paid into the account `key`, by whoever has a Solana wallet. */
export const askFor = (key: string, amount?: string) => page("ask/" + base58(key) + (amount ? "/" + amount : ""));
/** The same request for a wallet app, as Solana Pay writes it. The network answers it (`/pay` of the faucet's process); a wallet takes it over https alone. */
export const payCode = (node: string, address: string, lamports: bigint) => node.startsWith("https:") ? { asks: `${node}/pay/${address}/${lamports}`, code: `solana:${node}/pay/${address}/${lamports}` } : undefined;
export function askedFor(at: string): { address: string; lamports?: bigint } | undefined {
  const [address = "", amount] = at.split("/"), lamports = amount === undefined ? undefined : units(amount, 9);
  return /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(address) ? { address, ...(lamports ? { lamports } : {}) } : undefined;
}

export const onDevnet = (chain: Chain) => chain.network()?.rpc.includes("devnet") === true;
export const Seen = (p: { chain: Chain; of: string; is: "tx" | "address"; children: JSX.Element }) =>
  <Show when={onDevnet(p.chain)} fallback={p.children}><a href={`https://explorer.solana.com/${p.is}/${p.of}?cluster=devnet`} target="_blank" rel="noopener">{p.children}</a></Show>;
