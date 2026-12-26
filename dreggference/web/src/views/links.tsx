// SPDX-License-Identifier: AGPL-3.0-or-later
// Where things are elsewhere: Solana's explorer, and the addresses of this app's own pages that people send each other.
import { type JSX, Show, createEffect } from "solid-js";
import type { Chain } from "../chain";
import { base58, units } from "../format";
import { RECORDS } from "../objects";

const page = (at: string) => location.origin + location.pathname + "#/" + at;
/** What a link has of its network: whoever opens it may have looked at another one last. */
const tagOf = (chain: Chain) => chain.network()!.vault.slice(0, 8);
export const linkTo = (chain: Chain, seed: string) => page(`take/${seed}/${tagOf(chain)}`);
/** A request to be paid into the account `key`, by whoever has a Solana wallet. */
export const askFor = (chain: Chain, key: string, amount = "") => page(`ask/${base58(key)}/${amount}/${tagOf(chain)}`);
/** The page of piece `number`. */
export const linkOf = (chain: Chain, number: number) => page(`${RECORDS.piece[1]}/${number}/${tagOf(chain)}`);
/** A link of another network than this one goes there, if this site has it. */
export function Tagged(p: { chain: Chain; tag: string | undefined; children: JSX.Element }) {
  const other = () => p.tag !== undefined && /^[0-9a-f]{8}$/.test(p.tag) && !p.chain.network()?.vault.startsWith(p.tag) ? p.tag : undefined;
  createEffect(() => { const to = other() && p.chain.placed(other()!); if (to) p.chain.go(to.url, location.hash); });
  return <Show when={other()} fallback={p.children}>{tag => <div class="narrow"><Show when={p.chain.networks().length && !p.chain.placed(tag())} fallback={<p class="empty wait" role="status">Looking for the link's network…</p>}>
    <h1>This link's network is gone</h1><p class="lead">It was made on another network than {p.chain.networks().map(n => n.name).join(" or ")} as they are now. When a test network is restarted with a new vault, the links of the old one hold nothing any more.</p><p><a class="button" href="#/you">Open your account</a></p></Show></div>}</Show>;
}
/** The same request for a wallet app, as Solana Pay writes it. The network answers it (`/pay` of the faucet's process); a wallet takes it over https alone. */
export const payCode = (node: string, address: string, lamports: bigint) => node.startsWith("https:") ? { asks: `${node}/pay/${address}/${lamports}`, code: `solana:${node}/pay/${address}/${lamports}` } : undefined;
export function askedFor(at: string): { address: string; lamports?: bigint } | undefined {
  const [address = "", amount] = at.split("/"), lamports = amount ? units(amount, 9) : undefined;
  return /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(address) ? { address, ...(lamports ? { lamports } : {}) } : undefined;
}

export const onDevnet = (chain: Chain) => chain.network()?.rpc.includes("devnet") === true;
export const Seen = (p: { chain: Chain; of: string; is: "tx" | "address"; children: JSX.Element }) =>
  <Show when={onDevnet(p.chain)} fallback={p.children}><a href={`https://explorer.solana.com/${p.is}/${p.of}?cluster=devnet`} target="_blank" rel="noopener">{p.children}</a></Show>;
