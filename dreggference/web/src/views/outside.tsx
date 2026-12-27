// SPDX-License-Identifier: AGPL-3.0-or-later
// The visitor's own Solana wallet: which one, and what to do where this browser has none.
import type { Wallet } from "@wallet-standard/core";
import { For, Show, createResource } from "solid-js";
import { Solana } from "../../wallet-ext/src/node";
import type { Chain } from "../chain";
import { short, sol } from "../format";
import type { Session } from "../session";
import { Outcome, doing } from "../ui";

export const onPhone = () => /Android|iPhone|iPad|iPod/i.test(navigator.userAgent) || (navigator.maxTouchPoints > 1 && /Macintosh/.test(navigator.userAgent));

/** A button for each Solana wallet in this browser, or where to get to one. `then` runs once it is connected. */
export function PickWallet(p: { session: Session; name?: (w: string) => string; then?: () => Promise<void>; quiet?: boolean }) {
  const { solana } = p.session;
  let picked: Wallet;
  const go = doing(async () => { if (solana.outside()?.name !== picked.name) await solana.connect(picked); await p.then?.(); });
  // A wallet's own browser opens a page that others can reach, and no page of this machine.
  const inApp = () => onPhone() && location.protocol === "https:";
  const here = () => encodeURIComponent(location.href), home = () => encodeURIComponent(location.origin);
  return <div class="pick">
    <Show when={solana.found().length} fallback={<Show when={inApp()} fallback={<p class="empty">This browser has no Solana wallet. Install one such as <a href="https://phantom.com/download" target="_blank" rel="noopener">Phantom</a> or <a href="https://solflare.com/download" target="_blank" rel="noopener">Solflare</a>, then reload this page.</p>}>
      <div class="actions"><a class="button" href={`https://phantom.app/ul/browse/${here()}?ref=${home()}`}>Open in Phantom</a><a class="button" href={`https://solflare.com/ul/v1/browse/${here()}?ref=${home()}`}>Open in Solflare</a></div></Show>}>
      <div class="actions"><For each={solana.found()}>{w => <button type="button" classList={{ primary: !p.quiet }} disabled={go.state().is === "busy"} onClick={() => { picked = w; void go.start(); }}><img src={w.icon} width="18" height="18" alt="" />{p.name?.(w.name) ?? w.name}</button>}</For></div>
    </Show>
    <Outcome of={go} />
  </div>;
}

/** What the connected Solana wallet has on Devnet, read again with every batch. */
export function solanaBalance(chain: Chain, session: Session) {
  const [balance, { refetch }] = createResource(() => { const o = session.solana.outside(), n = chain.network(); return o && n ? JSON.stringify([o.address, n.rpc, n.sequencer, chain.status()?.vault?.inbox]) : undefined; },
    key => { const [at, rpc, node] = JSON.parse(key) as [string, string, string]; return new Solana(rpc, node).balance(at).catch(() => undefined); });
  /** As it is now: what is decided by it is not decided by what the page happens to have read. */
  const now = () => new Solana(chain.network()!.rpc, chain.network()!.sequencer).balance(session.solana.outside()!.address);
  return { balance: () => balance.latest, now, refetch };
}

/** Lamports of a transaction on Solana, and the bytes of the record that the vault keeps of a deposit until it has settled (`bridge_vault::DEPOSIT_LEN`). */
export const FEE = 5_000n;
const RECORD = 226;
let rents: { rpc: string; are: Promise<{ least: bigint; record: bigint }> } | undefined;
/** What Solana asks for, which it is asked once: the least that an address holds, and what a deposit's payer lends its record. */
export function rentAt({ rpc, sequencer }: { rpc: string; sequencer: string }): Promise<{ least: bigint; record: bigint }> {
  if (rents?.rpc !== rpc) { const s = new Solana(rpc, sequencer), are = Promise.all([s.rent(0), s.rent(RECORD)]).then(([least, record]) => ({ least, record })); rents = { rpc, are }; are.catch(() => { rents = undefined; }); }
  return rents!.are;
}
export function solanaRent(chain: Chain) {
  const [rent] = createResource(chain.network, rentAt);
  return () => rent.error ? undefined : rent.latest;
}
export type Rent = Awaited<ReturnType<typeof rentAt>>;
/** Minimum Solana balance that must stay behind for a deposit: fee, deposit record rent, and account minimum. */
export const depositFloor = (r: Rent) => FEE + r.record + r.least;
/** The most that an address with `has` can pay in, and still be there afterwards. */
export const payable = (has: bigint, r: Rent) => { const n = has - depositFloor(r); return n > 0n ? n : 0n; };
/** An amount to pay in that the address has. */
export function toPayIn(n: bigint | undefined, has: bigint, r: Rent, devnet = false): bigint {
  if (!n) throw new Error("Enter an amount of SOL above zero.");
  const most = payable(has, r);
  if (most === 0n) {
    const how = devnet
      ? "Get Devnet SOL at https://faucet.solana.com (or with `solana airdrop`) and send it to this address first."
      : "Send more test SOL to this address on Solana first.";
    throw new Error(`The address has ${sol(has)} on Solana, which is too little for a deposit — Solana needs more than ${sol(depositFloor(r))} to cover its fee, deposit record, and account minimum. ${how}`);
  }
  if (n > most) throw new Error(`The address has ${sol(has)} on Solana and can pay in up to ${sol(most)}. The rest covers Solana's fee and deposit record.`);
  return n;
}

export const Connected = (p: { session: Session }) => <Show when={p.session.solana.outside()}>{o => <span class="with"><img src={o().icon} width="18" height="18" alt="" />{o().name} <span class="mono">{short(o().address, 4, 4)}</span>
  <button type="button" class="text" onClick={() => p.session.solana.leave()}>Disconnect</button></span>}</Show>;

/** What somebody has to do in their wallet before it takes a transaction for Devnet. Wallets look at mainnet, where it makes no sense, and then warn or refuse. */
export const DevnetFirst = (p: { session: Session; chain: Chain }) => <Show when={p.chain.network()?.rpc.includes("devnet") && p.session.solana.outside()}>{o => <p class="before">
  <Show when={o().name === "Phantom"} fallback={<><strong>Set {o().name} to Devnet first.</strong> On mainnet it warns that the transaction is unsafe, or refuses it.</>}>
    <strong>Turn on Testnet Mode in Phantom first:</strong> Settings, Developer Settings, Testnet Mode. Then connect again here. Without it Phantom checks the transaction on mainnet and calls it unsafe.</Show></p>}</Show>;
