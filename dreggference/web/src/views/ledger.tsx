// SPDX-License-Identifier: AGPL-3.0-or-later
// The explorer: its search, its pages, and which one an address is of.
import { For, Match, Show, Switch, createEffect, createSignal, on } from "solid-js";
import type { Chain } from "../chain";
import { type Act, type Found, explore } from "../explorer";
import { said } from "../format";
import { directory } from "../objects";
import type { Session } from "../session";
import { Go, doing } from "../ui";
import { Account } from "./explorer/account";
import { Batch, Transaction } from "./explorer/batch";
import { Batches } from "./explorer/batches";
import { Moves } from "./explorer/moves";
import { Sent, acted } from "./explorer/parts";
import { Things } from "./explorer/things";
import { Vault } from "./explorer/vault";
import { SealedOrders } from "./producers";

const PAGES = [["", "Batches"], ["objects", "Objects"], ["moves", "Deposits and withdrawals"], ["vault", "Vault"]] as const;

export function Ledger(p: { chain: Chain; session: Session; at: string }) {
  const { chain } = p, page = () => PAGES.find(x => x[0] === p.at)?.[0];
  // Every page of the explorer names accounts by what they are.
  directory(chain);
  return <>
    <Show when={page() !== undefined}><h1>Explorer</h1></Show>
    <Search chain={chain} small={page() === undefined} at={p.at} />
    <Show when={page() !== undefined}><nav class="tabs" aria-label="Explorer"><For each={PAGES}>{([at, name]) => <a href={"#/ledger" + (at && "/" + at)} aria-current={p.at === at ? "page" : undefined}>{name}</a>}</For></nav></Show>
    <Switch fallback={<p class="empty">The explorer has no page {p.at}.</p>}>
      <Match when={p.at === ""}><Batches chain={chain} /><Show when={chain.status()?.sealed}>{s => <SealedOrders of={s()} now={chain.round()} many={!!chain.producers()} />}</Show></Match>
      <Match when={p.at === "objects"}><Things chain={chain} /></Match>
      <Match when={p.at === "moves"}><Moves chain={chain} /></Match>
      <Match when={p.at === "vault"}><Vault chain={chain} /></Match>
      <Match when={/^\d+$/.test(p.at) && p.at}>{at => <Batch chain={chain} seq={Number(at())} />}</Match>
      <Match when={p.at.startsWith("tx/") && p.at.slice(3)}>{at => <Transaction chain={chain} digest={at()} />}</Match>
      <Match when={p.at.startsWith("account/") && p.at.slice(8)}>{at => <Account chain={chain} session={p.session} address={at()} />}</Match>
    </Switch>
  </>;
}

/** Finds a batch by its number, an account by its address, and a transaction by its digest here or its signature on Solana. */
function Search(p: { chain: Chain; small: boolean; at: string }) {
  const [query, setQuery] = createSignal(""), [above, setAbove] = createSignal<Found & { is: "solana" }>();
  createEffect(on(() => p.at, () => { setQuery(""); setAbove(undefined); find.clear(); }, { defer: true }));
  const go = (to: string) => { setQuery(""); location.hash = "#/ledger/" + to; };
  const find = doing(async () => {
    const q = query().trim().replace(/,(?=\d{3})/g, "");
    setAbove(undefined);
    if (!q) return;
    if (!/^[0-9A-Za-z]{1,100}$/.test(q)) throw new Error("Enter a batch number, an address, or a transaction. None of them has spaces or signs in it.");
    const { found: f } = await explore<{ found: Found | null }>(p.chain, "/find/" + q).catch(e => { throw new Error("The search does not answer. " + said(e)); });
    if (f?.is === "batch") go(String(f.seq)); else if (f?.is === "transaction") go("tx/" + f.digest); else if (f?.is === "account") go("account/" + f.address);
    else if (f?.is === "solana") setAbove(f);
    else throw new Error(/^\d+$/.test(q) ? `There is no batch ${q} yet.` : "Nothing here has this. A transaction appears a few seconds after it was sent. One on Solana is found if it named this network's vault.");
  });
  return <form class="search" classList={{ small: p.small }} role="search" onSubmit={e => { e.preventDefault(); void find.start(); }}>
    <label class="field"><span classList={{ unseen: p.small }}>Batch, address or transaction</span><span class="box"><input type="text" value={query()} placeholder={p.small ? "Batch, address or transaction" : ""} autocomplete="off" autocapitalize="off" spellcheck={false} onInput={e => { setQuery(e.currentTarget.value); find.clear(); setAbove(undefined); }} /></span></label>
    <Go of={find} name="Search" busy="Searching…" quiet />
    <Show when={above()}>{f => <p class="outcome" role="status">That is a transaction on Solana. <For each={f().acts as Act[]}>{a => <Show when={acted(a)}>{t => <>{t()}. </>}</Show>}</For><Show when={f().seq !== null}><a href={"#/ledger/" + f().seq}>Batch {f().seq}</a>, </Show><Sent chain={p.chain} of={f().signature}>see it on Solana</Sent></p>}</Show>
  </form>;
}
