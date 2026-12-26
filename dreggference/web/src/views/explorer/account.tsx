// SPDX-License-Identifier: AGPL-3.0-or-later
// One account: what it holds, by a proof that this browser checks; what its key is; on which layer it lives; and its history, by the index.
import { For, type JSX, Match, Show, Switch, createResource } from "solid-js";
import { address32, unhex } from "../../../wallet-ext/src/wire";
import { rule } from "../../batch";
import { type Chain, checker } from "../../chain";
import { type AccountAt, live, revive } from "../../explorer";
import { base58, count, money, said, short, size, sol, some } from "../../format";
import { type Thing, KINDS, PLACES, directory, label } from "../../objects";
import type { Session } from "../../session";
import { Copy, type Fact, Facts, Panel } from "../../ui";
import { Seen } from "../links";
import { Above, Change, Key, Sent, When, seconds, seenBy } from "./parts";
import { Held, Incomplete, References, What } from "./things";

type Shown = { seq: string; lamports: string; asset: string; tokens: string; nonce: string | null; commitment: string | null; held: { owner: string; data: string; number: string } | null };

/** The page owns identity, evidence, related accounts and history. Only the action form depends on the family. */
export function ObjectPage(p: { chain: Chain; session: Session; address: string; actions: (t: Thing) => JSX.Element }) {
  const { chain } = p, key = () => { try { return address32(p.address); } catch { return undefined; } };
  const [got, { refetch }] = createResource(() => chain.network() && key() ? { key: key()!, batches: chain.state()?.batches, anchor: chain.network()!.anchor } : undefined, async ({ key, anchor }) => {
    const a = await chain.node().account(key);
    if (a === null) return { key, account: null };
    const e = a.escape, opening = e.self ?? e.signer ?? e.one_time ?? e.owner ?? e.runs ?? e.treasury;
    if (!opening) throw new Error("The node does not open the account.");
    const shown = (await checker()).call<Shown>({ verifyAccount: { anchor, account: { address: key, opening, held: a.owner_hex === null ? null : { owner: a.owner_hex, data: a.data_hex, number: a.number } } } }, unhex(a.package_hex));
    return { key, account: { shown, rule: rule(opening) } };
  });
  const [side, { refetch: retrySide }] = createResource(() => chain.network() && key() ? { at: p.address, vault: chain.network()!.vault } : undefined, ({ at }) => p.session.crossing(at));
  const at = live<AccountAt>(chain, () => key() && "/account/" + key()), pool = () => chain.state()?.of?.asset ?? null;
  const history = () => (at.value()?.history ?? []).map(h => ({ ...h, ...seenBy(revive(h.step), key()!) }));
  const things = directory(chain);
  const item = () => key() ? things.at(key()!) : undefined;
  const latest = () => got.error || got.latest?.key !== key() ? undefined : got.latest, a = () => latest()?.account ?? undefined;
  /** Who can move it, by what its last update shows. */
  const kind = (): string => {
    const r = a()?.rule, legs = (at.value()?.history ?? []).flatMap(h => h.step.items).filter(i => i.is === "leg").filter(i => i.account === key());
    if (a()?.shown.held) return "Its program, as on Solana";
    if (!r) return "Whoever holds the key of this address on Solana";
    if (r.floor) return "A key that can only be replaced by one that a proof shows to keep the account's minimum rule";
    return legs[0] ? legs[0].signed ? "A tree of one-time signing keys" : "A key whose signatures the network's members check" : "No signature appears in the available history";
  };
  return <>
    <nav class="crumbs" aria-label="Back to list">
      <Show when={item()} fallback={<a href="#/network/accounts">Accounts</a>}>{t => <>
        <a href={"#/" + KINDS[t().kind].place}>{PLACES[KINDS[t().kind].place]}</a>
        <Show when={KINDS[t().kind].many !== label(t())}><a href={KINDS[t().kind].place === "network" ? "#/network/accounts/" + t().kind : "#/" + KINDS[t().kind].place + "/" + t().kind}>{KINDS[t().kind].many}</a></Show>
      </>}</Show>
    </nav>
    <h1>{item() ? label(item()!) : "Account"}</h1>
    <Show when={key()} fallback={<p class="banner" role="alert">Invalid account address. {p.address}</p>}>
      <p class="address-line"><Copy text={p.address} what="the address" head={matchMedia("(max-width: 600px)").matches ? 14 : 44} tail={8} /></p>
      <Show when={key() === things.house()}><p class="lead">The house account supplies the initial liquidity on this network.</p></Show>
      <Incomplete chain={chain} />
      <Show when={item()}>{t => <>
        <What chain={chain} of={t()} />
      </>}</Show>
      {/* Replacing a snapshot of the same object must not discard an order being typed. */}
      <Show when={item()?.address} keyed>{_address => <div class="object-actions">{p.actions(item()!)}</div>}</Show>
      <div class="columns"><div class="stack wide">
        <Show when={item()}>{t => <References of={t()} />}</Show>
        <Held chain={chain} address={key()!} />
        <Show when={at.error()}>{error => <p class="banner" role="alert">History unavailable. {error()}</p>}</Show>
        <Show when={at.value() && !history().length}><p class="empty">No transactions in the account history.</p></Show>
        <Show when={history().length}><Panel title="History" side={<small>{some(at.value()!.times, "transaction")}{at.value()!.times > history().length ? `, the newest ${history().length} here` : ""}</small>}>
          <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Action</th><th scope="col" class="n">Change</th><th scope="col">Batch</th><th scope="col">Transaction</th></tr></thead>
            <tbody><For each={history()}>{h => <tr><td data-name="When"><When at={h.made_at} /></td><td data-name="Action">{h.what}</td><td class="n" data-name="Change"><Change of={h.lamports} /></td>
              <td class="n" data-name="Batch"><a href={"#/network/batch/" + h.seq}>{count(h.seq)}</a>{!chain.settles(h.seq).done && <span class="waits"> not settled</span>}</td><td data-name="Transaction">{h.step.digest ? <a class="who" href={"#/network/tx/" + h.step.digest}>{h.step.digest.slice(0, 8)}…</a> : "–"}</td></tr>}</For></tbody></table></Panel></Show>
        <Show when={at.value()?.crossed.length}><Panel title="Vault transfers on Solana">
          <table class="stacks"><thead><tr><th scope="col">When</th><th scope="col">Action</th><th scope="col" class="n">Amount</th><th scope="col">Transaction</th></tr></thead>
            <tbody><For each={at.value()!.crossed}>{m => <tr><td data-name="When"><When at={seconds(m.at)} /></td><td data-name="Action">{m.is === "in" ? <>Paid in{m.account && <> for <a class="who" href={"#/network/account/" + base58(m.account)}>{short(base58(m.account), 5, 4)}</a></>}</> : m.is === "out" ? <>Paid out of <a href={"#/network/batch/" + m.batch}>batch {m.batch}</a></> : "Paid by the frozen vault"}</td>
              <td class="n" data-name="Amount">{m.lamports ? sol(m.lamports) : "–"}</td><td data-name="Transaction"><Sent chain={chain} of={m.signature} /></td></tr>}</For></tbody></table></Panel></Show>
      </div>
      <div class="stack">
        <Panel title="Balance" side={<Show when={a()}>{a => <small>after batch <a href={"#/network/batch/" + a().shown.seq}>{count(Number(a().shown.seq))}</a></small>}</Show>}>
          <Switch fallback={<p class="empty">Verifying balance…</p>}>
            <Match when={got.error}><p class="outcome" data-is="failed" role="alert">Could not verify this balance. {said(got.error)}{" "}
              <button type="button" class="text" onClick={() => void refetch()}>Retry</button></p></Match>
            <Match when={a()}>{a => <><p class="amount">{sol(a().shown.lamports)}<Show when={a().shown.tokens !== "0"}> <span>and {money(a().shown.asset, a().shown.tokens, pool())}</span></Show></p>
              <p class="fine">Your browser checked this against the state that {chain.producers() ? "the producers" : "the committee"} signed.</p>
              <Show when={a().shown.held?.data}>{d => <pre class="data">{d().slice(0, 2048).match(/.{1,64}/g)!.join("\n")}{d().length > 2048 ? "\n…" : ""}</pre>}</Show></>}</Match>
            <Match when={latest()}><p class="empty">There is no account at this address on {chain.network()!.name}. The node says so, and this page cannot prove it.{at.value()?.crossed.length ? " It has paid in or been paid from Solana, below." : ""}</p></Match>
          </Switch></Panel>
        <Show when={a()}>{a => <Panel title="Who can move it"><p class="fine first">{kind()}.</p><Facts of={[...(a().rule ? [["Key", <Key of={a().rule!.key} />], ["Updates signed", count(Number(a().shown.nonce ?? 0))]] : []), ...(a().rule?.floor ? [["Minimum rule", <Key of={a().rule!.floor!} />]] : []),
          ...(a().shown.held ? [["Program", <Above chain={chain} of={base58(a().shown.held!.owner)} />], ["Data", size(a().shown.held!.data.length / 2)]] : [])] as Fact[]} />
          <p class="fine"><a href="#/network/vault">What its holder can do if the network stops</a></p></Panel>}</Show>
        <Panel title="Where it lives"><Switch fallback={<p class="empty">Asking Solana…</p>}>
          <Match when={side.error}><p class="outcome" data-is="failed" role="alert">Solana did not answer. {said(side.error)}{" "}
            <button type="button" class="text" onClick={() => void retrySide()}>Retry</button></p></Match>
          <Match when={side()}>{s => <Facts of={[["On Solana²", a() ? sol(a()!.shown.lamports) : got.error ? "Unverified" : latest() ? "No account reported" : "Checking…", a() ? undefined : "quiet"],
            ["On Solana", <Seen chain={chain} of={p.address} is="address">{s().solana ? sol(s().solana!.lamports) + (s().solana!.bytes ? ", " + size(s().solana!.bytes) + " of data" : "") : "Nothing at this address"}</Seen>],
            ...(s().shell ? [["Crossing", `Departure ${s().shell!.number}: ${s().shell!.phase === "away" ? "it left Solana and has not come back" : "it is back on Solana"}`]] : [])] as Fact[]} />}</Match></Switch>
          <Show when={!side.error && side()?.solana && a() && !side()?.shell}><p class="fine">The two are separate accounts that share an address. SOL moves between them only by a deposit or a withdrawal.</p></Show></Panel>
      </div></div>
      <details class="chapter">
        <summary>Proofs and API</summary>
        <p class="note">The balance proof covers the account under a signed state. The node supplies the history separately.</p>
        <p><a href="#/docs/architecture">Ledger conservation and trust assumptions</a>{" "}
          <a href="https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/lean/PanZk/Zkvm/SolanaSquaredL2.lean">solanaSquared_zero_inflation</a></p>
        <Show when={item()}>{t => <p><a href={"#/docs/" + KINDS[t().kind].guide}>{KINDS[t().kind].one} reference</a></p>}</Show>
        <p class="mono">{p.address}</p>
        <pre>{`GET /light/account/${key()}
GET /explore/account/${key()}`}</pre>
        <p><a href="#/docs/http-api">HTTP requests and responses</a></p>
      </details>
    </Show>
  </>;
}
