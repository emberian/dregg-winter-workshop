// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet that is in this browser, whatever network the page reads: its address, its recovery code, and how to leave without losing what it holds.
// One key opens the wallet on every network of this site, so nothing takes it out of the browser but the panel below.
import { For, Show, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { sol, some } from "../format";
import type { Session } from "../session";
import { Copy, CopyButton, Sheet, Facts, Field, Go, Panel, doing } from "../ui";

/** The names of the networks on which this wallet's key is good. */
const Networks = (p: { chain: Chain }) => <>{p.chain.networks().length > 1 ? p.chain.networks().map(n => n.name).join(" and ") : p.chain.network()?.name}</>;

export function RecoveryCode(p: { session: Session }) {
  const [code, setCode] = createSignal<string>(), show = doing(async () => { setCode(await p.session.backup()); });
  return <><h3>Recovery code</h3>
    <Show when={code()} fallback={<><p class="fine">It opens this wallet in any browser. Without it, clearing this site's data loses the wallet, unless you opened it with a Solana wallet. Safari clears the data of a site by itself when you have not used the site for seven days. It does not bring back payments that you sent and nobody has taken: only this browser can take those back.</p><Go of={show} name="Show the recovery code" quiet /></>}>
      {c => <><p class="code">{c()}</p><div class="actions"><CopyButton text={c()} name="Copy" /><button type="button" onClick={() => setCode(undefined)}>Hide</button></div><p class="fine">Whoever has it can spend what this wallet holds.</p></>}</Show></>;
}

/** To whoever has something in a wallet that only this browser has: said until they have the code. */
export function Unsaved(p: { session: Session; holds: boolean }) {
  const [open, setOpen] = createSignal(false), [code, setCode] = createSignal<string>();
  const show = doing(async () => { setCode(await p.session.backup()); setOpen(true); });
  const shut = () => { setOpen(false); setCode(undefined); };
  return <Show when={p.holds && p.session.unsaved()}><section class="panel unsaved" aria-label="Save your account"><div><strong>Only this browser has your account</strong><p class="fine">Clearing this site's data would lose it, and what it holds.</p></div><Go of={show} name="Save it" quiet />
    <Sheet title="Your recovery code" open={open()} close={shut}><p class="fine">It opens this wallet in any browser. Put it where you keep passwords. Whoever has it can spend what the wallet holds.</p>
      <p class="code">{code()}</p><CopyButton text={code() ?? ""} name="Copy it" /><div class="go"><button type="button" class="primary" onClick={() => { p.session.codeSaved(); shut(); }}>I have saved it</button></div></Sheet></section></Show>;
}

/** Take the key out of this browser. Unless a Solana wallet makes it again, its code is shown first, and whoever leaves says that they have it. */
export function SignOut(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [leaving, setLeaving] = createSignal(false), [saved, setSaved] = createSignal(false);
  const [passkey] = createResource(() => session.me()?.address, () => session.ofPasskey());
  const needs = () => leaving() && !session.hasExtension() && !session.ofSolana() && !passkey();
  const [code] = createResource(needs, () => session.backup()), [elsewhere] = createResource(leaving, () => session.openElsewhere());
  const leave = doing(async () => { await session.disconnect(); setLeaving(false); setSaved(false); });
  const unopened = () => session.view()?.links.filter(l => !l.taken) ?? [], empties = doing(async () => { for (const l of unopened()) await session.act(x => x.take(l.seed)); await leave.start(); });
  const may = () => !elsewhere.loading && (!needs() || (saved() && code.state === "ready"));
  return <><h3>Sign out</h3>
    <Show when={leaving()} fallback={<button type="button" onClick={() => setLeaving(true)}>Sign out of this browser</button>}>
      <Show when={!session.hasExtension()} fallback={<p class="fine">This site forgets the extension's account until you connect it again. The keys stay in the extension.</p>}>
        <p class="fine">This removes the wallet's key, its activity lists and the links in them from this browser, for <Networks chain={chain} />. What stays is the record of which one-time keys have signed, so that none signs twice if you come back. It has the address of your account here, and no key.</p>
        <Show when={needs()} fallback={<p class="fine">{passkey() ? "Your passkey opens it again." : "Continue with the same Solana wallet to come back."}</p>}>
          <p class="fine">The recovery code is the only way back. Without it, everything this wallet holds is lost.</p>
          <Show when={code.state === "ready" && code()} fallback={<p class="outcome" data-is={code.error ? "failed" : "busy"} role="status">{code.error ? "The code cannot be read, so this page does not sign you out." : "Reading the code…"}</p>}>
            {c => <><p class="code">{c()}</p><div class="actions"><CopyButton text={c()} name="Copy the code" /></div></>}</Show>
          <p><label class="check"><input type="checkbox" checked={saved()} onChange={e => setSaved(e.currentTarget.checked)} /> I have saved the recovery code</label></p></Show></Show>
      <Show when={unopened().length}><p class="fine">You have {some(unopened().length, "link", "links")} that nobody has opened, with {sol(unopened().reduce((n, l) => n + BigInt(l.lamports), 0n))}. Whoever has a link can still open it after you sign out. Only this browser can take the SOL back, so do that now if you want it in your account.</p></Show>
      <Show when={leaving() && elsewhere.error}><p class="fine" role="alert">This page cannot read what you did on the other networks of this site. If you sent a payment there that nobody has taken, signing out loses it for you.</p></Show>
      <For each={leaving() && !elsewhere.error ? elsewhere() ?? [] : []}>{x => <p class="fine">On {x.name} you have {some(x.count, "payment", "payments")} that nobody has taken, with {sol(x.lamports)}. To get the SOL back, go to {x.name} before you sign out.</p>}</For>
      <div class="actions"><Show when={unopened().length}><Go of={empties} name="Take it back and sign out" busy="Taking it back…" disabled={!may()} /></Show><Go of={leave} name="Sign out" quiet={unopened().length > 0} disabled={!may()} /><button type="button" onClick={() => { setLeaving(false); setSaved(false); }}>Stay</button></div></Show></>;
}

/** What this browser keeps of the account for the day nobody runs the network, to be saved where the browser is not. */
function IfItStops(p: { session: Session }) {
  const { session } = p, [passkey] = createResource(() => session.me()?.address, () => session.ofPasskey()), [kept] = createResource(() => session.view()?.account, () => session.ledger().wayOut());
  const save = () => {
    const w = kept(); if (!w) return;
    const at = URL.createObjectURL(new Blob([JSON.stringify(w, null, 1)], { type: "application/json" })), a = document.createElement("a");
    a.href = at; a.download = "solana2-way-out.json"; a.click(); setTimeout(() => URL.revokeObjectURL(at), 10_000);
  };
  return <Show when={kept.state === "ready" && kept()}>{w => <Panel title="If the network stops" note="When no batch has settled for long enough, anybody can close the vault for good, and Solana pays each account to its holder. It has to be shown the account's record, and this file has it.">
    <Facts of={[["Kept up to batch", Number(w().kept[0]!.seq).toLocaleString("en")], ["Your account then", sol(BigInt(w().kept[0]!.lamports))]]} />
    <p class="fine">Save it beside your recovery code; without the code nobody can use it. It is good until a later batch settles. This browser keeps a new one each time it reads your account, and <a href="#/docs/following">a follower</a>, which anybody can run, always has the last.{passkey() ? " A wallet that a passkey opens has no recovery code, and there is no command yet that takes its account out." : ""}</p>
    <div class="actions"><button type="button" onClick={save}>Save the file</button><a href="#/docs/following/leave-with-what-you-kept">How to leave with it</a></div></Panel>}</Show>;
}

/** The page of the wallet, where the money has pages of its own. */
export function Keys(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [code, setCode] = createSignal(""), again = doing(async () => { await session.start({ code: code() }); setCode(""); });
  return <div class="narrow">
    <h1>Your wallet</h1>
    <Show when={session.me()} fallback={<Show when={!session.opening()} fallback={<p class="lead">Reading your wallet…</p>}><p class="lead">No wallet is open in this browser.</p>
      <Show when={!session.hasExtension()}><Panel title="Open your wallet" note="Its recovery code opens it here, with what it holds on each network. The code is 12 groups of 6 letters and digits.">
        <form class="form" onInput={again.clear} onSubmit={e => { e.preventDefault(); void again.start(); }}><Field name="Recovery code" value={code()} set={setCode} area /><Go of={again} name="Open it" busy="Opening it…" /></form></Panel></Show></Show>}>{me => <>
      <p class="lead">One wallet, good on <Networks chain={chain} />. What it holds on each stays there.</p>
      <Panel title="Keys"><Facts of={[["Address on Solana", <Copy text={me().address} what="this wallet's Solana address" head={12} tail={8} />]]} />
        <Show when={!session.hasExtension()} fallback={<p class="fine">The keys and the recovery code are with the Solana² Cipherclerk extension.</p>}><RecoveryCode session={session} /></Show>
        <SignOut chain={chain} session={session} /></Panel>
      <IfItStops session={session} /></>}</Show>
  </div>;
}
