// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet that is in this browser, whatever network the page reads: its address, its recovery code, and how to leave without losing what it holds.
// One key opens the wallet on every network of this site, so nothing takes it out of the browser but the panel below.
import { For, Show, createResource, createSignal } from "solid-js";
import type { Chain } from "../chain";
import { unhex } from "../../wallet-ext/src/wire";
import { guardianSpecimen, pqtr16 } from "../lib/byte_flipper";
import { ProofLenses } from "./proof_inspector";
import { sol, some } from "../format";
import type { Session } from "../session";
import { Copy, CopyButton, Sheet, Facts, Field, Go, Panel, doing } from "../ui";

/** The names of the networks on which this wallet's key is good. */
const Networks = (p: { chain: Chain }) => <>{p.chain.networks().length > 1 ? p.chain.networks().map(n => n.name).join(" and ") : p.chain.network()?.name}</>;

export function RecoveryCode(p: { session: Session }) {
  const [code, setCode] = createSignal<string>(), show = doing(async () => { setCode(await p.session.backup()); });
  return <><h3>Recovery code</h3>
    <Show when={code()} fallback={<><p class="fine">Keep this code private. Anyone with it can spend your balance. If the browser clears its data, you’ll need the code or the Solana wallet you signed in with.</p>
      <p class="fine">The code does not restore payment links. Reclaim any unclaimed payments here before clearing your data.</p><Go of={show} name="Show the recovery code" quiet /></>}>
      {c => <><p class="code">{c()}</p><div class="actions"><CopyButton text={c()} name="Copy" /><button type="button" onClick={() => setCode(undefined)}>Hide</button></div><p class="fine">Whoever has it can spend what this wallet holds.</p></>}</Show></>;
}

/** To whoever has something in a wallet that only this browser has: said until they have the code. */
export function Unsaved(p: { session: Session; holds: boolean }) {
  const [open, setOpen] = createSignal(false), [code, setCode] = createSignal<string>();
  const show = doing(async () => { setCode(await p.session.backup()); setOpen(true); });
  const shut = () => { setOpen(false); setCode(undefined); };
  return <Show when={p.holds && p.session.unsaved()}><section class="panel unsaved" aria-label="Save your account"><div><strong>Back up your wallet</strong><p class="fine">Save your recovery code before this browser clears its data.</p></div><Go of={show} name="Show code" quiet />
    <Sheet title="Your recovery code" open={open()} close={shut}><p class="fine">Store this code with your passwords. Anyone with the code can open your wallet and spend your balance.</p>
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
        <p class="fine">Signing out removes your wallet key, saved contacts, activity and payment links from this browser for <Networks chain={chain} />. The browser keeps your account address and a record of used one-time keys to prevent signing twice.</p>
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
  return <Show when={kept.state === "ready" && kept()}>{w => <Panel title="If the network stops" note="If the vault freezes after a prolonged outage, claiming your balance on Solana requires a record of your account at the last settled batch.">
    <Facts of={[["Kept up to batch", Number(w().kept[0]!.seq).toLocaleString("en")], ["Your account then", sol(BigInt(w().kept[0]!.lamports))]]} />
    <p class="fine">This file expires when the next batch settles. For a current copy, run <a href="#/docs/following">a follower</a>.</p>
    <p class="fine">{passkey() ? "Passkey accounts have no recovery code. The withdrawal command cannot recover them yet." : "Keep this file and your wallet recovery code."}</p>
    <div class="actions"><button type="button" onClick={save}>Save account record</button><a href="#/docs/following/leave-with-what-you-kept">Withdrawal instructions</a></div></Panel>}</Show>;
}

/** The page of the wallet, where the money has pages of its own. */
export function Keys(p: { chain: Chain; session: Session }) {
  const { chain, session } = p, [code, setCode] = createSignal(""), again = doing(async () => { await session.start({ code: code() }); setCode(""); });
  const [passkey] = createResource(() => session.me()?.address, () => session.ofPasskey());
  return <div class="narrow">
    <h1>Keys and recovery</h1>
    <Show when={session.me()} fallback={
      <Show when={!session.opening()} fallback={<p class="lead" role="status">Reading your wallet…</p>}>
        <p class="lead">No wallet is open in this browser. <a href="#/you">Open an account</a>.</p>
        <Show when={!session.hasExtension()} fallback={<p class="fine">Connect Cipherclerk to access your keys.</p>}>
          <Panel title="Restore a wallet" note="Enter all 12 groups of six letters and digits. Never share this code.">
            <form class="form" onInput={again.clear} onSubmit={e => { e.preventDefault(); void again.start(); }}>
              <Field name="Recovery code" value={code()} set={setCode} area />
              <Go of={again} name="Restore wallet" busy="Restoring…" />
            </form>
          </Panel>
        </Show>
      </Show>
    }>{me => <>
      <Panel title="Your wallet" side={<a href="#/you">View balance</a>}>
        <Facts of={[["Address on Solana", <Copy text={me().address} what="this wallet's Solana address" head={12} tail={8} />]]} />
        <Show when={!session.hasExtension()} fallback={<p class="fine">Cipherclerk manages your keys and recovery code.</p>}>
          <Show when={passkey() !== undefined}>
            <Show when={!passkey()} fallback={<p class="fine">Your passkey opens this wallet. There is no recovery code. Keep the passkey as long as you hold a balance.</p>}>
              <RecoveryCode session={session} />
            </Show>
          </Show>
        </Show>
        <SignOut chain={chain} session={session} />
      </Panel>
      <IfItStops session={session} />
    </>}</Show>
    <GuardianReview />
  </div>;
}

export function GuardianReview() {
  const [raw, setRaw] = createSignal("");
  const [statement, show] = createSignal<{ fields: ReturnType<typeof pqtr16>; source: ReturnType<typeof guardianSpecimen> }>();
  const inspect = doing(async () => {
    const value = raw().trim().toLowerCase();
    if (value.length !== 240) throw new Error("PQTR16 public word width != 15. Enter 120 bytes in hex.");
    const bytes = unhex(value);
    show({ fields: pqtr16(bytes), source: guardianSpecimen(bytes) });
  });
  return <Panel title="Anonymous guardian recovery" side={<code>PQTR16</code>}>
    <ProofLenses packet="pqtr16" source={statement()?.source} verify={
      <Facts of={[["Words 0–6", "Guardian policy root"], ["Words 7–13", "Charter digest"], ["Word 14", "Recovery lane"]]} />
    } wire={<Facts of={[
      ["Wire", "SLP1 proof only"], ["Guardian identities", "0"], ["Guardian nullifiers", "0"],
      ["Replay controls", "Single open claim, timelock and seat counters"],
    ]} />}>
      <Facts of={[["Public inputs", "15 words reconstructed locally"], ["On wire", "0 guardian identities · 0 per-guardian nullifiers"]]} />
      <details class="chapter"><summary>Inspect an anonymous guardian request</summary>
        <p class="fine">Paste only the reconstructed public words. Keep recovery codes and guardian keys private. This check cannot authorize recovery.</p>
        <Field name="15 public words (little-endian hex)" area value={raw()} set={v => { show(undefined); inspect.clear(); setRaw(v); }} />
        <Go of={inspect} name="Read statement" quiet disabled={!raw().trim()} />
        <Show when={statement()}>{s => <Facts of={[
          ["Guardian policy", <Copy text={s().fields.guardianPolicyRoot} what="policy root" />],
          ["Charter", <Copy text={s().fields.charterDigest} what="charter digest" />],
          ["Lane", String(s().fields.lane)],
        ]} />}</Show>
      </details>
    </ProofLenses>
  </Panel>;
}
