// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet that is in this browser, whatever network the page reads: its address, its recovery code, and how to leave without losing what it holds.
// One key opens the wallet on every network of this site, so nothing takes it out of the browser but the panel below.
import { For, Show, createResource, createSignal, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { unhex } from "../../wallet-ext/src/wire";
import { pqtr16 } from "../lib/pqtr16";
import { parseNameLocator } from "../lib/zooko_resolver";
import { escapeCommand, followerPlace } from "../lib/way_out";
import { sol, some, units } from "../format";
import type { Session } from "../session";
import { Bar, Copy, CopyButton, Sheet, Facts, Field, Go, Lenses, Panel, doing } from "../ui";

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
  onCleanup(session.watchLinks(() => leaving() ? "all" : 0));
  const [passkey] = createResource(() => session.me()?.address, () => session.ofPasskey());
  const needs = () => leaving() && !session.hasExtension() && !session.ofSolana() && !passkey();
  const [code] = createResource(needs, () => session.backup()), [elsewhere] = createResource(leaving, () => session.openElsewhere());
  const [here] = createResource(leaving, () => session.refreshLinks());
  const leave = doing(async () => { await session.disconnect(); setLeaving(false); setSaved(false); });
  const unopened = () => session.view()?.links.filter(l => !l.taken) ?? [];
  const empties = doing(async () => {
    await session.refreshLinks();
    for (const l of unopened()) await session.act(x => x.take(l.seed));
    await leave.start();
  });
  const may = () => !here.loading && !elsewhere.loading && (!needs() || (saved() && code.state === "ready"));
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
  const accountCmd = () => escapeCommand("code", { address: session.me()?.address });
  const notesCmd = () => escapeCommand("notes");
  return <Show when={kept.state === "ready" && kept()}>{w => <Panel title="If the network stops" note="If the vault freezes after a prolonged outage, claiming your balance on Solana requires a record of your account at the last settled batch.">
    <Facts of={[["Kept up to batch", Number(w().kept[0]!.seq).toLocaleString("en")], ["Your account then", sol(BigInt(w().kept[0]!.lamports))]]} />
    <p class="fine">This file has your public account and none of your private notes. To take notes out you need your recovery code and <a href="#/docs/following">a follower</a> that kept the network’s history.</p>
    <p class="fine">This file expires when the next batch settles. For a current copy, run <a href="#/docs/following">a follower</a>.</p>
    <p class="fine">{passkey() ? "Your passkey signs frozen-vault withdrawals directly on this site’s origin (or exports a signed, secret-free bundle for the command). Because WebAuthn passkeys only answer on the origin they were created on, export a signed bundle while this site is up if you cannot rely on the site staying served." : "Keep this file and your wallet recovery code, or withdraw directly in this browser."}</p>
    <p class="fine">{followerPlace()}</p>
    <Show when={!passkey()}>
      <div class="snippet">
        <pre><code>{accountCmd()}</code></pre>
        <CopyButton text={accountCmd()} name="Copy account escape command" />
      </div>
      <div class="snippet">
        <pre><code>{notesCmd()}</code></pre>
        <CopyButton text={notesCmd()} name="Copy private notes escape command" />
      </div>
    </Show>
    <div class="actions"><a class="button primary" href="#/you/escape">Frozen exit door</a><button type="button" onClick={save}>Save account record</button><a href="#/docs/following/leave-with-what-you-kept">Withdrawal instructions</a></div></Panel>}</Show>;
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
        <div data-wallet-solana-address={me().address}>
          <Facts of={[["Address on Solana", <Copy text={me().address} what="this wallet's Solana address" head={12} tail={8} />]]} />
        </div>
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
    <Show when={session.me()?.address && !session.waits() && !session.elsewhere() && JSON.stringify([session.me()?.address, chain.network()?.vault])} keyed>
      {_id => <GuardianReview session={session} />}
    </Show>
    <Show when={!session.me()}><GuardianReview session={session} /></Show>
    <SpendingTiers />
  </div>;
}

// The guarded SOL account has three caps, shared exposure, and a drawdown
// floor only on Standard. Quote a single payment with no earlier exposure.
function SpendingTiers() {
  const [peak, setPeak] = createSignal(""), [payment, setPayment] = createSignal("");
  const [hot, setHot] = createSignal(""), [windowCap, setWindow] = createSignal(""), [tx, setTx] = createSignal("");
  const [loss, setLoss] = createSignal(10);
  const rows = () => {
    const high = units(peak(), 9), amount = units(payment(), 9), limit = units(windowCap(), 9);
    const quick = units(hot(), 9), one = units(tx(), 9);
    if (!high || !amount || limit === undefined || quick === undefined || one === undefined) return;
    if ([high, amount, limit, quick, one].some(n => n >= 1n << 64n)) return;
    if (one > quick || quick > limit) return;
    const min = (a: bigint, b: bigint) => a < b ? a : b;
    return [
      { name: "Hot", cap: min(one, high), why: "Per payment, within " + sol(quick) + " per window" },
      { name: "Standard", cap: min(limit, high * BigInt(loss()) / 100n), why: "Keep at least " + (100 - loss()) + "% of peak value" },
      { name: "Cold", cap: min(limit, high), why: "Full window cap, separate device approval" },
    ].map(r => ({ ...r, amount }));
  };
  return <Panel title="Spending tiers" note="Test a SOL payment at peak balance, with no earlier spending in the window. This preview cannot change your wallet limits.">
    <div class="form">
      <Field name="Peak balance" numeric unit="SOL" value={peak()} set={setPeak} />
      <Field name="Proposed payment" numeric unit="SOL" value={payment()} set={setPayment} />
      <Field name="Hot per payment" numeric unit="SOL" value={tx()} set={setTx} />
      <Field name="Hot per window" numeric unit="SOL" value={hot()} set={setHot} />
      <Field name="Standard and Cold per window" numeric unit="SOL" value={windowCap()} set={setWindow} />
      <label class="field">Standard drawdown limit, {loss()}%
        <input type="range" min="0" max="100" value={loss()} onInput={e => setLoss(+e.currentTarget.value)} />
      </label>
      <Show when={rows()} fallback={<p class="fine">Enter a positive balance and payment. Set the three limits from smallest to largest.</p>}>
        {list => <div aria-live="polite"><For each={list()}>{r =>
          <div>
            <strong>{r.name}</strong> {r.amount > r.cap ? "Over by " + sol(r.amount - r.cap) : sol(r.cap - r.amount) + " left"}
            <div class="budget-track">
              <Bar of={r.cap ? Number(r.amount) / Number(r.cap) : 1} tone={r.amount > r.cap ? "bad" : "good"} />
            </div>
            <small>{sol(r.amount)} of {sol(r.cap)}. {r.why}.</small>
          </div>
        }</For></div>}
      </Show>
    </div>
  </Panel>;
}

type Friend = { name: string; owner: string; changes: string };
// PQTR16 has eight positions. A smaller group needs one clause for each
// winning subset of size t. packed() has room for seven such clauses.
function encodable(n: number, t: number) {
  let groups = 1;
  for (let k = 1; k <= t; ++k) groups = groups * (n - k + 1) / k;
  return t > 0 && t <= n && (n === 8 || groups <= 7);
}

function Friends(p: { session: Session }) {
  const [query, setQuery] = createSignal(""), [friends, setFriends] = createSignal<Friend[]>([]);
  const [need, setNeed] = createSignal(1), [step, setStep] = createSignal(1);
  const check = async (input: string) => {
    const loc = parseNameLocator(input);
    if (loc.kind !== "GlobalHandle" && !(loc.kind === "LocalPetname" && loc.explicit))
      throw new Error("Enter @handle or ~ followed by a saved name.");
    const f = await p.session.find(input);
    if (!f || f.warning) throw new Error("Couldn’t verify this person. Check their handle in Names.");
    if (p.session.view()?.names.includes(f.name) || f.account && f.account === await p.session.accountKey())
      throw new Error("Choose someone outside your own wallet.");
    return { name: f.name, owner: f.owner, changes: f.changes };
  };
  const add = doing(async () => {
    const input = query().trim(), f = await check(input);
    if (input !== query().trim()) return;
    if (friends().some(x => x.owner === f.owner || x.name === f.name)) throw new Error("This person is already on your list.");
    if (friends().length >= 8) throw new Error("Choose at most eight friends.");
    setFriends([...friends(), f]); setQuery("");
  });
  const review = doing(async () => {
    if (!encodable(friends().length, need())) throw new Error("Choose a supported threshold.");
    for (const f of friends()) {
      const now = await check("@" + f.name);
      if (now.owner !== f.owner || now.changes !== f.changes) throw new Error("@" + f.name + " changed. Remove and check this friend again.");
    }
    setStep(3);
  });
  return <div class="form">
    <p class="fine">Private draft for this page only. Adding friends here sends no invitations and does not activate recovery.</p>
    <h3>{["1. Choose friends", "2. Set approvals", "3. Review your group"][step() - 1]}</h3>
    <Show when={step() === 1 && friends().length < 8}>
      <Field name="Friend’s handle or petname" value={query()} set={v => { setQuery(v); add.clear(); }} placeholder="@alice or ~Alex" />
      <Go of={add} name="Check and add friend" busy="Checking directory…" disabled={!query().trim()} quiet />
    </Show>
    <ul class="rows"><For each={friends()}>{f =>
      <li><b>@{f.name}</b>
        <Show when={step() === 1}><button type="button" disabled={add.state().is === "busy"}
          onClick={() => { setFriends(list => list.filter(x => x !== f)); add.clear(); }}>Remove</button></Show>
      </li>
    }</For></ul>
    <Show when={step() === 1}>
      <button type="button" class="primary" disabled={friends().length < 2 || add.state().is === "busy"}
        onClick={() => { setNeed(Math.ceil((friends().length + 1) / 2)); setStep(2); }}>Set approvals</button>
      <small>Choose 2 to 8 different people. Confirm each handle with its owner.</small>
    </Show>
    <Show when={step() === 2}>
      <label class="field">Friends required
        <select value={String(need())} disabled={review.state().is === "busy"} onChange={e => { review.clear(); setNeed(+e.currentTarget.value); }}>
          <For each={friends()}>{(_, i) => <option value={i() + 1}>{i() + 1} of {friends().length}</option>}</For>
        </select>
      </label>
      <p>{friends().length - need()} friends could be unavailable. Any {need()} could act together.</p>
      <Show when={!encodable(friends().length, need())}><p class="notice">This group needs more rules than the guardian proof supports. Change the threshold or use eight friends.</p></Show>
      <Go of={review} name="Recheck and review" busy="Checking each friend…" disabled={!encodable(friends().length, need())} />
    </Show>
    <Show when={step() === 3}>
      <strong>{need()} of {friends().length} friends required</strong>
      <p>Complete enrollment with the custody signer. It needs eight distinct schedule commitments, including any unused seats. Verify each friend privately before installing the policy.</p>
      <p class="notice">No policy installed. Keep your current way back into this wallet.</p>
    </Show>
    <Show when={step() !== 1}><button type="button" disabled={review.state().is === "busy"} onClick={() => { review.clear(); setStep(step() - 1); }}>Back</button></Show>
  </div>;
}

export function GuardianReview(p: { session?: Session }) {
  const [raw, setRaw] = createSignal("");
  const [statement, show] = createSignal<ReturnType<typeof pqtr16>>();
  const inspect = doing(async () => {
    const value = raw().trim().toLowerCase();
    if (value.length !== 240) throw new Error("PQTR16 public word width != 15. Enter 120 bytes in hex.");
    show(pqtr16(unhex(value)));
  });
  return <Panel title="Recovery with friends (not available yet)" note="Friends would approve a change of devices privately, and the chain would check one proof for the whole group.">
    <p class="notice">No account made on this site can use this. If your wallet has a recovery code, save it. You can try out a choice of friends here, and it changes nothing.</p>
    <p>On chain, the proof reveals 0 guardian identities and 0 per-guardian nullifiers. The verifier reconstructs 15 public words.</p>
    <Show when={p.session?.me() && p.session} fallback={<p class="fine"><a href="#/you">Open a wallet</a> to choose friends by handle or petname.</p>}>
      {session => <Friends session={session()} />}
    </Show>
    <details class="chapter"><summary>Inspect an anonymous guardian request</summary>
    <p class="fine">PQTR16 verification</p>
    <Lenses verify={
      <Facts of={[["Words 0–6", "Guardian policy root"], ["Words 7–13", "Charter digest"], ["Word 14", "Recovery lane"]]} />
    } wire={<Facts of={[
      ["Wire", "SLP1 proof only"], ["Guardian identities", "0"], ["Guardian nullifiers", "0"],
      ["Replay controls", "Single open claim, timelock and seat counters"],
    ]} />}>

        <p class="fine">Paste only the reconstructed public words. Keep recovery codes and guardian keys private. This check cannot authorize recovery.</p>
        <Field name="15 public words (little-endian hex)" area value={raw()} set={v => { show(undefined); inspect.clear(); setRaw(v); }} />
        <Go of={inspect} name="Read statement" quiet disabled={!raw().trim()} />
        <Show when={statement()}>{s => <Facts of={[
          ["Guardian policy", <Copy text={s().guardianPolicyRoot} what="policy root" />],
          ["Charter", <Copy text={s().charterDigest} what="charter digest" />],
          ["Lane", String(s().lane)],
        ]} />}</Show>
    </Lenses>
    </details>
  </Panel>;
}
