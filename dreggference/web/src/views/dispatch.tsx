// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, type JSX, Show, createSignal } from "solid-js";
import { blocked, dispatch } from "../lib/action_outcome";
import { actionJson, Unanswered, Unconfirmed } from "../../wallet-ext/src/node";
import type { Chain } from "../chain";
import { said } from "../format";
import { directory } from "../objects";
import { CopyButton, Lines, type Fact } from "../ui";

export function Input(p: { name: string; label: string; initial?: string; help?: string; area?: boolean }) {
  return <label class="field"><span>{p.label}</span>
    <span class="box">{p.area ? <textarea name={p.name} rows={3} spellcheck={false} /> :
      <input name={p.name} value={p.initial ?? ""} spellcheck={false} autocapitalize="off" />}</span>
    <Show when={p.help}><small>{p.help}</small></Show>
  </label>;
}
export const SaltFee = () => <>
  <Input name="salt" label="Transaction salt" help="32 bytes in hex, as signed" />
  <Input name="fee" label="Fee in lamports" initial="0" />
</>;

type Wire = { kind: string } | { act: string };
type Draft = { request: Wire; facts: Fact[] };
type Reply = { indicative?: boolean; queued?: number; orders?: number; promised?: boolean; seq?: number | string; preconf_digest_hex?: string; root_hex?: string;
  moved?: string; zk?: boolean; address_hex?: string; gasUsed?: string; gas_used?: string };
type Review = Draft & { scope: string; network: ReturnType<Chain["network"]>; url: string };
function isReceipt(req: Wire, value: unknown): value is Reply {
  const v = value as Reply;
  if (!v || typeof v !== "object" || "error" in v) return false;
  const seq = typeof v.seq === "number" ? Number.isSafeInteger(v.seq) && v.seq >= 0 :
    typeof v.seq === "string" && /^\d+$/.test(v.seq);
  if ("act" in req) return v.indicative === true && (req.act === "root_book_order" ?
    Number.isSafeInteger(v.queued) && v.queued! > 0 : seq && Number.isSafeInteger(v.orders) && v.orders! > 0);
  if ("promised" in v) return seq && typeof v.promised === "boolean";
  // Some desks return the executed EVM result instead of a preconfirmation.
  if (!v.root_hex || !/^[a-f0-9]{64}$/.test(v.root_hex)) return false;
  if (req.kind === "evm_account_create") return !!v.address_hex && /^[a-f0-9]{64}$/.test(v.address_hex);
  return req.kind === "evm_account_step" && seq && "after_root_hex" in req && req.after_root_hex === v.root_hex;
}

const readable = (k: string) => k.replaceAll("_", " ");

/** Build once at review time. Never send while looking up a quote or retry an
 * ambiguous POST. The visible destination, object revision and request travel together. */
export function Dispatch(p: { chain: Chain; name: string; scope: string; prepare: (f: FormData) => Draft | Promise<Draft>;
  disabled?: boolean; children: JSX.Element }) {
  const { chain } = p;
  const [review, setReview] = createSignal<Review>(), [error, setError] = createSignal("");
  const [pending, setPending] = createSignal(false);
  const [busy, setBusy] = createSignal(false), [receipt, setReceipt] = createSignal<Reply>();
  let generation = 0;
  const reset = () => { generation++; setPending(false); setReview(); setError(""); setReceipt(); };
  const ready = () => !p.disabled && chain.link().is === "up" && !chain.status()?.vault?.frozen;
  const stale = (r: Review) => chain.network() !== r.network || chain.url() !== r.url || r.scope !== p.scope;
  async function prepare(form: HTMLFormElement) {
    if (busy() || !ready()) return;
    reset();
    const id = generation, network = chain.network(), url = chain.url(), scope = p.scope;
    setBusy(true);
    try {
      const draft = await p.prepare(new FormData(form));
      if (id === generation) setReview({ ...draft, scope, network, url });
    } catch (e) { if (id === generation) setError(said(e)); }
    finally { setBusy(false); }
  }
  async function send(r: Review) {
    if (busy() || !ready() || blocked(chain, r.request) || stale(r) || r !== review()) return;
    setBusy(true);
    const node = chain.node(), req = r.request;
    try {
      const reply = await dispatch(node, req);
      if (!isReceipt(req, reply)) throw new Unanswered("The node returned an incomplete receipt.");
      if (chain.network() !== r.network || chain.url() !== r.url) return;
      setReceipt(reply);
      // A preconfirmation precedes state publication. The directory will
      // refresh at the certified batch. Market actions wait for that batch.
      if ("act" in req) directory(chain).retry();
      else if (reply.root_hex) void directory(chain).refreshEvm();
    } catch (e) {
      setReview();
      setPending(e instanceof Unanswered);
      setError(e instanceof Unanswered && !(e instanceof Unconfirmed) ? new Unconfirmed(said(e)).message : said(e));
    } finally { setBusy(false); }
  }
  return <form class="form" autocomplete="off" onInput={reset} onChange={reset}
      onSubmit={e => { e.preventDefault(); if (!review()) void prepare(e.currentTarget); }}>
    <div class="form" inert={busy() || !!receipt()}>{p.children}</div>
    <Show when={!ready()}><p class="fine" role="status">{p.disabled ? "This action is unavailable in the current state." :
      chain.status()?.vault?.frozen ? "The vault is closed." : "Connect to the network before sending."}</p></Show>
    <Show when={error()}><p role={pending() ? "status" : "alert"} class="banner">{error()}</p></Show>
    <Show when={review()} fallback={<div class="actions"><button class="primary" disabled={busy() || !ready()} type="submit">
      {busy() ? "Preparing…" : "Review " + p.name}</button></div>}>{r => <>
      <Lines of={[["Node", r().url], ...r().facts]} />
      <Show when={receipt()} fallback={<>
        <Show when={blocked(chain, r().request)}>{reason => <p role="status">{reason()}</p>}</Show>
        <Show when={stale(r())}><p role="alert">The network or object changed. Review the request again.</p></Show>
        <div class="actions">
          <button type="button" class="primary" disabled={busy() || !ready() || !!blocked(chain, r().request) || stale(r())} onClick={() => void send(r())}>{busy() ? "Sending…" : "Send " + p.name}</button>
          <button type="button" disabled={busy()} onClick={reset}>Edit</button>
          <CopyButton name="Copy action JSON" text={actionJson(r().request)} />
        </div>
      </>}>{result => <>
        <p role="status">{typeof result().promised === "boolean" ?
          <>Submission receipt for <a href={"#/network/batch/" + result().seq}>batch {result().seq}</a>. {result().promised ? "Operator promise received." : "No operator promise."} Check inclusion and settlement in the batch.</> :
          result().indicative ? (result().queued ? `Indicative queue now holds ${result().queued} orders. No assets moved.` : `Indicative clear of ${result().orders} orders. No assets moved.`) : "The node returned a result."}</p>
        <Show when={result().root_hex}><Lines of={[["Resulting root", result().root_hex], ["Step", result().seq],
          ["Movement", result().moved], ["Gas used", result().gasUsed ?? result().gas_used ?? "Not reported"]]} /></Show>
        <details class="chapter"><summary>Node receipt</summary>
          <For each={Object.entries(result())}>{([k, v]) => <p class="fine">{readable(k)} <code>{JSON.stringify(v)}</code></p>}</For>
        </details>
        <button type="button" onClick={reset}>New request</button>
      </>}</Show>
    </>}</Show>
  </form>;
}
