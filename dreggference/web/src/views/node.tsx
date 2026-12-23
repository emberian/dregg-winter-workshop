// SPDX-License-Identifier: AGPL-3.0-or-later
// Which node this page reads, and what to do when there is none.
import { Show, createSignal } from "solid-js";
import { type Chain, HOME, LOCAL } from "../chain";
import { said } from "../format";
import { Copy, Facts, Panel, type Fact } from "../ui";

const RUN = `cargo build --release -p solana-squared-node --bin solana-squared
target/release/solana-squared localnet up --dir net --program solana_squared_sbf.so`;
const ONION = "solana-squared onion-gateway --route route.toml";

function Address(p: { chain: Chain }) {
  const [url, setUrl] = createSignal(p.chain.url()), [wrong, setWrong] = createSignal("");
  return <form class="search" onSubmit={e => { e.preventDefault(); try { p.chain.use(url()); setWrong(""); } catch (x) { setWrong(said(x)); } }}>
    <label class="field"><span>Node, or your onion gateway</span><span class="box"><input type="url" value={url()} spellcheck={false} onInput={e => setUrl(e.currentTarget.value)} /></span></label>
    <button type="submit" class="primary">Connect</button><p class="outcome" data-is="failed" role="status">{wrong()}</p></form>;
}

const Start = () => <Panel title="Run a network here" note="It starts Solana with the vault program, a sequencer, four committee members, two provers, a watchtower and a light client, each as a process.">
  <pre>{RUN}</pre><p class="fine">The light client then answers at <Copy text={LOCAL} what="the address" head={30} tail={0} />. The program is built by <code>cargo build-sbf</code> in <code>dsig-v2/crates/solana-squared-sbf</code>.</p></Panel>;

export function Offline(p: { chain: Chain }) {
  const why = () => { const l = p.chain.link(); return l.is === "down" ? l.why : undefined; };
  return <Show when={why()} fallback={<p class="empty wait" role="status">Asking {p.chain.url()}…</p>}>
    <h1>No ledger to show</h1>
    <p class="banner" role="alert">{why()} <span class="mono">{p.chain.url()}</span></p>
    <Show when={p.chain.stranger()}><p><button type="button" onClick={() => p.chain.accept()}>Pin the network that is there now</button></p></Show>
    <div class="columns"><Panel title="Another node" class="wide" note="This page tries again by itself."><Address chain={p.chain} /></Panel><Show when={HOME === LOCAL} fallback={<Panel title="It may come back"><p class="empty">The network behind this page is an experiment that one operator runs. If it stays away, there is nothing you can do from here.</p></Panel>}><Start /></Show></div>
  </Show>;
}

export function NodePage(p: { chain: Chain }) {
  const s = () => p.chain.status(), up = () => p.chain.link().is === "up";
  return <>
    <h1>The node this page reads</h1>
    <div class="columns">
      <Panel title="Address" class="wide" note="A node is not believed. This page checks headers, batches and accounts itself. The list of notes is the node's word: one it makes up cannot be spent, and one it keeps back is missing.">
        <Address chain={p.chain} />
        <Facts of={[["Now", up() ? "answers" : p.chain.link().is === "down" ? (p.chain.link() as { why: string }).why : "connecting", up() ? "good" : "bad"],
          ...(s() ? [["Role", s()!.role], ["Certified up to", s()!.certified_seq === null ? "no batch yet" : "batch " + s()!.certified_seq], ["Solana slot", s()!.l1_slot.toLocaleString("en-US")],
            ["Solana answered", s()!.l1?.error ?? (s()!.l1?.answered_ms_ago == null ? "not yet" : s()!.l1!.answered_ms_ago + " ms before"), s()!.l1?.error ? "bad" : undefined]] as Fact[] : [])]} />
      </Panel>
      <div class="stack"><Start /><Panel title="Hide who asks" note="Two relays carry each request in layers. The node does not learn who asks, and the relays do not learn what. Give the wallet and this page the gateway's address."><pre>{ONION}</pre></Panel></div>
    </div>
  </>;
}
