// SPDX-License-Identifier: AGPL-3.0-or-later
// Which node this page reads, and what to do when there is none.
import { Show, createSignal } from "solid-js";
import { type Chain, HOME, LOCAL } from "../chain";
import { said } from "../format";
import { Copy, Facts, Panel, type Fact } from "../ui";
import { Finality, ProducersPanel, SealedOrders } from "./producers";

/** The commit that this page is of, and that of its WebAssembly modules, as the build found them (`scripts/commit.mjs`): 40 digits only where the sources were that commit's. */
const COMMIT = (import.meta.env.VITE_SOURCE_COMMIT as string | undefined) ?? "", MODULES = (import.meta.env.VITE_MODULES_COMMIT as string | undefined) ?? "";
const Commit = (p: { of: string }) => <Show when={/^[0-9a-f]{40}$/.test(p.of)} fallback={p.of ? p.of.replace(/^([0-9a-f]{12})[0-9a-f]{28}/, "$1") : "not said"}><a class="mono" href={SOURCE + p.of} target="_blank" rel="noopener">{p.of.slice(0, 12)}</a></Show>;
const SOURCE = "https://github.com/emberian/dregg-winter-workshop/tree/";
const RUN = `cargo build --release -p solana-squared-node --bin solana-squared
target/release/solana-squared localnet up --dir net --program solana_squared_sbf.so`;
const MANY = "target/release/solana-squared localnet up --profile samasika --dir net --program solana_squared_sbf.so";

function Address(p: { chain: Chain }) {
  const [url, setUrl] = createSignal(p.chain.url()), [wrong, setWrong] = createSignal("");
  return <form class="search" onSubmit={e => { e.preventDefault(); try { p.chain.use(url()); setWrong(""); } catch (x) { setWrong(said(x)); } }}>
    <label class="field"><span>Node</span><span class="box"><input type="url" value={url()} spellcheck={false} onInput={e => setUrl(e.currentTarget.value)} /></span></label>
    <button type="submit" class="primary">Connect</button><p class="outcome" data-is="failed" role="status">{wrong()}</p></form>;
}

const Start = () => <Panel title="Run a network here" note="It starts Solana with the vault program, a sequencer, four committee members, two provers, a watchtower and a light client, each as a process.">
  <pre>{RUN}</pre><p class="fine">The light client then answers at <Copy text={LOCAL} what="the address" head={30} tail={0} />. The program is built by <code>cargo build-sbf</code> in <code>dsig-v2/crates/solana-squared-sbf</code>.</p>
  <h3>With four producers</h3><p class="note">In place of one sequencer, this starts four producers with stakes of their own on that Solana. They draw for the right to make each batch, vote on it by stake, and take sealed orders. A batch comes about every 16 seconds.</p><pre>{MANY}</pre></Panel>;

/** The page's shape while the first answers come. */
const Outline = () => <div class="stage outline" role="status" aria-label="Asking the network"><div class="stage-head"><span class="skeleton" /><span class="skeleton" /></div><div class="card"><span class="skeleton" /><span class="skeleton" /><span class="skeleton" /></div><div class="stage-side"><span class="skeleton" /></div></div>;

export function Offline(p: { chain: Chain; embedded?: boolean }) {
  const why = () => { const l = p.chain.link(); return l.is === "down" ? l.why : undefined; };
  return <Show when={why()} fallback={<Outline />}>
    <Show when={p.embedded} fallback={<h1>The network does not answer</h1>}><h2 class="part">The network does not answer</h2></Show>
    <p class="banner" role="alert">{why()} <span class="mono">{p.chain.url()}</span></p>
    <Show when={p.chain.stranger()}><p><button type="button" onClick={() => p.chain.accept()}>Use the network that is there now</button></p></Show>
    <div class="columns"><Panel title="Another node" class="wide" note="This page tries again by itself."><Address chain={p.chain} /></Panel><Show when={HOME === LOCAL} fallback={<Panel title="What you can do"><p class="empty">The network behind this page is a test network. It may come back by itself. Until it does, nothing here can be sent or withdrawn. Your keys stay in this browser.</p></Panel>}><Start /></Show></div>
  </Show>;
}

export function NodePage(p: { chain: Chain }) {
  const s = () => p.chain.status(), up = () => p.chain.link().is === "up";
  return <>
    <h1>The node this page reads</h1>
    <div class="columns"><div class="stack wide">
      <Panel title="Address" note="This page reads the network from one node and checks what it says: signatures, data and accounts. A node can still withhold something, such as an account.">
        <Address chain={p.chain} />
        <Facts of={[["Now", up() ? "Answers" : p.chain.link().is === "down" ? (p.chain.link() as { why: string }).why : "Connecting", up() ? "good" : "bad"],
          ...(s() ? [["Role", s()!.role], ["Its program is of", <Commit of={s()!.build ?? "a commit that the node does not name"} />, /^[0-9a-f]{40}$/.test(s()!.build ?? "") ? undefined : "bad"], ["Batches made by", s()!.producers ? s()!.producers!.list.length + " producers, by stake" : "one sequencer"], ["Certified up to", s()!.certified_seq === null ? "no batch yet" : "batch " + s()!.certified_seq], ["Solana slot", s()!.l1_slot.toLocaleString("en-US")],
            ["Solana answered", s()!.l1?.error ?? (s()!.l1?.answered_ms_ago == null ? "not yet" : s()!.l1!.answered_ms_ago + " ms before"), s()!.l1?.error ? "bad" : undefined]] as Fact[] : [])]} />
      </Panel>
      <Show when={s()?.producers}>{of => <ProducersPanel of={of()} />}</Show>
      <Show when={s()?.sealed}>{of => <SealedOrders of={of()} now={p.chain.round()} many={!!s()?.producers} />}</Show>
      </div>
      <div class="stack"><Show when={s()?.producers}>{of => <Finality of={of()} />}</Show><Panel title="This page"><Facts of={[["Built from", <Commit of={COMMIT} />], ["Its WebAssembly modules", <Commit of={MODULES} />]]} />
        <p class="fine">Your wallet's keys are in this page while it is open, so you trust whoever serves it. This is what their build says of its sources. A link is a commit of the public source that the build found unchanged; to check it, build that commit and compare the files.</p></Panel><Start /></div>
    </div>
  </>;
}
