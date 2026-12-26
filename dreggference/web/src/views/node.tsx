// SPDX-License-Identifier: AGPL-3.0-or-later
// Which node this page reads, and what to do when there is none.
import { For, Match, Show, Switch, createResource, createSignal } from "solid-js";
import { type Chain, HOME, LOCAL, asked } from "../chain";
import { Reader, base58, count, said, some } from "../format";
import { Copy, Facts, Panel, type Fact, bad, good } from "../ui";
import { Reference } from "./explorer/parts";

/** The commit that this page is of, and that of its WebAssembly modules, as the build found them (`scripts/commit.mjs`): 40 digits only where the sources were that commit's. */
const COMMIT = (import.meta.env.VITE_SOURCE_COMMIT as string | undefined) ?? "", MODULES = (import.meta.env.VITE_MODULES_COMMIT as string | undefined) ?? "";
const Commit = (p: { of: string }) => <Show when={/^[0-9a-f]{40}$/.test(p.of)} fallback={p.of ? p.of.replace(/^([0-9a-f]{12})[0-9a-f]{28}/, "$1") : "Unspecified"}><a class="mono" href={SOURCE + p.of} target="_blank" rel="noopener">{p.of.slice(0, 12)}</a></Show>;
const SOURCE = "https://github.com/emberian/dregg-winter-workshop/tree/";

function Address(p: { chain: Chain }) {
  const [url, setUrl] = createSignal(p.chain.url()), [wrong, setWrong] = createSignal("");
  function connect(address: string) {
    try { p.chain.use(address); setUrl(p.chain.url()); setWrong(""); }
    catch (x) { setWrong(said(x)); }
  }
  return <>
    <form class="search node-address" onSubmit={e => { e.preventDefault(); connect(url()); }}>
      <label class="field"><span>Node URL</span><span class="box">
        <input type="url" required value={url()} autocomplete="off" spellcheck={false} autocapitalize="off"
          aria-invalid={!!wrong()} onInput={e => { setUrl(e.currentTarget.value); setWrong(""); }} />
      </span></label>
      <button type="submit" class="primary">Connect</button>
      <Show when={wrong()}><p class="outcome" data-is="failed" role="alert">{wrong()}</p></Show>
    </form>
    <Show when={p.chain.url() !== HOME}><button type="button" class="text" onClick={() => connect(HOME)}>Reconnect to the default node</button></Show>
  </>;
}

const Start = () => <Panel title="Run your own node">
  <p class="note">For a local network, connect to the light client at <Copy text={LOCAL} what="local node URL" head={30} tail={0} /> after startup.</p>
  <nav class="guide-links" aria-label="Node guides">
    <a href="#/docs/localnet">Start a local network</a>
    <a href="#/docs/localnet/many-producers">Run with multiple producers</a>
    <a href="#/docs/following">Follow another network</a>
    <a href="#/docs/monitoring">Diagnose a stalled node</a>
  </nav>
</Panel>;

function ConnectionError(p: { chain: Chain }) {
  const why = () => { const l = p.chain.link(); return l.is === "down" ? l.why : undefined; };
  return <Show when={why()}>{reason => <>
    <p class="banner" role="alert">{reason()}</p>
    <Show when={p.chain.stranger()} fallback={<p class="note">Reconnecting automatically. You can also switch nodes.</p>}>
      <p class="note">Only continue if you trust the new vault and committee at this address.</p>
      <button type="button" onClick={() => p.chain.accept()}>Trust the new network at this URL</button>
    </Show>
  </>}</Show>;
}

/** The page's shape while the first answers come. */
const Outline = () => <div class="stage outline" role="status" aria-label="Asking the network"><div class="stage-head"><span class="skeleton" /><span class="skeleton" /></div><div class="card"><span class="skeleton" /><span class="skeleton" /><span class="skeleton" /></div><div class="stage-side"><span class="skeleton" /></div></div>;

export function Offline(p: { chain: Chain; embedded?: boolean }) {
  return <Show when={p.chain.link().is === "down"} fallback={<Outline />}>
    <Show when={p.embedded} fallback={<h1>Node unavailable</h1>}><h2 class="part">Node unavailable</h2></Show>
    <div class="columns">
      <Panel title="Connection" class="wide">
        <p class="mono">{p.chain.url()}</p>
        <ConnectionError chain={p.chain} />
        <Address chain={p.chain} />
      </Panel>
      <Show when={HOME === LOCAL} fallback={<Panel title="While disconnected">
        <p>Payments and withdrawals are unavailable. Your keys stay on your device.</p>
        <a href="#/docs">Read the documentation</a>
      </Panel>}><Start /></Show>
    </div>
  </Show>;
}

export function NodePage(p: { chain: Chain }) {
  const { chain } = p, s = () => chain.status(), link = () => chain.link().is;
  const batch = (seq: number | null) => seq === null ? "None yet" : <a href={"#/network/batch/" + seq}>Batch {count(seq)}</a>;
  const header = (): Fact => {
    const light = chain.light(), ok = good(light);
    if (bad(light)) return ["Header check", <>Failed. {bad(light)}</>, "bad"];
    if (ok && ok.postState === chain.state()?.commitment) return ["Header check", <>Verified batch {ok.seq} ({some(ok.signers, "signature")})</>, "good"];
    return ["Header check", "No verified header", "quiet"];
  };
  return <>
    <h1>Network node</h1>
    <div class="columns">
      <div class="stack wide">
        <Panel title="Connection" side={<span role="status" data-tone={link() === "up" ? "good" : link() === "down" ? "bad" : "quiet"}>{link() === "up" ? "Connected" : link() === "down" ? "Disconnected" : "Connecting…"}</span>}>
          <Address chain={chain} />
          <Show when={link() === "down"}><p class="mono">{chain.url()}</p></Show>
          <ConnectionError chain={chain} />
          <Show when={chain.network()}>{n => <>
            <Facts of={[["Network", <a href="#/docs/about">{n().name}</a>], ["Active URL", <span class="mono">{chain.url()}</span>], ["Node role", s()?.role ?? "Unknown"], header()]} />
            <p class="fine">The browser checks the latest state against the committee’s signatures. A connected node can still withhold data.</p>
          </>}</Show>
        </Panel>
        <Show when={s()}>{status => <Panel title={link() === "up" ? "Chain status" : "Last known status"} side={<a href="#/network/batches">Explore batches</a>}>
          <Facts of={[
            ["Batch production", <a href="#/network/participants">{status().producers ? some(status().producers!.list.length, "producer") + " by stake" : "One sequencer"}</a>],
            ["Last certified", batch(status().certified_seq)],
            ["Last settled", status().vault ? batch(status().vault!.seq ? status().vault!.seq - 1 : null) : "Unknown"],
            ["Solana slot", count(status().l1_slot)],
            ["Last RPC response", status().l1?.error ?? (status().l1?.answered_ms_ago == null ? "Unknown" : count(status().l1!.answered_ms_ago!) + " ms before status update"), status().l1?.error ? "bad" : "quiet"],
          ]} />
        </Panel>}</Show>
        <nav class="guide-links" aria-label="Network activity">
          <a href="#/network/provers">Proving jobs</a>
          <a href="#/network/sealed">Sealed orders</a>
          <a href="#/network/chains">Followed chains</a>
        </nav>
      </div>
      <aside class="stack">
        <Panel title="Source versions">
          <Facts of={[["Node", <Commit of={s()?.build ?? ""} />], ["Web app", <Commit of={COMMIT} />], ["WebAssembly", <Commit of={MODULES} />]]} />
          <p class="fine">These are the commits each build reports. To verify the code serving your wallet, rebuild the linked commits and compare the files.</p>
        </Panel>
        <Start />
      </aside>
    </div>
    <Reference chain={chain} paths={["/network", "/status", "/state"]} />
  </>;
}

type RecordSpan = { chain: string; genesis?: string; recorded: number; newest?: bigint; hash?: string };

/** Display the heights and hashes the node reports, without asserting finality.
 * Mirrors Followed::write (chains.rs), Light::write (chain_heads.rs) and
 * Blocks/Slots::write (market_evidence.rs). Skip large tables instead of retaining each record. */
function followed(hex: string): RecordSpan[] {
  const r = new Reader(hex), spans: RecordSpan[] = [];
  const check = (valid: boolean) => { if (!valid) throw new Error("Unrecognized chain record format."); };
  const present = () => { const tag = r.u8(); check(tag <= 1); return tag === 1; };
  for (let remaining = r.u32(); remaining > 0; remaining--) {
    const id = r.u64(), length = r.u32(), recorded = r.u32();
    const chain = id === 1n ? "Ethereum" : id === 8453n ? "Base" : id === 4663n ? "Robinhood Chain" : "EVM chain " + id;
    check(length === 4 + recorded * 72);
    if (recorded) {
      r.take((recorded - 1) * 72);
      spans.push({ chain, recorded, newest: r.u64(), hash: r.hex(32) });
      r.take(32);
    } else spans.push({ chain, recorded });
    r.take(r.u32() * 40);
    if (present()) {
      r.take(8 + 32);
      if (present()) r.take(32);
    }
  }
  for (let remaining = r.u32(); remaining > 0; remaining--) {
    const genesis = base58(r.hex(32)), length = r.u32(), end = r.at + length;
    const span: RecordSpan = { chain: "Solana", genesis, recorded: r.u32() };
    for (let i = 0; i < span.recorded; ++i) {
      const n = r.u32();
      if (i + 1 === span.recorded) {
        check(n >= 48 && new TextDecoder().decode(r.take(8)) === "SOLANCH2");
        span.newest = r.u64();
        span.hash = base58(r.hex(32));
        r.take(n - 48);
      } else r.take(n);
    }
    check(r.at === end);
    spans.push(span);
  }
  check(!r.left);
  return spans;
}

export function Chains(p: { chain: Chain }) {
  const { chain } = p;
  const [records, { refetch }] = createResource(
    () => chain.network() && chain.runs().markets && chain.state() ? chain.url() + "/" + chain.state()!.batches : undefined,
    async () => {
      const data = await asked<{ followed_hex: string } | null>(chain.node(), "/chains");
      return data ? followed(data.followed_hex) : [];
    });
  return <>
    <p class="lead">Market rules can use prices from other chains. <a href="#/docs/operating/follow-other-chains">How nodes follow a chain</a></p>
    <Switch fallback={<p class="empty" role="status">Loading chain records…</p>}>
      <Match when={!chain.runs().markets}><p class="empty">This network has no markets.</p></Match>
      <Match when={records.error}><p class="banner" role="alert">
        Chain records unavailable. {said(records.error)}{" "}
        <button type="button" class="text" onClick={() => void refetch()}>Retry</button>
      </p></Match>
      <Match when={records.latest}>{rows =>
        <Show when={rows().length} fallback={<p class="empty">The node reports no followed chains.</p>}>
          <table class="stacks">
            <thead><tr><th scope="col">Chain</th><th scope="col">Recorded</th><th scope="col">Latest height</th><th scope="col">Hash</th></tr></thead>
            <tbody><For each={rows()}>{row => <tr>
              <td data-name="Chain">{row.chain} <Show when={row.genesis}>{g => <Copy text={g()} what="genesis hash" />}</Show></td>
              <td data-name="Recorded">{some(row.recorded, row.genesis ? "slot" : "block")}</td>
              <td data-name="Latest height">{row.newest === undefined ? "–" : count(row.newest)}</td>
              <td data-name="Hash"><Show when={row.hash} fallback="–">{h => <Copy text={h()} what="latest hash" />}</Show></td>
            </tr>}</For></tbody>
          </table>
          <p class="fine">These are the node’s reported heights. They may lag the latest blocks or slots.</p>
        </Show>
      }</Match>
    </Switch>
    <Reference chain={chain} paths={["/chains"]} />
  </>;
}
