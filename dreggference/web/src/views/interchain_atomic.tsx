// SPDX-License-Identifier: AGPL-3.0-or-later
// Historical price evidence is read-only. Live orders are separate from the recorded blocks.
import { ErrorBoundary, For, Show } from "solid-js";
import { hex } from "../../wallet-ext/src/wire";
import type { Chain as LiveChain } from "../chain";
import captured from "../interchain_capture.json";
import { type Bytes, type Capture, type ChainName, type Followed, type Trust, follow, partsOf, trustOf } from "../interchain_atomic";
import { count } from "../format";
import type { Session } from "../session";
import { Badge, Copy, type Fact, Facts, Panel, TheoremChip } from "../ui";
import { EvmOnboardingCard } from "./evm_onboarding_card";
import { Orders } from "./layers";
import "./interchain_atomic.css";

const CAPTURE = captured as unknown as Capture;
const x = (b: Bytes) => "0x" + hex(b), usd = (cents: bigint) => "$" + (Number(cents) / 100).toFixed(2);
const MARKET = "panzk/lean/Solana/MarketAccount.lean";

const CHAINS = ["base", "robinhood"] as const;
const blockTime = (block: Followed) => new Date(Number(block.timestamp) * 1000).toISOString().replace("T", " ").slice(0, 16) + " UTC";
const priceFor = (block: Followed) => usd(block.price.usdE8 / 10n ** 6n);
function readChain(id: ChainName) {
  const trust = trustOf(CAPTURE, id), proof = partsOf(CAPTURE, id);
  return { trust, block: follow(proof, trust) };
}

function ChainRow(p: { id: ChainName }) {
  const { trust, block } = readChain(p.id);
  return <tr>
    <td><a href={"#/markets/interchain/" + p.id}>{trust.name}</a></td>
    <td data-name="Asset">{trust.token.symbol}</td>
    <td data-name="Price" class="n">{priceFor(block)}</td>
    <td data-name="Block" class="n">{count(block.blockNumber)}</td>
    <td data-name="Block time">{blockTime(block)}</td>
  </tr>;
}

export function InterchainAtomic(p: { at?: string; chain?: LiveChain | undefined; session?: Session | undefined }) {
  const selected = () => CHAINS.find(id => id === p.at);
  return <div class="stack ia">
    <p class="crumbs"><a href="#/markets">Markets</a>
      <Show when={p.at}><a href="#/markets/interchain">Interchain</a></Show>
    </p>
    <Show when={p.at !== "bridge"} fallback={<>
      <div class="ia-toolbar"><h1>Private bridge desk</h1><a href="#/markets/interchain">Recorded prices</a></div>
      <EvmOnboardingCard chain={p.chain} session={p.session} />
    </>}>
    <Show when={selected()} keyed fallback={<>
      <div class="ia-toolbar"><h1>Interchain</h1><a class="ia-desk-link" href="#/markets/interchain/bridge">Open private bridge desk →</a></div>
      <Show when={p.at}><p class="banner" role="alert">Unknown chain. Select a recorded block below.</p></Show>
      <Panel title="Recorded prices" note="Select a chain to check the recorded block and its price proof. Prices are historical.">
        <table class="stacks">
          <thead><tr><th>Chain</th><th>Asset</th><th class="n">Price</th><th class="n">Block</th><th>Block time</th></tr></thead>
          <tbody><For each={CHAINS}>{id =>
            <ErrorBoundary fallback={<tr><td colspan={5}>Could not verify the recorded block for {CAPTURE.chains[id].name}.</td></tr>}>
              <ChainRow id={id} />
            </ErrorBoundary>
          }</For></tbody>
        </table>
      </Panel>
      <Show when={p.chain?.runs().layers && p.chain}>{chain => <Orders chain={chain()} />}</Show>
    </>}>{id => <>
      <div class="ia-toolbar">
        <h1>{CAPTURE.chains[id].name}</h1>
        <nav class="ia-chains" aria-label="Chain">
          <For each={CHAINS}>{name => <a aria-current={name === id ? "page" : undefined} href={"#/markets/interchain/" + name}>{CAPTURE.chains[name].name}</a>}</For>
        </nav>
      </div>
      <ErrorBoundary fallback={<p role="alert" class="banner">Could not verify the recorded block. Choose another chain.</p>}>
        <Snapshot id={id} />
      </ErrorBoundary>
    </>}</Show>
    </Show>
  </div>;
}

function Snapshot(p: { id: ChainName }) {
  const { trust, block } = readChain(p.id);
  const base = p.id === "base", price = priceFor(block);
  const time = blockTime(block);
  const metric = base ? "ETH on Uniswap" : "NVDA on Chainlink";
  const status = block.confirmed ? "Confirmed" : "Pending challenge";
  return <div class="ia-snapshot">
    <div class="stack">
      <Panel title={metric} side={<Badge kind="browser">Historical price</Badge>}>
        <div class="form">
          <strong class="ia-price">{price}</strong>
          <Facts of={[[trust.name + " block", count(block.blockNumber)], ["Block time", time],
            ["Claim on Ethereum", status], ["Source", block.price.feed], ["Feed address", <Copy text={x(trust.oracle)} what="the price source" />]]} />
        </div>
      </Panel>
      <Show when={!block.confirmed}><p class="notice">The assertion was still open to challenge at the time of capture.</p></Show>
    </div>
    <Evidence block={block} trust={trust} />
  </div>;
}

const STEP_LABELS: Record<string, string> = {
  "AnchorStateRegistry.anchorGame": "Anchor game",
  "RollupCore._assertions": "Rollup assertion",
  outputRoot: "Output root",
};

function Evidence(p: { block: Followed; trust: Trust }) {
  return <Panel title={`Ethereum → ${p.trust.name}`} side={<small>Recorded {CAPTURE.taken.slice(0, 10)}</small>}
    note={<>Your browser checks Merkle Patricia trie paths from {p.trust.chain === "base" ? "AnchorStateRegistry" : "RollupCore"} to the recorded token and price. Trust starts at a saved Ethereum beacon root.</>}>
    <ol class="ia-hops" data-testid="ia-hops">
      <For each={p.block.steps}>{h => <li data-is="holds">
        <strong title={h.title}>{STEP_LABELS[h.title] ?? h.title}</strong>
        <small>{h.says}</small>
        <Copy text={x(h.hash)} head={8} tail={6} what={h.title} />
      </li>}</For>
    </ol>
    <details class="settings">
      <summary>Proof rules for this block</summary>
      <Facts of={p.block.steps.map((h): Fact => [h.title, <code>{h.rule}</code>])} />
      <div class="theorem-chips"><TheoremChip name="mptLookup_unique" path={MARKET} /><TheoremChip name="evmAncestry_unique" path={MARKET} /><TheoremChip name="evmWord_unique" path={MARKET} /></div>
    </details>
  </Panel>;
}
