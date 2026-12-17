import { createMemo, createSignal, For, onCleanup, onMount, Show } from "solid-js";
import { render } from "solid-js/web";
import { formatUnits } from "./encoding";
import { SITE } from "./site";
import { fetchDeploymentRecord } from "./ethereum-deployment";

type Tx = {
  hash: string; block: number; time: number; from: string; to: string; name: string;
  gas: number; fee: string; value: string; data_bytes: number; selector: string;
  ticks?: number; paid_wei?: string; channel?: string;
};
type Snapshot = {
  chain_id: number; first: number; head: number; safe: number | null; observed: number;
  contracts: Record<"vault" | "verifier" | "escrow", string>;
  partial: boolean; transactions: Tx[];
};

const endpoint = "/v1/eth/activity";
const scan = "https://sepolia.etherscan.io/";
type Contracts = Snapshot["contracts"];
// The vault and router of the release's pinned deployment record, and the escrow the site's
// activity feed watches (the network description's inference escrow; each operator has its own).
let expected: Promise<Contracts> | undefined;
const contractsOf = () => expected ??= fetchDeploymentRecord().then(
  d => ({ vault: d.vault, verifier: d.verifier, escrow: SITE.ethereum?.inference_escrow ?? "" }),
  e => { expected = undefined; throw e; });
const contract = (c: Contracts, t: Tx) => t.to === c.vault ? "Vault" : t.to === c.verifier ? "Verifier" : "Escrow";
// Indices in proofs/sepolia.json. Other transactions can use the same
// contract, payer and amount without belonging to this published run.
const image = [
  "0xcc26e2bc58417b5a5a82bd86ddf4f4f934d05c70ddbd7a8c5cb45ac7383f564e",
  "0x7abced4a62afcf5d09c57224a2012f467346c63b315cf27fd2b56dd6c6eb1636",
  "0xe3d5d56bf0c52766c5463656319e914e4dbc47e5d2e06217360f4866f2b67a1b",
  "0xc2fd2524c871226c31947b47277ce4a3fcaabffa31838d5fa3ba3e8466c264de",
  "0xf1b8ddf8e15146a0bde81ff31c82ece42bfcc6c1f3a03d0a0a21162728fa10ef",
];
const route = (t: Tx) => "#activity/ethereum/" + t.hash;
const count = (n: number) => n.toLocaleString("en-US");
const compact = (s: string) => s.slice(0, 8) + "…" + s.slice(-7);
const utc = (s: number) => new Date(s * 1000).toISOString().slice(0, 19).replace("T", " ") + " UTC";
const amount = (wei: string) => BigInt(wei) < 1_000_000_000n
  ? BigInt(wei).toLocaleString("en-US") + " wei" : formatUnits(BigInt(wei), 18) + " ETH";
const publicValue = (t: Tx) => t.paid_wei ?? (t.value !== "0" ? t.value : undefined);
const word = (s: string) => typeof s === "string" && /^0x[0-9a-f]{64}$/.test(s);
const integer = (n: number) => Number.isSafeInteger(n) && n >= 0;
const timestamp = (n: number) => integer(n) && n < 253402300800;
const wei = (s: string) => typeof s === "string" && /^\d{1,78}$/.test(s);

function validate(d: Snapshot, contracts: Contracts) {
  if (d.chain_id !== 11155111 || d.contracts.vault !== contracts.vault ||
      d.contracts.verifier !== contracts.verifier || d.contracts.escrow !== contracts.escrow ||
      !timestamp(d.observed) || !integer(d.first) || !integer(d.head) || d.first > d.head ||
      (d.safe !== null && (!integer(d.safe) || d.safe > d.head)) ||
      typeof d.partial !== "boolean" || !Array.isArray(d.transactions) || d.transactions.length > 100)
    throw Error("Wrong Sepolia snapshot");
  const seen = new Set<string>();
  let previous = d.head;
  for (const t of d.transactions) {
    if (!word(t.hash) || seen.has(t.hash) || !integer(t.block) || t.block > previous || t.block < d.first ||
        typeof t.from !== "string" || !/^0x[0-9a-f]{40}$/.test(t.from) || !Object.values(contracts).includes(t.to) ||
        typeof t.name !== "string" || typeof t.selector !== "string" || !/^0x[0-9a-f]{8}$/.test(t.selector) ||
        !integer(t.gas) || !t.gas || !timestamp(t.time) || !integer(t.data_bytes) || !wei(t.value) || !wei(t.fee) ||
        BigInt(t.fee) % BigInt(t.gas) !== 0n ||
        (t.paid_wei !== undefined && !wei(t.paid_wei)) || (t.ticks !== undefined && !integer(t.ticks)) ||
        (t.to === contracts.escrow ? !t.channel || !word(t.channel) : t.channel !== undefined))
      throw Error("Inconsistent Sepolia receipt");
    previous = t.block;
    seen.add(t.hash);
  }
  return d;
}

export type SepoliaActivity = Snapshot;
export async function readSepoliaActivity(signal: AbortSignal): Promise<Snapshot> {
  const response = await fetch(endpoint, {
    cache: "no-store", redirect: "error", credentials: "omit", referrerPolicy: "no-referrer",
    signal: AbortSignal.any([signal, AbortSignal.timeout(15000)]),
  });
  if (!response.ok) throw Error("Sepolia history unavailable");
  const contracts = await contractsOf();
  return validate(await response.json(), contracts);
}

function Block(props: { n: number | null }) {
  return <Show when={props.n !== null} fallback="Unavailable">
    <a href={scan + "block/" + props.n} target="_blank" rel="noreferrer">{count(props.n!)}</a>
  </Show>;
}

function Identifier(props: { label: string; value: string; path?: string }) {
  let code!: HTMLElement;
  const [copied, setCopied] = createSignal(false);
  let timer: number | undefined;
  onCleanup(() => clearTimeout(timer));
  async function copy() {
    try {
      await navigator.clipboard.writeText(props.value);
      clearTimeout(timer);
      setCopied(true);
      timer = window.setTimeout(() => setCopied(false), 1500);
    } catch {
      getSelection()?.selectAllChildren(code);
    }
  }
  return <div class="ac-id">
    <span>{props.label}</span>
    <code ref={code}><Show when={props.path} fallback={props.value}>
      <a href={scan + props.path + props.value} target="_blank" rel="noreferrer">{props.value}</a>
    </Show></code>
    <button aria-label={"Copy " + props.label} onClick={copy}>{copied() ? "Copied" : "Copy"}</button>
  </div>;
}

function Activity(props: { id: string }) {
  const [feed, setFeed] = createSignal<Snapshot>();
  const [busy, setBusy] = createSignal(true);
  const [error, setError] = createSignal(false);
  const [query, setQuery] = createSignal("");
  const [operation, setOperation] = createSignal("");
  const [scope, setScope] = createSignal("All");
  const safe = (t: Tx) => t.block <= (feed()?.safe ?? -1);
  const status = (t: Tx) => safe(t) ? "Safe" : "Included";
  const operations = createMemo(() => [...new Set(feed()?.transactions.map(t => t.name))].sort());
  // Neither a fragment nor a pasted search term is ever sent to the server.
  const [target, setTarget] = createSignal(props.id.toLowerCase());
  const matches = createMemo(() => {
    const q = query().trim().toLowerCase();
    return feed()?.transactions.filter(t => (!operation() || operation() === t.name) && [t.hash, t.from, t.to, t.name, contract(feed()!.contracts, t),
      t.channel ?? "", String(t.block), count(t.block), t.selector].some(s => s.toLowerCase().includes(q))) ?? [];
  });
  const rows = createMemo(() => matches().filter(t => scope() === "All" || status(t) === scope()));
  const totalFees = createMemo(() => rows().reduce((sum, t) => sum + BigInt(t.fee), 0n));
  const selected = createMemo(() => target() ? rows().find(t => t.hash === target()) : rows()[0]);
  const controller = new AbortController();
  let detail!: HTMLElement, records!: HTMLElement;
  function focus() {
    const list = records.querySelector(".ea-rows");
    const active = list?.querySelector("[aria-current]");
    if (list && active) {
      const bounds = list.getBoundingClientRect(), row = active.getBoundingClientRect();
      if (row.top < bounds.top || row.bottom > bounds.bottom) list.scrollTop += row.top - bounds.top;
    }
    if (matchMedia("(max-width:1000px)").matches) detail.scrollIntoView({block: "start"});
  }
  function choose(e: MouseEvent, t: Tx) {
    if (e.ctrlKey || e.metaKey || e.altKey || e.shiftKey || e.button !== 0) return;
    e.preventDefault();
    if (location.hash !== route(t)) history.pushState(null, "", route(t));
    if (!rows().includes(t)) {
      setQuery("");
      setScope("All");
      setOperation("");
    }
    setTarget(t.hash);
    focus();
  }
  function filter() {
    if (target() && !selected()) {
      history.replaceState(null, "", "#activity/ethereum");
      setTarget("");
    }
  }
  async function refresh() {
    setBusy(true);
    setError(false);
    try {
      const data = await readSepoliaActivity(controller.signal);
      if (controller.signal.aborted) return;
      const follow = !feed() && target();
      setFeed(data);
      if (!operations().includes(operation())) setOperation("");
      if (target() && data.transactions.some(t => t.hash === target())) filter();
      if (follow) focus();
    } catch {
      if (!controller.signal.aborted) setError(true);
    } finally {
      setBusy(false);
    }
  }
  onMount(refresh);
  onCleanup(() => controller.abort());

  return <div class="ea">
    <div class="ac-title">
      <div><h1>Contract activity</h1>
        <p>Ethereum Sepolia
          <For each={Object.entries(feed()?.contracts ?? {})}>{([name, address]) => <> · <a
            href={scan + "address/" + address} title={address} target="_blank" rel="noreferrer">
            {name[0]!.toUpperCase() + name.slice(1)}</a></>}</For>
        </p>
      </div>
      <div><a href="#sepolia">Wallet</a><a href="#buy/ethereum">Compute</a>
        <button onClick={refresh} disabled={busy()}>{busy() ? "Reading…" : "Refresh"}</button></div>
    </div>
    <p role="status" class="ea-status">
      <Show when={error()}>{feed() ? "Refresh failed. Showing the previous snapshot." :
        "Sepolia activity is unavailable. Refresh to try again."}</Show>
      <Show when={!error() && feed()?.partial}>Some receipts are still being checked. Refresh shortly for more calls.</Show>
    </p>
    <Show when={feed()}>{d => <>
      <div class="ac-metrics">
        <div><span>First block</span><strong><Block n={d().first}/></strong></div>
        <div><span>Latest block</span><strong><Block n={d().head}/></strong></div>
        <div><span>Safe through</span><strong><Block n={d().safe}/></strong></div>
        <div><span>Transactions</span><strong>{count(d().transactions.length)}</strong></div>
      </div>
      <div class="ac-data ac-history">
        <section class="ac-sheet ac-records" ref={records} aria-label="Recent transactions">
          <div class="ac-tools">
            <input type="search" aria-label="Filter transactions" placeholder="Hash, address, block or channel"
              spellcheck={false} autocomplete="off" value={query()} onInput={e => {setQuery(e.currentTarget.value); filter();}}/>
            <select aria-label="Operation" onChange={e => {setOperation(e.currentTarget.value); filter();}}>
              <option value="" selected={!operation()}>All operations</option>
              <For each={operations()}>{name => <option selected={name === operation()}>{name}</option>}</For>
            </select>
          </div>
          <div class="ac-filters">
            <div class="ac-keys" role="group" aria-label="Block status">
              <For each={["All","Safe","Included"]}>{name =>
                <button aria-pressed={scope() === name} onClick={() => {setScope(name); filter();}}>
                  {name} <b>{name === "All" ? matches().length : matches().filter(t => status(t) === name).length}</b>
                </button>}</For>
            </div>
            <span role="status">{rows().length} of {d().transactions.length}</span>
          </div>
          <div class="ac-row ac-caption"><span>Operation</span><span>Transaction</span><span>Block</span><span>Status</span></div>
          <div class="ac-rows ea-rows">
            <For each={rows()} fallback={<p>{d().partial ? "No matching calls in the partial snapshot." :
              query() || scope() !== "All" || operation() ? "No match in these blocks." : "No calls in these blocks."}</p>}>
              {t => <a class="ac-row" href={route(t)} onClick={e => choose(e, t)}
                aria-current={selected() === t ? "true" : undefined}>
                <strong>{t.name}<Show when={publicValue(t)}>{value =>
                  <small>{amount(value())}</small>}</Show></strong>
                <code title={t.hash}>{compact(t.hash)}</code>
                <span>{count(t.block)}</span>
                <span class="ac-state" classList={{"ac-green": safe(t)}}>{status(t)}</span>
              </a>}
            </For>
          </div>
          <div class="ac-totals">
            <span>Gas used <strong>{rows().reduce((sum,t) => sum + BigInt(t.gas), 0n).toLocaleString("en-US")}</strong></span>
            <span>Fees for {rows().length} {rows().length === 1 ? "call" : "calls"} <strong>{amount(String(totalFees()))}</strong></span>
          </div>
        </section>
        <section class="ac-sheet ac-detail" ref={detail} aria-label="Selected transaction">
          <Show when={selected()} keyed fallback={<p>{target() ?
            "The requested transaction is outside this snapshot. Refresh or select a transaction." :
            "No transaction selected."}</p>}>{t => <>
            <h2>{t.name}<small>{contract(d().contracts, t)}</small></h2>
            <div class="ac-actions">
              <a href={scan + "tx/" + t.hash} target="_blank" rel="noreferrer">Etherscan ↗</a>
              <Show when={image.includes(t.hash)}>
                <a href={"#image/sepolia%2F" + image.indexOf(t.hash)}>Inspect call</a>
                <a href="#image/sepolia">Wallet run</a>
              </Show>
            </div>
            <dl>
              <div><dt>Block</dt><dd><Block n={t.block}/> · {status(t)}</dd></div>
              <div><dt>Confirmations</dt><dd>{count(d().head - t.block + 1)} at snapshot</dd></div>
              <Show when={!safe(t)}><div><dt>Safety</dt><dd>{d().safe === null ? "Safe block unavailable" :
                count(t.block - d().safe!) + " blocks beyond safe"}</dd></div></Show>
              <div><dt>Time</dt><dd>{utc(t.time)}</dd></div>
              <div><dt>Call value</dt><dd>{amount(t.value)}</dd></div>
              <Show when={t.ticks !== undefined}><div>
                <dt>{t.name === "Open lease" ? "Tick limit" : "Ticks collected"}</dt><dd>{count(t.ticks!)}</dd>
              </div></Show>
              <Show when={t.paid_wei}>{paid => <div>
                <dt>{t.name === "Refund" ? "Refunded" : t.name === "Withdraw" ? "Withdrawn" : "Worker payout"}</dt>
                <dd>{amount(paid())}</dd>
              </div>}</Show>
              <div><dt>Calldata</dt><dd>{count(t.data_bytes)} bytes · <code>{t.selector}</code></dd></div>
            </dl>
            <div class="ac-gauge">
              <strong>Network fee <span>{amount(t.fee)}</span></strong>
              <div>{count(t.gas)} gas × {(BigInt(t.fee) / BigInt(t.gas)).toLocaleString("en-US")} wei per gas</div>
              <Show when={totalFees() > 0n}>
                <progress aria-label="Share of filtered network fees" max={Number(totalFees())} value={Number(t.fee)}/>
                <div>{(100 * Number(t.fee) / Number(totalFees())).toFixed(1)}% of fees for the filtered calls</div>
              </Show>
            </div>
            <Show when={t.channel}>{channel => <>
              <Identifier label="Lease channel" value={channel()}/>
              <div class="ea-lease">
                <span>Calls on this channel in the snapshot</span>
                <For each={d().transactions.filter(r => r.channel === channel()).reverse()}>{r =>
                  <a href={route(r)} onClick={e => choose(e, r)} aria-current={r === t ? "true" : undefined}>
                    <span>{r.name}</span><code>{compact(r.hash)}</code>
                  </a>}
                </For>
              </div>
            </>}</Show>
            <Identifier label="Transaction" path="tx/" value={t.hash}/>
            <Identifier label="From" path="address/" value={t.from}/>
            <Identifier label={"To · " + contract(d().contracts, t)} path="address/" value={t.to}/>
            <button class="ac-back" onClick={() => {
              records.scrollIntoView({block: "start"});
              records.querySelector<HTMLAnchorElement>(".ea-rows [aria-current]")?.focus({preventScroll: true});
            }}>↑ Transactions</button>
          </>}</Show>
        </section>
      </div>
      <p class="ac-foot">Up to 100 recent successful calls · <a href={endpoint} target="_blank"
        rel="noreferrer">Snapshot</a> at {utc(d().observed)}</p>
    </>}</Show>
  </div>;
}

export function mountEthActivity(root: HTMLElement, id = "") {
  return render(() => <Activity id={id}/>, root);
}
