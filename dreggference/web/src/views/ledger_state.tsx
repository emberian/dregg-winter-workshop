// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Match, Show, Switch, createResource, createSignal } from "solid-js";
import { type Chain, asked } from "../chain";
import { base58, count, said, size, sol } from "../format";
import { type Ledger, childPath, ledgerPath, readLedger, recognizeTreasury } from "../lib/ledger_objects";
import { available } from "../lib/action_outcome";
import { type Action, address, titles } from "../lib/protocol_actions";
import { type Child, directory, objectHref } from "../objects";
import { Copy, Facts, Field, Go, Panel, doing } from "../ui";
import { LedgerPayment } from "./ledger_payment";
import { verifiedAccount } from "./explorer/account";
import { ActionForm, download } from "./protocol_actions";

export function OpenTreasury(p: { chain: Chain; at?: string | undefined }) {
  const [account, setAccount] = createSignal(""), [descriptor, setDescriptor] = createSignal("");
  const open = doing(async () => {
    const network = p.chain.network(), key = address(p.at ?? account()), desc = descriptor();
    if (!network) throw new Error("Connect to a node to check the treasury.");
    const result = await verifiedAccount(p.chain, key, network.anchor);
    if (!result.account || network !== p.chain.network()) throw new Error("No verified account on this network.");
    const of = recognizeTreasury(key, desc, result.account.rule);
    if (address(p.at ?? account()) !== key || descriptor() !== desc) throw new Error("Check the edited descriptor again.");
    directory(p.chain).rememberTreasury(of);
    location.hash = objectHref({ kind: "treasury", address: key, of });
  });
  return <Panel title="Open a treasury" note="The node publishes the account key and floor. Supply the public Vault descriptor to identify its owner and current circuit.">
    <div class="form">
      <Show when={!p.at} fallback={p.at && <p class="fine"><Copy text={p.at} what="treasury address" /></p>}>
        <Field name="Treasury address" value={account()} set={setAccount} placeholder="Solana address or hex" />
      </Show>
      <Field name="Vault descriptor" value={descriptor()} set={setDescriptor} area placeholder="133 bytes in hex" help="Use the descriptor from creation or the latest upgrade. The treasury stays in the list until you refresh the page or switch networks." />
      <Go of={open} name="Check and open" busy="Checking account…" />
    </div>
  </Panel>;
}

type Selection = { path: string; expected?: string };
export function LedgerState(p: { chain: Chain; child?: Child }) {
  const [path, setPath] = createSignal(""), [number, setNumber] = createSignal("0");
  const [selected, select] = createSignal<Selection | undefined>(p.child ? { path: childPath(String(p.child.number)), expected: p.child.address } : undefined);
  const [invalid, setInvalid] = createSignal("");
  const [state, { refetch }] = createResource(() => {
    const s = selected(), network = p.chain.network();
    return s && network ? { ...s, network } : undefined;
  }, async ({ path, expected, network }) => {
    const batches = p.chain.state()?.batches;
    const data = await asked<Ledger>(p.chain.node(), path);
    return { data: readLedger(path, data, expected), path, network, batches };
  });
  const view = () => !state.loading && !state.error && state.latest?.network === p.chain.network() && state.latest?.path === selected()?.path ? state.latest : undefined;
  function find(next: () => string, expected?: string) {
    try { select({ path: next(), ...(expected && { expected }) }); setInvalid(""); }
    catch (e) { setInvalid(said(e)); }
  }
  const child = () => selected()?.path.startsWith("/child/") ? selected()!.path.slice(7) : undefined;
  const actions: Action[] = ["settle_child", "settle_below", "across_instances"];
  return <>
    <Show when={!p.child}><LedgerPayment chain={p.chain} /></Show>
    <Panel title="Ledger state" side={<Show when={selected()}><button type="button" disabled={state.loading} onClick={() => void refetch()}>Refresh</button></Show>}>
      <Show when={p.chain.network()?.solana}>
      <Show when={p.child} fallback={<div class="form">
        <Field name="Child number" value={number()} set={setNumber} numeric help="Numbered children run Solana messages." />
        <div><button type="button" onClick={() => find(() => childPath(number()))}>Read child</button></div>
      </div>}>{c => <Show when={!child()}><button type="button" class="text" onClick={() => find(() => childPath(String(c().number)), c().address)}>Return to child {c().number}</button></Show>}</Show>
      </Show>
      <details class="settings" open={!p.child}>
        <summary>Look up a nested ledger</summary>
        <div class="form">
          <Field name="Ledger path" value={path()} set={setPath} placeholder="Parent address / ledger address" help="One to three account addresses separated by /, starting at the top ledger." />
          <div><button type="button" onClick={() => find(() => ledgerPath(path()))}>Read ledger</button></div>
        </div>
      </details>
      <Show when={invalid()}><p class="banner" role="alert">{invalid()}</p></Show>
      <Switch>
        <Match when={state.loading}><p role="status">Reading ledger…</p></Match>
        <Match when={state.error}><p class="banner" role="alert">Ledger unavailable. {said(state.error)}</p></Match>
        <Match when={view()}>{v => {
          const d = () => v().data;
          return <>
            <p class="fine">The node reports this snapshot at <code>{v().path}</code>.
              <Show when={v().batches !== p.chain.state()?.batches}> A newer parent batch is available. Refresh before preparing a settlement.</Show></p>
            <Facts of={[["Account", <Copy text={base58(d().address)} what="ledger address" />], ["Holds", sol(d().lamports)],
              ["Batches", count(BigInt(d().batches))], ["State root", <Copy text={d().commitment} what="ledger commitment" />]]} />
            <Show when={d().instance}><Facts of={[["Instance", <Copy text={d().instance!} what="instance" />], ["Code", <Copy text={d().code!} what="ledger code" />]]} /></Show>
            <Show when={d().accounts.length} fallback={<p class="empty">No accounts reported in this ledger.</p>}>
              <table class="stacks"><thead><tr><th scope="col">Account</th><th scope="col">Program or key</th><th scope="col" class="n">Balance</th></tr></thead>
                <tbody><For each={d().accounts}>{a => <tr>
                  <td data-name="Account"><Copy text={base58(a.address)} what="account address" /></td>
                  <td data-name="Program or key">{"ledger" in a ? a.ledger && v().path.split("/").length < 5 ?
                    <button type="button" class="text" onClick={() => { const next = v().path.slice(8) + "/" + a.address; setPath(next); find(() => ledgerPath(next)); }}>Open ledger</button> :
                    a.key ? <Copy text={a.key} what="key" /> : "None" : a.owner_hex ? <><Copy text={base58(a.owner_hex)} what="program" /> {size((a.data_hex?.length ?? 0) / 2)}</> : "None"}</td>
                  <td class="n" data-name="Balance">{sol(a.lamports)}</td>
                </tr>}</For></tbody>
              </table>
            </Show>
            <button type="button" onClick={() => download("ledger-" + d().address + ".json", JSON.stringify(d()))}>Download state for proving</button>
          </>;
        }}</Match>
      </Switch>
    </Panel>
    <For each={actions.filter(a => available(p.chain, a))}>{kind => <details class="chapter"><summary>{titles[kind]}</summary>
      <Show when={selected()?.path ?? "manual"} keyed>{key => <ActionForm chain={p.chain} kind={kind}
        initial={kind === "settle_child" && child() ? { child: child()! } :
          kind === "settle_below" && key.startsWith("/ledger/") ? { account: key.split("/")[2]! } : {}} />}</Show>
    </details>}</For>
  </>;
}
