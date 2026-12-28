// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Index, Show, createMemo, createSignal, onCleanup } from "solid-js";
import type { Chain } from "../chain";
import { base58, count, decimal, said, sol } from "../format";
import { Copy, CopyButton, Facts, Field, Panel } from "../ui";
import { agentProof, describeAgentBeacon, parseAgentBeacon } from "../lib/agent_proof";
import { available } from "../lib/action_outcome";
import { unconfirmed } from "../../wallet-ext/src/node";
import { snapshotMethod } from "../../wallet-ext/src/readiness";
import { relayBudget } from "../lib/relay_budget";
import { draftFromAgent } from "../lib/reflex_copy";
import { reflexHome } from "../lib/reflex_home";
import { TEMPLATES, actionOf, compileRules, preview, reflexRequest, ruleOf, schedule, template,
  type Action, type Plan, type Policy, type Rule } from "../lib/reflex";
import "./reflex_builder.css";

const actions = {
  grant: "Pay the sender a fixed amount", request: "Pay what the sender asks",
  pay: "Pay an account here", send: "Pay an address on Solana",
  write: "Write to another agent", wake: "Schedule a wakeup",
} satisfies Record<Action["kind"], string>;

const intro = {
  Grants: "Anyone can ask. The first ten matching letters each trigger a fixed grant.",
  "Split payment": "One letter triggers two payments. Set each recipient and amount independently.",
  Relay: "One agent can pay another to read a new letter. Anyone can deliver the letter after the episode.",
  "Recurring payment": "A single letter starts the timer. Each wakeup can pay the same recipient and schedule the next episode.",
};
const fresh = () => String(crypto.getRandomValues(new BigUint64Array(1))[0]!);
const reorder = <T,>(a: T[], i: number, j: number) => {
  const out = [...a];
  out.splice(j, 0, ...out.splice(i, 1));
  return out;
};

function RelayTargets(p: { chain: Chain; select: (to: string, tag: string, fee: string) => void }) {
  const choices = createMemo(() => {
    const state = p.chain.state();
    if (!state || !available(p.chain, "agent_create")) return [];
    return (state.agents ?? []).flatMap(a => {
      if (!agentProof(state, a.address) || a.mind?.is !== "reflex" || a.words < 2 || !a.room ||
          !/^\d{1,20}$/.test(a.least_fee)) return [];
      const fee = BigInt(a.least_fee) || 1n;
      const tags = a.mind.rules.flatMap((rule, i) =>
        rule.tag !== null && rule.odds > 0 && /^\d+$/.test(rule.times) && /^\d+$/.test(a.memory[i] ?? "0")
          && BigInt(a.memory[i] ?? "0") < BigInt(rule.times) ? [rule.tag] : []);
      return Array.from(new Set(tags), tag => ({ to: base58(a.address), fee, tag }));
    });
  });
  return <>
    <Show when={choices().length}>
      <label class="field"><span>Use a tag from this network</span>
        <select onChange={e => {
          const choice = choices()[e.currentTarget.selectedIndex - 1];
          if (choice) p.select(choice.to, choice.tag, decimal(choice.fee, 9).replaceAll(",", ""));
          e.currentTarget.selectedIndex = 0;
        }}>
          <option value="">Choose an agent, tag and fee…</option>
          <For each={choices()}>{r => <option>Tag {r.tag} · {sol(r.fee)} · {r.to}</option>}</For>
        </select>
      </label>
    </Show>
    <p class="fine">The relay becomes the sender. Choose a rule that pays a fixed recipient or triggers another action. A relay has no key to collect a grant to the sender.</p>
  </>;
}

function EditAction(p: { chain: Chain; value: Action; set: (a: Action) => void; wake: boolean }) {
  return <>
    <label class="field"><span>Action</span>
      <select value={p.value.kind} onChange={e => p.set(actionOf(e.currentTarget.value as Action["kind"]))}>
        <For each={Object.entries(actions).filter(([k]) => !p.wake || (k !== "grant" && k !== "request"))}>
          {([k, label]) => <option value={k}>{label}</option>}
        </For>
      </select>
    </label>
    <Show when={p.value.kind === "write"}>
      <RelayTargets chain={p.chain} select={(to, tag, fee) => {
        if (p.value.kind === "write") p.set({ ...p.value, to, tag, fee });
      }} />
    </Show>
    <Show when={"to" in p.value}>
      <Field name={p.value.kind === "send" ? "Solana address" : p.value.kind === "write" ? "Agent address" : "Solana² account"}
        placeholder="Base58 or 32 bytes in hex" value={"to" in p.value ? p.value.to : ""}
        set={to => { if ("to" in p.value) p.set({ ...p.value, to }); }} />
    </Show>
    <Show when={"amount" in p.value}>
      <Field name="Amount" numeric unit="SOL" value={"amount" in p.value ? p.value.amount : ""}
        set={amount => { if ("amount" in p.value) p.set({ ...p.value, amount }); }} />
    </Show>
    <Show when={p.value.kind === "write"}>
      <div class="pair">
        <Field name="Tag to send" numeric value={p.value.kind === "write" ? p.value.tag : ""}
          set={tag => { if (p.value.kind === "write") p.set({ ...p.value, tag }); }} />
        <Field name="Ask for" numeric unit="SOL" value={p.value.kind === "write" ? p.value.request : ""}
          set={request => { if (p.value.kind === "write") p.set({ ...p.value, request }); }} />
      </div>
      <Field name="Fee to send" numeric unit="SOL" value={p.value.kind === "write" ? p.value.fee : ""}
        help="The agent spends the fee. The other agent decides whether to pay the request."
        set={fee => { if (p.value.kind === "write") p.set({ ...p.value, fee }); }} />
    </Show>
    <Show when={p.value.kind === "wake"}>
      <Field name="Wake after" numeric unit="slots" value={p.value.kind === "wake" ? p.value.after : ""}
        set={after => { if (p.value.kind === "wake") p.set({ ...p.value, after }); }} />
    </Show>
    <Show when={p.value.kind === "request"}>
      <p class="note">The sender chooses the amount. One request could use the whole remaining budget.</p>
    </Show>
  </>;
}

function EditRule(p: { chain: Chain; rule: Rule; index: number; length: number; set: (r: Rule) => void; up: () => void; remove: () => void }) {
  const change = (edit: Partial<Rule>) => p.set({ ...p.rule, ...edit });
  function trigger(waking: boolean) {
    if (waking === (p.rule.tag === null)) return;
    change({ tag: waking ? null : "1", actions: p.rule.actions.map(a =>
      waking && (a.kind === "request" || a.kind === "grant") ? actionOf("pay") : a) });
  }
  return <fieldset class="reflex-rule">
    <legend>Rule {p.index + 1}</legend>
    <div class="actions">
      <label class="field"><span>When</span><select value={p.rule.tag === null ? "wake" : "letter"} onChange={e => trigger(e.currentTarget.value === "wake")}>
        <option value="letter">A letter arrives</option>
        <option value="wake">The agent wakes</option>
      </select></label>
      <Show when={p.rule.tag !== null}>
        <Field name="Letter tag" value={p.rule.tag ?? ""} numeric set={tag => change({ tag })} />
      </Show>
    </div>
    <div class="pair">
      <Field name="Lifetime uses" numeric value={p.rule.times} set={times => change({ times })} />
      <Field name="Winning draws" unit="of 256" numeric value={p.rule.odds} set={odds => change({ odds })} />
    </div>
    <Index each={p.rule.actions}>{(a, i) => <div class="reflex-action">
      <EditAction chain={p.chain} value={a()} wake={p.rule.tag === null} set={value => change({ actions: p.rule.actions.map((v, j) => j === i ? value : v) })} />
      <Show when={p.rule.actions.length > 1}>
        <div class="actions">
          <Show when={i > 0}><button type="button" class="text" onClick={() => change({ actions: reorder(p.rule.actions, i, i - 1) })}>Move action up</button></Show>
          <button type="button" class="text" onClick={() => change({ actions: p.rule.actions.filter((_, j) => j !== i) })}>Remove action</button>
        </div>
      </Show>
    </div>}</Index>
    <div class="actions">
      <button type="button" disabled={p.rule.actions.length >= 3} onClick={() =>
        change({ actions: [...p.rule.actions, actionOf(p.rule.tag === null ? "pay" : "grant")] })}>Add action</button>
      <Show when={p.index > 0}><button type="button" class="text" onClick={p.up}>Move rule up</button></Show>
      <Show when={p.length > 1}><button type="button" class="text" onClick={p.remove}>Remove rule</button></Show>
    </div>
  </fieldset>;
}

type Effect = Plan["rules"][number]["actions"][number];
function describe(a: Effect) {
  if (a.kind === "wake") return `Wake after ${count(a.after)} slots`;
  const to = a.recipient === "sender" ? "the sender" : base58(a.recipient);
  if (a.kind === "write") return `Write to ${to} with tag ${a.tag}, asking for ${sol(a.request)}. Pay a fee of ${sol(a.amount)}`;
  return `Pay ${a.amount === "requested" ? "the requested amount" : sol(a.amount)} to ${to}${a.kind === "send" ? " on Solana" : " on Solana²"}`;
}

function TryOne(p: { chain: Chain; policy: Policy }) {
  const [input, set] = createSignal({ tag: "1", ask: "0.001", draw: "0", balance: "0.01", spent: "0" });
  const [start, setStart] = createSignal("");
  const [wake, setWake] = createSignal(false);
  const field = (name: string, key: keyof ReturnType<typeof input>, unit?: string) =>
    <Field name={name} numeric {...(unit ? { unit } : {})} value={input()[key]} set={v => set(x => ({ ...x, [key]: v }))} />;
  const result = createMemo(() => {
    try {
      const plan = compileRules(p.policy);
      if (wake() && !plan.rules.some(r => r.tag === null)) throw new Error("No wakeup rule yet.");
      return preview(plan, { ...input(), tag: wake() ? null : input().tag });
    } catch (e) { return said(e); }
  });
  const future = createMemo(() => {
    const r = result();
    if (wake() || typeof r === "string" || !r.results.some(v => v.action.kind === "wake")) return;
    try {
      const b = p.chain.agentBeacon();
      return schedule(compileRules(p.policy), { ...input(), slot: start() || p.chain.state()?.slot || "0" },
        describeAgentBeacon(b, b)?.lastCutSlot);
    } catch (e) { return { rows: [], stop: said(e) }; }
  });
  return <section class="reflex-try form" aria-label="Try the rules">
    <h3>Try the rules</h3>
    <p class="fine">Simulate one input with all uses and payment slots available. Pick a possible draw from 0 to 255. Each rule accepts draws below its winning count.</p>
    <label><input type="checkbox" checked={wake()} onChange={e => setWake(e.currentTarget.checked)} /> Simulate a wakeup with no letters</label>
    <Show when={!wake()}><div class="pair">{field("Example tag", "tag")}{field("Example request", "ask", "SOL")}</div></Show>
    <div class="pair">{field("Treasury before", "balance", "SOL")}{field("Already spent this epoch", "spent", "SOL")}</div>
    {field("Example draw", "draw")}
    <div class="reflex-result" aria-live="polite">{(() => {
      const r = result();
      if (typeof r === "string") return <p>{r}</p>;
      return <>
        <strong>{r.index < 0 ? "No rule fires" : `Rule ${r.index + 1} fires`}</strong>
        <Show when={wake()}><p>Keeper reward deducted first.</p></Show>
        <For each={r.results}>{v => <p classList={{ refused: !!v.refused }}>{v.refused ? v.refused + " · " : ""}{describe(v.action)}</p>}</For>
        <p>{sol(r.balance)} left · {sol(r.spent)} spent this epoch</p>
      </>;
    })()}</div>
    <Show when={future()}>{f => <>
      <h3>If no more mail arrives</h3>
      <Field name="Starting slot" numeric placeholder={p.chain.state()?.slot ?? "0"} value={start()} set={setStart} />
      <p class="fine">Assumes the same draw each time, prompt execution and collection before the next wakeup. Spending resets at epoch boundaries. A missed reward stops this example.</p>
      <ol class="reflex-schedule">
        <For each={f().rows.slice(1)}>{r => <li>
          Slot {count(r.slot)} · {r.step.index < 0 ? "No rule fires" : "Rule " + (r.step.index + 1)}
          <div>{sol(r.step.balance)} left · {sol(r.step.spent)} spent this epoch</div>
          <For each={r.step.results.filter(item => item.refused)}>{v => <div class="refused">{v.refused} · {describe(v.action)}</div>}</For>
        </li>}</For>
      </ol>
      <Show when={f().stop}><p class="note">{f().stop}</p></Show>
    </>}</Show>
  </section>;
}

type Network = NonNullable<ReturnType<Chain["network"]>>;
type Prepared = ReturnType<typeof reflexRequest> & {
  home: string; shape: string; network: Network; url: string;
  beacon: NonNullable<ReturnType<typeof describeAgentBeacon>>;
};

function connected(chain: Chain, network: Network, url: string) {
  const state = chain.state();
  return chain.network() === network && chain.url() === url && chain.link().is === "up"
    && available(chain, "agent_create") && state?.l1Proved === true
    && snapshotMethod(network, chain.status(), state) === "proof";
}

async function inspect(chain: Chain, network: Network, url: string) {
  if (!connected(chain, network, url)) throw new Error("Wait for a connected network with proof settlement and agent support.");
  const raw = await chain.node().network();
  if (!connected(chain, network, url) ||
      (["vault", "chain", "instance", "anchor", "bridge"] as const).some(k => raw[k] !== network[k]))
    throw new Error("The network changed. Check the network before reviewing the rules again.");
  const shape = raw.agentShape;
  if (raw.agents !== true || raw.programCalls !== true || raw.settledBy !== "proof" || raw.l1Proved !== true ||
      raw.proved === false || typeof shape !== "string" || !/^(?!0{64}$)[0-9a-f]{64}$/.test(shape))
    throw new Error("This node does not advertise a proof program for agents.");
  const roots = parseAgentBeacon(raw.agentBeacon), beacon = describeAgentBeacon(roots, chain.agentBeacon());
  if (!roots || !beacon?.matchesNetwork) throw new Error("The agent beacon changed. Reconnect before creating this agent.");
  if (BigInt(chain.state()!.slot) > beacon.lastCutSlot) throw new Error("There are no draws left on this network.");
  return { beacon, shape, roots };
}

function ReviewRules(p: { chain: Chain; review: Prepared; edit: () => void }) {
  const { home, network, url, beacon, draft, plan, request, shape } = p.review;
  const [busy, setBusy] = createSignal(false), [error, setError] = createSignal("");
  const [sent, setSent] = createSignal("");
  const live = () => connected(p.chain, network, url);
  const exists = () => live() && p.chain.state()?.agents?.some(a => a.address === home);
  const proved = () => exists() && agentProof(p.chain.state(), home);
  const address = base58(home);
  async function send() {
    if (busy() || sent() || !live() || exists()) return;
    setBusy(true); setError("");
    try {
      const fresh = await inspect(p.chain, network, url);
      if (!live() || fresh.shape !== shape || !describeAgentBeacon(fresh.roots, beacon)?.matchesNetwork)
        throw new Error("The network changed. Review the rules again.");
      if (exists()) return;
      const result = await p.chain.node().reviewed(request.path, request.body);
      setSent("Node receipt " + count(result.seq) + (result.promised ? " · promised" : " · received"));
    } catch (e) {
      if (unconfirmed(e)) setSent("The node may have received your request. Check the address before trying again.");
      setError(said(e));
    } finally { setBusy(false); }
  }
  return <section class="form" aria-label="Review agent rules">
    <p class="fine">Expected address on {network.name}</p>
    <div class="code" data-reflex-address>{address}</div>
    <div class="actions"><CopyButton name="Copy agent address" text={address} /><CopyButton name="Copy creation request" text={request.body} /></div>
    <Facts of={[
      ["Spend at most", sol(plan.epochCap) + " per " + count(plan.epochSlots) + " slots"],
      ["Keep in reserve", sol(plan.reserve)], ["Minimum letter fee", sol(plan.least)],
      ["Wake reward without mail", sol(plan.bounty)], ["Collection window", count(plan.lapse) + " slots"],
      ["Beacon", beacon.rootsLabel], ["Instance", draft.number],
    ]} />
    <Show when={beacon.singleRootWarning}><p class="note">{beacon.singleRootWarning}</p></Show>
    <For each={plan.rules}>{(r, i) => <div class="reflex-summary">
      <strong>Rule {i()+1} · {r.tag === null ? "Wakeup" : "Letter " + r.tag}</strong>
      <p class="fine">{count(r.times)} lifetime {r.times === 1n ? "use" : "uses"} · {count(r.odds)} of 256 draws</p>
      <ol><For each={r.actions}>{a => <li>{describe(a)}</li>}</For></ol>
    </div>}</For>
    <details><summary>Network and public request</summary>
      <Facts of={[
        ["Node", url], ["Vault", <Copy text={network.vault} what="vault" />],
        ["Agent proof program", <Copy text={shape} what="agent proof program" />],
      ]} />
      <p class="code">{request.body}</p>
    </details>
    <p class="note">This creates an empty account. Anyone can send it letters. There is no owner key to change these rules or withdraw leftover funds. Funding is a separate decision.</p>
    <Show when={sent()}><p role="status">{sent()}</p></Show>
    <Show when={error()}><p role="alert">{error()}</p></Show>
    <Show when={!live()}><p role="status">Reconnect to {network.name} to follow this address.</p></Show>
    <Show when={live() && sent() && !exists()}><p role="status">Waiting for this address to appear on the ledger.</p></Show>
    <Show when={exists()} fallback={<div class="actions">
      <Show when={!sent()}><button type="button" class="primary" disabled={busy() || !live()} onClick={send}>
        {busy() ? "Submitting…" : "Create empty agent"}</button></Show>
      <button type="button" disabled={busy()} onClick={p.edit}>{sent() ? "Back to rules" : "Edit rules"}</button>
    </div>}>
      <Show when={proved()} fallback={<p role="status">The address exists. Waiting for the node to show its proof policy.</p>}>
        <p role="status">The node lists this agent with proof settlement.</p>
        <a href={"#/apps/agent/" + address}>Open agent to fund it or send a letter</a>
      </Show>
      <button type="button" class="text" onClick={p.edit}>Edit as a new agent</button>
    </Show>
  </section>;
}

type Source = ReturnType<typeof draftFromAgent>;

// Keep the draft still while new batches and account counters arrive. Changing
// the requested source starts over. Never default a failed import to a grant.
export function ReflexBuilder(p: { chain: Chain }) {
  const read = () => location.hash.match(/^#\/?apps\/agent\/new\/(.+)$/)?.[1];
  const [source, setSource] = createSignal(read());
  const changed = () => setSource(read());
  addEventListener("hashchange", changed);
  onCleanup(() => removeEventListener("hashchange", changed));
  return <Show when={source()} keyed fallback={<Editor chain={p.chain} />}>{path =>
    <Show when={!!p.chain.state() && !!p.chain.agentBeacon()} fallback={<p>Waiting for the network’s agent rules…</p>}>
      <FromAgent chain={p.chain} path={path} />
    </Show>
  }</Show>;
}

function FromAgent(p: { chain: Chain; path: string }) {
  let source: Source;
  try { source = draftFromAgent(p.path, p.chain.state()!, p.chain.agentBeacon()!); }
  catch (e) {
    return <Panel title="Cannot load the rules"><p role="alert">{said(e)}</p>
      <a href="#/apps/agent/new">Start from an example</a></Panel>;
  }
  return <Editor chain={p.chain} source={source} />;
}

function FundingPlan(p: { chain: Chain; policy: Policy; source: Source }) {
  const budget = createMemo(() => {
    const snapshot = p.chain.state(), beacon = p.chain.agentBeacon();
    if (!snapshot || !beacon) return;
    try {
      const target = draftFromAgent(p.source.path, snapshot, beacon).target;
      if (!target) return;
      const result = relayBudget(p.policy, target, BigInt(snapshot.slot), describeAgentBeacon(beacon, beacon)!.lastCutSlot);
      return result && { ...result, target };
    } catch { return; }
  });
  return <Show when={budget()} keyed fallback={
    <p class="fine">A combined estimate needs a recurring relay to one active, fixed payout rule with a certain draw.</p>
  }>{b => <section class="reflex-summary" aria-label="Scheduled payment totals" data-relay-budget>
    <h3>Budget for {count(b.n)} {b.n === 1n ? "letter" : "letters"}</h3>
    <p class="fine">Assumes prompt delivery and collection, empty inboxes, no other spending and the final wakeup. Both totals include reserves. The sender pays the start letter separately.</p>
    <Facts of={[
      ["Relay needs", sol(b.sender)], ["Letter fees", sol(b.messages)], ["Keeper rewards", sol(b.keepers)],
      ["Receiving agent needs", sol(b.receiver)], ["Its current treasury", sol(b.target.treasury)],
      ["Shortfall at receiver", sol(b.extra)], ["Uses left there", count(b.target.remaining)],
    ]} />
    <For each={b.payments}>{a => <p class="fine">{sol(a.total)} total to <Copy text={base58(a.recipient)} what="payout address" />
      {a.kind === "send" ? " on Solana" : " on Solana²"}</p>}</For>
    <Show when={b.spacing && b.spacing > 1n}>
      <p class="fine">Allow at least {count(b.spacing!)} slots between wakeups for both epoch caps. Delays can bunch payments together.</p>
    </Show>
    <For each={b.warnings}>{warning => <p role="alert">{warning}</p>}</For>
  </section>}</Show>;
}

function Editor(p: { chain: Chain; source?: Source }) {
  const [origin, setOrigin] = createSignal(p.source);
  const fromNetwork = p.chain.network();
  const [policy, setPolicy] = createSignal(p.source?.policy ?? template("Grants")), [number, setNumber] = createSignal(fresh());
  const [preset, setPreset] = createSignal<typeof TEMPLATES[number]>("Grants");
  const [edited, setEdited] = createSignal(!!p.source), [busy, setBusy] = createSignal(false);
  const [review, setReview] = createSignal<Prepared>(), [error, setError] = createSignal("");
  function update(change: Partial<Policy>) {
    setPolicy(old => ({ ...old, ...change }));
    setEdited(true); setError("");
  }
  function choose(name: typeof TEMPLATES[number]) {
    if (edited() && !confirm("Replace your current rules and limits with the " + name + " example?")) return;
    setOrigin(undefined); setPolicy(template(name)); setEdited(false); setPreset(name); setError(""); setNumber(fresh());
  }
  const limit = (key: Exclude<keyof Policy, "rules">, label: string, unit = "SOL") =>
    <Field name={label} numeric unit={unit} value={policy()[key]} set={v => update({ [key]: v })} />;
  async function prepare() {
    const network = p.chain.network(), url = p.chain.url();
    if (!network || busy()) return;
    setBusy(true); setError("");
    try {
      const { beacon, shape, roots } = await inspect(p.chain, network, url);
      const src = origin();
      if (src) {
        if (network !== fromNetwork) throw new Error("Reopen the original agent on the selected network.");
        const current = draftFromAgent(src.path, p.chain.state()!, roots);
        if (JSON.stringify(current.policy) !== JSON.stringify(src.policy))
          throw new Error("The source rules or remaining uses changed. Open the original agent again.");
      }
      const proposal = reflexRequest(policy(), roots, number());
      const { terms_hex, mind_hex } = proposal.draft;
      const home = reflexHome(terms_hex, mind_hex, BigInt(number()), shape);
      if (!/^(?!0{64}$)[0-9a-f]{64}$/.test(home)) throw new Error("Choose another instance number.");
      setReview({ ...proposal, home, shape, network, url, beacon });
    } catch (e) { setError(said(e)); }
    finally { setBusy(false); }
  }
  return <Panel title="Build a rule-based agent" class="reflex-builder">
    <div data-reflex-builder>
      <Show when={review()} keyed fallback={<fieldset class="form reflex-edit" disabled={busy()}>
        <Show when={origin()} keyed fallback={<p>Choose an example, then set what the agent can spend and who gets paid. You can try the rules here for free.</p>}>
          {src => <div class="reflex-summary">
            <strong>{src.tag === undefined ? "Independent copy" : "Scheduled relay"}</strong>
            <p>{src.tag === undefined ?
              "The node supplied the original limits and recipients. Uses start over. Check every recipient before creating your agent." :
              "In this example a letter with tag 1 starts the timer. On each wakeup this new agent can pay to deliver tag " + src.tag +
              " to the original agent. A keeper runs the episodes and someone must deliver each letter. Check the fee and remaining uses."}</p>
            <a href={"#/apps/agent/" + base58(src.id)}>View original agent {base58(src.id)}</a>
          </div>}
        </Show>
        <Show when={origin()?.target}><FundingPlan chain={p.chain} policy={policy()} source={origin()!} /></Show>
        <div class="actions"><For each={TEMPLATES}>{name =>
          <button type="button" aria-pressed={preset() === name && !edited()} onClick={() => choose(name)}>{name}</button>
        }</For></div>
        <Show when={!edited()}><p class="fine">{intro[preset()]}</p></Show>
        <div class="reflex-columns">
          <div class="form">
            <h3>Spending limits</h3>
            <div class="pair">{limit("cap", "Cap per epoch")}{limit("epoch", "Epoch length", "slots")}</div>
            <div class="pair">{limit("reserve", "Reserve")}{limit("fee", "Minimum letter fee")}</div>
            <details>
              <summary>Rewards, collection and address</summary>
              <div class="form">
                <div class="pair">{limit("bounty", "Wake reward")}{limit("lapse", "Collection window", "slots")}</div>
                <Field name="Instance number" numeric value={number()} set={v => { setNumber(v); setError(""); }}
                  help="Choose a different number for a new address with the same rules." />
                <button type="button" class="text" onClick={() => setNumber(fresh())}>Pick a new number</button>
              </div>
            </details>
            <h3>Rules in order</h3>
            <p class="fine">Anyone can trigger a letter rule. The first match uses one turn even if the agent cannot pay. Actions run in order, so a split can pay only one recipient.</p>
            <Index each={policy().rules}>{(r, i) => <EditRule chain={p.chain} rule={r()} index={i} length={policy().rules.length}
              set={value => update({ rules: policy().rules.map((v, j) => j === i ? value : v) })}
              up={() => update({ rules: reorder(policy().rules, i, i - 1) })}
              remove={() => update({ rules: policy().rules.filter((_, j) => i !== j) })} />}</Index>
            <button type="button" disabled={policy().rules.length >= 8} onClick={() =>
              update({ rules: [...policy().rules, ruleOf(String(policy().rules.length + 1), actionOf("grant"))] })}>Add rule</button>
            <Show when={policy().rules.some(r => r.tag === null)}>
              <p class="note">A keeper must run each episode. Without mail, the reward comes out of the budget first. Only the last timer set in an episode survives. A final timer can still cost a reward after the payment rule runs out.</p>
            </Show>
          </div>
          <TryOne chain={p.chain} policy={policy()} />
        </div>
        <Show when={error()}><p role="alert">{error()}</p></Show>
        <Show when={available(p.chain, "agent_create")} fallback={<p class="note">You can try the rules here. Creation needs a network that supports proved agents.</p>}>
          <div class="actions"><button type="button" class="primary" onClick={prepare}>{busy() ? "Checking network…" : "Review rules"}</button>
            <span class="fine">Starts empty · no funds sent</span></div>
        </Show>
      </fieldset>}>{r => <ReviewRules chain={p.chain} review={r} edit={() => setReview(undefined)} />}</Show>
    </div>
  </Panel>;
}
