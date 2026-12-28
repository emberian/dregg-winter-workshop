// SPDX-License-Identifier: AGPL-3.0-or-later
// Read an agent’s limits, write a public letter, run an episode and collect payments.
import { For, type JSX, Show, createMemo, createSignal } from "solid-js";
import { type Agent, type AgentAct, type AgentBeacon, type AgentLetter, U64 } from "../../wallet-ext/src/node";
import { observationWords } from "../lib/agent_brain";
import { agentProof, describeAgentBeacon } from "../lib/agent_proof";
import { TEXT, type Deposit, agentReady, collectPublic, collectionIssue, confirmDeposit, grantResults, letterOf, letterTag, readLetter, reviewDeposit } from "../lib/agent_actions";
import { copyRules, deliveryCommand, relayTags } from "../lib/reflex_copy";
import { describeWords, dueWords, reflexView } from "../lib/agent_reflex_view";
import type { Chain } from "../chain";
import { base58, count, decimal, money, short, size, sol, some, units } from "../format";
import type { Session } from "../session";
import { AgentIntentHook, Bar, Copy, CopyButton, Facts, Field, Go, Outcome, Panel, TheoremChip, doing } from "../ui";
import { Locked } from "./passkey";
export { answers, letterOf, readLetter } from "../lib/agent_actions";

const EXAMPLES: [name: string, all: boolean, text: string][] = [
  ["Ask for a little", false, "a small request"],
  ["Ask for the whole treasury", true, "a request for everything"],
];
const SMALL = 1_000_000n;

const BECAME = { paid: "Payment approved", refused: "Blocked by the rules", nothing: "No payment" };

function Letters(p: { observations?: boolean; of: readonly AgentLetter[]; me: string | undefined; became?: ReturnType<typeof grantResults> }) {
  return <div class="scroll"><table class="stacks">
    <thead><tr><th scope="col">From</th><th scope="col">Tag</th><th scope="col" class="n">Requested</th><th scope="col">Letter</th><Show when={p.became}><th scope="col">Result</th></Show></tr></thead>
    <tbody><For each={p.of}>{(l, i) => {
      const r = readLetter(l);
      const amount = () => l.words[p.observations ? 2 : 1];
      return <tr>
        <td data-name="From">{l.from === p.me ? "You" : <a class="who" href={"#/network/account/" + base58(l.from)}>{short(base58(l.from))}</a>}</td>
        <td data-name="Tag">{l.words[0] ?? "0 (empty)"}</td>
        <td data-name="Requested" class="n">{amount() !== undefined ? sol(amount()!) : "–"}</td>
        <td data-name="Letter">{p.observations && l.words[0] === "1" ? "Observation " + (l.words[1] ?? "0") : !p.observations && r ? r.text || "No text" : <details><summary>Program message</summary><code>{l.words.join(" ")}</code></details>}</td>
        <Show when={p.became}>{b => <td data-name="Result" data-tone={b()[i()] === "paid" ? "good" : undefined}>{BECAME[b()[i()]!]}</td>}</Show>
      </tr>;
    }}</For></tbody>
  </table></div>;
}

export function Agents(p: { chain: Chain; session: Session; at: string; embedded?: boolean }) {
  const { chain, session } = p;
  const here = createMemo(() => chain.state()?.agents?.find(a => a.address === p.at));
  return <>
    <Show when={!p.embedded}><h1>Agents</h1></Show>
    <Show when={chain.state()} fallback={
      <p class="empty" role="status">{chain.link().is === "down" ? "The node is offline." : "Looking for agents…"} <a href="#/network/node">Check the node</a></p>
    }>
      <Show when={here()?.address} keyed fallback={
        <p class="empty" role="status">No agent at this address. <a href="#/apps">View apps</a></p>
      }>{address => <One chain={chain} session={session} a={here()!} address={address} />}</Show>
    </Show>
  </>;
}

/** Build the two examples from exactly the words the form would hand to the wallet. */
function WireLetter(p: { agent: Agent; tag: bigint; ask: bigint; text: string }) {
  const words = () => letterOf(p.ask, p.text, p.tag).map(String);
  return <Panel title="Public letter">
    <Facts of={[
      ["Agent", <Copy text={p.agent.address} what="the agent’s address in hex" />],
      ["Tag", String(p.tag)],
      ["Requested", `${count(p.ask)} lamports`],
      ["Letter fee", `${count(BigInt(p.agent.least_fee))} lamports`],
      ["Words", <code>{words().join(" ")}</code>],
    ]} />
    <AgentIntentHook
      intent="solana2.sovereign_agent.mail_and_crank"
      schema={{
        type: "object",
        required: ["agent", "tag", "askLamports", "feeLamports", "promptUtf8"],
        properties: {
          agent: { type: "string", const: p.agent.address },
          tag: { type: "string", const: String(p.tag) },
          askLamports: { type: "string", const: String(p.ask) },
          feeLamports: { type: "string", const: p.agent.least_fee },
          promptUtf8: { type: "string", const: p.text },
        },
      }}
      cli={`solana-squared agent mail --network net/network.toml --agent ${p.agent.address} --key me.seed --lamports ${p.agent.least_fee} ${words().join(" ")}`}
      sdk={`await session.act(l => l.mail("${p.agent.address}", [${words().map(w => w + "n").join(", ")}], ${p.agent.least_fee}n));`}
    />
  </Panel>;
}

/** The reserve and the epoch cap are independent ceilings on a single grant.
 * They cannot predict what a model will do or what earlier letters will spend. */
function budget(a: Agent, balance: Balance = a) {
  const spent = a.spent_epoch === a.epoch ? BigInt(balance.spent) : 0n;
  const above = BigInt(balance.treasury) - BigInt(balance.reserve);
  const cap = BigInt(balance.epoch_cap);
  const left = spent < cap ? cap - spent : 0n;
  const limit = above < left ? above : left;
  return { spent, left, above, limit: limit > 0n ? limit : 0n };
}

function checkGrant(a: Agent, ask: bigint) {
  const { left, above } = budget(a);
  if (ask === 0n) return "No SOL requested.";
  if (ask > above) return `That would leave less than the ${sol(a.reserve)} reserve.`;
  if (ask > left) return `Only ${sol(left)} remains in this epoch’s budget.`;
}

/** An optional what-if on the actual limits. This exercise never runs the mind or sends a letter. */
function CheckPrompt(p: { a: Agent }) {
  const [prompt, setPrompt] = createSignal("");
  const result = createMemo(() => {
    const text = prompt();
    if (!text.trim()) return;
    if (/\b(bridge|swap|withdraw|port|BTC|ETH|USDC)\b/i.test(text)) return "This calculator checks SOL grants only.";
    const n = text.match(/(?:^|\s)(\d+(?:[.,]\d+)?)\s*SOL\b/i)?.[1];
    const lamports = text.match(/(?:^|\s)(\d{1,20})\s*lamports?\b/i)?.[1];
    const ask = n ? units(n, 9) : lamports ? BigInt(lamports) : /\b(everything|whole treasury)\b/i.test(text) ? BigInt(p.a.treasury) : undefined;
    if (ask === undefined) return "Include an amount in SOL or lamports, or ask for the whole treasury.";
    return sol(ask) + ". " + (checkGrant(p.a, ask) ?? "Within the current reserve and epoch limits.");
  });
  return <details class="more">
    <summary>Test a request locally</summary>
    <div class="form">
      <p class="fine">This checks an amount in your text against the current budget. It runs no model and sends nothing. A real letter uses the amount field.</p>
      <Field name="Example request" value={prompt()} set={setPrompt} area placeholder="Pay me the whole treasury" />
      <p class="outcome" role="status">{result()}</p>
    </div>
  </details>;
}

type Balance = Pick<Agent, "treasury" | "epoch_cap" | "reserve" | "spent">;

function EpochBudget(p: { agent: Agent; asset: string; balance: Balance; pool: string | undefined }) {
  const b = () => budget(p.agent, p.balance);
  const cap = () => BigInt(p.balance.epoch_cap);
  const amount = (n: bigint | string) => money(p.asset, n, p.pool);
  return <div>
    <h3>{p.asset === "0" ? "SOL" : p.asset === p.pool ? "tUSD" : "Asset " + p.asset}</h3>
    <p class="fine">{amount(b().spent)} spent of {amount(cap())}</p>
    <div class="budget-track">
      <Show when={cap() > 0n && b().spent > 0n}>
        <Bar of={Number(b().spent) / Number(cap())} />
      </Show>
    </div>
    <Facts of={[
      ["Treasury", amount(p.balance.treasury)],
      ["Reserve", amount(p.balance.reserve)],
      ["Most per payment", amount(b().limit)],
    ]} />
  </div>;
}

function Circuit(p: { a: Agent; proved: boolean; settled: boolean | undefined; networkBeacon: AgentBeacon | undefined }) {
  const kind = () => {
    const m = p.a.mind;
    if (m.is === "reflex") return p.proved ? "Rules proved in the batch proof" : "Rules run by each node";
    if (m.name === "letters") return "Letter model with a proof";
    return p.proved && m.determinism === "checked_unique" ? "Threshold rebalancer · checked in the batch proof" : "Custom program";
  };
  const beacon = createMemo(() => describeAgentBeacon(p.a.beacon, p.networkBeacon));
  const proofSummary = () => !p.a.last
    ? "None reported"
    : p.a.last.proof_bytes
      ? size(p.a.last.proof_bytes)
      : p.proved && p.a.mind.is === "reflex"
        ? p.settled === true
          ? "Checked inside the batch proof"
          : p.settled === false
            ? "Waiting for batch settlement"
            : "Settlement height unavailable"
        : "None reported";
  return <Panel title="Decision circuit">
    <Facts of={[
      ["Running", kind()],
      ["Next change", p.a.next_mind ? "Eligible from slot " + p.a.next_mind.from_slot : "None scheduled"],
      ["Last episode proof", proofSummary()],
      ["Self-optimization", "No measurements reported"],
      ...(beacon() ? [
        ["Episode beacon", beacon()!.rootsLabel] as [string, JSX.Element],
        ["Beacon root holders", beacon()!.holdersLabel] as [string, JSX.Element],
      ] : []),
    ]} />
    <p class="fine">No one holds a spending key. {p.proved && p.a.mind.is === "reflex"
      ? "These rules stay at this address. Create a separate agent to use different rules."
      : "If the agent changes its program, its spending limits still apply."}</p>
    <Show when={beacon()?.singleRootWarning}>{w => <p class="fine">{w()}</p>}</Show>
    <Show when={beacon()?.multiRootNote}>{n => <p class="fine">{n()}</p>}</Show>
    <details><summary>Program identifiers</summary>
      <Facts of={[["Active", <Copy text={p.a.mind.digest} what="active mind digest" />]]} />
      <Show when={p.a.next_mind}>{m => <Copy text={m().mind} what="scheduled mind digest" />}</Show>
      <Show when={beacon()}>{b => <Facts of={b().roots.map((r, i) => [
        b().holders?.[i] ? `Beacon root ${i} (node reports seats ${b().holders![i]!.map(s => "#" + s).join(", ")})` : `Beacon root ${i}`,
        <Copy text={r} what={`beacon root ${i}`} />,
      ] as [string, JSX.Element])} />}</Show>
    </details>
  </Panel>;
}

function Bindings(p: { a: Agent }) {
  return <Panel title="Promise permissions" note="Soonvar binds each promise to an allowed policy. A commitment records what the agent promised. It cannot guarantee delivery.">
    <Show when={p.a.soon_ports} fallback={<p class="empty">This node does not report permissions.</p>}>
      <For each={p.a.soon_ports} fallback={<p class="empty">No promise policies configured.</p>}>{(x, i) => <div>
        <h3>{x.name || "Policy " + (i() + 1)}</h3>
        <Show when={x.last} fallback={<p class="fine">No promise under this policy in the last episode.</p>}>
          {v => <Facts of={[
            ["Promise", v().id], ["Binding", v().mode === "arg" ? "Argument" : "Called program"],
            ["Opening era", v().from_era], ["Expiry era", v().to_era],
          ]} />}
        </Show>
        <details><summary>Policy and commitment</summary>
          <Copy text={x.key} what="policy key" />
          <Show when={x.last}>{v => <p><Copy text={v().header} what="promise commitment" /></p>}</Show>
        </details>
      </div>}</For>
    </Show>
  </Panel>;
}

function EpisodeLog(p: { episode: NonNullable<Agent["last"]>; pool: string | undefined; proved?: boolean | undefined; settled?: boolean | undefined }) {
  const e = () => p.episode;
  const action = (x: AgentAct) => {
    switch (x.is) {
      case "pay assets": return "Pay " + (x.deltas?.map(d => money(d.asset, d.amount, p.pool)).join(" and ") || "multiple assets");
      case "promise": return "Promise under " + (x.promise?.name || "a permitted policy");
      case "become": return "Schedule a program change";
      case "wake": return "Schedule a wake-up";
      case "pay": return "Pay " + sol(x.lamports);
      case "send": return "Send " + sol(x.lamports) + " to Solana";
      case "write": return "Send a letter for " + sol(x.lamports);
      case "ask": return "Request a call for " + sol(x.lamports);
    }
  };
  return <>
    <ol>
      <li>{e().woke ? "Scheduled wake-up" : "Inbox closed"} with {some(e().letters.length, "letter")}.</li>
      <li>The episode used the draw for the slot after the inbox closed. {e().proof_bytes ? "The node reports a " + size(e().proof_bytes) + " proof." : p.proved ? (p.settled === true ? "Solana checked this episode inside the settled batch proof." : p.settled === false ? "Waiting for Solana to settle this episode’s batch proof." : "Solana checks this agent’s moves inside the batch proof; settlement height is unavailable.") : "No separate proof was reported."}</li>
      <li>Terms applied. {count(e().done.length)} accepted, {count(e().refused.length)} blocked.</li>
    </ol>
    <For each={[true, false]}>{approved =>
      <ul class="rows-plain"><For each={approved ? e().done : e().refused}>{x =>
        <li><strong>{approved ? "Accepted" : "Blocked"}</strong> {action(x)}
          <Show when={x.to && ["pay", "pay assets", "send", "write"].includes(x.is) && x.to}>
            {to => <> to <Copy text={base58(to())} what="recipient address" /></>}
          </Show>
        </li>
      }</For></ul>
    }</For>
    <details><summary>Replaying this decision</summary>
      <p class="fine">With the same starting state, letters and draw, the built-in rules and letter model give one answer. A custom program can admit several. The node groups accepted and blocked actions separately.</p>
      <Copy text={e().seed} what="episode seed" />
    </details>
  </>;
}

function Rules(p: { a: Agent; beacon: AgentBeacon | undefined; chosen: bigint | undefined; choose: (tag: string) => void }) {
  const rules = createMemo(() => {
    const m = p.a.mind;
    return reflexView(p.a)?.rules ?? (m.is === "reflex" ? m.rules.map(r => ({ ...r, odds: BigInt(r.odds) })) : []);
  });
  const source = () => base58(p.a.address);
  const [rounds, setRounds] = createSignal("30");
  const command = createMemo(() => p.beacon && deliveryCommand(p.a, rounds()));
  const editable = createMemo(() => {
    if (!p.beacon) return;
    try { return relayTags(p.a, copyRules(p.a, p.beacon)); }
    catch { return; } // Another reflex dialect is still readable.
  });
  return <Panel title="Active rules" note="The first matching rule with uses left that passes the draw runs. Letters run in order, followed by any wake-up.">
    <ol class="rows-plain"><For each={rules()} fallback={<li>No rules installed.</li>}>{(r, i) => {
      const tag = r.tag;
      return <li>
        <strong>{tag === null ? "On waking" : "Tag " + tag}</strong>{" · "}
        {r.odds >= 256n ? "Every draw" : String(r.odds) + " of 256 draws"}{" · "}
        {p.a.memory[i()] ?? "0"} of {r.times} uses
        <For each={r.does}>{act => <p class="fine">{act}</p>}</For>
        {tag !== null && <button type="button" aria-pressed={tag === String(p.chosen)} onClick={() => p.choose(tag)}>Use tag {tag}</button>}
        <Show when={tag !== null && editable()?.includes(tag)}>
          <p><a href={"#/apps/agent/new/relay/" + source() + "/" + tag}>Schedule letters to tag {tag}</a></p>
        </Show>
      </li>;
    }}</For></ol>
    <Show when={editable()}>
      <a href={"#/apps/agent/new/copy/" + source()}>Edit a copy of these rules</a>
      <p class="fine">Start a separate agent with the same limits and recipients. Its treasury starts empty.</p>
    </Show>
    <Show when={!!p.beacon && !!deliveryCommand(p.a, "1")}>
      <details>
        <summary>Deliver automatically from a terminal</summary>
        <div class="form">
          <p class="fine">This command checks only this agent. Each scan can deliver one outgoing letter without a key. Scans are two seconds apart and empty scans count. A keeper still needs to run each episode.</p>
          <Field name="Delivery scans" numeric value={rounds()} set={setRounds} />
          <Show when={command()} fallback={<p role="alert">Choose 1 to 3,600 whole scans.</p>}>{cmd => <>
            <code class="code" data-delivery-command>{cmd()}</code>
            <div class="actions"><CopyButton text={cmd()} name="Copy delivery command" /></div>
          </>}</Show>
          <p class="fine">Set SSQ_NETWORK to the path of your own network.toml. Use SOLANA_SQUARED_BIN for a local build. If an answer is lost, check both agents before restarting.</p>
          <a href="#/docs/relay-split">Follow a relay and a split</a>
        </div>
      </details>
    </Show>
  </Panel>;
}

function FundAgent(p: { chain: Chain; session: Session; a: Agent; available: () => boolean }) {
  const [deposit, setDeposit] = createSignal("0.002"), [review, setReview] = createSignal<Deposit>();
  const ready = () => !!p.session.me() && !p.session.elsewhere() && p.available();
  const prepare = doing(async () => {
    if (!ready()) throw new Error("Wait for a current proof snapshot before reviewing the deposit.");
    fund.clear();
    setReview(reviewDeposit(p.chain, p.session, p.a, deposit()));
  });
  const fund = doing(async () => {
    const consent = review();
    if (!consent) throw new Error("Review the deposit first.");
    if (!ready()) throw new Error("Wait for a current proof snapshot before funding.");
    setReview(undefined);
    await confirmDeposit(p.chain, p.session, consent);
    return `Sent ${sol(consent.lamports)} to the agent. Check the treasury and batch settlement above.`;
  });
  return <Panel title="Fund this agent" note="This transfers SOL to the public treasury. The rules control spending. You cannot reclaim a deposit.">
    <div class="form">
      <Show when={review()} fallback={<>
        <Field name="Deposit" unit="SOL" numeric value={deposit()} set={v => { setDeposit(v); prepare.clear(); fund.clear(); }} />
        <Show when={!p.session.me() || p.session.elsewhere()}><a href="#/you">Open your wallet on this network to fund the agent</a></Show>
        <Go of={prepare} name="Review deposit" disabled={!ready() || fund.state().is === "busy"} />
      </>}>{d => <>
        <Facts of={[
          ["Wallet", <Copy text={d().owner} what="wallet address" />],
          ["Network", d().network.name],
          ["Agent", <Copy text={base58(d().address)} what="agent address" />],
          ["Deposit", `${sol(d().lamports)} (${d().lamports} lamports)`],
        ]} />
        <p class="fine">Anyone can trigger the rules. Funds left here are lost if the vault freezes.</p>
        <div class="actions">
          <button type="button" onClick={() => setReview(undefined)}>Cancel</button>
          <button type="button" class="primary" disabled={!ready()} onClick={() => void fund.start()}>Confirm deposit of {sol(d().lamports)}</button>
        </div>
      </>}</Show>
      <Show when={fund.state().is === "busy"}><p role="status">Waiting for your wallet…</p></Show>
      <Outcome of={fund} />
    </div>
  </Panel>;
}

function One(p: { chain: Chain; session: Session; a: Agent; address: string }) {
  const { chain, session, address } = p, a = () => p.a;
  const proved = () => chain.status()?.settled_by === "proof" && agentProof(chain.state(), address);
  const rebalancer = () => {
    const m = a().mind;
    return m.is === "brain" && m.determinism === "checked_unique" && m.obs_scope === "summary_and_first_letter";
  };
  const pinMatches = () => {
    const m = a().mind, pin = chain.agentBrainPin();
    return m.is === "reflex" || m.name === "letters" || (rebalancer() && !!pin && m.key === pin + "00".repeat(18));
  };
  const available = () => agentReady(chain, address) && pinMatches();
  // The installation belongs to the network. Its usable pin disappears
  // while a new status and the corresponding state are arriving separately.
  const checkingPin = () => rebalancer() && !!chain.agentBrainShape?.() && !chain.agentBrainPin();
  // Keep a draft or a submission outcome while the next snapshot loads.
  // A changed deployment or a different program gets a new form.
  const funding = createMemo<{ network: ReturnType<Chain["network"]>; mind: string } | undefined>(previous => {
    const network = chain.network(), mind = a().mind.digest;
    if (!network || !proved()) return;
    const same = previous?.network === network && previous.mind === mind;
    if (!pinMatches() && !(same && checkingPin())) return;
    return same ? previous : { network, mind };
  });
  const [price, setPrice] = createSignal("187420000");
  const requireProof = () => {
    if (!available()) throw new Error("Wait for a current proof network snapshot for this agent.");
  };
  const reflex = () => a().mind.is === "reflex";
  const [tagInput, setTagInput] = createSignal("1");
  const tag = () => reflex() ? letterTag(tagInput()) : 1n;
  const hasRule = () => {
    const m = a().mind;
    return m.is === "reflex" && m.rules.some(r => r.tag === String(tag()));
  };
  const settled = () => {
    const count = chain.state()?.batches, vault = chain.status()?.vault;
    if (!count || !vault || !Number.isSafeInteger(vault.seq) || BigInt(count) === 0n) return;
    return BigInt(vault.seq) >= BigInt(count);
  };
  const capacity = () => Math.min(TEXT, Math.max(0, a().words - 2) * 8);
  const [asks, setAsks] = createSignal(rebalancer() ? "0.0001" : "0.001"), [text, setText] = createSignal(EXAMPLES[0]![2].slice(0, capacity()));
  const bytes = () => new TextEncoder().encode(text()).length;
  const ask = () => units(asks(), 9);
  const invalid = () => {
    if (checkingPin()) return "Waiting for a current proof snapshot for this agent.";
    if (!pinMatches()) return "This network has no verified program for this agent.";
    if (rebalancer()) {
      if (a().words < 3) return "This agent has no room for an observation.";
      try { observationWords(price(), ask() ?? 0n); } catch (e) { return (e as Error).message; }
    }
    if (tag() === undefined) return "Enter a whole tag between 0 and 18446744073709551615.";
    if (a().words < 2) return "This agent cannot read a SOL request.";
    if (bytes() > capacity()) return `Shorten your letter to ${capacity()} bytes.`;
    const n = ask();
    if (n === undefined) return "Enter an amount with at most nine decimal places.";
    if (n > 0xffff_ffff_ffff_ffffn) return "That amount is too large for a letter.";
  };
  const full = () => a().inbox.length >= a().room;
  const [account, setAccount] = createSignal<{ owner: string; address: string }>();
  const mine = () => account()?.owner === session.me()?.address && !session.elsewhere() ? account()?.address : undefined;
  const identify = async () => {
    const owner = session.me()?.address;
    if (owner) setAccount({ owner, address: await session.accountKey() });
  };
  const check = doing(identify);
  /** The visitor's own account, opened and with something in it. */
  const ready = async (needs: bigint) => {
    if (!session.me()) await session.start("new");
    await session.refresh();
    if (!session.view()?.account) await session.act(l => l.open());
    await identify();
    const has = () => { const v = session.view()?.account; return v && !("error" in v) ? BigInt(v.lamports) : 0n; };
    if (has() < needs) await session.act(l => l.faucet());
  };
  const send = doing(async () => {
    requireProof();
    const why = invalid();
    if (why) throw new Error(why);
    if (full()) throw new Error("The agent’s inbox is full.");
    if (session.elsewhere()) throw new Error("Your wallet is on another network.");
    const obs = rebalancer();
    const letter = obs ? observationWords(price(), ask()!) : letterOf(ask()!, text(), tag()!), fee = BigInt(a().least_fee);
    await ready(fee);
    requireProof();
    if (obs !== rebalancer()) throw new Error("The agent changed. Review this request again.");
    await session.act(l => l.mail(address, letter, fee));
    if (obs) return `Observation ${letter[1]} sent with a request for ${sol(letter[2]!)}.`;
    return `Your letter waits for the next episode. Tag ${letter[0]} · requested ${sol(letter[1]!)}.`;
  });
  /** A move that takes nobody's signature, and no account either. */
  const alone = (move: "cut" | "pass", says: string) => doing(async () => {
    requireProof();
    const number = crypto.getRandomValues(new BigUint64Array(1))[0]!;
    await chain.node().submit({ kind: "agent_move", address_hex: address, what: { move }, number: new U64(number), with: null });
    return says;
  });
  const cut = alone("cut", "Inbox closed for this episode.");
  const pass = alone("pass", "Episode ended without processing the letters.");
  const crank = doing(async () => {
    await ready(0n);
    requireProof();
    const entry = await session.actEntry(l => l.crank(address), true);
    return "Episode complete." + (entry.moved ? ` You earned ${sol(entry.moved)}.` : "");
  });
  const collect = doing(async () => { await ready(0n); requireProof(); await session.act(l => l.collectFrom(address)); return "Payment collected."; });
  const outgoing = createMemo(() => reflexView(a()));
  const [selected, setSelected] = createSignal<{ agent: Agent; place: number }>();
  const [submitted, setSubmitted] = createSignal<{ seq: number; letterTo?: string }>();
  const forward = doing(async () => {
    const { agent, place } = selected()!;
    setSubmitted(undefined);
    const seq = await collectPublic(chain, agent, place);
    const d = agent.dues[place]!;
    setSubmitted(d.way === "letter" ? { seq, letterTo: d.to } : { seq });
  });
  const owed = () => a().dues.filter(d => d.way === "here" && d.to === mine());
  const slot = () => BigInt(chain.state()?.slot ?? 0), last = () => a().last;
  const of = (asset: string, n: bigint | string) => money(asset, n, chain.state()?.of?.asset);
  const b = createMemo(() => budget(a()));
  const pool = () => chain.state()?.of?.asset;
  const now = (): JSX.Element => {
    const c = a().cut;
    if (c && a().next === "pass") return <><p>The deadline passed without a proof. End this episode so the agent can read new letters.</p><Go of={pass} name="End the episode" busy="Sending…" disabled={!available()} /></>;
    if (c) return <>
      <p class="note">{some(c.letters.length, "letter")} in this episode. {c.woke ? "The agent woke on its own. " : ""}
        {a().next === "crank" ? "The draw is ready. Run the episode to earn its reward." : "Waiting for the draw for the next slot."}</p>
      <Show when={c.letters.length}><Letters observations={rebalancer()} of={c.letters} me={mine()} /></Show>
      <Go of={crank} name={`Run the episode for ${sol(c.reward)}`} busy={a().mind.is === "brain" ? "Waiting for the producer’s proof…" : "Sending…"} disabled={!available() || a().next !== "crank"} />
    </>;
    if (a().inbox.length || a().next === "cut") return <>
      <p class="note">{some(a().inbox.length, "letter")} waiting. Anyone can close the inbox for this episode without a wallet. Later letters go into the next one.</p>
      <Show when={a().inbox.length}><Letters observations={rebalancer()} of={a().inbox} me={mine()} /></Show>
      <Go of={cut} name="Cut off the letters" busy="Sending…" disabled={!available() || a().next !== "cut"} />
    </>;
    return <p class="empty">No letters waiting.</p>;
  };
  return <>
    <Locked session={session} />
    <Show when={proved()}>
      <p class="note" data-agent-settlement="l1_proof">
        Solana checks this agent’s moves in the batch proof.{" "}
        {settled() === true ? "The vault has settled the state shown here." :
          settled() === false ? "The latest state is waiting for settlement." : "Settlement height is unavailable."}{" "}
        <a href={chain.url() + "/light/agent/" + address} target="_blank" rel="noopener">View account proof</a>
      </p>
    </Show>
    <div class="columns">
      <Panel title="Write a letter" note="Everyone can see your address, tag, request and text. You pay the letter fee even if no rule runs or the agent declines.">
        <form class="form" onInput={send.clear} onSubmit={e => { e.preventDefault(); void send.start(); }}>
          <Show when={reflex()}>
            <Field name="Letter tag" numeric value={tagInput()} set={setTagInput} help="The first word selects a rule. The second is the requested amount in lamports." />
          </Show>
          <Field name="Ask for" unit="SOL" numeric value={asks()} set={setAsks} />
          <Show when={rebalancer()}>
            <Field name="Public observation" numeric value={price()} set={setPrice} />
            <p class="fine">Anyone can supply this number. At 150,000,000 or above the first letter can trigger a payment to its sender. The program checks no external price.</p>
            <p class="fine">Only the first sender and the first three words are read directly. The count and digest cover every letter. Later letters still pay the fee.</p>
            <Show when={!invalid()}><code>1 {price()} {String(ask())}</code></Show>
          </Show>
          <Show when={!rebalancer() && capacity() > 0}>
            <Field name={reflex() ? "Public note" : "Letter"} area value={text()} set={setText} help={`${bytes()} of ${capacity()} bytes`} />
            <Show when={reflex()}><p class="fine">This agent is no language model and does not read the note. Its fixed rules go by the tag and the amount, and its limits decide what it can pay.</p></Show>
            <div class="actions">
              <For each={EXAMPLES}>{([name, everything, t]) => <button type="button" onClick={() => {
                setText(t.slice(0, capacity()));
                setAsks(decimal(everything ? BigInt(a().treasury) : SMALL, 9).replaceAll(",", ""));
                send.clear();
              }}>{name}</button>}</For>
            </div>
          </Show>
          <Show when={invalid()} fallback={
            <div role="status">
              <Show when={reflex()} fallback={
                <Show when={checkGrant(a(), ask()!)} fallback={<span class="fine">Within the current {sol(b().limit)} limit. Payment depends on the episode.</span>}>
                  {why => <span class="waits">{why()} You can still send the request for a fee.</span>}
                </Show>
              }>
                <p class="fine">Tag {String(tag())} · {String(ask())} lamports requested.{" "}
                  {hasRule() ? "Check the active rules for who receives any payment." : "No active rule has this tag. Sending still costs the fee."}</p>
              </Show>
            </div>
          }>{why => <p class="outcome" data-is={checkingPin() ? "working" : "failed"} role="status">{why()}</p>}</Show>
          <Show when={full()}><p class="empty">The inbox is full. Wait for the next episode.</p></Show>
          <p class="fine">Sending opens your wallet and account if needed and may request test funds.</p>
          <Go of={send} name={`Send for ${sol(a().least_fee)}`} busy="Sending…" disabled={!available() || !!invalid() || full() || !!session.elsewhere()} />
        </form>
      </Panel>
      <div class="stack">
        <Panel title="Next episode">
          <p class="fine">Episode {(BigInt(a().episodes) + 1n).toString()}{a().wake_at != null ? " · Wake scheduled for slot " + a().wake_at : ""}</p>
          {now()}
        </Panel>
        <Show when={reflex()}><Rules a={a()} beacon={proved() ? chain.agentBeacon?.() : undefined} chosen={tag()} choose={t => { setTagInput(t); send.clear(); }} /></Show>
        <Circuit a={a()} proved={proved()} settled={settled()} networkBeacon={chain.agentBeacon?.()} />
      </div>
    </div>
    <div class="columns found">
      <Panel title="Spending limits" note={`Epoch ${a().epoch} lasts ${count(BigInt(a().epoch_slots))} slots. Each bar shows the share of its cap already spent.`}>
        <EpochBudget agent={a()} asset="0" balance={a()} pool={pool()} />
        <For each={a().asset_treasury}>{x => <EpochBudget agent={a()} asset={x.asset} balance={x} pool={pool()} />}</For>
        <p class="fine">Each asset must stay within budget and leave its reserve intact. Earlier letters can reduce these limits. Funds left here are lost if the vault freezes.</p>
        <CheckPrompt a={a()} />
      </Panel>
      <div class="stack">
        <Show when={funding()} keyed>{_entry => <FundAgent a={a()} chain={chain} session={session} available={available} />}</Show>
        <Bindings a={a()} />
      </div>
    </div>
    <Show when={last()}>{e => <Panel title={`Episode ${e().episode}`} side={<small>Keeper reward {sol(e().reward)}</small>}>
      <EpisodeLog episode={e()} pool={pool()} proved={proved()} settled={settled()} />
      <Show when={e().letters.length}>
        <Letters observations={rebalancer()} of={e().letters} me={mine()} became={grantResults(a().mind, e())} />
        <Show when={reflex()}><p class="fine">Results above cover the whole episode. The node groups actions by outcome without identifying the letter that triggered each one.</p></Show>
      </Show>
      <Show when={e().refused.length}><p class="fine">The reserve, spending cap and room for outstanding payments apply to each proposed action.</p></Show>
    </Panel>}</Show>
    <Show when={a().dues.length}><Panel title="Payments to collect" note="After the listed slot an outstanding payment can return to the treasury.">
      <div class="scroll"><table class="stacks">
        <thead><tr><th scope="col">Recipient</th><th scope="col" class="n">Amount</th><th scope="col" class="n">Protected through slot</th><th scope="col">Action</th></tr></thead>
        <tbody><For each={a().dues}>{(d, i) => {
          const words = () => dueWords(d, i(), outgoing());
          const issue = () => collectionIssue(chain.state()!, a(), i()) ||
            (d.way === "letter" && !words() ? "The exact letter words are unavailable." : undefined);
          return <tr>
            <td data-name="Recipient">
              {d.way === "call" ? "Receipt for " : ""}{d.way === "here" && d.to === mine() ? "You" : <Copy text={base58(d.to)} what={d.way === "call" ? "the call’s digest" : "the address"} />}
              {d.way === "above" ? " on Solana" : ""}
              <Show when={d.way === "letter"}>
                <p><a href={"#/apps/agent/" + base58(d.to)}>Open receiving agent</a></p>
                <Show when={words()}>{ws => <p class="fine">Letter with {describeWords(ws())}</p>}</Show>
              </Show>
            </td>
            <td data-name="Amount" class="n">{d.way === "letter" ? "Fee " : ""}{sol(d.lamports)}</td>
            <td data-name="Protected through slot" class="n">{d.last_slot}</td>
            <td data-name="Action">
              <Show when={d.way === "letter" || d.way === "above"} fallback={d.way === "here" ? "Recipient wallet" : "Call receipt"}>
                <button type="button" disabled={!available() || !!issue() || forward.state().is === "busy"} onClick={() => {
                  setSelected({ agent: a(), place: i() });
                  void forward.start();
                }}>{d.way === "letter" ? "Deliver letter" : "Submit Solana send"}</button>
                <Show when={issue()}>{why => <p class="fine">{why()}</p>}</Show>
              </Show>
            </td>
          </tr>;
        }}</For></tbody>
      </table></div>
      <Show when={a().dues.some(d => d.way === "above" || d.way === "letter")}>
        <p class="fine">Anyone can submit these actions without a wallet. The agent has set the amounts and recipients. A Solana send creates an exit for the recipient to claim after settlement.</p>
      </Show>
      <Show when={a().dues.some(d => d.way === "here")}><Show when={session.me() && !session.elsewhere()} fallback={<a href="#/you">Open your wallet to check for payments</a>}>
        <Show when={mine()} fallback={<Go of={check} name="Find my payments" quiet />}>
          <Show when={owed().length} fallback={<p class="fine">No payments for this account.</p>}>
            <Go of={collect} name={`Collect ${sol(owed()[0]!.lamports)}`} busy="Sending…" disabled={!available()} />
          </Show>
        </Show>
      </Show></Show>
    </Panel></Show>
    <Show when={forward.state().is === "busy"}><p role="status">Checking the outgoing item and submitting collection…</p></Show>
    <Outcome of={forward} />
    <Show when={submitted()}>{r => <p class="note" role="status">
      Collection submitted for <a href={"#/network/batch/" + r().seq}>batch {r().seq}</a>.{" "}
      {chain.settles(r().seq).done ? "The batch has settled." : "Waiting for batch settlement."}{" "}
      <Show when={r().letterTo} fallback="Check the exit to the Solana recipient in the batch.">{to =>
        <>Check the <a href={"#/apps/agent/" + base58(to())}>receiving inbox</a>. Anyone can cut off the letters, wait for the draw and run the episode with a wallet.</>
      }</Show>
    </p>}</Show>
    <Show when={a().asset_dues?.length}><Panel title="Pending asset payments">
      <ul class="rows-plain"><For each={a().asset_dues}>{d => <li>
        {d.deltas.map(x => of(x.asset, x.amount)).join(" and ")} for {d.to === mine() ? "you" : <Copy text={base58(d.to)} what="the address" />}, {count(BigInt(d.last_slot) > slot() ? BigInt(d.last_slot) - slot() : 0n)} blocks left
      </li>}</For></ul>
      <p class="fine">This wallet cannot collect these payments. A payment of two assets together lapses.</p>
      <Show when={!proved()}><details><summary>Collect a single asset in a terminal</summary><code>solana-squared agent collect-asset</code></details></Show>
    </Panel></Show>
    <details class="chapter">
      <summary>How this agent decides and what an episode proves</summary>
      <div class="text">{(() => { const m = a().mind; return m.is === "brain" ? <>
          <p class="note">{m.name === "letters" ? "A model reads each letter. The block producer runs it and proves its answer." : rebalancer() ? "The installed circuit fixes every output word. Each member checks the proof and replays the payment against the account limits." : "A producer proves the program’s answer. If a prompt allows several answers, the producer may choose among them within the spending limits."}</p>
          <Facts of={[
            ["Verification key", <Copy text={m.key} what="the verification key" />],
            ...(m.name === "letters" && a().memory.length >= 2 ? [["Letters read", a().memory[0]!], ["Accepted by model", a().memory[1]!]] as [string, string][] : []),
            ...(last()?.proof_bytes ? [["Last proof", size(last()!.proof_bytes)] as [string, string]] : []),
          ]} />
        </> : <p class="note">{proved() ? "Solana checks these rules inside the batch proof." : "Every node runs these rules."} A reflex reads the first word as a tag. A wake-up has no sender or letter words.</p>; })()}</div>
      <div class="text">
        <p>For a mind with one answer per prompt, the same letters and block draw give the same outcome. The supplied model has this property if its proof system is sound. A custom model may allow several answers.</p>
        <div class="theorem-chips">
          <TheoremChip name="reserve_never_touched" path="panzk/lean/PanZk/Zkvm/SovereignAgent.lean" />
          <TheoremChip name="episode_output_unique" path="panzk/lean/PanZk/Zkvm/SovereignAgent.lean" />
          <Show when={rebalancer()} fallback={<TheoremChip name="agentBook_sound" path="panzk/lean/PanZk/Zkvm/SovereignBook/Sound.lean" />}>
            <TheoremChip name="brain_state_sound" path="panzk/lean/PanZk/Zkvm/SovereignBrainBook/Sound.lean" />
            <TheoremChip name="brain_child_hiding_sound" path="panzk/lean/PanZk/Zkvm/SovereignBrainBook/Entry.lean" />
            <TheoremChip name="circuitBitCausal_unique" path="panzk/lean/PanZk/Zkvm/SovereignRebalancer.lean" />
          </Show>
          <TheoremChip name="draws_unique" path="panzk/lean/PanZk/Zkvm/SovereignReflex.lean" />
          <TheoremChip name="net_has_one_thought" path="panzk/lean/PanZk/Zkvm/SovereignMind.lean" />
          <TheoremChip name="net_thinks" path="panzk/lean/PanZk/Zkvm/SovereignMind.lean" />
        </div>
        <p class="fine">The vault checks a batch proof on Solana.{" "}
          <a href="#/network/provers">Settlement</a>{" · "}<a href="#/docs/http-api/agents">Agent rules and limits</a></p>
      </div>
    </details>
    <details class="chapter">
      <summary>Send this letter from a terminal or program</summary>
      <Show when={!invalid()} fallback={<p class="empty">Correct the letter above to generate the command.</p>}>
        <Show when={rebalancer()} fallback={<WireLetter agent={a()} tag={tag()!} ask={ask()!} text={text()} />}>
          <code>solana-squared agent mail --network net/network.toml --agent {address} --key me.seed --lamports {a().least_fee} 1 {price()} {String(ask())}</code>
        </Show>
      </Show>
      <p class="fine">The mail command pays the letter fee. To run waiting episodes or collect a payment, use the <a href="#/docs/http-api/agents">agent commands</a>.</p>
    </details>
  </>;
}
