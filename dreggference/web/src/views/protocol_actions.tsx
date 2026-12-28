// SPDX-License-Identifier: AGPL-3.0-or-later
import { For, Index, Match, Show, Switch, createMemo, createSignal } from "solid-js";
import { type Receipt, unconfirmed } from "../../wallet-ext/src/node";
import { brainHome } from "../lib/reflex_home";
import { agentProof } from "../lib/agent_proof";
import { ReflexBuilder } from "./reflex_builder";
import { available, directNode } from "../lib/action_outcome";
import type { Chain } from "../chain";
import { encodeBrainTermsHex, encodeMindVkHex, prepareAgent } from "../lib/agent_brain";
import { base58, said, size, sol, units } from "../format";
import { type Action, type Draft, type Target, prepare, titles } from "../lib/protocol_actions";
import { vaultDescriptor } from "../lib/ledger_objects";
import { Copy, CopyButton, Field, Panel } from "../ui";

const keyHelp = "Use a Solana address or 32 bytes in hex.";
const admission = [
  ["circuit_code_hex", "Circuit code", "hex"], ["statement_words", "Admission statement", "words"], ["zolean_cert_hex", "Admission certificate (.zolean)", "hex"],
] as const;
type Input = readonly [name: string, label: string, type?: "hex" | "words" | "json" | "number" | "address", hint?: string];
const inputs: Record<Action, readonly Input[]> = {
  agent_create: [
    ["terms_hex", "Agent terms", "hex", "Spending limits, reserve and timing from agent::Terms."],
    ["mind_hex", "Initial mind", "hex", "Use encoded reflex rules or the installed rebalancer key."],
    ["number", "Agent number", "number", "Change this to distinguish agents with identical terms and mind."],
  ],
  agile_create: [["first_hex", "Initial account and certificate", "hex", "Use agile::First with terms, verifier, state and admission proof."]],
  bounty_create: [["terms_hex", "Contract terms", "hex", "214 bytes from write_bounty_terms, including the owner and reward per row."], ...admission],
  bounty_pay: [
    ["to_hex", "Solana recipient", "address"], ["lamports", "Principal to release (lamports)", "number"],
    ["signature_hex", "Owner signature", "hex", "Sign the payment with the contract owner’s Ed25519 key."],
    ["wires_hex", "Circuit wires (optional)", "hex", "Leave blank for the node to compute them."],
  ],
  treasury_open: [
    ["owner", "Owner account", "address", "The Solana² account that signs for and receives payments."],
    ["unit", "Lamports per unit", "number"], ["share", "Units per row", "number"],
    ["rows", "Initial rows", "number", "Choose 1 to 64 rows. Partial payments require one row."],
    ["reward", "Reward per row saved", "number", "Paid to the finder from the separate bounty, in lamports."],
    ["number", "Treasury number", "number", "Use another number to open a second treasury with the same rules."],
  ],
  treasury_create: [["owner_pubkey_hex", "Owner public key", "hex", "32-byte Ed25519 public key."], ["floor_hex", "Floor digest", "hex", "50 bytes identifying the minimum policy."], ...admission],
  treasury_pay: [["vault_proof_wire_hex", "Signed vault proof", "hex", "Include the owner’s signature and circuit proof for these payments in order."],
    ["wires", "Circuit wires", "words"]],
  treasury_upgrade: [
    ["next_circuit_code_hex", "Replacement circuit", "hex"], ["owner_pubkey_hex", "Next owner public key", "hex"],
    ["consent_signature_hex", "Current owner consent", "hex", "64-byte Ed25519 signature for this change."],
    ["statement_words", "Admission statement (optional)", "words"], ["zolean_cert_hex", "Admission certificate (optional)", "hex", "Include both admission fields when the new circuit needs admission."],
  ],
  across_instances: [["salt", "Transaction salt", "hex", "32 bytes."], ["fee", "Fee (lamports)", "number"]],
  settle_child: [
    ["child", "Child number", "number"], ["message_hex", "Parent message", "hex"],
    ["signatures_hex", "Parent signatures", "json", "List each 64-byte signature in message order."],
    ["arrivals", "Arriving accounts", "json", "Use [program hex, data hex] pairs in message order."],
    ["calls", "Child messages", "json", "Each call has message_hex and signatures_hex."],
    ["batch_hex", "Child batch proof", "hex", "Use the bytes from write_batch_zk."],
  ],
  settle_below: [
    ["account", "Ledger account in the parent", "address"], ["number", "Batch number", "number"],
    ["entries", "Deposits", "json", "Each entry has to, lamports and back."],
    ["acts", "Actions in this batch", "json", "Use act = open, move, change_key or settle. A nested settle includes the batch fields directly."],
    ["with", "Other parent legs", "json", "Include account, new_commitment, signed lamports, auth_hex and any signer_pubkey_hex."],
    ["at", "Ledger leg position", "number", "Number of other legs before the ledger."], ["fee", "Proof fee (lamports)", "number"],
    ["proof_hex", "Folded child proof", "hex"],
  ],
};

export function download(name: string, body: string) {
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([body], { type: "application/json" }));
  a.download = name;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 30_000);
}

function Edit(p: { field: Input; draft: Draft; set: (name: string, value: string) => void }) {
  const [key, label, type, help] = p.field;
  const hint = type === "words" ? "Enter decimal words separated by spaces." : type === "address" ? keyHelp : undefined;
  return <Field name={label} value={p.draft[key] ?? ""} set={v => p.set(key, v)} area={type === "hex" || type === "json" || type === "words"}
    numeric={type === "number"} placeholder={type === "hex" ? "Hex bytes" : type === "json" ? "JSON array" : ""} help={help ?? hint} />;
}

function TransferRows(p: { cross: boolean; set: (value: string) => void }) {
  const initial = (): Draft => p.cross ? { proof: "Panel", asset: "0", amount: "0", lamports: "0" } : {};
  const [rows, setRows] = createSignal([initial()]);
  function change(next: Draft[]) {
    setRows(next);
    p.set(JSON.stringify(next.map(r => p.cross ? {
      account: r.account, commitment: r.commitment, lamports: r.lamports, amount: r.amount, asset: r.asset,
      shown: r.proof === "Signed"
        ? { Signed: { signer_pubkey_hex: r.signer, signature_hex: r.signature } }
        : r.proof === "Contract"
          ? { Contract: { opening_hex: r.opening, proof_hex: r.proof_hex } }
          : { [r.proof!]: r.leg },
    } : [r.to, r.lamports])));
  }
  change(rows());
  const name = p.cross ? "leg" : "recipient";
  return <>
    <Index each={rows()}>{(r, i) => {
      const set = (key: string, value: string) => change(rows().map((v, j) => j === i ? { ...v, [key]: value } : v));
      const field = (...field: Input) => <Edit field={field} draft={r()} set={set} />;
      return <div class="form" role="group" aria-label={name + " " + (i + 1)}>
        <div class="actions"><strong>{p.cross ? "Leg" : "Recipient"} {i + 1}</strong>
          <Show when={rows().length > 1}><button type="button" class="text" onClick={() => change(rows().filter((_, j) => j !== i))}>Remove {name}</button></Show>
        </div>
        <Show when={p.cross} fallback={<>{field("to", "Solana recipient", "address")}{field("lamports", "Lamports", "number")}</>}>
          {field("account", "Account", "address")}{field("commitment", "New commitment", "hex")}
          {field("lamports", "Lamport change", undefined, "Use a minus sign for a debit.")}
          <div class="pair">{field("asset", "Asset number", "number")}{field("amount", "Asset change")}</div>
          <label class="field"><span>Proof type</span><select value={r().proof} onChange={e => set("proof", e.currentTarget.value)}>
            <option>Panel</option><option>Lane</option><option>Book</option><option>Proven</option><option>Contract</option><option>OneTime</option><option>Signed</option>
          </select></label>
          <Switch fallback={field("leg", "Encoded proof leg", "hex")}>
            <Match when={r().proof === "Signed"}>
              {field("signer", "Signer public key", "hex")}{field("signature", "Ed25519 signature", "hex")}
            </Match>
            <Match when={r().proof === "Contract"}>
              {field("opening", "Contract opening", "hex")}{field("proof_hex", "ClosingBook lane-18 proof", "hex")}
            </Match>
          </Switch>
        </Show>
      </div>;
    }}</Index>
    <div><button type="button" onClick={() => change([...rows(), initial()])}>Add {name}</button></div>
  </>;
}

type Request = ReturnType<typeof prepare> & { requestedPin?: string; home?: { address: string; shape: string } };
function Review(p: { chain: Chain; request: Request; draft: Draft; available: string | undefined; descriptor?: string | undefined; edit: () => void }) {
  const { kind, path, direct, body, requestedPin, home } = p.request;
  const payments: [string, string][] = kind === "treasury_pay" ? JSON.parse(p.draft.payouts!) :
    kind === "bounty_pay" ? [[p.draft.to_hex!, p.draft.lamports!]] : [];
  const funds = p.available;
  const node = p.chain.url(), network = p.chain.network();
  const file = kind + ".json";
  const command = 'curl -fsS -H "Content-Type: application/json" --data-binary @' + file + ' "$NODE' + path + '"';
  const [busy, setBusy] = createSignal(false), [receipt, setReceipt] = createSignal<Receipt>(), [error, setError] = createSignal(""), [pending, setPending] = createSignal(false);
  const ready = () => (!requestedPin || requestedPin === p.chain.agentBrainPin()) &&
    (!home || home.shape === p.chain.agentBrainShape()) &&
    (!direct || directNode(p.chain)) && available(p.chain, kind) && network && network === p.chain.network() && node === p.chain.url() && funds === p.available && p.chain.link().is === "up" && !p.chain.status()?.vault?.frozen;
  const listed = () => {
    if (!home || !receipt() || !ready()) return;
    const state = p.chain.state();
    const agent = state?.agents?.find(a => a.address === home.address);
    if (agent?.mind.is === "brain" && agent.mind.key === requestedPin + "00".repeat(18) && agentProof(state, home.address))
      return base58(home.address);
  };
  async function send() {
    if (!ready() || busy() || receipt() !== undefined) return;
    setBusy(true); setError("");
    try {
      const result = await p.chain.node().reviewed(path, body);
      if (network === p.chain.network() && node === p.chain.url()) setReceipt(result);
    } catch (e) { setPending(unconfirmed(e)); setError(said(e)); }
    finally { setBusy(false); }
  }
  return <section class="form" aria-label="Review request">
    <p class="fine">POST {path} on {network?.name ?? "a node you choose"} ({size(body.length)}). The node checks proofs and signatures.</p>
    <Show when={home}>{h => <p>Expected agent address <Copy text={base58(h().address)} what="agent address" /></p>}</Show>
    <Show when={kind === "treasury_open"}>
      <strong>{p.draft.flexible === "yes" ? "Up to " : "Exactly "}{sol(BigInt(p.draft.unit!) * BigInt(p.draft.share!) * BigInt(p.draft.rows!))} per payment</strong>
      <p>Owner account <code>{p.draft.owner}</code></p>
      <p>The owner and payment rule are permanent. Anyone who proves a cheaper equivalent circuit earns {p.draft.reward} lamports per row saved, up to the remaining bounty.</p>
    </Show>
    <Show when={payments.length}>
      <strong>Release {sol(payments.reduce((n, [, amount]) => n + BigInt(amount), 0n))} on Solana</strong>
      <For each={payments}>{([to, amount]) => <p class="fine">{sol(amount)} to <code>{to}</code></p>}</For>
    </Show>
    <Show when={kind === "treasury_upgrade"}><p class="fine">Next owner <code>{p.draft.owner_pubkey_hex}</code></p></Show>
    <Show when={direct}><p class="note">This request needs a direct node. The public gateway won’t forward it. Set NODE to your node URL to use the download.</p></Show>
    <Show when={p.descriptor}>{d => <p class="fine">Keep the new public descriptor to open this treasury after settlement. <Copy text={d()} what="vault descriptor" /></p>}</Show>
    <details class="chapter"><summary>Request JSON</summary><pre>{body.length > 4096 ? body.slice(0, 4096) + "… (full request in download)" : body}</pre></details>
    <div class="actions">
      <button type="button" onClick={() => download(file, body)}>Download JSON</button>
      <CopyButton text={command} name="Copy curl command" />
      <button type="button" class="text" disabled={busy()} onClick={p.edit}>Edit request</button>
    </div>
    <Show when={!receipt() && (!direct || directNode(p.chain))}>
      <Show when={ready()} fallback={<p class="fine">Check the connection and current balance, then review again to send.</p>}>
        <p class="fine">Destination <code>{node + path}</code></p>
        <div><button type="button" class="primary" disabled={busy() || !!error()} onClick={() => void send()}>{busy() ? "Sending…" : "Send to node"}</button></div>
      </Show>
    </Show>
    <Show when={receipt()}>{r => <p role="status">The node queued this request for batch {r().seq}. {r().promised ? "Operator promise received." : "No operator promise."} <a href={"#/network/batch/" + r().seq}>Check inclusion and settlement</a></p>}</Show>
    <Show when={listed()}>{address => <a href={"#/apps/agent/" + address()}>Open agent to fund it or send a letter</a>}</Show>
    <Show when={error()}><p class="banner" role={pending() ? "status" : "alert"}>{error()}</p></Show>
  </section>;
}

export function ActionForm(p: { chain: Chain; kind: Action; target?: Target; initial?: Draft }) {
  const { kind } = p;
  const defaults = Object.fromEntries(inputs[kind].map(([k, , type]) => [k, type === "json" ? "[]" : k === "fee" && kind === "settle_below" ? "200000" : type === "number" ? "0" : ""]));
  if (kind === "treasury_open") Object.assign(defaults, { unit: "1000000", share: "5", rows: "4", reward: "100" });
  const [draft, setDraft] = createSignal<Draft>({ ...defaults, ...p.initial });
  const [request, setRequest] = createSignal<Request>(), [error, setError] = createSignal("");
  const set = (key: string, value: string) => { setError(""); setDraft(d => ({ ...d, [key]: value })); };
  const waiting = () => !!p.target && p.target.available === undefined;
  function review() {
    if (waiting() || !available(p.chain, kind)) return;
    try {
      setRequest(kind === "agent_create" ? prepareAgent(draft(), p.chain.agentBrainPin()) : prepare(kind, draft(), p.target));
    }
    catch (e) { setError(said(e)); }
  }
  return <Show when={available(p.chain, kind)} fallback={<p class="empty">This action is unavailable on this network.</p>}>
    <div class="form" data-action={kind}>
    <Show when={p.target}>{t => <p class="fine">Account <Copy text={base58(t().address)} what="account" />
      <Show when={t().available}>{a => <> Available {sol(a())}</>}</Show></p>}</Show>
    <Show when={kind === "treasury_upgrade"}><p class="note">The current floor remains in force. The new owner can authorize payments and future upgrades.</p></Show>
    <Show when={kind === "settle_below"}><p class="fine">Enter lists as JSON. Use addresses or four little-endian words for roots. Quote long decimal integers to preserve every digit.</p></Show>
    <div class="form" hidden={!!request()} inert={!!request()}>
      <Show when={kind === "treasury_open"}>
        <label><input type="checkbox" checked={draft().flexible === "yes"} onChange={e => {
          set("flexible", e.currentTarget.checked ? "yes" : "no");
          if (e.currentTarget.checked) set("rows", "1");
        }} /> Allow partial payments up to the cap</label>
      </Show>
      <For each={inputs[kind]}>{f => <Show when={f[0] !== "child" || !p.initial?.child} fallback={<p class="fine">Child {draft().child}</p>}>
        <Edit field={f} draft={draft()} set={set} />
      </Show>}</For>
      <Show when={kind === "across_instances" || kind === "treasury_pay"}>
        <TransferRows cross={kind === "across_instances"} set={v => set(kind === "across_instances" ? "legs" : "payouts", v)} />
      </Show>
      <Show when={error()}><p class="banner" role="alert">{error()}</p></Show>
      <Show when={waiting()}><p role="status">Checking the current balance…</p></Show>
      <div><button type="button" class="primary" disabled={waiting()} onClick={review}>Review request</button></div>
    </div>
    <Show when={request()} keyed>{r => <Review chain={p.chain} request={r} draft={draft()} available={p.target?.available} edit={() => setRequest(undefined)}
      descriptor={kind === "treasury_create" || kind === "treasury_upgrade" ? vaultDescriptor(draft()) : undefined} />}</Show>
  </div></Show>;
}

function Rebalancer(p: { chain: Chain; pin: string }) {
  const [reserve, setReserve] = createSignal("0.001"), [cap, setCap] = createSignal("0.0005");
  const [slots, setSlots] = createSignal("100"), [fee, setFee] = createSignal("5000");
  const [request, setRequest] = createSignal<Request>(), [error, setError] = createSignal("");
  function review() {
    try {
      const beacon = p.chain.agentBeacon(), least = fee().trim(), epoch = slots().trim();
      if (!beacon || p.pin !== p.chain.agentBrainPin()) throw new Error("The network or its beacon changed.");
      const min = units(reserve(), 9), max = units(cap(), 9);
      if (min === undefined || max === undefined) throw new Error("Enter SOL with at most nine decimal places.");
      if (!/^\d+$/.test(least) || !/^\d+$/.test(epoch) || !BigInt(epoch)) throw new Error("Use whole lamports and at least one slot.");
      const terms_hex = encodeBrainTermsHex({ least: BigInt(least), reserve: min, epochCap: max, epochSlots: BigInt(epoch),
        bounty: BigInt(least), room: 8n, words: 8n, lapse: 3600n, delay: 20n, assetCaps: [], beacon });
      const shape = p.chain.agentBrainShape(), number = crypto.getRandomValues(new BigUint64Array(1))[0]!;
      if (!shape) throw new Error("No installed proof shape for this agent.");
      const request = prepareAgent({ terms_hex, mind_hex: encodeMindVkHex(p.pin), number: String(number) }, p.pin);
      setRequest({ ...request, home: { shape, address: brainHome(terms_hex, p.pin, number, shape) } });
      setError("");
    } catch (e) { setError(said(e)); }
  }
  return <Panel title="Threshold rebalancer" note="The first sender supplies a public observation. Anyone can enter a value of 150,000,000 or more and request SOL within the limits below.">
    <p>Each episode reads the first letter’s first three words. Later letters count toward the keeper reward. The account starts empty. Funding is permanent.</p>
    <p class="fine">These public terms cover SOL only. Requests for the two other assets are blocked. Each episode takes up to 8 letters of 8 words each. Payments expire after 3,600 slots.</p>
    <Copy what="installed brain key" text={p.pin} />
    <div class="form">
      <Field name="Reserve" unit="SOL" numeric value={reserve()} set={v => { setRequest(undefined); setReserve(v); }} />
      <Field name="Spending cap per epoch" unit="SOL" numeric value={cap()} set={v => { setRequest(undefined); setCap(v); }} />
      <Field name="Slots per epoch" numeric value={slots()} set={v => { setRequest(undefined); setSlots(v); }} />
      <Field name="Letter fee and wake reward" unit="lamports" numeric value={fee()} set={v => { setRequest(undefined); setFee(v); }} />
      <Show when={error()}><p class="banner" role="alert">{error()}</p></Show>
      <Show when={request()} keyed fallback={<div><button class="primary" type="button" disabled={p.chain.agentBrainPin() !== p.pin} onClick={review}>Review rebalancer</button></div>}>
        {r => <Review chain={p.chain} request={r} draft={{}} available={undefined} edit={() => setRequest(undefined)} />}
      </Show>
    </div>
  </Panel>;
}

const create = { agent: "agent_create", identity: "agile_create", contract: "bounty_create", treasury: "treasury_create", across: "across_instances" } as const;
export function NewApp(p: { chain: Chain; kind: string }) {
  const choices = () => ({ ...create, treasury: p.chain.runs().provenTreasuries ? "treasury_open" as const : create.treasury });
  const action = () => Object.hasOwn(create, p.kind) ? choices()[p.kind as keyof typeof create] : undefined;
  // /status may advance ahead of /state after our own submission.
  // Keep the review on this deployment, including its instance number.
  // Buttons still need the matching live proof snapshot at the click.
  const installed = createMemo<{ network: ReturnType<Chain["network"]>; pin: string } | undefined>(last => {
    if (action() !== "agent_create") return;
    const network = p.chain.network(), pin = p.chain.agentBrainPin();
    if (!network || !p.chain.runs().agents) return;
    if (last?.network === network && (!pin || pin === last.pin)) return last;
    return pin ? { network, pin } : undefined;
  });
  const descriptions = {
    agent_create: "Set up grants, split payments, relays or a recurring payment.",
    agile_create: "Choose an account’s rules and initial verifier.",
    bounty_create: "Reward a cheaper circuit under the same rules.",
    treasury_open: "Set a permanent payment rule and pay finders for cheaper verifiers.",
    treasury_create: "Require owner approval and a permanent spending policy.",
    across_instances: "",
  };
  return <div class={action() === "agent_create" ? "reflex-page" : "narrow"}>
    <nav class="crumbs"><a href="#/apps">Apps</a>
      <Show when={action() && p.kind !== "across"}><a href="#/apps/new">New account</a></Show>
    </nav>
    <h1>{action() ? titles[action()!] : "Create an app account"}</h1>
    <Show when={action()} keyed fallback={<ul class="rows-plain"><For each={Object.entries(choices()).filter(([k, a]) => k !== "across" && available(p.chain, a))}>{([k, a]) =>
      <li><a href={"#/apps/" + k + "/new"}>{titles[a]}</a><p class="fine">{descriptions[a]}</p></li>
    }</For></ul>}>{kind => <>
      <Show when={kind === "agent_create"}><ReflexBuilder chain={p.chain} /></Show>
      <Show when={installed()} keyed>
        {agent => <Rebalancer chain={p.chain} pin={agent.pin} />}
      </Show>
      <Panel title={kind === "agent_create" ? "Encoded agent request" : "Prepare request"} note="Use the public bytes from your program or prover. Never paste a private key.">
        <ActionForm chain={p.chain} kind={kind} />
      </Panel>
    </>}</Show>
  </div>;
}

export function ObjectActions(p: { chain: Chain; kind: string; target: Target }) {
  const forms = (actions: Action[]) => <For each={actions.filter(a => available(p.chain, a))}>{kind =>
    <details class="chapter"><summary>{titles[kind]}</summary>
      <ActionForm chain={p.chain} kind={kind} target={p.target}
        initial={kind === "treasury_upgrade" && p.target.descriptor ? { next_floor_hex: p.target.descriptor.slice(2, 102), owner_pubkey_hex: p.target.descriptor.slice(202) } : {}} />
    </details>
  }</For>;
  return <Switch>
    <Match when={p.kind === "contract"}>{forms(["bounty_pay"])}</Match>
    <Match when={p.kind === "treasury"}>{forms(["treasury_pay", "treasury_upgrade"])}</Match>
  </Switch>;
}
