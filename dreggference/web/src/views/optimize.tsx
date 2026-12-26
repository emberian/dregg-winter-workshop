// SPDX-License-Identifier: AGPL-3.0-or-later
// Read the selected account's actual terms. The node judges the circuit before the wallet can offer it.
import { For, Match, Show, Switch, createMemo, createResource, createSignal } from "solid-js";
import type { Contract, Evolving, Judged } from "../../wallet-ext/src/node";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, count, said, short, size, sol } from "../format";
import { lens } from "../lens";
import type { Session } from "../session";
import { AgentIntentHook, Badge, ByteFlipperVerifier, Copy, Facts, Field, Go, Outcome, Panel, TheoremChip, doing } from "../ui";

type Page = { chain: Chain; session: Session };
type Circuit = { circuit: string; cost: string };
type Offer = Circuit & { name: string; certificate: string; local?: File };

const FILES = "contracts/";
const ASKS: Record<string, string> = {
  "Wires from the counts": "Leaves nothing for the owner to guess: every private wire follows from the two counts",
  "Within old new": "Makes every payment that the circuit in force makes",
  "Within new old": "Makes no other payment",
  "cost new < cost old": "Has fewer constraint rows",
  "steps new ≤ steps old": "Evaluates no more gates",
  "reads new ≤ reads old": "Reads no more private wires",
};

function gates(code: string): string[] {
  const b = unhex(code), v = new DataView(b.buffer, b.byteOffset, b.length), out: string[] = [];
  const wire = (at: number) => { const n = v.getBigUint64(at + 1, true); return ["before", "after", "w" + n, count(n)][b[at]!]!; };
  for (let at = 8; at < b.length; at += 28) out.push(`${wire(at + 1)} ${b[at] === 1 ? "×" : "+"} ${wire(at + 10)} = ${wire(at + 19)}`);
  return out;
}

// Both site and user-selected offers are in the format of `bounty offers`. Only explicit checks send the circuit and certificate.
function readOffers(bundle: unknown, local?: readonly File[]): Offer[] {
  const list = (bundle as { offers?: unknown })?.offers;
  if (!Array.isArray(list) || !list.length) throw new Error("No circuits found in offers.json.");
  return list.map(o => {
    if (typeof o?.name !== "string" || typeof o.circuit !== "string" || !/^[0-9a-f]+$/.test(o.circuit)
      || o.circuit.length < 16 || (o.circuit.length - 16) % 56 !== 0
      || typeof o.certificate !== "string" || !/^[\w.-]+\.zolean$/.test(o.certificate))
      throw new Error("Invalid circuit or certificate name in offers.json.");
    // Derive cost from CircuitDesc::code as ratchet_floor::Measure does, even for a file with a stale cost.
    const b = unhex(o.circuit);
    let cost = 0n;
    for (let i = 8; i < b.length; i += 28) cost += b[i] === 1 ? 1n : 2n;
    cost *= new DataView(b.buffer, b.byteOffset).getBigUint64(0, true);
    const file = local?.find(f => f.name === o.certificate);
    if (local && !file) throw new Error(`Select ${o.certificate} along with offers.json and the other certificates.`);
    return { name: o.name, circuit: o.circuit, certificate: o.certificate, cost: String(cost), ...(file && { local: file }) };
  });
}
const prizeOf = (c: Contract, saved: bigint) => {
  const value = saved * BigInt(c.reward);
  return value <= 0n ? 0n : value < BigInt(c.bounty) ? value : BigInt(c.bounty);
};

const files = new Map<string, Promise<string>>();
const certificate = (name: string): Promise<string> => {
  const had =
    files.get(name) ??
    fetch(FILES + name).then(async r => {
      if (!r.ok || r.headers.get("content-type")?.includes("html")) throw new Error("The certificate did not load.");
      return hex(new Uint8Array(await r.arrayBuffer()));
    });
  files.set(name, had);
  had.catch(() => files.delete(name));
  return had;
};

function Answer(p: { v: Judged & { ms: number; bytes: number }; taken: string; not: string; asks: Record<string, string>; who: string }) {
  return (
    <div>
      <p class="where">{p.v.taken ? p.taken : p.not}</p>
      <table class="stacks">
        <thead>
          <tr>
            <th scope="col">{p.who}</th>
            <th scope="col">Lean</th>
            <th scope="col">Result</th>
          </tr>
        </thead>
        <tbody>
          <For each={p.v.asked}>
            {o => (
              <tr data-bad={o.holds === false ? "" : undefined}>
                <td data-name="Rule">{p.asks[o.name] ?? o.name}</td>
                <td class="mono" data-name="Lean">{o.name}</td>
                <td data-name="Result">{o.holds === null ? (p.v.taken ? o.shown : "Not proved") : (o.holds ? "Yes: " : "No: ") + o.shown}</td>
              </tr>
            )}
          </For>
        </tbody>
      </table>
      <Show when={!p.v.taken && p.v.asked.every(o => o.holds !== false)}>
        <p class="fine">{p.v.why?.includes("goal_expr_hash") ? "The certificate that comes with it is a proof of something else." : p.v.why}</p>
      </Show>
      <p class="fine">
        {p.v.bytes ? `Checked ${size(p.v.bytes)} of certificate in ` : "Answered in "}
        {(p.v.ms / 1000).toFixed(2)} s.
      </p>
    </div>
  );
}

function OfferRow(p: { chain: Chain; session: Session; contract: Contract; offer: Offer }) {
  const { chain, session } = p, [verdict, setVerdict] = createSignal<Judged & { of: string; ms: number; bytes: number }>();
  const saved = () => BigInt(p.contract.cost) - BigInt(p.offer.cost);
  const prize = () => prizeOf(p.contract, saved());
  const bytes = async () => p.offer.local ? hex(new Uint8Array(await p.offer.local.arrayBuffer())) : certificate(p.offer.certificate);
  const said_ = () => { const v = verdict(); return v?.of === p.contract.address + p.contract.circuit ? v : undefined; };
  const check = doing(async () => {
    setVerdict(undefined);
    const cert = await bytes(), of = p.contract.address + p.contract.circuit, from = performance.now();
    const v = await chain.node().judge(p.contract.address, p.offer.circuit, cert);
    setVerdict({ ...v, of, ms: performance.now() - from, bytes: cert.length / 2 });
  });
  const claim = doing(async () => {
    const cert = await bytes(), won = prize();
    if (!said_()?.taken || !won) throw new Error("The contract changed. Check the offer again.");
    if (!session.me()) await session.start("new");
    if (chain.network()!.oneTime && !session.view()?.account) await session.act(l => l.open());
    await session.act(l => l.improve(p.contract.address, { circuit: p.offer.circuit, cost: BigInt(p.offer.cost), certificate: cert }));
    return `Circuit installed. You received ${sol(won)}.`;
  });
  return (
    <li class="step">
      <h3>{p.offer.name}</h3>
      <Show when={lens() === "wire" && /^[A-Za-z0-9_][A-Za-z0-9_.-]*$/.test(p.offer.name) && /^[0-9a-f]+$/.test(p.contract.address)}>
        <p class="fine">To install this offer, put its offers.json and certificates in contracts/ and use your network manifest and account key.</p>
        <pre>{`solana-squared bounty improve --network net/network.toml --contract ${p.contract.address} --key me.seed --offers contracts --name ${p.offer.name}`}</pre>
      </Show>
      <p class="note">{count(BigInt(p.offer.cost))} constraint rows. {saved() > 0n
        ? `${count(saved())} fewer than the current circuit. Up to ${sol(prize())} if accepted.`
        : "This does not reduce the cost."}</p>
      <div class="actions">
        <Go of={check} name="Check certificate" busy="Checking…" quiet />
        <Show when={said_()?.taken && prize() > 0n}>
          <Go of={claim} name={`Install for ${sol(prize())}`} busy="Sending…" />
        </Show>
      </div>
      <Show when={!said_()?.taken || !prize()}><Outcome of={claim} /></Show>
      <Show when={said_()}>
        {v => <Answer v={v()} taken="The node accepts this improvement." not="The node refused this offer." asks={ASKS} who="The circuit has to" />}
      </Show>
    </li>
  );
}

type Program = { name: string; bytes: string; steps: string; rounds: number; certificate: string };
type Way = { from: string; to: string; by: string; certificate: string };
type Programs = { statements: string; verifiers: Program[]; backdoors: Program[]; moves: Way[]; improvements: Way[] };
const programs = async (): Promise<Programs> => {
  const r = await fetch(FILES + "verifiers.json");
  if (!r.ok || !r.headers.get("content-type")?.includes("json")) throw new Error("The site could not load verifier offers.");
  return (await r.json()) as Programs;
};

const VERIFIERS: Record<string, [title: string, layout: string, how: string]> = {
  chain: ["Chain of hashes", "One hash inside another", "Opens the whole state and checks each balance and the key by itself."],
  tree: ["Merkle tree", "A tree, with the key beside the two balances", "The state is written another way, in a tree. The checks are the same."],
  rounds: ["Two-round protocol", "The same tree", "Two random challenges check both balances with one equation."],
};
const DOORS: Record<string, [title: string, what: string]> = {
  "never-exits": ["Locks the money in", "Rejects every step, including a withdrawal."],
  inflates: ["Makes money from nothing", "Checks the key and hashes, omitting balance conservation."],
  "skips-key-guard": ["Accepts an old signature", "Omits replay binding on owner signature."],
  "smuggles-assumption": ["Trusts somebody else", "Imports an unpermitted external oracle assumption."],
};
const OWES: Record<string, string> = {
  "Within labels permitted": "Trusts nothing that the account does not permit",
  "Cage: Floor at an asset": "Creates and destroys no money",
  "Cage: Floor at a guard": "Lets money out only for the owner's signature on that payment",
  FireExit: "Always lets the owner take everything out",
  "Room for every run": "Computes with no number that is too large for the machine",
  "steps new < steps old": "Takes fewer steps",
  "rounds = 0": "Takes a proof of one message, as the one in force does",
  "Follows old new": "Takes every step that the one in force takes, by a public proof translator",
  "Follows new old": "Takes no other step",
};

function VerifierRow(p: { chain: Chain; session: Session; cell: Evolving | undefined; of: Program; all: Programs; door?: boolean }) {
  const { chain, session } = p, [verdict, setVerdict] = createSignal<Judged & { of: string; ms: number; bytes: number }>();
  const now = () => (p.cell?.address ?? "") + (p.cell?.by.digest ?? ""), said_ = () => { const v = verdict(); return v?.of === now() ? v : undefined; };
  const inForce = () => p.cell?.by.bytes === p.of.bytes;
  const way = () => p.all.improvements.find(m => m.from === p.cell?.by.name && m.to === p.of.name);
  const prize = () => {
    const c = p.cell;
    if (!c?.state || !way()) return 0n;
    const saved = BigInt(c.by.steps) - BigInt(p.of.steps), whole = saved > 0n ? saved * BigInt(c.reward) : 0n;
    return whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
  };
  const check = doing(async () => {
    const cert = await certificate(p.of.certificate), of = now(), from = performance.now();
    const w = way(), same = w && (await certificate(w.certificate));
    const v = await chain.node().judgeVerifier(p.cell?.address, p.of.bytes, cert, w && same ? { programs: w.by, same } : undefined);
    setVerdict({ ...v, of, ms: performance.now() - from, bytes: (cert.length + (same?.length ?? 0)) / 2 });
  });
  const put = doing(async () => {
    const w = way(), c = p.cell;
    if (!w || !c) throw new Error("No direct improvement path from the active verifier.");
    const [cert, same] = await Promise.all([certificate(p.of.certificate), certificate(w.certificate)]), won = prize();
    if (!session.me()) await session.start("new");
    if (!session.view()?.account) await session.act(l => l.open());
    await session.act(l => l.evolve(c.address, { bytes: p.of.bytes, steps: BigInt(p.of.steps), programs: w.by, certificate: cert, same }));
    return `In force. ${sol(won)} paid to your account.`;
  });
  const [title, layout, how] = p.door
    ? [DOORS[p.of.name]?.[0] ?? p.of.name, "", DOORS[p.of.name]?.[1] ?? ""]
    : (VERIFIERS[p.of.name] ?? [p.of.name, "", ""]);
  return (
    <li class="step">
      <h3>{title}</h3>
      <p class="note">{how}</p>
      <Show when={!p.door}>
        <p class="quote">
          {layout}. At most {count(BigInt(p.of.steps))} steps{p.of.rounds ? `, ${p.of.rounds} rounds` : ""}.
        </p>
      </Show>
      <div class="actions">
        <Show when={!inForce()} fallback={<Badge kind="ok">In force</Badge>}>
          <Go of={check} name="Check verifier" busy="Checking…" quiet />
        </Show>
        <Show when={!p.door && said_()?.taken && p.cell && prize() > 0n}>
          <Go of={put} name={`Install for ${sol(prize())}`} busy="Sending…" />
        </Show>
      </div>
      <Show when={said_()}>
        {v => <Answer v={v()} taken="The account would take it." not="The account refuses it." asks={OWES} who="The verifier has to show that it" />}
      </Show>
    </li>
  );
}

function Offers(p: Page & { contract: Contract }) {
  const [choices, setChoices] = createSignal<Offer[]>([]);
  let selected: File[] = [];
  const load = doing(async () => {
    setChoices([]);
    const local = selected;
    if (local.length) {
      const file = local.find(f => f.name === "offers.json");
      if (!file) throw new Error("Select offers.json and the certificates it lists.");
      let bundle: unknown;
      try { bundle = JSON.parse(await file.text()); }
      catch { throw new Error("Could not read offers.json. Select a valid JSON file."); }
      setChoices(readOffers(bundle, local));
    } else {
      const r = await fetch(FILES + "offers.json", { signal: AbortSignal.timeout(15_000) });
      if (!r.ok || !r.headers.get("content-type")?.includes("json")) throw new Error(`Could not load contracts/offers.json (HTTP ${r.status}). Try again or open your own files.`);
      setChoices(readOffers(await r.json()));
    }
  });
  return <Panel title="Offer a cheaper circuit">
    <div class="form">
      <p class="note">Load offers from this site or select <code>offers.json</code> and its <code>.zolean</code> certificates together.</p>
      <div class="actions">
        <button type="button" disabled={load.state().is === "busy"} onClick={() => { selected = []; void load.start(); }}>
          {load.state().is === "busy" ? "Loading…" : "Load site offers"}</button>
        <label class="button primary file">Open files<input type="file" multiple accept=".json,.zolean" disabled={load.state().is === "busy"}
          onChange={e => { selected = Array.from(e.currentTarget.files ?? []); e.currentTarget.value = ""; if (selected.length) void load.start(); }} /></label>
      </div>
      <Outcome of={load} />
      <p class="fine">Checking sends the circuit and its certificate to the node without installing it. Anyone who sees a certificate can submit it first. <a href="#/docs/replaceable-verifiers/paid-improvement">How offers work</a></p>
      <ul class="rows-plain"><For each={choices()}>{offer => <OfferRow {...p} offer={offer} />}</For></ul>
    </div>
  </Panel>;
}

function ContractView(p: Page & { contract: Contract }) {
  const c = () => p.contract, [input, setInput] = createSignal("");
  const cost = () => BigInt(c().cost);
  const saved = () => /^\d{1,40}$/.test(input().trim()) ? BigInt(input()) : undefined;
  return <>
    <div class="columns">
      <Panel title="Contract" side={<Copy text={base58(c().address)} what="the contract address" />}>
        <Facts of={[
          ["Bounty left", <strong>{sol(c().bounty)}</strong>],
          ["Per row saved", sol(c().reward)],
          ["Constraint rows", count(cost())],
          ["Principal", sol(c().principal)],
          ["Paid out", sol(c().released)],
          ["Payment limit", sol(BigInt(c().unit) * BigInt(c().count))],
          ["Owner", <Copy text={base58(c().owner)} what="the owner’s key" />],
        ]} />
        <details class="settings">
          <summary>Current circuit</summary>
          <p class="fine">{count(BigInt(c().steps))} gates read {count(BigInt(c().reads))} private wires. The circuit repeats these operations {count(BigInt(c().rows))} times.</p>
          <pre>{gates(c().circuit).join("\n")}</pre>
        </details>
        <p class="fine"><a href={"#/ledger/account/" + base58(c().address)}>View in Explorer</a></p>
      </Panel>
      <div class="stack">
        <Offers {...p} />
        <Panel title="Estimate a reward" note="The bounty caps the reward. Only an accepted improvement pays.">
          <Field name="Constraint rows saved" value={input()} set={setInput} numeric placeholder={"1 to " + count(cost())} />
          <Show when={input().trim()}><p role="status" class="quote">
            {(saved() ?? 0n) > 0n && saved()! <= cost() ? `Estimated reward of ${sol(prizeOf(c(), saved()!))}` : `Enter a whole number from 1 to ${count(cost())}.`}
          </p></Show>
        </Panel>
      </div>
    </div>
    <Show when={lens() === "verify"}>
      <Panel title="What the certificate proves" note="Every payment stays possible, no new payment is allowed, and the new circuit uses fewer constraint rows without more gates or private wires.">
        <div class="theorem-chips"><TheoremChip name="Ratchets" path="panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean" />
          <TheoremChip name="keeps_floor" path="panzk/lean/PanZk/ZkLean/ParetoBountyAccount.lean" /></div>
        <details class="settings"><summary>Inspect sample certificate bytes</summary>
          <p class="fine">This example compares bytes locally. Use Check certificate above to ask the node about a real offer.</p>
          <ByteFlipperVerifier initialKind="zolean_ratchet" compact /></details>
      </Panel>
    </Show>
    <Show when={lens() === "wire"}>
      <p class="fine">Set <code>NODE</code> to <Copy text={p.chain.url()} what="the node URL" /> and supply the address, circuit and certificate as hex strings in <code>offer.json</code>.</p>
      <AgentIntentHook intent="solana2.bounty.check"
        schema={{ type: "object", required: ["address", "circuit", "certificate"], properties: { address: { const: c().address }, circuit: { type: "string" }, certificate: { type: "string" } } }}
        cli={`curl -H 'content-type: application/json' --data-binary @offer.json "$NODE/improve/check"`}
        sdk={`await chain.node().judge("${c().address}", circuit, certificate);`} />
    </Show>
  </>;
}

function Verifiers(p: Page & { cell: Evolving }) {
  const [progs, { refetch }] = createResource(programs);
  return <div class="stack">
    <Panel title="Replaceable verifier" side={<Copy text={base58(p.cell.address)} what="the account address" />}>
      <Facts of={[["Bounty left", sol(p.cell.bounty)], ["Per step saved", sol(p.cell.reward)],
        ["Current verifier", p.cell.by.name ?? <Copy text={p.cell.by.digest} what="the verifier digest" />],
        ["Steps", count(BigInt(p.cell.by.steps))], ["State", p.cell.store]]} />
      <p class="fine"><a href={"#/ledger/account/" + base58(p.cell.address)}>View in Explorer</a></p>
    </Panel>
    <Show when={!progs.error && progs()} fallback={progs.error
      ? <p role="alert" class="banner">{said(progs.error)} <button type="button" onClick={() => void refetch()}>Retry</button></p>
      : <p role="status" class="empty">Loading verifier offers…</p>}>
      {o => <div class="columns">
        <Panel title="Compare verifiers"><ul class="rows-plain"><For each={o().verifiers}>{x => <VerifierRow {...p} of={x} all={o()} />}</For></ul></Panel>
        <Panel title="Check rejected cases"><ul class="rows-plain"><For each={o().backdoors}>{x => <VerifierRow {...p} of={x} all={o()} door />}</For></ul></Panel>
      </div>}
    </Show>
  </div>;
}

export function Optimize(p: Page & { at: string }) {
  const contracts = () => p.chain.state()?.contracts ?? [], cells = () => p.chain.state()?.cells ?? [];
  const accounts = createMemo(() => [...contracts(), ...cells()]);
  // Keep the selected address across batches even after a successful claim changes the highest bounty.
  const selected = createMemo<string | undefined>(was => p.at || accounts().find(c => c.address === was)?.address ||
    accounts().reduce<Contract | Evolving | undefined>((best, c) => best && BigInt(best.bounty) >= BigInt(c.bounty) ? best : c, undefined)?.address);
  const contract = () => contracts().find(c => c.address === selected());
  const cell = () => cells().find(c => c.address === selected());
  return <div class="stack">
    <div class="lens-head">
      <h1>Bounties</h1>
      <Show when={accounts().length > 1}>
        <label class="field"><span>Account</span><select onChange={e => { location.hash = "#/optimize/" + e.currentTarget.value; }}>
          <For each={accounts()}>{c => <option value={c.address} selected={c.address === selected()}>{short(base58(c.address))} ({sol(c.bounty)})</option>}</For>
        </select></label>
      </Show>
    </div>
    <Switch>
      <Match when={!p.chain.state()}>
        <p class="empty" role="status">{p.chain.link().is === "down" ? "Could not load bounties." : "Looking up bounties…"} <a href="#/node">Check node</a></p>
      </Match>
      <Match when={!accounts().length}><p class="empty" role="status">This network has no bounty accounts.</p></Match>
      <Match when={!cell() && !contract()}><p class="empty" role="status">No bounty account at this address. <a href="#/optimize">View bounties</a></p></Match>
      <Match when={selected()} keyed>{_address => <>
        <Show when={contract()}>{c => <>
          <p class="lead">Earn SOL by proving that a cheaper circuit makes exactly the same payments.</p>
          <ContractView contract={c()} chain={p.chain} session={p.session} />
        </>}</Show>
        <Show when={cell()}>{c => <Verifiers cell={c()} chain={p.chain} session={p.session} />}</Show>
      </>}</Match>
    </Switch>
  </div>;
}
