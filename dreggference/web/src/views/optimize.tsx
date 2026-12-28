// SPDX-License-Identifier: AGPL-3.0-or-later
import { BoundContract } from "./treasury";
import { Bounty } from "./bounty";
import { checkFunding, type Floor, type Funding as FloorFunding } from "../../wallet-ext/src/praod";
import type { ProvenContract } from "../../wallet-ext/src/node";
// Read the selected account's actual terms. The node judges the circuit before the wallet can offer it.
import { For, Match, Show, Switch, createMemo, createResource, createSignal } from "solid-js";
import type { Contract, Evolving, Judged } from "../../wallet-ext/src/node";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, count, said, size, sol, units } from "../format";
import type { Session } from "../session";
import { AgentIntentHook, Badge, Copy, bad, Facts, Field, Go, Lenses, Outcome, Panel, TheoremChip, doing, good } from "../ui";
import type { KernelContract } from "../objects";
import { activeKernel, buildSubmission, limbExample, measure, rewardPool } from "../lib/praod";
import { Locked } from "./passkey";

type Page = { chain: Chain; session: Session; floor?: string | null | undefined };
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
    const address = p.contract.address, cert = await bytes();
    if (!said_()?.taken || !prize()) throw new Error("The contract changed. Check the offer again.");
    if (!session.me()) await session.start("new");
    if (!session.view()?.account) await session.act(l => l.open());
    if (p.contract.address !== address || !said_()?.taken || !prize()) throw new Error("The contract changed. Check the offer again.");
    const entry = await session.actEntry(l => l.improve(address, { circuit: p.offer.circuit, cost: BigInt(p.offer.cost), certificate: cert }), true);
    return entry.moved ? `Circuit installed. You received ${sol(entry.moved)}.` : "Circuit installed.";
  });
  return (
    <li class="step">
      <h3>{p.offer.name}</h3>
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
      <Show when={/^[A-Za-z0-9_][A-Za-z0-9_.-]*$/.test(p.offer.name) && /^[0-9a-f]+$/.test(p.contract.address)}>
        <details class="settings"><summary>Install this offer from a terminal</summary>
          <p class="fine">To install this offer, put its offers.json and certificates in contracts/ and use your network manifest and account key.</p>
          <pre>{`solana-squared bounty improve --network net/network.toml --contract ${p.contract.address} --key me.seed --offers contracts --name ${p.offer.name}`}</pre>
        </details>
      </Show>
    </li>
  );
}

type Program = { name: string; bytes: string; steps: string; rounds: number; certificate: string };
type Way = { from: string; to: string; by: string; certificate: string };
type Programs = { statements: string; finder: string; verifiers: Program[]; backdoors: Program[]; moves: Way[]; improvements: Way[] };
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
    const v = await chain.node().judgeVerifier(p.cell?.address, p.of.bytes, cert, w && same ? { programs: w.by, finder: p.all.finder, same } : undefined);
    setVerdict({ ...v, of, ms: performance.now() - from, bytes: (cert.length + (same?.length ?? 0)) / 2 });
  });
  const put = doing(async () => {
    const w = way(), c = p.cell;
    if (!w || !c) throw new Error("No direct improvement path from the active verifier.");
    const [cert, same] = await Promise.all([certificate(p.of.certificate), certificate(w.certificate)]);
    if (!session.me()) await session.start("new");
    if (!session.view()?.account) await session.act(l => l.open());
    if (p.cell?.address !== c.address || !said_()?.taken || !prize()) throw new Error("The verifier changed. Check the offer again.");
    const paid = prize();
    await session.actEntry(l => l.evolve(c.address, { bytes: p.of.bytes, steps: BigInt(p.of.steps), programs: w.by, certificate: cert, finder: p.all.finder, same }), true);
    return `Verifier installed. Its finder receives ${sol(paid)} on Solana.`;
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
          <Go of={put} name={`Install and pay its finder ${sol(prize())}`} busy="Sending…" />
        </Show>
      </div>
      <Show when={!said_()?.taken || !prize()}><Outcome of={put} /></Show>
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

// Ledger.fund charges this fee.
const FUND_FEE = 5_000n;
const MAX_AMOUNT = (1n << 63n) - 1n;
type Funding = { principal: bigint; bounty: bigint; key: string };

function Fund(p: Page & { contract: Contract }) {
  const [principal, setPrincipal] = createSignal("0"), [bounty, setBounty] = createSignal("0");
  const [review, setReview] = createSignal<Funding>(), [batch, setBatch] = createSignal<string>();
  const [checking, setChecking] = createSignal(false);
  const c = () => p.contract;
  const room = () => {
    const n = BigInt(c().cost) * BigInt(c().reward) - BigInt(c().bounty);
    return n > 0n ? n : 0n;
  };
  const amounts = createMemo((): Funding | string => {
    const paid = units(principal(), 9), prize = units(bounty(), 9);
    if (paid === undefined || prize === undefined) return "Use up to nine decimal places. Enter 0 for either part you want to skip.";
    if (paid + prize === 0n) return "Enter a principal amount or a bounty above zero.";
    if (paid + prize + FUND_FEE > MAX_AMOUNT) return "The combined amount is too large.";
    if (prize > room()) return `You can add at most ${sol(room())} to this bounty.`;
    const key = JSON.stringify([p.chain.url(), p.chain.network()?.vault, p.session.me()?.address,
      c().address, c().owner, c().circuit, c().principal, c().bounty, c().released, c().reward]);
    return { principal: paid, bounty: prize, key };
  });
  const changed = () => {
    const a = amounts(), r = review();
    return typeof a === "string" || !r || r.key !== a.key || r.principal !== a.principal || r.bounty !== a.bounty;
  };
  const canPay = () => p.session.me() && !p.session.elsewhere() && good(p.session.view()?.account);
  const go = doing(async () => {
    const r = review();
    if (!r || changed()) throw new Error("The contract or wallet changed. Review the amounts again.");
    if (!canPay()) throw new Error("Open an account on this network first.");
    const address = c().address;
    const entry = await p.session.actEntry(l => l.fund(address, r.principal, r.bounty), true);
    setBatch(entry.seq);
    setPrincipal("0");
    setBounty("0");
    setReview(undefined);
    setChecking(false);
    return `Sent ${sol(r.principal + r.bounty)} to the contract.`;
  });
  const clear = () => { setReview(undefined); setBatch(undefined); go.clear(); };
  const check = () => {
    clear();
    setChecking(true);
    const a = amounts();
    if (typeof a !== "string") setReview(a);
  };
  return <Panel title="Fund the contract" note="The owner can pay out the principal under the circuit’s rules. Only an improvement can earn the bounty.">
    <div class="form">
      <Show when={review()} fallback={<>
        <div class="pair">
          <Field name="Principal" unit="SOL" numeric value={principal()} set={v => { clear(); setPrincipal(v); }} />
          <Field name="Bounty" unit="SOL" numeric value={bounty()} set={v => { clear(); setBounty(v); }} />
        </div>
        <p class="fine">You can add up to {sol(room())} to the bounty. The node checks that the circuit can pay out all the principal.</p>
        <Show when={checking() && typeof amounts() === "string"}>
          <p role="alert" class="outcome" data-is="failed">{String(amounts())}</p>
        </Show>
        <div class="actions"><button type="button" onClick={check}>Review funding</button></div>
      </>}>{r => <>
        <Facts of={[
          ["Contract", <Copy text={base58(c().address)} what="the contract address" />],
          ["Owner", <Copy text={base58(c().owner)} what="the owner’s address" />],
          ["Principal", sol(r().principal)],
          ["Bounty", sol(r().bounty)],
          ["Funding fee", sol(FUND_FEE)],
          ["Debit with fee", <strong>{sol(r().principal + r().bounty + FUND_FEE)}</strong>],
        ]} />
        <Show when={r().bounty > 0n}><p class="before">Nobody can reclaim the bounty. If nobody improves the circuit, the funds stay here.</p></Show>
        <p class="fine">Funds in contracts cannot be withdrawn from a frozen vault. <a href="#/docs/replaceable-verifiers/paid-improvement">Funding rules</a></p>
        <Show when={go.state().is !== "busy" && changed()}><p role="alert" class="outcome" data-is="failed">The contract or wallet changed. Review the amounts again.</p></Show>
        <div class="actions">
          <button type="button" disabled={go.state().is === "busy"} onClick={clear}>Edit amounts</button>
          <Show when={canPay()} fallback={<a href="#/you">Open an account to fund this contract</a>}>
            <button type="button" class="primary" disabled={changed() || go.state().is === "busy" || p.chain.link().is === "down" || !!p.chain.status()?.vault?.frozen}
              onClick={() => void go.start()}>{go.state().is === "busy" ? "Sending…" : `Fund with ${sol(r().principal + r().bounty)}`}</button>
          </Show>
        </div>
      </>}</Show>
      <Outcome of={go} />
      <Show when={batch()}>{seq => <a href={"#/network/batch/" + seq()}>View batch {seq()}</a>}</Show>
    </div>
    <details class="more"><summary>Fund from a terminal</summary>
      <p class="fine">Use your network manifest and payer key. The command takes lamports.</p>
      <pre>{(() => {
        const f = amounts();
        return typeof f === "string" ? f : `solana-squared bounty fund --network net/network.toml --contract ${c().address} --key payer.seed --principal ${f.principal} --bounty ${f.bounty}`;
      })()}</pre>
    </details>
  </Panel>;
}

function ContractView(p: Page & { contract: Contract }) {
  const c = () => p.contract, [input, setInput] = createSignal("");
  const cost = () => BigInt(c().cost);
  const saved = () => /^\d{1,40}$/.test(input().trim()) ? BigInt(input()) : undefined;
  return <>
    <Panel title="PrAOD · Proof-Authenticated Optimizing DAO" side={<Badge kind="local">Circuit bounty</Badge>}>
      <Lenses verify={<KernelMath />} wire={<>
        <Facts of={[["Address", <Copy text={c().address} what="contract address" />],
          ["Check", "POST /improve/check · address, circuit, certificate"],
          ["Certificate", "Ratchets · no finder field"]]} />
        <p class="fine">Use a <a href="#/apps/kernel">Word64 kernel bounty</a> for sealed finder offers.</p>
      </>}>
        <div class="columns">
          <Facts of={[
            ["Fixed payment limit", sol(BigInt(c().unit) * BigInt(c().count))],
            ["floorDigest · ledger pin", p.floor ? <Copy text={p.floor} what="verified floor commitment" /> : "Unconfirmed"],
            ["Active cost", count(cost()) + " rows"],
          ]} />
          <Facts of={[
            ["Pool remaining", sol(c().bounty)], ["Per row saved", sol(c().reward)],
            ["Witness", "Direct from payment counts · required"],
          ]} />
        </div>
        <p class="fine">This account accepts ordinary .zolean offers. A <a href="#/apps/kernel">kernel bounty</a> supports sealed finder claims.</p>
      </Lenses>
    </Panel>
    <div class="columns">
      <div class="stack">
        <Offers {...p} />
        <Panel title="Estimate a reward" note="The bounty caps the reward. Only an accepted improvement pays.">
          <Field name="Constraint rows saved" value={input()} set={setInput} numeric placeholder={"1 to " + count(cost())} />
          <Show when={input().trim()}><p role="status" class="quote">
            {(saved() ?? 0n) > 0n && saved()! <= cost() ? `Estimated reward of ${sol(prizeOf(c(), saved()!))}` : `Enter a whole number from 1 to ${count(cost())}.`}
          </p></Show>
        </Panel>
      </div>
      <Fund {...p} />
    </div>
    <details class="chapter">
      <summary>Current circuit and payment limit</summary>
      <div class="text">
        <p>Each payment can release up to {sol(BigInt(c().unit) * BigInt(c().count))}. The circuit has {count(BigInt(c().steps))} gates and reads {count(BigInt(c().reads))} private wires. It repeats these operations {count(BigInt(c().rows))} times.</p>
        <pre>{gates(c().circuit).join("\n")}</pre>
      </div>
    </details>
    <details class="chapter">
      <summary>What an improvement certificate proves</summary>
      <div class="text">
        <p>The new circuit accepts the same inputs and outputs. It costs fewer rows and uses no more steps or reads. The prize leaves the principal intact.</p>
        <div class="theorem-chips">
          <TheoremChip name="ratchets_iff" path="panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean" />
          <TheoremChip name="keeps_floor" path="panzk/lean/PanZk/ZkLean/ParetoBountyAccount.lean" />
          <TheoremChip name="surplus_stays" path="panzk/lean/PanZk/ZkLean/ParetoBountyAccount.lean" />
        </div>
      </div>
    </details>
    <details class="chapter">
      <summary>Check an offer from a terminal or program</summary>
      <p class="fine">Set <code>NODE</code> to <Copy text={p.chain.url()} what="the node URL" /> and supply the address, circuit and certificate as hex strings in <code>offer.json</code>.</p>
      <AgentIntentHook intent="solana2.bounty.check"
        schema={{ type: "object", required: ["address", "circuit", "certificate"], properties: { address: { const: c().address }, circuit: { type: "string" }, certificate: { type: "string" } } }}
        cli={`curl -H 'content-type: application/json' --data-binary @offer.json "$NODE/improve/check"`}
        sdk={`await chain.node().judge("${c().address}", circuit, certificate);`} />
    </details>
  </>;
}

function Verifiers(p: Page & { cell: Evolving }) {
  const [progs, { refetch }] = createResource(programs);
  return <>
    <Panel title="Verifier upgrades">
      <Lenses verify={<Deferral />} wire={<Facts of={[
        ["Address", <Copy text={p.cell.address} what="verifier account" />],
        ["Check", "POST /verifier/check"],
      ]} />}>
        <Facts of={[
          ["Verifier", <Copy text={p.cell.by.digest} what="active verifier digest" />],
          ["State", p.cell.store], ["Pool remaining", sol(p.cell.bounty)],
        ]} />
        <Deferral />
      </Lenses>
    </Panel>
    <Show when={!p.cell.state}>
      <p class="note">This account has a committed state. The browser can check offers but needs an open state to install one. <a href="#/docs/replaceable-verifiers/who-may-replace-a-verifier">How to improve a committed account</a></p>
    </Show>
    <Show when={!progs.error && progs()} fallback={progs.error
      ? <p role="alert" class="banner">{said(progs.error)} <button type="button" onClick={() => void refetch()}>Retry</button></p>
      : <p role="status" class="empty">Loading verifier offers…</p>}>
      {o => <div class="columns">
        <Panel title="Compare verifiers"><ul class="rows-plain"><For each={o().verifiers}>{x => <VerifierRow {...p} of={x} all={o()} />}</For></ul></Panel>
        <Panel title="Check rejected cases"><ul class="rows-plain"><For each={o().backdoors}>{x => <VerifierRow {...p} of={x} all={o()} door />}</For></ul></Panel>
      </div>}
    </Show>
    <details class="chapter">
      <summary>What a replacement must preserve</summary>
      <div class="text">
        <p>Every replacement must preserve the account’s rules for assets and withdrawals and use only permitted assumptions. An improvement also publishes programs to translate proofs both ways.</p>
        <div class="theorem-chips">
          <TheoremChip name="run_admits" path="panzk/lean/PanZk/ZkLean/AgileVerifierChain.lean" />
          <TheoremChip name="paretoEquiv_eliminates_ransom" path="panzk/lean/PanZk/ZkLean/AgileVerifierChain.lean" />
        </div>
        <p><a href="#/docs/replaceable-verifiers">Verifier requirements</a></p>
      </div>
    </details>
    <details class="chapter">
      <summary>Check a verifier from a terminal or program</summary>
      <p class="fine">Set <code>NODE</code> to <Copy text={p.chain.url()} what="the node URL" />. Put this identity’s address, the verifier and its certificate in <code>verifier.json</code>.</p>
      <AgentIntentHook intent="solana2.verifier.check"
        schema={{ type: "object", required: ["address", "verifier", "certificate"], properties: { address: { const: p.cell.address }, verifier: { type: "string" }, certificate: { type: "string" } } }}
        cli={`curl -H 'content-type: application/json' --data-binary @verifier.json "$NODE/verifier/check"`}
        sdk={`await chain.node().judgeVerifier("${p.cell.address}", verifier, certificate);`} />
    </details>
  </>;
}

export function Optimize(p: Page & { at: string; embedded?: boolean }) {
  return <>
    <Show when={!p.embedded}><h1>Bounties</h1></Show>
    <Locked session={p.session} />
    <Show when={p.chain.state()} fallback={
      <p class="empty" role="status">{p.chain.link().is === "down" ? "Could not load bounties." : "Looking up bounties…"} <a href="#/network/node">Check node</a></p>
    }>
      <Show when={p.at} keyed fallback={<PaymentDesk {...p} />}>
        {address => <Switch fallback={<p class="empty" role="status">No bounty account at this address. <a href="#/apps">View apps</a></p>}>
          <Match when={p.chain.state()?.provenContracts?.find(c => c.address === address)}>{c =>
            <><Show when={c().treasury} fallback={<BoundContract account={c()} />}><Bounty chain={p.chain} session={p.session} account={c()} /></Show>
            <Show when={supported(p) && eligible(c())}><PaymentActions {...p} account={c()} /></Show></>}</Match>
          <Match when={p.chain.state()?.contracts?.find(c => c.address === address)}>{c =>
            <ContractView chain={p.chain} session={p.session} contract={c()} floor={p.floor} />}</Match>
          <Match when={p.chain.state()?.cells?.find(c => c.address === address)}>{c =>
            <Verifiers chain={p.chain} session={p.session} cell={c()} />}</Match>
        </Switch>}
      </Show>
    </Show>
  </>;
}

const theorem = (file: string, name: string) =>
  <TheoremChip name={name} path={"panzk/lean/PanZk/ZkLean/" + file + ".lean"} />;

function Deferral() {
  return <details class="chapter">
    <summary>AgileVerifier · 8-shard .zolean deferral</summary>
    <p class="fine">Chain → tree escrow example. The state root stays put until the holder migrates.</p>
    <Facts of={[
      ["1–2 · Admits", "The tree respects the floor and exit"],
      ["3–7 · Pareto", "Translate proofs both ways for fewer steps"],
      ["8 · Migrates", "Carry the old state into the new layout"],
    ]} />
    <div class="theorem-chips">{theorem("AgileVerifierShards", "agileShards_pareto_true")}
      {theorem("AgileVerifierShards", "agileShards_migrates_true")}</div>
  </details>;
}

const vector = (m: ReturnType<typeof measure>) => {
  const { mulRows, andRows, shiftedTerms, lookups } = m.cost;
  return <code>({[mulRows, andRows, shiftedTerms, lookups].map(count).join(", ")})</code>;
};

function KernelMath() {
  const run = (compact: boolean) => {
    const { slbc, slrn } = limbExample(compact);
    return measure(slbc, slrn, 6n);
  };
  const a = run(false), b = run(true);
  return <>
    <h3>SkewRatchetBounty · limb example</h3>
    <Facts of={[
      ["Six inputs", <>{vector(a)} → {vector(b)}</>],
      ["SlabRun", a.steps + " → " + b.steps + " definitions"],
      ["Prize", "min(pool, reward × weight saved)"],
    ]} />
    <div class="theorem-chips">{theorem("SkewRatchetBounty", "ransom_free_exit")}
      {theorem("AutonomousBountyLoop", "finder_is_paid")}
      {theorem("SealedBounty", "sealed_offer_is_paid")}</div>
    <Deferral />
  </>;
}

export function KernelPreview() {
  const [rate, setRate] = createSignal("3"), [pool, setPool] = createSignal("20");
  const quote = createMemo(() => {
    if (![rate(), pool()].every(v => /^\d{1,19}$/.test(v))) return;
    const cost = (compact: boolean) => {
      const x = limbExample(compact);
      return BigInt(measure(x.slbc, x.slrn, 6n).cost.andRows) * 4n;
    };
    return rewardPool(BigInt(rate()), BigInt(pool()), cost(false), cost(true));
  });
  return <Panel title="PrAOD · Proof-Authenticated Optimizing DAO" side={<Badge kind="local">Example</Badge>}>
    <Lenses verify={<KernelMath />} wire={<Deferral />}>
      <p class="fine">Six input words · 6 → 3 AND rows · weight 4 per row. Try the capped reward in lamports.</p>
      <div class="pair">
        <Field name="Reward per unit saved" value={rate()} set={setRate} numeric />
        <Field name="Pool" value={pool()} set={setPool} numeric />
      </div>
      <Show when={quote()} fallback={<p role="status">Enter up to 19 digits per amount.</p>}>
        {q => <p class="quote" role="status">{count(q().delta)} saved · {count(q().prize)} paid · {count(q().remaining)} left</p>}
      </Show>
    </Lenses>
  </Panel>;
}

function Finder(p: { contract: KernelContract }) {
  const [finder, setFinder] = createSignal("");
  const [result, setResult] = createSignal<ReturnType<typeof buildSubmission>>();
  const [files, choose] = createSignal<File[]>([]);
  const scope = () => JSON.stringify([p.contract, finder()]);
  let revision = 0;
  const clear = () => { revision++; setResult(); build.clear(); };
  const build = doing(async () => {
    const id = revision, current = scope(), key = finder().trim(), input = files();
    const read = async (ext: string) => {
      const matches = input.filter(f => f.name.endsWith(ext));
      if (matches.length !== 1 || !matches[0]!.size || matches[0]!.size > 16 << 20)
        throw new Error("Select one nonempty " + ext + " file up to 16 MiB.");
      return new Uint8Array(await matches[0]!.arrayBuffer());
    };
    const [code, order, passes] = await Promise.all([read(".slbc"), read(".slrn"), read(".passes")]);
    if (id !== revision || current !== scope()) throw new Error("The offer changed. Build it again.");
    setResult(buildSubmission(p.contract, key, code, order, passes));
  });
  const download = () => {
    const r = result();
    if (!r) return;
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([r.payload]));
    a.download = "private-bounty-input.bin";
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  };
  return <details class="chapter"><summary>Build a finder-bound offer</summary>
    <div class="proof-offer">
      <Field name="Finder public key (32 bytes, hex)" value={finder()} set={v => { clear(); setFinder(v); }} />
      <Show when={/^[0-9a-f]{64}$/i.test(finder().trim()) && !/^0+$/.test(finder().trim())}>
        <p class="fine">Search this network and submit qualifying improvements under a single-use committee ticket.</p>
        <pre>{`solana-squared hunt-bounties --network net/network.toml --finder ${finder().trim()}`}</pre>
      </Show>
      <label class="field"><span>Local candidate · .slbc + .slrn + .passes</span>
        <input type="file" multiple accept=".slbc,.slrn,.passes" disabled={build.state().is === "busy"}
          onChange={e => { clear(); choose(Array.from(e.currentTarget.files ?? [])); }} />
      </label>
      <Go of={build} name="Build private payload" busy="Reading…" disabled={!finder().trim() || !files().length} />
      <Show when={result()}>{r => <>
        <Facts of={[
          ["Finder", <Copy text={base58(finder().trim())} what="finder address" />],
          ["Cost vector", <>{vector(r().before)} → {vector(r().after)}</>],
          ["Weighted saving", count(r().delta)], ["Prize if accepted", sol(r().prize)],
          ["Pool after", sol(r().remaining)], ["SLPASS01", count(r().count) + " passes · replay pending"],
        ]} />
        <p class="before">Unsealed. Keep this file private. Another finder can rebind visible passes. A ticket sealer must hide them until batch lock.</p>
        <button type="button" onClick={download}>Save private sealer input · {size(r().payload.length)}</button>
      </>}</Show>
    </div>
  </details>;
}

// Kernel accounts have SLBC/SLRN pairs. Ordinary VaultFloor offers
// use CircuitDesc and .zolean instead, and cannot bind a finder.
export function KernelDesk(p: { contract: KernelContract; floor?: string | null | undefined }) {
  const status = createMemo(() => {
    try { return activeKernel(p.contract); } catch (e) { return { error: said(e) }; }
  });
  const active = () => good(status());
  const mismatch = () => p.floor !== undefined && p.floor !== active()?.floorDigest.slice(0, 64);
  return <Panel title="PrAOD · Proof-Authenticated Optimizing DAO" side={<Badge kind="local">Word64</Badge>}>
    <Lenses verify={<KernelMath />} wire={
      <Facts of={[
        ["Account", <Copy text={p.contract.address} what="kernel account" />],
        ["ZoleanSupercompilerBounty", "SSQPLD01 · variant 2"],
        ["SLPASS01", "Finder + old and new BLAKE3 digests + passes"],
        ["Sealed path", "hunt-bounties · single-use ticket"],
      ]} />}>
      <Show when={active()} fallback={<p class="fine" role="status">Local preflight unavailable · {bad(status())}</p>}>{m => <>
        <div class="columns">
          <Facts of={[
            ["Fixed floorDigest", <Copy text={m().floorDigest} what="kernel floor digest" head={10} tail={8} />],
            ["Ledger pin", p.floor === undefined ? "Unconfirmed" : mismatch() ? "Floor mismatch" : "Matches verified opening"],
            ["FloorLive", "Required · no separate attestation in /state"],
            ["SlabRun · runOkFast", count(m().steps) + " definitions · all " + count(m().words) + " words reached", "good"],
          ]} />
          <Facts of={[
            ["Cost vector", vector(m())], ["Weighted cost", count(m().weight)],
            ["Pool remaining", sol(p.contract.bounty)], ["Reward per unit saved", sol(p.contract.reward)],
          ]} />
        </div>
        <p class="fine">mulRows · andRows · shiftedTerms · lookups. Weight must fall. The holder computes the witness from the given words.</p>
        <Show when={!mismatch()} fallback={<p class="banner" role="alert">The verified floor differs from these terms.</p>}>
          <Show when={JSON.stringify(p.contract)} keyed>{_key => <Finder contract={p.contract} />}</Show>
        </Show>
      </>}</Show>
    </Lenses>
  </Panel>;
}

function supported(p: Page) {
  return p.chain.runs().provenTreasuries && p.chain.runs().proved && p.chain.status()?.settled_by === "proof" && !p.chain.status()?.vault?.frozen;
}

function eligible(c: ProvenContract) {
  return c.proofMode === "l1_proof" && c.treasury && !c.treasury.flexible && ["2", "4", "8"].includes(c.treasury.rows);
}

function PaymentDesk(p: Page) {
  const [unit, setUnit] = createSignal("123457"), [share, setShare] = createSignal("7"), [passes, setPasses] = createSignal("4");
  const [rate, setRate] = createSignal("1000"), [pot, setPot] = createSignal("0.000009"), [times, setTimes] = createSignal("2");
  const [pending, setPending] = createSignal<{ address: string; policy: Floor; funding: FloorFunding }>();
  const preview = createMemo(() => {
    try {
      if (![unit(), share(), rate(), times()].every(s => /^[1-9][0-9]{0,18}$/.test(s))) return;
      const policy = { unit: BigInt(unit()), share: BigInt(share()), rows: BigInt(passes()), reward: BigInt(rate()), number: 0n };
      const payment = policy.unit * policy.share * policy.rows;
      const funding = { principal: payment * BigInt(times()), bounty: units(pot(), 9) ?? 0n };
      checkFunding(policy, funding);
      return { policy, funding, payment, old: 3n * policy.rows };
    } catch { return; }
  });
  const deploy = doing(async () => {
    if (!supported(p)) throw new Error("Choose a proof network with payment floors.");
    if (!p.session.me()) await p.session.start("new");
    let job = pending();
    if (!job) {
      const q = preview();
      if (!q) throw new Error("Check the expression and bounty.");
      const policy = { ...q.policy, number: crypto.getRandomValues(new BigUint64Array(1))[0]! };
      const opened = await p.session.actEntry(l => l.openFloor(policy, q.funding));
      job = { address: opened.detail, policy, funding: q.funding };
      setPending(job);
    }
    const { address, policy, funding } = job;
    await p.session.actEntry(l => l.paymentFloor(address, policy, funding), true);
    setPending();
    location.hash = "#/apps/optimize/" + address;
    return "Funded. Waiting for a cheaper circuit.";
  });
  const accounts = () => p.chain.state()?.provenContracts?.filter(eligible) ?? [];
  return <Show when={supported(p)} fallback={<p class="empty" role="status">Payment floors require a live proof network with proven treasuries. <a href="#/network/node">Check network</a></p>}>
    <Panel title="Contracts that pay you to make them cheaper">
      <For each={accounts()} fallback={<p class="empty">None yet.</p>}>{c =>
        <p><a href={"#/apps/optimize/" + c.address}>{c.address.slice(0, 12)}…</a> pays {sol(c.treasury!.cap)} at a time, each payment checked by {c.cost} constraint rows. {BigInt(c.bounty) > 0n ? sol(c.bounty) + " in the pot for a cheaper circuit." : "Its pot is empty."}</p>
      }</For>
    </Panel>
    <Panel title="Open an optimization bounty" side={<Badge kind="ok">Settled by proof</Badge>}>
      <p>Choose an exact payment. The circuit adds equal amounts in 2, 4 or 8 passes. Anyone who proves a cheaper way to make exactly those payments earns the bounty.</p>
      <fieldset class="balance-lookup" disabled={!!pending() || deploy.state().is === "busy"}>
        <div class="columns">
          <div>
            <Field name="Lamports per unit" value={unit()} set={setUnit} numeric />
            <Field name="Units per pass" value={share()} set={setShare} numeric />
            <label class="field"><span>Passes</span><select value={passes()} onChange={e => setPasses(e.currentTarget.value)}>
              <For each={["2", "4", "8"]}>{n => <option value={n}>{n}</option>}</For>
            </select></label>
          </div>
          <div>
            <Field name="Payments to fund" value={times()} set={setTimes} numeric />
            <Field name="Reward per row saved" unit="lamports" value={rate()} set={setRate} numeric />
            <Field name="Bounty escrow" unit="SOL" value={pot()} set={setPot} numeric />
          </div>
        </div>
      </fieldset>
      <Show when={preview()} fallback={<p role="status">Use positive whole numbers and a SOL bounty up to the reward for saving {3 * (Number(passes()) - 1)} rows.</p>}>{q => <>
        <p class="quote">after = before + {unit()} × {share()} × {passes()}</p>
        <Facts of={[
          ["Each release", sol(q().payment)], ["Principal", sol(q().funding.principal)],
          ["Constraint rows", q().old + " → 3 if folded"], ["Total from wallet", sol(q().funding.principal + q().funding.bounty)],
        ]} />
      </>}</Show>
      <p class="fine">The owner and rule are permanent. This opens the empty account and then pays the total into it. Only a successful upgrade can spend the bounty. Any unclaimed bounty stays locked permanently.</p>
      <Show when={pending()}>{j => <p>Floor opened. <a href={"#/apps/optimize/" + j().address}>Inspect account</a></p>}</Show>
      <Go of={deploy} disabled={!preview()} name={pending() ? "Resume funding" : "Deploy and fund"} busy={pending() ? "Proving funding…" : "Opening floor…"} />
    </Panel>
  </Show>;
}

function PaymentActions(p: Page & { account: ProvenContract }) {
  const c = () => p.account;
  const [here] = createResource(() => p.session.me()?.publicKey, async () => p.session.ledger().here());
  const [first, setFirst] = createSignal(false);
  const [payments, setPayments] = createSignal("2"), [bounty, setBounty] = createSignal("");
  const fresh = () => c().nonce === "0";
  const run = doing(async () => {
    const a = c(), rule = a.treasury!;
    const policy = { unit: BigInt(rule.unit), share: BigInt(rule.share), rows: BigInt(rule.rows), reward: BigInt(a.reward), number: BigInt(a.number) };
    const fund = fresh() ? { principal: BigInt(rule.cap) * BigInt(payments()), bounty: units(bounty(), 9) ?? 0n } : undefined;
    const entry = await p.session.actEntry(l => l.paymentFloor(a.address, policy, fund, !fund && first()), true);
    return fund ? "Floor funded." : `Released ${sol(rule.cap)} in batch ${entry.seq}.`;
  });
  return <Panel title="Payment history and execution">
    <Show when={c().lastUpgrade} fallback={<p role="status">{fresh() ? "Waiting for funding." : "Waiting for a finder to prove a cheaper circuit."}</p>}>{r => <>
      <p class="quote" role="status">{r().oldCost} → {r().newCost} rows · {sol(r().paid)} paid</p>
      <Facts of={[
        ["Finder", <Copy text={r().finder} what="finder" />],
        ["Proof bytes · BLAKE3 (node report)", <Copy text={r().proofHash} what="ratchet proof hash" />],
        ["Upgrade batch", r().batch],
        ["L1 settlement", BigInt(p.chain.status()?.vault?.seq ?? 0) > BigInt(r().batch) ? "Settled" : "Pending"],
      ]} />
      <p class="fine">The node reports a proof of the finder’s .zolean derivation. <a href="#/network">Track batch settlement</a></p>
    </>}</Show>
    <Show when={here() === c().owner} fallback={<p class="fine">Connect the owner’s wallet to release principal.</p>}>
      <Show when={fresh()} fallback={<>
        <p>Release {sol(c().treasury!.cap)} to your account using {first() ? String(BigInt(c().treasury!.rows) * 3n) : c().cost} constraint rows.</p>
        <label><input type="checkbox" checked={first()} onChange={e => setFirst(e.currentTarget.checked)} /> Use the original circuit</label>
        <p class="fine">Returning after an upgrade? Both circuits use the same balance and release count. The original witness still works.</p>
      </>}>
        <Field name="Payments to fund" numeric value={payments()} set={setPayments} />
        <Field name="Bounty escrow" unit="SOL" numeric value={bounty()} set={setBounty} />
      </Show>
      <Go of={run} disabled={!fresh() && BigInt(c().principal) < BigInt(c().treasury!.cap)}
        name={fresh() ? "Fund floor" : first() ? "Release with original circuit" : "Release with active circuit"} busy="Proving payment…" />
    </Show>
    <a href="#/apps/optimize">All payment floors</a>
  </Panel>;
}
