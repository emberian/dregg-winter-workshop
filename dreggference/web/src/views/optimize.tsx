// SPDX-License-Identifier: AGPL-3.0-or-later
// Contracts that change how they are checked. An account whose verifier can be replaced (`solana_squared::agile`, Lean `AgileVerifier`): what it is for good, what
// verifies it now, what can be put in its place, and verifiers with a back door. And a contract that pays whoever makes its circuit cheaper
// (`solana_squared::bounty`, Lean `ParetoBountyAccount`). What the node's proof checker says to each offer is shown as it says it. The programs, circuits and
// certificates are files of this site; `solana-squared agile offers` and `solana-squared bounty offers` make them.
import { For, Show, createMemo, createResource, createSignal } from "solid-js";
import type { Contract, Evolving, Judged } from "../../wallet-ext/src/node";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, count, said, size, sol } from "../format";
import type { Session } from "../session";
import { Copy, type Fact, Facts, Go, Outcome, Panel, doing } from "../ui";

type Circuit = { circuit: string; rows: number; cost: string; steps: string; reads: string };
type Offer = Circuit & { name: string; certificate: string };
type Offers = { unit: number; count: number; genesis: Offer; offers: Offer[] };

const FILES = "contracts/", LEAN = "https://github.com/emberian/dregg-winter-workshop/blob/main/panzk/lean/PanZk/ZkLean/";
const SAYS: Record<string, [title: string, what: string]> = {
  "two-rows": ["The same payment in two rows", "Pays 10 units twice. Its certificate is about the circuit in four rows."],
  "one-row": ["The same payment in one row", "Pays 20 units once. Its certificate is about the circuit in two rows."],
  "four-rows": ["Back to four rows", "Does the same for more. Its certificate proves that much, and leaves out the costs."],
  "one-lamport-over": ["Up to one lamport more", "Can pay 20,000,001 lamports. Its certificate is genuine, for a contract with a higher limit."],
  "never-pays": ["A circuit that never pays", "Cheaper than any other, and nothing satisfies it: the principal could never leave. It comes with the certificate of the two rows."],
};
/** What `ParetoRatchetFloor.Ratchets` asks, in the words of the page. */
const ASKS: Record<string, string> = {
  "Wires from the counts": "Leaves nothing for the owner to guess: every private wire follows from the two counts",
  "Within old new": "Makes every payment that the circuit in force makes",
  "Within new old": "Makes no other payment",
  "cost new < cost old": "Has fewer constraint rows",
  "steps new ≤ steps old": "Evaluates no more gates",
  "reads new ≤ reads old": "Reads no more private wires",
};

/** The gates of a circuit by its code (`CircuitDesc::code`). */
function gates(code: string): string[] {
  const b = unhex(code), v = new DataView(b.buffer, b.byteOffset, b.length), out: string[] = [];
  const wire = (at: number) => { const n = v.getBigUint64(at + 1, true); return ["before", "after", "w" + n, count(n)][b[at]!]!; };
  for (let at = 8; at < b.length; at += 28) out.push(`${wire(at + 1)} ${b[at] === 1 ? "×" : "+"} ${wire(at + 10)} = ${wire(at + 19)}`);
  return out;
}
const rows = (c: { rows: string | number }) => String(c.rows) === "1" ? "one row" : count(BigInt(c.rows)) + " rows";
const prizeOf = (c: Contract, next: Circuit): bigint => { const saved = BigInt(c.cost) - BigInt(next.cost), whole = saved > 0n ? saved * BigInt(c.reward) : 0n; return whole < BigInt(c.bounty) ? whole : BigInt(c.bounty); };

const asked = async (): Promise<Offers> => { const r = await fetch(FILES + "offers.json"); if (!r.ok || !r.headers.get("content-type")?.includes("json")) throw new Error("This site has no circuits to offer."); return await r.json() as Offers; };
const files = new Map<string, Promise<string>>();
const certificate = (name: string): Promise<string> => {
  const had = files.get(name) ?? fetch(FILES + name).then(async r => { if (!r.ok) throw new Error("The certificate did not load."); return hex(new Uint8Array(await r.arrayBuffer())); });
  files.set(name, had);
  had.catch(() => files.delete(name));
  return had;
};

function OfferRow(p: { chain: Chain; session: Session; contract: Contract; offer: Offer }) {
  const { chain, session } = p, [verdict, setVerdict] = createSignal<Judged & { of: string; ms: number; bytes: number }>();
  const prize = () => prizeOf(p.contract, p.offer);
  // What was said is about the circuit that was in force then.
  const said_ = () => { const v = verdict(); return v?.of === p.contract.address + p.contract.circuit ? v : undefined; };
  const check = doing(async () => {
    const cert = await certificate(p.offer.certificate), of = p.contract.address + p.contract.circuit, from = performance.now();
    const v = await chain.node().judge(p.contract.address, p.offer.circuit, cert);
    setVerdict({ ...v, of, ms: performance.now() - from, bytes: cert.length / 2 });
  });
  const claim = doing(async () => {
    const cert = await certificate(p.offer.certificate), won = prize();
    if (!session.me()) await session.start("new");
    // Where the wallet has a second account for this, the ledger sees to it.
    if (chain.network()!.oneTime && !session.view()?.account) await session.act(l => l.open());
    await session.act(l => l.improve(p.contract.address, { circuit: p.offer.circuit, cost: BigInt(p.offer.cost), certificate: cert }));
    return `${sol(won)} is in your account, and the contract runs on ${rows(p.offer)}.`;
  });
  return <li class="step">
    <h3>{SAYS[p.offer.name]?.[0] ?? p.offer.name}</h3>
    <p class="note">{SAYS[p.offer.name]?.[1]}</p>
    <p class="quote">{count(BigInt(p.offer.cost))} constraint rows, where the contract has {count(BigInt(p.contract.cost))}.</p>
    <div class="actions"><Go of={check} name="Ask the contract" busy="Checking the certificate…" quiet />
      <Show when={said_()?.taken}><Go of={claim} name={`Put it in force for ${sol(prize())}`} busy="Sending…" /></Show></div>
    <Show when={!said_()?.taken}><Outcome of={claim} /></Show>
    <Show when={said_()}>{v => <Answer v={v()} taken="The contract would take it." not="The contract does not take it." asks={ASKS} who="The circuit has to" />}</Show>
  </li>;
}

/* An account whose verifier can be replaced. */

type Program = { name: string; bytes: string; steps: string; rounds: number; certificate: string };
type Way = { from: string; to: string; by: string; certificate: string };
/** `moves` is what the holder signs. `improvements` have the programs that take one verifier's states and proofs to the other's, and nobody signs them. */
type Programs = { statements: string; verifiers: Program[]; backdoors: Program[]; moves: Way[]; improvements: Way[] };
const programs = async (): Promise<Programs> => { const r = await fetch(FILES + "verifiers.json"); if (!r.ok || !r.headers.get("content-type")?.includes("json")) throw new Error("This site has no verifiers to offer."); return await r.json() as Programs; };

const VERIFIERS: Record<string, [title: string, layout: string, how: string]> = {
  chain: ["Chain of hashes", "One hash inside another", "Opens the whole state and checks each balance and the key by itself."],
  tree: ["Merkle tree", "A tree, with the key beside the two balances", "The state is written another way, in a tree. The checks are the same."],
  rounds: ["Two-round protocol", "The same tree", "A different kind of proof. The verifier sends two random challenges and checks both balances with one equation."],
};
const DOORS: Record<string, [title: string, what: string]> = {
  "never-exits": ["Locks the money in", "It accepts no step at all. Nobody could steal anything, and the owner could never take anything out."],
  "inflates": ["Makes money from nothing", "It checks the key and the hashes, and forgets to compare the balances before and after."],
  "skips-key-guard": ["Accepts an old signature", "It asks for the owner's signature, but not over this payment. One signature would open the account for good."],
  "smuggles-assumption": ["Trusts somebody else", "It accepts whatever an outside checker says. The certificate that comes with it is genuine, for an account that allows this."],
};
/** What `AdmitsVerifier` asks, in the words of the page. */
const OWES: Record<string, string> = {
  "Within labels permitted": "Trusts nothing that the account does not permit",
  "Cage: Floor at an asset": "Creates and destroys no money",
  "Cage: Floor at a guard": "Lets money out only for the owner's signature on that payment",
  "FireExit": "Always lets the owner take everything out",
  "Room for every run": "Computes with no number that is too large for the machine",
  "steps new < steps old": "Takes fewer steps",
  "rounds = 0": "Takes a proof of one message, as the one in force does",
  "Follows old new": "Takes every step that the one in force takes, by a proof that anybody computes from the old one",
  "Follows new old": "Takes no other step",
};
const PORTS = (c: Evolving | undefined): Fact[] => {
  const ports = c?.ports ?? [{ kind: "asset", asset: "0", cap: null }, { kind: "asset", asset: "1", cap: null }, { kind: "guard", asset: null, cap: null }] as Evolving["ports"];
  return ports.map((p): Fact => p.kind === "asset" ? [p.asset === "0" ? "SOL" : "Token " + p.asset, "What comes in and what goes out is the change of the balance"]
    : p.kind === "guard" ? ["Owner's key", "Nothing leaves, and the key stays, unless its holder signed the step"] : p.kind === "action" ? ["Action", "Goes off only when its holder signed"] : ["Meter", `Rises by what goes out, at most ${p.cap ?? "0"} a step`]);
};

function Answer(p: { v: Judged & { ms: number; bytes: number }; taken: string; not: string; asks: Record<string, string>; who: string }) {
  return <div>
    <p class="where">{p.v.taken ? p.taken : p.not}</p>
    <table class="plain-table"><thead><tr><th scope="col">{p.who}</th><th scope="col">Lean</th><th scope="col">Result</th></tr></thead><tbody>
      <For each={p.v.asked}>{o => <tr data-bad={o.holds === false ? "" : undefined}><td>{p.asks[o.name] ?? o.name}</td><td class="mono">{o.name}</td><td>{o.holds === null ? p.v.taken ? o.shown : "Not proved" : (o.holds ? "Yes: " : "No: ") + o.shown}</td></tr>}</For></tbody></table>
    <Show when={!p.v.taken && p.v.asked.every(o => o.holds !== false)}><p class="fine">{p.v.why?.includes("goal_expr_hash") ? "The certificate that comes with it is a proof of something else." : p.v.why}</p></Show>
    <p class="fine">{p.v.bytes ? `The node checked ${size(p.v.bytes)} of certificate and answered` : "The node answered"} in {(p.v.ms / 1000).toFixed(1)} seconds. Nothing was signed or sent.</p></div>;
}

function VerifierRow(p: { chain: Chain; session: Session; cell: Evolving | undefined; of: Program; all: Programs; door?: boolean }) {
  const { chain, session } = p, [verdict, setVerdict] = createSignal<Judged & { of: string; ms: number; bytes: number }>();
  const now = () => (p.cell?.address ?? "") + (p.cell?.by.digest ?? ""), said_ = () => { const v = verdict(); return v?.of === now() ? v : undefined; };
  const inForce = () => p.cell?.by.bytes === p.of.bytes;
  const way = () => p.all.improvements.find(m => m.from === p.cell?.by.name && m.to === p.of.name);
  const prize = () => { const c = p.cell; if (!c?.state || !way()) return 0n; const saved = BigInt(c.by.steps) - BigInt(p.of.steps), whole = saved > 0n ? saved * BigInt(c.reward) : 0n; return whole < BigInt(c.bounty) ? whole : BigInt(c.bounty); };
  const check = doing(async () => {
    const cert = await certificate(p.of.certificate), of = now(), from = performance.now();
    const w = way(), same = w && await certificate(w.certificate);
    const v = await chain.node().judgeVerifier(p.cell?.address, p.of.bytes, cert, w && same ? { programs: w.by, same } : undefined);
    setVerdict({ ...v, of, ms: performance.now() - from, bytes: (cert.length + (same?.length ?? 0)) / 2 });
  });
  const put = doing(async () => {
    const w = way(), c = p.cell; if (!w || !c) throw new Error("There is no improvement from the verifier in force to this one.");
    const [cert, same] = await Promise.all([certificate(p.of.certificate), certificate(w.certificate)]), won = prize();
    if (!session.me()) await session.start("new");
    if (!session.view()?.account) await session.act(l => l.open());
    await session.act(l => l.evolve(c.address, { bytes: p.of.bytes, steps: BigInt(p.of.steps), programs: w.by, certificate: cert, same }));
    return `It is in force. ${sol(won)} is in your account. The address, the balances and the key are what they were.`;
  });
  const [title, layout, how] = p.door ? [DOORS[p.of.name]?.[0] ?? p.of.name, "", DOORS[p.of.name]?.[1] ?? ""] : VERIFIERS[p.of.name] ?? [p.of.name, "", ""];
  return <li class="step">
    <h3>{title}</h3>
    <p class="note">{how}</p>
    <Show when={!p.door}><p class="quote">{layout}. At most {count(BigInt(p.of.steps))} steps{p.of.rounds ? `, ${p.of.rounds} rounds` : ""}.</p></Show>
    <div class="actions"><Show when={!inForce()} fallback={<p class="note">This one is in force.</p>}><Go of={check} name={p.door ? "Try to install it" : "Check it"} busy="Checking…" quiet /></Show>
      <Show when={!p.door && said_()?.taken && p.cell}><Show when={prize() > 0n} fallback={<p class="fine">Only the owner can put it in force, with a signature. Nobody is paid for that.</p>}><Go of={put} name={`Put it in force for ${sol(prize())}`} busy="Sending…" /></Show></Show></div>
    <Show when={said_()}>{v => <Answer v={v()} taken="The account would take it." not="The account refuses it." asks={OWES} who="The verifier has to show that it" />}</Show>
  </li>;
}

function Verifiers(p: { chain: Chain; session: Session; at: string }) {
  const [files_] = createResource(() => programs().then(o => ({ o }), e => ({ why: said(e) })));
  const list = () => { const o = files_.latest; return o && "o" in o ? o.o : undefined; }, none = () => { const o = files_.latest; return o && "why" in o ? o.why : "Loading the verifiers…"; };
  const cells = () => p.chain.state()?.cells ?? [], cell = createMemo(() => cells().find(c => c.address === p.at) ?? cells().find(c => c.by.name === "chain" && c.bounty !== "0") ?? cells().at(-1));
  const held = () => cell()?.ports.map((x, i) => [x, i] as const).filter(([x]) => x.kind === "asset" && x.reads).map(([x]): Fact => [x.asset === "0" ? "SOL" : "Token " + x.asset, x.asset === "0" ? sol(String(BigInt("0x" + x.reads))) : count(BigInt("0x" + x.reads))]) ?? [];
  const waiting = () => cell()?.ports.filter(x => x.kind === "asset").flatMap((x, i): Fact[] => { const n = cell()!.inbox[i]!; return n === "0" ? [] : [[x.asset === "0" ? "SOL paid in" : `Token ${x.asset} paid in`, `${x.asset === "0" ? sol(n) : count(BigInt(n))}, until the next step takes it`]]; }) ?? [];
  return <>
    <div class="columns">
      <Panel title="What the account is" side={<Show when={cell()}>{c => <Copy text={base58(c().address)} what="the account's address" />}</Show>} note="Fixed when it is made. Nothing can change it.">
        <Facts of={[...PORTS(cell()), ["Way out", "The owner can always take everything out"], ["Outside trust permitted", cell()?.permitted.length ? cell()!.permitted.join(", ") : "None"]]} />
        <Show when={cell()?.store === "committed"}><p class="fine">The state of this account is not public. The network has its root, and the owner signs for each new one.</p></Show>
        <p class="fine">There is no program here, no way of writing the balances down, and no kind of proof. Those can all be replaced.</p>
      </Panel>
      <Panel title="What checks it now" note="The owner can replace it with any that is proved safe. Anybody can replace it with one that is proved to do the same in fewer steps.">
        <Show when={cell()} fallback={<p class="empty">This network has no such account. You can still check the verifiers below.</p>}>{c => <Facts of={[
          ["Verifier", VERIFIERS[c().by.name ?? ""]?.[0] ?? "Another program"], ["How the balances are stored", VERIFIERS[c().by.name ?? ""]?.[1] ?? "Another layout"],
          ["Program", <><Copy text={c().by.digest} what="the program's digest" /> {size(c().by.size)}</>], ["State root", <Copy text={c().root} what="the state's root" />],
          ["Work to check one step", `at most ${count(BigInt(c().by.steps))} machine steps`], ["Trusts", c().by.labels.length ? "Outside checker " + c().by.labels.join(", ") : "Nothing outside"],
          ...held(), ...waiting(), ...(c().bounty !== "0" ? [["Paid for each step saved", `${sol(c().reward)}, with ${sol(c().bounty)} left`] as Fact] : [])]} />}</Show>
      </Panel>
    </div>
    <Panel title="Replace the verifier" note="Each of these checks the same account in a different way. A certificate proves that the new verifier keeps every rule on the left. For an improvement, a second one proves that small public programs turn every state and every proof of the old verifier into one of the new.">
      <Show when={list()} fallback={<p class="empty" role="status">{none()}</p>}>{o => <ul class="rows-plain"><For each={o().verifiers}>{x => <VerifierRow chain={p.chain} session={p.session} cell={cell()} of={x} all={o()} />}</For></ul>}</Show>
    </Panel>
    <Panel title="Try to install a back door" note="Four verifiers that would harm the account. The node runs each one, finds a step that it wrongly accepts or refuses, and names the rule that it breaks.">
      <Show when={list()} fallback={<p class="empty" role="status">{none()}</p>}>{o => <ul class="rows-plain"><For each={o().backdoors}>{x => <VerifierRow chain={p.chain} session={p.session} cell={cell()} of={x} all={o()} door />}</For></ul>}</Show>
    </Panel>
  </>;
}

/** What contracts paid this wallet, on a network where that is an account of its own. */
function Earned(p: { chain: Chain; session: Session }) {
  const { chain, session } = p;
  const [has, { refetch }] = createResource(() => session.me() && !chain.network()?.oneTime ? session.me()!.address + chain.state()?.batches : undefined, () => session.ledger().dealt().catch(() => undefined));
  const take = doing(async () => { const said = await session.act(l => l.takeDealt()); void refetch(); return said || "It is on its way to your address on Solana."; });
  return <Show when={has.latest !== undefined}><Panel title="Your account for contracts and agents" note="A second account of your wallet, which contracts pay into. Everybody can see it.">
    <p class="amount">{sol(has.latest!)}</p>
    <Go of={take} name="Take it out to Solana" busy="Sending…" quiet disabled={has.latest! <= 5_000n} /></Panel></Show>;
}

function Circuits(p: { chain: Chain; session: Session; at: string }) {
  const { chain, session } = p, [offers] = createResource(() => asked().then(o => ({ o }), e => ({ why: said(e) })));
  const all = () => chain.state()?.contracts ?? [];
  /** The one that the address names, or the one that was here before, or the one with the most left to pay. */
  const here = createMemo<Contract | undefined>(was => all().find(c => c.address === p.at) ?? all().find(c => c.address === was?.address) ?? all().reduce<Contract | undefined>((most, c) => most && BigInt(most.bounty) >= BigInt(c.bounty) ? most : c, undefined));
  const list = () => { const o = offers.latest; return o && "o" in o ? o.o : undefined; };
  const byCommittee = () => chain.status()?.settled_by !== "proof";
  return <>
    <h2 class="part">A contract that pays for a cheaper circuit</h2>
    <p class="lead">You can read all of it below. Every node evaluates its circuit for each payment. Whoever has a cheaper circuit that makes the same payments can put it in force, and is paid out of the bounty in the same transaction.</p>
    <Show when={here()} fallback={<p class="empty">This network has no such contract.</p>}>{c => <>
      <div class="columns">
        <Panel title="The contract" side={<Copy text={base58(c().address)} what="the contract's address" />}>
          <Facts of={[["Bounty left", sol(c().bounty)], ["For each constraint row saved", sol(c().reward)], ["Principal", sol(c().principal)], ["Paid out so far", sol(c().released)],
            ["Limit of one payment", sol(BigInt(c().unit) * BigInt(c().count))], ["Owner", <Copy text={base58(c().owner)} what="the owner's key" />]]} />
          <p class="fine">Only the owner's signature moves the principal, and only by a payment that the circuit makes. A bounty is never paid out of it. What is paid into the bounty leaves only as somebody's prize: nobody can take it back.</p>
        </Panel>
        <Panel title="The circuit in force">
          <Facts of={[["Constraint rows", count(BigInt(c().cost))], ["Gates evaluated", count(BigInt(c().steps))], ["Private wires read", count(BigInt(c().reads))]]} />
          <h3>{rows(c()).replace(/^o/, "O")} of</h3>
          <pre>{gates(c().circuit).join("\n")}</pre>
          <p class="fine">“Before” and “after” are the lamports paid out so far, before and after the row. The next row begins where this one ends.</p>
        </Panel>
      </div>
      <Earned chain={chain} session={session} />
      <Panel title="Offer it a circuit" note="Three of these are not improvements. Ask the contract about any of them: it takes no wallet.">
        <Show when={list()} fallback={<p class="empty" role="status">{(() => { const o = offers.latest; return o && "why" in o ? o.why : "Loading the circuits…"; })()}</p>}>
          {o => <ul class="rows-plain">{<For each={o().offers}>{x => <OfferRow chain={chain} session={session} contract={c()} offer={x} />}</For>}</ul>}</Show>
      </Panel>
      <Panel title="What is proved">
        <p>A certificate shows that the Lean kernel accepts a proof of this statement, without showing the proof:</p>
        <pre>{`Ratchets (Step.mk old new) :=
  Same old new ∧ cost new < cost old
    ∧ steps new ≤ steps old ∧ reads new ≤ reads old`}</pre>
        <p>The first circuit has a certificate that it keeps the floor: no payment goes over the limit, and there is always one that can be made. Every later circuit makes the same payments, so the floor holds for it too.</p>
        <p><a href={LEAN + "ParetoRatchetFloor.lean"} target="_blank" rel="noopener">The statement</a> · <a href={LEAN + "ParetoBountyAccount.lean"} target="_blank" rel="noopener">What follows for the contract</a> · <a href={LEAN + "VaultFloor.lean"} target="_blank" rel="noopener">The floor</a></p>
        <h3>What you still trust</h3>
        <p><Show when={byCommittee()} fallback="Solana checks every batch of this network by a proof.">The members of this network's committee check the certificates, and Solana takes the word of a quorum of them. {chain.producers() ? "They are its producers, and a quorum is more than two thirds of their stake." : "On this test network one operator holds all of their keys."}</Show> A certificate does not say who found the circuit, so somebody who sees yours before it is in a batch could hand it in first.</p>
      </Panel>
      <Show when={all().length > 1}><Panel title="Other contracts here"><div class="scroll"><table><thead><tr><th scope="col">Contract</th><th scope="col">Circuit</th><th scope="col">Bounty left</th><th scope="col">Principal</th></tr></thead><tbody>
        <For each={all().filter(x => x.address !== c().address)}>{x => <tr><td><a class="mono" href={"#/optimize/" + x.address}>{base58(x.address).slice(0, 8)}…</a></td><td class="n">{rows(x)}</td><td class="n">{sol(x.bounty)}</td><td class="n">{sol(x.principal)}</td></tr>}</For></tbody></table></div></Panel></Show>
    </>}</Show>
  </>;
}

export function Optimize(p: { chain: Chain; session: Session; at: string }) {
  const byCommittee = () => p.chain.status()?.settled_by !== "proof";
  return <>
    {/* A network without an account whose verifier can be replaced has nothing of that to show. */}
    <Show when={p.chain.state()?.cells?.length} fallback={<h1>Contracts that are upgraded by proof</h1>}><>
    <h1>Contracts that are upgraded by proof</h1>
    <p class="lead">Upgrading a contract usually means trusting whoever holds the upgrade key. Here the rules of an account are fixed, and the program that checks them can be replaced by any other that is proved to keep them. No team approves a replacement. The network checks the proof.</p>
    <Verifiers chain={p.chain} session={p.session} at={p.at} />
    <Panel title="What is proved, and what is not">
      <p>A certificate shows that the Lean kernel accepts a proof of this statement about the new verifier, whatever hash function and signature scheme it runs with:</p>
      <pre>{`AdmitsVerifier ports exit permitted code vk … labels :=
  Within labels permitted ∧
  ∀ H alu sg ex, Lawful alu → Holds labels → Cage ∧ FireExit`}</pre>
      <p>From it follows, for any number of replacements, that no money appears or vanishes, that nothing leaves without the owner's signature, and that the owner has a way out. The exceptions are named: somebody finds a collision in the hash function, or gets one of the few challenges that a protocol with rounds loses to.</p>
      <p><a href={LEAN + "AgileVerifier.lean"} target="_blank" rel="noopener">The statement</a> · <a href={LEAN + "AgileVerifierChain.lean"} target="_blank" rel="noopener">What follows, and why each back door is refused</a> · <a href={LEAN + "AgileVerifierMachine.lean"} target="_blank" rel="noopener">The machine</a></p>
      <h3>What you still trust</h3>
      <p><Show when={byCommittee()} fallback="Solana checks every batch of this network by a proof.">The members of this network's committee check the certificates, and Solana takes the word of a quorum of them. {p.chain.producers() ? "They are its producers, and a quorum is more than two thirds of their stake." : "On this test network one operator holds all of their keys."}</Show> This certificate says that the owner's way out exists. It does not say that anybody can find it: a verifier can ask for a number that only its author knows. So another verifier needs the owner's signature, and earns nothing.</p>
      <p>Whoever wants the prize without that signature shows more. A second certificate, of <code>ParetoEquiv</code>, is about programs that are published with the new verifier. They compute its proofs from the old ones, so the owner needs nothing that the author has kept.</p>
    </Panel>
    </></Show>
    <Circuits chain={p.chain} session={p.session} at={p.at} />
  </>;
}
