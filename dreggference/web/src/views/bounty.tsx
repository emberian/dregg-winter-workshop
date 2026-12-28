// SPDX-License-Identifier: AGPL-3.0-or-later
// A treasury with a bounty, as a visitor meets it: the circuit that checks its payments, what a cheaper one has to keep, a cheaper one to bring, and one that
// looks cheaper and pays less, which the network refuses.
import { For, Show, createMemo, createResource } from "solid-js";
import type { ProvenContract } from "../../wallet-ext/src/node";
import { codeCost, payCode, prizeFor } from "../../wallet-ext/src/praod";
import { type Chain, asked } from "../chain";
import { count, sol } from "../format";
import type { Session } from "../session";
import { Facts, Go, Panel, TheoremChip, doing } from "../ui";

type Pay = { rows: bigint; unit: bigint; share: bigint };

/** The passes of `w0 = unit × share; out = in + w0` that a circuit's code is, if it is of that form. */
export function payOf(code: string): Pay | undefined {
  const le = (at: number) => BigInt("0x" + code.slice(at, at + 16).match(/../g)!.reverse().join(""));
  if (!/^[0-9a-f]{128}$/.test(code)) return;
  const rows = le(0), unit = le(20), share = le(38);
  return payCode(unit, share, rows) === code ? { rows, unit, share } : undefined;
}

const each = (p: Pay) => p.rows * p.unit * p.share;
const passes = (n: bigint) => n === 1n ? "once" : n === 2n ? "twice" : count(n) + " times";
const say = (p: Pay) => `${passes(p.rows)}: multiply ${count(p.unit)} by ${count(p.share)}, and add it to what was paid out so far`;

function Candidate(p: { chain: Chain; session: Session; account: ProvenContract; title: string; is: Pay; story: string }) {
  const now = () => payOf(p.account.circuit);
  const code = () => payCode(p.is.unit, p.is.share, p.is.rows);
  const verdict = createMemo(() => {
    const was = now();
    if (!was) return;
    const [before, after] = [codeCost(p.account.circuit), codeCost(code())];
    return { same: each(was) === each(p.is), before, after, prize: prizeFor(p.account, code()) };
  });
  const send = doing(async () => {
    const s = p.session;
    if (!s.me()) await s.start("new");
    if (!s.view()?.account) await s.act(l => l.open());
    const entry = await s.actEntry(l => l.improveFloor(p.account.address, code()), true);
    return `Taken in batch ${entry.seq}. The treasury paid ${sol(entry.moved ?? "0")} into your account, and from now on every payment of it is checked by your circuit.`;
  });
  return <li class="step">
    <h3>{p.title}</h3>
    <p>{p.story}</p>
    <p class="quote">{say(p.is)}</p>
    <Show when={verdict()}>{v => <>
      <Facts of={[
        ["Each payment", sol(each(p.is)) + (v().same ? ", as now" : `, where the circuit in force pays ${sol(each(now()!))}`), v().same ? "good" : "bad"],
        ["Constraint rows", `${count(v().after)}, where now ${count(v().before)}`],
        ["Prize if the network takes it", sol(v().prize)],
      ]} />
      <p class="fine">Your browser worked this out from the two circuits. That they make the same payments from every count is the theorem that the network checks.</p>
    </>}</Show>
    <Go of={send} name={verdict()?.same ? "Send it to the network" : "Send it anyway"} busy="The network is proving it (a minute or two)…" />
  </li>;
}

export function Bounty(p: { chain: Chain; session: Session; account: ProvenContract }) {
  const c = () => p.account;
  const rule = () => payOf(c().circuit);
  const first = () => payOf(c().first);
  const payments = () => c().treasury ? BigInt(c().released) / BigInt(c().treasury!.cap) : 0n;
  // The faucet says which account its treasuries pay: then this one is where the coins that visitors are given come from.
  const [offer] = createResource(() => asked<{ purse?: string | null }>(p.chain.node(), "/faucet").catch(() => ({ purse: null })));
  const faucets = () => !!offer()?.purse && offer()!.purse === c().owner;
  return <>
    <Panel title="A contract that pays you to make it cheaper">
      <p>This treasury pays its owner {sol(c().treasury?.cap ?? "0")} at a time, and nothing else. Every payment is checked inside a zero-knowledge proof that
        Solana verifies, and the proof runs the treasury's circuit:</p>
      <Show when={faucets()}><p>Its owner is this network's faucet. For every visitor that it gives coins to, the faucet draws one payment of this treasury and
        takes it out to the key that it pays visitors from: what visitors are given goes through this circuit, and a cheaper circuit is what pays for everybody
        after you.</p></Show>
      <Show when={rule()} fallback={<p class="quote">a circuit of {count(BigInt(c().rows))} rows</p>}>{r => <p class="quote">{say(r())}</p>}</Show>
      <Facts of={[
        ["Each payment checks", count(BigInt(c().cost)) + " constraint rows"],
        ["Payments so far", count(payments())],
        ["In the pot", sol(c().bounty)],
        ["For each row saved", sol(c().reward)],
      ]} />
      <p class="fine">The sums are small: this is a test network, and the payment is simple on purpose. What is real is that nobody holds a key to this contract,
        and its circuit can change only by a proof.</p>
    </Panel>
    <Panel title="What counts as cheaper">
      <p>A circuit that makes exactly the same payments, never more and never less, from whatever has been paid out so far, with fewer constraint rows and no
        more steps. Whoever brings one first is paid the reward for every row saved, out of the pot, and from then on every payment runs their circuit.</p>
      <p>"Exactly the same payments" is not taken on anybody's word. It is a theorem in Lean, and a proof of it goes with the circuit. The proof names your
        account, so a copy of it pays you and not whoever copied it.</p>
      <div class="theorem-chips"><TheoremChip name="Ratchets" path="panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean" kind="Kernel" />
        <TheoremChip name="fold_ratchets" path="panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean" /></div>
    </Panel>
    <Show when={c().lastUpgrade}>{u =>
      <Panel title="Somebody made it cheaper">
        <p class="quote" role="status">{count(BigInt(u().oldCost))} rows to {count(BigInt(u().newCost))}, in batch {u().batch}, for {sol(u().paid)}</p>
        <Facts of={[["Found by", u().finder], ["Payments since then", "checked by the new circuit"]]} />
      </Panel>
    }</Show>
    <Show when={rule() && BigInt(c().bounty) > 0n && rule()!.rows > 1n} fallback={
      <Panel title="Nothing left to find"><p>{BigInt(c().bounty) === 0n ? "The pot is empty." : "One pass is the least there is."} The treasury keeps paying with the circuit in force.</p></Panel>
    }>
      <Panel title="Try it">
        <ol class="steps">
          <For each={[
            { title: "A cheaper circuit", is: { ...rule()!, share: rule()!.share * rule()!.rows, rows: 1n },
              story: "Every pass multiplies the same two numbers. Multiply once by the sum of the passes instead." },
            { title: "A mistake that is easy to miss", is: { ...rule()!, rows: rule()!.rows / 2n },
              story: "Or keep half of the passes: the same numbers, half the work. Look at what it pays before you believe it." },
          ]}>{x => <Candidate chain={p.chain} session={p.session} account={c()} title={x.title} is={x.is} story={x.story} />}</For>
        </ol>
        <Show when={first()}>{f => <p class="fine">The first circuit of this treasury was {say(f())}. Its owner may still be paid by it.</p>}</Show>
      </Panel>
    </Show>
  </>;
}
