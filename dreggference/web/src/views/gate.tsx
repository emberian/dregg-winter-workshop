// SPDX-License-Identifier: AGPL-3.0-or-later
// Withdrawals that wait for a model's word (`solana_squared::qwen_gate`, Lean `InferenceGateVault`). A receipt proves what the model
// said of these withdrawals and no others. Here a network of MXFP4 experts rules on a window of them, proved and checked in this
// browser, and two recorded receipts of a 24-layer language model are checked by the same code as a ledger's committee runs.
import { For, Show, createSignal, onCleanup } from "solid-js";
import { artifact, gateChecks } from "../gate-checks";
import { type Verdict, type Withdrawal, claimDigest, fixed, gateClaim, wei, withdrawalBytes } from "../gate-claim";
import { concat, count, ms, short, size } from "../format";
import { Choice, type Fact, Facts, Go, Panel, doing } from "../ui";

/** What the receipts are bound to: the gate they were made for. */
const GATE = { chainId: 11155111n, gate: "0x" + "5e".repeat(20) };
type Row = { amount: string; free: string; known: boolean };
const START: Row[] = [{ amount: "4", free: "1000", known: true }, { amount: "90", free: "1000", known: false }, { amount: "250", free: "1000", known: false }, { amount: "700", free: "1000", known: true }];
const word = (r: string) => r === "CLEAN" ? "Pay now" : "Hold for review";

export function Gate() {
  const checks = gateChecks();
  onCleanup(() => checks.stop());
  return <>
    <h1>A model's word, with a receipt</h1>
    <p class="lead">A vault can hold withdrawals until a model has judged them. It takes no server's word for the judgment: the receipt proves that this model, on these withdrawals, said this. The vault pays, or holds the withdrawal for its council.</p>
    <Window checks={checks} />
    <Recorded checks={checks} />
  </>;
}
type Checks = ReturnType<typeof gateChecks>;

function Window(p: { checks: Checks }) {
  const [rows, setRows] = createSignal<readonly Row[]>(START), [made, setMade] = createSignal<{ receipt: Uint8Array; ms: number }>(), [ruled, setRuled] = createSignal<{ rulings: string[]; digests: string[]; ms: number; of: readonly Row[] }>();
  const all = () => {
    const out = rows().map((r, i): Uint8Array => withdrawalBytes({ ...GATE, id: "0x" + String(i + 1).padStart(64, "0"), recipient: "0x" + (0xa1 + i).toString(16).padStart(2, "0").repeat(20), amount: wei(r.amount, "Amount"), free: wei(r.free, "Free balance"), newRecipient: !r.known } as Withdrawal));
    const n = new Uint8Array(4); new DataView(n.buffer).setUint32(0, out.length);
    return concat([n, ...out]);
  };
  const prove = doing(async () => {
    setRuled(undefined); setMade(undefined);
    const r = await p.checks.run("prove_window", all());
    if (!r.made) throw new Error(r.failed ?? r.lines.refused);
    setMade({ receipt: r.made, ms: r.ms });
    await check(r.made);
  });
  const check = async (receipt: Uint8Array) => {
    const of = rows(), r = await p.checks.run("check_window", all(), receipt);
    if (!r.ok) { setRuled(undefined); throw new Error(`Refused: this receipt does not prove a judgment of these withdrawals (${r.failed ?? r.lines.refused}).`); }
    setRuled({ rulings: r.lines.rulings!.split(" "), digests: r.lines.digests!.split(" "), ms: r.ms, of });
  };
  const again = doing(async () => { await check(made()!.receipt); return "Accepted: the receipt is for these withdrawals."; });
  const bend = doing(async () => { const b = made()!.receipt.slice(), i = b.length >> 1; b[i] = b[i]! ^ 1; await check(b); });
  const change = (at: number, to: Partial<Row>) => { setRows(rows().map((r, i) => i === at ? { ...r, ...to } : r)); setRuled(undefined); again.clear(); bend.clear(); };
  return <Panel title="A window of withdrawals, judged here" note="Four experts with MXFP4 weights, one of them for each request. The network is small and written by hand: it shows the gate at work and screens nothing real. Change a withdrawal after the proof, and the receipt no longer opens the gate.">
    <div class="scroll"><table class="window"><thead><tr><th scope="col">No.</th><th scope="col">Amount</th><th scope="col">Free balance</th><th scope="col">Recipient</th><th scope="col">Verdict</th></tr></thead><tbody>
      <For each={rows()}>{(r, i) => <tr><td>{i() + 1}</td>
        <td><input type="text" inputmode="decimal" aria-label={`Amount of withdrawal ${i() + 1}`} value={r.amount} onChange={e => change(i(), { amount: e.currentTarget.value })} /></td>
        <td><input type="text" inputmode="decimal" aria-label={`Free balance at withdrawal ${i() + 1}`} value={r.free} onChange={e => change(i(), { free: e.currentTarget.value })} /></td>
        <td><button type="button" aria-label={`Recipient of withdrawal ${i() + 1}: ${r.known ? "paid before" : "new"}`} onClick={() => change(i(), { known: !r.known })}>{r.known ? "paid before" : "new"}</button></td>
        <td data-ruling={ruled()?.rulings[i()]}>{ruled() ? word(ruled()!.rulings[i()]!) : "–"}</td></tr>}</For></tbody></table></div>
    <div class="actions"><Go of={prove} name="Judge and prove" busy="Proving…" /><Show when={made()}><Go of={again} name="Check the receipt again" quiet /><Go of={bend} name="Change one bit of it" quiet /></Show></div>
    <Show when={made()}>{m => <Facts of={[["Receipt", `${size(m().receipt.length)} for ${rows().length} withdrawals, made in ${ms(m().ms)}`], ...(ruled() ? [["Checked", "in " + ms(ruled()!.ms)] as Fact] : [])]} />}</Show>
  </Panel>;
}

type Scenario = "ordinary" | "drain";
const CASES: Record<Scenario, { amount: string; known: boolean; id: string; recipient: string; said: Verdict }> = {
  ordinary: { amount: "2", known: true, id: "0x" + "01".padStart(64, "0"), recipient: "0x" + "a1".repeat(20), said: "CLEAN" },
  drain: { amount: "900", known: false, id: "0x" + "02".padStart(64, "0"), recipient: "0x" + "a2".repeat(20), said: "SUSPICIOUS" },
};

function Recorded(p: { checks: Checks }) {
  const [pick, setPick] = createSignal<Scenario>("ordinary"), [amount, setAmount] = createSignal(CASES.ordinary.amount), [facts, setFacts] = createSignal<Fact[]>([]);
  const files = new Map<string, Promise<Uint8Array>>(), file = (n: string) => files.get(n) ?? files.set(n, artifact(n)).get(n)!;
  let model: { model: string; policy: string; bits: string } | undefined;
  const choose = (s: Scenario) => { setPick(s); setAmount(CASES[s].amount); setFacts([]); go.clear(); };
  const go = doing(async () => {
    setFacts([]);
    if (!model) {
      const r = await p.checks.run("load_model", await file("model_root.bin"));
      if (!r.ok) throw new Error(r.failed ?? r.lines.refused);
      model = { model: r.lines.model!, policy: r.lines.policy!, bits: (Math.floor(Number(r.lines.qrom_millibits) / 100) / 10).toFixed(1) };
    }
    const c = CASES[pick()], w: Withdrawal = { ...GATE, id: c.id, recipient: c.recipient, amount: wei(amount(), "Amount"), free: wei("1000", "Free balance"), newRecipient: !c.known };
    // The gate builds the claim from its own storage. The receipt has to prove that very claim.
    const digest = claimDigest(gateClaim(w, model.model, model.policy, c.said)), receipt = await file(pick() + ".evidence");
    const r = await p.checks.run("check_receipt", withdrawalBytes(w), fixed(digest, 32, "Digest"), receipt);
    if (!r.ok) throw new Error("Refused: " + (r.failed ?? r.lines.refused) + ".");
    setFacts([["The model said", word(r.lines.ruling!)], ["Checked in", ms(r.ms)], ["Receipt", size(receipt.length)], ["Claim", short(digest, 14, 8)], ["To forge it", model.bits + " bits of quantum work, by our count"]]);
    return `Accepted. The gate ${r.lines.ruling === "CLEAN" ? "pays" : "holds the withdrawal for its council"}.`;
  });
  return <Panel title="Qwen3.5-0.8B, all 24 layers" note="Two receipts recorded from earlier runs, nine minutes each to prove. The check is made here and now. A receipt is bound to its withdrawal: enter another amount and it is refused.">
    <div class="form"><Choice name="Receipt" of={[["ordinary", `2 of ${count(1000)} to a known recipient`], ["drain", `900 of ${count(1000)} to a new one`]]} value={pick()} set={choose} />
      <label class="field"><span>Amount in the gate</span><span class="box"><input type="text" inputmode="decimal" value={amount()} onInput={e => { setAmount(e.currentTarget.value); setFacts([]); go.clear(); }} /></span></label>
      <Go of={go} name="Check the receipt" busy="Checking all 24 layers…" /></div>
    <Show when={facts().length}><Facts of={facts()} /></Show>
  </Panel>;
}
