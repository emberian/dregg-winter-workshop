// SPDX-License-Identifier: AGPL-3.0-or-later
// Surface 2 — Bounties:
// Live `.zolean` `SkewRatchet` `(SLBC, SLRN)` `Word64` supercompiler jackpot,
// `< 16k`-row symbolic `AgileVerifier` cell evolution (`execDirectWordMigration`),
// interactive circuit cost/row diff (`mulRows`, `andRows`, `shiftedTerms`, `shoutLookups`),
// and live adversarial exploit refuter (`lockedPay(p*q)` ransom, wrapping `BitVec 64`, wrong-`finder` replay).
import { For, Match, Show, Switch, createMemo, createResource, createSignal } from "solid-js";
import type { Contract, Evolving, Judged } from "../../wallet-ext/src/node";
import { hex, unhex } from "../../wallet-ext/src/wire";
import type { Chain } from "../chain";
import { base58, count, said, size, sol } from "../format";
import { lens } from "../lens";
import type { Session } from "../session";
import {
  AgentIntentHook,
  Badge,
  ByteFlipperVerifier,
  Copy,
  Facts,
  Go,
  Outcome,
  Panel,
  Plate,
  Plates,
  PrivacyShutter,
  TheoremChip,
  doing,
} from "../ui";

// --- Interactive SkewRatchet `(SLBC, SLRN)` Word64 Supercompiler & Adversarial Exploit Lab ---

type CandidateSpec = {
  id: string;
  title: string;
  tag: string;
  kind: "valid" | "adversarial";
  mulRows: number;
  andRows: number;
  shiftedTerms: number;
  shoutLookups: number;
  wcetSteps: number;
  migrationLayout: string;
  verdictTitle: string;
  refusalClause: string;
  theorem: string;
  leanPath: string;
};

const BASELINE_SPEC = {
  title: "Baseline Boxed GF(2^192) Word64 Kernel (In Force)",
  mulRows: 18_432,
  andRows: 12_288,
  shiftedTerms: 9_600,
  shoutLookups: 4_096,
  wcetSteps: 28_500,
};

const CANDIDATES: readonly CandidateSpec[] = [
  {
    id: "soa3-gf192",
    title: "Strip-Mined 3-Lane Packed SoA GF(2^192) (flagship_vjeux_soa3GF192)",
    tag: "Valid Improvement",
    kind: "valid",
    mulRows: 8_192,
    andRows: 5_376,
    shiftedTerms: 4_096,
    shoutLookups: 1_536,
    wcetSteps: 11_900,
    migrationLayout: "Boxed → 3-Lane Packed SoA (execDirectWordMigration, StepObs-silent)",
    verdictTitle: "Recorded Corpus Pass · Admitted by Lean Kernel Spec",
    refusalClause: "Recorded specimen: ReifiedSkewRatchetCert Type-level witness realizer preserves FloorLiveCert Pocket Exit.",
    theorem: "flagship_vjeux_soa3GF192_end_to_end",
    leanPath: "panzk/lean/PanZk/ZkLean/UpgradeFloor.lean",
  },
  {
    id: "agile-16k",
    title: "Symbolic <16k-Row AgileVerifier (M1 InhabitedProp + SharedCert LRAT)",
    tag: "Valid Verifier Upgrade",
    kind: "valid",
    mulRows: 7_424,
    andRows: 4_608,
    shiftedTerms: 2_560,
    shoutLookups: 1_024,
    wcetSteps: 14_848,
    migrationLayout: "Hash-Chain → Routed Merkle + DRGLINK/BUS/v1 LRAT/PAC (<16k total rows)",
    verdictTitle: "Admitted · Verifier Swapped Live (< 15,616 total rows < 16,384 cap)",
    refusalClause: "M1 InhabitedProp erasure + SharedCert verified; 0 owner signature required for strict Pareto step drop.",
    theorem: "AdmitsVerifier.agile_chain_sound",
    leanPath: "panzk/lean/PanZk/ZkLean/AgileVerifier.lean",
  },
  {
    id: "ransom-pq",
    title: "Adversarial #1: lockedPay(p * q) Factorization Witness Ransom",
    tag: "Exploit Refuted",
    kind: "adversarial",
    mulRows: 4_096,
    andRows: 2_048,
    shiftedTerms: 1_024,
    shoutLookups: 512,
    wcetSteps: 9_999_999_999,
    migrationLayout: "Prop-truncated ∃ factor witness (demands 128-bit prime factor p of N = p·q to exit!)",
    verdictTitle: "REFUSED · Witness-Ransom Attack Blocked (ReifiedSkewRatchetCert)",
    refusalClause:
      "Prop-existential `∃ w` rejected! Reified Type-level realizer `pullWit : OldWit → NewWit` failed syntactic WCET bound (trial division > 65,536 steps).",
    theorem: "composite_trial_division_ransom_rejected",
    leanPath: "panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean",
  },
  {
    id: "wrap-bv64",
    title: "Adversarial #2: Wrapping BitVec 64 Carry-Elision Bug",
    tag: "Exploit Refuted",
    kind: "adversarial",
    mulRows: 6_144,
    andRows: 3_072,
    shiftedTerms: 2_048,
    shoutLookups: 512,
    wcetSteps: 9_200,
    migrationLayout: "Elides high-limb overflow guard on Word64 addition `a + b`",
    verdictTitle: "REFUSED · Wrapping BitVec 64 Counterexample Found",
    refusalClause:
      "Equivalence proof `SlabCall.Circuit.runOkFast(slbc, slrn)` failed at `a = 0xFFFF_FFFF_FFFF_FFFF, b = 1`: candidate wraps to `0` while floor requires saturation refusal.",
    theorem: "ParetoRatchetFloor.Within_new_old",
    leanPath: "panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean",
  },
  {
    id: "wrong-finder",
    title: "Adversarial #3: Mempool Front-Runner Replay (Wrong `finder` Binding)",
    tag: "Exploit Refuted",
    kind: "adversarial",
    mulRows: 8_192,
    andRows: 5_376,
    shiftedTerms: 4_096,
    shoutLookups: 1_536,
    wcetSteps: 11_900,
    migrationLayout: "Copies valid `.zolean` certificate from mempool and substitutes attacker payout key `finder'`",
    verdictTitle: "REFUSED · The certificate names another `finder`",
    refusalClause:
      "The goal hash of the certificate binds `finder = 0x91a4…c802`; a replayed submission with `finder' = 0xdead…beef` fails `goal_expr_hash` check.",
    theorem: "HolographicEnv.finder_goal_bound",
    leanPath: "panzk/lean/PanZk/ZkLean/HolographicEnv.lean",
  },
];

function SkewRatchetLab() {
  const [selectedId, setSelectedId] = createSignal<string>(CANDIDATES[0]!.id);
  const REWARD_PER_ROW_LAMPORTS = 250_000n; // 0.00025 SOL per constraint row saved
  const JACKPOT_CAP_LAMPORTS = 12_500_000_000n; // 12.5 SOL pool

  const spec = createMemo(() => CANDIDATES.find(c => c.id === selectedId()) ?? CANDIDATES[0]!);
  const totalBaseRows = () =>
    BASELINE_SPEC.mulRows + BASELINE_SPEC.andRows + BASELINE_SPEC.shiftedTerms + BASELINE_SPEC.shoutLookups;
  const totalCandRows = () => {
    const s = spec();
    return s.mulRows + s.andRows + s.shiftedTerms + s.shoutLookups;
  };
  const savedRows = () => Math.max(0, totalBaseRows() - totalCandRows());
  const jackpotPayout = () => {
    if (spec().kind !== "valid") return 0n;
    const raw = BigInt(savedRows()) * REWARD_PER_ROW_LAMPORTS;
    return raw < JACKPOT_CAP_LAMPORTS ? raw : JACKPOT_CAP_LAMPORTS;
  };

  return (
    <>
      <Plates label="Supercompiler bounty jackpot telemetry">
        <Plate
          label="Jackpot Pool"
          value={sol(JACKPOT_CAP_LAMPORTS)}
          sub="0.00025 SOL / row saved · Trustless payout"
        />
        <Plate
          label="Baseline Rows"
          value={`${count(totalBaseRows())} rows`}
          sub={`${count(BASELINE_SPEC.mulRows)} mul · ${count(BASELINE_SPEC.andRows)} and`}
        />
        <Plate
          label="Candidate Rows"
          value={`${count(totalCandRows())} rows`}
          sub={spec().kind === "valid" ? `−${count(savedRows())} rows (−${((savedRows() / totalBaseRows()) * 100).toFixed(1)}%)` : "Rejected by kernel"}
          state={spec().kind === "valid" ? "ok" : "down"}
        />
        <Plate
          label="Instant Prize"
          value={spec().kind === "valid" ? sol(jackpotPayout()) : "0 SOL (Refused)"}
          sub={spec().kind === "valid" ? "Paid to the finder it names" : "Principal & floor untouched"}
          state={spec().kind === "valid" ? "ok" : "down"}
        />
      </Plates>

      <div class="columns">
        <Panel
          title=".zolean SkewRatchet (SLBC, SLRN) Word64 Supercompiler & Exploit Refuter"
          class="wide"
          side={<Badge kind={spec().kind === "valid" ? "ok" : "bad"}>{spec().tag}</Badge>}
        >
          <div class="form">
            <div class="bn-seg" role="group" aria-label="Candidate submission">
              <For each={CANDIDATES}>
                {c => (
                  <button
                    type="button"
                    aria-pressed={selectedId() === c.id}
                    onClick={() => setSelectedId(c.id)}
                  >
                    {c.kind === "valid" ? `✓ ${c.id}` : `✕ ${c.id}`}
                  </button>
                )}
              </For>
            </div>

            <h3>{spec().title}</h3>

            <div class="scroll">
              <table aria-label="Circuit row cost diff">
                <thead>
                  <tr>
                    <th>(SLBC, SLRN) Cost Metric</th>
                    <th class="n">In Force</th>
                    <th class="n">Candidate</th>
                    <th class="n">Delta</th>
                  </tr>
                </thead>
                <tbody>
                  <tr>
                    <td>
                      <code>mulRows</code> (GF(2) / Word64 multipliers)
                    </td>
                    <td class="n">{count(BASELINE_SPEC.mulRows)}</td>
                    <td class="n">{count(spec().mulRows)}</td>
                    <td class="n" data-tone="good">
                      −{count(BASELINE_SPEC.mulRows - spec().mulRows)}
                    </td>
                  </tr>
                  <tr>
                    <td>
                      <code>andRows</code> (Bitwise AND / carry gates)
                    </td>
                    <td class="n">{count(BASELINE_SPEC.andRows)}</td>
                    <td class="n">{count(spec().andRows)}</td>
                    <td class="n" data-tone="good">
                      −{count(BASELINE_SPEC.andRows - spec().andRows)}
                    </td>
                  </tr>
                  <tr>
                    <td>
                      <code>shiftedTerms</code> (Linear shifted wires)
                    </td>
                    <td class="n">{count(BASELINE_SPEC.shiftedTerms)}</td>
                    <td class="n">{count(spec().shiftedTerms)}</td>
                    <td class="n" data-tone="good">
                      −{count(BASELINE_SPEC.shiftedTerms - spec().shiftedTerms)}
                    </td>
                  </tr>
                  <tr>
                    <td>
                      <code>shoutLookups</code> (Shout one-hot table reads)
                    </td>
                    <td class="n">{count(BASELINE_SPEC.shoutLookups)}</td>
                    <td class="n">{count(spec().shoutLookups)}</td>
                    <td class="n" data-tone="good">
                      −{count(BASELINE_SPEC.shoutLookups - spec().shoutLookups)}
                    </td>
                  </tr>
                  <tr data-bad={spec().wcetSteps > 65_536 ? "" : undefined}>
                    <td>
                      <code>pullWit</code> Realizer WCET Bound (<code>≤ 65,536</code>)
                    </td>
                    <td class="n">{count(BASELINE_SPEC.wcetSteps)}</td>
                    <td class="n">{count(spec().wcetSteps)}</td>
                    <td class="n">{spec().wcetSteps <= BASELINE_SPEC.wcetSteps ? `−${count(BASELINE_SPEC.wcetSteps - spec().wcetSteps)}` : "OVER CAP"}</td>
                  </tr>
                </tbody>
              </table>
            </div>

            <Switch>
              <Match when={spec().kind === "valid"}>
                <div class="bn-accept" role="status">
                  <strong>{spec().verdictTitle}</strong>
                  <span>{spec().refusalClause}</span>
                  <small>
                    Migration: <code>{spec().migrationLayout}</code> · Kernel rule: <code>{spec().theorem}</code>
                  </small>
                </div>
              </Match>
              <Match when={true}>
                <div class="bn-refusal" role="alert">
                  <strong>{spec().verdictTitle}</strong>
                  <span>{spec().refusalClause}</span>
                  <small>
                    Attempted: <code>{spec().migrationLayout}</code> · Caught by: <code>{spec().theorem}</code>
                  </small>
                </div>
              </Match>
            </Switch>
          </div>
        </Panel>

        <div class="stack">
          <Panel title="Representation-Changing Migration Spec" side={<Badge kind="browser">Recorded Corpus · &lt;16k-Row Spec</Badge>}>
            <Facts
              of={[
                ["Witness realizer", "Type-level ReifiedSkewRatchetCert (0 Prop ∃ ransom)"],
                ["Direct migration", "execDirectWordMigration (C_old → C_new, A erased)"],
                ["Pocket Exit law", "selectivePocketBarrier_leaves_frame_idle"],
                ["Copied by somebody else", "The certificate names who is paid, so a copy pays the finder"],
              ]}
            />
          </Panel>

          <Show when={lens() !== "trade"}>
            <Panel title="Mechanized Lean 4.37.1 Theorems" side={<Badge kind="browser">0 Mathlib · 0 Choice</Badge>}>
              <div class="theorem-chips">
                <TheoremChip name="steps_ratchets" path="panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean" />
                <TheoremChip name="pay_within" path="panzk/lean/PanZk/ZkLean/ParetoRatchetFloor.lean" />
                <TheoremChip name="AdmitsVerifier" path="panzk/lean/PanZk/ZkLean/AgileVerifier.lean" />
              </div>
            </Panel>
          </Show>
        </div>
      </div>

      <Show when={lens() === "verify"}>
        <Panel title="Interactive .zolean Certificate Byte-Flipper Refuter" side={<Badge kind="browser">Kernel Verifier</Badge>}>
          <ByteFlipperVerifier initialKind="zolean_ratchet" compact />
        </Panel>
      </Show>

      <Show when={lens() === "wire"}>
        <PrivacyShutter
          yourTitle="Finder's Local Submission (Before Batch Seal)"
          wireTitle="What the Network Gets"
          yourFacts={[
            ["Candidate artifact", `${spec().id}.slbc + ${spec().id}.slrn (${count(totalCandRows())} rows)`],
            ["Finder payout key", "0x91a4e7c2…b308 (bound inside .zolean goal hash)"],
            ["Expected prize", sol(jackpotPayout())],
          ]}
          wireFacts={[
            ["Sent as", "The circuit and its certificate, in the open"],
            ["Circuit visible before the batch?", "Yes, to the node that takes it. This network opens no sealed envelopes yet"],
            ["Replay under attacker key?", "Impossible: goal_expr_hash commits to finder"],
          ]}
        />
        <AgentIntentHook
          intent="solana2.bounty.submit_skew_ratchet"
          schema={{
            type: "object",
            required: ["candidateId", "totalRows"],
            properties: {
              candidateId: { type: "string", const: spec().id },
              totalRows: { type: "integer", const: totalCandRows() },
            },
          }}
          cli={`solana-squared bounty improve --network net/network.toml --contract <address> --key me.seed --offers offers.json --name ${spec().id}`}
          sdk={`await session.act(l => l.improve(contractAddr, { circuit, cost: ${BigInt(totalCandRows())}n, certificate }));`}
        />
      </Show>
    </>
  );
}

// --- Live Node Contracts & AgileVerifier Accounts (when connected to a running node) ---

type Circuit = { circuit: string; rows: number; cost: string; steps: string; reads: string };
type Offer = Circuit & { name: string; certificate: string };
type Offers = { unit: number; count: number; genesis: Offer; offers: Offer[] };

const FILES = "contracts/";
const SAYS: Record<string, [title: string, what: string]> = {
  "two-rows": ["The same payment in two rows", "Pays 10 units twice. Its certificate is about the circuit in four rows."],
  "one-row": ["The same payment in one row", "Pays 20 units once. Its certificate is about the circuit in two rows."],
  "four-rows": ["Back to four rows", "Does the same for more. Its certificate proves that much, and leaves out the costs."],
  "one-lamport-over": ["Up to one lamport more", "Can pay 20,000,001 lamports. Its certificate is genuine, for a contract with a higher limit."],
  "never-pays": ["A circuit that never pays", "Cheaper than any other, and nothing satisfies it: the principal could never leave. It comes with the certificate of the two rows."],
};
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
const rows = (c: { rows: string | number }) => String(c.rows) === "1" ? "one row" : count(BigInt(c.rows)) + " rows";
const prizeOf = (c: Contract, next: Circuit): bigint => {
  const saved = BigInt(c.cost) - BigInt(next.cost), whole = saved > 0n ? saved * BigInt(c.reward) : 0n;
  return whole < BigInt(c.bounty) ? whole : BigInt(c.bounty);
};

const asked = async (): Promise<Offers> => {
  const r = await fetch(FILES + "offers.json");
  if (!r.ok || !r.headers.get("content-type")?.includes("json")) throw new Error("No local contract offers bundle.");
  return (await r.json()) as Offers;
};
const files = new Map<string, Promise<string>>();
const certificate = (name: string): Promise<string> => {
  const had =
    files.get(name) ??
    fetch(FILES + name).then(async r => {
      if (!r.ok) throw new Error("The certificate did not load.");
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
      <table class="plain-table">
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
                <td>{p.asks[o.name] ?? o.name}</td>
                <td class="mono">{o.name}</td>
                <td>{o.holds === null ? (p.v.taken ? o.shown : "Not proved") : (o.holds ? "Yes: " : "No: ") + o.shown}</td>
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
  const prize = () => prizeOf(p.contract, p.offer);
  const said_ = () => { const v = verdict(); return v?.of === p.contract.address + p.contract.circuit ? v : undefined; };
  const check = doing(async () => {
    const cert = await certificate(p.offer.certificate), of = p.contract.address + p.contract.circuit, from = performance.now();
    const v = await chain.node().judge(p.contract.address, p.offer.circuit, cert);
    setVerdict({ ...v, of, ms: performance.now() - from, bytes: cert.length / 2 });
  });
  const claim = doing(async () => {
    const cert = await certificate(p.offer.certificate), won = prize();
    if (!session.me()) await session.start("new");
    if (chain.network()!.oneTime && !session.view()?.account) await session.act(l => l.open());
    await session.act(l => l.improve(p.contract.address, { circuit: p.offer.circuit, cost: BigInt(p.offer.cost), certificate: cert }));
    return `${sol(won)} is in your account, and the contract runs on ${rows(p.offer)}.`;
  });
  return (
    <li class="step">
      <h3>{SAYS[p.offer.name]?.[0] ?? p.offer.name}</h3>
      <p class="note">{SAYS[p.offer.name]?.[1]}</p>
      <p class="quote">
        {count(BigInt(p.offer.cost))} constraint rows, where the contract has {count(BigInt(p.contract.cost))}.
      </p>
      <div class="actions">
        <Go of={check} name="Ask the contract" busy="Checking certificate…" quiet />
        <Show when={said_()?.taken}>
          <Go of={claim} name={`Put it in force for ${sol(prize())}`} busy="Sending…" />
        </Show>
      </div>
      <Show when={!said_()?.taken}>
        <Outcome of={claim} />
      </Show>
      <Show when={said_()}>
        {v => <Answer v={v()} taken="The contract would take it." not="The contract does not take it." asks={ASKS} who="The circuit has to" />}
      </Show>
    </li>
  );
}

type Program = { name: string; bytes: string; steps: string; rounds: number; certificate: string };
type Way = { from: string; to: string; by: string; certificate: string };
type Programs = { statements: string; verifiers: Program[]; backdoors: Program[]; moves: Way[]; improvements: Way[] };
const programs = async (): Promise<Programs> => {
  const r = await fetch(FILES + "verifiers.json");
  if (!r.ok || !r.headers.get("content-type")?.includes("json")) throw new Error("No local verifiers bundle.");
  return (await r.json()) as Programs;
};

const VERIFIERS: Record<string, [title: string, layout: string, how: string]> = {
  chain: ["Chain of hashes", "One hash inside another", "Opens the whole state and checks each balance and the key by itself."],
  tree: ["Merkle tree", "A tree, with the key beside the two balances", "The state is written another way, in a tree. The checks are the same."],
  rounds: ["Two-round protocol", "The same tree", "Two random challenges check both balances with one equation."],
};
const DOORS: Record<string, [title: string, what: string]> = {
  "never-exits": ["Locks the money in", "Accepts no step at all: violates FireExit liveness."],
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
          <Go of={check} name={p.door ? "Try to install it" : "Check it"} busy="Checking…" quiet />
        </Show>
        <Show when={!p.door && said_()?.taken && p.cell && prize() > 0n}>
          <Go of={put} name={`Put it in force for ${sol(prize())}`} busy="Sending…" />
        </Show>
      </div>
      <Show when={said_()}>
        {v => <Answer v={v()} taken="The account would take it." not="The account refuses it." asks={OWES} who="The verifier has to show that it" />}
      </Show>
    </li>
  );
}

function LiveNodeContracts(p: { chain: Chain; session: Session; at: string }) {
  const [offers] = createResource(() => asked().then(o => ({ o }), e => ({ why: said(e) })));
  const [progs] = createResource(() => programs().then(o => ({ o }), e => ({ why: said(e) })));
  const contracts = () => p.chain.state()?.contracts ?? [];
  const cells = () => p.chain.state()?.cells ?? [];
  const here = createMemo<Contract | undefined>(() =>
    contracts().find(c => c.address === p.at) ??
    contracts().reduce<Contract | undefined>((most, c) => (most && BigInt(most.bounty) >= BigInt(c.bounty) ? most : c), undefined),
  );
  const cell = createMemo(() => cells().find(c => c.address === p.at) ?? cells().find(c => c.bounty !== "0") ?? cells().at(-1));

  return (
    <>
      <Show when={here()}>
        {c => (
          <div class="columns">
            <Panel title="On-Chain Pareto Bounty Contract" side={<Copy text={base58(c().address)} what="the contract's address" />}>
              <Facts
                of={[
                  ["Bounty left", sol(c().bounty)],
                  ["Reward per row saved", sol(c().reward)],
                  ["Protected principal", sol(c().principal)],
                  ["Active rows / gates", `${count(BigInt(c().cost))} rows · ${count(BigInt(c().steps))} gates`],
                ]}
              />
              <pre class="more">{gates(c().circuit).join("\n")}</pre>
            </Panel>
            <Panel title="Submit Live Certificate to Node" side={<Badge kind="live">Live Node Contract</Badge>}>
              <Show when={offers.latest && "o" in offers.latest ? offers.latest.o : undefined} fallback={<p class="empty">Loading compiled offers…</p>}>
                {o => (
                  <ul class="rows-plain">
                    <For each={o().offers}>{x => <OfferRow chain={p.chain} session={p.session} contract={c()} offer={x} />}</For>
                  </ul>
                )}
              </Show>
            </Panel>
          </div>
        )}
      </Show>

      <Show when={cell() && progs.latest && "o" in progs.latest ? progs.latest.o : undefined}>
        {o => (
          <div class="columns">
            <Panel title="Live AgileVerifier Cell Upgrades" side={<Badge kind="live">Live Node Cell</Badge>}>
              <ul class="rows-plain">
                <For each={o().verifiers}>{x => <VerifierRow chain={p.chain} session={p.session} cell={cell()} of={x} all={o()} />}</For>
              </ul>
            </Panel>
            <Panel title="Live Backdoor Refutation Suite">
              <ul class="rows-plain">
                <For each={o().backdoors}>{x => <VerifierRow chain={p.chain} session={p.session} cell={cell()} of={x} all={o()} door />}</For>
              </ul>
            </Panel>
          </div>
        )}
      </Show>
    </>
  );
}

export function Optimize(p: { chain: Chain; session: Session; at: string }) {
  return (
    <div class="bn">
      <div class="lens-head">
        <div>
          <h1>Bounties &amp; Proof-Upgraded Verifiers</h1>
          <Show when={lens() !== "trade"}>
            <p class="lead">
              Permissionless <code>.zolean</code> <code>SkewRatchet</code> <code>(SLBC, SLRN)</code> supercompiler jackpots and{" "}
              <code>&lt; 16k</code>-row <code>AgileVerifier</code> evolution.
            </p>
          </Show>
        </div>
        <Badge kind="browser">Recorded Supercompiler Corpus</Badge>
      </div>
      <SkewRatchetLab />
      <Show when={(p.chain.state()?.contracts?.length ?? 0) + (p.chain.state()?.cells?.length ?? 0) > 0}>
        <LiveNodeContracts chain={p.chain} session={p.session} at={p.at} />
      </Show>
    </div>
  );
}
