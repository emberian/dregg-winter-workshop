// Interchain: the recorded SOL <-> ETH journeys of flows/interchain.ts drawn
// from their records, hop by hop, each with what it rested on, and the checks
// this browser can run on the evidence: the Osaka history verifier
// (dregg_history.wasm) and the finality captures (dregg_finality.wasm).
// The hop annotations below are read from the record bodies and limits and
// from Manual chapters 10 and 20; they add no numbers of their own.
import { badge, busy, claims, deeper, facts, h, key, plate, short, turnLog, type Plate } from "../bench";
import { interchain } from "../flows/interchain";
import type { Run, Step } from "../flows/model";
import { cases } from "../flows/recovery";
import { captures, reading, type Anchor, type Capture } from "../flows/finality/checks";

type Chain = "sol" | "eth";
const chainName: Record<Chain, string> = { sol: "Solana", eth: "Ethereum" };
const chainHost: Record<Chain, string> = { sol: "LiteSVM bank", eth: "Osaka Anvil" };

/** Which rack of checks a hop's "check here" line runs. */
type RackId = "history" | "gap" | "escrow" | "mainnet" | "sepolia" | "bank";
type Rest = { kind: "run" | "here" | "trusted" | "model"; text: string; rack?: RackId };
/** Where a hop happens: on one chain, or off chain between the two. */
type Hop = { on: Chain | "message"; evidence?: { from: Chain; label: string }; rests: Rest[] };
const restLabel: Record<Rest["kind"], string> = { run: "Checked in the run", here: "Check here", trusted: "Trusted", model: "Lean model" };

const exclusive: Rest = { kind: "model", text: "For one order and one admitted history, a timely fill and a post-expiry gap cannot both be accepted (ResumedSettlement.exclusive_after_restart). Its chain is an abstract record, not decoded from the code." };
const reservation: Hop = { on: "sol", rests: [
  { kind: "run", text: "The payer checked the named recipient, ETH vault and minimum against the 596-byte order; the recipient’s browser checked the funded order." },
  { kind: "trusted", text: "The local Solana bank and a simulated wallet key." },
] };

const hops: Record<string, Hop[]> = {
  "sol-eth-paid": [
    reservation,
    { on: "eth", rests: [
      { kind: "run", text: "The vault took the deposit on local Osaka; the next block published the vault’s new record." },
      { kind: "trusted", text: "Execution of the local Osaka chain." },
    ] },
    { on: "sol", evidence: { from: "eth", label: "64 blocks" }, rests: [
      { kind: "run", text: "The Solana program walked 64 parent links back to publication and checked the deposit and publication receipts." },
      { kind: "here", rack: "history", text: "The same walk on a separate Osaka capture, verified by the Rust reader in this browser." },
      { kind: "here", rack: "escrow", text: "A signed checkpoint followed through a vault receipt to a solver payment, on a private test committee." },
      { kind: "trusted", text: "The Ethereum checkpoint the test supplied: it selects the history and stands for its execution and finality." },
      { kind: "here", rack: "mainnet", text: "What checking such a checkpoint takes: sync-committee signatures to a finalized block, on a recorded mainnet capture." },
    ] },
    { on: "sol", rests: [
      { kind: "run", text: "Paid once: resubmitting all the evidence moved nothing more." },
      exclusive,
      { kind: "trusted", text: "The local Solana bank." },
    ] },
    { on: "message", rests: [
      { kind: "run", text: "A fresh browser rebuilt the 1,588-byte opening from the settled reservation and the order, without reading Ethereum history." },
      { kind: "run", text: "The opening alone gives no spending key; the wallet key does (Manual §10)." },
    ] },
    { on: "eth", rests: [
      { kind: "run", text: "The recipient proved ownership of the note to the original vault, which paid out; the five earlier deposits stayed." },
      { kind: "trusted", text: "The simulated wallet key and local Osaka execution." },
    ] },
  ],
  "sol-eth-refund": [
    reservation,
    { on: "sol", rests: [
      { kind: "run", text: "A deadline alone moved nothing. A timer cannot prove that no payment happened." },
    ] },
    { on: "sol", evidence: { from: "eth", label: "vault records" }, rests: [
      { kind: "run", text: "The program walked 64 links from this history’s checkpoint and found the order’s entry absent after expiry." },
      { kind: "here", rack: "gap", text: "A separate Osaka capture: positive evidence of an empty order slot, verified by the Rust reader here." },
      { kind: "trusted", text: "The Ethereum checkpoint the test supplied. A missing archive or checkpoint leaves the order pending." },
      { kind: "here", rack: "mainnet", text: "What checking such a checkpoint takes, on a recorded mainnet capture." },
    ] },
    { on: "sol", rests: [
      { kind: "run", text: "The reservation could pay no one else and kept its rent." },
      exclusive,
      { kind: "trusted", text: "The local Solana bank." },
    ] },
  ],
  "eth-sol-paid": [
    { on: "message", rests: [
      { kind: "run", text: "A 169-byte invoice made in Chrome, signed by a separate billing service and sent encrypted." },
      { kind: "trusted", text: "The billing signer, for what it offered." },
    ] },
    { on: "eth", rests: [
      { kind: "run", text: "After the wallet closed, a fresh process checked the encrypted order, deadline and adapter pin against the escrow." },
      { kind: "trusted", text: "A test price and the local Osaka chain." },
    ] },
    { on: "sol", rests: [
      { kind: "run", text: "The standby checked the funded order and derived the outcome address itself before paying the invoice." },
      { kind: "trusted", text: "The local Solana bank." },
    ] },
    { on: "eth", evidence: { from: "sol", label: "Solana outcome" }, rests: [
      { kind: "run", text: "The contract checked the Solana payment under the bank checkpoint and paid the standby it named." },
      { kind: "here", rack: "bank", text: "The same kind of evidence from a private Agave run: two frozen banks, one voter, the settlement records." },
      { kind: "trusted", text: "The Solana bank checkpoint the test supplied." },
    ] },
    { on: "sol", rests: [
      { kind: "run", text: "After browser storage was cleared, the same virtual passkey reopened the wallet." },
      { kind: "trusted", text: "The virtual authenticator stayed attached: recovery after device loss is untested." },
    ] },
  ],
  "eth-sol-refund": [
    { on: "eth", rests: [
      { kind: "run", text: "The wallet closed before the funding receipt and recovered the order from its encrypted book." },
    ] },
    { on: "eth", evidence: { from: "sol", label: "expiry outcome" }, rests: [
      { kind: "run", text: "A committed expiry on Solana is positive evidence that no fill happened; a relay proved it to the ETH contract." },
      { kind: "here", rack: "bank", text: "Expiry records of this kind, read from two frozen banks of a private Agave run." },
      { kind: "trusted", text: "The Solana checkpoint the test supplied." },
    ] },
    { on: "eth", rests: [
      { kind: "run", text: "Finalization moved the ETH to an intermediate contract. The payer was still owed it." },
    ] },
    { on: "eth", rests: [
      { kind: "run", text: "The reopened wallet found the uncollected refund and prepared the exact call; anyone may submit it." },
    ] },
    { on: "eth", rests: [
      { kind: "run", text: "A fresh process read the same order and recorded Refunded without paying again." },
      { kind: "trusted", text: "The payment book and its backup shared one filesystem." },
    ] },
  ],
};

// Actor roles on each chain, by direction. The solver holds an account on both.
const roles: Record<Chain, string[][]> = {
  sol: [["SOL wallet"], ["reservation"], ["payout account", "ETH inventory"], ["vault note"]],
  eth: [["ETH wallet"], ["vault + adapter"], ["SOL inventory", "payout address"], ["passkey wallet"]],
};
const origin = (run: Run): Chain => run.id.startsWith("eth-") ? "eth" : "sol";
const other = (c: Chain): Chain => c === "sol" ? "eth" : "sol";
const solver = 2, recipient = 3;
function home(run: Run, actor: number): Chain[] {
  const from = origin(run), to = other(from);
  if (actor === solver) return ["sol", "eth"];
  return [actor === recipient ? to : from];
}
function laneOf(run: Run, actor: number, hop: Hop, end: number): Chain {
  const lanes = home(run, actor);
  if (lanes.length === 1) return lanes[0]!;
  if (hop.on !== "message") return hop.on;
  return other(home(run, end)[0]!);
}

const NS = "http://www.w3.org/2000/svg";
function s<K extends keyof SVGElementTagNameMap>(tag: K, attrs: Record<string, string | number | undefined> = {}, ...kids: (Node | string)[]): SVGElementTagNameMap[K] {
  const el = document.createElementNS(NS, tag);
  for (const [k, v] of Object.entries(attrs)) if (v !== undefined) el.setAttribute(k, String(v));
  el.append(...kids);
  return el;
}
const f = (n: number) => Math.round(n * 10) / 10;

type Drawn = { group: SVGGElement; ghost?: SVGGElement; tick: SVGGElement };

/** The two-lane journey diagram. Rebuilt from the record at the measured width. */
function diagram(run: Run, plan: Hop[], select: (i: number) => void) {
  const svg = s("svg", { class: "ic-svg", role: "img" });
  const drawn: Drawn[] = [];
  let width = 0;
  function draw(w: number) {
    width = w;
    const narrow = w < 560;
    const laneH = narrow ? 150 : 136, seam = narrow ? 58 : 66, H = laneH * 2 + seam;
    const gutter = 28, padR = 6, colW = (w - gutter - padR) / 4;
    const chipW = Math.min(colW - 12, 156), chipH = narrow ? 28 : 38;
    const cx = (i: number) => gutter + colW * (i + 0.5);
    const top = (c: Chain) => c === "sol" ? 0 : laneH + seam;
    const ny = (c: Chain) => c === "sol" ? laneH - 32 : laneH + seam + 32;
    const away = (c: Chain) => c === "sol" ? -1 : 1;
    const edge = (c: Chain, side: "seam" | "away") => ny(c) + (side === "away" ? away(c) : -away(c)) * chipH / 2;
    svg.setAttribute("viewBox", `0 0 ${f(w)} ${H}`);
    svg.setAttribute("height", String(H));
    svg.setAttribute("aria-label", `${run.name}: ${run.steps.length} hops between Solana and Ethereum`);
    const kids: SVGElement[] = [];
    for (const c of ["sol", "eth"] as Chain[]) {
      const y = top(c);
      kids.push(s("rect", { class: "ic-lane", "data-chain": c, x: 0, y, width: f(w), height: laneH, rx: 8 }));
      kids.push(s("text", { class: "ic-lane-name", transform: `translate(18 ${y + laneH / 2}) rotate(-90)` }, chainName[c].toUpperCase()));
      kids.push(s("text", { class: "ic-lane-host", x: f(w - 10), y: c === "sol" ? y + 17 : y + laneH - 9 }, chainHost[c] + " · local"));
    }
    kids.push(s("text", { class: "ic-seam", x: gutter + 2, y: laneH + seam / 2 + 4 }, narrow ? "" : "between chains"));
    // The solver is one party with an account on each chain.
    kids.push(s("path", { class: "ic-tie", d: `M${f(cx(solver))} ${edge("sol", "seam")}V${edge("eth", "seam")}` }));
    for (let a = 0; a < 4; a++) for (const c of home(run, a)) {
      const x = cx(a), y = ny(c);
      const role = (roles[origin(run)][a] ?? [])[home(run, a).length > 1 ? (c === "sol" ? 0 : 1) : 0] ?? "";
      const chip = s("g", { class: "ic-node", "data-actor": a });
      chip.append(s("rect", { x: f(x - chipW / 2), y: y - chipH / 2, width: f(chipW), height: chipH, rx: 6 }));
      if (narrow) chip.append(s("text", { x: f(x), y: y + 4 }, interchain.actors[a]!));
      else chip.append(s("text", { x: f(x), y: y - 2 }, interchain.actors[a]!), s("text", { class: "ic-role", x: f(x), y: y + 12 }, role));
      kids.push(chip);
    }
    // Same-lane arcs stack outward when they overlap an earlier arc.
    const spans: { lane: Chain; lo: number; hi: number; level: number }[] = [];
    const loops = new Map<string, number>();
    drawn.length = 0;
    plan.forEach((hop, i) => {
      const step = run.steps[i]!;
      const la = laneOf(run, step.from, hop, step.to), lb = laneOf(run, step.to, hop, step.from);
      const xa = cx(step.from), xb = cx(step.to);
      let d: string, bx: number, by: number, tip: [number, number, number, number];
      if (step.from === step.to) {
        const level = loops.get(step.from + la) ?? 0;
        loops.set(step.from + la, level + 1);
        const y0 = edge(la, "away"), k = (narrow ? 36 : 40) + level * (narrow ? 22 : 19), spread = (narrow ? 10 : 14) + level * 7;
        const c1 = y0 + away(la) * k * 1.33;
        d = `M${f(xa - spread)} ${y0}C${f(xa - spread - 20)} ${f(c1)} ${f(xa + spread + 20)} ${f(c1)} ${f(xa + spread)} ${y0}`;
        bx = xa; by = y0 + away(la) * k;
        tip = [xa + spread + 20, c1, xa + spread, y0];
      } else if (la === lb) {
        const lo = Math.min(xa, xb), hi = Math.max(xa, xb);
        const level = spans.filter(o => o.lane === la && o.lo < hi && lo < o.hi).reduce((m, o) => Math.max(m, o.level + 1), 0);
        spans.push({ lane: la, lo, hi, level });
        const sign = xb > xa ? 1 : -1, inset = chipW * 0.3;
        const x1 = xa + sign * inset, x2 = xb - sign * inset;
        const y0 = edge(la, "away"), k = (narrow ? 24 : 28) + Math.min(level, 2) * (narrow ? 22 : 17);
        const c1 = y0 + away(la) * k * 1.33;
        d = `M${f(x1)} ${y0}C${f(x1)} ${f(c1)} ${f(x2)} ${f(c1)} ${f(x2)} ${y0}`;
        bx = (x1 + x2) / 2; by = y0 + away(la) * k;
        tip = [x2, c1, x2, y0];
      } else {
        const sign = xb > xa ? 1 : xb < xa ? -1 : 0, inset = chipW * 0.22;
        const x1 = xa + sign * inset, x2 = xb - sign * inset;
        const y1 = edge(la, "seam"), y2 = edge(lb, "seam"), mid = (y1 + y2) / 2;
        d = `M${f(x1)} ${y1}C${f(x1)} ${mid} ${f(x2)} ${mid} ${f(x2)} ${y2}`;
        bx = (x1 + x2) / 2; by = mid;
        tip = [x2, mid, x2, y2];
      }
      const [px, py, ex, ey] = tip;
      const len = Math.hypot(ex - px, ey - py) || 1, ux = (ex - px) / len, uy = (ey - py) / len;
      const arrow = `M${f(ex)} ${f(ey)}L${f(ex - ux * 8 - uy * 4.5)} ${f(ey - uy * 8 + ux * 4.5)}L${f(ex - ux * 8 + uy * 4.5)} ${f(ey - uy * 8 - ux * 4.5)}Z`;
      const group = s("g", { class: "ic-hop", "data-medium": hop.on === "message" ? "message" : la === lb ? "chain" : "cross" });
      const title = s("title", {}, `${i + 1}. ${step.label}: ${interchain.actors[step.from]}${step.from === step.to ? "" : " → " + interchain.actors[step.to]}`);
      group.append(title,
        s("path", { class: "ic-hit", d }),
        s("path", { class: "ic-line", d, pathLength: 1 }),
        s("path", { class: "ic-pulse", d, pathLength: 1 }),
        s("path", { class: "ic-arrow", d: arrow }));
      let ghost: SVGGElement | undefined;
      if (hop.evidence) {
        const src = hop.evidence.from, x = cx(step.from), gy = ny(src), gw = narrow ? chipW : Math.min(chipW, 118), gh = narrow ? 22 : 26;
        ghost = s("g", { class: "ic-ghost" },
          s("rect", { x: f(x - gw / 2), y: gy - gh / 2, width: f(gw), height: gh, rx: 13 }),
          s("text", { x: f(x), y: gy + 4 }, hop.evidence.label),
          s("path", { class: "ic-evline", d: `M${f(x)} ${gy - away(src) * gh / 2}V${edge(la, "seam") - away(la) * 3}` }));
        group.prepend(ghost);
      }
      const tick = s("g", { class: "ic-tick" }, s("circle", { cx: f(bx + 11), cy: f(by - 9), r: 6 }), s("path", { d: `M${f(bx + 8.2)} ${f(by - 9)}l2 2 3.6-3.8` }));
      group.append(s("g", { class: "ic-badge" }, s("circle", { cx: f(bx), cy: f(by), r: narrow ? 9 : 10.5 }), s("text", { x: f(bx), y: f(by + 4) }, String(i + 1))), tick);
      group.addEventListener("click", () => select(i));
      drawn.push({ group, ...(ghost && { ghost }), tick });
      kids.push(group);
    });
    svg.replaceChildren(...kids);
  }
  return { svg, drawn, draw, get width() { return width; } };
}

type Status = { ok: boolean; at: string; text: string };
const pipe = async (bytes: Uint8Array, stream: GenericTransformStream) =>
  new Uint8Array(await new Response(new Blob([bytes.slice()]).stream().pipeThrough(stream)).arrayBuffer());
const inflate = (bytes: Uint8Array) => pipe(bytes, new DecompressionStream("gzip"));
const deflate = (bytes: Uint8Array) => pipe(bytes, new CompressionStream("gzip"));

export function mountInterchain(root: HTMLElement, path: string): () => void {
  const life = new AbortController();
  const runs = interchain.runs;
  for (const run of runs) if ((hops[run.id]?.length ?? -1) !== run.steps.length)
    throw Error(`The hop notes for ${run.id} no longer match its record`);
  const [, wantRun, wantHop] = path.split("/");
  let run = runs.find(r => r.id === wantRun) ?? runs[0]!;
  let at = Math.max(0, Math.min(run.steps.length - 1, (Number(wantHop) || 1) - 1));
  const results = new Map<RackId, Status>();
  let timer = 0, playing = false;

  // Journey picker: one key per recorded run, grouped by direction.
  const groups = new Map<string, Run[]>();
  for (const r of runs) {
    const [dir] = r.name.split(" · ");
    groups.set(dir!, [...(groups.get(dir!) ?? []), r]);
  }
  const pickKeys = new Map<string, HTMLButtonElement>();
  const picker = h("div", { class: "ic-pick", role: "group", "aria-label": "Recorded journey" },
    ...[...groups].map(([dir, list]) => h("div", {}, h("span", {}, dir),
      h("div", {}, ...list.map(r => {
        const k = h("button", { type: "button", class: "ic-seg" }, r.name.split(" · ")[1] ?? r.name);
        k.addEventListener("click", () => { stop(); choose(r, 0); });
        pickKeys.set(r.id, k);
        return k;
      })))));

  // Readouts from the selected run's record.
  const metricPlates: Plate[] = [0, 1, 2].map(i => plate(run.metrics[i]![0]));
  const hopsPlate = plate("Hops");
  const whenPlate = plate("Recorded");

  // The diagram and its hop list.
  const figure = h("figure", { class: "ic-figure", tabindex: 0, "aria-label": "Journey diagram. Arrow keys move between hops." });
  const hopList = h("ol", { class: "ic-hops" });
  const playKey = key("Play", "primary");
  const prevKey = key("←", undefined, { "aria-label": "Previous hop" });
  const nextKey = key("→", undefined, { "aria-label": "Next hop" });
  const outcome = h("p", { class: "ic-outcome" });
  const limit = h("p", { class: "bn-note" });
  const journeyTitle = h("h2", {});
  const journeyPanel = h("section", { class: "bn-panel ic-journey" },
    h("header", {}, journeyTitle, h("div", { class: "bn-row" }, prevKey, playKey, nextKey, badge("recorded"))),
    figure, hopList,
    h("footer", {}, outcome, limit));

  // Hop detail.
  const hopHead = h("div", { class: "ic-hop-head" });
  const hopBody = h("div", { class: "bn-body" });
  const hopPanel = h("section", { class: "bn-panel ic-detail", "aria-live": "polite" }, h("header", {}, hopHead), hopBody);

  // Evidence checks.
  const log = turnLog("Nothing checked yet. Each key runs a verifier compiled to WebAssembly on a capture bundled with this page.", 40);
  const rackBox = h("div", { class: "ic-racks" });
  const racks = new Map<RackId, { el: HTMLElement; status: HTMLElement; run: () => Promise<void> }>();
  const evidencePanel = h("section", { class: "bn-panel ic-evidence", id: "interchain-evidence" },
    h("header", {}, h("h2", {}, "Check the evidence here"), badge("browser")),
    h("div", { class: "ic-ev-grid" },
      h("div", { class: "bn-body" },
        h("p", { class: "bn-note" }, "Recorded captures, verified on this device. None reads a live network; each is a separate capture of the kind of evidence its hop relied on."),
        rackBox),
      log.el));

  // Recovery.
  const recovery = h("section", { class: "bn-panel ic-recovery" });

  const manualHref = (anchor: string) => {
    const book = document.getElementById("book") as HTMLAnchorElement | null;
    return book?.href ? book.href.replace(/#.*$/, "") + "#nameddest=" + anchor : undefined;
  };
  const chapter = (anchor: string, label: string) => {
    const href = manualHref(anchor);
    return href ? h("a", { href, target: "_blank", rel: "noopener" }, label + " ↗") : label;
  };

  root.replaceChildren(h("div", { class: "bn ic" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "Interchain", badge("recorded")),
        h("p", {}, "A payment on one chain becomes an effect on the other. Follow each recorded journey hop by hop, see what every hop rested on, and check the evidence in this browser.")),
      picker),
    h("div", { class: "bn-plates ic-plates" }, ...metricPlates.map(p => p.el), hopsPlate.el, whenPlate.el),
    h("div", { class: "ic-main" }, journeyPanel, hopPanel),
    evidencePanel,
    recovery,
    claims(
      [h("span", {}, "In a Lean model of one chain: for a fixed order and one admitted history, a timely fill and a strict post-expiry gap cannot both be accepted (", h("code", {}, "ResumedSettlement.exclusive_after_restart"), "). The chain is an abstract record; lookup binding, ordered clocks and a faithful projection of EVM actions are assumed."),
        h("span", {}, "For the Run10 bank replay: a submitted account change with the same lattice sum as the bank’s real change is either real or yields a bounded lattice relation (", h("code", {}, "Projection.publication_or_relation"), "). Finding such a relation is assumed hard.")],
      [h("span", {}, "Ethereum history from a supplied tip: a payment 64 links back and an empty order slot after expiry, by the Rust reader (", h("code", {}, "dregg_history.wasm"), ")."),
        h("span", {}, "Finality captures: sync-committee signatures to a finalized block, a private-committee escrow path and two frozen Solana banks (", h("code", {}, "dregg_finality.wasm"), ", Rust and Lean; BLS by Noble)."),
        "All of it on recorded captures. Nothing on this page reads a live network or moves funds."],
      ["The forward test simulated the wallet key, supplied the Ethereum checkpoint and trusted the local Solana bank. The reverse runs trusted a Solana bank checkpoint.",
        "A history check establishes execution evidence only. It cannot choose the canonical chain, pay a solver or issue a refund.",
        h("span", {}, "The journeys are local fixtures from 15 Dec 2026 (LiteSVM and Osaka Anvil), not Devnet or Sepolia. See ", chapter("ch-interchain", "Manual §10"), " and ", chapter("ch-foreign", "§20"), ".")]),
    deeper([
      ["#verify/finality", "Chain finality", "Every capture, with its trust inputs and committee map"],
      ["#protocol/interchain/" + run.id, "Recorded events", "The record behind this page, with its sources"],
      ["#sepolia", "Sepolia wallet", "The Ethereum side, live on a test network"],
      ["#ethereum", "Ethereum proofs", "What the Ethereum verifiers check"],
    ])));
  const eventsLink = root.querySelector<HTMLAnchorElement>('.bn-deeper a[href^="#protocol/interchain"]')!;

  // Checks. Each rack is one verifier on one capture, with its variants.
  const stamp = () => new Date().toLocaleTimeString([], { hour12: false });
  function note(id: RackId, ok: boolean, text: string) {
    results.set(id, { ok, at: stamp(), text });
    showRests();
    showTicks();
  }
  async function walk(paid: boolean, change?: "witness" | "tip") {
    const { osakaCapture, queryOsaka } = await import("../flows/osaka-history");
    const capture = osakaCapture(paid);
    let what = "";
    if (change === "witness") {
      const proof = capture.proof.slice(), i = 16 + Math.floor(Math.random() * (proof.length - 32));
      proof[i] = proof[i]! ^ 1;
      capture.proof = proof;
      what = `witness byte ${i.toLocaleString()} changed`;
    } else if (change === "tip") {
      const pin = capture.pin.slice(), i = Math.floor(Math.random() * 32);
      pin[i] = pin[i]! ^ 1;
      capture.pin = pin;
      what = `checkpoint hash byte ${i} changed`;
    }
    const started = performance.now();
    const { ok, result, bytes } = await queryOsaka(capture);
    const ms = Math.round(performance.now() - started) + " ms";
    const id: RackId = paid ? "history" : "gap";
    const span = paid ? "74 → 10, 64 links" : "74 → 26, 48 links";
    if (ok) {
      log.add({ kind: "ok", title: (change ? what + " · still accepted" : paid ? "Payment found in Ethereum history" : "Empty order slot proved"), tag: ms,
        detail: [result, " Blocks ", span, " · ", bytes.toLocaleString(), " bytes read · from the supplied checkpoint."] });
      if (!change) note(id, true, result);
    } else {
      log.add({ kind: "refused", title: what || (paid ? "payment" : "empty slot"), tag: ms,
        detail: ["History verifier: ", h("code", {}, result || "no reason given"), change === "tip"
          ? ". The checkpoint selects the history: from a different tip, these headers lead nowhere." : ". The same reader, checkpoint and order."] });
      if (!change) note(id, false, result);
    }
  }
  const evidenceCache = new Map<Capture, ArrayBuffer>();
  async function finality(capture: Capture, rack: RackId, status: HTMLElement, change?: "byte" | "root") {
    const { checkCapture } = await import("../flows/finality");
    const c = captures[capture];
    let file: File | undefined, anchor: Anchor | undefined, what = "", started = 0, ran = false;
    const onStep = (text: string) => { ran = true; status.textContent = text; };
    try {
      if (change === "byte") {
        let base = evidenceCache.get(capture);
        if (!base) {
          base = (await checkCapture(capture, { signal: life.signal, onStep })).evidence;
          evidenceCache.set(capture, base);
        }
        // A gzip capture changes inside its content, so the verifier reads the change.
        const packed = new Uint8Array(base), gz = packed[0] === 0x1f && packed[1] === 0x8b;
        const bytes = gz ? await inflate(packed) : packed.slice();
        const i = 16 + Math.floor(Math.random() * (bytes.length - 32));
        bytes[i] = bytes[i]! ^ 1;
        file = new File([gz ? await deflate(bytes) : bytes], c.name);
        what = `byte ${i.toLocaleString()} of ${c.name}${gz ? " (unpacked)" : ""} changed`;
      } else if (change === "root" && "anchor" in c) {
        const flip = c.anchor.beaconRoot.slice(0, -1) + (c.anchor.beaconRoot.endsWith("0") ? "1" : "0");
        anchor = { ...c.anchor, beaconRoot: flip };
        what = "starting beacon root changed";
      }
      started = performance.now();
      ran = false;
      const { result, evidence } = await checkCapture(capture, { signal: life.signal, onStep, ...(file && { file }), ...(anchor && { anchor }) });
      const ms = Math.round(performance.now() - started) + " ms";
      if (!change) evidenceCache.set(capture, evidence);
      const view = reading(result);
      log.add({ kind: "ok", title: change ? what + " · still accepted" : view.verdict, tag: ms,
        detail: [c.title, " · ", view.steps.join(" "), " · ", result.bytes.toLocaleString(), " bytes, ",
          String(result.signatures), result.signatures === 1 ? " aggregate signature" : " aggregate signatures",
          " · evidence ", h("code", {}, short(result.digest, 8, 6))] });
      if (!change) note(rack, true, view.verdict);
    } catch (error) {
      if (life.signal.aborted) return;
      const reason = error instanceof Error ? error.message : String(error);
      if (!ran) {
        log.add({ kind: "note", title: "Not checked · " + c.title, detail: [reason, ". The verifier did not start."] });
        return;
      }
      log.add({ kind: "refused", title: what || c.title, tag: Math.round(performance.now() - started) + " ms", detail: ["Finality verifier: ", h("code", {}, reason),
        change === "root" ? ". The signatures do not lead from a different starting point." : change ? ". The same verifier and capture with one byte changed." : ""] });
      if (!change) note(rack, false, reason);
    } finally { status.textContent = ""; }
  }
  type Variant = [label: string, fn: (status: HTMLElement) => Promise<void>];
  const rackDefs: Record<RackId, { title: string; what: string; variants: Variant[] }> = {
    history: { title: "Ethereum history · payment", what: "Walk 64 parent links from a supplied tip to the published note, then open the deposit receipt (Rust reader).",
      variants: [["Verify", () => walk(true)], ["Change a witness byte", () => walk(true, "witness")], ["Start from another checkpoint", () => walk(true, "tip")]] },
    gap: { title: "Ethereum history · absence", what: "Walk 48 links from a supplied tip to the order’s empty slot after expiry (Rust reader).",
      variants: [["Verify", () => walk(false)], ["Change a witness byte", () => walk(false, "witness")], ["Start from another checkpoint", () => walk(false, "tip")]] },
    escrow: { title: captures.paid.title, what: captures.paid.summary,
      variants: [["Verify", st => finality("paid", "escrow", st)], ["Change a byte", st => finality("paid", "escrow", st, "byte")]] },
    mainnet: { title: captures.mainnet.title, what: captures.mainnet.summary,
      variants: [["Verify", st => finality("mainnet", "mainnet", st)], ["Start from another beacon root", st => finality("mainnet", "mainnet", st, "root")]] },
    sepolia: { title: captures.sepolia.title, what: captures.sepolia.summary,
      variants: [["Verify", st => finality("sepolia", "sepolia", st)]] },
    bank: { title: captures.bank.title, what: captures.bank.summary,
      variants: [["Verify", st => finality("bank", "bank", st)], ["Change a byte", st => finality("bank", "bank", st, "byte")]] },
  };
  for (const [id, def] of Object.entries(rackDefs) as [RackId, typeof rackDefs[RackId]][]) {
    const status = h("small", { class: "ic-rack-status", "aria-live": "polite" });
    const keys = def.variants.map(([label, fn], i) => busy(key(label, i === 0 ? "primary" : undefined), () => fn(status)));
    const where = h("span", { class: "ic-rack-hop" });
    const el = h("div", { class: "ic-rack", "data-rack": id },
      h("div", {}, h("strong", {}, def.title), where, h("p", {}, def.what), status),
      h("div", { class: "bn-row" }, ...keys));
    const first = keys[0]!, verify = def.variants[0]![1];
    racks.set(id, { el, status, run: async () => {
      if (first.disabled) return;
      first.disabled = true;
      first.setAttribute("aria-busy", "true");
      try { await verify(status); } finally { first.disabled = false; first.removeAttribute("aria-busy"); }
    } });
  }
  // A capture that is not in this build says so in place instead of failing on press.
  for (const [id, name] of [["escrow", captures.paid.name], ["mainnet", captures.mainnet.name], ["sepolia", captures.sepolia.name], ["bank", captures.bank.name]] as [RackId, string][]) {
    const missing = () => {
      const rack = racks.get(id)!;
      rack.status.textContent = "This capture is not in this build.";
      rack.el.dataset.missing = "";
      for (const k of rack.el.querySelectorAll<HTMLButtonElement>(".bn-key")) k.disabled = true;
    };
    if (window.DREGG_FILES) { if (!window.DREGG_FILES["finality/" + name]) missing(); }
    else void fetch("/finality/" + name, { method: "HEAD", credentials: "omit", signal: life.signal })
      .then(r => { if (!r.ok) missing(); }, () => {});
  }
  function racksFor(r: Run): RackId[] {
    const ids = new Set<RackId>();
    for (const hop of hops[r.id]!) for (const rest of hop.rests) if (rest.rack) ids.add(rest.rack);
    if (origin(r) === "sol") ids.add("sepolia");
    return [...ids];
  }
  function showRacks() {
    const plan = hops[run.id]!;
    rackBox.replaceChildren(...racksFor(run).map(id => {
      const rack = racks.get(id)!;
      const ref = id === "sepolia" ? "mainnet" : id;
      const at = plan.flatMap((hop, i) => hop.rests.some(r => r.rack === ref) ? [i + 1] : []);
      rack.el.querySelector(".ic-rack-hop")!.textContent = "hop " + at.join(", ") + (ref === id ? "" : " · the checkpoint’s kind");
      return rack.el;
    }));
  }

  // The journey.
  let drawing = diagram(run, hops[run.id]!, i => { stop(); go(i); });
  figure.replaceChildren(drawing.svg);
  const resize = new ResizeObserver(() => {
    const w = Math.round(figure.clientWidth);
    if (w > 0 && Math.abs(w - drawing.width) > 1) { drawing.draw(w); paint(false); }
  });
  resize.observe(figure);

  function paint(animate: boolean) {
    drawing.drawn.forEach(({ group, ghost }, i) => {
      group.dataset.state = i < at ? "past" : i === at ? "on" : "next";
      if (ghost) ghost.dataset.state = i <= at ? "shown" : "hidden";
      if (i === at && animate) {
        group.removeAttribute("data-fresh");
        void group.getBoundingClientRect();
        group.setAttribute("data-fresh", "");
      }
    });
    // The active hop draws over the others.
    const on = drawing.drawn[at]?.group;
    if (on) on.parentNode?.appendChild(on);
    showTicks();
  }
  function showTicks() {
    const plan = hops[run.id]!;
    drawing.drawn.forEach(({ tick }, i) => {
      const done = plan[i]!.rests.some(r => r.rack && results.get(r.rack)?.ok);
      tick.dataset.on = String(done);
    });
  }
  const restList = h("ul", { class: "ic-rests" });
  function showRests() {
    const plan = hops[run.id]!, hop = plan[at]!;
    restList.replaceChildren(...hop.rests.map(rest => {
      const done = rest.rack ? results.get(rest.rack) : undefined;
      const tail = rest.rack ? h("span", { class: "ic-rest-run" },
        done ? h("em", { "data-ok": String(done.ok) }, (done.ok ? "✓ accepted " : "refused ") + done.at) : null,
        busy(key(done ? "Again" : "Run it", "quiet"), async () => { await racks.get(rest.rack!)!.run(); })) : null;
      return h("li", { "data-kind": rest.kind }, h("b", {}, restLabel[rest.kind]), h("span", {}, rest.text), tail);
    }));
  }
  function go(i: number, animate = true) {
    at = Math.max(0, Math.min(run.steps.length - 1, i));
    const step: Step = run.steps[at]!, hop = hops[run.id]![at]!;
    const a = interchain.actors[step.from]!, b = interchain.actors[step.to]!;
    const la = laneOf(run, step.from, hop, step.to), lb = laneOf(run, step.to, hop, step.from);
    const where = hop.on === "message" ? `${chainName[la]} → ${chainName[lb]}, off chain` : "on " + chainName[hop.on];
    hopHead.replaceChildren(
      h("span", { class: "ic-num" }, String(at + 1)),
      h("div", {}, h("h2", {}, step.label),
        h("small", {}, step.from === step.to ? a : a + " → " + b, " · ", where,
          hop.evidence ? " · evidence from " + chainName[hop.evidence.from] : "")),
      h("span", { class: "ic-of" }, `${at + 1} / ${run.steps.length}`));
    hopBody.replaceChildren(
      h("p", {}, step.body),
      facts(step.facts.map(([k, v]) => [k, v])),
      h("h3", { class: "bn-label" }, "What this hop rests on"),
      restList);
    showRests();
    for (const [i, li] of [...hopList.children].entries()) li.firstElementChild!.setAttribute("aria-pressed", String(i === at));
    prevKey.disabled = at === 0;
    nextKey.disabled = at === run.steps.length - 1;
    paint(animate);
    history.replaceState(null, "", `#interchain/${run.id}/${at + 1}`);
  }
  function choose(next: Run, hop: number) {
    run = next;
    for (const [id, k] of pickKeys) k.setAttribute("aria-pressed", String(id === run.id));
    run.metrics.forEach(([label, value], i) => {
      metricPlates[i]!.el.querySelector("span")!.textContent = label;
      metricPlates[i]!.set(value, "");
    });
    const actors = [...new Set(run.steps.flatMap(s => [s.from, s.to]))].length;
    hopsPlate.set(String(run.steps.length), `${actors} parties · 2 chains`);
    const [date] = interchain.environment.split(" · ");
    whenPlate.set(date ?? "", "LiteSVM + Osaka Anvil · local");
    journeyTitle.textContent = run.name;
    outcome.replaceChildren(h("b", {}, "Outcome "), run.outcome);
    limit.textContent = run.limit;
    eventsLink.href = "#protocol/interchain/" + run.id;
    drawing = diagram(run, hops[run.id]!, i => { stop(); go(i); });
    figure.replaceChildren(drawing.svg);
    if (figure.clientWidth) drawing.draw(Math.round(figure.clientWidth));
    hopList.replaceChildren(...run.steps.map((step, i) => {
      const hop = hops[run.id]![i]!;
      const b = h("button", { type: "button", "data-on": hop.on }, h("span", {}, String(i + 1)), h("strong", {}, step.label),
        h("small", {}, interchain.actors[step.from]!, step.from === step.to ? "" : " → " + interchain.actors[step.to]!));
      b.addEventListener("click", () => { stop(); go(i); });
      return h("li", {}, b);
    }));
    showRacks();
    showRecovery();
    go(hop, false);
  }
  function showRecovery() {
    const mine = cases.filter(([, flow]) => flow === interchain.id);
    recovery.replaceChildren(
      h("header", {}, h("h2", {}, "If the journey is interrupted"), badge("recorded")),
      h("div", { class: "bn-body ic-keep" }, h("h3", { class: "bn-label" }, "What to keep"), h("p", {}, run.retained)),
      h("ul", { class: "ic-cases" }, ...mine.map(([role, , id, event, action]) => {
        const r = runs.find(x => x.id === id);
        return h("li", id === run.id ? { "data-current": true } : {},
          h("a", { href: `#protocol/recover/${interchain.id}/${id}` },
            h("span", { class: "bn-label" }, role, " · ", r?.name ?? id),
            h("strong", {}, event), h("span", {}, action),
            h("small", {}, id === run.id ? "This journey · open the case →" : "Open the case →")));
      })));
  }

  function stop() {
    playing = false;
    clearTimeout(timer);
    playKey.textContent = "Play";
  }
  function tick() {
    if (!playing) return;
    if (at >= run.steps.length - 1) { stop(); return; }
    go(at + 1);
    timer = window.setTimeout(tick, 2600);
  }
  playKey.addEventListener("click", () => {
    if (playing) { stop(); return; }
    playing = true;
    playKey.textContent = "Pause";
    if (at >= run.steps.length - 1) go(0); else go(at);
    timer = window.setTimeout(tick, 2600);
  });
  prevKey.addEventListener("click", () => { stop(); go(at - 1); });
  nextKey.addEventListener("click", () => { stop(); go(at + 1); });
  figure.addEventListener("keydown", e => {
    const to = e.key === "ArrowRight" || e.key === "ArrowDown" ? at + 1 : e.key === "ArrowLeft" || e.key === "ArrowUp" ? at - 1
      : e.key === "Home" ? 0 : e.key === "End" ? run.steps.length - 1 : undefined;
    if (to === undefined) return;
    e.preventDefault();
    stop();
    go(to);
  });

  choose(run, at);
  return () => { stop(); life.abort(); resize.disconnect(); root.replaceChildren(); };
}
