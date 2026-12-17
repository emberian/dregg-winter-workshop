// Proofs › Gallery: every proof artifact behind the bench as an object. Where
// a verifier runs in this browser the visitor checks the bundled artifact (and
// can change a byte and watch it be refused); where none does yet, the card
// shows the recorded measurement, the statement and the test it came from.
// Renders whatever `proofRecords` holds.
import { badge, busy, claims, deeper, facts, h, key, plate, turnLog } from "../bench";
import { proofRecords, type ProofRecord } from "./proof-records";
import { verifyHere } from "./verify-here";
import { solanaName } from "../site";

type Log = ReturnType<typeof turnLog>;

// Identifiers such as `Cycle::register` or `BankSlab.bankCircuit_sound` set in code.
const ident = /([A-Za-z_]\w+(?:(?:\.|::)[A-Za-z_]\w+)+)/;
function prose(text: string): (Node | string)[] {
  return text.split(ident).map((part, i) => i % 2 ? h("code", {}, part) : part);
}
// "(Lean: A.b)" in a statement becomes the card's theorem line.
function theorem(statement: string): [string, string | undefined] {
  const m = statement.match(/\s*\(Lean: ([^)]+)\)/);
  return m ? [statement.replace(m[0], ""), m[1]!] : [statement, undefined];
}
function sizeOf(r: ProofRecord): number | undefined {
  if (r.bytes) return r.bytes;
  const m = r.numbers[0]?.[1].match(/^([\d,]+) B\b/);
  return m ? Number(m[1]!.replaceAll(",", "")) : undefined;
}

function card(r: ProofRecord, body: (Node | null)[], foot: Node[]) {
  const [text, lean] = theorem(r.statement);
  const mark = r.status === "browser" ? badge("browser") : r.status === "unmeasured" ? badge("recorded", "Not yet measured") : badge("recorded");
  return h("article", { class: "pf-card", id: "proof-" + r.id, "data-status": r.status },
    h("header", {}, h("h3", {}, r.title), mark),
    h("p", { class: "pf-statement" }, ...prose(text)),
    lean ? h("p", { class: "pf-lean" }, h("span", {}, "Lean"), h("code", {}, lean)) : null,
    facts(r.numbers.map(([k, v]) => [k, v])),
    ...body,
    h("footer", {}, h("code", { class: "pf-source", title: "Where these numbers come from" }, r.source), ...foot));
}

function finalityCard(log: Log, signal: AbortSignal, timed: (ms: number, label: string) => void) {
  const verdict = h("p", { class: "pf-verdict", "data-empty": "Pick a capture. The evidence and the verifier are bundled with this page." });
  const keys = h("div", { class: "bn-row" });
  void import("../flows/finality/checks").then(({ captures }) => {
    for (const [name, c] of Object.entries(captures)) {
      keys.append(busy(key(c.title.split(" · ")[0]!, undefined, { title: c.summary }), async () => {
        const { checkCapture } = await import("../flows/finality");
        const { reading } = await import("../flows/finality/checks");
        const started = performance.now();
        try {
          const { result } = await checkCapture(name as keyof typeof captures, { signal });
          const ms = Math.round(performance.now() - started);
          const view = reading(result);
          verdict.textContent = "✓ " + c.title + ": " + view.verdict;
          verdict.dataset.kind = "ok";
          timed(ms, "Finality · " + c.title.split(" · ")[0]!);
          log.add({ kind: "ok", title: "Finality · " + c.title, tag: ms + " ms",
            detail: [view.verdict, " · ", result.bytes.toLocaleString(), " B of evidence · ", String(result.signatures), result.signatures === 1 ? " aggregate signature" : " aggregate signatures"] });
        } catch (error) {
          if (signal.aborted) return;
          const reason = error instanceof Error ? error.message : String(error);
          verdict.textContent = c.title + ": " + reason;
          verdict.dataset.kind = "refused";
          log.add({ kind: "refused", title: "Finality · " + c.title, detail: [reason] });
        }
      }));
    }
  });
  return h("article", { class: "pf-card", id: "proof-finality", "data-status": "browser" },
    h("header", {}, h("h3", {}, "Chain finality, from an anchor you trust"), badge("browser")),
    h("p", { class: "pf-statement" }, "Start at a fixed anchor, follow signed consensus messages to a finalized block, and open one transaction or account inside it. Rust and Lean compiled to WebAssembly, BLS signatures with Noble."),
    keys, verdict,
    h("footer", {}, h("code", { class: "pf-source" }, "public/finality/*, dregg_finality.wasm"),
      h("a", { href: "#verify/finality" }, "Choose your own anchor →")));
}

function receiptCard(log: Log, timed: (ms: number, label: string) => void) {
  const verdict = h("p", { class: "pf-verdict", "data-empty": "The example receipt and its issuer key are bundled with this page." });
  const check = busy(key("Check the example receipt", "primary"), async () => {
    const [{ verifyReceipt }, { exampleKey }, { default: example }] = await Promise.all([
      import("../flows/native-r1-receipt"), import("../flows/native-r1-pin"), import("../flows/native-r1-example.json")]);
    const started = performance.now();
    try {
      const receipt = await verifyReceipt(example, exampleKey);
      const ms = Math.round(performance.now() - started);
      const paid = receipt.legs.reduce((sum, leg) => sum + leg.paid, 0);
      verdict.textContent = "✓ Signature and schedule hold · " + paid + " units paid to " + receipt.legs.length + " workers";
      verdict.dataset.kind = "ok";
      timed(ms, "Native R1 receipt");
      log.add({ kind: "ok", title: "Native R1 receipt · signature and schedule", tag: ms + " ms",
        detail: [receipt.status + " · " + paid + " units paid · " + receipt.remaining + " left to the buyer · issuer key matched"] });
    } catch (error) {
      const reason = error instanceof Error ? error.message : String(error);
      verdict.textContent = reason;
      verdict.dataset.kind = "refused";
      log.add({ kind: "refused", title: "Native R1 receipt", detail: [reason] });
    }
  });
  return h("article", { class: "pf-card", id: "proof-receipts", "data-status": "browser" },
    h("header", {}, h("h3", {}, "Purchase receipts"), badge("browser")),
    h("p", { class: "pf-statement" }, "A market-charge receipt carries a proof linking its redacted fields to their signed commitments; a DSIG verifier in WebAssembly checks it with the transcript signature, the policy and the exact webhook request. A Native R1 receipt is a signed report whose vouchers must match the Lean-generated payment schedule."),
    h("div", { class: "bn-row" }, check, h("a", { class: "bn-key", href: "#verify" }, "Check your own receipt →")),
    verdict,
    h("footer", {}, h("code", { class: "pf-source" }, "dregg_notice.wasm · flows/native-r1-example.json"),
      h("span", {}, "A market charge needs its .notice file and the buyer's SHA-256")));
}

export function mountProofs(root: HTMLElement, _path: string): () => void {
  const life = new AbortController();
  const here = proofRecords.filter(r => r.status === "browser");
  const recorded = proofRecords.filter(r => r.status !== "browser");
  const unmeasured = recorded.filter(r => r.status === "unmeasured").length;

  const nHere = plate("Verify here"), nRecorded = plate("Recorded"), largest = plate("Largest proof"), fastest = plate("Fastest check here");
  nHere.set(String(here.length + 2), here.length ? "proofs, finality and receipts" : "finality captures and receipts");
  nRecorded.set(String(recorded.length), unmeasured ? unmeasured + " not yet measured" : "measured by a named test");
  const sized = proofRecords.map(r => [r, sizeOf(r)] as const).filter((x): x is readonly [ProofRecord, number] => x[1] !== undefined);
  const big = sized.sort((a, b) => b[1] - a[1])[0];
  if (big) largest.set(big[1].toLocaleString() + " B", big[0].short);
  fastest.set("—", "run a check on any card", "wait");
  let best = Infinity;
  const timed = (ms: number, label: string) => {
    if (ms >= best) return;
    best = ms;
    fastest.set(ms + " ms", label);
  };

  const log = turnLog("Nothing checked yet. Every proof above is bundled with this page; no network is used.", 40);
  const cards = here.map(r => {
    if (!r.verify) return card(r, [], r.href ? [h("a", { href: r.href }, "Open →")] : []);
    const verdict = h("p", { class: "pf-verdict", "data-empty": "Not checked yet." });
    const { verify, flip } = verifyHere(r.verify, {
      log, signal: life.signal, name: r.short,
      onVerdict: v => {
        verdict.dataset.kind = v.ok ? "ok" : "refused";
        verdict.textContent = v.ok ? `✓ Accepted in ${v.ms} ms` : v.changed ? `Refused: byte ${v.changed.at.toLocaleString()} of the ${v.changed.stage} proof was changed` : "Refused by the verifier";
        if (v.ok) timed(v.ms, r.short);
      },
    });
    return card(r, [h("div", { class: "bn-row" }, verify, flip), verdict],
      r.href ? [h("a", { href: r.href }, "Inspect the transaction →")] : []);
  });

  root.replaceChildren(h("div", { class: "bn pf" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "Proofs"),
        h("p", {}, "Every proof behind the bench. Check the ones whose verifier runs in this browser; read the recorded runs of the rest, with the statement each proves and the test that measured it."))),
    h("div", { class: "bn-plates pf-plates" }, nHere.el, nRecorded.el, largest.el, fastest.el),
    h("section", { class: "pf-group", "aria-labelledby": "pf-here" },
      h("h2", { id: "pf-here" }, "Verify here", h("small", {}, here.length
        ? "The same verifier as the chain, compiled to WebAssembly. Change a byte and it refuses."
        : "Verifiers compiled to WebAssembly, run on captures bundled with this page.")),
      h("div", { class: "pf-here" },
        h("div", { class: "pf-cards" }, ...cards, finalityCard(log, life.signal, timed), receiptCard(log, timed)),
        h("section", { class: "bn-panel pf-log" },
          h("header", {}, h("h2", {}, "Checks on this device"), badge("browser")),
          log.el,
          h("footer", {}, h("span", {}, "Newest first. Nothing leaves this browser."))))),
    h("section", { class: "pf-group", "aria-labelledby": "pf-recorded" },
      h("h2", { id: "pf-recorded" }, "Recorded", h("small", {}, "Measured by the named test. No browser verifier for these yet; each card says why.")),
      h("div", { class: "pf-cards pf-recorded" }, ...recorded.map(r => card(r,
        [r.gap ? h("p", { class: "pf-gap" }, h("b", {}, "Not here yet"), h("span", {}, ...prose(r.gap))) : null],
        r.href ? [h("a", { href: r.href }, r.id === "history" ? "Replay its statement →" : "Open →")] : [])))),
    claims(
      ["Where a card names a Lean theorem, the circuit is proved in Lean to compute that statement.",
        "Nothing else on this page is a proof about the code; the verifiers below are checked by running them."],
      [...(here.length ? ["The " + solanaName() + " proofs, by the chain's verifier compiled to WebAssembly, against statement words read from each signed transaction."] : []),
        "The finality captures, from the anchor through signed consensus messages to the opened block.",
        "The Native R1 example's Ed25519 signature and its Lean-generated schedule."],
      ["That the bundled captures are what Devnet and Sepolia finalized (the inspector can fetch them again).",
        "Recorded numbers: they come from the named test on the named machine; this page does not rerun them.",
        "The security estimate behind Everyday80, which rests on the published cost of the best known methods."]),
    deeper([
      ["#image", "Walkthroughs", "Follow one proof byte by byte"],
      ["#lab/zolean", "Reflective kernel", "Prove a statement in this browser"],
      ["#lab/prover", "Browser prover benchmark", "Measure proving on this device"],
      ["#protocol", "All recorded runs", "Payments, swaps, interchain, inference"],
    ])));
  return () => { life.abort(); root.replaceChildren(); };
}
