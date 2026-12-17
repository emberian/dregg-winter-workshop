// Proofs › Gallery. First the checks that run in this browser on bundled
// artifacts, each a turn in one log; then the proofs that have only a
// recorded measurement, with the statement each proves.
import { badge, busy, claims, facts, h, key, turnLog } from "../bench";
import { proofRecords, type ProofRecord } from "./proof-records";
import { verifyHere } from "./verify-here";
import { solanaName } from "../site";

type Log = ReturnType<typeof turnLog>;

function card(r: ProofRecord, keys?: HTMLElement) {
  const rows: [string, string][] = r.measuredOn ? [...r.numbers, ["Measured on", r.measuredOn]] : r.numbers;
  return h("article", { class: "pf-card", id: "proof-" + r.id },
    h("header", {}, h("h3", {}, r.title), r.status === "unmeasured" ? badge("recorded", "Not yet measured") : null),
    h("p", {}, r.statement),
    r.lean ? h("p", { class: "pf-lean" }, "Proved in Lean: ", h("code", {}, r.lean)) : null,
    facts(rows),
    keys ?? null,
    r.link ? h("a", { class: "pf-link", href: r.link[0] }, r.link[1]) : null);
}

function finalityCard(log: Log, signal: AbortSignal) {
  const keys = h("div", { class: "bn-row" });
  void import("../flows/finality/checks").then(({ captures, reading }) => {
    for (const [name, c] of Object.entries(captures)) {
      keys.append(busy(key(c.title), async () => {
        const { checkCapture } = await import("../flows/finality");
        const started = performance.now();
        try {
          const { result } = await checkCapture(name as keyof typeof captures, { signal });
          log.add({ kind: "ok", title: c.title, tag: Math.round(performance.now() - started) + " ms",
            detail: [reading(result).verdict, ", from ", result.bytes.toLocaleString(), " B of evidence and ",
              String(result.signatures), result.signatures === 1 ? " aggregate signature" : " aggregate signatures"] });
        } catch (error) {
          if (signal.aborted) return;
          log.add({ kind: "refused", title: c.title, detail: [error instanceof Error ? error.message : String(error)] });
        }
      }));
    }
  });
  return h("article", { class: "pf-card", id: "proof-finality" },
    h("header", {}, h("h3", {}, "Chain finality from an anchor you trust")),
    h("p", {}, "Follow signed consensus messages from a fixed anchor to a finalized block, and open one transaction or account inside it."),
    keys,
    h("a", { class: "pf-link", href: "#verify/finality" }, "Choose your own anchor →"));
}

function receiptCard(log: Log) {
  const check = busy(key("Check the example receipt", "primary"), async () => {
    const [{ verifyReceipt }, { exampleKey }, { default: example }] = await Promise.all([
      import("../flows/native-r1-receipt"), import("../flows/native-r1-pin"), import("../flows/native-r1-example.json")]);
    const started = performance.now();
    try {
      const receipt = await verifyReceipt(example, exampleKey);
      const paid = receipt.legs.reduce((sum, leg) => sum + leg.paid, 0);
      log.add({ kind: "ok", title: "Native R1 receipt: signature and schedule hold", tag: Math.round(performance.now() - started) + " ms",
        detail: [`${receipt.status}, ${paid} units paid to ${receipt.legs.length} workers, ${receipt.remaining} left to the buyer`] });
    } catch (error) {
      log.add({ kind: "refused", title: "Native R1 receipt", detail: [error instanceof Error ? error.message : String(error)] });
    }
  });
  return h("article", { class: "pf-card", id: "proof-receipts" },
    h("header", {}, h("h3", {}, "Purchase receipts")),
    h("p", {}, "Check a signed receipt's signature, and that its vouchers match the payment schedule."),
    h("div", { class: "bn-row" }, check),
    h("a", { class: "pf-link", href: "#verify" }, "Check your own receipt →"));
}

export function mountProofs(root: HTMLElement, _path: string): () => void {
  const life = new AbortController();
  const here = proofRecords.filter(r => r.verify);
  const recorded = proofRecords.filter(r => !r.verify);
  const log = turnLog(40);

  root.replaceChildren(h("div", { class: "bn pf" },
    h("section", { class: "pf-group", "aria-labelledby": "pf-here" },
      h("h1", { id: "pf-here" }, "Check in this browser", badge("browser", "Bundled, no network")),
      here.length ? null : h("p", { class: "pf-none" }, "No Solana proof has been recorded on this deployment (" + solanaName() + ") yet."),
      h("div", { class: "pf-cards" },
        ...here.map(r => {
          const { verify, flip } = verifyHere(r.verify!, { log, signal: life.signal, name: r.short });
          return card(r, h("div", { class: "bn-row" }, verify, flip));
        }),
        finalityCard(log, life.signal), receiptCard(log)),
      h("section", { class: "bn-panel", "data-until-turn": true, "aria-label": "Checks run on this device" }, log.el)),
    h("section", { class: "pf-group", "aria-labelledby": "pf-recorded" },
      h("h2", { id: "pf-recorded" }, "Recorded measurements"),
      h("div", { class: "pf-cards" }, ...recorded.map(r => card(r)))),
    claims(
      ["Where a card names a Lean theorem, the circuit is proved in Lean to compute that statement."],
      [...(here.length ? ["The " + solanaName() + " proofs, by the chain's verifier compiled to WebAssembly, against statement words read from each signed transaction."] : []),
        "The finality captures, from the anchor through signed consensus messages to the opened block.",
        "The example receipt's Ed25519 signature and its payment schedule."],
      ["That the bundled captures are what the chains finalized.",
        "Recorded numbers come from a test run and are not rerun here.",
        "The security estimate behind Everyday80 rests on the published cost of the best known methods."])));
  return () => { life.abort(); root.replaceChildren(); };
}
