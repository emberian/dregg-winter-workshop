// SPDX-License-Identifier: AGPL-3.0-or-later
// Inference › Action gate. A queued bridge withdrawal, the ERC-8551 claim its gate builds, and the
// proof of what the model said about it, checked on this device by `action-gate-wasm`. Every input
// can be edited, and every refusal shown is the reason the verifier returned.
import { badge, busy, claims, facts, h, key, plate, segmented, short, turnLog } from "../bench";
import { artifact, gateChecks, type Reply } from "../gate-checks";
import { REFUSAL, claimDigest, fixed, gateClaim, wei, withdrawalBytes, type Verdict, type Withdrawal } from "../gate-claim";

type Scenario = "ordinary" | "drain";
const verdictOf: Record<Scenario, Verdict> = { ordinary: "CLEAN", drain: "SUSPICIOUS" };
/** The withdrawals the receipts were proved for (`dreggference-qwen-verify/tests/demo.rs`). */
const scenarios: Record<Scenario, Record<string, string>> = {
  ordinary: { amount: "2", recipient: "0x" + "a1".repeat(20), known: "yes", id: "0x" + "01".padStart(64, "0") },
  drain: { amount: "900", recipient: "0x" + "a2".repeat(20), known: "no", id: "0x" + "02".padStart(64, "0") },
};
const shared = { free: "1000", chain: "11155111", gate: "0x" + "5e".repeat(20) };
/** Tokens of the request and of its rulings, from the model's tokenizer. */
const words: Record<string, string> = {
  84624: "Payments", 25: ":", 13280: " tiny", 6552: " huge", 2235: " old", 491: " new", 5902: " safe", 15649: " fraud", 11: ",",
};
const bytes = (n: number) => n.toLocaleString("en-US") + " B";
const ms = (n: number) => (n < 10 ? n.toFixed(1) : Math.round(n).toLocaleString("en-US")) + " ms";

/** Bytes of one artifact with the visitor's changes laid over them. */
function edited(original: Uint8Array) {
  const now = original.slice();
  const changed = new Set<number>();
  return {
    now, changed,
    set(at: number, value: number) {
      now[at] = value;
      if (value === original[at]) changed.delete(at); else changed.add(at);
    },
    restore() { for (const at of changed) now[at] = original[at]!; changed.clear(); },
  };
}
type Edited = ReturnType<typeof edited>;

/** Reads and changes one byte at an offset; `marks` jump to named places. */
function byteEditor(name: string, get: () => Edited | undefined, marks: () => [string, number][], onEdit: () => void) {
  const at = h("input", { type: "number", min: 0, value: 0, step: 1, "aria-label": name + " byte offset" });
  const value = h("input", { type: "text", maxlength: 2, spellcheck: "false", autocomplete: "off", "aria-label": name + " byte value, hex" });
  const status = h("p", { class: "bn-note", role: "status" });
  const jumps = h("div", { class: "bn-row ga-marks" });
  const place = () => {
    const e = get(), i = at.valueAsNumber;
    return e && Number.isInteger(i) && i >= 0 && i < e.now.length ? i : undefined;
  };
  const show = () => {
    const e = get(), i = place();
    value.value = i === undefined ? "" : e!.now[i]!.toString(16).padStart(2, "0");
    value.disabled = i === undefined;
    const n = e?.changed.size ?? 0;
    status.textContent = !e ? "" : i === undefined ? `Choose an offset below ${e.now.length.toLocaleString("en-US")}.`
      : n ? `${n} ${n === 1 ? "byte differs" : "bytes differ"} from the recorded artifact.` : "As recorded.";
  };
  const write = (v: number) => { const i = place(); if (i !== undefined) { get()!.set(i, v); onEdit(); } show(); };
  at.addEventListener("input", show);
  value.addEventListener("change", () => { if (/^[0-9a-fA-F]{1,2}$/.test(value.value)) write(parseInt(value.value, 16)); else show(); });
  const flip = key("Flip one bit"), restore = key("Restore", "quiet");
  flip.addEventListener("click", () => { const i = place(); if (i !== undefined) write(get()!.now[i]! ^ 1); });
  restore.addEventListener("click", () => { get()?.restore(); onEdit(); show(); });
  return {
    el: h("div", { class: "ga-bytes" }, jumps,
      h("div", { class: "bn-row" }, h("label", { class: "bn-field" }, h("span", {}, "Byte"), at),
        h("label", { class: "bn-field ga-hex" }, h("span", {}, "Hex"), value), flip, restore), status),
    reset() {
      jumps.replaceChildren(...marks().map(([label, offset]) => {
        const k = key(label, "quiet");
        k.addEventListener("click", () => { at.value = String(offset); show(); });
        return k;
      }));
      at.max = String((get()?.now.length ?? 1) - 1);
      show();
    },
  };
}

function find(hay: Uint8Array, needle: string): number {
  const n = new TextEncoder().encode(needle);
  return hay.findIndex((_, i) => n.every((b, j) => hay[i + j] === b));
}

/** One place that says accepted or refused, and why. It speaks only of the input now on the page:
 *  `clear` marks an edit, and a check that `began` before one has nothing to show. */
function result() {
  const el = h("div", { role: "status", hidden: true });
  let edits = 0;
  return {
    el,
    began() { const at = edits; return () => at === edits; },
    show(ok: boolean, title: string, detail: string) {
      el.hidden = false;
      el.className = ok ? "bn-accept" : "bn-refusal";
      el.dataset.verdict = ok ? "accepted" : "refused";
      el.replaceChildren(h("strong", {}, title), h("small", {}, detail));
    },
    clear() { edits++; el.hidden = true; delete el.dataset.verdict; },
  };
}

export function mountGate(root: HTMLElement): () => void {
  const checks = gateChecks();
  const log = turnLog(40);
  let closed = false;
  const failed = (r: Reply, name: string) => {
    if (r.failed === undefined) return false;
    if (!closed) log.add({ kind: "note", title: name + ": no verdict", detail: ["The check stopped before it decided: " + r.failed] });
    return true;
  };

  // The withdrawal, and the claim its gate builds
  const input = (label: string, attrs = {}) => h("input", { type: "text", spellcheck: "false", autocomplete: "off", "aria-label": label, ...attrs });
  const form = {
    amount: input("Amount in ETH"), free: input("Free balance in ETH"), recipient: input("Recipient"), chain: input("Chain ID"),
    gate: input("Gate address"), id: input("Action ID"), model: input("Model commitment"), policy: input("Policy commitment"),
  };
  const known = h("select", { "aria-label": "Paid this recipient before" }, h("option", { value: "yes" }, "Yes"), h("option", { value: "no" }, "No"));
  const verdict = segmented<Verdict>("Verdict claimed", [["CLEAN", "CLEAN"], ["SUSPICIOUS", "SUSPICIOUS"]], ["CLEAN"], () => paint());
  const field = (label: string, el: HTMLElement, wide = false) => h("label", { class: "bn-field", "data-wide": wide }, h("span", {}, label), el);
  const commitments = h("div", {}), problem = h("p", { class: "bn-note ga-problem", role: "alert" });
  let pinned = { model: "", policy: "" };
  let scenario: Scenario = "ordinary";
  let evidence: Edited | undefined;
  const recorded = new Map<Scenario, Uint8Array>();

  function stored() {
    const w: Withdrawal = {
      chainId: BigInt(/^\d+$/.test(form.chain.value.trim()) ? form.chain.value.trim() : "-1"), gate: form.gate.value, id: form.id.value,
      recipient: form.recipient.value, amount: wei(form.amount.value, "Amount"), free: wei(form.free.value, "Free balance"),
      newRecipient: known.value === "no",
    };
    const claim = gateClaim(w, form.model.value, form.policy.value, verdict.get());
    return { w, claim, digest: claimDigest(claim) };
  }
  function paint() {
    outcome.clear();
    if (!pinned.model) return;
    try {
      const { claim, digest } = stored();
      problem.textContent = "";
      const row = (label: string, value: string): [string, HTMLElement] => [label, h("span", { title: value }, short(value, 18, 14))];
      commitments.replaceChildren(facts([row("Model", claim.model), row("Input", claim.input), row("Output", claim.output),
        row("Policy", claim.policy), row("Context", claim.context)]),
      h("p", { class: "ga-digest" }, h("span", { class: "bn-label" }, "claimDigest"), h("code", { "data-digest": true }, digest)));
    } catch (error) {
      commitments.replaceChildren();
      problem.textContent = error instanceof Error ? error.message : String(error);
    }
  }
  for (const el of [...Object.values(form), known]) el.addEventListener("input", paint);

  // The receipt
  const size = plate("Receipt"), time = plate("Checked in"), bits = plate("Quantum work"), outcome = result();
  const editor = byteEditor("Receipt", () => evidence, () => [["Salt", 0], ["Model root", 40], ["Emitted token", 32 + 8 + 170 + 64], ["Middle", evidence ? evidence.now.length >> 1 : 0]], () => outcome.clear());
  const prompt = h("p", { class: "ga-prompt" });
  const pick = segmented<Scenario>("Withdrawal", [["ordinary", "2 ETH, known recipient"], ["drain", "900 ETH, new recipient"]], ["ordinary"], () => void open(pick.get()).catch(say));

  const say = (error: unknown) => {
    if (closed) return;
    load.textContent = error instanceof Error ? error.message : String(error);
    if (!load.isConnected) root.prepend(load);
  };
  async function open(name: Scenario) {
    scenario = name;
    evidence = undefined;
    verify.disabled = true;
    const values = { ...shared, ...scenarios[name] } as Record<string, string>;
    for (const f of ["amount", "free", "recipient", "chain", "gate", "id"] as const) form[f].value = values[f]!;
    known.value = values.known!;
    form.model.value = pinned.model;
    form.policy.value = pinned.policy;
    verdict.set(verdictOf[name]);
    paint();
    if (!recorded.has(name)) recorded.set(name, await artifact(name + ".evidence"));
    if (closed || scenario !== name) return;
    evidence = edited(recorded.get(name)!);
    size.set(bytes(evidence.now.length));
    prompt.replaceChildren();
    time.set("");
    editor.reset();
    verify.disabled = false;
  }
  const verify = busy(key("Verify", "primary", { "data-check": "receipt" }), async () => {
    if (!evidence) return;
    let gate: ReturnType<typeof stored>;
    try { gate = stored(); } catch { paint(); return; }
    outcome.clear();
    const current = outcome.began(), changed = evidence.changed.size, amount = form.amount.value;
    const r = await checks.run("check_receipt", withdrawalBytes(gate.w), fixed(gate.digest, 32, "Digest"), evidence.now);
    if (closed || failed(r, "Receipt")) return;
    if (current()) time.set(ms(r.ms));
    if (current() && r.lines.prompt) prompt.replaceChildren(h("span", { class: "bn-label" }, "Asked"), " ",
      h("q", {}, r.lines.prompt.split(" ").map(t => words[t] ?? `⟨${t}⟩`).join("")),
      ...(r.lines.ruling ? [" ", h("span", { class: "bn-label" }, "Answered"), " ", h("q", {}, r.lines.ruling === "CLEAN" ? "safe" : "fraud")] : []));
    if (r.ok) {
      const clean = r.lines.ruling === "CLEAN";
      if (current()) outcome.show(true, `Accepted: ${r.lines.ruling}`, clean ? `The gate pays ${amount} ETH to the recipient at once.`
        : "The gate holds the withdrawal for review. The council can cancel it until the review ends.");
      log.add({ kind: "ok", title: "Receipt proves " + r.lines.ruling, tag: ms(r.ms), detail: ["claimDigest ", h("code", {}, short(r.lines.digest!, 12, 8)),
        ", rebuilt from the proof, equals the gate's."] });
      return;
    }
    const reason = r.lines.refused!;
    if (current()) outcome.show(false, reason, `The gate reverts with InvalidInferenceVerification (${REFUSAL}). The withdrawal stays pending.`);
    log.add({ kind: "refused", title: reason, tag: ms(r.ms), detail: r.lines.ruling
      ? [`The receipt proves ${r.lines.ruling} with digest `, h("code", {}, short(r.lines.digest!, 12, 8)), "; the gate expects ", h("code", {}, short(gate.digest, 12, 8)), "."]
      : changed ? [`${changed} changed ${changed === 1 ? "byte" : "bytes"} in the receipt.`] : ["The receipt is as recorded; the gate's side differs."] });
  });
  verify.disabled = true;

  // The agent bundle
  const agentOut = result(), agentTime = plate("Checked in"), agentSize = plate("Bundle"), agentText = h("pre", { class: "ga-json" });
  let bundle: Edited | undefined, pins: Uint8Array | undefined;
  const jsonAt = () => bundle ? find(bundle.now, '{"cot":') : 0;
  const agentEditor = byteEditor("Bundle", () => bundle, () => {
    const at = jsonAt(), amount = find(bundle!.now, '"amount":') + 9;
    return [["Amount", amount], ["Redacted text", at + 8], ["Layer proof", bundle!.now.length >> 1]];
  }, () => { agentOut.clear(); showJson(); });
  const showJson = () => {
    if (!bundle) return;
    const at = textAt, end = at + textLen;
    agentText.textContent = new TextDecoder().decode(bundle.now.subarray(at, end));
  };
  let textAt = 0, textLen = 0;
  const agentVerify = busy(key("Verify", "primary", { "data-check": "agent" }), async () => {
    agentOut.clear();
    const current = agentOut.began(), changed = bundle!.changed.size;
    const r = await checks.run("check_agent", pins!, bundle!.now);
    if (closed || failed(r, "Agent bundle")) return;
    if (current()) agentTime.set(ms(r.ms));
    if (r.ok) {
      if (current()) agentOut.show(true, "Accepted", "The text parses to this call, no sk- key is in it, and the drawn layer was computed correctly.");
      log.add({ kind: "ok", title: "Agent bundle", tag: ms(r.ms), detail: [r.lines.value!] });
    } else {
      if (current()) agentOut.show(false, r.lines.refused!, "The bundle does not show what it states.");
      log.add({ kind: "refused", title: r.lines.refused!, tag: ms(r.ms), detail: ["Agent bundle, " + changed + (changed === 1 ? " changed byte" : " changed bytes")] });
    }
  });
  agentVerify.disabled = true;

  // The bonded operator
  const hops = new Map<string, Edited>();
  let registry: Uint8Array | undefined;
  const hopOut = result(), hopFacts = h("div", {});
  const operator = segmented<string>("Operator", [["honest", "Runs the registered weights"], ["four-bit", "Runs 4-bit weights"]], ["four-bit"], () => { hopOut.clear(); hopFacts.replaceChildren(); hopEditor.reset(); });
  const hop = () => hops.get(operator.get());
  // key and signature(3732) || magic(8) receipt(208) genesis(32) column root(32) || heads and salts(112) ...
  const hopEditor = byteEditor("Evidence", hop, () => [["Signature", 1312], ["Receipt", 3740], ["Input row", (hop()?.now.length ?? 1) - 1]], () => { hopOut.clear(); hopFacts.replaceChildren(); });
  const judge = busy(key("Judge", "primary", { "data-check": "hop" }), async () => {
    hopOut.clear();
    const current = hopOut.began();
    const r = await checks.run("check_hop", registry!, hop()!.now);
    if (closed || failed(r, "Hop")) return;
    const n = (v?: string) => Number(v).toPrecision(6);
    if (current()) hopFacts.replaceChildren(...(r.lines.exact ? [facts([["Committed output", n(r.lines.committed)], ["Exact product", n(r.lines.exact)], ["Allowed rounding", "± " + n(r.lines.radius)]])] : []));
    if (r.ok) {
      if (current()) hopOut.show(true, "Fault proven", "One Solana transaction would slash the bond: a tenth to the payer of the answer, the rest to the treasury.");
      log.add({ kind: "ok", title: "Hop fault proven", tag: ms(r.ms), detail: [`Token ${r.lines.row}, output ${r.lines.column}: the signed output is outside the rounding contract.`] });
    } else {
      const reason = r.lines.refused!;
      if (current()) hopOut.show(false, reason, reason === "WithinRadius" ? "The output is one a compliant engine may produce. The transaction fails and the bond is untouched."
        : "The evidence shows nothing. The transaction fails and the bond is untouched.");
      log.add({ kind: "refused", title: "Hop evidence: " + reason, tag: ms(r.ms) });
    }
  });
  judge.disabled = true;

  /** `assurance` is the ERC-8551 class a gate would record for the panel's evidence. */
  const panel = (title: string, note: string | null, assurance: string | null, ...body: HTMLElement[]) => h("section", { class: "bn-panel" },
    h("header", {}, h("h2", {}, title), assurance ? h("span", { class: "bn-label" }, assurance) : null), h("div", { class: "bn-body" }, note ? h("p", { class: "bn-note" }, note) : null, ...body));

  const load = h("p", { class: "bn-note", role: "status" }, "Loading the verifier…");
  root.replaceChildren(h("div", { class: "bn ga" },
    h("header", { class: "bn-head" }, h("div", {}, h("h1", {}, "Action gate", badge("browser")),
      h("p", {}, "A bridge pays a queued withdrawal when a proof shows that Qwen3.5-0.8B called it safe. The proof is checked on this device. Change anything and check again.")), load),
    h("div", { class: "bn-split" },
      panel("What the gate stored", null, null, pick.el,
        h("div", { class: "ga-form" }, field("Amount, ETH", form.amount), field("Free balance, ETH", form.free), field("Paid before", known),
          field("Chain ID", form.chain), field("Recipient", form.recipient, true), field("Gate", form.gate, true), field("Action ID", form.id, true),
          field("Model commitment", form.model, true), field("Policy commitment", form.policy, true)),
        h("div", { class: "bn-field" }, h("span", {}, "Verdict claimed"), verdict.el), problem, commitments),
      h("div", { class: "bn-stack" },
        panel("Receipt for all 24 layers", null, "ValidityProof", h("div", { class: "bn-plates" }, size.el, time.el, bits.el), prompt, editor.el, h("div", { class: "bn-row" }, verify), outcome.el),
        h("section", { class: "bn-panel", "data-until-turn": true, "aria-label": "Checks run on this device" }, log.el))),
    h("div", { class: "ga-pair" },
      panel("A tool call, with its secret cut out", "An agent's reply held an API key. The bundle shows the redacted text, proves no sk- key is left in it, and proves one layer of the model, drawn by hash, over the prompt. It does not prove that the model wrote the text.", "No class",
        h("div", { class: "bn-plates" }, agentSize.el, agentTime.el), agentText, agentEditor.el, h("div", { class: "bn-row" }, agentVerify), agentOut.el),
      panel("A bonded answer, refuted by one output", "Without a proof, an operator signs each matrix product under its bond. Here is one output of the model's first product on the 900 ETH request, on the real weights.", "Optimistic",
        operator.el, hopEditor.el, h("div", { class: "bn-row" }, judge), hopFacts, hopOut.el)),
    panel("Beside Sekisho", null, null, h("div", { class: "ga-scroll" }, h("table", { class: "ga-table" },
      h("thead", {}, h("tr", {}, h("th", {}), h("th", { scope: "col" }, "This page"), h("th", { scope: "col" }, "Sekisho, 8 December 2026"))),
      h("tbody", {}, ...([
        ["Model", "Qwen3.5-0.8B, 24 layers, 16 tokens in", "Llama 4 Maverick, a far larger model, 1,024 tokens in"],
        ["Checked", "2.5 MB receipt, by the visitor", "356 B Groth16 wrap, by a contract on Sepolia"],
        ["On chain", "Not yet: the receipt is too large for one Ethereum transaction", "Yes, 311,721 to 748,509 gas"],
        ["Time to a proof", "9 min on a shared 16-core CPU, 30 GB of memory", "146 s for six on an H200, then 60 to 87 min of SP1 wrapping each"],
        ["Quantum attacker", "128.8 bits of work, by our ledger", "BN254: not post-quantum"],
        ["Trusted setup", "None", "Groth16 ceremony"],
      ] as const).map(([a, b, c]) => h("tr", {}, h("th", { scope: "row" }, a), h("td", {}, b), h("td", {}, c)))))),
      h("p", { class: "bn-note" }, "Sekisho's column is from ", h("a", { href: "https://github.com/Lucid-Computing/sekisho", target: "_blank", rel: "noopener" }, "its README"), ".")),
    claims(
      ["The gate contract's rules, for its compiled bytes: Dreggference.Evm.Erc8551GateMain. It is not deployed.",
        "The arithmetic of the 128.8-bit ledger: DsigReal.Qwen24lLedger.",
        "An engine that keeps the rounding contract is never convicted: Dsig.Infer.SingleHop."],
      ["The receipt, against the model root this page pins and the request built from the withdrawal.",
        "claimDigest, built once here in TypeScript and once by the verifier from the proof.",
        "The agent bundle, against its pinned weight root.",
        "The operator's ML-DSA-44 signature, the openings and the product, in exact integers, by the code the Solana program runs."],
      ["That the model root commits to Qwen's published weights.",
        "The published bounds the ledger uses. Lean does not yet show that this verifier is an instance of them.",
        "The model's judgment. The request holds three labelled examples, one of them the case being asked, and the policy reads one token.",
        "The agent bundle's proof has a 124-bit field and 32-byte digests, below the receipt's level."])));

  void (async () => {
    try {
      const r = await checks.run("load_model", await artifact("model_root.bin"));
      if (closed) return;
      if (!r.ok) throw Error(r.failed ?? r.lines.refused);
      pinned = { model: r.lines.model!, policy: r.lines.policy! };
      bits.set((Math.floor(Number(r.lines.qrom_millibits) / 100) / 10).toFixed(1) + " bits", r.lines.rounds + " rounds");
      await open(scenario);
      load.remove();
      const [b, p, reg, honest, cut] = await Promise.all(["agent.public", "agent.pins", "hop-registry.bin", "hop-honest.bin", "hop-four-bit.bin"].map(artifact));
      if (closed) return;
      bundle = edited(b!);
      pins = p;
      registry = reg;
      hops.set("honest", edited(honest!));
      hops.set("four-bit", edited(cut!));
      agentSize.set(bytes(b!.length));
      textAt = jsonAt();
      textLen = bundle.now.indexOf(0x7d, textAt) + 1 - textAt;
      showJson();
      agentEditor.reset();
      hopEditor.reset();
      agentVerify.disabled = judge.disabled = false;
    } catch (error) { say(error); }
  })();
  return () => { closed = true; checks.stop(); root.replaceChildren(); };
}
