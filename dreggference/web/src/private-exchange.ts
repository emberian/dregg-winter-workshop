// An unsigned, local LiteSVM run. No wallet, network or transaction submission.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { pathTrace, statement } from "./coreceipt";
import { bytesToHex, concatBytes, hexToBytes, textBytes } from "./encoding";
import styles from "./private-exchange.css?url";
import report from "../../../docs/notes/fi-private-exchange.json";

const { chain, legs, fixture, settlement: pair, controls } = report;
const amounts = fixture.entries;
const labels = ["Alice", "Bob"];
const n = (v: number) => v.toLocaleString("en-US");
const short = (s: string) => s.slice(0, 10) + "…" + s.slice(-6);
const hash = (...parts: Uint8Array[]) => turboshake256(concatBytes(...parts), { D: 31, dkLen: 32 });

function el<K extends keyof HTMLElementTagNameMap>(tag: K, cls = "", ...children: (Node | string)[]) {
  const node = document.createElement(tag);
  if (cls) node.className = cls;
  node.append(...children);
  return node;
}
const div = (cls: string, ...children: (Node | string)[]) => el("div", cls, ...children);
const code = (s: string) => el("code", "ex-hash", s);
const muted = (s: string) => el("p", "ex-text", s);
function select(label: string, options: string[]) {
  const picker = el("select", "ex-path-picker");
  picker.setAttribute("aria-label", label);
  options.forEach(name => picker.add(new Option(name)));
  return picker;
}

// Rebuild each 42-word statement, binding the stage's public writer as
// both relay and withdrawal address. Neither is the private payee address.
function checkPair() {
  const cms = pair.outputs.map(({ commitment }) => hexToBytes(commitment, 32));
  const paths = pair.outputs.map(({ index, path }, i) => {
    const trace = pathTrace(bytesToHex(cms[i]!), index, path);
    return { trace, matches: index === pair.beforeCount + i && trace.at(-1) === pair.afterRoot };
  });
  const statements = legs.map((leg, i) => {
    const words = hexToBytes(leg.wordsHex, 42 * 8);
    const writer = hexToBytes(leg.writer, 32), scope = hexToBytes(chain.scope, 32);
    const route = hash(textBytes("DRGJS5/ROUTE/v1"), writer, writer, scope);
    const binding = hash(textBytes("DRGJS5/BIND/v1"), route, new Uint8Array(16), hexToBytes(leg.memoHash, 32));
    const fields = concatBytes(hexToBytes(pair.beforeRoot, 32), scope,
      ...leg.nullifiers.map(nf => hexToBytes(nf, 32)), cms[2 * i]!, cms[2 * i + 1]!);
    const rebuilt = concatBytes(fields, new Uint8Array(48), binding, words.slice(272));
    const computed = statement(rebuilt);
    return { computed, matches: computed === leg.statementsRoot && bytesToHex(rebuilt) === leg.wordsHex &&
      leg.commitments.length === 2 && leg.commitments.every((cm, j) => cm === bytesToHex(cms[2 * i + j]!)) };
  });
  return { paths, statements, cms };
}

function verifier() {
  const outputs = pair.outputs.map(({ index }, i) => {
    const leg = Math.floor(i / 2);
    return "Leaf " + index + " · " + labels[leg] + (i % 2 ? "’s change" : " → " + labels[1 - leg]);
  });
  const picker = select("Inspect output", outputs);
  const run = el("button", "primary", "Verify both payments");
  const status = el("output");
  const trace = div("ex-trace");
  const detail = el("details", "", el("summary", "", "Hashes and 12 path levels"), trace);
  const panel = div("ex-check",
    div("ex-row", el("h3", "", "Which notes reached the pool?"), run),
    muted("Check the accepted pair in this browser against the recorded Pool5 root. Choose a payment or change note to follow its 12-level path."),
    div("ex-row", picker, status), detail,
    muted("These checks use the roots in this recording. They cannot validate the proofs, identify an owner, reveal a value or establish chain finality."));
  function verify() {
    const i = picker.selectedIndex;
    trace.replaceChildren();
    try {
      if (pair.outputs.length !== 4 || pair.afterCount !== pair.beforeCount + 4 || legs.length !== 2 ||
          legs[0]!.writer === legs[1]!.writer || new Set(legs.flatMap(l => l.nullifiers)).size !== 4)
        throw Error("Expected two writers, four nullifiers and four new outputs.");
      const { paths, statements, cms } = checkPair();
      const accepted = paths.filter(p => p.matches).length, bound = statements.filter(s => s.matches).length;
      status.dataset.good = String(accepted === 4 && bound === 2);
      status.textContent = bound + "/2 statements match · " + accepted + "/4 paths reach the recorded root";
      const selected = pair.outputs[i]!, steps = paths[i]!.trace;
      const leg = Math.floor(i / 2);
      trace.append("Computed statement", code(statements[leg]!.computed), "Recorded statement", code(legs[leg]!.statementsRoot),
        "Output commitment", code(bytesToHex(cms[i]!)), "Computed root", code(steps.at(-1)!), "Recorded root", code(pair.afterRoot));
      selected.path.forEach(({ position, siblings }, j) => {
        const children = siblings.slice();
        children.splice(position, 0, j ? steps[j - 1]! : bytesToHex(cms[i]!));
        trace.append(el("details", "", el("summary", "", "Level " + (j + 1) + " · slot " + position + " → " + short(steps[j]!)),
          ...children.map((cm, k) => code((k === position ? "→ " : k + " ") + cm)), code("= " + steps[j]!)));
      });
    } catch (error) {
      status.dataset.good = "false";
      status.textContent = error instanceof Error ? error.message : "Invalid recording";
    }
  }
  run.onclick = picker.onchange = () => {
    verify();
    detail.open = true;
  };
  verify();
  return panel;
}

function meter(label: string, value: string) {
  return div("", el("dt", "", label), el("dd", "", value));
}

export function buildExchange(): HTMLElement {
  const sheet = el("link");
  sheet.rel = "stylesheet";
  sheet.href = styles;
  const role = select("View as", ["Test amounts", "Alice’s wallet", "Bob’s wallet", "Relay"]);
  const wallets = labels.map(() => div("ex-wallet"));
  const wires = labels.map(() => div("ex-wire"));
  const caption = div("ex-caption");
  const face = div("ex-face", div("ex-strip", "View as", role),
    div("ex-flow", wallets[0]!, div("ex-wires", ...wires), wallets[1]!), caption);
  let selection = 0;
  function perspective() {
    const solo = selection === 1 || selection === 2 ? selection - 1 : -1;
    const refused = selection >= 3;
    const actor = role.selectedIndex - 1;
    const relay = actor === 2;
    amounts.forEach(({ input, change, asset, paid }, i) => {
      if (solo !== -1 && i !== solo) {
        wallets[i]!.replaceChildren(el("b", "", relay ? "Peer" : labels[i]!),
          el("span", "", relay ? "Unknown" : "Receives"), el("small", "", "No payment out"));
        wires[i]!.textContent = "No return";
        return;
      }
      const known = actor === -1 || actor === i;
      wallets[i]!.replaceChildren(el("b", "", relay ? "Writer " + (i + 1) : labels[i]!),
        el("span", "", known ? input + " " + asset : relay ? legs[i]!.writer.slice(0, 8) + "…" : "Not shown"),
        el("small", "", known ? (refused ? "No new note" : change + " change") : relay ? "public key" : "input + change"));
      wires[i]!.textContent = relay ? "2 outputs" : paid + " " + asset;
    });
    if (relay && solo !== -1) {
      caption.textContent = "This transaction exposes one writer, two nullifiers, two commitments and a memo hash. A standalone payment gives the relay no proof of a return payment.";
    } else if (relay) {
      caption.textContent = "The relay sees both writers, four nullifiers, four commitments and two memo hashes. The transaction omits the trade amounts. This test report publishes them. Timing, funding and memo hints can still link wallets.";
    } else if (refused) {
      caption.textContent = "Both amounts are proposed. Neither wallet gets a new note from this attempt.";
    } else if (solo !== -1) {
      const entry = amounts[solo]!;
      caption.textContent = labels[1 - solo] + " gets " + entry.paid + " " + entry.asset + ". " +
        labels[solo] + " gets " + (actor === 1 - solo ? "" : entry.change + " " + entry.asset + " in ") +
        "change, with no guarantee of a payment back.";
    } else if (actor === -1) {
      caption.textContent = "Two test assets, one funded note and one dummy per wallet. Each payment creates a note for the other wallet and a change note for the sender.";
    } else {
      const other = amounts[1 - actor]!;
      const entry = amounts[actor]!;
      caption.textContent = labels[actor] + " knows both agreed amounts. After reopening the original pair, this wallet recovered " +
        other.paid + " " + other.asset + " and " + entry.change + " " + entry.asset + " in change from the encrypted memos.";
    }
  }
  role.onchange = perspective;
  const cases = ["Atomic pair", "Alice only", "Bob only", "Wrong payment", "Wrong writer", "Replay"];
  const buttons = cases.map(name => el("button", "", name));
  const options = div("ex-options", ...buttons);
  options.setAttribute("aria-label", "Recorded transaction");
  options.setAttribute("role", "group");
  const result = div("ex-result");
  result.setAttribute("aria-live", "polite");
  function choose(index: number) {
    selection = index;
    perspective();
    buttons.forEach((button, i) => button.setAttribute("aria-pressed", String(i === index)));
    const single = index === 1 || index === 2;
    const refusal = [controls.changedPayment, controls.changedWriter, controls.replay][index - 3];
    const failure = [
      "Bob’s payment commitment disagreed with his proof. The second instruction failed, rolling back the first.",
      "The sponsor replaced Bob as stage writer. Bob’s proof stage belongs to its original writer.",
      "The original markers are already spent. Keeping both proof receipts cannot make the inputs reusable.",
    ][index - 3];
    wires.forEach((wire, i) => {
      wire.dataset.state = refusal ? "refused" : single && i !== index - 1 ? "idle" : "active";
    });
    if (refusal) {
      const title = el("b", "", "Pair refused · " + refusal.error);
      title.dataset.good = "false";
      result.replaceChildren(title, el("p", "", failure!),
        muted("Failed instruction " + (refusal.instruction + 1) + " of 2 · " + n(refusal.cu) + " compute units · no new outputs"));
      return;
    }
    const tx = single ? legs[index - 1]!.standalone : pair;
    const title = el("b", "", single ? labels[index - 1] + "’s payment accepted alone" : "Both payments accepted together");
    title.dataset.good = "true";
    result.replaceChildren(title, el("p", "", single ?
      "A writer can authorize their own payment separately. This trial used the original pool and required no payment in return." :
      "Two JoinSplit instructions share one transaction. Both wallets must authorize the same pair with their own writer keys. A third signer pays the fee. Neither proof requires a return payment or sets a deadline."),
      el("dl", "ex-metrics", meter("Settlement", n(tx.bytes) + " B"), meter("Compute units", n(tx.cu)),
        meter("Signers required", String(tx.signatures)), meter("Fee · lamports", n(tx.feeLamports))));
  }
  buttons.forEach((button, i) => { button.onclick = () => choose(i); });
  choose(0);

  const download = el("a", "ex-file", "Save recording ↓");
  download.download = "fi-private-exchange.json";
  download.href = "data:application/json;charset=utf-8," + encodeURIComponent(JSON.stringify(report, null, 2));
  const separate = legs.map(l => l.standalone);
  const totals = pair.totals;
  const costs = el("details", "", el("summary", "", "Compare settlement and proof costs"),
    div("ex-trace",
      muted("The two standalone trials started independently. Combining them saves " + n(separate.reduce((s, tx) => s + tx.feeLamports, 0) - pair.feeLamports) + " lamports in settlement fees. Both proof stages are still required."),
      el("dl", "ex-metrics",
        meter("Separate packets", n(separate.reduce((s, tx) => s + tx.bytes, 0)) + " B"),
        meter("Compute units", n(separate.reduce((s, tx) => s + tx.cu, 0))),
        meter("Fees · lamports", n(separate.reduce((s, tx) => s + tx.feeLamports, 0)))),
      ...legs.map((leg, i) => div("", el("b", "", labels[i]! + " · " + n(leg.proofBytes) + " B proof · " + n(leg.packets) + " stage packets"),
        code("Writer " + leg.writer), code("Statement " + leg.statementsRoot))),
      muted("The final v1 transaction is " + n(pair.bytes) + " bytes. The largest staging packet is " +
        n(Math.max(...legs.map(l => l.maxPacketBytes))) + " bytes. These sizes assume v1 support."),
      el("b", "", "Both proof stages and paired settlement"),
      el("dl", "ex-metrics", meter("Packets", n(totals.packets)), meter("Traffic", n(totals.bytes) + " B"),
        meter("Compute units", n(totals.cu)), meter("Fees · lamports", n(totals.feeLamports))),
      muted("Spent markers retain another " + n(pair.markerLamports) + " lamports. The public withdrawal and relay fee are zero. The public recipient and relay fields name each writer. The private payee receives an encrypted note.")));
  return div("exchange", sheet,
    div("ex-row", el("h2", "", "Paired exchange"), download),
    muted("Can Alice pay without getting Bob’s payment? Compare the pair with either payment alone, then switch views to see what each party learns."),
    muted("Unsigned LiteSVM recording · synthetic pool · signature checks disabled · no submission"),
    face, options, result, costs, verifier());
}
