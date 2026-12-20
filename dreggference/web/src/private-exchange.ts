// Two separate local LiteSVM captures. No wallet, network or transaction submission.
import { ed25519 } from "@noble/curves/ed25519.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { pathTrace, statement } from "./coreceipt";
import { base58ToBytes, bytesToHex, concatBytes, hexToBytes, textBytes } from "./encoding";
import styles from "./private-exchange.css?url";
import signed from "../../../docs/notes/fi-private-exchange-signed.json";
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

function saveRun(title: string, filename: string, data: object) {
  const download = el("a", "ex-file", title + " ↓");
  download.download = filename;
  download.href = "data:application/json;charset=utf-8," + encodeURIComponent(JSON.stringify(data, null, 2));
  return download;
}

// Check the captured Solana v1 layout only. Its mask 12 selects two 4-byte
// budget fields after the public keys. The instruction headers precede data.
function checkSigners(tx: typeof signed.authorization.pair, stages: number[], changed = false) {
  const { messageHex, signers } = tx;
  const bytes = hexToBytes(messageHex), count = stages.length;
  const key = (index: number) => bytesToHex(bytes.slice(42 + index * 32, 74 + index * 32));
  const headers = 42 + 32 * bytes[41]! + 8, start = headers + 4 * count;
  const original = signed.authorization.pair.signers;
  const expected = [original[0]!.key, ...stages.map(i => signed.legs[i]!.writer)];
  if (bytes[0] !== 0x81 || bytes[1] !== count + 1 || bytes[40] !== count ||
      new DataView(bytes.buffer).getUint32(4, true) !== 12 || bytes.length !== start + 315 * count ||
      signers.length !== count + 1 || key(0) !== expected[0] || new Set(expected).size !== count + 1 ||
      signers.some(({ key: k }, i) => key(i) !== k || !expected.includes(k)))
    throw Error("Unexpected v1 message or writer set.");
  stages.forEach((leg, i) => {
    const h = headers + 4 * i, ix = start + 315 * i;
    const { writer, wordsHex, memoHash } = signed.legs[leg]!;
    const words = hexToBytes(wordsHex, 336);
    const body = concatBytes(Uint8Array.of(103), words.slice(0, 32), words.slice(64, 240),
      words.slice(272), hexToBytes(memoHash, 32), Uint8Array.of(0));
    const data = bytes.slice(ix + 9, ix + 315);
    const badPayment = changed && i === 1;
    if (key(bytes[h]!) !== bytesToHex(base58ToBytes(chain.program)) || bytes[h + 1] !== 9 ||
        bytes[h + 2] !== 50 || bytes[h + 3] !== 1 || key(bytes[ix]!) !== writer ||
        data.some((b, j) => b !== body[j] && !(badPayment && j >= 97 && j < 129)) ||
        (badPayment && bytesToHex(data) === bytesToHex(body)))
      throw Error("The recorded JoinSplit does not match its payment.");
    if (count === 1 && signers[1]!.signature !== original.find(s => s.key === writer)?.signature)
      throw Error("The isolated payment used a different signature.");
  });
  return signers.map(s => ed25519.verify(hexToBytes(s.signature, 64), bytes, hexToBytes(s.key, 32), { zip215: false }));
}

function signedRun() {
  const { authorization, rollback, recoveredBalances: balances, fixture } = signed;
  if (signed.mode !== "signed-local" || signed.network || signed.coreSha256 !== chain.coreSha256 ||
      signed.verifierSha256 !== chain.verifierSha256 || !rollback.poolUnchanged || !rollback.stagesUnchanged ||
      !rollback.markersAbsent || !rollback.writersUnchanged || !fixture.recovered)
    return muted("Signed recording inconsistent with the local rollback and recovery exercise.");
  const table = el("table", "ex-signatures",
    el("thead", "", el("tr", "", ...["Message", "Sponsor", "Writers", "LiteSVM"].map(label => el("th", "", label)))));
  const rows = el("tbody");
  table.append(rows);
  const status = div("ex-signed-check");
  status.setAttribute("role", "status");
  const check = el("button", "", "Check signatures");
  function verify() {
    rows.replaceChildren();
    try {
      const cases = [
        ["Alice only", checkSigners(authorization.split[0]!, [0]), "Refused"],
        ["Bob only", checkSigners(authorization.split[1]!, [1]), "Refused"],
        ["Wrong payment", checkSigners(authorization.changedPayment, [0, 1], true), "Rolled back"],
        ["Both payments", checkSigners(authorization.pair, [0, 1]), "Accepted"],
      ] as const;
      for (const [label, [payer, ...writers], outcome] of cases) {
        const valid = writers.filter(Boolean).length;
        const cell = el("td", "", valid + "/" + writers.length + " valid");
        cell.dataset.good = String(valid === writers.length);
        rows.append(el("tr", "", el("td", "", label), el("td", "", payer ? "Valid" : "Invalid"), cell, el("td", "", outcome)));
      }
      const matches = cases.every(([, [payer, ...writers]], i) => payer && writers.every(ok => ok === (i >= 2)));
      status.dataset.good = String(matches);
      status.textContent = matches ? "Ed25519 · both writer signatures fail when reused alone." : "Signature checks disagree with the recording.";
    } catch (error) {
      status.dataset.good = "false";
      status.textContent = error instanceof Error ? error.message : "Invalid signed recording";
    }
  }
  check.onclick = verify;
  verify();
  const balancesText = (row: number[]) => row.map((v, i) => n(v) + " " + fixture.entries[i]!.asset).join(" + ");
  const total = fixture.entries.map((_, j) => balances.reduce((sum, row) => sum + row[j]!, 0));
  return div("ex-signed",
    div("ex-row", el("h3", "", "Can the sponsor split a signed pair?"),
      saveRun("Signed record", "fi-private-exchange-signed.json", signed)),
    muted("Separate LiteSVM run · fresh test wallets and synthetic pool · signatures enabled · offline"),
    el("p", "", "The sponsor signed each shorter message and reused the remaining writer’s signature from the pair. This browser checks the signatures. The last column shows what the local bank recorded."),
    table, div("ex-row", status, check),
    el("p", "", "All three signers also signed a pair with the wrong payment. Instruction " +
      (rollback.failedInstruction + 1) + " failed (" + rollback.error + "). The bank rolled back the first payment, left both proof stages intact and charged the sponsor " +
      n(signed.failedFeeLamports) + " lamports."),
    el("details", "", el("summary", "", "What did the wallets recover?"),
      div("ex-trace",
        muted("The original pair then settled in that bank for " + n(signed.successFeeLamports) + " lamports. It closed " +
          signed.closedStages + " proof stages and created " + signed.markers + " spent markers."),
        el("dl", "ex-metrics", ...balances.map((row, i) => meter(labels[i]!, balancesText(row))), meter("Total", balancesText(total))),
        muted("The reopened wallets scanned encrypted memos against the projected root. The bank reached that same root. An unrelated test wallet opened " + signed.unrelatedWalletOpenings + " notes."),
        code(signed.afterRoot))));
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
  const cases = ["Both payments", "Alice only", "Bob only", "Wrong payment", "Wrong writer", "Replay"];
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
      "The program accepts either payment on its own with separate authorization. A signature on the pair cannot authorize a single payment." :
      "Both payments succeed or fail together in one transaction. Each wallet must control its writer key and authorize only the pair. The program also accepts separately authorized payments. Neither proof sets a deadline."),
      el("dl", "ex-metrics", meter("Settlement", n(tx.bytes) + " B"), meter("Compute units", n(tx.cu)),
        meter("Signers required", String(tx.signatures)), meter("Fee · lamports", n(tx.feeLamports))));
  }
  buttons.forEach((button, i) => { button.onclick = () => choose(i); });
  choose(0);

  const download = saveRun("Unsigned record", "fi-private-exchange.json", report);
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
  const transaction = el("a", "", "See the public Devnet swap ↗");
  transaction.href = "https://explorer.solana.com/tx/57xzpSgVSx3Gb2iyEoUdY7sTzq9Hqe93xXvca2k1YjHKu97LCuSpcQqsU1TywaXzyKV2dTYVq3UokGxU8g31Zfmx?cluster=devnet";
  transaction.target = "_blank";
  transaction.rel = "noopener noreferrer";
  const guide = el("a", "", "How to reproduce these checks ↗");
  guide.href = "https://github.com/emberian/dregg-winter-workshop/blob/820d2f414f317c2db1a85fa303b2325213cdb22c/docs/notes/fi-private-exchange.md";
  guide.target = "_blank";
  guide.rel = "noopener noreferrer";
  const compare = div("ex-visibility",
    el("p", "", el("strong", "", "Wallet · public AMM"), "The pool hides the input notes. The trade publishes both tokens, the amount, minimum, fill and a reusable owner root. ", transaction),
    el("p", "", el("strong", "", "Workshop · bilateral test"), "Alice and Bob agree privately. Their public payment statements omit the traded assets, amounts and recipients. The sponsor can link the two payments. ", guide));
  return div("exchange", sheet,
    div("ex-row", el("h2", "", "Paired exchange"), download),
    muted("Can Alice pay without getting Bob’s payment? Compare the pair with either payment alone, then switch views to see what each party learns."),
    compare,
    muted("Unsigned LiteSVM recording · synthetic pool · signature checks disabled · no submission"),
    face, options, result, costs, verifier(), signedRun());
}
