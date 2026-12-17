import type { Flow, Run } from "./model";
import { authority } from "./authority";
import { market } from "./market";
import { inference } from "./inference";
import { interchain } from "./interchain";
import saltedPayments from "../../../../docs/notes/p3-salted-joint.json";
import payments from "../../../../docs/notes/p3-joint-delivery.json";
import { captured, solanaName, solanaTransactionUrl } from "../site";

export const number = (n: number) => n.toLocaleString("en-US");

// The swap recorded on this build's deployment (public/captures/<network>/), read
// from its manifest; flows/checks.ts replays the proofs and reads the amounts
// from the signed transaction.
const recorded = captured("swap");
const proofs = recorded?.proofs ?? [];
const proofBytes = proofs.reduce((n, p) => n + p.bytes, 0);
const recordedFact = (label: string, value: (r: NonNullable<typeof recorded>) => string): [string, string] =>
  [label, recorded ? value(recorded) : "not recorded"];
export const swap: Flow = {
  id: "swap",
  title: "Atomic swap",
  platform: solanaName(),
  method: "Proof replay",
  chapter: [8.4, "sec-exchange"],
  links: [["Swap", "swap"], ...(recorded ? [["Transaction history", "explorer/" + recorded.signature] as [string, string]] : [])],
  environment: recorded
    ? solanaName() + " · " + new Date(recorded.block_time * 1000).toISOString().slice(0, 10) + " · Slot " + number(recorded.slot) + " · Everyday80"
    : solanaName() + " · no swap recorded on this deployment",
  actors: ["Trader", "Relayer", "Verifier", "Pool"],
  runs: [
    {
      id: "devnet",
      name: "Recorded fill",
      metrics: [
        recordedFact("Proofs", r => String(r.proofs.length)),
        recordedFact("Proof bytes", () => number(proofBytes)),
        recordedFact("Settlement CU", r => number(r.cu)),
      ],
      outcome: recorded
        ? "The pool accepted the exchange. The order was marked spent and the temporary proof account was closed."
        : "No swap was recorded on this deployment, so this run has no transaction to replay.",
      steps: [
        {
          from: 0,
          to: 1,
          label: "Minimum return",
          body: "The trader authorizes the order with a shielded note. The minimum is public. The public statement does not name the input note.",
          facts: [["Public", "minimum, mints, schedule"], ["Private", "input note, owner"]],
        },
        {
          from: 1,
          to: 2,
          label: "Proof upload",
          body: "The relayer sends the proof in chunks. Its verification key is registered for this pool.",
          facts: [
            recordedFact("Proof size", () => number(proofBytes) + " B"),
            recordedFact("Stage transactions", r => number(r.proofs.reduce((n, p) => n + p.transactions, 0))),
          ],
        },
        {
          from: 2,
          to: 2,
          label: "Order verification",
          body: "The verifier advances over several transactions. It returns a receipt containing a digest of the statement and the key it used.",
          facts: [recordedFact("Proofs", r => r.proofs.map(p => p.kind).join(" + ")), ["Receipt", "80 B"]],
        },
        {
          from: 1,
          to: 3,
          label: "Atomic settlement",
          body: "A single settlement transaction moves both token balances. The pool records the spent order and inserts the proceeds commitment.",
          facts: [recordedFact("Slot", r => number(r.slot)), recordedFact("Compute units", r => number(r.cu))],
        },
        {
          from: 3,
          to: 1,
          label: "Staging account closure",
          body: "The proof account closes at settlement. Its temporary balance returns to the relayer. The marker that prevents another fill stays on chain.",
          facts: [recordedFact("Settlement fee", r => number(r.fee) + " lamports")],
        },
      ],
      retained:
        "The trader needs the note opening and an authentication path to spend the proceeds. The public receipt alone cannot spend them.",
      limit:
        "Replaying this captured proof checks its relation to the public statement and registered key. The capture supplies the Solana history. The browser does not independently validate network finality.",
    },
  ],
  sources: [
    ...(recorded ? [["Solana transaction", solanaTransactionUrl(recorded.signature)] as [string, string]] : []),
    ["Statement decoder", "dreggference/web/src/coreceipt.ts"],
    ["Proof verifier", "dreggference/web/explorer/verify/src/lib.rs"],
  ],
};

type PaymentBatch = (typeof saltedPayments.runs)[number] | (typeof payments.runs)[number];
const batches: PaymentBatch[] = [...saltedPayments.runs, ...payments.runs].sort((a, b) =>
  Number("rankCheck" in b) - Number("rankCheck" in a) || b.result.width - a.result.width,
);
const batchId = (batch: PaymentBatch) =>
  ("rankCheck" in batch ? "salted-" : "group-") + batch.result.width;

export function paymentBatch(id: string): PaymentBatch {
  const batch = batches.find((b) => batchId(b) === id);
  if (!batch) throw Error("Unknown payment group");
  return batch;
}
function paymentRun(batch: PaymentBatch): Run {
  const { result: r, phases } = batch;
  const salted = "rankCheck" in batch;
  const [pay, exit] = phases;
  if (
    !pay ||
    !exit ||
    pay.exit ||
    !exit.exit ||
    !r.batchSettled ||
    !r.encryptedDelivery ||
    r.coldScans !== r.width ||
    r.spentRescans !== r.width ||
    r.invoiceRetained ||
    !r.emptyReserves ||
    pay.total + exit.total !== r.throughExit ||
    r.controlThroughExit !== pay.controlTotal + exit.controlTotal
  )
    throw Error("Incomplete recorded batch");
  return {
    id: batchId(batch),
    name: (salted ? "Salted" : "Original") + " · " + r.width + " wallets",
    metrics: [
      ["Recipients", String(r.width)],
      ["Total withdrawn", number(r.allPaidWei) + " wei"],
      ["Gas saved", ((1 - r.throughExit / r.controlThroughExit) * 100).toFixed(1) + "%"],
    ],
    outcome:
      "Every wallet found its private payment and withdrew independently. Rescanning after withdrawal showed zero spendable notes.",
    steps: [
      {
        from: 0,
        to: 1,
        label: "Receiving addresses",
        body: "Each recipient gives the sender a public wallet descriptor and closes the browser. The sender chooses each note’s salt.",
        facts: [
          ["Wallets", String(r.width)],
          ["Saved invoices", "0"],
        ],
      },
      {
        from: 1,
        to: 2,
        label: "Independent proofs",
        body: "Each sender makes a payment proof. A relay combines a computation common to those proofs into one public certificate.",
        facts: [
          ["Proofs", String(pay.proofBytes.length)],
          ["Certificate gas", number(pay.batch.gas)],
        ],
      },
      {
        from: 2,
        to: 3,
        label: "Payment publication",
        body: "Another submitter can recover the shared calculation from the public record. Each payment includes encrypted delivery data for its recipient.",
        facts: [
          ["Memo", number(r.memoBytes) + " B"],
          ["Transfer phase gas", number(pay.total)],
        ],
      },
      {
        from: 3,
        to: 0,
        label: "Wallet recovery",
        body: "Fresh browser contexts scan the history with their own credentials. Each wallet reconstructs one spendable note without the sender.",
        facts: [
          ["Successful scans", String(r.coldScans)],
          ["Proof rate", String(r.rate)],
          ["Disclosure screen", salted && batch.rankCheck ? "Enabled" : "Off"],
        ],
      },
      {
        from: 0,
        to: 3,
        label: "Withdrawal and rescan",
        body: "Each recipient creates an exit proof. The vault pays out the notes and a second scan finds no unspent balance.",
        facts: [
          ["Total paid", number(r.allPaidWei) + " wei"],
          ["Exit phase gas", number(exit.total)],
        ],
      },
    ],
    retained:
      "The wallet needs its credential, the pinned vault identity and the history of encrypted deliveries and spent notes. A sender can disappear after delivery.",
    limit:
      "These are local DirectP3Lab experiments with test credentials. Totals include root publication and exits, exclude setup and funding, and establish no production privacy guarantee.",
  };
}
const paymentsFlow: Flow = {
  id: "payments",
  title: "Private payment",
  platform: "Osaka · Local fixture",
  method: "Gas comparison",
  chapter: [19, "ch-browser"],
  links: [["Send", "send"], ["Ethereum receipts", "ethereum"]],
  environment: "Osaka Anvil · Local fixture · Chrome · Experimental DirectP3Lab",
  actors: ["Recipient", "Sender", "Relayer", "Vault"],
  runs: batches.map(paymentRun),
  sources: [
    ["Salted payment measurements", "docs/notes/p3-salted-joint.md"],
    ["Full cash-out", "docs/notes/p3-cash-out.md"],
    ["Two-note withdrawals", "docs/notes/p3-paired-exits.md"],
    ["Payments with change", "docs/notes/p3-change-joint.json"],
    ["Three-recipient receipts", "docs/notes/p3-split-delivery.json"],
    ["Salted receipts", "docs/notes/p3-salted-joint.json"],
    ["Encrypted delivery", "docs/notes/p3-joint-delivery.md"],
    ["Gas receipts", "docs/notes/p3-joint-delivery.json"],
    ["Sponsor limits","docs/notes/p3-sponsor.md"],
    ["Wallet discovery", "docs/notes/p3-spendable.md"],
  ],
};

export const frames = [527256, 526392, 527064, 526872, 526776, 525608, 524376, 525240];
const recursion: Flow = {
  id: "recursion",
  title: "Recursive history",
  platform: "SemVM · Local fixture",
  method: "Statement replay",
  chapter: [18, "ch-recursion"],
  links: [["Browser prover", "lab/prover"]],
  environment: "SemVM payment book · Local fixture · Sheetpan recursion",
  actors: ["Payer", "Issuer", "Successor", "Receiver"],
  runs: [
    {
      id: "chain",
      name: "32 calls",
      outcome:
        "A fresh receiver checked 43 transfers using the last frame, its own starting state and the expected result.",
      metrics: [
        ["Transfers", "43"],
        ["Final proof", "525,240 B"],
        ["Final check", "20 ms"],
      ],
      steps: [
        {
          from: 0,
          to: 1,
          label: "Account registration",
          body: "The receiver fixes the payment program and the initial state. The payer starts with one million units.",
          facts: [
            ["Starting balance", "1,000,000"],
            ["Fee per transfer", "1 unit"],
          ],
        },
        {
          from: 1,
          to: 2,
          label: "First proof",
          body: "An issuer certifies four calls and hands off the result. A single call may cover one or two transfers.",
          facts: [
            ["Calls", "4"],
            ["Proof", "527,256 B"],
          ],
        },
        {
          from: 2,
          to: 2,
          label: "Proof extension",
          body: "Each issuer checks the previous proof inside the next computation. The frame keeps the same capacity while the number of confirmed calls grows.",
          facts: [
            ["Issuers", "8"],
            ["Frame", "616,960 B"],
          ],
        },
        {
          from: 2,
          to: 3,
          label: "Final balances",
          body: "The payer has 999,003 units left. The recipient has 954, and 43 went to fees. All one million units are accounted for.",
          facts: [
            ["Received", "954"],
            ["Fees", "43"],
            ["Check after setup", "20 ms"],
          ],
        },
      ],
      retained:
        "The receiver needs the registration for this exact version, trusted initial state, expected final state, number of calls and final proof frame.",
      limit:
        "This run used public inputs and a specific registered payment program. The browser replays the payment statement and checks the frame fingerprint and two Merkle roots. It does not verify the full recursive proof or establish network consensus.",
    },
  ],
  sources: [
    ["Endpoint experiment", "docs/notes/endpoint-recursion.md"],
    ["Payment semantics", "panzk/crates/panzk-zkvm/tests/sem_payment/PaymentBook.lean"],
  ],
};

export const flows = [swap, paymentsFlow, market, interchain, inference, authority, recursion];
