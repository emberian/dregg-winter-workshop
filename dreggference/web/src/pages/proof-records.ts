// The proof artifacts the gallery shows: what each establishes, whether a
// verifier for it runs in this browser, and the measurement recorded where
// none does.
import { captured, solanaName, type CaptureRecord, type CaptureRole } from "../site";
export type ProofRecord = {
  id: string;
  /** Short name for a turn in the log. */
  short: string;
  title: string;
  /** `browser`: a WebAssembly verifier checks the bundled artifact here.
   *  `recorded`: measured by a test; no browser verifier ships.
   *  `unmeasured`: the circuit and statement exist; no run has been recorded. */
  status: "browser" | "recorded" | "unmeasured";
  statement: string;
  /** The Lean theorem that the circuit computes the statement. */
  lean?: string;
  numbers: [string, string][];
  /** Where timings were measured. */
  measuredOn?: string;
  /** Where to act on it or read more: a hash route and the link's text. */
  link?: [href: string, text: string];
  /** The recorded settlement whose proofs the gallery verifies here
   *  (verify-here.ts reads its signature from the deployment's captures). */
  verify?: CaptureRole;
};

const number = (n: number) => n.toLocaleString("en-US");
const kindName: Record<string, string> = { transfer: "Proof", funding: "Funding proof", fill: "Fill proof", payword: "Proof" };

// A Solana card reads every number from the capture recorded on this build's deployment
// (public/captures/<network>/captures.json). Without a capture there is no card.
function solanaRecord(role: CaptureRole, id: string, short: string, title: string, statement: (r: CaptureRecord) => string): ProofRecord[] {
  const r = captured(role);
  if (!r) return [];
  return [{
    id, short, title: title + " on " + solanaName(), status: "browser",
    statement: statement(r),
    numbers: [...r.proofs.map(p => [kindName[p.kind]!, number(p.bytes) + " B"] as [string, string]),
      ["Compute units", number(r.cu)], ["Parameters", "Everyday80"]],
    link: ["#explorer/" + r.signature, "Inspect the transaction →"], verify: role,
  }];
}

export const proofRecords: ProofRecord[] = [
  ...solanaRecord("transfer", "joinsplit", "Private send", "A private send",
    () => "Two notes in the Pool5 tree were spent and two new notes created with the same total, without publishing amounts or owners."),
  ...solanaRecord("swap", "swap", "Swap", "A swap",
    r => r.proofs.length > 1
      ? "The funding proof spends two pool notes into a sell order; the fill proof spends that order and commits its proceeds to one new note. The token exchange itself is public."
      : "The proof spends one order note and commits its proceeds to one new note. The token exchange itself is public."),
  ...solanaRecord("payword", "payword", "PayWord close", "A PayWord channel closed",
    () => "The proof spends the channel's note, pays the earned ticks to the payee as a new note and refunds the rest to the payer. Neither the amount nor the tick count is published."),
  {
    id: "sepolia", short: "Sepolia spends", title: "Three private spends on Ethereum Sepolia", status: "recorded",
    statement: "Each proof spends notes under the vault's published root, and the Sepolia verifier contract accepted it. The two exits pay 150 and 50 wei to a public address.",
    numbers: [["Transfer proof", "63,520 B, 11,739,401 gas"], ["Exit proof", "63,648 B, 11,259,423 gas"], ["Exit proof", "63,616 B, 11,246,440 gas"]],
    link: ["#image/sepolia", "Walk through it →"],
  },
  {
    id: "history", short: "Recursive history", title: "43 transfers checked from one final proof", status: "recorded",
    statement: "A fresh receiver accepted 43 payment-book transfers from the registered key, its own starting state, the expected final state, the call count and one final proof.",
    numbers: [["Final proof", "525,240 B"], ["Frame", "616,960 B"], ["Calls", "32"], ["Final check", "20 ms"]],
    link: ["#protocol/recursion", "Replay its statement →"],
  },
  {
    id: "cycle", short: "Recursive cycle", title: "A history proved one step at a time", status: "recorded",
    statement: "The receipt's state is reached from the registered start by exactly the stated number of applications of the registered step program. Receipts are transparent, not hiding.",
    lean: "PanZk.Zkvm.CycleSound.reaches",
    numbers: [["Receipt", "323 to 327 KB at every depth"], ["Step", "about 3 s"], ["Receiver's check", "0.09 s"],
      ["33 escrow calls in one step", "42.6 s, 326,448 B"], ["Its check", "1.95 s"]],
    measuredOn: "Mac, 4 threads, 2026-12-17",
  },
  {
    id: "weth9", short: "Lifted WETH9", title: "A WETH9 transfer, from its deployed bytecode", status: "unmeasured",
    statement: "The deployed WETH9 bytes on the recorded call data either halt exceptionally or return 1 and write the two published balances. Storage words are public words, not openings against a state root.",
    lean: "Weth9Prove.transfer_proved",
    numbers: [["Circuit", "303,322 B, 1,475 rows"], ["Public statement", "416 B, 52 words"]],
  },
  {
    id: "bank-hash", short: "Solana bank hash", title: "Agave's bank hash, inside a proof", status: "recorded",
    statement: "The circuit computes Agave's bank hash of the captured bank's inputs.",
    lean: "BankSlab.bankCircuit_sound",
    numbers: [["Proof", "194,432 B"], ["Prove", "148.8 ms"], ["Check", "18.1 ms"], ["Rows", "34,344"], ["Circuit", "3.5 MB"]],
    measuredOn: "Mac, 4 threads, Everyday80",
  },
  {
    id: "lattice-hash", short: "Accounts lattice hash", title: "One account's term of the accounts lattice hash", status: "recorded",
    statement: "The lattice hash of one 174-byte account image is added to the parent bank's 1,024 coordinates.",
    lean: "LatticeSlab.termCircuit_sound",
    numbers: [["Proof", "201,712 B"], ["Prove", "90.6 ms"], ["Check", "8.8 ms"], ["Rows", "29,337"], ["Circuit", "1.96 MB"]],
    measuredOn: "Mac, 4 threads, Everyday80",
  },
];
