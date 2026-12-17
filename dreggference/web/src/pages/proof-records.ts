// The proof artifacts the bench shows, in one place: what each establishes,
// whether a verifier for it runs in this browser, and the measurement that
// was recorded where it does not. The Desk and the Proofs gallery read this.
export type ProofRecord = {
  id: string;
  /** Short name for a fact row. */
  short: string;
  title: string;
  /** One number-bearing line. */
  headline: string;
  /** `browser`: a WebAssembly verifier checks the bundled artifact here.
   *  `recorded`: measured by the named test; no artifact or browser verifier ships.
   *  `unmeasured`: the circuit and statement exist; no run has been recorded. */
  status: "browser" | "recorded" | "unmeasured";
  statement: string;
  numbers: [string, string][];
  /** The test or file the numbers come from. */
  source: string;
  /** Where to act on it or read more, as a hash route. */
  href?: string;
  /** Why no verifier runs here yet. */
  gap?: string;
  /** Size of the artifact in bytes (all proofs, when there are several). */
  bytes?: number;
  /** A captured Devnet transaction whose proofs the gallery verifies here
   *  (`signature` in verify-here.ts names the transaction). */
  verify?: "transfer" | "funded-swap" | "payword" | "fill";
};

export const proofRecords: ProofRecord[] = [
  {
    id: "joinsplit", short: "Devnet JoinSplit", title: "Private send on Solana Devnet",
    headline: "258,874 B · verified here", status: "browser",
    statement: "Two notes in the Pool5 tree were spent and two new notes created with the same total, without publishing amounts or owners.",
    numbers: [["Proof", "258,874 B"], ["On-chain receipt", "80 B"], ["Parameters", "Everyday80"]],
    source: "public/transfer-proof.bin, transaction 586Yyv9p…Aaohm", href: "#explorer",
    bytes: 258_874, verify: "transfer",
  },
  {
    id: "funded-swap", short: "Devnet funded swap", title: "A funded swap on Solana Devnet",
    headline: "two proofs · 494,498 B · verified here", status: "browser",
    statement: "One transaction carries two proofs. The funding proof spends two pool notes into a sell order; the fill proof spends that order and commits its proceeds to one new note. The token exchange itself is public.",
    numbers: [["Funding proof", "265,728 B"], ["Fill proof", "228,770 B"], ["Compute units", "417,857"], ["Parameters", "Everyday80"]],
    source: "public/proofs/swap.json, swap-funding.bin, swap-fill.bin; transaction 4HZq8bYi…xgp6Aw5i", href: "#explorer",
    bytes: 494_498, verify: "funded-swap",
  },
  {
    id: "payword", short: "Devnet PayWord close", title: "A PayWord channel closed on Solana Devnet",
    headline: "261,250 B · verified here", status: "browser",
    statement: "The proof spends the channel's note, pays the earned ticks to the payee as a new note and refunds the rest to the payer. Neither the amount nor the tick count is in the public statement.",
    numbers: [["Proof", "261,250 B"], ["Compute units", "360,324"], ["Parameters", "Everyday80"]],
    source: "public/proofs/payword-2.json, payword-2-payword.bin; transaction 3YAK5GhT…x33GvjtK", href: "#explorer",
    bytes: 261_250, verify: "payword",
  },
  {
    id: "fill", short: "Devnet CoReceipt fill", title: "A swap fill on an earlier Devnet pool",
    headline: "224,106 B · verified here", status: "browser",
    statement: "The proof spends one order note and commits its proceeds to one new note; the exchange is a public token transfer in the same transaction.",
    numbers: [["Proof", "224,106 B"], ["Compute units", "179,217"], ["Parameters", "Everyday80"]],
    source: "public/coreceipt-devnet.json, coreceipt-proof.bin; transaction nUTgn3h6…5HLLoud", href: "#explorer",
    bytes: 224_106, verify: "fill",
  },
  {
    id: "sepolia", short: "Sepolia spends", title: "Three private spends on Ethereum Sepolia",
    headline: "63,520 B · 11.7M gas · checked on chain", status: "recorded",
    statement: "Each proof spends notes under the vault's published root. Its eleven public words fix the scope, root, two nullifiers, three output slots, asset, public amount, recipient and memo hash; the two exits pay 150 and 50 wei to a public address.",
    numbers: [["Transfer proof", "63,520 B · 11,739,401 gas"], ["Exit proofs", "63,648 B · 11,259,423 gas"], ["", "63,616 B · 11,246,440 gas"], ["Profile", "DWWP3S03"]],
    source: "public/proofs/sepolia.json and the five archived calls (scripts/rebuild-sepolia.mjs)", href: "#image/sepolia",
    bytes: 63_648,
    gap: "The Sepolia verifier contract checked these proofs. This browser checks their bytes, digests and calldata framing against the archived calls, but no WebAssembly build of the S03 verifier exists.",
  },
  {
    id: "history", short: "Recursive history", title: "43 transfers checked from one final proof",
    headline: "525,240 B · 20 ms final check", status: "recorded",
    statement: "A fresh receiver accepted 43 SemVM payment-book transfers from the registered key, its own starting state, the expected final state, the call count and one final proof. Each issuer extended the previous proof frame (EndpointIvc over Sheetpan's registered transition).",
    numbers: [["Final proof", "525,240 B"], ["Frame", "616,960 B"], ["Calls · transfers", "32 · 43"], ["Final check", "20 ms"]],
    source: "docs/notes/endpoint-recursion.md; panzk-zkvm sem_payment PaymentBook.lean (local fixture)", href: "#protocol/recursion",
    bytes: 525_240,
    gap: "The browser replays the payment statement and checks the frame fingerprint and two Merkle roots; it does not run the recursive verifier.",
  },
  {
    id: "cycle", short: "Recursive cycle", title: "A history proved one step at a time",
    headline: "323–327 KB at every depth", status: "recorded",
    statement: "The receipt's state is reached from the registered start by exactly the stated number of applications of the registered step program (Lean: PanZk.Zkvm.CycleSound.reaches).",
    numbers: [["Receipt", "323–327 KB at every depth"], ["Step", "about 3 s"], ["Receiver's check", "0.09 s"], ["33 escrow calls in one step", "42.6 s · 1.95 s check · 326,448 B"]],
    source: "dsig-sheetpan --test cycle; panzk-zkvm --test cycle_payment, cycle_tab (Mac, 4 threads, 2026-12-17, before that night's key changes)",
    bytes: 326_448,
    gap: "Cycle::register and Cycle::verify have not been built or measured for WebAssembly. Receipts are transparent, not hiding.",
  },
  {
    id: "weth9", short: "Lifted WETH9", title: "A WETH9 transfer, from its deployed bytecode",
    headline: "circuit emitted · not yet measured", status: "unmeasured",
    statement: "The deployed WETH9 bytes on the recorded call data either halt exceptionally or return 1 and write the two published balances (Lean: Weth9Prove.transfer_proved). Storage words are public words, not openings against a state root.",
    numbers: [["Circuit", "303,322 B · 1,497 words · 1,475 rows"], ["Public statement", "416 B · 52 words"]],
    source: "dreggference-sdk/artifacts/evm/weth9_transfer.wprg, weth9_transfer.pub; test evm_weth9_transfer",
    gap: "The proving test has not run with its output recorded, and the verifier has not been built for WebAssembly.",
  },
  {
    id: "bank-hash", short: "Solana bank hash", title: "Agave's bank hash, inside a proof",
    headline: "194,432 B · 148.8 ms prove · 18.1 ms check", status: "recorded",
    statement: "The circuit computes Agave's bank hash of the captured bank's inputs (Lean: BankSlab.bankCircuit_sound).",
    numbers: [["Proof", "194,432 B"], ["Prove", "148.8 ms"], ["Check", "18.1 ms"], ["Rows", "34,344"], ["Circuit", "3.5 MB"]],
    source: "panzk-zkvm --test solana_lattice_term bank_hash_proves_agaves_frozen_bank_hash (Mac, Everyday80, 4 threads)",
    bytes: 194_432,
    gap: "The verifier (dsig_slab::slab_circuit::verify_slab_circuit) has not been built for WebAssembly, and the test keeps its proof in memory.",
  },
  {
    id: "lattice-hash", short: "Accounts lattice hash", title: "One account's term of the accounts lattice hash",
    headline: "201,712 B · 90.6 ms prove · 8.8 ms check", status: "recorded",
    statement: "The lattice hash of one 174-byte account image is added to the parent bank's 1,024 coordinates (Lean: LatticeSlab.termCircuit_sound).",
    numbers: [["Proof", "201,712 B"], ["Prove", "90.6 ms"], ["Check", "8.8 ms"], ["Rows", "29,337"], ["Circuit", "1.96 MB"]],
    source: "panzk-zkvm --test solana_lattice_term marker_image_lattice_term_proves_on_a_captured_bank (Mac, Everyday80, 4 threads)",
    bytes: 201_712,
    gap: "Same verifier as the bank hash; no WebAssembly build yet.",
  },
];
