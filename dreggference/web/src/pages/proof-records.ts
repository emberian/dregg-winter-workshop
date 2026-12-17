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
  numbers: [string, string][  {
    id: "bank-hash", short: "Solana bank hash", title: "Agave's bank hash, inside a proof",
    headline: "194,432 B · 148.8 ms prove · 18.1 ms check", status: "recorded",
    statement: "The circuit computes Agave's bank hash of the captured bank's inputs (Lean: BankSlab.bankCircuit_sound).",
    numbers: [["Proof", "194,432 B"], ["Prove", "148.8 ms"], ["Check", "18.1 ms"], ["Rows", "34,344"], ["Circuit", "3.5 MB"]],
    source: "panzk-zkvm --test solana_lattice_term bank_hash_proves_agaves_frozen_bank_hash (Mac, Everyday80, 4 threads)",
    gap: "The verifier (dsig_slab::slab_circuit::verify_slab_circuit) has not been built for WebAssembly, and the test keeps its proof in memory.",
  },
  {
    id: "lattice-hash", short: "Accounts lattice hash", title: "One account's term of the accounts lattice hash",
    headline: "201,712 B · 90.6 ms prove · 8.8 ms check", status: "recorded",
    statement: "The lattice hash of one 174-byte account image is added to the parent bank's 1,024 coordinates (Lean: LatticeSlab.termCircuit_sound).",
    numbers: [["Proof", "201,712 B"], ["Prove", "90.6 ms"], ["Check", "8.8 ms"], ["Rows", "29,337"], ["Circuit", "1.96 MB"]],
    source: "panzk-zkvm --test solana_lattice_term marker_image_lattice_term_proves_on_a_captured_bank (Mac, Everyday80, 4 threads)",
    gap: "Same verifier as the bank hash; no WebAssembly build yet.",
  },
];
  /** The test or file the numbers come from. */
  source: string;
  /** Where to act on it or read more, as a hash route. */
  href?: string;
  /** Why no verifier runs here yet. */
  gap?: string;
};

export const proofRecords: ProofRecord[] = [
  {
    id: "joinsplit", short: "Devnet JoinSplit", title: "Private send on Solana Devnet",
    headline: "258,874 B · verified here", status: "browser",
    statement: "Two notes in the Pool5 tree were spent and two new notes created with the same total, without publishing amounts or owners.",
    numbers: [["Proof", "258,874 B"], ["On-chain receipt", "80 B"], ["Parameters", "Everyday80"]],
    source: "public/transfer-proof.bin, transaction 586Yyv9p…Aaohm", href: "#explorer",
  },
  {
    id: "cycle", short: "Recursive cycle", title: "A history proved one step at a time",
    headline: "323–327 KB at every depth", status: "recorded",
    statement: "The receipt's state is reached from the registered start by exactly the stated number of applications of the registered step program (Lean: PanZk.Zkvm.CycleSound.reaches).",
    numbers: [["Receipt", "323–327 KB at every depth"], ["Step", "about 3 s"], ["Receiver's check", "0.09 s"], ["33 escrow calls in one step", "42.6 s · 1.95 s check · 326,448 B"]],
    source: "dsig-sheetpan --test cycle; panzk-zkvm --test cycle_payment, cycle_tab (Mac, 4 threads, 2026-12-17, before that night's key changes)",
    href: "#protocol/recursion",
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
    gap: "The verifier (dsig_slab::slab_circuit::verify_slab_circuit) has not been built for WebAssembly, and the test keeps its proof in memory.",
  },
  {
    id: "lattice-hash", short: "Accounts lattice hash", title: "One account's term of the accounts lattice hash",
    headline: "201,712 B · 90.6 ms prove · 8.8 ms check", status: "recorded",
    statement: "The lattice hash of one 174-byte account image is added to the parent bank's 1,024 coordinates (Lean: LatticeSlab.termCircuit_sound).",
    numbers: [["Proof", "201,712 B"], ["Prove", "90.6 ms"], ["Check", "8.8 ms"], ["Rows", "29,337"], ["Circuit", "1.96 MB"]],
    source: "panzk-zkvm --test solana_lattice_term marker_image_lattice_term_proves_on_a_captured_bank (Mac, Everyday80, 4 threads)",
    gap: "Same verifier as the bank hash; no WebAssembly build yet.",
  },
];
