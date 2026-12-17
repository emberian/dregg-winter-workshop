// Interchain › Chain finality: the browser finality checks on their own page.
import { badge, claims, deeper, h } from "./bench";
import { mountFinality } from "./flows/finality";

export function mountFinalityPage(root: HTMLElement, capture?: string): () => void {
  const life = new AbortController();
  const tool = h("div", { class: "bn-body fn-tool" });
  root.replaceChildren(h("div", { class: "bn" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "Check chain finality"),
        h("p", {}, "Start from an anchor you trust, follow signed consensus messages to a finalized block, and open one transaction or account inside it."))),
    h("section", { class: "bn-panel fn-panel", "aria-label": "Finality check" },
      h("header", {}, h("h2", {}, "A recorded capture, checked here"), badge("browser")),
      tool),
    claims(
      ["Nothing on this page is proved about the verifier code; it is Rust and Lean compiled to WebAssembly and checked by running it."],
      ["Each capture from its anchor: committee handoffs and aggregate signatures to a finalized block, then the opened transaction, account or bank records.",
        "Your own copy of a capture, opened from a file, the same way."],
      ["The anchor: a beacon root, slot and time you supply for Ethereum; a private test committee for the SOL escrow; one local voter for the Solana banks.",
        "Ethereum consensus and the sync committee's honesty. Every capture is recorded: none reads live Devnet or Sepolia, and the wallet and Activity pages report finality as their RPC provider states it."]),
    deeper([
      ["#interchain", "Interchain journeys", "The payments these captures come from"],
      ["#protocol/interchain", "Recorded events", "Each step of the interchain runs"],
      ["#proofs", "Proofs gallery", "Every proof artifact, checked here or recorded"],
    ])));
  mountFinality(tool, "sol-eth-paid", life.signal, capture ?? "mainnet");
  return () => { life.abort(); root.replaceChildren(); };
}
