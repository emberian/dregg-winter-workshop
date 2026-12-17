// Interchain › Chain finality: the browser finality checks on their own page.
import { badge, claims, h } from "./bench";
import { mountFinality } from "./flows/finality";

export function mountFinalityPage(root: HTMLElement, capture?: string): () => void {
  const life = new AbortController();
  const tool = h("div", { class: "bn-body fn-tool" });
  root.replaceChildren(h("div", { class: "bn" },
    h("header", { class: "bn-head" }, h("div", {}, h("h1", {}, "Check chain finality", badge("browser")))),
    h("section", { class: "bn-panel fn-panel", "aria-label": "Finality check" }, tool),
    claims(
      [],
      ["Each capture from its anchor: committee handoffs and aggregate signatures to a finalized block, then the opened transaction, account or bank records. Your own copy of a capture, opened from a file, the same way.",
        "The verifiers are Rust and Lean compiled to WebAssembly, with BLS signatures by Noble. They are run here, not proved."],
      ["Ethereum consensus and the sync committee. Every capture is recorded: none reads live Devnet or Sepolia, and the wallet and Activity pages report finality as their RPC provider states it."])));
  mountFinality(tool, "", life.signal, capture ?? "mainnet");
  return () => { life.abort(); root.replaceChildren(); };
}
