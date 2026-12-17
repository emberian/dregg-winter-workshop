// Verify › Chain finality: the browser finality checks on their own page.
import { mountFinality } from "./flows/finality";

export function mountFinalityPage(root: HTMLElement, capture?: string): () => void {
  const life = new AbortController();
  root.innerHTML = `<div class="df-protocol">
    <div class="pr-head"><h1>Check chain finality</h1></div>
    <p class="pr-muted">A finality check starts from a fixed anchor, follows signed consensus messages to a block,
      and opens one transaction or account inside it. Each check below runs on a recorded capture with Rust and Lean
      compiled to WebAssembly. None reads live Solana Devnet or Ethereum Sepolia: the anchors are a historical Ethereum
      mainnet beacon root, a private test committee and one local Solana voter. The wallet and Activity pages report
      finality as their RPC provider states it.</p>
    <section class="pr-tools" aria-label="Finality check"></section>
    <nav class="pr-related" aria-label="Related">
      <a href="#protocol/interchain/sol-eth-paid">The interchain payment these captures come from →</a>
    </nav>
  </div>`;
  mountFinality(root.querySelector<HTMLElement>(".pr-tools")!, "sol-eth-paid", life.signal, capture ?? "mainnet");
  return () => { life.abort(); root.replaceChildren(); };
}
