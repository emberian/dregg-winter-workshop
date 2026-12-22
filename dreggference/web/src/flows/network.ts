// Network reference for the portable edition. No status probe or cached offer.
import { programId, verifierId } from "../pool5-deployment";
import pins from "./service-pins.json";

export function mountNetwork(root: HTMLElement) {
  const rows = [
    ["Network", pins.network],
    ["Program", programId()],
    ["Verifier", verifierId()],
    ["Pool", pins.pool],
    ["Operators", "Listed by the program's registry; each signed offer is checked against it"],
    ["Model", pins.model],
    ["GGUF SHA-256", pins.model_sha256],
  ];
  root.innerHTML = `<div class="df-protocol">
    <div class="pr-head">
      <h1>Network</h1>
      <a href="https://fi-demo.dregg.pro/#network" target="_blank" rel="noopener">Live deployment ↗</a>
    </div>
    <p class="pr-muted">Live checks disabled · These are the deployment and worker identities packaged with this edition.</p>
    <dl class="pr-network">
      ${rows.map(([title, value]) => `<div><dt>${title}</dt><dd>${value}</dd></div>`).join("")}
    </dl>
    <nav class="pr-related" aria-label="Related tools">
      <a href="#buy">Compute terms →</a>
      <a href="#protocol/inference/full">Recorded purchase →</a>
    </nav>
  </div>`;
}
