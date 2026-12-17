// Home: what this site is, the four things a visitor can do, and the
// deployment it talks to. Every claim names what is proved, measured or
// trusted; the pages it links to carry the detail.
import { LOCAL, SITE, ethereumName, solanaName } from "./site";

const short = (v: string) => v.length > 16 ? v.slice(0, 8) + "…" + v.slice(-6) : v;

function card(icon: string, title: string, body: string, trust: string, links: [string, string][]) {
  return `<section class="hm-card">
    <h2><svg aria-hidden="true"><use href="#wi-${icon}"/></svg>${title}</h2>
    <p>${body}</p>
    <p class="hm-trust">${trust}</p>
    <nav aria-label="${title}">${links.map(([href, label]) => `<a href="${href}">${label} →</a>`).join("")}</nav>
  </section>`;
}

const terms: [string, string][] = [
  ["Note", "An encrypted record of an amount you own. A commitment to it is public; the amount and owner are not."],
  ["Pool5", "The shared pool of notes on each chain. Spending a note publishes its nullifier, which stops a second spend."],
  ["Descriptor", "What you share to be paid: your public owner root and encryption keys. It holds no spending or viewing key."],
  ["Relay", "The service that submits Solana transactions for the wallet and pays their fees. It sees what a transaction publishes and the requests you send it."],
  ["Worker", "The operator that computes on your encrypted inference data and is paid per verified group of steps."],
  ["Everyday80, Standard128", "Proof parameter sets aimed at about 80 and 128 bits of estimated security. The estimates rest on published attack costs, not on a proof."],
  ["PayWord", "A chain of hashes that pays a worker one step at a time; the worker claims the furthest step it was given."],
  ["Receipt", "A signed file describing a purchase. A check shows what its signer stated and which of those statements the file itself proves."],
];

export function mountHome(root: HTMLElement): () => void {
  const sol = SITE.solana, eth = SITE.ethereum;
  root.innerHTML = `<div class="hm">
    <header class="hm-lede">
      <h1>Private payments and paid inference, with the proofs in view</h1>
      <p>DreggFi is the public demo of the Dregg workshop, a research project. It runs on test networks with test assets
        that have no value. Each page says what a proof establishes, what was only measured, and whom you trust.</p>
      <p class="hm-local" hidden>This is a local build. Its relay, workers and lab run on this machine, not on the public demo.</p>
    </header>
    <div class="hm-cards">
      ${card("wallet", "Pay privately",
        `Hold test tokens as encrypted notes and pay with a proof your browser makes. The chain checks each proof.
         A private transfer publishes commitments, nullifiers and encrypted notes instead of amounts and recipients.
         Deposits, withdrawals and swaps publish their amounts.`,
        `On Solana a relay submits your transactions and pays their fees. It can delay or refuse a request but holds no key
         to your notes; for a swap it also builds your proceeds note. That a proof's bytes reveal nothing beyond its public
         statement is not yet proved for either chain.`,
        [["#wallet", solanaName() + " wallet"], ["#sepolia", ethereumName() + " wallet"]])}
      ${card("compute", "Buy inference",
        `Your device runs Ternary Bonsai 2B, a small open model, on your prompt and keeps the prompt and output.
         For each token after the first it sends the 96 large matrix products, encrypted, to a paid worker, and pays
         for each group of answers only after checking it.`,
        `The worker sees encrypted inputs, request sizes and timing. Payments are public on chain. Your device tests
         every answer against secret random probes; a wrong answer passes with probability about 2<sup>−116</sup>, and the
         group holding it is not paid. The worker can still stop answering.`,
        [["#buy", solanaName()], ["#buy/ethereum", ethereumName()], ["#buy/native", "On your machine"]])}
      ${card("verify", "Check a proof or receipt",
        `Open a purchase receipt, a Solana transaction or a finality capture and see what it establishes and what it
         leaves to someone's word. Checks run in this browser and nothing is uploaded.`,
        `Each check lists its own assumptions, such as the key that signed a receipt or the anchor a finality check
         starts from.`,
        [["#verify", "Check a receipt"], ["#explorer", "Inspect a Solana transaction"], ["#verify/finality", "Check chain finality"]])}
      ${card("agent", "Watch an agent",
        `A shared agent with a keyless treasury, run by the lab service. Post mail, schedule wakeups and watch its
         spending rules hold. Each turn a worker runs a small synthetic model, whose words mean nothing, and signs every
         token; the service recomputes each token before the agent keeps it.`,
        `The rules that decide what the agent may spend are compiled from Lean. The lab service holds the agent's state
         and draws its randomness locally: the agent is a test fixture, not a deployed contract.`,
        [["#agent", "Open the agent"]])}
    </div>
    <section class="hm-deploy" aria-labelledby="hm-deploy-title">
      <h2 id="hm-deploy-title">What this page talks to</h2>
      <dl></dl>
      <a href="#network">Deployment details →</a>
    </section>
    <section class="hm-deeper" aria-labelledby="hm-deeper-title">
      <h2 id="hm-deeper-title">Go deeper</h2>
      <ul>
        <li><a href="#activity">Activity</a> lists the pool's recent transactions on each chain.</li>
        <li><a href="#lab">Workshop</a> holds experiments, step-by-step walkthroughs of proofs and inference,
          recorded runs of earlier experiments, and what happens when a participant is interrupted.</li>
        <li><a data-manual target="_blank" rel="noopener">The manual ↗</a> explains each construction and what is proved about it.</li>
      </ul>
    </section>
    <section class="hm-terms" aria-labelledby="hm-terms-title">
      <h2 id="hm-terms-title">Words used on these pages</h2>
      <dl></dl>
    </section>
  </div>`;
  root.querySelector<HTMLElement>(".hm-local")!.hidden = !LOCAL;
  const manual = document.getElementById("book") as HTMLAnchorElement | null;
  if (manual) root.querySelector<HTMLAnchorElement>("[data-manual]")!.href = manual.href;
  const row = (list: Element, label: string, value: string, title?: string) => {
    const dt = document.createElement("dt"), dd = document.createElement("dd");
    dt.textContent = label;
    dd.textContent = value;
    if (title) dd.title = title;
    list.append(dt, dd);
  };
  const deploy = root.querySelector(".hm-deploy dl")!;
  if (SITE.deployment?.id) row(deploy, "Deployment", SITE.deployment.id + (SITE.deployment.created ? " · " + SITE.deployment.created.slice(0, 10) : ""));
  if (sol) row(deploy, solanaName(), "Program " + short(sol.program) + " · RPC " + new URL(sol.rpc).host, sol.program);
  else row(deploy, "Solana", "None in this build");
  if (eth) row(deploy, ethereumName(), "Vault " + short(eth.vault) +
    (eth.inference_escrow ? " · inference escrow " + short(eth.inference_escrow) : ""), eth.vault);
  else row(deploy, "Ethereum", "None in this build");
  row(deploy, "Ethereum reads", "The wallet extension in your browser (its RPC provider)");
  const glossary = root.querySelector(".hm-terms dl")!;
  for (const [term, meaning] of terms) row(glossary, term, meaning);
  for (const card of root.querySelectorAll<HTMLAnchorElement>(".hm-card nav a")) {
    const hash = card.hash;
    if ((!sol && /^#(wallet|buy|explorer)$/.test(hash)) || (!eth && hash === "#sepolia")
        || (!eth?.inference_escrow && hash === "#buy/ethereum")) card.remove();
  }
  return () => root.replaceChildren();
}
