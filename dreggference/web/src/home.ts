// The Desk: one proof to check here, the live ledger, and a way into each
// section. Every number on it is read now from the relay, the Sepolia feed,
// the inference offer or the lab service, or computed in this browser.
import { DreggFiApi, configuredApiBase, type JsonObject } from "./api";
import { badge, busy, every, facts, h, icon, isObject, key, labCall, meter, num, plate, setBadge, short, str, turnLog, type Source } from "./bench";
import { LOCAL, SITE, captured, ethereumName, solanaName } from "./site";
import { verifyHere } from "./pages/verify-here";

function sendText(): string {
  const send = captured("transfer");
  if (!send) return "Your browser follows signed consensus messages from a fixed anchor to the block holding one payment. The capture is bundled with this page.";
  const bytes = send.proofs.reduce((n, p) => n + p.bytes, 0);
  return "A private send on " + solanaName() + " published a " + bytes.toLocaleString("en-US") + "-byte proof. It is bundled with this page, and your browser runs the chain's verifier on it.";
}

const terms: [string, string][] = [
  ["Note", "An encrypted record of an amount you own. A commitment to it is public; the amount and owner are not."],
  ["Pool5", "The shared pool of notes on each chain. Spending a note publishes its nullifier, which stops a second spend."],
  ["Relay", "The service that submits Solana transactions for the wallet and pays their fees. It sees what a transaction publishes and the requests you send it."],
  ["Grant", "A statement that its holder may act for its root: on which objects, for which operations, with what budget, until when. Delegation only narrows it."],
  ["Principal", "Whoever a grant names: the index of an enrolled verifying key. A name in the directory can resolve to one."],
  ["Worker", "The operator that computes on your encrypted inference data and is paid per verified group of steps."],
  ["Receipt", "A signed or proved record of one step. A check shows what it states and which of those statements the bytes themselves establish."],
  ["Everyday80, Standard128", "Proof parameter sets aimed at about 80 and 128 bits of estimated security. The estimates rest on published costs of the best known methods, not on a proof."],
];

const kinds: [RegExp, (m: RegExpMatchArray) => string, boolean][] = [
  [/^joinsplit/, () => "Private send", true],
  [/^flash_swap_([a-z]+)_to_([a-z]+)$/, m => `Atomic swap, ${asset(m[1]!)} to ${asset(m[2]!)}`, true],
  [/^faucet_([a-z]+)$/, m => `Faucet deposit, ${asset(m[1]!)}`, false],
  [/^withdraw/, () => "Withdrawal", true],
  [/^payword/, () => "PayWord close", true],
  [/^init_/, () => "Pool setup", false],
];
const asset = (id: string) => ({ usdc: "USDC", wsol: "wSOL", dregg: "DREGG" } as Record<string, string>)[id] ?? id;
function describe(kind: string): [string, boolean] {
  for (const [pattern, label, proof] of kinds) {
    const m = kind.match(pattern);
    if (m) return [label(m), proof];
  }
  return [kind.replaceAll("_", " "), false];
}

type Tile = { el: HTMLElement; body: HTMLElement; mark: HTMLElement };
function tile(name: string, glyph: string, href: string, line: string, source: Source): Tile {
  const mark = badge(source), body = h("div", { class: "dk-tile-body" });
  const el = h("section", { class: "dk-tile", "aria-label": name },
    h("header", {}, h("a", { href }, icon(glyph), name), mark),
    h("p", {}, line), body);
  return { el, body, mark };
}

export function mountDesk(root: HTMLElement): () => void {
  const api = new DreggFiApi(configuredApiBase());
  const sol = SITE.solana, eth = SITE.ethereum;
  const stops: (() => void)[] = [];
  const life = new AbortController();

  // Readouts.
  const slot = plate(sol ? solanaName().replace("Solana ", "") + " slot" : "Solana slot", "#activity");
  const leaves = plate("Pool5 notes", "#wallet");
  const head = plate(eth ? ethereumName().replace("Ethereum ", "") + " block" : "Ethereum block", "#activity/ethereum");
  // The private send recorded on this deployment, when there is one, is verified on this device.
  const send = captured("transfer");
  const verifyLog = turnLog(12);
  // A finality capture, checked by the Rust and Lean verifier in WebAssembly: the one bundled check without a send.
  const finality = busy(key("Follow 512 committee signatures to a payment", send ? undefined : "primary"), async () => {
    const started = performance.now();
    try {
      const [{ checkCapture }, { captures, reading }] = await Promise.all([import("./flows/finality"), import("./flows/finality/checks")]);
      const { result } = await checkCapture("paid", { signal: life.signal });
      const ms = Math.round(performance.now() - started);
      verifyLog.add({ kind: "ok", title: captures.paid.title, tag: ms + " ms",
        detail: [reading(result).verdict, ", from ", result.bytes.toLocaleString(), " B of evidence recorded on a private test committee"] });
    } catch (error) {
      if (life.signal.aborted) return;
      verifyLog.add({ kind: "refused", title: "Finality capture", detail: [error instanceof Error ? error.message : String(error)] });
    }
  });
  const proofs = tile("Proofs", "verify", "#proofs", sendText(), "browser");
  proofs.el.classList.add("dk-verify");
  if (send) {
    const { verify, flip } = verifyHere("transfer", { log: verifyLog, signal: life.signal });
    proofs.body.append(h("div", { class: "bn-row" }, verify, flip, finality), verifyLog.el);
  } else proofs.body.append(h("div", { class: "bn-row" }, finality), verifyLog.el);

  // Ledger feed.
  const feed = h("ol", { class: "dk-feed" });
  const feedMark = badge("live");
  const seen = new Set<string>();
  function showFeed(status: JsonObject) {
    const rows = Array.isArray(status.recent_txs) ? status.recent_txs.filter(isObject) : [];
    const fresh = rows.filter(r => !seen.has(str(r.tx_signature) ?? ""));
    const first = seen.size === 0;
    for (const r of fresh.reverse()) {
      const signature = str(r.tx_signature) ?? "";
      if (!signature) continue;
      seen.add(signature);
      const [label, proof] = describe(str(r.kind) ?? "");
      const row = h("li", first ? {} : { "data-new": true },
        h("a", { href: proof ? "#explorer/" + signature : "#activity" }, h("strong", {}, label), h("code", {}, short(signature, 10, 6))),
        proof ? h("span", {}, "inspect proof →") : null);
      feed.prepend(row);
    }
    while (feed.children.length > 5) feed.lastElementChild?.remove();
  }

  // Objects on the bench.
  const walletHref = sol ? "#wallet" : eth ? "#activity/ethereum" : "#network";
  const wallet = tile("Wallet", "wallet", walletHref, "Hold test tokens as encrypted notes and pay with a proof your browser makes.", "live");
  wallet.body.append(h("div", { class: "bn-row" },
    h("a", { class: "bn-key", "data-kind": "primary", href: walletHref }, "Open wallet"),
    sol ? h("a", { class: "bn-key", "data-kind": "quiet", href: "#faucet" }, "Get test tokens →") : null));

  const solana2 = tile("Solana²", "wallet", "#solana2", "Swap shielded notes against a public pool. Your wallet proves the spend on this device.", "local");
  solana2.body.append(h("div", { class: "bn-row" }, h("a", { class: "bn-key", "data-kind": "primary", href: "#solana2" }, "Open Solana²")));

  const names = tile("Names", "names", "#names", "Claim a name without revealing it to the directory, and look one up without revealing which.", "local");
  const nameInput = h("input", { placeholder: "a name, 3–63 characters", spellcheck: "false", autocomplete: "off", "aria-label": "Name to look up", maxlength: 63 });
  const nameForm = h("form", { class: "bn-row" }, nameInput, h("button", { class: "bn-key", "data-kind": "primary" }, "Look up"));
  nameForm.addEventListener("submit", e => {
    e.preventDefault();
    location.hash = "names" + (nameInput.value.trim() ? "/" + encodeURIComponent(nameInput.value.trim()) : "");
  });
  names.body.append(nameForm);

  const grants = tile("Grants", "grants", "#grants", "Say who may do what, with what budget and until when. Narrow it and hand it on.", "local");
  grants.body.append(h("div", { class: "bn-row" }, h("a", { class: "bn-key", "data-kind": "primary", href: "#grants" }, "Mint a grant"),
    h("a", { class: "bn-key", "data-kind": "quiet", href: "#protocol/authority" }, "A recorded delegation →")));

  const agent = tile("Agent", "agent", "#agent", "An agent nobody operates. It reads its mail, thinks, and pays from its own vault.", "local");
  const epoch = meter("Epoch grant spent");
  const mailInput = h("input", { placeholder: "write it a letter", maxlength: 256, "aria-label": "Mail text" });
  const mailForm = h("form", { class: "bn-row" }, mailInput, h("button", { class: "bn-key", "data-kind": "primary" }, "Send mail"));
  mailForm.addEventListener("submit", async e => {
    e.preventDefault();
    const text = mailInput.value.trim();
    if (text) sessionStorage.setItem("dregg-agent-draft", text);
    location.hash = "agent";
  });
  agent.body.append(epoch.el, mailForm);

  const buyHref = sol ? "#buy" : "#buy/native";
  const inference = tile("Inference", "compute", buyHref, "Run a small open model here and pay a worker for the matrix products, on encrypted data.", "live");
  const offerFacts = h("div", {});
  inference.body.append(offerFacts, h("div", { class: "bn-row" },
    h("a", { class: "bn-key", "data-kind": "primary", href: buyHref }, "Buy tokens"),
    h("a", { class: "bn-key", "data-kind": "quiet", href: "#image/inference" }, "Follow one token →")));

  const interchain = tile("Interchain", "interchain", "#interchain", "A payment on one chain becomes an effect on the other, with evidence a browser can check.", "recorded");
  interchain.body.append(h("div", { class: "bn-row" },
    h("a", { class: "bn-key", "data-kind": "primary", href: "#interchain" }, "Follow a payment"),
    h("a", { class: "bn-key", "data-kind": "quiet", href: "#verify/finality" }, "Check finality here →")));

  const glossary = h("dl", { class: "dk-terms" });
  for (const [term, meaning] of terms) glossary.append(h("dt", {}, term), h("dd", {}, meaning));

  root.replaceChildren(h("div", { class: "bn dk" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "DreggFi test bench"),
        h("p", {}, "Private payments, names, grants, an agent and paid inference, on test networks."),
        LOCAL && h("p", { class: "dk-local" }, "Local build: the relay, workers and lab service are on this machine."))),
    h("div", { class: "bn-plates" }, slot.el, leaves.el, head.el),
    h("div", { class: "dk-tiles" },
      proofs.el, wallet.el, solana2.el,
      sol && h("section", { class: "bn-panel dk-ledger" },
        h("header", {}, h("h2", {}, icon("activity"), solanaName() + " ledger"), feedMark),
        feed,
        h("footer", {}, h("a", { href: "#activity" }, "All activity →"))),
      names.el, grants.el, agent.el, inference.el, interchain.el),
    h("details", { class: "bn-panel dk-words" }, h("summary", {}, "Words used on these pages"), glossary)));

  // Live reads.
  if (sol) stops.push(every(6000, async () => {
    try {
      const s = await api.status();
      slot.set(Number(s.current_slot).toLocaleString());
      leaves.set(s.leaf_count === undefined ? "" : String(s.leaf_count));
      setBadge(feedMark, "live");
      setBadge(wallet.mark, "live");
      showFeed(s);
    } catch {
      slot.set("no answer", "", "down");
      leaves.set("");
      setBadge(feedMark, "down");
      setBadge(wallet.mark, "down");
      feed.dataset.empty = "The relay did not answer. The wallet and activity pages need it.";
    }
  }));
  if (eth) stops.push(every(15000, async () => {
    try {
      const a = await api.request("/v1/eth/activity", { timeoutMs: 10_000 });
      head.set(Number(a.head).toLocaleString());
    } catch { head.set("no answer", "", "down"); }
  }));
  stops.push(every(20000, async () => {
    try {
      const o = await api.request("/v1/inference/offer", { timeoutMs: 10_000 });
      const ready = o.available === true;
      setBadge(inference.mark, ready ? "live" : "down", ready ? undefined : "Worker away");
      offerFacts.replaceChildren(facts([
        ["Model", str(o.model) ?? "not stated", true],
        ["Price", `${str(o.unit_price) ?? "?"} lamport a step, ${String(o.ticks_per_token ?? "?")} steps a token`, true],
      ]));
    } catch { offerFacts.replaceChildren(); setBadge(inference.mark, "down"); }
  }));
  stops.push(every(8000, async () => {
    const r = await labCall("/v1/lab/poa/step", { action: "status" }, 10_000);
    const s = isObject(r.data.state) ? r.data.state : undefined;
    if (!r.ok || !s) {
      for (const t of [agent, names, grants]) setBadge(t.mark, "down");
      return;
    }
    for (const t of [agent, names, grants]) setBadge(t.mark, "local");
    const spent = num(s.epoch_spent) ?? 0, cap = num(s.max_epoch_spend) ?? 0;
    epoch.set(spent, cap, `${spent} / ${cap}`, spent >= cap ? "full" : "spent");
  }));

  return () => { life.abort(); for (const stop of stops) stop(); root.replaceChildren(); };
}
