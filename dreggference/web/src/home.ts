// The Desk: the bench seen from above. Every number on it is read now from
// the relay, the Sepolia feed, the inference offer or the lab service, or
// computed in this browser. Each object links to its own page, which holds
// what is proved, checked and trusted about it.
import { DreggFiApi, configuredApiBase, type JsonObject } from "./api";
import { badge, busy, every, facts, h, icon, isObject, key, labCall, meter, num, plate, setBadge, short, str, turnLog, type Source } from "./bench";
import { LOCAL, SITE, captured, ethereumName, solanaName } from "./site";
import { flows } from "./flows/records";
import { proofRecords } from "./pages/proof-records";
import { verifyHere } from "./pages/verify-here";

function sendText(): string[] {
  const send = captured("transfer");
  if (!send) return ["No private send was recorded on this build's deployment (", solanaName(), "), so no Solana proof is bundled with this page. ",
    "A finality capture is: your browser follows signed consensus messages from a fixed anchor to the block holding one payment."];
  const bytes = send.proofs.reduce((n, p) => n + p.bytes, 0);
  return ["A private send on " + solanaName() + " published two nullifiers, two new notes and a " + bytes.toLocaleString("en-US") + "-byte proof. ",
    "That proof is bundled with this page. Your browser runs the same verifier as the chain, compiled to WebAssembly."];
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
  [/^flash_swap_([a-z]+)_to_([a-z]+)$/, m => `Atomic swap · ${asset(m[1]!)} → ${asset(m[2]!)}`, true],
  [/^faucet_([a-z]+)$/, m => `Faucet deposit · ${asset(m[1]!)}`, false],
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
  const worker = plate("Inference worker", "#buy");
  const vault = plate("Agent vault", "#agent");
  const checked = plate("Proof checked here");
  // The private send recorded on this deployment, when there is one, is verified on this device.
  const send = captured("transfer");
  checked.set("—", send ? "press Verify below" : "press Follow below", "wait");
  const verifyLog = turnLog("Nothing checked yet. What is checked is bundled with this page; no network is used.", 12);
  // A finality capture, checked by the Rust and Lean verifier in WebAssembly: the one bundled check without a send.
  const finality = busy(key("Follow 512 committee signatures to a payment", send ? undefined : "primary"), async () => {
    const started = performance.now();
    try {
      const [{ checkCapture }, { captures, reading }] = await Promise.all([import("./flows/finality"), import("./flows/finality/checks")]);
      const { result } = await checkCapture("paid", { signal: life.signal });
      const ms = Math.round(performance.now() - started);
      verifyLog.add({ kind: "ok", title: "Finality · " + captures.paid.title, tag: ms + " ms",
        detail: [reading(result).verdict, " · ", result.bytes.toLocaleString(), " B of evidence, a recorded capture on a private test committee"] });
      checked.set(ms + " ms", result.bytes.toLocaleString() + " B · accepted");
    } catch (error) {
      if (life.signal.aborted) return;
      verifyLog.add({ kind: "refused", title: "Finality capture", detail: [error instanceof Error ? error.message : String(error)] });
    }
  });
  function proofKeys(): HTMLElement[] {
    if (!send) return [h("div", { class: "bn-row" }, finality,
      h("a", { class: "bn-key", "data-kind": "quiet", href: "#verify/finality" }, "Choose your own anchor →"))];
    const { verify, flip } = verifyHere("transfer", {
      log: verifyLog, signal: life.signal,
      onVerdict: v => checked.set(v.ms + " ms", v.bytes.toLocaleString() + " B · " + (v.ok ? "accepted" : "refused")),
    });
    return [
      h("div", { class: "bn-row" }, verify, flip, h("a", { class: "bn-key", "data-kind": "quiet", href: "#explorer" }, "Open it in the inspector →")),
      h("div", { class: "bn-row dk-also" }, h("span", { class: "bn-label" }, "Also bundled"), finality)];
  }
  const proofPanel = h("section", { class: "bn-panel dk-verify" },
    h("header", {}, h("h2", {}, icon("verify"), "Proofs: check a real one, here"), badge("browser")),
    h("div", { class: "bn-body" },
      h("p", {}, ...sendText()),
      ...proofKeys()),
    verifyLog.el,
    h("footer", {},
      h("span", {}, ...proofRecords.filter(r => r.status === "recorded").slice(0, 2).flatMap((r, i) => [i ? " · " : "", r.short + ": " + r.headline])),
      h("a", { href: "#proofs" }, "Every proof artifact →")));

  // Ledger feed.
  const feed = h("ol", { class: "dk-feed", "data-empty": "Waiting for the relay…" });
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
        h("span", {}, proof ? "inspect proof →" : "public"));
      feed.prepend(row);
    }
    while (feed.children.length > 6) feed.lastElementChild?.remove();
  }

  // Objects on the bench.
  const wallet = tile("Wallet", "wallet", "#wallet", "Hold test tokens as encrypted notes and pay with a proof your browser makes.", "live");
  const walletFacts = h("div", {});
  wallet.body.append(walletFacts, h("div", { class: "bn-row" },
    h("a", { class: "bn-key", "data-kind": "primary", href: "#wallet" }, "Open wallet"),
    sol ? h("a", { class: "bn-key", "data-kind": "quiet", href: "#faucet" }, "Get test tokens →") : null));

  const names = tile("Names", "names", "#names", "Claim a name without revealing it to the directory, and look one up without revealing which.", "local");
  const nameInput = h("input", { placeholder: "a name, 3–63 characters", spellcheck: "false", autocomplete: "off", "aria-label": "Name to look up", maxlength: 63 });
  const nameForm = h("form", { class: "bn-row" }, nameInput, h("button", { class: "bn-key", "data-kind": "primary" }, "Look up"));
  nameForm.addEventListener("submit", e => {
    e.preventDefault();
    location.hash = "names" + (nameInput.value.trim() ? "/" + encodeURIComponent(nameInput.value.trim()) : "");
  });
  names.body.append(nameForm);

  const grants = tile("Grants", "grants", "#grants", "Say who may do what, on whose authority, with what budget and until when. Narrow it and hand it on.", "local");
  grants.body.append(h("p", { class: "dk-sentence" },
    h("b", {}, "holder"), " may ", h("b", {}, "read · call"), " on ", h("b", {}, "one object"), ", spending up to ", h("b", {}, "a budget"), ", until ", h("b", {}, "an era")),
    h("div", { class: "bn-row" }, h("a", { class: "bn-key", "data-kind": "primary", href: "#grants" }, "Mint a grant"),
      h("a", { class: "bn-key", "data-kind": "quiet", href: "#protocol/authority" }, "A recorded delegation →")));

  const agent = tile("Agent", "agent", "#agent", "An agent nobody operates: it reads its mail, thinks, and pays from its own vault under an epoch grant.", "local");
  const epoch = meter("Epoch grant spent"), agentFacts = h("div", {});
  const mailInput = h("input", { placeholder: "write it a letter", maxlength: 256, "aria-label": "Mail text" });
  const mailForm = h("form", { class: "bn-row" }, mailInput, h("button", { class: "bn-key", "data-kind": "primary" }, "Send mail"));
  mailForm.addEventListener("submit", async e => {
    e.preventDefault();
    const text = mailInput.value.trim();
    if (text) sessionStorage.setItem("dregg-agent-draft", text);
    location.hash = "agent";
  });
  agent.body.append(agentFacts, epoch.el, mailForm);

  const inference = tile("Inference", "compute", "#buy", "Run a small open model on your device and pay a worker for the heavy matrix products, on encrypted data.", "live");
  const offerFacts = h("div", {});
  inference.body.append(offerFacts, h("div", { class: "bn-row" },
    h("a", { class: "bn-key", "data-kind": "primary", href: "#buy" }, "Buy tokens"),
    h("a", { class: "bn-key", "data-kind": "quiet", href: "#image/inference" }, "Follow one token →")));

  const journey = flows.find(f => f.id === "interchain")?.runs[0];
  const interchain = tile("Interchain", "interchain", "#interchain", "A payment on one chain becomes an effect on the other, with the evidence a browser can check.", "recorded");
  interchain.body.append(
    ...(journey ? [facts(journey.metrics.map(([k, v]) => [k, v]))] : []),
    h("div", { class: "bn-row" }, h("a", { class: "bn-key", "data-kind": "primary", href: "#interchain" }, "Follow a payment"),
      h("a", { class: "bn-key", "data-kind": "quiet", href: "#verify/finality" }, "Check finality here →")));

  // Deployment and vocabulary.
  const deploy: [string, string][] = [];
  if (SITE.deployment?.id) deploy.push(["Deployment", SITE.deployment.id + (SITE.deployment.created ? " · " + SITE.deployment.created.slice(0, 10) : "")]);
  deploy.push([sol ? solanaName() : "Solana", sol ? "program " + short(sol.program, 8, 6) + " · " + new URL(sol.rpc).host : "none in this build"]);
  deploy.push([eth ? ethereumName() : "Ethereum", eth ? "vault " + short(eth.vault, 8, 6) : "none in this build"]);
  deploy.push(["Lab service", new URL(configuredApiBase()).host]);
  const glossary = h("dl", { class: "dk-terms" });
  for (const [term, meaning] of terms) glossary.append(h("dt", {}, term), h("dd", {}, meaning));

  root.replaceChildren(h("div", { class: "bn dk" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "A live bench over the ledger"),
        h("p", {}, "DreggFi is the working surface of the Dregg workshop, a research system for private payments, names, grants, agents and paid inference. Everything below is running or recorded; reach in. Test networks, test assets, no value."),
        LOCAL && h("p", { class: "dk-local" }, "Local build: the relay, workers and lab service are on this machine.")),
      h("a", { class: "bn-key", "data-kind": "quiet", href: "#network" }, "What this talks to →")),
    h("div", { class: "bn-plates dk-plates" }, slot.el, leaves.el, head.el, worker.el, vault.el, checked.el),
    h("div", { class: "dk-top" },
      proofPanel,
      h("section", { class: "bn-panel dk-ledger" },
        h("header", {}, h("h2", {}, icon("activity"), "Ledger"), feedMark),
        feed,
        h("footer", {}, h("span", {}, sol ? solanaName() + " · Pool5, newest first" : "No Solana deployment in this build"), h("a", { href: "#activity" }, "All activity →")))),
    h("div", { class: "dk-tiles" }, wallet.el, names.el, grants.el, agent.el, inference.el, interchain.el),
    h("div", { class: "dk-foot" },
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, "This build talks to")),
        h("div", { class: "bn-body" }, facts(deploy.map(([k, v]) => [k, v]))),
        h("footer", {}, h("a", { href: "#network" }, "Deployment details →"), h("a", { "data-manual": true, target: "_blank", rel: "noopener" }, "The manual ↗"))),
      h("details", { class: "bn-panel dk-words" }, h("summary", {}, "Words used on these pages"), glossary))));
  const manual = document.getElementById("book") as HTMLAnchorElement | null;
  if (manual) root.querySelector<HTMLAnchorElement>("[data-manual]")!.href = manual.href;

  // Live reads.
  if (sol) stops.push(every(6000, async () => {
    try {
      const s = await api.status();
      slot.set(Number(s.current_slot).toLocaleString(), "relay's view of the cluster");
      leaves.set(String(s.leaf_count ?? "—"), "root " + (str(s.current_pool_root) ?? "").slice(0, 12) + "…");
      setBadge(feedMark, "live");
      setBadge(wallet.mark, "live");
      walletFacts.replaceChildren(facts([
        ["Notes in the pool", String(s.leaf_count ?? "—")],
        ["Proof parameters", str(s.min_security_tier) ?? "—"],
      ]));
      showFeed(s);
    } catch {
      slot.set("no answer", "relay unreachable", "down");
      leaves.set("—", "", "down");
      setBadge(feedMark, "down");
      setBadge(wallet.mark, "down");
      feed.dataset.empty = "The relay did not answer. The wallet and activity pages need it.";
    }
  }));
  else { slot.set("none", "no Solana deployment", "wait"); leaves.set("—", "", "wait"); }
  if (eth) stops.push(every(15000, async () => {
    try {
      const a = await api.request("/v1/eth/activity", { timeoutMs: 10_000 });
      head.set(Number(a.head).toLocaleString(), "safe " + Number(a.safe).toLocaleString());
    } catch { head.set("no answer", "feed unreachable", "down"); }
  }));
  else head.set("none", "no Ethereum deployment", "wait");
  stops.push(every(20000, async () => {
    try {
      const o = await api.request("/v1/inference/offer", { timeoutMs: 10_000 });
      const ready = o.available === true;
      worker.set(ready ? "ready" : str(o.status) ?? "away", str(o.model) ?? "", ready ? "ok" : "down");
      setBadge(inference.mark, ready ? "live" : "down", ready ? undefined : "Worker away");
      offerFacts.replaceChildren(facts([
        ["Model", str(o.model) ?? "—", true],
        ["Price", `${str(o.unit_price) ?? "—"} lamport per step · ${String(o.ticks_per_token ?? "—")} steps a token`, true],
      ]));
    } catch { worker.set("no answer", "offer unreachable", "down"); setBadge(inference.mark, "down"); }
  }));
  stops.push(every(8000, async () => {
    const r = await labCall("/v1/lab/poa/step", { action: "status" }, 10_000);
    const s = isObject(r.data.state) ? r.data.state : undefined;
    if (!r.ok || !s) {
      vault.set("no answer", "lab service unreachable", "down");
      for (const t of [agent, names, grants]) setBadge(t.mark, "down");
      return;
    }
    for (const t of [agent, names, grants]) setBadge(t.mark, "local");
    const free = num(s.vault_free) ?? 0, floor = num(s.floor_reserve) ?? 0, spent = num(s.epoch_spent) ?? 0, cap = num(s.max_epoch_spend) ?? 0;
    vault.set(free.toLocaleString(), `floor ${floor.toLocaleString()} · epoch ${String(s.epoch ?? 0)}`);
    epoch.set(spent, cap, `${spent} / ${cap}`, spent >= cap ? "full" : "spent");
    agentFacts.replaceChildren(facts([
      ["Vault", `${free.toLocaleString()} · floor ${floor.toLocaleString()}`],
      ["Turns taken", String(s.episode_seq ?? 0)],
    ]));
  }));

  return () => { life.abort(); for (const stop of stops) stop(); root.replaceChildren(); };
}
