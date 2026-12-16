import {mountHandoff} from "./relay-handoff";
import {mountEvmRelay} from "./evm-relay";
import {mountNetwork} from "./network";
import { mountService } from "./service";
import { mountInferenceReceipt } from "./inference-receipt";
import { flows } from "./records";
import { mountCheck } from "./checks";
import { funding, mountRecovery } from "./recovery";
import { mountFreshPayment } from "./fresh-payment";
import { mountRecipient } from "./recipient";
import type { Flow, Run } from "./model";

const el = (id: string) => document.getElementById(id)!;
const captions: Record<string, [string, string, string]> = {
  swap: ["Shielded swap", "Proof replay", "M3 7h18l-4-4M21 17H3l4 4"],
  payments: ["Private payment", "Cost comparison", "M3 6l18-3-5 18-5-8-8-7Zm8 7L21 3"],
  market: ["Sealed auction", "Settlement rules", "M3 20V9m6 11V4m6 16v-7m6 7V7"],
  interchain: [
    "Cross-chain payment",
    "History verifier",
    "M10 14a4 4 0 0 0 6 0l4-4a4.25 4.25 0 0 0-6-6l-2 2m2 4a4 4 0 0 0-6 0l-4 4a4.25 4.25 0 0 0 6 6l2-2",
  ],
  inference: ["Paid inference", "PayWord check", "M2 12h2m3-5v10m5-14v18m5-14v10m3-5h2"],
  authority: ["Delegated access", "Tab program", "M12 2 3 6v6c0 5 5 8 9 10 4-2 9-5 9-10V6Zm-4 10 3 3 5-6"],
  recursion: ["Recursive history", "Statement replay", "M21 12a9 9 0 1 1-3-7l2 2M20 2v5h-5m1 5a4 4 0 1 1-4-4"],
};
// Named PDF destinations survive repagination. Vite ships the edition that
// matches this workbench. The portable HTML only links out when requested.
const chapters: Record<string, [string, string]> = {
  swap: ["8.4", "sec-exchange"],
  payments: ["19", "ch-browser"],
  market: ["8.5", "sec-batch-auction"],
  interchain: ["20", "ch-foreign"],
  inference: ["21", "ch-purchase"],
  authority: ["3", "ch-bushels"],
  recursion: ["18", "ch-recursion"],
};
function reading(id: string) {
  const [section, destination] = chapters[id] ?? ["1", "ch-overview"];
  const pdf = location.protocol === "file:"
    ? "https://github.com/emberian/dregg-winter-workshop/blob/main/docs/manual/dregg-manual.pdf"
    : new URL("../../../../docs/manual/dregg-manual.pdf", import.meta.url).href + "#nameddest=" + destination;
  return '<a href="' + pdf + '" target="_blank" rel="noopener">DreggOS Manual · §' + section + ' (PDF) ↗</a>';
}
const tools = [
  ["Proof explorer", "/explorer/", "M10 18a8 8 0 1 0 0-16 8 8 0 1 0 0 16Zm6-2 6 6"],
  ["Ethereum costs", "/explorer/evm/", "M12 2 5 12l7 4 7-4ZM5 15l7 7 7-7"],
  ["Protocol lab", "/?task=lab#lab/roles/market", "M8 3h8M10 3v7L4 20q0 1 1 1h14q1 0 1-1l-6-10V3M8 14h8"],
] as const;
const svg = (d: string) =>
  '<svg viewBox="0 0 24 24" aria-hidden="true" fill="none" stroke="currentColor" stroke-linecap="round" stroke-linejoin="round" stroke-width="1.7"><path d="' +
  d +
  '"/></svg>';
const href = (path: string) => (location.protocol === "file:" ? "https://fi-demo.dregg.pro" + path : path);
const iconLink = (name: string, path: string, d: string) =>
  '<a href="' + href(path) + '">' + svg(d) + name + "<span>↗</span></a>";
const doc = (s: string) =>
  s.startsWith("https://") ? s : "https://github.com/emberian/dregg-winter-workshop/blob/main/" + s;
const token = (kind: string) =>
  kind === "usdc"
    ? '<svg class="token" viewBox="0 0 40 40" aria-hidden="true"><circle cx="20" cy="20" r="20" fill="#2775ca"/><path d="M14 7a14 14 0 0 0 0 26M26 7a14 14 0 0 1 0 26M20 10v3m0 14v3m5-13c0-5-10-5-10 0s10 1 10 6-10 5-10 0" fill="none" stroke="white" stroke-width="2" stroke-linecap="round"/></svg>'
    : '<svg class="token" viewBox="0 0 40 40" aria-hidden="true"><defs><linearGradient id="sol" x1="0" x2=".35" y1="1" y2="0"><stop stop-color="#ae67ff"/><stop offset="1" stop-color="#48fdd3"/></linearGradient></defs><circle cx="20" cy="20" r="20" fill="#071817"/><path fill="url(#sol)" d="M9 14h18l4-4H13Zm0 4h18l4 4H13Zm0 12h18l4-4H13Z"/></svg>';
const flowLinks: Record<string, readonly (readonly [string, string])[]> = {
  swap: [
    ["Inspect all 372 transactions", "/explorer/"],
    ["Open wallet swap", "/?task=swap"],
  ],
  payments: [
    ["Rebuild an invoice path", "/explorer/evm/"],
    ["Open private send", "/?task=send"],
  ],
  inference: [
    ["Run a projection in the lab", "/?task=lab#lab/roles/projection"],
    ["Open inference monitor", "/?task=ai"],
  ],
  market: [["Compare operator offers", "/?task=lab#lab/roles/market"]],
  authority: [["Open the worker tab lab", "/?task=lab#lab/roles/tab"]],
  interchain: [["Check an Ethereum invoice", "/explorer/evm/"]],
  recursion: [["Open the browser prover", "/?task=lab#lab/prover"]],
};

function buildMenu() {
  const mobile = el("mobile") as HTMLSelectElement;
  mobile.add(new Option("Buy a token", "buy"));
  for (const flow of flows) mobile.add(new Option(captions[flow.id]![0], flow.id));
  mobile.add(new Option("Recovery desk", "recover"));
  mobile.add(new Option("Network status", "network"));
  mobile.onchange = () => {
    location.hash = mobile.value;
  };
  el("menu").innerHTML = flows
    .map((f) => {
      const [name, , path] = captions[f.id]!;
      return '<a data-id="' + f.id + '" href="#' + f.id + '">' + svg(path) + name + "</a>";
    })
    .join("");
  el("links").innerHTML =
    '<a id="buy-link" href="#buy">' + svg("M2 12h2m3-5v10m5-14v18m5-14v10m3-5h2") + "Buy a token</a>" +
    '<a id="network-link" href="#network">' + svg("M2 12h5l3-8 4 16 3-8h5") + "Network status</a>" +
    tools.map(([name, path, d]) => iconLink(name, path, d)).join("");
  (el("wallet") as HTMLAnchorElement).href = href("/?task=wallet");
  el("wallet").setAttribute("target", "_blank");
  el("wallet").setAttribute("rel", "noopener");
  document.querySelector<HTMLAnchorElement>(".skip")!.onclick = (e) => {
    e.preventDefault();
    el("operation").focus();
  };
}

function amount(value: string) {
  const i = value.indexOf(" ");
  if (i < 0 || !/^\d/.test(value)) return value;
  return value.slice(0, i) + " <span>" + value.slice(i + 1) + "</span>";
}

function drawRecord(flow: Flow, run: Run) {
  const swap = flow.id === "swap";
  const cells = run.metrics.map(([title, v], i) => {
    const badge = swap && i < 2 ? token(i === 0 ? "usdc" : "wsol") : "";
    return (
      '<div class="metric"><small>' +
      title +
      "</small><div>" +
      badge +
      "<strong>" +
      amount(v) +
      "</strong></div></div>"
    );
  });
  el("values").innerHTML = cells.join("");
  el("values").hidden = flow.id === "inference";
  el("diagram").innerHTML = flow.id === "inference" ? funding(run) : "";
  el("values").classList.toggle("swap", swap);
  el("outcome").textContent = run.outcome;
  el("steps").innerHTML = run.steps
    .map((step, i) => {
      const actor = flow.actors[step.from],
        to = flow.actors[step.to];
      const actors = step.from === step.to ? actor : actor + " → " + to;
      return (
        '<details><summary><span class="no">' +
        String(i + 1).padStart(2, "0") +
        "</span><span>" +
        step.label +
        "<em>" +
        actors +
        '</em></span></summary><div class="event">' +
        "<p>" +
        step.body +
        "</p><dl>" +
        step.facts.map(([l, v]) => "<div><dt>" + l + "</dt><dd>" + v + "</dd></div>").join("") +
        "</dl></div></details>"
      );
    })
    .join("");
  el("retained").textContent = run.retained;
  el("limit").textContent = run.limit;
  const current = location.protocol === "file:" ? "Published tools open the live site in a new tab." : "";
  const related =
    flow.id === "inference"
      ? '<a href="#market/fill">See how auction change works →</a>'
      : flow.id === "market"
        ? '<a href="#inference">Compare a funded 2B purchase →</a>'
        : "";
  el("more").innerHTML =
    related +
    flowLinks[flow.id]!.map(
      ([title, path]) => '<a href="' + href(path) + '" target="_blank" rel="noopener">' + title + " ↗</a>",
    ).join("") +
    reading(flow.id) +
    (current ? "<small>" + current + "</small>" : "");
  el("source-body").innerHTML =
    '<p class="source-name">' +
    captions[flow.id]![0] +
    " · " +
    run.name +
    "</p><p>" +
    flow.environment +
    "</p><h3>Limits</h3><p>" +
    run.limit +
    "</p><h3>Source material</h3>" +
    flow.sources
      .map(([title, path]) => '<a href="' + doc(path) + '" target="_blank" rel="noopener">' + title + " ↗</a>")
      .join("") +
    "<p>The selected run is a record. Changing a local check cannot change that record or move funds.</p>";
  el("export").onclick = () => {
    const data = {
      kind: "DreggFi recorded run",
      environment: flow.environment,
      actors: flow.actors,
      run,
      sources: flow.sources,
    };
    const a = document.createElement("a");
    a.href = URL.createObjectURL(new Blob([JSON.stringify(data, null, 2)], { type: "application/json" }));
    a.download = "dregg-" + flow.id + "-" + run.id + ".json";
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 1000);
  };
}

function render() {
  const [id, mode] = location.hash.slice(1).split("/");
  const recovering = id === "recover";
  const buying = id === "buy";
  const network = id === "network";
  el("desk").hidden = !recovering;
  el("service").hidden = !buying;
  el("network").hidden = !network;
  el("network-link").toggleAttribute("aria-current", network);
  el("buy-link").toggleAttribute("aria-current", buying);
  el("experiment").hidden = el("sources").hidden = recovering || network || buying;
  el("desk-link").textContent = recovering ? "Back to workbench" : "Recovery desk";
  el("desk-link").setAttribute("href", recovering ? "#inference" : "#recover");
  if (recovering || network || buying) {
    const title = recovering ? "Recovery desk" : buying ? "Buy a token" : "Network status";
    (el("mobile") as HTMLSelectElement).value = id;
    window.scrollTo(0, 0);
    document.title = title + " · DreggFi";
    (el("wallet") as HTMLAnchorElement).href = href("/?task=wallet");
    el("wallet").textContent = "Devnet wallet ↗";
    el("crumb").textContent = title;
    el("menu").querySelector("[aria-current]")?.removeAttribute("aria-current");
    if (recovering && !el("desk").childElementCount) mountRecovery(el("desk"), href);
    if (network && !el("network").childElementCount) mountNetwork(el("network"));
    if (buying && !el("service").childElementCount) mountService(el("service"));
    return;
  }
  const flow = flows.find((f) => f.id === id) ?? flows.find((f) => f.id === "inference")!;
  (el("mobile") as HTMLSelectElement).value = flow.id;
  const run = flow.runs.find((r) => r.id === mode) ?? flow.runs[0]!;
  const [name, kind] = captions[flow.id]!;
  const old = el("menu").querySelector('[aria-current="page"]');
  const same = old?.getAttribute("data-id") === flow.id;
  const focusRun = el("runs").contains(document.activeElement);
  const item = el("menu").querySelector<HTMLAnchorElement>('[data-id="' + flow.id + '"]')!;
  old?.removeAttribute("aria-current");
  item.setAttribute("aria-current", "page");
  if (!same) {
    if (old) el("operation").focus({ preventScroll: true });
    window.scrollTo(0, 0);
    if (
      item.offsetLeft < el("menu").scrollLeft ||
      item.offsetLeft + item.offsetWidth > el("menu").scrollLeft + el("menu").clientWidth
    )
      el("menu").scrollLeft = item.offsetLeft - 12;
  }
  document.title = "DreggFi · " + name;
  const wallet = el("wallet") as HTMLAnchorElement;
  wallet.href = href(flow.id === "swap" ? "/?task=swap" : "/?task=wallet");
  wallet.textContent = flow.id === "swap" ? "Swap on Devnet ↗" : "Devnet wallet ↗";
  el("crumb").innerHTML = "Workbench <span>/</span> <b>" + name + "</b>";
  el("scope").textContent = flow.environment;
  el("title").textContent = flow.title;
  el("intro").textContent = flow.intro;
  el("buy-cta").hidden = flow.id !== "inference";
  el("runs").hidden = flow.runs.length < 2;
  el("runs").innerHTML = flow.runs
    .map(
      (r) =>
        '<a href="#' +
        flow.id +
        "/" +
        r.id +
        '" ' +
        (run === r ? 'aria-current="true"' : "") +
        ">" +
        r.name +
        "</a>",
    )
    .join("");
  if (same && focusRun) el("runs").querySelector<HTMLElement>("[aria-current]")?.focus({ preventScroll: true });
  el("kind").textContent =
    flow.id === "interchain" && run.id.startsWith("eth-")
      ? run.id === "eth-sol-refund"
        ? "Refund record"
        : "Quote calculator"
      : kind;
  drawRecord(flow, run);
  // Async checks own a dedicated element, so a late result cannot update
  // the next selected operation.
  const check = document.createElement("div");
  el("check-body").replaceChildren(check);
  try {
    mountCheck(check, flow.id, run.id);
  } catch {
    check.textContent = "Check unavailable in this browser.";
  }
  const operator=el("operator");
  const op=flow.id==="payments"?mountEvmRelay:flow.id==="interchain"&&run.id.startsWith("sol-")?mountHandoff:undefined;
  operator.replaceChildren();
  operator.hidden=!op;
  if(op){
    const fresh=document.createElement("div");operator.append(fresh);
    op(fresh,run.id);
  }
  const extra = el("additional");
  const mount =
    flow.id === "inference" && run.id === "full"
      ? mountInferenceReceipt
      : flow.id === "payments"
        ? mountFreshPayment
        : flow.id === "interchain" && run.id === "sol-eth-paid"
          ? mountRecipient
          : undefined;
  if (mount && extra.dataset.owner !== flow.id) {
    extra.replaceChildren();
    const host = document.createElement("div");
    extra.append(host);
    mount(host);
    extra.dataset.owner = flow.id;
  } else if (!mount) {
    extra.replaceChildren();
    delete extra.dataset.owner;
  }
  extra.hidden = !extra.childElementCount;
  if (!extra.hidden) {
    const jump = document.createElement("button");
    jump.textContent =
      flow.id === "payments"
        ? "Generate a new proof ↓"
        : flow.id === "interchain"
          ? "Recover the deposit ↓"
          : "Audit a run ↓";
    jump.onclick = () => {
      extra.tabIndex = -1;
      extra.focus({ preventScroll: true });
      extra.scrollIntoView({ block: "start" });
    };
    el("runs").append(jump);
  }
}
buildMenu();
const modal = el("evidence") as HTMLDialogElement;
el("sources").onclick = () => modal.showModal();
el("close").onclick = () => modal.close();
modal.onclick = (e) => {
  if (e.target === modal) modal.close();
};
window.addEventListener("hashchange", () => {
  modal.close();
  render();
});
render();
