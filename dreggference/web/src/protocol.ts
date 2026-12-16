import { flows } from "./flows/records";
import { cases, funding } from "./flows/recovery";
import { mountCheck } from "./flows/checks";
import { mountHandoff } from "./flows/relay-handoff";
import { mountEvmRelay } from "./flows/evm-relay";
import { mountFreshPayment } from "./flows/fresh-payment";
import { mountRecipient } from "./flows/recipient";
import { mountInferenceReceipt } from "./flows/inference-receipt";
import type { Flow, Run } from "./flows/model";
import { SAMPLE } from "./coreceipt";
import { encodeEvidence, loadEvidence } from "./evidence";
import { encodeObjects, inspectObject, offerObject } from "./image";
import { openEvidence } from "./image-evidence";
import { coverage, researchEvidence, researchId } from "./research-evidence";

const repo = "https://github.com/emberian/dregg-winter-workshop/blob/main/";
const packed = "DREGG_FILES" in window;
const manual = packed ? repo + "docs/manual/dregg-manual.pdf"
  : new URL("../../../docs/manual/dregg-manual.pdf", import.meta.url).href;
function related(label: string, path: string) {
  if (packed && path !== "buy" && !path.startsWith("protocol/"))
    return `<a href="https://fi-demo.dregg.pro/#${path}" target="_blank" rel="noopener">${label} ↗</a>`;
  return `<a href="#${path}">${label} →</a>`;
}

const records = flows.flatMap((flow) => flow.runs.map((run) => {
  const path = "#protocol/" + flow.id + "/" + run.id;
  return { flow, run, path };
}));
type RecordEntry = typeof records[number];

const restore = cases.map(([role, id, mode, event, action]) => {
  const record = records.find(({ flow, run }) => flow.id === id && run.id === mode)!;
  return { ...record, role, event, action };
});

function objectLink(flow: Flow, run: Run, part: string, label: string) {
  if (packed || flow.id === "swap") return "";
  return `<a href="#image/${encodeURIComponent(researchId(flow, run) + "/" + part)}">${label} →</a>`;
}

const chevron = '<svg width="15" height="15" viewBox="0 0 20 20" fill="none" stroke="currentColor" stroke-width="1.6" aria-hidden="true"><path d="m7 4 6 6-6 6"/></svg>';
const metrics = (run: Run) => run.metrics.map(([label, value]) =>
  `<div><dt>${label}</dt><dd>${value}</dd></div>`).join("");

function recordRow({ flow, path, run }: RecordEntry) {
  return `<tr>
    <th scope="row"><a href="${path}">${flow.title}<span>${run.name}</span></a></th>
    <td class="pr-env">${flow.platform}</td>
    <td><dl class="pr-metrics">${metrics(run)}</dl></td>
    <td>${chevron}</td>
  </tr>`;
}

function recoveryRow({ flow, role, event, action, run, path }: typeof restore[number]) {
  return `<details>
    <summary><span>${role}</span><b>${event}</b><span>${flow.title}</span>${chevron}</summary>
    <div><p>${action}</p><p>${run.retained}</p>
    <p class="pr-muted">${run.limit}</p>
    <div class="pr-related"><a href="${path}">Open record →</a>${objectLink(flow, run, "recovery", "Inspect case")}</div></div>
  </details>`;
}

// Keep a filter while opening and closing records in this tab. Search values
// stay in the input and never become markup, URLs or persistent storage.
const filters = [{ query: "", group: "" }, { query: "", group: "" }];

function archive(root: HTMLElement, recovering: boolean) {
  const filter = filters[recovering ? 1 : 0]!;
  const options = recovering
    ? [...new Set(restore.map((r) => r.role))]
    : flows.map((flow) => flow.title);
  root.innerHTML = `
    <div class="pr-head">
      <h1>Research</h1>
      ${recovering ? related("Recover a wallet payment", "recover")
        : `<a href="${manual}" target="_blank" rel="noopener">DreggOS Manual ↗</a>`}
    </div>
    <div class="pr-filters">
      <nav aria-label="Research">
        <a href="#protocol" ${recovering ? "" : 'aria-current="page"'}>Records <span>${records.length}</span></a>
        <a href="#protocol/recover" ${recovering ? 'aria-current="page"' : ""}>Recovery <span>${restore.length}</span></a>
      </nav>
      <label class="pr-search">
        <svg width="16" height="16" viewBox="0 0 20 20" stroke="currentColor" stroke-width="1.7" fill="none" aria-hidden="true"><circle cx="8" cy="8" r="5.5"/><path d="m12 12 5.5 5.5"/></svg>
        <input type="search" placeholder="Search ${recovering ? "cases" : "records"}" aria-label="Search ${recovering ? "cases" : "records"}">
      </label>
      <select aria-label="${recovering ? "Participant" : "Operation"}">
        <option value="">All ${recovering ? "participants" : "operations"}</option>
        ${options.map((s) => `<option>${s}</option>`).join("")}
      </select>
    </div>
    <div class="pr-list">
      ${recovering ? `<div class="pr-cases"><div class="pr-case-heading"><span>Participant</span><span>Interruption</span><span>Operation</span></div>
        ${restore.map(recoveryRow).join("")}</div>`
      : `<table aria-label="Recorded runs">
        <thead><tr><th>Operation / Run</th><th>Environment</th><th>Recorded results</th><th></th></tr></thead>
        <tbody>${records.map(recordRow).join("")}</tbody>
      </table>`}
      <div class="pr-empty" hidden>No matches. <button type="button">Clear filters</button></div>
    </div>
    <p class="pr-count" role="status"></p>`;

  const query = root.querySelector("input")!;
  const group = root.querySelector("select")!;
  const empty = root.querySelector<HTMLElement>(".pr-empty")!;
  const counter = root.querySelector<HTMLElement>(".pr-count")!;
  const data = recovering ? restore : records;
  const rows = [...root.querySelectorAll<HTMLElement>(".pr-cases details, tbody tr")].map((item, i) => {
    const entry = data[i]!;
    const scope = "role" in entry ? entry.role : entry.flow.title;
    const search = [
      item.textContent, entry.flow.id, ...methods(entry.flow, entry.run).map(([label]) => label), entry.flow.environment, entry.run.id,
      entry.run.outcome, entry.run.retained, ...entry.run.steps.map((step) => step.label),
    ].join(" ").toLowerCase();
    return { item, scope, search };
  });
  const update = () => {
    filter.query = query.value;
    filter.group = group.value;
    const terms = query.value.toLowerCase().trim().split(/\s+/);
    let count = 0;
    for (const { item, scope, search } of rows) {
      item.hidden = (!!group.value && group.value !== scope) || !terms.every((term) => search.includes(term));
      if (!item.hidden) count++;
    }
    empty.hidden = count > 0;
    counter.textContent = `${count} of ${rows.length} ${recovering ? "recovery cases" : "records"}`;
  };
  query.value = filter.query;
  group.value = filter.group;
  query.oninput = group.onchange = update;
  empty.querySelector("button")!.onclick = () => {
    query.value = group.value = "";
    update();
    query.focus();
  };
  update();
}

function evidence({ flow, run }: RecordEntry) {
  const [chapter, anchor] = flow.chapter;
  const recovery = restore.find(entry => entry.run === run);
  return `<section class="pr-evidence">
    <div><h2>Recorded events</h2><button type="button">Expand all</button></div>
    ${run.steps.map(({ from, to, label, body, facts }, i) => `<details>
      <summary>${chevron}<b>${label}</b><span>${flow.actors[from]}${from === to ? "" : " → " + flow.actors[to]}</span></summary>
      <div><p>${body}</p><dl>${facts.map(([k, v]) => `<div><dt>${k}</dt><dd>${v}</dd></div>`).join("")}</dl>
        ${objectLink(flow, run, "event/" + (i + 1), "Inspect event")}</div>
    </details>`).join("")}
    <details><summary>${chevron}<b>Recovery requirements</b></summary><div>${run.retained}
      ${recovery ? `<p>${recovery.action}</p>${objectLink(flow, run, "recovery", recovery.event)}` : ""}</div></details>
    <details><summary>${chevron}<b>Sources</b><span>Manual §${chapter}</span></summary>
      <div class="pr-sources">
        <a href="${manual}${packed ? "" : "#nameddest=" + anchor}" target="_blank" rel="noopener">DreggOS Manual · §${chapter} ↗</a>
        ${flow.sources.map(([label, path]) => `<a href="${path.startsWith("https://") ? path : repo + path}" target="_blank" rel="noopener">${label} ↗</a>`).join("")}
      </div>
    </details>
    <p class="pr-limit">${run.limit}</p>
  </section>`;
}

function exportRecord({ flow, run }: RecordEntry, payload: object) {
  const data = { kind: "DreggFi recorded run", environment: flow.environment, actors: flow.actors,
    run, sources: flow.sources, coverage: coverage(flow, run), ...payload };
  const a = document.createElement("a");
  a.href = URL.createObjectURL(new Blob([JSON.stringify(data, null, 2)], { type: "application/json" }));
  a.download = `dregg-${flow.id}-${run.id}.json`;
  a.click();
  setTimeout(() => URL.revokeObjectURL(a.href), 1000);
}

function recordControls(root: HTMLElement, record: RecordEntry) {
  const { flow, run } = record;
  const note = root.querySelector<HTMLElement>("[data-coverage]")!;
  const buttons = root.querySelectorAll<HTMLButtonElement>("[data-inspect-run], [data-export]");
  for (const button of buttons) button.onclick = async () => {
    const inspect = button.hasAttribute("data-inspect-run");
    buttons.forEach(b => b.disabled = true);
    note.textContent = "Reading public evidence…";
    try {
      if (flow.id === "swap") {
        const bundle = await loadEvidence(SAMPLE);
        if (!root.isConnected) return;
        if (inspect) await openEvidence(bundle);
        else exportRecord(record, { evidence: JSON.parse(encodeEvidence(bundle)) });
      } else {
        const items = await researchEvidence(flow, run);
        if (!root.isConnected) return;
        if (inspect) {
          items.slice(1).forEach(offerObject);
          inspectObject(items[0]!);
        } else exportRecord(record, JSON.parse(encodeObjects(items)));
      }
      note.textContent = coverage(flow, run);
    } catch (error) {
      note.textContent = "Evidence unavailable · " + (error instanceof Error ? error.message : "Try again.");
    } finally {
      buttons.forEach(b => b.disabled = false);
    }
  };
}

type Method = [string, (host: HTMLElement) => void];
function methods(flow: Flow, run: Run): Method[] {
  const name = run.id === "eth-sol-paid" ? "Delivery quote" : run.id === "eth-sol-refund"
    ? "Refund" : flow.method;
  const list: Method[] = [[name, (host) => mountCheck(host, flow.id, run.id)]];
  if (flow.id === "payments") list.push(
    ["Batch relay", (host) => mountEvmRelay(host, run.id)],
    ["New proof", mountFreshPayment],
  );
  if (flow.id === "interchain" && run.id.startsWith("sol-")) {
    list.push(["Relay recovery", (host) => mountHandoff(host, run.id)]);
    if (run.id === "sol-eth-paid") list.push(["Deposit recovery", mountRecipient]);
  }
  if (flow.id === "inference" && run.id === "full") list.push(["Audit report", mountInferenceReceipt]);
  return list;
}

function tools(container: HTMLElement, flow: Flow, run: Run) {
  const list = methods(flow, run);
  const menu = container.querySelector("div")!;
  const panels = list.map(([label, mount]) => {
    const panel = document.createElement("div");
    panel.className = "pr-check";
    panel.hidden = true;
    const control = document.createElement("button");
    control.type = "button";
    control.textContent = label;
    control.onclick = () => {
      for (const entry of panels) {
        entry.panel.hidden = entry.panel !== panel;
        entry.control.setAttribute("aria-pressed", String(entry.panel === panel));
      }
      if (!panel.hasChildNodes()) {
        try {
          mount(panel);
        } catch (error) {
          panel.textContent = error instanceof Error ? error.message : "Check unavailable.";
        }
      }
    };
    menu.append(control);
    container.append(panel);
    return { control, panel };
  });
  menu.hidden = panels.length < 2;
  panels[0]!.control.click();
}

function detail(root: HTMLElement, record: RecordEntry) {
  const { flow, run } = record;
  root.dataset.protocolRun = run.id;
  root.innerHTML = `
    <div class="pr-return"><a href="#protocol">← Records</a><a href="#protocol/recover">Recovery cases</a></div>
    <div class="pr-head">
      <h1>${flow.title}</h1>
      ${flow.runs.length > 1 ? `<select aria-label="Recorded run">${flow.runs.map((r) =>
        `<option value="${r.id}" ${r === run ? "selected" : ""}>${r.name}</option>`).join("")}</select>` : `<span>${run.name}</span>`}
      ${document.getElementById("image-view") ? '<button type="button" data-inspect-run>Inspect</button>' : ""}
      <button type="button" data-export>Export JSON ↓</button>
    </div>
    <p class="pr-muted">${flow.environment}</p>
    <p class="pr-muted" data-coverage aria-live="polite">${coverage(flow, run)}</p>
    <div class="pr-summary">
      <dl class="pr-metrics">${metrics(run)}</dl>
      <p>${run.outcome}</p>
    </div>
    ${flow.id === "inference" ? `<details class="pr-split"><summary>${chevron}Reserve allocation</summary>${funding(run)}</details>` : ""}
    <div class="pr-detail">
      <section class="pr-tools" aria-label="Local tools">
        <div role="group" aria-label="Method"></div>
      </section>
      <div>${evidence(record)}
        <nav class="pr-related" aria-label="Related tools">${flow.links.map(([label, path]) => related(label, path)).join("")}</nav>
      </div>
    </div>`;
  const variantsMenu = root.querySelector("select");
  if (variantsMenu) variantsMenu.onchange = () => location.hash = "protocol/" + flow.id + "/" + variantsMenu.value;
  recordControls(root, record);
  const events = [...root.querySelectorAll<HTMLDetailsElement>(".pr-evidence details")];
  const expand = root.querySelector<HTMLButtonElement>(".pr-evidence button")!;
  const allOpen = () => events.every((event) => event.open);
  events.forEach((event) => event.ontoggle = () => expand.textContent = allOpen() ? "Collapse all" : "Expand all");
  expand.onclick = () => {
    const open = !allOpen();
    events.forEach((event) => event.open = open);
  };
  tools(root.querySelector(".pr-tools")!, flow, run);
}

export function mountProtocol(root: HTMLElement, route: string): () => void {
  const view = document.createElement("div");
  view.className = "df-protocol";
  root.replaceChildren(view);
  const [, flow, run] = route.split("/");
  const record = records.find((entry) => entry.flow.id === flow && (!run || entry.run.id === run));
  if (record) detail(view, record);
  else archive(view, flow === "recover");
  return () => view.remove();
}
