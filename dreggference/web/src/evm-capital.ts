import { compact, fast, limit, phases, runs, sum, type Call, type Run } from "./settlement-runs";
import { mountRecovery } from "./evm-recovery";

const el = (id: string) => document.getElementById(id)!;
const num = (n: number) => n.toLocaleString("en-US");
const slots = (n: number) => n + (n === 1 ? " slot" : " slots");
const seconds = (ms: number) => (ms / 1000).toFixed(2) + " s";
const proofTime = (r: Run) => r.times![0] + r.times![1];
const colors = ["var(--mint)", "#ffcf83", "var(--purple)"];
const rail = el("gasRail");
const price = el("price") as HTMLInputElement;
const download = el("download") as HTMLAnchorElement;
const net = (group: Call[], contract: "vault" | "verifier") =>
  group.reduce((s, r) => s + r.storage![contract].added - r.storage![contract].cleared, 0);

function label(text: string, tag = "span") {
  const node = document.createElement(tag);
  node.textContent = text;
  return node;
}

const maxGas = Math.max(...runs.map(r => sum(r.calls)));
const options = runs.map(run => {
  const button = document.createElement("button");
  const gas = sum(run.calls);
  const track = label("", "span");
  track.className = "track";
  track.style.setProperty("--share", (100 * gas / maxGas) + "%");
  button.append(label(run.name, "b"), track, label(num(gas) + " gas"),
    label(run.calls.length + " tx"), label(run.times ? seconds(proofTime(run)) + " proving" : "Time unavailable"));
  button.onclick = () => {
    const url = new URL(location.href);
    url.hash = run.id;
    history.replaceState(null, "", url);
    select(run);
  };
  el("comparison").append(button);
  return button;
});

el("tradeoff").textContent = "In these two folded runs, rate 8 saved " +
  num(sum(fast.calls) - sum(compact.calls)) + " gas and took " +
  seconds(proofTime(compact) - proofTime(fast)) + " longer to prove across the two browsers.";

function show(calls: Call[], i: number) {
  const row = calls[i]!;
  const prefix = calls.slice(0, i + 1);
  Array.from(rail.children).forEach((b, j) => b.setAttribute("aria-pressed", String(i === j)));
  el("step").textContent = "#" + (i + 1) + " · " + row.phase + " · " + row.action;
  el("detail").textContent = num(row.gas) + " gas · " + num(row.bytes) + " bytes of calldata";
  const changes = el("changes");
  changes.hidden = !row.storage;
  changes.replaceChildren();
  let running = "Through #" + (i + 1) + " · " + num(sum(prefix)) + " gas";
  if (row.storage) {
    const cells = ["Contract", "Added", "Updated", "Cleared"];
    for (const key of ["vault", "verifier"] as const) {
      const { added, changed, cleared } = row.storage[key];
      cells.push(key === "vault" ? "Vault" : "Verifier", num(added), num(changed), num(cleared));
    }
    changes.append(...cells.map(value => label(value)));
    running += " · net vault " + slots(net(prefix, "vault")) + " · verifier " + slots(net(prefix, "verifier"));
  }
  el("running").textContent = running;
}

function select(run: Run) {
  const { calls, proofs, times } = run;
  const total = sum(calls);
  const storage = calls.every(c => c.storage);
  options.forEach((button, i) => button.setAttribute("aria-pressed", String(runs[i] === run)));
  el("selected").textContent = run.name + " / " + run.profile;
  el("cost").replaceChildren(...phases.map((phase, j) => {
    const group = calls.filter(c => c.phase === phase);
    const button = document.createElement("button");
    const title = label(phase + " × " + group.length, "b");
    title.style.color = colors[j]!;
    const k = j === 0 ? 0 : 1;
    const work = phase === "Publish root" ? num(sum(group, "bytes")) + " B calldata" :
      num(proofs[k]!) + " B proof · " + (times ? seconds(times[k]) : "time unavailable");
    button.append(title, num(sum(group)) + " gas", label(work));
    button.onclick = () => show(calls, calls.indexOf(group.at(-1)!));
    return button;
  }));
  el("transport").textContent = num(proofs[0]! + proofs[1]!) + " bytes of proofs · " +
    num(sum(calls, "bytes")) + " bytes of total calldata" +
    (storage ? " including verifier programs, hints and intermediate results." : ".");
  function estimate() {
    const eth = total * price.valueAsNumber / 1e9;
    el("eth").textContent = Number.isFinite(eth) && eth >= 0
      ? eth.toLocaleString("en-US", {maximumFractionDigits: 18}) + " ETH for " + calls.length + " transactions"
      : "Enter a nonnegative price";
  }
  price.oninput = estimate;
  estimate();
  el("setup").textContent = (run.setup === undefined ? "Verifier setup cost unavailable." :
    "Separate verifier setup consumed " + num(run.setup) + " gas.") +
    (storage ? "" : " This run has no storage measurements.");
  rail.replaceChildren(...calls.map((row, i) => {
    const bar = document.createElement("button");
    bar.style.setProperty("--bar", colors[phases.indexOf(row.phase)]!);
    bar.style.setProperty("--gas", Math.max(1, 100 * row.gas / limit) + "%");
    bar.title = "#" + (i + 1) + " · " + row.phase + " · " + num(row.gas) + " gas";
    bar.setAttribute("aria-label", bar.title);
    bar.onclick = () => show(calls, i);
    return bar;
  }));
  show(calls, calls.length - 1);

  if (download.href) URL.revokeObjectURL(download.href);
  download.download = run.capture;
  download.href = URL.createObjectURL(new Blob([JSON.stringify(run.data, null, 2)], {type:"application/json"}));
  el("persistent").hidden = !storage;
  if (!storage) return;
  el("gas").textContent = num(total) + " gas";
  el("retained").textContent = slots(net(calls, "vault"));
  el("checkpoints").textContent = slots(net(calls, "verifier"));
  el("survives").textContent = phases.map(phase =>
    phase + "  +" + slots(net(calls.filter(c => c.phase === phase), "vault"))).join("  ·  ");
  const frontier = calls.reduce((n, r) => n + r.storage!.frontier, 0);
  el("frontier").textContent = "Each spend records two nullifiers, including the dummy input on exit. " +
    "One published root brings the total to five new mapping entries. This run also populated " +
    slots(frontier) + " in the reusable tree frontier.";
}

const fromLink = () => select(runs.find(r => r.id === location.hash.slice(1)) ?? fast);
window.addEventListener("hashchange", fromLink);
fromLink();
mountRecovery();
