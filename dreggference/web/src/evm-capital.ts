import report from "./evm-capital.json";

const el = (id: string) => document.getElementById(id)!;
const num = (n: number) => n.toLocaleString("en-US");
const { rows } = report;
(el("download") as HTMLAnchorElement).href = URL.createObjectURL(
  new Blob([JSON.stringify(report, null, 2)], {type:"application/json"}),
);
type Row = (typeof rows)[number];
const gas = (group: Row[]) => group.reduce((s, r) => s + r.gas, 0);
const net = (group: Row[], contract: "vault" | "verifier") =>
  group.reduce((s, r) => s + r[contract].added - r[contract].cleared, 0);
const slots = (n: number) => n + (n === 1 ? " slot" : " slots");
el("gas").textContent = num(gas(rows)) + " gas";
el("retained").textContent = slots(net(rows, "vault"));
el("checkpoints").textContent = slots(net(rows, "verifier"));
const price = el("price") as HTMLInputElement;
function estimate() {
  const eth = gas(rows) * price.valueAsNumber / 1e9;
  el("eth").textContent = Number.isFinite(eth) && eth >= 0
    ? eth.toLocaleString("en-US", {maximumFractionDigits: 18}) + " ETH for " + rows.length + " transactions"
    : "Enter a nonnegative price";
}
price.oninput = estimate;
estimate();

const phases = [...new Set(rows.map(r => r.phase))];
const colors = ["var(--mint)", "#ffcf83", "var(--purple)"];
const rail = el("gasRail");
function show(i: number) {
  const row = rows[i]!;
  const prefix = rows.slice(0, i + 1);
  Array.from(rail.children).forEach((b, j) => b.setAttribute("aria-pressed", String(i === j)));
  // The order follows the prepare/step loop and fixed suffix in row-settle.mjs.
  const group = rows.filter(r => r.phase === row.phase);
  const index = group.indexOf(row);
  const suffix = ["Bind proof", "Build basis", "Check projection", "Verify opening and spend"];
  const call = group.length === 1 ? "commitRoot" : index === 0 ? "Prepare" :
    suffix[index - group.length + suffix.length] ?? "Arithmetic page " + (index + 1);
  el("step").textContent = "#" + (i + 1) + " · " + row.phase + " · " + call;
  el("detail").textContent = num(row.gas) + " gas · " + num(row.bytes) + " bytes of calldata";
  const cells = ["Contract", "Added", "Updated", "Cleared"];
  for (const key of ["vault", "verifier"] as const) {
    const { added, changed, cleared } = row[key];
    cells.push(key === "vault" ? "Vault" : "Verifier", num(added), num(changed), num(cleared));
  }
  el("changes").replaceChildren(...cells.map(value => {
    const cell = document.createElement("span");
    cell.textContent = value;
    return cell;
  }));
  el("running").textContent = "Net growth through #" + (i + 1) + " · vault " +
    slots(net(prefix, "vault")) + " · verifier " + slots(net(prefix, "verifier"));
}
const summary = phases.map((phase, j) => {
  const group = rows.filter(r => r.phase === phase);
  const button = document.createElement("button");
  const title = document.createElement("b");
  title.style.color = colors[j]!;
  title.textContent = phase + " × " + group.length;
  button.append(title, num(gas(group)) + " gas");
  button.onclick = () => show(rows.indexOf(group.at(-1)!));
  el("cost").append(button);
  return phase + "  +" + slots(net(group, "vault"));
});
el("survives").textContent = summary.join("  ·  ");
const frontier = rows.reduce((n, r) => n + r.frontier, 0);
el("frontier").textContent = "Each spend records two nullifiers, including the dummy input on exit. " +
  "One published root brings the total to five new mapping entries. This run also populated " +
  slots(frontier) + " in the reusable tree frontier.";
el("transport").textContent = "Proofs of " + report.proofBytes.map(num).join(" and ") +
  " bytes generated " + num(rows.reduce((n, r) => n + r.bytes, 0)) +
  " bytes of total calldata including verifier programs, hints and intermediate results.";
rows.forEach((row, i) => {
  const bar = document.createElement("button");
  bar.style.setProperty("--bar", colors[phases.indexOf(row.phase)]!);
  bar.style.setProperty("--gas", Math.max(1, 100 * row.gas / 16777216) + "%");
  bar.title = "#" + (i + 1) + " · " + row.phase + " · " + num(row.gas) + " gas";
  bar.setAttribute("aria-label", bar.title);
  bar.onclick = () => show(i);
  rail.append(bar);
});
show(rows.length - 1);
