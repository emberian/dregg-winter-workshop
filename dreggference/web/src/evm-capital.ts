import { collections, limit, phases, sum, type Call, type Run } from "./settlement-runs";
import { mountRecovery } from "./evm-recovery";
import { badge, claims, deeper, type Source } from "./bench";
import { journey, paymentRun, restoreSepolia, stepId } from "./image-sepolia";

const num = (n: number) => n.toLocaleString("en-US");
const slots = (n: number) => n + (n === 1 ? " slot" : " slots");
const seconds = (ms: number) => (ms / 1000).toFixed(2) + " s";
const total = (values: number[]) => values.reduce((a, b) => a + b, 0);
const net = (group: Call[], contract: "vault" | "verifier") =>
  group.reduce((s, r) => s + r.storage![contract].added - r.storage![contract].cleared, 0);

function label(text: string, tag = "span") {
  const node = document.createElement(tag);
  node.textContent = text;
  return node;
}

function bar(fraction: number) {
  const node = label("");
  node.className = "evm-bar";
  node.style.setProperty("--evm-share", String(fraction));
  return node;
}

function button(fn: () => void) {
  const control = document.createElement("button");
  control.type = "button";
  control.onclick = fn;
  return control;
}

// Work in whole wei so an editable gwei price never leaves a floating-point
// tail in the quoted ETH. Sub-wei gas prices cannot be used in a transaction.
export function estimateEth(gas: number, gwei: string) {
  if (!/^(?:\d+|\d*\.\d{1,9})$/.test(gwei) || gwei.length > 40) return;
  const [integer, fraction = ""] = gwei.split(".");
  const wei = BigInt(integer + fraction.padEnd(9, "0")) * BigInt(gas);
  const raw = wei.toString().padStart(19, "0");
  return (raw.slice(0, -18) + "." + raw.slice(-18)).replace(/\.?0+$/, "") + " ETH";
}

// One status badge per instrument, and what the page establishes at its foot.
function bench(view: HTMLElement) {
  const desk = view.querySelector<HTMLElement>(".evm-desk")!;
  desk.classList.add("bn");
  const marks: [string, Source][] = [
    [".evm-public h1", "recorded"], [".evm-title h2", "recorded"], [".evm-fees .evm-head h2", "browser"],
    [".evm-recovery .evm-head h2", "browser"],
  ];
  for (const [selector, kind] of marks) desk.querySelector(selector)?.append(badge(kind));
  desk.append(
    claims(
      ["No theorem is shown on this page. The Sepolia verifier contract accepted each archived proof; its receipts record that."],
      ["The archived Sepolia calls: each calldata digest and its statement and proof slices, against the pinned manifest.",
        "Invoice membership: the Merkle path rebuilt from the public reads to the recorded root.",
        "Fee estimates: the recorded gas times the price you enter."],
      ["Archived RPC responses, for the Sepolia calls' inclusion and finality.",
        "The cost runs were measured on a local Anvil node (Osaka rules, chain 31337) with synthetic funds, not on Sepolia.",
        "A membership match holds at the recorded root only; finality, ownership and unspent status need separate evidence."]),
    deeper([
      ["#image/sepolia", "Walkthrough", "The Sepolia payment, call by call"],
      ["#lab/vault", "Vault tool", "Check a note against the vault"],
      ["#protocol/payments/salted-16", "16-wallet payment", "A recorded run"],
      ["#protocol/recover", "Recovery cases", "When a payment stops halfway"],
    ]));
}

export function mountEthereum(view: HTMLElement) {
  bench(view);
  const el = <T extends HTMLElement = HTMLElement>(id: string) => view.querySelector<T>("#evm-" + id)!;
  const price = el<HTMLInputElement>("price");
  const rail = el("gas-rail");
  const download = el<HTMLAnchorElement>("download");
  const base = el<HTMLSelectElement>("base");
  let active: Run | undefined;

  // Reuse Image's pinned capture. A missing archive must not prevent
  // offline comparison of the separately bundled Anvil measurements.
  const publicCalls = el("public-calls");
  void restoreSepolia().then(() => {
    publicCalls.replaceChildren(...paymentRun().trace.steps.map((step, i) => {
      const link = document.createElement("a");
      link.href = "#image/" + encodeURIComponent(stepId(i));
      link.append(label(journey[i]!, "b"), label(num(step.gasUsed) + " gas", "code"));
      link.title = "Inspect block " + num(step.block) + " in its walkthrough";
      return link;
    }));
  }).catch(() => {
    publicCalls.textContent = "Sepolia archive unavailable. Open Activity for recent transactions.";
  });

  function choose(run: Run) {
    history.replaceState(history.state, "", "#ethereum/" + run.id);
    select(run);
  }

  const tabs = collections.map(group => {
    const tab = button(() => choose(group.runs[0]!));
    tab.textContent = group.name === "Archive" ? "Earlier builds" : group.name;
    el("collections").append(tab);
    return tab;
  });

  function compare(group: typeof collections[number]) {
    tabs.forEach((tab, i) => tab.setAttribute("aria-pressed", String(group === collections[i])));
    el("scope").textContent = group.scope;
    const [first, second] = group.runs;
    // A full payment includes the transfer and root publication. Only
    // compare these with other full payments, including earlier builds.
    const previous = base.value;
    const peers = collections.filter(c => !!c.runs[0]!.exit === !!first!.exit);
    base.replaceChildren();
    for (const candidate of peers) {
      const options = document.createElement("optgroup");
      options.label = candidate.name;
      for (const run of candidate.runs) {
        const prefix = run.exit ? "" : candidate.name === "Archive" ? "Earlier · " : "Jaune · ";
        options.append(new Option(prefix + run.name, run.id));
      }
      base.append(options);
    }
    base.value = previous;
    if (!base.value) base.value = peers.find(c => c !== group)?.runs[0]!.id ?? group.runs[2]!.id;
    const timing = first!.exit ? "Browser" : "Proving";
    el("time-title").textContent = timing;
    const max = Math.max(...group.runs.map(r => sum(r.calls)));
    el("comparison").replaceChildren(...group.runs.map(run => {
      const row = button(() => choose(run));
      row.className = "evm-run-row";
      const gas = num(sum(run.calls));
      const duration = run.times ? seconds(total(run.times)) : "—";
      const bytes = num(sum(run.calls, "bytes")) + " B";
      row.setAttribute("aria-label", [run.name, gas + " gas", run.calls.length + " transactions",
        timing + " " + (run.times ? duration : "unavailable"), bytes + " calldata"].join(", "));
      row.append(label(run.name, "b"), bar(sum(run.calls) / max), label(gas), label(String(run.calls.length)),
        label(duration), label(bytes));
      return row;
    }));
    const tradeoff = el("tradeoff");
    if (first!.exit) {
      const savings = first!.exit.inclusiveCallGas.air - group.runs[2]!.exit!.inclusiveCallGas.air;
      tradeoff.textContent = "Exit2 cut gate and wiring checks by " + num(savings) +
        " gas in both trials. Browser time covers the Wasm withdrawal call.";
    } else {
      tradeoff.textContent = "Folded rate 8 saved " + num(sum(first!.calls) - sum(second!.calls)) +
        " gas over rate 5 and took " + seconds(total(second!.times!) - total(first!.times!)) + " longer to prove.";
    }
  }

  function updateDelta() {
    const other = collections.flatMap(group => group.runs).find(run => run.id === base.value);
    if (!active || !other) return;
    const delta = (n: number) => (n > 0 ? "+" : "") + num(n);
    const gas = sum(active.calls) - sum(other.calls);
    const bytes = sum(active.calls, "bytes") - sum(other.calls, "bytes");
    el("delta").textContent = active === other ? "Select another run to see the difference." :
      "Selected run · " + delta(gas) + " gas · " + delta(bytes) + " B calldata";
  }
  base.onchange = updateDelta;

  function inspect(run: Run, i: number) {
    const {calls, exit} = run;
    const row = calls[i]!;
    const prefix = calls.slice(0, i + 1);
    Array.from(rail.children).forEach((b, j) => b.setAttribute("aria-pressed", String(i === j)));
    Array.from(el("cost").children).forEach(b =>
      b.setAttribute("aria-pressed", String((b as HTMLElement).dataset.phase === row.phase)));
    el("step").textContent = "#" + (i + 1) + " · " + row.phase + " · " + row.action;
    const detail = el("detail");
    detail.replaceChildren();
    function field(name: string, value: string, digest = false) {
      const pair = label("", "div");
      if (digest) pair.className = "evm-digest";
      pair.append(label(name, "dt"), label(value, "dd"));
      detail.append(pair);
    }
    field("Gas used", num(row.gas));
    field("Headroom", num(limit - row.gas) + " gas");
    if (row.floor) field("Calldata floor", num(row.floor) + " gas");
    field("Calldata", num(row.bytes) + " B" + (row.zeros === undefined ? "" : " · " + num(row.zeros) + " zero bytes"));
    if (row.hash) field("Transaction hash", row.hash, true);
    if (row.selector) field("Method selector", row.selector);
    const components = el("components");
    components.hidden = !exit;
    if (exit) {
      field("Wasm memory", (exit.browser.wasmBytes / 2 ** 20).toFixed(2) + " MiB");
      field("Rejected inputs", num(exit.changedInputs));
      field("Failed replay", num(exit.replayGas) + " gas");
      if (exit.rejectedPayoutGas) field("Failed payout", num(exit.rejectedPayoutGas) + " gas");
      // Both top-level calls include their children. Nested trace entries
      // would double count work. Exit1 records only the inputs to the residual.
      const {air, pcs} = exit.inclusiveCallGas;
      const parts = {
        "Intrinsic": exit.intrinsic,
        "Gate and wiring": air,
        "Opening": pcs,
        "Vault and calls": row.gas - exit.intrinsic - air - pcs,
      };
      components.replaceChildren(...Object.entries(parts).map(([name, cost]) => {
        const part = label("", "div");
        part.append(label(name), bar(cost / row.gas), label(num(cost) + " gas"));
        return part;
      }));
    }

    const changes = el("changes");
    changes.hidden = !row.storage;
    changes.replaceChildren();
    let running = "Through #" + (i + 1) + " · " + num(sum(prefix)) + " gas";
    if (row.storage) {
      const cells = ["Slots", "Added", "Updated", "Cleared"];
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
    const group = collections.find(g => g.runs.includes(run))!;
    if (!active || !group.runs.includes(active)) compare(group);
    active = run;
    updateDelta();
    const { calls, proofs, times, exit } = run;
    const gas = sum(calls);
    const storage = calls.every(c => c.storage);
    Array.from(el("comparison").children).forEach((b,i) => b.setAttribute("aria-pressed", String(group.runs[i] === run)));
    el("fee-label").textContent = run.name;
    el("selected").textContent = run.name + (exit ? "" : " · " + run.profile);
    el("transport").textContent = num(total(proofs)) + " B proof · " + num(sum(calls,"bytes")) +
      " B calldata · " + num(limit) + " gas limit per tx";
    el("cost").hidden = !!exit;
    el("cost").replaceChildren(...(exit ? [] : phases.map((phase, j) => {
      const subset = calls.filter(c => c.phase === phase);
      const last = calls.indexOf(subset.at(-1)!);
      const control = button(() => {
        inspect(run, last);
        revealCall();
      });
      control.dataset.phase = phase;
      const k = j === 0 ? 0 : 1;
      const proof = phase === "Publish root" ? num(sum(subset, "bytes")) + " B calldata" :
        num(proofs[k]!) + " B proof" + (times ? " · " + seconds(times[k]!) : "");
      control.append(label(phase + " × " + subset.length, "b"), label(num(sum(subset)) + " gas"), label(proof));
      return control;
    })));

    function estimate() {
      const value = estimateEth(gas, price.value);
      el("eth").textContent = value ?? "Use a nonnegative price with up to 9 decimal places.";
      price.setAttribute("aria-invalid", String(!value));
    }
    price.oninput = estimate;
    estimate();
    el("formula").textContent = num(gas) + " gas across " + calls.length + (calls.length === 1 ? " transaction" : " transactions");
    el("setup").textContent = "Excludes funding and setup. " + (run.setup === undefined
      ? "Verifier setup cost unavailable." : "Verifier setup used " + num(run.setup) + " gas.");
    rail.replaceChildren(...calls.map((row, i) => {
      const control = button(() => inspect(run, i));
      control.className = "evm-call-row";
      const share = (100 * row.gas / limit).toFixed(1) + "%";
      const meter = bar(row.gas / limit);
      meter.append(label(share));
      control.title = row.action;
      control.setAttribute("aria-label", "#" + (i + 1) + " · " + row.phase + " · " + row.action +
        " · " + num(row.gas) + " gas · " + share + " of limit · " + num(row.bytes) + " bytes");
      control.append(label(String(i + 1)), label(row.phase, "b"), label(num(row.gas)), meter, label(num(row.bytes) + " B"));
      return control;
    }));
    inspect(run, calls.length - 1);
    revealCall();

    if (download.download !== run.capture) {
      if (download.href) URL.revokeObjectURL(download.href);
      download.download = run.capture;
      download.href = URL.createObjectURL(new Blob([JSON.stringify(run.data, null, 2)], {type:"application/json"}));
    }
    el("scope-note").textContent = exit
      ? "Each run pays one full note from an older root in a separate test vault. The total excludes deposits, setup and failed calls."
      : storage ? "The Everyday80 run used a staged verifier. No browser timings were captured. Interrupted runs can leave a checkpoint in storage."
      : "Proving combines both browsers and excludes confirmation. DirectP3Lab uses experimental Plonky3 proofs with open privacy and soundness questions. Storage changes were not recorded.";
    el("persistent").hidden = !storage;
    if (!storage) return;
    el("retained").textContent = "Net vault " + slots(net(calls,"vault")) + " · Verifier " +
      slots(net(calls,"verifier")) + " · " + phases.map(phase => phase + " +" +
        net(calls.filter(c => c.phase === phase), "vault")).join(" · ");
    const frontier = calls.reduce((n, r) => n + r.storage!.frontier, 0);
    el("frontier").textContent = "Four nullifiers, one published root and " + slots(frontier) +
      " in the tree frontier remain. The last call clears the verifier checkpoint. Counts cover nonzero 32-byte storage slots only.";
  }

  function revealCall() {
    // Keep the current row inside a long staged trace without scrolling the page.
    const row = rail.querySelector<HTMLElement>('[aria-pressed="true"]');
    if (!row || !rail.clientHeight) return;
    if (row.offsetTop < rail.scrollTop) rail.scrollTop = row.offsetTop;
    else if (row.offsetTop + row.offsetHeight > rail.scrollTop + rail.clientHeight)
      rail.scrollTop = row.offsetTop + row.offsetHeight - rail.clientHeight;
  }

  function fromLink() {
    const [route, id] = location.hash.split("/");
    if (route !== "#ethereum") return;
    const run = collections.flatMap(c => c.runs).find(r => r.id === id) ?? active ?? collections[0]!.runs[0]!;
    if (active !== run) select(run);
  }
  window.addEventListener("hashchange", fromLink);
  new ResizeObserver(revealCall).observe(rail);
  fromLink();
  mountRecovery(view);
}
