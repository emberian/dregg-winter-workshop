import markup from "./explorer.html?raw";
import captures from "./proof-captures.json";
import { bytesToHex, hexToBytes } from "./encoding";
import { stage, attachReplay } from "./stage";
import { explorerTransactionUrl } from "./api";
import { TRANSFER, pathRoot, statement, PROGRAM, type Capture } from "./coreceipt";
import { archived, encodeEvidence, decodeEvidence, evidenceLimit, examples, readStatement, loadEvidence,
  prepareVerifier, recoverEvidence, type EvidenceBundle, type ProofEvidence } from "./evidence";
import { statementLayout } from "./proof-layout";
import { reflectEvidence } from "./image-evidence";
import { objects } from "./image";
const short = (s: string) => s.slice(0, 9) + "…" + s.slice(-8);
const num = (v: number) => v.toLocaleString("en-US");
const tier = (v: number | undefined) => (v === 1 ? "Everyday80" : v === 2 ? "Standard128" : "Unknown");
function money(v: bigint, dec: number, mint: string) {
  const asset =
    mint === "So11111111111111111111111111111111111111112"
      ? "wSOL"
      : mint === "3YYSHmESb13UkRMZyUncP3o3PqcTHHk69mYpYSkdorw6"
        ? "USDC"
        : short(mint);
  const digits = v.toString().padStart(dec + 1, "0");
  return (
    (dec ? (digits.slice(0, -dec) + "." + digits.slice(-dec)).replace(/\.?0+$/, "") : digits) + " " + asset
  );
}
function fieldMeaning(label: string, raw: Uint8Array, p: ProofEvidence, f: ReturnType<typeof readStatement>) {
  const value = new DataView(raw.buffer, raw.byteOffset, raw.length).getBigUint64(0, true);
  const empty = !raw.some(Boolean);
  if (label === "Pool root") return "Root used when proving the spend. The pool may have advanced since then.";
  if (label === "Pool scope") return "Binds the statement to this program, network and Pool5 instance.";
  if (/nullifier/i.test(label)) return "The pool records this value to prevent a second spend.";
  if (label.startsWith("Output commitment")) {
    if ("outputs" in f) return "The pool recorded this output at leaf " + (f.first + Number(label.slice(-1)) - 1) + ".";
    return "One of three output commitments from the private funding spend.";
  }
  if (label.startsWith("POI link")) return "Commitment for a separate association proof.";
  if (label === "Public asset") return "Asset identifier for public withdrawals and relay fees.";
  if (label === "Public output" || label === "Public withdrawal" || label === "Relay fee")
    return value.toLocaleString("en-US") + " base units";
  if (label === "Binding" || label.endsWith("binding")) return "Commits this proof to the settlement route and its public terms.";
  if ("mode" in f) {
    if (label === "Expiry slot") return "Refund becomes available at slot " + value.toLocaleString("en-US");
    if (label === "Settlement mode") return value === 0n ? "Payment for earned ticks" : "Refund to payer";
    if (label === "Payee proceeds") return empty ? "No payment to the payee" : "Commitment to the payee’s payment note";
    if (label === "Payer refund") return empty ? "No refund" : "Commitment to the payer’s refund note";
  }
  if (p.kind === "fill" && "buy" in f) {
    if (label === "Sell mint") return f.sellMint;
    if (label === "Buy mint") return f.buyMint;
    if (label === "Action") return "Fill the order";
    if (label === "Application tag") return "Commits to the token pair, price schedule, expiry and other order terms.";
    if (label === "Delivered" || label === "Minimum buy") return money(value, f.buyDecimals, f.buyMint);
    if (label === "Output amount" || label === "Remaining before action")
      return money(value, f.sellDecimals, f.sellMint);
    if (label === "Receive precommitment") return "The order fixes the recipient before the solver delivers the buy asset.";
    if (label === "Proceeds commitment") return "Commitment to the note worth " + money(f.buy, f.buyDecimals, f.buyMint);
    if (label === "Remainder or refund") return empty ? "No remainder" : "Commitment to the remaining sell amount";
    if (label.startsWith("Bus ")) return "This fill has no linked bus.";
  }
  return undefined;
}

/** Inline explorer. The embedding application owns navigation and URLs. */
export function mountExplorer(root: HTMLElement, signature = TRANSFER) {
  const el = (id: string) => root.querySelector<HTMLElement>("#" + id)!;
  const input = (id: string) => el(id) as HTMLInputElement;
  const write = (id: string, s: string) => {
    el(id).textContent = s;
  };
  const link = (id: string, sig: string, label: string) => {
    (el(id) as HTMLAnchorElement).href = explorerTransactionUrl(sig);
    write(id, label);
  };
  root.classList.add("receipt-explorer");
  root.innerHTML = markup;
  const more = el("more-captures") as HTMLSelectElement;
  const titles: Record<string, string> = {
    send: "Send", return: "Return", "payword-1": "PayWord · first close", "payword-browser": "PayWord · browser",
  };
  for (const [sig, {name}] of Object.entries(captures)) {
    if (!examples.includes(sig)) more.add(new Option(titles[name] ?? name, sig));
  }
  more.onchange = () => void load(more.value);
  const jumps = root.querySelectorAll<HTMLButtonElement>("[data-section]");
  for (const jump of jumps) {
    const target = el(jump.dataset.section!);
    jump.onclick = () => {
      if (target instanceof HTMLDetailsElement) target.open = true;
      target.tabIndex = -1;
      target.focus({preventScroll: true});
      target.scrollIntoView({block: "start"});
    };
  }
  let stopWorker: (() => void) | undefined;
  let blob = "";
  let disposed = false;
  let current = new AbortController();
  const button = (id: string) => el(id) as HTMLButtonElement;
  const names = {transfer:"JoinSplit", funding:"Funding", fill:"CoReceipt", payword:"PayWord"};
  const message = (e: unknown) => e instanceof Error ? e.message : String(e);
  function render(bundle: EvidenceBundle, imported = false) {
    const {signature:sig, data, proofs} = bundle;
    const {transaction:t, leaf, path} = data;
    const f = readStatement(data, sig);
    const transfer = "outputs" in f;
    const payword = "mode" in f;
    const swap = "buy" in f;
    const funded = swap && !!f.funding;
    const main = proofs.at(-1)!;
    const archive = main.archive;
    const title = names[main.kind];
    const projected = document.getElementById("image-view") && reflectEvidence(bundle);
    const objectLink = (suffix: string, label: string, offset?: number) => {
      const id = projected && projected.id + suffix;
      const item = id && objects.get(id);
      if (!item) return document.createTextNode(label);
      const a = document.createElement("a");
      a.href = "#image/" + encodeURIComponent(item.id) + (offset === undefined ? "" : "/" + offset);
      a.textContent = label;
      a.title = "Open walkthrough · " + item.title;
      return a;
    };
    el("open-image").hidden = !projected;
    root.querySelector<HTMLElement>(".proof-links")!.hidden = !projected;
    if (projected) {
      el("open-image").replaceChildren(objectLink("", "Open walkthrough"));
      const activity = el("activity-link") as HTMLAnchorElement;
      // Activity indexes a limited window on the current pool. The archive
      // includes an older deployment, and file imports stay local.
      const recent = !imported && !archived(sig);
      activity.href = recent ? "#activity/" + sig : "#activity";
      activity.textContent = recent ? "View in Activity" : "Recent pool activity";
      const related = el("related-run") as HTMLAnchorElement;
      related.href = payword ? "#lab/roles/tab" : swap ? "#protocol/swap/devnet" : "#lab/prover";
      related.textContent = payword ? "Try PayWord settlement" : swap ?
        (sig === examples[1] ? "Walk through this fill" : "Compare a recorded fill") : "Benchmark the browser prover";
    }
    link("tx", sig, "Slot " + num(t.slot) + " ↗");
    el("rpc").onclick = () => void load(sig, true);
    const endpoint = (label: string, value: string, suffix?: string) => {
      const row = document.createElement("div");
      const name = document.createElement("span"), code = document.createElement("code");
      name.append(suffix ? objectLink(suffix,label) : label);
      code.textContent = short(value);
      code.title = value;
      row.append(name, code);
      return row;
    };
    root.querySelector(".flow")!.classList.toggle("paired", transfer);
    el("nf").replaceChildren(...(transfer
      ? [endpoint("Nullifier 1", f.nf, "/marker/1"), endpoint("Nullifier 2", f.nf1, "/marker/2")]
      : [endpoint(payword ? "Channel nullifier" : "Order nullifier", f.nf, "/marker/1")]));
    write("compress", funded ? "2 proofs → 2 receipts" : num(f.proofBytes) + " B → 80 B");
    write("operation", title + " · " + tier(f.tier));
    const verifyPath = (cm: string, index: number, steps?: Capture["path"]) => {
      if (!steps || index >= f.pool.count) return false;
      try { return pathRoot(cm,index,steps) === f.pool.root; } catch { return false; }
    };
    const pathStatus = (found: boolean, provided: boolean) => {
      el("path").classList.toggle("bad", !found);
      write("path", found
        ? (transfer ? "Both 12-level paths match" : "12-level path matches") +
          " the Pool5 root at slot " + num(f.pool.slot)
        : provided ? "Output path mismatch" : "No output path available. Inclusion unchecked.");
    };
    if (transfer) {
      write("sold", "Private send");
      write("bought", "2 outputs");
      write("terms", "Recipient and amounts not in the public statement · Public withdrawal " +
        f.withdrawal + " base units · Relay fee " + f.relayerFee + " base units");
      write("exchange", "Proof stage closed");
      const included = f.outputs.every((cm,i) => verifyPath(cm, f.first+i, data.paths?.[i]));
      pathStatus(included, !!data.paths);
      el("cm").replaceChildren(...f.outputs.map((cm,i) => endpoint("Leaf " + (f.first+i), cm, "/output/" + i)));
      write("leaf", "Leaves " + f.first + " and " + (f.first + 1));
    } else if (payword) {
      const refund = f.mode === "refund";
      write("sold", "PayWord");
      write("bought", refund ? "Refund" : "Earned ticks");
      write("terms", "Channel expiry at slot " + f.expiry.toLocaleString("en-US") + " · Amount and tick count not in the public statement");
      write("exchange", "Proof stage closed");
      const found = leaf !== undefined && verifyPath(f.proceeds, leaf, path);
      pathStatus(found, !!path);
      write("leaf", found ? "Leaf " + leaf : refund ? "Refund" : "Proceeds");
      el("cm").replaceChildren(endpoint(refund ? "Refund" : "Payee", f.proceeds, "/output/0"));
      if (!refund && !/^0+$/.test(f.refund)) el("cm").append(endpoint("Payer refund", f.refund));
    } else {
      const buy = (v: bigint) => money(v, f.buyDecimals, f.buyMint);
      write("sold", money(f.sold, f.sellDecimals, f.sellMint));
      write("bought", buy(f.buy));
      write("terms", "Atomic swap · Minimum " + buy(f.minimum) + " · Surplus " + buy(f.buy - f.minimum));
      write("exchange", f.fundingRoot
        ? "Funding and fill stages closed · Vault deltas match"
        : "Proof stage closed · Vault deltas match");
      const found = leaf !== undefined && verifyPath(f.proceeds,leaf,path);
      pathStatus(found, !!path);
      write("leaf", found ? "Leaf " + leaf : "Proceeds");
      el("cm").replaceChildren(endpoint("Proceeds", f.proceeds, "/output/0"));
    }
    const paths = el("path-links");
    paths.replaceChildren();
    if (projected && !el("path").classList.contains("bad")) {
      if (transfer) paths.append(" · ", objectLink("/output/0/path", "Path 1"), " · ", objectLink("/output/1/path", "Path 2"));
      else paths.append(" · ", objectLink("/output/0/path", "Inspect path"));
    }
    const picker = el("proofs");
    picker.hidden = !funded;
    picker.replaceChildren();
    for (const [i, p] of proofs.entries()) {
      const btn = document.createElement("button");
      btn.textContent = (i + 1) + " · " + names[p.kind] + (p.proof ? " · " + num(p.proof.length) + " B" : "");
      btn.onclick = () => selectProof(p);
      picker.append(btn);
    }
    function selectProof(p: ProofEvidence) {
      stopWorker?.();
      const header = hexToBytes(p.receipt, 80);
      const length = new DataView(header.buffer).getUint32(76, true);
      for (const [i, btn] of Array.from(picker.children).entries()) {
        btn.setAttribute("aria-pressed", String(proofs[i] === p));
      }
      const prefix = "/" + p.kind;
      el("receipt-title").replaceChildren(objectLink(prefix + "/receipt", funded ? names[p.kind] + " receipt" : "Verifier receipt"));
      el("stage-title").replaceChildren(objectLink(prefix + "/stage", funded ? names[p.kind] + " staging" : "Proof staging"));
      el("statement-title").replaceChildren(objectLink(prefix + "/statement", "Public statement"));
      el("proof-object").hidden = el("key-object").hidden = !projected;
      if (projected) {
        el("proof-object").replaceChildren(objectLink(prefix + "/proof", "Inspect proof"));
        el("key-object").replaceChildren(objectLink(prefix + "/key", "Inspect key"));
      }
      el("bytes").replaceChildren();
      const parts: [number, number, string, string][] = [
        [0, 8, "Format", "PQVERF02 · verifier return data"],
        [8, 40, "Verification key", names[p.kind] + " key matches the Pool5 registry"],
        [40, 72, "Statement root", "Keccak-256 root of the indexed public inputs"],
        [72, 74, "Batch size", "1 statement"],
        [74, 75, "Proof profile", tier(header[74]) + " · Pool minimum " + tier(f.pool.tier)],
        [75, 76, "Reserved", "Reserved byte · zero"],
        [76, 80, "Proof length", num(length) + " bytes · little endian"],
      ];
      for (const [a, b, field, detail] of parts) {
        const btn = document.createElement("button");
        const label = document.createElement("span"), hex = document.createElement("code");
        label.textContent = field;
        const value = p.receipt.slice(2 * a, 2 * b);
        for (const word of value.match(/.{1,8}/g)!) {
          const group = document.createElement("span");
          group.textContent = word;
          hex.append(group);
        }
        btn.append(label, hex);
        btn.onclick = () => {
          for (const node of el("bytes").children) node.setAttribute("aria-pressed", String(node === btn));
          const range = b === a + 1 ? "Byte " + a : "Bytes " + a + "–" + (b - 1);
          el("meaning").replaceChildren(objectLink(prefix + "/receipt", range, a), " · " + detail);
        };
        el("bytes").append(btn);
        if (a === 40) btn.click();
      }
      publicInputs(p, f, objectLink);
      stopWorker = attachReplay(el, p, imported);
      const events = p.history ?? [];
      el("journey").hidden = events.at(-1)?.signature !== sig;
      for (const jump of jumps) jump.hidden = el(jump.dataset.section!).hidden;
      if (!el("journey").hidden) stage(el, events, p, t.meta.fee, t.meta.computeUnitsConsumed);
    }
    selectProof(main);
    const lamports = (v: bigint) => v.toLocaleString("en-US") + " lamports";
    const asSol = (v: bigint) => {
      const digits = v.toString().padStart(10, "0");
      return (digits.slice(0, -9) + "." + digits.slice(-9)).replace(/\.?0+$/, "") + " SOL";
    };
    // A funded swap closes both stages in one final transaction. Count it once.
    const bySignature = new Map([[sig, t.meta.fee]]);
    for (const p of proofs) p.archive?.rows.forEach((r,i) => bySignature.set(p.history![i]!.signature, r.fee));
    const fees = [...bySignature.values()].reduce((s, fee) => s + BigInt(fee), 0n);
    write("feeScope", archive ? "All " + num(bySignature.size) + " transactions" : "Final transaction only");
    const released = f.released + (swap ? f.fundingReleased : 0);
    write("released-scope", funded ? "Both proof stages" : "Proof staging account");
    for (const [id, value] of [["retained", BigInt(f.retained)], ["released", BigInt(released)],
      ["fees", fees]] as const) {
      write(id, asSol(value));
      el(id).title = lamports(value);
    }
    const unit = transfer ? "send" : payword ? "close" : "fill";
    write("capital-unit", "Retained per " + unit);
    const markers = [f.marker, ...(transfer ? [f.marker1] : swap ? f.fundingMarkers.map(m => m.marker) : [])];
    const labels = funded ? ["Order", "Funding 1", "Funding 2"] : transfer ? ["First marker", "Second marker"]
      : [payword ? "Channel marker" : "Spent-order marker"];
    ["marker", "marker2", "marker3"].forEach((id, i) => {
      el(id).hidden = !markers[i];
      if (!markers[i]) return;
      write(id, labels[i] + " ↗");
      (el(id) as HTMLAnchorElement).href =
        "https://explorer.solana.com/address/" + encodeURIComponent(markers[i]) + "?cluster=devnet";
    });
    write("marker-description", transfer
      ? "Both nullifier accounts retain their balances on Devnet. The proof stage is temporary."
      : funded ? "Two funding nullifiers and the spent order each retain a marker. Both proof stages closed."
      : payword ? "The channel nullifier remains on Devnet." : "The order’s nullifier account remains on Devnet after settlement.");
    write("forecast-title", "Settled " + unit + "s");
    write("projection", "Projection assumes " + (transfer ? "two new markers per send" : funded ? "three new markers per funded fill" : "one new marker per " + unit) +
      " at the observed funding level. Pool setup, shared verifier accounts and other instructions are excluded.");
    const fills = input("fills");
    const project = () => {
      const count = BigInt(fills.value);
      write("growth", count.toLocaleString("en-US") + " " + unit + (count === 1n ? "" : "s") +
        " · " + asSol(count * BigInt(f.retained)) + " retained");
    };
    fills.oninput = project;
    project();
    write("limits", (archive ? "The transaction signature and public statements check out. " : "") +
      (imported ? "The local verifier accepted every supplied proof. " : archive ? "Run each proof locally to verify it. " : "") +
      "Execution, resolved addresses, pool snapshots, stage history and finality rely on " +
      (imported ? "the supplied record." : "Devnet RPC.") + " Output ownership requires wallet data.");
    el("ids").replaceChildren();
    for (const [label, v] of Object.entries({
      Transaction: sig,
      "Proof staging account": f.stage,
      ...(main.key ? { "Key account": main.key } : {}),
      ...(funded && proofs[0]?.key ? { "Funding key account": proofs[0].key } : {}),
      ...(transfer ? { "First marker": f.marker, "Second marker": f.marker1 } : { "Nullifier marker": f.marker }),
      ...(swap ? { "Exchange program": f.exchange, "Sell mint": f.sellMint, "Buy mint": f.buyMint } : {}),
      ...(funded && Object.fromEntries(f.fundingMarkers.flatMap((m,i) =>
        [["Funding nullifier " + (i+1), m.nf], ["Funding marker " + (i+1), m.marker]]))),
      ...(payword ? {"Payer refund": f.refund, "Payee proceeds": f.payee} : {}),
      Program: PROGRAM,
      Verifier: f.pool.verifier,
      Pool5: f.pool.address,
      ...(swap && f.funding ? { "Funding stage": f.funding.stage,
        "Funding statement root": f.funding.receipt.slice(80,144), "Funding key": f.pool.fundingKey } : {}),
      "Pool minimum": tier(f.pool.tier),
      "Proof profile": tier(f.tier),
      [swap ? "Solver" : "Relayer"]: f.solver,
      [swap ? "Order root" : "Input root"]: f.inputRoot,
      Nullifier: f.nf,
      ...(transfer ? { "Second nullifier": f.nf1, "First output": f.outputs[0], "Second output": f.outputs[1] } : { "Proceeds commitment": f.proceeds }),
      "Snapshot root": f.pool.root,
      "Statement root": f.expected,
      "Verification key": f.pool.vk,
    })) {
      const dt = document.createElement("dt"),
        dd = document.createElement("dd");
      dt.textContent = label;
      if (v === sig || /^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(v)) {
        const a = document.createElement("a");
        a.href = v === sig ? explorerTransactionUrl(sig) :
          "https://explorer.solana.com/address/" + encodeURIComponent(v) + "?cluster=devnet";
        a.target = "_blank";
        a.rel = "noreferrer";
        a.textContent = v + " ↗";
        dd.append(a);
      } else if (v === f.pool.root) dd.append(objectLink("/pool", v));
      else if (v === f.expected) dd.append(objectLink("/" + main.kind + "/statement", v));
      else if (v === f.pool.vk) dd.append(objectLink("/" + main.kind + "/key", v));
      else dd.textContent = v;
      el("ids").append(dt, dd);
    }
    const download = el("download") as HTMLAnchorElement;
    if (blob) URL.revokeObjectURL(blob);
    download.removeAttribute("href");
    download.hidden = !archive;
    el("recover").hidden = !!archive || !data.active || !!window.transferPack;
    if (archive) {
      const file = new Blob([encodeEvidence(bundle)], { type: "application/json" });
      download.download = (funded ? "funded-swap" : swap ? "coreceipt" : main.kind) + "-" + sig.slice(0,9) + ".json";
      download.href = blob = URL.createObjectURL(file);
      const size = (file.size / 1e6).toFixed(2) + " MB";
      download.textContent = "Proof JSON · " + size + " ↓";
      download.title = "Signed transaction, all proofs, keys, statements, receipts, stage history and available paths";
      write("availability", "");
    } else {
      write("availability", "Receipt only. Reconstructing a proof may require hundreds of Devnet reads.");
      const btn = button("recover");
      let cancel: AbortController | undefined;
      btn.textContent = "Recover proof bytes";
      btn.onclick = async () => {
        if (cancel) {
          cancel.abort();
          write("availability", "Proof recovery stopped. The receipt is still available.");
          return;
        }
        const owner = current.signal;
        cancel = new AbortController();
        const signal = AbortSignal.any([owner, cancel.signal]);
        btn.textContent = "Cancel recovery";
        write("availability", "Reading the public proof stages…");
        try {
          const recovered = await recoverEvidence(bundle, (done,total) => {
            if (!signal.aborted) write("availability", "Reading public proof stages · " + done + " of " + total);
          }, signal);
          if (!signal.aborted) render(recovered);
        } catch (e) {
          if (!signal.aborted) write("availability", "Recovery unavailable · " + message(e));
        } finally {
          cancel = undefined;
          if (!owner.aborted) btn.textContent = "Recover proof bytes";
        }
      };
    }
  }

  function publicInputs(p: ProofEvidence, f: ReturnType<typeof readStatement>,
    link: (suffix: string, label: string, offset: number) => Node) {
    const select = el("word-index") as HTMLSelectElement;
    const jump = button("word-location");
    const fields = statementLayout(p.words);
    const digest = statement(p.words);
    write("words", p.words.length / 8 + " words");
    write("digest", digest);
    if (digest !== p.receipt.slice(80,144)) throw Error("Public statement differs from the receipt.");
    write("match", "Matches the verifier receipt");
    select.replaceChildren();
    for (const field of fields) {
      const start = field.start / 8, last = field.end / 8 - 1;
      select.add(new Option(field.label + " · " + start + (last === start ? "" : "–" + last), String(start)));
    }
    select.value = String(p.kind === "fill" ? 33 : p.kind === "payword" ? 21 : 16);
    function describe() {
      const field = fields[select.selectedIndex]!;
      const raw = p.words.subarray(field.start, field.end);
      write("word-meaning", fieldMeaning(field.label, raw, p, f) ?? field.detail);
      el("word-bytes").replaceChildren(link("/" + p.kind + "/statement", bytesToHex(raw), field.start));

      // A SLAB v2 header occupies 44 bytes. Its public inputs begin with a
      // two-byte word count followed by (u16 index, u64 value) pairs.
      const start = 46 + 10 * (field.start / 8), end = 46 + 10 * (field.end / 8);
      const row = p.archive?.rows.findIndex(r => r.end >= end) ?? -1;
      jump.hidden = true;
      if (!p.proof || row < 0 || (p.archive!.rows[row-1]?.end ?? 0) > start) return;
      jump.hidden = false;
      write("word-location", "See upload #" + (row+1) + " · bytes " + start + "–" + (end-1));
      jump.onclick = () => {
        input("cursor").value = String(row);
        input("cursor").dispatchEvent(new Event("input"));
        (el("buffer") as HTMLDetailsElement).open = true;
        input("offset").value = String(start);
        input("offset").dispatchEvent(new Event("change"));
        el("dump").focus();
        el("buffer").scrollIntoView({ block:"center" });
      };
    }
    select.onchange = describe;
    describe();
  }
  const buttons = ["transfer-example", "swap-example", "funded-example", "payword-example"];
  async function load(sig = TRANSFER, refresh = false, file?: File) {
    if (disposed) return;
    stopWorker?.();
    current.abort();
    current = new AbortController();
    const {signal} = current;
    const saved = !file && !refresh && archived(sig);
    input("sig").value = file ? "" : sig;
    more.value = saved && !examples.includes(sig) ? sig : "";
    buttons.forEach((id, i) => el(id).setAttribute("aria-pressed", String(saved && sig === examples[i])));
    el("notice").className = "";
    root.querySelector("article")!.hidden = true;
    write("notice", file ? "Checking file and replaying every proof…" :
      saved ? "Reading captured Devnet evidence…" : "Reading finalized Solana records…");
    try {
      if (file && file.size > evidenceLimit) throw Error("Evidence file exceeds 32 MiB.");
      const bundle = file ? await decodeEvidence(await file.text(), signal) : await loadEvidence(sig, refresh);
      if (signal.aborted) return;
      input("sig").value = bundle.signature;
      render(bundle, !!file);
      // Return from Image to this transaction without reloading on every
      // picker change. Never put an imported file's signature in the URL.
      if (!window.transferPack && location.hash.split("/")[0] === "#explorer") {
        const url = file || (bundle.signature === TRANSFER && location.hash === "#explorer")
          ? "#explorer" : "#explorer/" + bundle.signature;
        history.replaceState(history.state, "", url);
      }
      const source = file ? "Local file · " + (bundle.proofs.length === 1 ? "Proof accepted" : "Both proofs accepted") :
        saved ? "Captured Devnet records" : "Finalized Devnet RPC";
      const time = new Date(bundle.data.transaction.blockTime * 1000).toISOString().slice(0, 19).replace("T", " ");
      write("notice", source + " · " + time + " UTC");
      root.querySelector("article")!.hidden = false;
    } catch (e) {
      if (!signal.aborted) {
        el("notice").className = "bad";
        write("notice", (file ? "Import refused · " : "") + message(e));
      }
    }
  }
  buttons.forEach((id, i) => el(id).onclick = () => void load(examples[i]));
  const form = root.querySelector("form")!;
  if (window.transferPack) {
    form.hidden = true;
    el("rpc").hidden = true;
  }
  form.onsubmit = event => {
    event.preventDefault();
    void load(input("sig").value.trim());
  };
  const file = input("evidence-file");
  el("open-json").onclick = () => file.click();
  file.onchange = () => {
    const chosen = file.files?.[0];
    file.value = "";
    if (chosen) void load(undefined, false, chosen);
  };
  void prepareVerifier().catch(() => {});
  const ready = load(signature);
  return {
    ready,
    inspect: (next = TRANSFER) => load(next),
    dispose() {
      disposed = true;
      current.abort();
      stopWorker?.();
      if (blob) URL.revokeObjectURL(blob);
      root.replaceChildren();
      root.classList.remove("receipt-explorer");
    },
  };
}
