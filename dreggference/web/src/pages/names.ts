// Names: the lab directory as an object you can reach into. Claim a name, look one up
// privately, open what you hold. The lab service runs the registration and the PIR client
// on the visitor's behalf, so it sees the name; this page recomputes the 50-byte keys,
// re-checks a handle's public proof words and, where the lab returns the path, a miss's
// gap opening.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import type { JsonObject } from "../api";
import { badge, claims, facts, h, icon, isObject, key, labCall, num, plate, setBadge, short, str, turnLog, type LabReply } from "../bench";
import { base64ToBytes, bytesToHex, concatBytes, hexToBytes, textBytes, u64le } from "../encoding";
import { checkAction, checkGap } from "../lab-checks";

type Mode = "global_handle" | "scoped_public" | "scoped_secret" | "web_attested";
const MODES: Mode[] = ["global_handle", "scoped_public", "scoped_secret", "web_attested"];
const modeText: Record<Mode, { label: string; who: string; tag: string }> = {
  global_handle: { label: "Anyone", tag: "DRGNAME/KEY/v1",
    who: "Anyone who knows the name finds it. The claim proves in zero knowledge that the key hashes a valid name." },
  scoped_public: { label: "Under an owner", tag: "DRGNAME/SCOPED-PUBLIC-KEY/v1",
    who: "Found under its owner's root by anyone who knows that owner. The record is sealed to one reader's key." },
  scoped_secret: { label: "Secret holders", tag: "DRGNAME/SCOPED-SECRET-KEY/v1",
    who: "Found only with a 32-byte secret, so a list of likely names cannot find it." },
  web_attested: { label: "A web domain", tag: "DRGNAME/WEB-ATTESTED-KEY/v1",
    who: "A domain, claimed with an attestation that the domain serves the owner's root." },
};
const CAP_SLOTS = 32;
const STORE = "dregg-names";

/** A name claimed from this browser, with what its claim returned. */
type Held = {
  name: string; mode: Mode; slot: number; key: string; scope?: string | undefined; epoch: number; at: number;
  owner?: string | undefined; secret?: string | undefined; ownerRoot?: string | undefined; proof?: string | undefined; attestation?: string | undefined;
};
/** What the page knows about the directory, from its last answer. */
type Directory = {
  epoch?: number | undefined; count?: number | undefined; capacity?: number | undefined; root?: string | undefined; gapRoot?: string | undefined; recordRoot?: string | undefined;
  scope?: string | undefined; depth?: number | undefined; labOwner?: string | undefined; slots: Map<number, JsonObject>; read: "route" | "answers" | "none";
};
/** The object the card shows. */
type Opened = {
  name: string; mode: Mode; key?: string | undefined; held?: Held | undefined; record?: JsonObject | undefined;
  epoch?: number | undefined; root?: string | undefined; gap?: { lo: string; hi: string; slot: number } | undefined;
};

function loadHeld(): Held[] {
  try {
    const rows = JSON.parse(localStorage.getItem(STORE) ?? "[]");
    return Array.isArray(rows) ? rows.filter(r => isObject(r) && typeof r.name === "string" && MODES.includes(r.mode as Mode)) as Held[] : [];
  } catch { return []; }
}
function saveHeld(rows: Held[]) {
  try { localStorage.setItem(STORE, JSON.stringify(rows.slice(0, 40))); } catch { /* storage full or disabled */ }
}

// The four key derivations of dreggference_sdk::oblivious_naming, recomputed here.
function clamp(out: Uint8Array): Uint8Array {
  if (out.every(b => b === 0)) out[49] = 1;
  else if (out.every(b => b === 0xff)) out[49] = 0xfe;
  return out;
}
function deriveKey(mode: Mode, name: string, salt?: string, owner?: string): string | undefined {
  const ts = (...parts: Uint8Array[]) => turboshake256(concatBytes(...parts), { D: 0x1f, dkLen: 50 });
  const tag = textBytes(modeText[mode].tag), len = u64le(name.length), padded = new Uint8Array(64);
  if (mode !== "web_attested") padded.set(textBytes(name).subarray(0, 64));
  switch (mode) {
    case "global_handle": return bytesToHex(ts(tag, len, padded));
    case "web_attested": return bytesToHex(clamp(ts(tag, len, textBytes(name))));
    case "scoped_secret": return salt ? bytesToHex(clamp(ts(tag, hexToBytes(salt, 32), len, padded))) : undefined;
    case "scoped_public": return owner ? bytesToHex(clamp(ts(tag, hexToBytes(owner, 32), len, padded))) : undefined;
  }
}

/** The reason a refusal names, in the service's own terms. */
function refusal(r: LabReply): [string, string] {
  const error = str(r.data.error) ?? "";
  const inner = [...error.matchAll(/(\w+)\("([^"]+)"\)/g)].at(-1);
  if (r.status === 0) return ["the lab service did not answer", error];
  if (r.status === 429) return ["the lab service is busy", "It runs a few requests at a time. Try again in a moment."];
  if (r.status === 404) return ["this lab build has no such route", error];
  if (/holds \d+ registrations/.test(error)) return [`the lab directory is full (${CAP_SLOTS} names)`, "Start a fresh directory below the slots to continue."];
  if (/NameAlreadyRegistered/.test(error)) return ["already registered", "Its key falls in no gap of the directory, so a second claim has nowhere to go. " + error];
  if (/FeeNullifierAlreadySpent/.test(error)) return ["fee nullifier already spent", error];
  if (/requires a VerifiedWebAttestation/.test(error)) return ["no web attestation", "A domain is claimed only with an attestation, and the lab runs no TLS session. Sign with the lab notary to use its own committee."];
  if (inner) return [inner[2]!, `${error.split(":")[0]} · HTTP ${r.status}`];
  return [error || "HTTP " + r.status, ""];
}

const copyKey = (value: string, label = "copy") => {
  const k = key(label, "quiet", { title: "Copy the full value" });
  k.addEventListener("click", async () => {
    try { await navigator.clipboard.writeText(value); k.textContent = "copied"; }
    catch { k.textContent = "copy failed"; }
    setTimeout(() => { k.textContent = label; }, 1400);
  });
  return k;
};
const hexRow = (value: string | undefined, head = 8, tail = 6): Node =>
  value ? h("span", { class: "nm-hex" }, h("code", { title: value }, short(value, head, tail)), copyKey(value)) : document.createTextNode("—");
const bytes = (n: unknown) => num(n) === undefined ? "—" : (n as number).toLocaleString() + " B";
const ms = (n: unknown) => num(n) === undefined ? "" : (n as number) >= 1000 ? ((n as number) / 1000).toFixed(2) + " s" : Math.round(n as number) + " ms";

export function mountNames(root: HTMLElement, path: string): () => void {
  let alive = true;
  let held = loadHeld();
  const dir: Directory = { slots: new Map(), read: "none" };
  let opened: Opened | undefined;
  let lookups = 0;
  let inspected: number | undefined;
  let marks: { hit?: number | undefined; gap?: number | undefined; fresh?: number | undefined } = {};

  // Readouts.
  const pEpoch = plate("Epoch"), pCount = plate("Names held"), pRoot = plate("Directory root");
  const pLookup = plate("Last private lookup"), pYours = plate("Yours, in this browser");
  pLookup.set("—", "none yet", "wait");

  // The directory: slot 0 is the gap leaf every directory starts with, then one cell per
  // registration the lab accepts.
  const cells: HTMLButtonElement[] = [];
  const grid = h("div", { class: "nm-cells", role: "group", "aria-label": "Directory slots 1 to " + CAP_SLOTS });
  for (let i = 0; i <= CAP_SLOTS; i++) {
    const cell = h("button", { type: "button", class: i ? "nm-cell" : "nm-cell nm-floor", "data-slot": i, "aria-label": "Slot " + i },
      h("span", {}, String(i)), i ? null : h("small", {}, "the first gap, from the lowest key"));
    cell.addEventListener("click", () => {
      inspectSlot(i);
      const mine = held.find(n => currentHeld(n) && n.slot === i);
      if (mine) openHeld(mine);
    });
    cells.push(cell);
    if (i) grid.append(cell);
  }
  const slotLine = h("p", { class: "nm-slotline", "aria-live": "polite" });
  const dirMark = badge("local");
  const dirFacts = h("div", {});
  const resetKey = key("Start a fresh directory", "quiet");
  const dirPanel = h("section", { class: "bn-panel nm-dir", "aria-label": "Directory" },
    h("header", {}, h("h2", {}, icon("names"), "The directory"), dirMark),
    h("div", { class: "bn-body" },
      cells[0]!, grid,
      h("ul", { class: "nm-legend" },
        h("li", { "data-state": "yours" }, "yours"), h("li", { "data-state": "held" }, "someone's"),
        h("li", { "data-state": "empty" }, "empty"), h("li", { "data-state": "floor" }, "first gap")),
      slotLine, dirFacts),
    h("footer", {}, h("span", {}, "It holds keys and sealed records, never names."), resetKey));

  // Reach in: one name, two verbs.
  const nameInput = h("input", { class: "nm-name", placeholder: "a name, like alice-lab", spellcheck: "false", autocomplete: "off",
    autocapitalize: "off", "aria-label": "A name", maxlength: 253 });
  const claimKey = key("Claim", "primary");
  const lookKey = h("button", { type: "submit", class: "bn-key" }, "Look up");
  let mode: Mode = "global_handle";
  const modeButtons = MODES.map(m => {
    const b = h("button", { type: "button", role: "radio", "aria-checked": m === mode ? "true" : "false", "data-mode": m }, modeText[m].label);
    b.addEventListener("click", () => selectMode(m));
    return b;
  });
  const modeWho = h("p", { class: "nm-who" });
  const secretInput = h("input", { type: "password", placeholder: "64 hex characters · blank: the lab makes one when you claim",
    spellcheck: "false", autocomplete: "off", "aria-label": "Secret" });
  const ownerInput = h("input", { placeholder: "64 hex characters · blank: the lab's owner root", spellcheck: "false", autocomplete: "off", "aria-label": "Owner root" });
  const notary = h("input", { type: "checkbox", checked: true, "aria-label": "Sign with the lab notary" });
  const secretField = h("label", { class: "bn-field" }, h("span", {}, "Secret"), secretInput);
  const ownerField = h("label", { class: "bn-field" }, h("span", {}, "Owner root"), ownerInput);
  const notaryField = h("label", { class: "nm-check" }, notary,
    h("span", {}, "Sign with the lab notary: a 2-of-3 ML-DSA-87 committee of the lab's own over a fixed transcript. No TLS session runs."));
  const form = h("form", { class: "nm-ask" }, nameInput, claimKey, lookKey);
  const reach = h("section", { class: "bn-panel nm-reach", "aria-label": "Claim or look up a name" },
    h("header", {}, h("h2", {}, "Claim a name, or look one up"), badge("local")),
    h("div", { class: "bn-body" },
      form,
      h("div", { class: "nm-modes" }, h("span", { class: "bn-label" }, "Who can find it"),
        h("div", { class: "nm-seg", role: "radiogroup", "aria-label": "Who can find it" }, ...modeButtons)),
      modeWho, secretField, ownerField, notaryField));

  // What the last turn showed the directory.
  const learned = h("div", { class: "bn-body nm-learned-body" },
    h("p", { class: "bn-note" }, "Claim or look up a name. This panel then lists what the directory received and what it did not, with the numbers from the answer."));
  const learnedPanel = h("section", { class: "bn-panel nm-learned", "aria-label": "What the directory learned" },
    h("header", {}, h("h2", {}, "What the directory learned")), learned);

  const log = turnLog("No turns yet. Each claim and lookup is receipted here, refusals included.", 60);
  const logPanel = h("section", { class: "bn-panel nm-log", "aria-label": "Turns" },
    h("header", {}, h("h2", {}, "Turns"), h("span", { class: "bn-label" }, "newest first")), log.el);

  // The object card and the names this browser holds.
  const card = h("section", { class: "bn-panel nm-card", "aria-label": "Name" });
  const heldList = h("ol", { class: "nm-held" });
  const heldPanel = h("section", { class: "bn-panel nm-mine", "aria-label": "Your names" },
    h("header", {}, h("h2", {}, "Your names"), h("span", { class: "bn-label" }, "kept in this browser")), heldList);

  const strip = claims(
    [
      h("span", {}, "The circuit's bit-plane byte test accepts exactly ", h("code", {}, "[a-z0-9-]"), " on all 256 byte values (", h("code", {}, "swarByte_equiv_all256"), ")."),
      h("span", {}, "In the Lean model of the directory, a second registration of a registered key is refused and an overdue forced registration blocks the next epoch (", h("code", {}, "zero_reveal_name_syntax_and_gap_uniqueness_sound"), ")."),
      h("span", {}, "A gap opening that verifies against a root means the key is absent from it, or it exhibits a hash collision (", h("code", {}, "pir_lookup_gap_verifies_existence_and_nonexistence"), ")."),
      h("span", {}, "In an idealized masked-query model, the mirror's view of two different bucket queries is one distribution (", h("code", {}, "pir_query_zero_leak_pRHL"), "); for secret-holder names the published key and ciphertext do not depend on the name (", h("code", {}, "directory_zone_non_enumerable_pRHL"), ")."),
    ],
    [
      "Each 50-byte key, recomputed from the name with TurboSHAKE256 in this browser and compared with the key the lab used.",
      "A handle's claim: the proof's 33 public words against the reported key, owner, directory and fee nullifier, and the action digest recomputed from them.",
      "A miss, when the lab returns the path: the gap's bounds around the key and its Merkle path to the gap root.",
    ],
    [
      "The lab service runs the registration and the PIR client for you, so it sees names, secrets and queries in plain text. A client computing them itself would send only what the panel above lists.",
      "The directory root: every answer is relative to the root the lab reports, and nothing on this page authenticates that root.",
      "The zero-knowledge proof of a handle's claim and the web notary's signatures are checked by the lab service, not here.",
    ]);

  root.replaceChildren(h("div", { class: "bn nm" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "Names", badge("local")),
        h("p", {}, "A directory that stores keys, never names. Claim a name, look one up without saying which, then open it: its record, its owner, and what you can do with it.")),
      h("a", { class: "bn-key", "data-kind": "quiet", href: "#lab/ble" }, "Seal a message to a slot →")),
    h("div", { class: "bn-plates nm-plates" }, pEpoch.el, pCount.el, pRoot.el, pLookup.el, pYours.el),
    h("div", { class: "nm-bench" },
      h("div", { class: "nm-left" }, dirPanel, heldPanel),
      h("div", { class: "nm-mid" }, reach, learnedPanel, logPanel),
      h("div", { class: "nm-right" }, card)),
    strip));

  // ---------------------------------------------------------------------------------------------

  function selectMode(m: Mode) {
    mode = m;
    for (const b of modeButtons) b.setAttribute("aria-checked", b.dataset.mode === m ? "true" : "false");
    modeWho.textContent = modeText[m].who;
    secretField.hidden = m !== "scoped_secret";
    ownerField.hidden = m !== "scoped_public";
    notaryField.hidden = m !== "web_attested";
    nameInput.placeholder = m === "web_attested" ? "a domain, like example.org" : "a name, like alice-lab";
  }

  function currentHeld(h0: Held) { return dir.scope !== undefined && h0.scope === dir.scope; }

  function paintDirectory() {
    const count = dir.count;
    pEpoch.set(dir.epoch === undefined ? "—" : String(dir.epoch), "advances with every claim", dir.epoch === undefined ? "wait" : "ok");
    pCount.set(count === undefined ? "—" : `${count} / ${dir.capacity ?? CAP_SLOTS}`, dir.depth ? `of ${2 ** dir.depth} leaf positions` : "lab cap", count === undefined ? "wait" : "ok");
    pRoot.set(dir.root ? short(dir.root, 8, 4) : "—", dir.gapRoot ? "gap " + dir.gapRoot.slice(0, 8) + " · record " + (dir.recordRoot ?? "").slice(0, 8) : "", dir.root ? "ok" : "wait");
    const mine = held.filter(currentHeld);
    pYours.set(String(mine.length), held.length > mine.length ? `${held.length - mine.length} from an earlier directory` : "claimed here", "ok");
    const yours = new Map(mine.map(n => [n.slot, n]));
    cells.forEach((cell, i) => {
      const occupied = i > 0 && (dir.read === "route" ? dir.slots.has(i) : count !== undefined && i <= count);
      const state = i === 0 ? "floor" : yours.has(i) ? "yours" : occupied ? "held" : count === undefined ? "unknown" : "empty";
      cell.dataset.state = state;
      const name = yours.get(i)?.name;
      if (i) cell.firstElementChild!.textContent = name ? name.slice(0, 1) : String(i);
      cell.title = i === 0 ? "Slot 0: the gap every directory starts with" : name ? `Slot ${i}: ${name} (yours)` : `Slot ${i}: ${state}`;
      cell.toggleAttribute("data-hit", marks.hit === i);
      cell.toggleAttribute("data-gap", marks.gap === i);
      cell.setAttribute("aria-pressed", opened?.held?.slot === i && opened.held && currentHeld(opened.held) ? "true" : "false");
      if (marks.fresh === i) { cell.removeAttribute("data-new"); void cell.offsetWidth; cell.setAttribute("data-new", ""); }
    });
    marks.fresh = undefined;
    const rows: [string, Node | string, boolean?][] = [];
    if (dir.read === "none") rows.push(["Read", "not yet", true]);
    if (dir.depth) rows.push(["Shape", `depth ${dir.depth} · ${2 ** dir.depth} leaf positions · lab cap ${dir.capacity ?? CAP_SLOTS}`, true]);
    if (dir.scope) rows.push(["Scope", hexRow(dir.scope)]);
    dirFacts.replaceChildren(facts(rows));
    if (inspected !== undefined) inspectSlot(inspected);
    else if (dir.read === "none") slotLine.textContent = "Reading the directory…";
    else if (dir.count === undefined) slotLine.textContent = "This lab build has no directory read. The first claim or lookup returns the epoch, the count and the roots.";
    else slotLine.textContent = "Choose a slot to see what the directory holds there." + (dir.read === "answers" ? " The count and roots come from the last answer: this lab build has no directory read." : "");
  }

  function inspectSlot(i: number) {
    inspected = i;
    const mine = held.find(n => currentHeld(n) && n.slot === i);
    if (mine) {
      slotLine.replaceChildren(h("b", {}, `Slot ${i} `), "holds your ", h("code", {}, mine.name), `, as key `, h("code", {}, short(mine.key, 8, 6)), ". The directory has the key and a sealed record; the name is known only here.");
      return;
    }
    const entry = dir.slots.get(i);
    if (i === 0) slotLine.replaceChildren(h("b", {}, "Slot 0 "), "is the gap leaf every directory starts with, from the lowest key. A miss below the first key is proved by it.");
    else if (entry) slotLine.replaceChildren(h("b", {}, `Slot ${i} `), "holds key ", h("code", { title: str(entry.name_key_hex) ?? "" }, short(str(entry.name_key_hex) ?? "", 10, 6)),
      ` and a sealed record of ${bytes(entry.sealed_record_bytes)}, record ${String(entry.record_seq ?? 0)}, lease era ${String(entry.lease_era ?? "—")}. That is all the directory has; the name is not in it.`);
    else if (dir.count !== undefined && i <= dir.count) slotLine.replaceChildren(h("b", {}, `Slot ${i} `), "holds someone's 50-byte key and sealed record. The directory cannot say whose name it is.");
    else slotLine.replaceChildren(h("b", {}, `Slot ${i} `), "is empty. The next claim fills the lowest empty slot.");
  }

  function paintHeld() {
    heldList.replaceChildren(...held.map(n => {
      const current = currentHeld(n);
      const row = h("li", { "data-current": current ? "true" : dir.scope ? "false" : "unknown" },
        h("button", { type: "button" }, h("strong", {}, n.name), h("span", {}, modeText[n.mode].label + " · slot " + n.slot),
          h("small", {}, current ? "in this directory" : dir.scope ? "an earlier directory" : "claimed " + new Date(n.at).toLocaleDateString())));
      row.querySelector("button")!.addEventListener("click", () => openHeld(n));
      return row;
    }));
    if (!held.length) heldList.append(h("li", { class: "nm-none" }, "Names you claim from this browser are kept here, with their secrets."));
  }

  function absorb(d: JsonObject) {
    const n = (k: string) => num(d[k]);
    dir.epoch = n("epoch") ?? dir.epoch;
    dir.count = n("registered_count") ?? dir.count;
    dir.capacity = n("capacity") ?? dir.capacity;
    dir.depth = n("depth") ?? dir.depth;
    dir.root = str(d.directory_root_hex) ?? dir.root;
    dir.gapRoot = str(d.gap_root_hex) ?? dir.gapRoot;
    dir.recordRoot = str(d.record_root_hex) ?? dir.recordRoot;
    const scope = str(d.directory_scope_hex);
    if (scope && scope !== dir.scope) { dir.scope = scope; dir.slots.clear(); }
  }

  async function readDirectory() {
    const r = await labCall("/v1/lab/naming/directory", {}, 20_000);
    if (!alive) return;
    if (r.ok) {
      absorb(r.data);
      dir.read = "route";
      dir.labOwner = str(r.data.owner_auth_root_hex) ?? dir.labOwner;
      dir.slots.clear();
      for (const e of Array.isArray(r.data.slots) ? r.data.slots.filter(isObject) : []) {
        const slot = num(e.slot_idx);
        if (slot !== undefined) dir.slots.set(slot, e);
      }
      setBadge(dirMark, "local");
    } else if (r.status === 404) {
      if (dir.read === "none") dir.read = "answers";
    } else {
      setBadge(dirMark, "down");
      slotLine.textContent = "The lab service did not answer: " + (str(r.data.error) ?? "HTTP " + r.status);
    }
    paintDirectory();
    paintHeld();
  }

  // ---------------------------------------------------------------------------------------------

  function body(verb: "claim" | "lookup"): JsonObject | string {
    const name = nameInput.value.trim();
    if (!name) return "Write a name first.";
    const b: JsonObject = { mode, name };
    const secret = secretInput.value.trim(), owner = ownerInput.value.trim();
    if (mode === "scoped_secret") {
      const fromHeld = held.find(n => n.mode === mode && n.name === name && currentHeld(n))?.secret;
      if (secret) b.scope_secret_hex = secret;
      else if (verb === "lookup" && fromHeld) b.scope_secret_hex = fromHeld;
      else if (verb === "lookup") return "A secret-holders name is found only with its secret, and none is entered or held here for this name.";
    }
    if (mode === "scoped_public" && owner) b.owner_root_hex = owner;
    if (verb === "claim" && mode === "web_attested") b.lab_notary = notary.checked;
    if (verb === "claim" && mode === "global_handle") b.include_artifacts = true;
    return b;
  }

  let running = false;
  async function act(verb: "claim" | "lookup") {
    if (running) return;
    const req = body(verb);
    if (typeof req === "string") {
      log.add({ kind: "refused", title: req, tag: "this page", detail: ["Nothing was sent."] });
      return;
    }
    running = true;
    const active = verb === "claim" ? claimKey : lookKey;
    active.setAttribute("aria-busy", "true");
    claimKey.disabled = lookKey.disabled = true;
    try {
      const r = await labCall(verb === "claim" ? "/v1/lab/naming/register" : "/v1/lab/naming/pir-query", req, 120_000);
      if (!alive) return;
      if (verb === "claim") onClaim(req, r); else onLookup(req, r);
      paintDirectory();
      paintHeld();
      if (verb === "claim" && r.ok && dir.read !== "answers") await readDirectory();
    } finally {
      running = false;
      active.removeAttribute("aria-busy");
      claimKey.disabled = lookKey.disabled = false;
    }
  }

  function refuse(verb: string, req: JsonObject, r: LabReply) {
    const [title, detail] = refusal(r);
    log.add({ kind: "refused", title: `${verb} ${String(req.name)} · ${title}`, tag: ms(r.ms), detail: detail ? [detail] : [] });
    if (r.status === 409 && /registrations/.test(str(r.data.error) ?? "")) resetKey.dataset.kind = "primary";
    if (r.data.registered_count !== undefined) absorb(r.data);
  }

  function onClaim(req: JsonObject, r: LabReply) {
    if (!r.ok) { refuse("Claim", req, r); return; }
    const d = r.data;
    absorb(d);
    const m = MODES.includes(d.mode as Mode) ? d.mode as Mode : req.mode as Mode, name = str(d.name) ?? String(req.name), slot = num(d.slot_idx) ?? 0, key0 = str(d.name_key_hex) ?? "";
    const secret = str(d.scope_secret_hex);
    if (m === "scoped_secret" && secret && !secretInput.value.trim()) secretInput.value = secret;
    const att = isObject(d.attestation) ? d.attestation : undefined;
    const entry: Held = {
      name, mode: m, slot, key: key0, scope: str(d.directory_scope_hex), epoch: num(d.epoch) ?? 0, at: Date.now(),
      owner: str(d.owner_auth_root_hex), secret, ownerRoot: str(d.owner_root_hex),
      proof: num(d.proof_bytes) ? `${str(d.proof_backend) ?? "proof"} · ${bytes(d.proof_bytes)}` : undefined,
      attestation: att ? `${str(att.committee) ?? "committee"} · seats ${Array.isArray(att.endorsing_seats) ? att.endorsing_seats.join(", ") : "—"} · ${bytes(att.signature_bytes)} of signatures` : undefined,
    };
    held = [entry, ...held.filter(n => !(n.name === name && n.mode === m && n.scope === entry.scope))];
    saveHeld(held);
    marks = { fresh: slot };
    resetKey.dataset.kind = "quiet";

    const local = deriveKey(m, name, secret ?? (req.scope_secret_hex as string | undefined), str(d.owner_root_hex));
    const checks: [boolean | undefined, string][] = [[local === undefined ? undefined : local === key0,
      local === undefined ? "Key not recomputed: an input it needs is not known here." : local === key0 ? "Key recomputed here from the name: the same 50 bytes." : "Key recomputed here differs from the lab's: " + short(local, 10, 6)]];
    if (m === "global_handle" && !str(d.public_io_le_b64)) {
      checks.push([undefined, "The proof's public words not re-checked here: this lab build returns the proof's size, not its bytes. The lab verified the proof before inserting the key."]);
    } else if (m === "global_handle") {
      try {
        const c = checkAction(base64ToBytes(str(d.public_io_le_b64)!), d);
        checks.push([c.matches, c.matches ? "The proof's 33 public words name this key, owner, directory and fee nullifier; the action digest recomputes."
          : `The proof's public words differ from the report (key ${c.keyMatches ? "ok" : "differs"}, owner ${c.ownerMatches ? "ok" : "differs"}, terms ${c.termsMatch ? "ok" : "differ"}, digest ${c.digestMatches ? "ok" : "differs"}).`]);
      } catch (error) { checks.push([false, "The public words could not be read: " + (error instanceof Error ? error.message : String(error))]); }
    }
    const what = m === "global_handle" ? `zero-knowledge proof ${bytes(d.proof_bytes)} · proved ${ms(d.prove_ms)} · verified ${ms(d.verify_ms)}`
      : m === "web_attested" ? `lab notary quorum verified in ${ms(att?.verify_ms)}` : "authenticated insertion, no proof in this mode";
    log.add({ kind: "ok", title: `Claimed ${name} · slot ${slot}`, tag: ms(r.ms),
      detail: [modeText[m].label + " · key ", h("code", {}, short(key0, 8, 6)), ` · epoch ${String(d.epoch)} · ${what}`] });

    const saw: Node[] = [h("li", {}, "The 50-byte key ", h("code", {}, short(key0, 8, 6)), ", which becomes the lower end of a new gap at slot " + slot + ".")];
    saw.push(h("li", {}, m === "scoped_public"
      ? `A record sealed to one reader's ML-KEM-1024 key (a ${bytes(d.reader_kem_ct_bytes)} encapsulation beside it), padded to 2,048 bytes before sealing.`
      : "A sealed record, padded to 2,048 bytes before sealing, so every record has the same width."));
    if (m === "global_handle") saw.push(h("li", {}, `A ${bytes(d.proof_bytes)} zero-knowledge proof that the key hashes a valid name and that the claimant holds the owner's spending secret, and a fee nullifier that cannot be spent twice.`));
    else if (m === "web_attested") saw.push(h("li", {}, "The domain itself: the attestation's transcript names it. Plus the committee's signatures (" + (att ? bytes(att.signature_bytes) : "—") + ")."));
    else saw.push(h("li", {}, "A fee nullifier, so the same fee cannot claim twice. Scoped names are first come: no proof is asked."));
    const hidden: Node[] = [];
    if (m !== "web_attested") hidden.push(h("li", {}, "The name. ", m === "global_handle"
      ? "But a handle's key is a hash of the name alone: anyone who guesses “" + name + "” can hash it and find this slot."
      : m === "scoped_secret" ? "Its key mixes in your 32-byte secret, so no list of likely names reaches it."
      : "A guess of both the owner's root and the name does reach its key."));
    hidden.push(h("li", {}, m === "scoped_secret" ? "The record: it is sealed under a key derived from the secret and the name."
      : m === "scoped_public" ? "The record: only the reader's key opens it." : "The record: it is sealed under a key derived from the name."));
    showLearned("Claim", saw, hidden, checks, name);
    open({ name, mode: m, key: key0, held: entry, epoch: num(d.epoch), root: str(d.directory_root_hex) });
  }

  function onLookup(req: JsonObject, r: LabReply) {
    const name = String(req.name), m = req.mode as Mode;
    if (!r.ok) { refuse("Look up", req, r); return; }
    const d = r.data;
    absorb(d);
    lookups++;
    const key0 = str(d.name_key_hex) ?? "";
    const owner = str(req.owner_root_hex) ?? dir.labOwner ?? held.find(n => n.mode === "scoped_public" && currentHeld(n))?.ownerRoot;
    const local = deriveKey(m, name, str(req.scope_secret_hex), owner);
    const checks: [boolean | undefined, string][] = [[local === undefined ? undefined : local === key0,
      local === undefined ? "Key not recomputed here: the lab's owner root has not been seen on this page yet." : local === key0 ? "Key recomputed here from the name: the same 50 bytes the lab looked for." : "Key recomputed here differs from the lab's."]];
    const gapRows = num(d.gap_table_rows), recRows = num(d.record_table_rows);
    pLookup.set(ms(d.pir_ms) || "—", `${gapRows ?? "—"} gap rows · ${recRows ?? "—"} record rows`);
    const result = str(d.result);
    const record = isObject(d.record) ? d.record : undefined;
    const heldOne = held.find(n => n.name === name && n.mode === m && currentHeld(n));
    if (result === "hit" && record) {
      const slot = num(record.slot_idx) ?? 0;
      marks = { hit: slot };
      log.add({ kind: "ok", title: `Found ${name} · slot ${slot}`, tag: ms(r.ms),
        detail: [`${modeText[m].label} · two private queries answered in ${ms(d.pir_ms)} · ${String(d.sk_reads ?? "—")} answers decrypted · the record's Merkle path checked by the client`
          + (d.compile_cached === false ? ` · the mirror rebuilt its tables for the new root in ${ms(d.compile_ms)}` : "")] });
      open({ name, mode: m, key: key0, record, held: heldOne, epoch: num(d.epoch), root: str(d.directory_root_hex) });
    } else if (result === "gap_miss") {
      const lo = str(d.gap_lo_hex) ?? "", hi = str(d.gap_hi_hex) ?? "", slot = num(d.gap_slot_idx) ?? 0;
      marks = { gap: slot };
      const path = Array.isArray(d.gap_merkle_path_hex) ? d.gap_merkle_path_hex.filter((s): s is string => typeof s === "string") : [];
      if (path.length && num(d.depth) !== undefined && num(d.next_free_idx) !== undefined && str(d.gap_root_hex)) {
        try {
          const g = checkGap(d, hexToBytes(path.join("")));
          if ("reason" in g) checks.push([false, g.reason]);
          else checks.push([g.matches, g.matches ? `The gap opening, checked here: the key lies strictly between its bounds, and ${g.depth} Merkle steps reach the gap root.`
            : `The gap opening does not check here (key inside the gap: ${g.inside ? "yes" : "no"}; root ${g.rootMatches ? "matches" : "differs"}).`]);
        } catch (error) { checks.push([false, "The gap opening could not be read: " + (error instanceof Error ? error.message : String(error))]); }
      } else {
        checks.push([undefined, `Gap opening not re-checked here: this lab build does not return its path. The lab reports ${d.non_existence_verified === true ? "it verified" : "it did not verify"} the opening.`]);
      }
      log.add({ kind: "ok", title: `Looked up ${name} · not registered`, tag: ms(r.ms),
        detail: ["The answer proves the gap between ", h("code", {}, short(lo, 6, 4)), " and ", h("code", {}, short(hi, 6, 4)), ` (slot ${slot}), and the key falls inside it.`] });
      open({ name, mode: m, key: key0, epoch: num(d.epoch), root: str(d.directory_root_hex), gap: { lo, hi, slot } });
    } else {
      log.add({ kind: "refused", title: `Look up ${name} · ${result ?? "no result"}`, tag: ms(r.ms), detail: [str(d.non_existence_error) ?? ""] });
    }
    const saw: Node[] = [
      h("li", {}, `Two encrypted queries of the same shape: one over all ${gapRows ?? "—"} rows of the gap table, one over all ${recRows ?? "—"} rows of the record table.`),
      h("li", {}, `That a lookup happened at epoch ${String(d.epoch ?? "—")}.`),
    ];
    const hidden: Node[] = [
      h("li", {}, "Which name, or which of the " + (gapRows ?? "—") + " key buckets the client asked for."),
      h("li", {}, "Which slot: the second query goes out on a miss too, to slot 0, so a hit and a miss look the same."),
      h("li", {}, `Whether it was found. The client decrypted ${String(d.sk_reads ?? "—")} answers either way.`),
    ];
    showLearned("Lookup", saw, hidden, checks, name);
  }

  function showLearned(verb: string, saw: Node[], hidden: Node[], checks: [boolean | undefined, string][], name: string) {
    learned.replaceChildren(
      h("div", { class: "nm-two" },
        h("div", {}, h("h3", {}, "It received"), h("ul", {}, ...saw)),
        h("div", {}, h("h3", {}, "It did not see"), h("ul", {}, ...hidden))),
      h("div", { class: "nm-checks" }, h("h3", {}, "Checked in this browser"),
        h("ul", {}, ...checks.map(([ok, text]) => h("li", { "data-ok": ok === undefined ? "na" : String(ok) }, text)))),
      h("p", { class: "nm-caveat" }, `${verb} of “${name}” ran on the lab service, which computed it for you and so also saw the name. A client that computes the key and the queries itself sends only the left column.`));
  }

  // ---------------------------------------------------------------------------------------------

  function openHeld(n: Held) {
    open({ name: n.name, mode: n.mode, key: n.key, held: n, epoch: n.epoch });
    paintDirectory();
  }

  function open(o: Opened) {
    opened = o;
    const n = o.held, rec = o.record;
    const principal = o.mode === "global_handle"
      ? "none: a handle's record holds the guardian policy root, and its proof of the spending secret authorizes it"
      : o.mode === "web_attested" ? "none: a domain is authorized by its attestation"
      : "not served by this lab build: its records carry the lab's guardian root where a scoped record pins its controller's key";
    const rows: [string, Node | string, boolean?][] = [["Who finds it", modeText[o.mode].who, true]];
    if (o.gap) rows.push(["Status", `not registered at epoch ${o.epoch ?? "—"}`, true],
      ["Proved by", h("span", {}, "the gap at slot " + o.gap.slot + ": ", h("code", {}, short(o.gap.lo, 6, 4)), " < key < ", h("code", {}, short(o.gap.hi, 6, 4))), true]);
    else rows.push(["Slot", String(num(rec?.slot_idx) ?? n?.slot ?? "—")]);
    rows.push(["Key", hexRow(o.key)]);
    if (!o.gap) {
      rows.push(["Owner", hexRow(str(rec?.owner_auth_root_hex) ?? n?.owner)]);
      rows.push(["Principal", principal, true]);
    }
    if (rec) {
      rows.push(["Record", `sealed · ML-KEM-1024 key ${bytes(rec.ek_mlkem1024_bytes)} · reply envelope ${bytes(rec.onion_surb_bytes)} (${str(rec.onion_surb_mode) ?? "—"})`, true]);
      rows.push(["Encryption key", hexRow(str(rec.ek_mlkem1024_sha256_hex))]);
      rows.push(["Directory id", hexRow(str(rec.dir_id_hex))]);
      rows.push(["Sequence", `record ${String(rec.record_seq ?? 0)} · lease era ${String(rec.lease_era ?? "—")}`, true]);
    }
    if (n?.ownerRoot && o.mode === "scoped_public") rows.push(["Under owner", hexRow(n.ownerRoot)]);
    if (n?.secret) rows.push(["Secret", h("span", { class: "nm-hex" }, "held in this browser", copyKey(n.secret))]);
    if (n?.proof) rows.push(["Claim proof", n.proof, true]);
    if (n?.attestation) rows.push(["Attestation", n.attestation, true]);
    rows.push([rec || o.gap ? "Resolved at" : "Claimed at", h("span", {}, `epoch ${o.epoch ?? "—"}`, o.root ? h("code", { title: o.root }, " · " + short(o.root, 6, 4)) : "")]);

    const verbs = h("div", { class: "nm-verbs" });
    if (o.gap) {
      const claim = key("Claim " + o.name, "primary");
      claim.addEventListener("click", () => { nameInput.value = o.name; selectMode(o.mode); void act("claim"); });
      verbs.append(claim);
    } else {
      const pay = key("Pay this name", "primary", { disabled: true, "aria-describedby": "nm-pay-why" });
      const grant = h("a", { class: "bn-key", href: "#grants/to/" + encodeURIComponent(o.name) }, "Grant to this name →");
      verbs.append(pay, grant, h("p", { id: "nm-pay-why", class: "nm-why" },
        "Pay needs a Pool5 receive descriptor (1,728 B). A name record carries no receive precommitment, and this lab build returns only a digest of its encryption key."));
    }
    const again = key("Look up again");
    again.addEventListener("click", () => {
      nameInput.value = o.name;
      selectMode(o.mode);
      if (o.mode === "scoped_secret" && n?.secret && !secretInput.value.trim()) secretInput.value = n.secret;
      void act("lookup");
    });
    verbs.prepend(again);

    card.replaceChildren(
      h("header", {},
        h("div", { class: "nm-title" }, h("h2", {}, o.name), h("span", { class: "nm-chip", "data-mode": o.mode }, modeText[o.mode].label)),
        badge("local")),
      h("div", { class: "bn-body" }, facts(rows), verbs),
      h("footer", {}, h("span", {}, n ? (currentHeld(n) ? "Claimed from this browser" : "Claimed from this browser, in an earlier directory")
        : o.gap ? "Nobody holds it" : "Looked up; not claimed here"), h("span", {}, rec ? "read by private lookup" : "")));
  }

  function emptyCard() {
    card.replaceChildren(
      h("header", {}, h("h2", {}, "A name, opened"), badge("local")),
      h("div", { class: "bn-body nm-empty" },
        h("p", {}, "Claim a name or look one up, and it opens here as an object: its slot, its key, its owner, the principal it resolves to, and what you can do with it."),
        h("ul", { class: "nm-steps" },
          h("li", {}, h("b", {}, "1"), h("span", {}, "Write a name and press Claim.")),
          h("li", {}, h("b", {}, "2"), h("span", {}, "Look it up, then one nobody has claimed.")),
          h("li", {}, h("b", {}, "3"), h("span", {}, "Pay it, or grant it a capability.")))));
  }

  // ---------------------------------------------------------------------------------------------

  form.addEventListener("submit", e => { e.preventDefault(); void act("lookup"); });
  claimKey.addEventListener("click", () => void act("claim"));
  resetKey.addEventListener("click", async () => {
    if (running) return;
    if (!confirm("Start a fresh lab directory? Everyone using this lab service shares it; every name in it goes.")) return;
    running = true;
    resetKey.setAttribute("aria-busy", "true");
    try {
      const r = await labCall("/v1/lab/naming/register", { reset: true }, 60_000);
      if (!alive) return;
      if (r.ok) {
        dir.slots.clear();
        absorb(r.data);
        dir.labOwner = str(r.data.owner_auth_root_hex) ?? dir.labOwner;
        marks = {};
        log.add({ kind: "note", title: "Started a fresh directory", tag: ms(r.ms), detail: [`epoch ${String(r.data.epoch)} · new scope `, h("code", {}, short(str(r.data.directory_scope_hex) ?? "", 8, 6))] });
        resetKey.dataset.kind = "quiet";
      } else {
        const [title, detail] = refusal(r);
        log.add({ kind: "refused", title: "Reset · " + title, tag: ms(r.ms), detail: detail ? [detail] : [] });
      }
      paintDirectory();
      paintHeld();
      if (opened) open(opened);
    } finally { running = false; resetKey.removeAttribute("aria-busy"); }
  });

  selectMode("global_handle");
  emptyCard();
  paintDirectory();
  paintHeld();

  // `names/<name>` opens that name: a held one in its own mode, otherwise the selected mode.
  const asked = path.startsWith("names/") ? decodeURIComponent(path.slice(6)).trim() : "";
  void readDirectory().then(() => {
    if (!alive || !asked) return;
    nameInput.value = asked;
    const mine = held.find(n => n.name === asked && currentHeld(n)) ?? held.find(n => n.name === asked);
    if (mine) selectMode(mine.mode);
    else if (asked.includes(".")) selectMode("web_attested");
    void act("lookup");
  });

  return () => { alive = false; root.replaceChildren(); };
}
