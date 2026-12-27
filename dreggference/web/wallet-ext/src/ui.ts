// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet's questions, drawn the same in an extension window and in a page that embeds the wallet. Everything shown is set as
// text: no string from a page or from storage is ever markup.
import type { Review } from "./core.ts";
import type { Kind, Method } from "./gate.ts";
import { askPasskey, findPasskey, makePasskey, support, type CheckedPasskey } from "./passkey.ts";
import { MIN_PASSPHRASE, type Sealed, backupOf } from "./vault.ts";
import type { Choice, Disclosable } from "./wallet.ts";
import { hex } from "./wire.ts";

type Child = Node | string;
export function el(tag: string, cls = "", ...children: Child[]): HTMLElement {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  e.append(...children);
  return e;
}
/** A button a script cannot press: only the user's own click counts. */
export function button(text: string, cls: string, run: () => unknown): HTMLButtonElement {
  const b = el("button", cls, text) as HTMLButtonElement;
  b.type = "button";
  b.addEventListener("click", e => { if (e.isTrusted) void run(); });
  return b;
}
export function field(label: string, type: string, name: string): [HTMLElement, HTMLInputElement] {
  const i = document.createElement("input");
  i.type = type; i.name = name; i.autocomplete = "off"; i.spellcheck = false;
  return [el("label", "field", label, i), i];
}
const said = (e: unknown) => e instanceof Error ? e.message : String(e);
const capital = (s: string) => s.charAt(0).toUpperCase() + s.slice(1);

/** How a window talks to the wallet behind it. */
export type Line = { binary?: boolean; attempt(x: unknown): Promise<unknown>; decide(answer: unknown): Promise<void> };

const effects = (r: Review) => r.effects.length === 0 ? "" : el("dl", "effects", ...r.effects.flatMap(e => [el("dt", e.level, e.label), el("dd", e.level, e.text)]));
const site = (origin: string) => el("p", "site", origin);

const MAY: Record<Method, string> = {
  connect: "see your public keys and the pinned network", signMessage: "ask you to sign texts", signTransaction: "ask you to sign Solana transactions",
  signPqLeg: "ask you to approve updates of Solana² accounts", requestDisclosure: "ask you to show something about your shielded notes",
  receive: "ask for payment addresses of this wallet", spendNotes: "ask you to spend shielded notes", viewNotes: "see which shielded notes are yours, and their amounts",
  credentials: "have the wallet keep credentials, and ask you to show something of one",
};

function intent(root: HTMLElement, d: { origin: string; review: Review; network: string | null; proves?: boolean; presents?: boolean }, line: Line) {
  const { review } = d;
  if (review.refused !== null && d.presents) {
    root.replaceChildren(el("h1", "refused", "Your credential does not show this"), site(d.origin), el("p", "danger", capital(review.refused) + "."),
      el("p", "quiet", "Nothing was proved, and the site is told only that nothing is shown."), el("div", "row", button("Close", "primary", () => line.decide(null))));
    return;
  }
  if (review.refused !== null) {
    root.replaceChildren(el("h1", "refused", "This request cannot be signed"), site(d.origin),
      el("p", "danger", "The wallet signs only what it can read, and it cannot read this: " + review.refused + "."), effects(review),
      el("div", "row answer", button("Close", "primary", () => line.decide(null))));
    return;
  }
  root.replaceChildren(el("h1", "", review.title), site(d.origin), el("p", "quiet", d.network === null ? "No Solana² network is pinned." : "Pinned network: " + d.network),
    effects(review), el("p", "quiet", "Digest of what you approve"), el("code", "digest", review.shown),
    el("div", "row answer", button("Decline", "", () => line.decide(null)), button("Approve", "primary", () => {
      if (d.proves) root.replaceChildren(el("h1", "", "Proving on this device"), site(d.origin), el("p", "", "Your keys and your credentials stay in the wallet. This closes when the proof is made."), document.createElement("progress"));
      return line.decide(review.shown);
    })));
}

function permission(root: HTMLElement, d: { origin: string; method: Method }, line: Line) {
  root.replaceChildren(el("h1", "", d.method === "connect" ? "Connect" : "Allow a site to ask"), site(d.origin),
    el("p", "", "This site wants to " + MAY[d.method] + "."), el("p", "quiet", "For 30 days, this alone. Every signature is still asked for."),
    el("div", "row", button("Decline", "", () => line.decide(false)), button("Allow", "primary", () => line.decide(true))));
}

export async function prfOf(passkey: Sealed["passkey"] | null | undefined, binary = false): Promise<{ prf?: string | Uint8Array; auth?: string | Uint8Array }> {
  if (!passkey) return {};
  const p = await askPasskey(passkey);
  if (binary) return { prf: p.prf, auth: p.auth };
  try { return { prf: hex(p.prf), auth: hex(p.auth) }; } finally { p.prf.fill(0); }
}

function unlock(root: HTMLElement, d: { origin?: string; passkey?: Sealed["passkey"] | null; alone?: boolean; stored?: boolean }, line: Line) {
  if (d.alone) {
    const problem = el("p", "danger");
    problem.setAttribute("role", "alert");
    root.replaceChildren(el("h1", "", "Open the wallet"), ...(d.origin ? [site(d.origin)] : []), el("p", "", d.stored ? "This browser stores the wallet, and Cipherclerk asks for your passkey before it opens it." : "Your passkey makes its keys again. They leave memory when the wallet locks."), problem,
      el("div", "row", button("Not now", "", () => line.decide(null)), button("Use your passkey", "primary", async () => {
        problem.textContent = "";
        try { await line.attempt({ ...await prfOf(d.passkey, line.binary) }); await line.decide(true); } catch (e) { problem.textContent = said(e); }
      })));
    return;
  }
  const [label, passphrase] = field("Passphrase", "password", "passphrase"), problem = el("p", "danger");
  const go = async () => {
    problem.textContent = "";
    try { await line.attempt({ passphrase: passphrase.value, ...await prfOf(d.passkey, line.binary) }); await line.decide(true); }
    catch (e) { problem.textContent = said(e); passphrase.select(); }
  };
  passphrase.addEventListener("keydown", e => { if (e.isTrusted && e.key === "Enter") void go(); });
  root.replaceChildren(el("h1", "", "Unlock the wallet"), ...(d.origin ? [site(d.origin)] : []), ...(d.passkey ? [el("p", "quiet", "This vault also asks for its passkey.")] : []),
    label, problem, el("div", "row", button("Not now", "", () => line.decide(null)), button("Unlock", "primary", go)));
  passphrase.focus();
}

function network(root: HTMLElement, d: { diff: { field: string; from: string | null; to: string }[]; anchor: Record<string, unknown> }, line: Line) {
  const committee = el("p", "quiet", `Who signs its batches, in epoch ${d.anchor.epoch}: ${d.anchor.quorum} of ${d.anchor.committeeSize} members, or where they vote by stake, those with more than two thirds of it`);
  // The first one changes nothing: what it is comes before the bytes that the wallet will hold it to.
  if (d.diff.every(x => x.from === null)) {
    const plain = ["name", "sequencer", "rpc", "vault", "programs", "sealers"], called: Record<string, string> = { name: "Network", sequencer: "Its node", rpc: "Solana, by", vault: "Vault on Solana", programs: "Programs it runs", sealers: "Who opens sealed orders" };
    const row = (x: { field: string; to: string }) => [el("dt", "info", called[x.field] ?? x.field), el("dd", "info", x.to)];
    return root.replaceChildren(el("h1", "", "Pin this network"),
      el("p", "", "The wallet will work this network, and no other until you say so. It checks what the network's node tells it against what is pinned here."),
      el("dl", "effects", ...plain.flatMap(f => d.diff.filter(x => x.field === f).flatMap(row))), committee,
      el("details", "", el("summary", "", "Everything that is pinned"), ...d.diff.filter(x => !plain.includes(x.field)).map(x => el("div", "change", el("strong", "", x.field), el("code", "to", x.to)))),
      el("div", "row answer", button("Not now", "", () => line.decide(false)), button("Pin it", "primary", () => line.decide(true))));
  }
  root.replaceChildren(el("h1", "", "Change the pinned network"),
    el("p", "danger", "The wallet will read bridge transactions and check batches against what is below. Change it only for a deployment you know. Every site's permissions end."),
    ...d.diff.map(x => el("div", "change", el("strong", "", x.field), el("code", "from", x.from ?? "not set"), el("code", "to", x.to))),
    committee,
    el("div", "row answer", button("Keep the old one", "", () => line.decide(false)), button("Pin the new one", "primary", () => line.decide(true))));
}

function disclosure(root: HTMLElement, d: { origin: string; notes: Disclosable[] }, line: Line) {
  let shown: string | undefined;
  const levels = new Map<string, string>(), preview = el("div", "preview");
  const choices = (): Choice[] => d.notes.flatMap(n => {
    const level = levels.get(n.commitment)!;
    return level === "hide" ? [] : [{ commitment: n.commitment, opening: level === "open" }];
  });
  const show = button("Show this", "primary", () => { 
    if (shown === undefined) return;
    void line.decide({ choices: choices(), shown });
    if (choices().some(c => !c.opening)) root.replaceChildren(el("h1", "", "Proving on this device"), site(d.origin), el("p", "", "Which note it is stays in the wallet. This closes when the proof is made."), document.createElement("progress"));
  });
  let asked = 0;
  const read = async () => {
    const n = ++asked, chosen = choices();
    shown = undefined; show.disabled = true;
    if (!chosen.length) { preview.replaceChildren(el("p", "quiet", "Nothing is shown.")); return; }
    try {
      const r = await line.attempt(chosen) as Review;
      if (n !== asked) return;
      shown = r.shown; show.disabled = false;
      preview.replaceChildren(effects(r));
    } catch (e) { if (n === asked) preview.replaceChildren(el("p", "danger", said(e))); }
  };
  const note = (n: Disclosable) => {
    levels.set(n.commitment, "hide");
    const options = [["hide", "Show nothing"], ...(n.innocent ? [["innocent", "Show that I hold a clean note, not which"]] : []), ["open", "Show the whole note"]];
    const pick = el("fieldset", "", ...options.map(([value, text]) => {
      const [label, i] = field(text!, "radio", n.commitment);
      i.value = value!; i.checked = value === "hide";
      i.addEventListener("change", e => { if (e.isTrusted) { levels.set(n.commitment, value!); void read(); } });
      return label;
    }));
    return el("div", "note", el("code", "", n.commitment.slice(0, 16) + " at " + n.leafIndex), el("span", "", n.amount + (/^0+$/.test(n.asset) ? " lamports" : " of " + n.asset.slice(0, 16))), pick);
  };
  root.replaceChildren(el("h1", "", "Show something about your notes"), site(d.origin), el("p", "quiet", "Only what you choose is shown, to this site, for the time it names."),
    ...d.notes.map(note), preview, el("div", "row answer", button("Decline", "", () => line.decide(null)), show));
  void read();
}

function flowWait(root: HTMLElement, d: { nonPublic: number; publicMaker: number; needed: number; expired: boolean }, line: Line) {
  const maker = d.publicMaker > 0 ? ` (plus ${d.publicMaker} public standing maker, which is not counted)` : "";
  const countText = `${d.nonPublic} non-public ${d.nonPublic === 1 ? "order is" : "orders are"} in the window${maker}. A private batch waits for ${d.needed} non-public orders.`;
  const lead = d.expired
    ? "The wait ran out before enough non-public orders arrived. Your note is still unspent."
    : "Your private order is still waiting for a fuller batch. Your note is still unspent.";
  root.replaceChildren(
    el("h1", "", "Private order still waiting"),
    el("p", "", lead),
    el("p", "", countText),
    el("p", "quiet", "Your choice goes into the signed order, so no node can decide it for you."),
    el("div", "row",
      button("Wait on", "primary", () => line.decide("wait")),
      button("Trade now though the others in the batch may work out your order", "", () => line.decide("trade_now")),
      button("Take it back", "", () => line.decide("take_back"))));
}

export function draw(root: HTMLElement, kind: Kind, details: unknown, line: Line): void {
  switch (kind) {
    case "intent": return intent(root, details as Parameters<typeof intent>[1], line);
    case "permission": return permission(root, details as Parameters<typeof permission>[1], line);
    case "unlock": return unlock(root, details as Parameters<typeof unlock>[1], line);
    case "network": return network(root, details as Parameters<typeof network>[1], line);
    case "disclosure": return disclosure(root, details as Parameters<typeof disclosure>[1], line);
    case "flowWait": return flowWait(root, details as Parameters<typeof flowWait>[1], line);
  }
}

export type NewVault = { backup: string; passphrase: string; passkey?: { id: number[]; salt: number[]; prf: number[] } };
/** A wallet that a passkey alone opens, for a first run without a code and a passphrase. `salt` is what this page's passkeys are asked with. */
export type ByPasskey = { salt(): Promise<Uint8Array>; create(p: CheckedPasskey): Promise<unknown> };
/** The first run: a recovery code, written down and typed back in part, and a passphrase. Or a code from before. Or a passkey, and none of these. */
export async function setup(root: HTMLElement, create: (v: NewVault) => Promise<unknown>, by: ByPasskey): Promise<void> {
  const seed = crypto.getRandomValues(new Uint8Array(32)), made = await backupOf(seed);
  seed.fill(0);
  let restoring = false;
  const [first, code] = field("Last group of the recovery code, to show you have it", "text", "code");
  const [second, one] = field(`Passphrase, at least ${MIN_PASSPHRASE} characters`, "password", "passphrase"), [third, two] = field("Passphrase again", "password", "again");
  const [fourth, hardware] = field("Also require a passkey with the PRF extension", "checkbox", "passkey");
  const problem = el("p", "danger"), codeShown = el("code", "backup", made), explain = el("p", "", "Write this recovery code down. It is the only copy of your keys outside this browser, and it is shown once.");
  const go = async () => {
    problem.textContent = "";
    try {
      if (!restoring && code.value.trim().toLowerCase() !== made.split("-").at(-1)) throw new Error("That is not the last group of the recovery code.");
      if (one.value !== two.value) throw new Error("The passphrases differ.");
      const k = hardware.checked ? await makePasskey() : undefined;
      await create({ backup: restoring ? code.value : made, passphrase: one.value, ...(k ? { passkey: { id: [...k.id], salt: [...k.salt], prf: [...k.prf] } } : {}) });
    } catch (e) { problem.textContent = said(e); }
  };
  const other = button("I have a recovery code", "link", () => {
    restoring = !restoring;
    codeShown.hidden = explain.hidden = restoring;
    first.firstChild!.textContent = restoring ? "Recovery code" : "Last group of the recovery code, to show you have it";
    other.textContent = restoring ? "Make a new wallet" : "I have a recovery code";
    code.value = "";
  });
  const trouble = el("p", "danger"), passkey = (how: (salt: Uint8Array) => Promise<CheckedPasskey>) => async () => {
    trouble.textContent = "";
    try { await by.create(await how(await by.salt())); } catch (e) { trouble.textContent = said(e); }
  };
  const alone = await support() === "no" ? [] : [el("section", "act", el("h3", "", "With a passkey alone"),
    el("p", "", "Your fingerprint, your face or a security key opens the wallet. There is no code to write down, and nothing of its keys is stored. If the passkey is lost, so is the wallet."), trouble,
    el("div", "row", button("Open one I have", "", passkey(findPasskey)), button("Make a passkey", "primary", passkey(s => makePasskey(s, "Solana² Cipherclerk wallet")))))];
  root.replaceChildren(el("h1", "", "Set up the wallet"), ...alone, ...(alone.length ? [el("h2", "", "With a recovery code and a passphrase")] : []), explain, codeShown, first, second, third, fourth, problem,
    el("div", "row", other, button("Create vault", "primary", go)));
}
