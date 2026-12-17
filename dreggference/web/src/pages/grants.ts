// The grant bench: a delegation chain you build link by link and then
// present. The chain lives in this tab; the lab service holds what a verifier
// holds (the keyring of a test cast, the era, a meter per grant) and answers
// each request with the `dregg-authmesh` verifier's decision.
import type { JsonObject } from "../api";
import { badge, busy, claims, deeper, h, isObject, key, labCall, meter, num, plate, segmented, setBadge, short, str, turnLog, type Meter } from "../bench";

const STEP = "/v1/lab/grants/step";
const STORE = "dregg-grant-chain";

type Scope = { kind: "any" } | { kind: "bushel"; bushel: number } | { kind: "object"; bushel: number; instance: number };
type Grant = { root: number; holder: number; scope: Scope; ops_mask: number; offset: number; cap: number; expiry_era: number };
type Link = { grant: Grant; tag_hex: string; widened?: string[]; spent?: number };
type Named = { id: number; name: string };

// What each clause of a refusal means, and the decision that gave it.
const decided: Record<string, string> = {
  scope: "covers64 · GrantScope.covers (covers64_eq)",
  operations: "actsFor64 · AuthCtx.actsForOn (actsFor64_eq_of_none)",
  budget: "debit64 · Decision.meter (meter_sum)",
  expiry: "live64 (live64_iff)",
  attenuation: "attenuates64 (attenuatesWords_iff)",
  holder: "Verifier::context: the last grant's holder is the caller",
  caller: "Verifier::authorize: the caller's tag on the presentation",
};

export function mountGrants(root: HTMLElement, path: string): () => void {
  const mark = badge("local");
  const eraPlate = plate("Era"), callsPlate = plate("Calls decided"), chainPlate = plate("Links in your chain"), leftPlate = plate("Budget left");
  const log = turnLog("Nothing presented yet.");
  let cast: Named[] = [], tools: { instance: number; name: string }[] = [], ops: { bit: number; name: string }[] = [];
  let bushel = 7, era = 0, me = 1;
  let chain: Link[] = [];
  try { const saved = JSON.parse(sessionStorage.getItem(STORE) ?? "[]"); if (Array.isArray(saved)) chain = saved; } catch { /* start empty */ }

  const who = (id: number) => cast.find(c => c.id === id)?.name ?? "principal " + id;
  const tool = (instance: number) => tools.find(t => t.instance === instance)?.name ?? "object " + instance;
  const scopeText = (s: Scope) => s.kind === "any" ? "everything" : s.kind === "bushel" ? "every tool" : tool(s.instance);
  const opsText = (mask: number) => ops.filter(o => mask & (1 << o.bit)).map(o => o.name).join(" · ") || "nothing";
  const last = () => chain.at(-1)?.grant;

  const chainEl = h("ol", { class: "gr-chain" });
  const composer = h("div", { class: "gr-compose" });
  const present = h("div", { class: "gr-present" });
  const verdict = h("div", { class: "gr-verdict", "aria-live": "polite" });
  const linkVerdict = h("div", { "aria-live": "polite" });
  const meters = new Map<number, Meter>();

  function sentence(g: Grant): HTMLElement {
    return h("p", { class: "gr-sentence" },
      h("b", {}, who(g.holder)), " may ", h("b", {}, opsText(g.ops_mask)), " on ", h("b", {}, scopeText(g.scope)),
      ", spending up to ", h("b", {}, g.cap.toLocaleString()), " units, until era ", h("b", {}, String(g.expiry_era)));
  }

  function drawChain() {
    sessionStorage.setItem(STORE, JSON.stringify(chain));
    meters.clear();
    chainEl.replaceChildren(
      h("li", { class: "gr-link", "data-root": true },
        h("header", {}, h("strong", {}, who(me)), h("span", { class: "bn-label" }, "root authority")),
        h("p", { class: "gr-sentence" }, h("b", {}, who(me)), " may do ", h("b", {}, "everything"), " that is theirs, with no budget and no end")),
      ...chain.map((link, i) => {
        const m = meter("Spent");
        m.set(link.spent ?? 0, link.grant.cap, undefined, (link.spent ?? 0) >= link.grant.cap ? "full" : "spent");
        meters.set(i, m);
        const expired = era > link.grant.expiry_era;
        return h("li", { class: "gr-link", "data-widened": Boolean(link.widened?.length), "data-expired": expired },
          h("header", {}, h("strong", {}, who(link.grant.holder)),
            h("span", { class: "bn-label" }, `tagged by ${who(i ? chain[i - 1]!.grant.holder : me)} · `, h("code", {}, short(link.tag_hex, 8, 4)))),
          sentence(link.grant),
          link.widened?.length ? h("p", { class: "gr-flag" }, "This link widens the grant above it: ", link.widened.join(", "), ". A verifier refuses any chain that contains it.") : null,
          expired ? h("p", { class: "gr-flag" }, `Ended at era ${link.grant.expiry_era}.`) : null,
          m.el);
      }));
    chainPlate.set(String(chain.length), chain.length ? "last holder: " + who(last()!.holder) : "only your own authority");
    const g = last();
    const spent = chain.at(-1)?.spent ?? 0;
    leftPlate.set(g ? Math.max(0, g.cap - spent).toLocaleString() : "∞", g ? `of ${g.cap.toLocaleString()} on the last grant` : "your own authority");
    drawComposer();
    drawPresent();
  }

  // Narrow the last grant and hand it on.
  function drawComposer() {
    if (!cast.length) return;
    const parent = last();
    const holders = cast.filter(c => c.id !== (parent?.holder ?? me));
    const to = segmented<number>("Hand it to", holders.map(c => [c.id, c.name]), [holders[0]!.id]);
    const scopes: [string, string][] = [["any", "everything"], ["bushel", "every tool"], ...tools.map(t => ["object:" + t.instance, t.name] as [string, string])];
    const startScope = !parent ? "bushel" : parent.scope.kind === "object" ? "object:" + parent.scope.instance : "object:" + tools[0]!.instance;
    const on = segmented<string>("On", scopes.map(([v, t]) => [v, t]), [startScope]);
    const may = segmented<number>("May", ops.map(o => [o.bit, o.name]), parent ? ops.filter(o => parent.ops_mask & (1 << o.bit)).slice(-1).map(o => o.bit) : ops.slice(0, 2).map(o => o.bit), undefined, true);
    const cap = h("input", { type: "number", min: 0, max: 1_000_000, value: parent ? Math.max(1, Math.floor(parent.cap / 10)) : 100, "aria-label": "Budget in units" });
    const until = h("input", { type: "number", min: 0, max: 1_000_000, value: parent ? parent.expiry_era : era + 5, "aria-label": "Until era" });
    const child = (): Grant => {
      const [kind, instance] = on.get().split(":");
      const scope: Scope = kind === "any" ? { kind: "any" } : kind === "bushel" ? { kind: "bushel", bushel } : { kind: "object", bushel, instance: Number(instance) };
      return { root: me, holder: to.get(), scope, ops_mask: may.all().reduce((m, bit) => m | (1 << bit), 0),
        offset: parent?.offset ?? 0, cap: Math.max(0, cap.valueAsNumber || 0), expiry_era: Math.max(0, until.valueAsNumber || 0) };
    };
    async function tagLink(anyway: boolean) {
      const g = child();
      const r = await call({ action: "delegate", root: me, chain: wire(), child: g, sign_anyway: anyway });
      if (!r) return;
      const widened = Array.isArray(r.widened) ? r.widened.filter((w): w is string => typeof w === "string") : [];
      if (isObject(r.link)) {
        chain.push({ grant: g, tag_hex: str(r.link.tag_hex) ?? "", ...(widened.length ? { widened } : {}) });
        linkVerdict.replaceChildren(widened.length
          ? h("div", { class: "bn-refusal" }, h("strong", {}, "Tagged, though it widens: " + widened.join(", ")), h("small", {}, "Present it and see what the verifier says."))
          : h("div", { class: "bn-accept" }, h("strong", {}, `${who(num(r.issuer) ?? me)} tagged a narrower grant for ${who(g.holder)}`), h("small", {}, "link digest ", h("code", {}, short(str(r.link_digest_hex) ?? "", 10, 6)))));
        drawChain();
        return;
      }
      const anywayKey = busy(key("Tag it anyway", "quiet"), () => tagLink(true));
      linkVerdict.replaceChildren(h("div", { class: "bn-refusal" },
        h("strong", {}, r.stage === "chain" ? "Refused · the chain above does not verify: " + String(r.refusal) : "Refused · this would widen the grant above it: " + widened.join(", ")),
        h("small", {}, "A link may only narrow. Decided by ", h("code", {}, decided.attenuation!), ", compiled from Lean."),
        r.stage === "chain" ? null : anywayKey));
    }
    composer.replaceChildren(
      h("h3", {}, parent ? `${who(parent.holder)} narrows it and hands it on` : "Mint a grant from your own authority"),
      h("div", { class: "gr-form" },
        h("span", { class: "bn-label" }, "to"), to.el,
        h("span", { class: "bn-label" }, "on"), on.el,
        h("span", { class: "bn-label" }, "may"), may.el,
        h("span", { class: "bn-label" }, "budget"), h("div", { class: "bn-row" }, cap, h("span", { class: "bn-note" }, parent ? `the grant above has ${parent.cap.toLocaleString()}` : "units")),
        h("span", { class: "bn-label" }, "until era"), h("div", { class: "bn-row" }, until, h("span", { class: "bn-note" }, parent ? `the grant above ends at ${parent.expiry_era}` : `the era is ${era}`))),
      h("div", { class: "bn-row" },
        busy(key(parent ? "Tag this link" : "Mint the grant", "primary"), () => tagLink(false)),
        chain.length ? key("Remove the last link", "quiet") : null),
      linkVerdict);
    composer.querySelector<HTMLButtonElement>(".bn-key[data-kind=quiet]:not([aria-busy])")?.addEventListener("click", () => {
      chain.pop(); linkVerdict.replaceChildren(); drawChain();
    });
  }

  // Present the chain for one call.
  let caller = 0, target = 0, op = 0;
  const amount = h("input", { type: "number", min: 0, max: 1_000_000, value: 4, "aria-label": "Units to spend" });
  function drawPresent() {
    if (!cast.length) return;
    const g = last();
    if (!cast.some(c => c.id === caller)) caller = g?.holder ?? me;
    if (!tools.some(t => t.instance === target)) target = g?.scope.kind === "object" ? g.scope.instance : tools[0]!.instance;
    if (!ops.some(o => o.bit === op)) op = ops.find(o => (g?.ops_mask ?? 2) & (1 << o.bit))?.bit ?? ops[0]!.bit;
    const by = segmented<number>("Presented by", cast.map(c => [c.id, c.name]), [caller], () => { caller = by.get(); });
    const on = segmented<number>("Tool", tools.map(t => [t.instance, t.name]), [target], () => { target = on.get(); });
    const does = segmented<number>("Operation", ops.map(o => [o.bit, o.name]), [op], () => { op = does.get(); });
    // Calls chosen from the last grant: one inside it, and one outside each clause.
    const tries: [string, () => void][] = [];
    if (g) {
      const inside = () => { by.set(g.holder); caller = g.holder;
        const i = g.scope.kind === "object" ? g.scope.instance : tools[0]!.instance; on.set(i); target = i;
        const bit = ops.find(o => g.ops_mask & (1 << o.bit))?.bit ?? 0; does.set(bit); op = bit;
        amount.value = String(Math.max(1, Math.min(4, g.cap))); };
      tries.push(["Inside the grant", inside]);
      const otherTool = tools.find(t => g.scope.kind === "object" && t.instance !== g.scope.instance);
      if (otherTool) tries.push(["Another tool", () => { inside(); on.set(otherTool.instance); target = otherTool.instance; }]);
      const otherOp = ops.find(o => !(g.ops_mask & (1 << o.bit)));
      if (otherOp) tries.push(["Another operation", () => { inside(); does.set(otherOp.bit); op = otherOp.bit; }]);
      tries.push(["More than the budget", () => { inside(); amount.value = String(g.cap + 1); }]);
      const other = cast.find(c => c.id !== g.holder && c.id !== me);
      if (other) tries.push(["Someone else presents it", () => { inside(); by.set(other.id); caller = other.id; }]);
    }
    present.replaceChildren(
      h("div", { class: "gr-form" },
        h("span", { class: "bn-label" }, "who"), by.el,
        h("span", { class: "bn-label" }, "tool"), on.el,
        h("span", { class: "bn-label" }, "does"), does.el,
        h("span", { class: "bn-label" }, "spends"), h("div", { class: "bn-row" }, amount, h("span", { class: "bn-note" }, "units of the last grant's budget"))),
      h("div", { class: "gr-tries" }, tries.length ? h("span", { class: "bn-label" }, "Try") : null, ...tries.map(([label, set]) => {
        const k = key(label);
        k.addEventListener("click", () => { set(); void presentCall(); });
        return k;
      })),
      h("div", { class: "bn-row" }, busy(key("Present the chain", "primary"), presentCall)));
  }

  async function presentCall() {
    const units = Math.max(0, amount.valueAsNumber || 0);
    const r = await call({ action: "call", root: me, chain: wire(), caller, target: { bushel, instance: target }, op, amount: units });
    if (!r) return;
    const what = `${who(caller)} · ${ops.find(o => o.bit === op)?.name ?? op} on ${tool(target)} · ${units} units`;
    if (r.accepted === true) {
      const spent = num(r.spent) ?? 0, cap = num(r.cap) ?? 0;
      if (chain.length) chain.at(-1)!.spent = spent;
      verdict.replaceChildren(h("div", { class: "bn-accept" },
        h("strong", {}, `Accepted: ${who(caller)} acts for ${who(num(r.acts_for) ?? me)}`),
        h("small", {}, chain.length ? `${spent.toLocaleString()} of ${cap.toLocaleString()} units spent · ` : "", "receipt ", h("code", {}, short(str(r.receipt_hex) ?? "", 12, 8)))));
      log.add({ kind: "ok", title: what, tag: "era " + String(r.era),
        detail: [`acts for ${who(num(r.acts_for) ?? me)}`, chain.length ? ` · ${spent} of ${cap} spent` : "", " · receipt ", h("code", {}, short(str(r.receipt_hex) ?? "", 10, 6))] });
      drawChain();
      return;
    }
    const clause = str(r.clause) ?? "presentation";
    const g = isObject(r.grant) ? r.grant as unknown as Grant : last();
    const reasons: Record<string, string> = {
      scope: g ? `The grant covers ${scopeText(g.scope)}; ${tool(target)} is outside it.` : "",
      operations: g ? `The grant confers ${opsText(g.ops_mask)}; ${ops.find(o => o.bit === op)?.name ?? op} is not among them.` : "",
      budget: `${String(r.spent ?? 0)} of ${String(r.cap ?? "")} units are spent; ${units} more does not fit.`,
      expiry: g ? `The grant ended at era ${g.expiry_era}; the era is ${String(r.era)}.` : "",
      attenuation: "A link in the chain widens the grant before it.",
      holder: g ? `The chain ends in a grant held by ${who(g.holder)}; ${who(caller)} presented it.` : "",
      caller: "The caller's tag on the presentation does not verify.",
    };
    verdict.replaceChildren(h("div", { class: "bn-refusal" },
      h("strong", {}, `Refused · ${clause}`), h("span", {}, reasons[clause] || String(r.refusal)),
      h("small", {}, String(r.refusal), decided[clause] ? " · decided by " : "", decided[clause] ? h("code", {}, decided[clause]!) : "")));
    log.add({ kind: "refused", title: `${clause}: ${what}`, tag: String(r.refusal),
      detail: [reasons[clause] || "", decided[clause] ? " " : "", decided[clause] ? h("code", {}, decided[clause]!) : ""] });
  }

  const wire = () => chain.map(({ grant, tag_hex }) => ({ grant, tag_hex }));
  async function call(body: JsonObject): Promise<JsonObject | undefined> {
    const r = await labCall(STEP, body, 20_000);
    if (!r.ok) {
      setBadge(mark, r.status === 404 || r.status === 0 ? "down" : "local", r.status === 404 ? "Not in this lab build" : undefined);
      const text = r.status === 404 ? "This lab service build has no grants route yet." : str(r.data.error) ?? "The lab service did not answer.";
      verdict.replaceChildren(h("div", { class: "bn-refusal" }, h("strong", {}, "Not run"), h("span", {}, text)));
      return undefined;
    }
    setBadge(mark, "local");
    const b = isObject(r.data.bench) ? r.data.bench : {};
    era = num(b.era) ?? era;
    eraPlate.set(String(era), "the lab's clock");
    callsPlate.set(String(b.calls ?? 0), "since the last reset");
    if (!cast.length) {
      cast = (Array.isArray(b.cast) ? b.cast : []).filter(isObject).map(c => ({ id: num(c.id) ?? 0, name: str(c.name) ?? "" }));
      tools = (Array.isArray(b.tools) ? b.tools : []).filter(isObject).map(t => ({ instance: num(t.instance) ?? 0, name: str(t.name) ?? "" }));
      ops = (Array.isArray(b.ops) ? b.ops : []).filter(isObject).map(o => ({ bit: num(o.bit) ?? 0, name: str(o.name) ?? "" }));
      bushel = num(b.bushel) ?? bushel;
      me = cast[0]?.id ?? me;
    }
    return r.data;
  }

  const advance = busy(key("Advance the clock"), async () => { if (await call({ action: "advance_era" })) drawChain(); });
  const reset = busy(key("Start over", "quiet"), async () => {
    if (!await call({ action: "reset" })) return;
    chain = []; verdict.replaceChildren(); linkVerdict.replaceChildren(); log.clear(); drawChain();
  });
  const named = path.match(/^grants\/to\/(.+)$/)?.[1];

  root.replaceChildren(h("div", { class: "bn gr" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "Grants", mark),
        h("p", {}, "A grant says who may do what, on whose authority, with what budget and until when. Delegation can only narrow it. Mint one, narrow it, hand it to the agent, and present it for a call."),
        named ? h("p", { class: "bn-note" }, `The directory does not yet serve the principal “${decodeURIComponent(named)}” resolves to, so this bench hands grants to its own cast.`) : null),
      h("div", { class: "bn-row" }, advance, reset)),
    h("div", { class: "bn-plates gr-plates" }, eraPlate.el, chainPlate.el, leftPlate.el, callsPlate.el),
    h("div", { class: "bn-split gr-split" },
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, h("span", { class: "gr-step" }, "1"), "The chain")),
        h("div", { class: "bn-body" }, chainEl, composer),
        h("footer", {}, "The chain is kept in this tab. The lab tags each link for the cast member who issues it.")),
      h("div", { class: "bn-stack" },
        h("section", { class: "bn-panel" },
          h("header", {}, h("h2", {}, h("span", { class: "gr-step" }, "2"), "Present it")),
          h("div", { class: "bn-body" }, present, verdict),
          h("footer", {}, "Nothing is executed. The verifier answers whether the call is authorized, and meters it.")),
        h("section", { class: "bn-panel" },
          h("header", {}, h("h2", {}, "Calls")),
          log.el))),
    claims(
      [h("span", {}, "Each decision the verifier calls is a function on machine words compiled from ", h("code", {}, "PanZk/Authmesh/Decision.lean"), " and proved equal to the kernel's definition on every input (", h("code", {}, "DecisionSound"), ": ", h("code", {}, "attenuatesWords_iff"), ", ", h("code", {}, "covers64_eq"), ", ", h("code", {}, "live64_iff"), ")."),
       h("span", {}, "However many debits a meter admits, they sum to at most the grant's budget (", h("code", {}, "meter_sum"), ")."),
       h("span", {}, "A chain whose links are each tagged by the holder before and each narrow it yields a grant that attenuates the root's own (", h("code", {}, "links_checked_sound"), ", ", h("code", {}, "chainValid64_attenuates"), ").")],
      ["The lab service runs the crate's one verifier, Verifier::authorize, on the chain exactly as this tab sent it.",
       "The clause a refused link widens is found by asking the same attenuation decision about one clause at a time."],
      ["Tags here are keyed hashes under keys the lab derives for its cast, so the lab can tag for anyone. A deployment enrolls ML-DSA-44 verifying keys and holds no signing key.",
       "That a tag which verifies was made by its principal (TagsBind): unforgeability of the signature and collision resistance of the 50-byte digest.",
       "The tools are names. No call is executed here; the Bushel host that runs calls under these grants is shown in the recorded delegation."]),
    deeper([
      ["#protocol/authority", "A recorded delegation", "The Bushel tab program under a grant, run in this browser"],
      ["#agent", "The agent", "Its spending authority is an epoch grant"],
      ["#names", "Names", "A name resolves to a principal a grant can name"],
      ["#lab/lair", "Blind frames", "The memory the Bushel host steps under a grant"],
    ])));

  void call({ action: "status" }).then(r => { if (r) drawChain(); });
  return () => root.replaceChildren();
}
