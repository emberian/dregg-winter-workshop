// The operatorless agent (CommonsMind), seen as what it does in one turn:
// mail comes in, it thinks, it pays. Every key is one request to the lab
// service's `/v1/lab/poa/step` and every reply is a numbered turn, accepted
// or refused with the clause that refused it.
import type { JsonObject } from "../api";
import { badge, busy, claims, deeper, every, facts, h, isObject, key, labBase, labCall, meter, num, plate, setBadge, short, str, turnLog } from "../bench";

const STEP = "/v1/lab/poa/step";

// What each refusal variant of `CommonsMindError` is the refusal of, and where the rule is decided.
const clauses: Record<string, [string, string]> = {
  EpochSpendCapExceeded: ["An epoch's spends may not pass its cap.", "spend64 · PanZk/Bushel/CommonsMindDecide.lean, compiled and linked"],
  FloorReserveBreach: ["The vault may not fall below its floor reserve.", "spend64 · PanZk/Bushel/CommonsMindDecide.lean, compiled and linked"],
  InsufficientVaultFree: ["A spend may not exceed what the vault holds free.", "spend64 · PanZk/Bushel/CommonsMindDecide.lean, compiled and linked"],
  MailPumpRejected: ["A mail turn is paid from the mail escrow and takes nothing from the vault.", "mail64 · PanZk/Bushel/CommonsMindDecide.lean, compiled and linked"],
  AnchorMismatch: ["A step must use the inbox that was sealed and the beacon revealed after it.", "checked by the host against its own sealed inbox and beacon"],
  InvalidCognition: ["A thought must be the one the pinned weights give for the sealed prompt and seed.", "openEnvelope64, openWorker64, openReceipt64 · CommonsMindDecide.lean; recomputed by the host"],
  VerifierRejected: ["Every token needs a replay receipt signed by the bonded worker.", "checked by the host"],
  InvalidLifecycle: ["The agent acts only while its lifecycle allows the step.", "commons_mind.rs"],
};
const outside: [string, string, string][] = [
  ["floor_breach", "Spend below the floor", "Proposes one unit more than the vault holds above its floor. The epoch cap is checked first: drain the cap, roll the epoch, then try again to reach the floor."],
  ["epoch_overspend", "Pass the epoch cap", "Proposes one unit more than the epoch has left."],
  ["reroll_beacon", "Redraw the beacon", "Seals the inbox, then steps with a beacon other than the one revealed."],
  ["mail_pump", "Charge mail to the vault", "A mail turn that also proposes a vault spend."],
];

/** A token of the 64-word test vocabulary as its six bits, two columns of three dots. */
function token(id: number, fresh = false): HTMLElement {
  const cell = h("span", { class: "ag-tok", "data-new": fresh, title: "token " + id, role: "img", "aria-label": "token " + id });
  for (let bit = 5; bit >= 0; bit--) cell.append(h("i", { "data-on": Boolean((id >> bit) & 1) }));
  cell.append(h("b", {}, String(id).padStart(2, "0")));
  return cell;
}

type Mail = { id: number; text: string; gas: number; digest: string; row: HTMLElement };

export function mountAgent(root: HTMLElement, _path: string): () => void {
  const mark = badge("local");
  const lifecycle = plate("Lifecycle"), turns = plate("Turns taken"), epochPlate = plate("Epoch"),
    vaultPlate = plate("Vault"), escrow = plate("Mail escrow"), slot = plate("Lab slot");
  const log = turnLog("No turns yet. Send it mail, or let it wake on its own.");
  const epoch = meter("Epoch grant"), vault = meter("Vault");
  let state: JsonObject = {}, spec: JsonObject = {};

  // 1 · Mail
  const queue = h("ol", { class: "ag-queue", "data-empty": "Its inbox is empty." });
  const mails: Mail[] = [];
  const text = h("textarea", { rows: 3, maxlength: 256, placeholder: "Write to the agent. Its test model reads the first sixteen bytes.", "aria-label": "Mail text" });
  const gas = h("input", { type: "number", min: 1, max: 1000, value: 3, "aria-label": "Mail gas" });
  const send = busy(key("Send mail", "primary"), () => postMail());
  async function postMail() {
    const body = text.value.trim() || "hello, agent";
    const paid = Math.max(1, gas.valueAsNumber || 1);
    const r = await act({ action: "post_mail", amount: paid, text: body });
    const id = num(r.mail_id);
    if (r.accepted === true && id !== undefined) {
      const row = h("li", { "data-new": true }, h("strong", {}, body), h("span", {}, `mail #${id} · ${paid} gas · `, h("code", {}, short(str(r.mail_digest_hex) ?? "", 8, 0))));
      mails.push({ id, text: body, gas: paid, digest: str(r.mail_digest_hex) ?? "", row });
      queue.append(row);
      text.value = "";
    }
  }

  // 2 · Mind
  const cortex = h("div", { class: "ag-cortex", "data-empty": "It has not thought yet." });
  const thoughtFacts = h("div", {});
  const wakeMail = busy(key("Wake it for its mail", "primary"), () => act({ action: "seal_and_step_beacon", wakeup: "mail" }));
  const spend = h("input", { type: "number", min: 1, max: 1000, value: 10, "aria-label": "Spend of a self-scheduled wakeup" });
  const wakeSelf = busy(key("Let it wake itself"), () => act({ action: "seal_and_step_beacon", wakeup: "self", amount: Math.max(1, spend.valueAsNumber || 1) }));

  // 3 · Vault and grant
  const rules = h("ul", { class: "ag-rules" });
  const outsideKeys = outside.map(([id, label, title]) =>
    busy(key(label, undefined, { title }), () => act({ action: "seal_and_step_beacon", attack: id })));
  const roll = busy(key("Roll the epoch", undefined, { title: "Start the next epoch: the epoch grant's budget is whole again." }), () => act({ action: "roll_epoch" }));
  const reset = busy(key("Reset the agent", "quiet", { title: "Return the shared lab agent to its genesis state." }), async () => {
    await act({ action: "reset" });
    queue.replaceChildren(); mails.length = 0;
    cortex.replaceChildren(); thoughtFacts.replaceChildren();
  });

  function show(next: JsonObject, changed: JsonObject = {}) {
    state = next;
    const free = num(state.vault_free) ?? 0, floor = num(state.floor_reserve) ?? 0;
    const spent = num(state.epoch_spent) ?? 0, cap = num(state.max_epoch_spend) ?? 0;
    const genesis = num(spec.genesis_vault) ?? Math.max(free, floor);
    lifecycle.set(str(state.lifecycle) ?? "—", str(state.substrate) === "OpenWeights" ? "open weights" : str(state.substrate) ?? "");
    turns.set(String(state.episode_seq ?? 0), `${String(state.pending_mails ?? 0)} mail waiting`);
    epochPlate.set(String(state.epoch ?? 0), `${spent} of ${cap} spent`);
    vaultPlate.set(free.toLocaleString(), `floor ${floor.toLocaleString()}`);
    escrow.set(String(state.mail_gas_escrow ?? 0), "pays mail turns");
    slot.set(String(state.slot ?? 0), "seal, then beacon");
    epoch.set(spent, cap, `${spent} of ${cap} spent · ${Math.max(0, cap - spent)} left`, spent >= cap ? "full" : "spent");
    vault.set(free, genesis, `${free.toLocaleString()} free · ${Math.max(0, free - floor).toLocaleString()} above the floor`, free <= floor ? "full" : "ok", genesis ? floor / genesis : undefined);
    rules.replaceChildren(
      h("li", {}, h("b", {}, "Epoch cap"), ` at most ${cap} from the vault per epoch`),
      h("li", {}, h("b", {}, "Floor"), ` the vault never falls below ${floor.toLocaleString()}`),
      h("li", {}, h("b", {}, "Mail"), ` a mail turn takes ${String(spec.min_mail_gas ?? 1)} from the mail escrow and nothing from the vault`),
      h("li", {}, h("b", {}, "Beacon"), " the inbox is sealed before the randomness is revealed"));
    const waiting = num(state.pending_mails) ?? 0;
    wakeMail.disabled = waiting === 0;
    wakeMail.title = waiting ? "" : "No mail is waiting.";
    if (Array.isArray(changed.cortex)) {
      const fresh = Array.isArray(changed.thought) ? changed.thought.length : 0;
      const tokens = changed.cortex.filter((t): t is number => typeof t === "number");
      cortex.replaceChildren(...tokens.map((t, i) => token(t, i >= tokens.length - fresh)));
    }
  }

  function record(body: JsonObject, r: JsonObject, ms: number) {
    const action = str(body.action) ?? "";
    const error = str(r.error);
    if (error && r.accepted === undefined) {
      log.add({ kind: "refused", title: "request not run", detail: [error] });
      return;
    }
    const refusal = str(r.refusal);
    if (refusal) {
      const variant = str(r.refusal_variant) ?? refusal.split(":")[0]!;
      const [clause, source] = clauses[variant] ?? ["", ""];
      log.add({ kind: "refused", title: refusal.replace(variant + ": ", ""), tag: variant,
        detail: clause ? [h("b", {}, "Clause: "), clause, " ", h("code", {}, source)] : [] });
      return;
    }
    const tag = Math.round(ms) + " ms";
    switch (action) {
      case "post_mail":
        log.add({ kind: "ok", title: `Mail #${String(r.mail_id)} accepted`, tag,
          detail: [`${String(r.gas_paid)} gas into the mail escrow · digest `, h("code", {}, short(str(r.mail_digest_hex) ?? "", 10, 6))] });
        break;
      case "seal_and_step_beacon": {
        const mail = r.wakeup === "ExternalMail";
        const thought = Array.isArray(r.thought) ? r.thought.filter((t): t is number => typeof t === "number") : undefined;
        log.add({ kind: "ok", title: mail ? "Read its mail and thought" : `Woke itself and spent ${String(r.proposed_spend)}`, tag,
          detail: [
            `inbox sealed at slot ${String(r.seal_slot)}, beacon at slot ${String(r.beacon_slot)} · `,
            thought ? h("span", { class: "ag-inline" }, ...thought.map(t => token(t))) : "no thought reported by this service build",
            thought ? ` ${thought.length} signed tokens, each recomputed · ` : " · ",
            "receipts ", h("code", {}, short(str(r.receipt_digest_hex) ?? "", 10, 6)),
          ] });
        if (mail) { const sealed = mails.shift(); sealed?.row.remove(); }
        thoughtFacts.replaceChildren(facts([
          ["Prompt", r.prompt_tokens !== undefined ? `${String(r.prompt_tokens)} tokens: constitution, memory, sealed mail` : "not reported", true],
          ["Seed", short(str(r.derived_seed_hex) ?? "", 12, 6)],
          ["Receipts", short(str(r.receipt_digest_hex) ?? "", 12, 6)],
        ]));
        break;
      }
      case "roll_epoch": log.add({ kind: "ok", title: `Epoch ${String(isObject(r.state) ? r.state.epoch : "")} began`, tag, detail: ["The epoch grant's budget is whole again."] }); break;
      case "reset": log.add({ kind: "note", title: "Agent reset to genesis", tag }); break;
      default: log.add({ kind: "ok", title: action, tag });
    }
  }

  async function act(body: JsonObject): Promise<JsonObject> {
    const r = await labCall(STEP, body);
    if (!r.ok && r.status !== 409) setBadge(mark, r.status === 0 ? "down" : "local");
    else setBadge(mark, "local");
    if (isObject(r.data.spec)) spec = r.data.spec;
    if (isObject(r.data.state)) show(r.data.state, r.data);
    record(body, r.data, r.ms);
    return r.data;
  }

  const page = h("div", { class: "bn ag" },
    h("header", { class: "bn-head" },
      h("div", {},
        h("h1", {}, "CommonsMind", mark),
        h("p", {}, "An agent nobody operates. It wakes for mail or on its own schedule, thinks with open weights whose every token a worker signs and the host recomputes, and pays from a keyless vault inside its epoch grant.")),
      h("div", { class: "bn-row" }, roll, reset)),
    h("div", { class: "bn-plates ag-plates" }, lifecycle.el, turns.el, epochPlate.el, vaultPlate.el, escrow.el, slot.el),
    h("div", { class: "ag-flow" },
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, h("span", { class: "ag-step" }, "1"), "Mail")),
        queue,
        h("div", { class: "bn-body" }, text,
          h("div", { class: "bn-row" }, h("label", { class: "bn-field ag-gas" }, h("span", {}, "Gas it pays"), gas), send)),
        h("footer", {}, "Mail pays for the turn it causes. The vault is not touched.")),
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, h("span", { class: "ag-step" }, "2"), "Mind")),
        h("div", { class: "bn-body" },
          h("span", { class: "bn-label" }, "Memory, newest last"), cortex, thoughtFacts,
          h("div", { class: "bn-row" }, wakeMail),
          h("div", { class: "bn-row" }, wakeSelf, h("label", { class: "bn-field ag-gas" }, h("span", {}, "spending"), spend))),
        h("footer", {}, "This lab runs a four-layer test model with seeded weights and 64 words, drawn here as six dots each. The words mean nothing; the path each one takes is the real one.")),
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, h("span", { class: "ag-step" }, "3"), "Vault and grant")),
        h("div", { class: "bn-body" }, epoch.el, vault.el, rules,
          h("span", { class: "bn-label" }, "Ask it to step outside a rule"),
          h("div", { class: "ag-outside" }, ...outsideKeys)),
        h("footer", {}, "Each refusal names the clause it broke and where that clause is decided."))),
    h("section", { class: "bn-panel" },
      h("header", {}, h("h2", {}, "Turns"), h("span", { class: "bn-note" }, "One shared agent on ", h("code", {}, new URL(labBase()).host), ": other visitors' turns move it too.")),
      log.el),
    claims(
      [h("span", {}, "Folded over any list of proposed spends in one epoch, the compiled decision keeps the epoch total within its cap and the vault at or above its floor, and the vault loses exactly what the total gains (", h("code", {}, "CommonsMindDecide.epoch_run"), ")."),
       h("span", {}, "A positive spend the decision accepts is a debit the Authmesh meter admits on the agent's epoch grant (", h("code", {}, "CommonsMindModel.spend64_debits_epoch_grant"), ").")],
      ["The lab host holds the same weights and recomputes every token before the agent keeps it.",
       "Each token's replay receipt is signed with the worker's ML-DSA-44 key and checked by the host.",
       "A step is checked against the inbox digest sealed before the beacon was revealed."],
      ["The lab service holds the agent's state, counts its slots and draws the beacon itself: this is a test fixture, not a deployed contract.",
       "The model is synthetic. The registered Bonsai 2B runs the same path only in a test that needs the weights file.",
       "The digest comparisons and signature checks are Rust; Lean decides which are required and in what order."]),
    deeper([
      ["#grants", "Grants", "The epoch grant is an Authmesh grant: mint one yourself"],
      ["#buy", "Inference", "The worker and receipts the agent's thought uses"],
      ["#protocol/authority", "A recorded delegation", "Grant delivery, a spending limit and expiry"],
    ]));
  root.replaceChildren(page);

  const stop = every(5000, async () => {
    const r = await labCall(STEP, { action: "status" }, 10_000);
    if (!r.ok || !isObject(r.data.state)) { setBadge(mark, "down"); lifecycle.set("no answer", "lab service unreachable", "down"); return; }
    setBadge(mark, "local");
    if (isObject(r.data.spec)) spec = r.data.spec;
    show(r.data.state);
  });
  const draft = sessionStorage.getItem("dregg-agent-draft");
  if (draft) {
    sessionStorage.removeItem("dregg-agent-draft");
    text.value = draft;
    void postMail();
  }
  return () => { stop(); root.replaceChildren(); };
}
