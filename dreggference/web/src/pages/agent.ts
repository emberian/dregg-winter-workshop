// The operatorless agent (CommonsMind), seen as what it does in one turn:
// mail comes in, it thinks, it pays. Every key is one request to the lab
// service's `/v1/lab/poa/step` and every reply is a numbered turn, accepted
// or refused with the clause that refused it.
import type { JsonObject } from "../api";
import { badge, busy, claims, every, h, isObject, key, labBase, labCall, meter, num, plate, setBadge, short, str, turnLog } from "../bench";

const STEP = "/v1/lab/poa/step";

// What each refusal variant of `CommonsMindError` is the refusal of, and where the rule is decided.
const clauses: Record<string, [string, string]> = {
  EpochSpendCapExceeded: ["An epoch's spends may not pass its cap.", "Decided by spend64 in PanZk/Bushel/CommonsMindDecide.lean, compiled and linked."],
  FloorReserveBreach: ["The vault may not fall below its floor reserve.", "Decided by spend64 in PanZk/Bushel/CommonsMindDecide.lean, compiled and linked."],
  InsufficientVaultFree: ["A spend may not exceed what the vault holds free.", "Decided by spend64 in PanZk/Bushel/CommonsMindDecide.lean, compiled and linked."],
  MailPumpRejected: ["A mail turn is paid from the mail escrow and takes nothing from the vault.", "Decided by mail64 in PanZk/Bushel/CommonsMindDecide.lean, compiled and linked."],
  AnchorMismatch: ["A step must use the inbox that was sealed and the beacon revealed after it.", "Checked by the host against its own sealed inbox and beacon."],
  InvalidCognition: ["A thought must be the one the pinned weights give for the sealed prompt and seed.", "Decided by openEnvelope64, openWorker64 and openReceipt64 in CommonsMindDecide.lean, recomputed by the host."],
  VerifierRejected: ["Every token needs a replay receipt signed by the bonded worker.", "Checked by the host."],
  InvalidLifecycle: ["The agent acts only while its lifecycle allows the step.", "Decided in commons_mind.rs."],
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

export function mountAgent(root: HTMLElement, _path: string): () => void {
  const mark = badge("local");
  const lifecycle = plate("Lifecycle"), turns = plate("Turns taken"), epochPlate = plate("Epoch"), escrow = plate("Mail escrow");
  const log = turnLog();
  const epoch = meter("Epoch grant"), vault = meter("Vault");
  let spec: JsonObject = {};

  // Mail
  const queue = h("ol", { class: "ag-queue" });
  const mails: HTMLElement[] = [];
  const text = h("textarea", { rows: 3, maxlength: 256, placeholder: "Mail to the agent. Its test model reads the first sixteen bytes.", "aria-label": "Mail text" });
  const gas = h("input", { type: "number", min: 1, max: 1000, value: 3, "aria-label": "Mail gas" });
  const send = busy(key("Send mail", "primary"), () => postMail());
  async function postMail() {
    const body = text.value.trim() || "hello, agent";
    const paid = Math.max(1, gas.valueAsNumber || 1);
    const r = await act({ action: "post_mail", amount: paid, text: body });
    const id = num(r.mail_id);
    if (r.accepted === true && id !== undefined) {
      const row = h("li", { "data-new": true }, h("strong", {}, body), h("span", {}, `mail #${id}, ${paid} gas`));
      mails.push(row);
      queue.append(row);
      text.value = "";
    }
  }

  // Mind: present once it has thought.
  const cortex = h("div", { class: "ag-cortex" });
  const mind = h("section", { class: "bn-panel ag-mind", hidden: true },
    h("header", {}, h("h2", {}, "Memory")),
    h("div", { class: "bn-body" }, cortex,
      h("p", { class: "bn-note" }, "A four-layer test model with seeded weights: each of its 64 words is drawn as six dots and means nothing.")));
  const wakeMail = busy(key("Wake it for its mail", "primary", { hidden: true }), () => act({ action: "seal_and_step_beacon", wakeup: "mail" }));
  const spend = h("input", { type: "number", min: 1, max: 1000, value: 10, "aria-label": "Spend of a self-scheduled wakeup" });
  const wakeSelf = busy(key("Let it wake itself"), () => act({ action: "seal_and_step_beacon", wakeup: "self", amount: Math.max(1, spend.valueAsNumber || 1) }));

  // Vault and grant
  const outsideKeys = outside.map(([id, label, title]) =>
    busy(key(label, undefined, { title }), () => act({ action: "seal_and_step_beacon", attack: id })));
  const roll = busy(key("Roll the epoch", undefined, { title: "Start the next epoch: the epoch grant's budget is whole again." }), () => act({ action: "roll_epoch" }));
  const reset = busy(key("Reset the agent", "quiet", { title: "Return the shared lab agent to its genesis state." }), async () => {
    await act({ action: "reset" });
    queue.replaceChildren(); mails.length = 0;
    cortex.replaceChildren(); mind.hidden = true;
  });

  function show(state: JsonObject, changed: JsonObject = {}) {
    const free = num(state.vault_free) ?? 0, floor = num(state.floor_reserve) ?? 0;
    const spent = num(state.epoch_spent) ?? 0, cap = num(state.max_epoch_spend) ?? 0;
    const genesis = num(spec.genesis_vault) ?? Math.max(free, floor);
    const waiting = num(state.pending_mails) ?? 0;
    lifecycle.set(str(state.lifecycle) ?? "", str(state.substrate) === "OpenWeights" ? "open weights" : str(state.substrate) ?? "");
    turns.set(String(state.episode_seq ?? 0), waiting ? `${waiting} mail waiting` : "");
    epochPlate.set(String(state.epoch ?? 0));
    escrow.set(String(state.mail_gas_escrow ?? 0));
    epoch.set(spent, cap, `${spent} of ${cap} spent, ${Math.max(0, cap - spent)} left`, spent >= cap ? "full" : "spent");
    vault.set(free, genesis, `${free.toLocaleString()} free, floor ${floor.toLocaleString()}`, free <= floor ? "full" : "ok", genesis ? floor / genesis : undefined);
    wakeMail.hidden = waiting === 0;
    if (Array.isArray(changed.cortex)) {
      const fresh = Array.isArray(changed.thought) ? changed.thought.length : 0;
      const tokens = changed.cortex.filter((t): t is number => typeof t === "number");
      cortex.replaceChildren(...tokens.map((t, i) => token(t, i >= tokens.length - fresh)));
      mind.hidden = !tokens.length;
    }
  }

  function record(body: JsonObject, r: JsonObject, ms: number) {
    const action = str(body.action) ?? "";
    const error = str(r.error);
    if (error && r.accepted === undefined) {
      log.add({ kind: "refused", title: "request not run", detail: [error] });
      return;
    }
    // What the host checked on this turn, in its own words: the worker's receipt, its
    // signature and the step it accepted.
    const events = Array.isArray(r.events) ? r.events.filter((e): e is string => typeof e === "string") : [];
    const refusal = str(r.refusal);
    if (refusal) {
      const variant = str(r.refusal_variant) ?? refusal.split(":")[0]!;
      const [clause, source] = clauses[variant] ?? ["", ""];
      log.add({ kind: "refused", title: refusal.replace(variant + ": ", ""), tag: variant,
        detail: clause ? [clause, " ", source] : [] });
      return;
    }
    const tag = Math.round(ms) + " ms";
    switch (action) {
      case "post_mail":
        log.add({ kind: "ok", title: `Mail #${String(r.mail_id)} accepted`, tag,
          detail: [`${String(r.gas_paid)} gas into the mail escrow, digest `, h("code", {}, short(str(r.mail_digest_hex) ?? "", 10, 6))] });
        break;
      case "seal_and_step_beacon": {
        const mail = r.wakeup === "ExternalMail";
        const thought = Array.isArray(r.thought) ? r.thought.filter((t): t is number => typeof t === "number") : undefined;
        log.add({ kind: "ok", title: mail ? "Read its mail and thought" : `Woke itself and spent ${String(r.proposed_spend)}`, tag,
          detail: [
            `Inbox sealed at slot ${String(r.seal_slot)}, beacon revealed at slot ${String(r.beacon_slot)}. `,
            thought ? h("span", { class: "ag-inline" }, ...thought.map(t => token(t))) : null,
            thought ? `${thought.length} signed tokens, each recomputed` + (r.prompt_tokens !== undefined ? ` from a ${String(r.prompt_tokens)}-token prompt. ` : ". ") : null,
            events.length ? h("details", { class: "ag-receipt" },
              h("summary", {}, "Receipt ", h("code", {}, short(str(r.receipt_digest_hex) ?? "", 10, 6))),
              h("ul", {}, ...events.map(e => h("li", {}, e))))
              : h("span", {}, "Receipt ", h("code", {}, short(str(r.receipt_digest_hex) ?? "", 10, 6))),
          ] });
        if (mail) mails.shift()?.remove();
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
        h("p", {}, "One shared agent with no operator, on ", h("code", {}, new URL(labBase()).host), ": other visitors' turns move it too.")),
      h("div", { class: "bn-row" }, roll, reset)),
    h("div", { class: "bn-plates ag-plates" }, lifecycle.el, turns.el, epochPlate.el, escrow.el),
    h("div", { class: "ag-flow" },
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, "Mail")),
        queue,
        h("div", { class: "bn-body" }, text,
          h("div", { class: "bn-row" }, h("label", { class: "bn-field ag-gas" }, h("span", {}, "Gas it pays"), gas), send, wakeMail))),
      mind,
      h("section", { class: "bn-panel" },
        h("header", {}, h("h2", {}, "Vault and grant")),
        h("div", { class: "bn-body" }, epoch.el, vault.el,
          h("div", { class: "bn-row ag-self" }, wakeSelf, h("label", {}, "spending", spend)),
          h("h3", {}, "Ask it to step outside a rule"),
          h("div", { class: "ag-outside" }, ...outsideKeys)))),
    h("section", { class: "bn-panel", "data-until-turn": true },
      h("header", {}, h("h2", {}, "Turns")),
      log.el),
    claims(
      [h("span", {}, "Over any list of proposed spends in one epoch, the compiled decision keeps the epoch total within its cap and the vault at or above its floor, and the vault loses exactly what the total gains (", h("code", {}, "CommonsMindDecide.epoch_run"), ")."),
       h("span", {}, "A positive spend the decision accepts is a debit the Authmesh meter admits on the agent's epoch grant (", h("code", {}, "CommonsMindModel.spend64_debits_epoch_grant"), ").")],
      [],
      ["The lab service holds the agent's state, counts its slots and draws the beacon: a test fixture, not a deployed contract.",
       "The lab host recomputes every token and checks each token's replay receipt, signed with the worker's ML-DSA-44 key, against the inbox sealed before the beacon. Those checks are Rust; Lean decides which are required and in what order.",
       "The model is synthetic. The registered Bonsai 2B runs the same path only in a test that needs its weights."]));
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
