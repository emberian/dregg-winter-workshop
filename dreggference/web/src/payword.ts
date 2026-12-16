import type { DreggFiApi, JsonObject } from "./api";

const root = "24b224a6f503d08ba673e5636604edb6c1148588ed0d000e356dd9decfaa1a8e";
const phases = new Set(["loading", "approval", "funding", "ready", "awaiting_ack", "proving", "exhausted", "expired", "error", "offline"]);
export function describe(s: JsonObject, now = Math.floor(Date.now() / 1000)): [string, string] {
  const { phase, ready, verified_ticks: ticks, max_ticks: cap, updated_unix_s: updated } = s;
  if (s.model !== "Ternary-Bonsai-2-2B" || s.model_commitment !== root ||
      typeof updated !== "number" || !Number.isSafeInteger(updated) || now - updated > 60 || updated > now ||
      typeof phase !== "string" || !phases.has(phase) || ready !== (phase === "ready") ||
      typeof ticks !== "number" || !Number.isSafeInteger(ticks) || ticks < 0 ||
      typeof cap !== "number" || !Number.isSafeInteger(cap) || cap < ticks || cap > 16) {
    return ["No current client report", "Check the native client and daemon connection."];
  }
  return [phase === "awaiting_ack" ? "Awaiting acknowledgment" : phase.charAt(0).toUpperCase() + phase.slice(1),
    cap ? `${ticks} of ${cap} ticks verified by client` : "No active lease"];
}

export function modelStatus(s: JsonObject, now = Math.floor(Date.now() / 1000)): string {
  const t = s.checked_unix_s;
  if (typeof t !== "number" || !Number.isSafeInteger(t) || t > now || now - t > 60) return "Unavailable";
  return s.gguf_sha256 === "36061ad406df8a4903a6db005be350c50fabfaf717f9ef0acf4b76adcd9929fa" ? "File matched" : "Unconfirmed";
}

export function watchInference(api: DreggFiApi, state: HTMLElement, ticks: HTMLElement, refresh: HTMLButtonElement, model?: HTMLElement, phase?: HTMLElement) {
  let timer: number | undefined;
  let generation = 0;
  let visible = false;
  let pending = false;

  async function update() {
    if (!visible || pending) return;
    window.clearTimeout(timer);
    pending = true;
    const id = generation;
    refresh.disabled = true;
    let report: JsonObject;
    try {
      report = await api.inferenceStatus();
    } catch {
      report = {};
    }
    pending = false;
    if (!visible) return;
    if (id !== generation) {
      // The view was hidden and reopened. Ignore the stale reply and
      // start exactly one replacement after the previous request settles.
      void update();
      return;
    }
    [state.textContent, ticks.textContent] = describe(report);
    if (model) model.textContent = modelStatus(report);
    if (phase) phase.textContent = state.textContent === "No current client report" ? "No report" : state.textContent;
    refresh.disabled = false;
    timer = window.setTimeout(update, 15_000);
  }

  refresh.onclick = () => void update();
  return (show: boolean) => {
    if (visible === show) return;
    visible = show;
    ++generation;
    window.clearTimeout(timer);
    refresh.disabled = show;
    if (show) {
      state.textContent = "Checking client…";
      ticks.textContent = "";
      if (model) model.textContent = "Checking…";
      if (phase) phase.textContent = "Checking…";
      void update();
    }
  };
}
