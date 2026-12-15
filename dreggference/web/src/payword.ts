import type { DreggFiApi } from "./api";
import { objectValue } from "./api";
import { bytesToBase64, bytesToHex, randomBytes } from "./encoding";
import type { DiscoveredNote, VaultWasm } from "./vault";

export const TOY_MODEL = "Devnet-Toy-Ternary-64x64";

type Terms = {
  scope: Uint8Array;
  ownerRoot: Uint8Array;
  note: Pick<DiscoveredNote, "leafIndex" | "commitment" | "amount">;
  maxTicks: number;
  unitPrice: bigint;
};

function terms({ scope, ownerRoot, note, maxTicks, unitPrice }: Terms) {
  if (!Number.isInteger(maxTicks) || maxTicks < 1 || maxTicks > 65535) {
    throw new Error("Maximum ticks must be between 1 and 65,535.");
  }
  if (unitPrice < 1n || unitPrice * BigInt(maxTicks) > note.amount) {
    throw new Error("Choose a note covering the full tick budget or lower the maximum.");
  }
  // VaultWasm.openPaywordTab supplies poolScope for BOTH these tab_init fields.
  return {
    chain_id: bytesToHex(scope), allowance_id: bytesToHex(scope), ownerRoot5: bytesToHex(ownerRoot),
    max_ticks: maxTicks, unit_price: String(unitPrice),
    funding_leaf_index: String(note.leafIndex), funding_note_cm: bytesToHex(note.commitment),
  };
}

export async function registerPayword(
  vault: VaultWasm, api: DreggFiApi, config: Terms, checkActive: () => void,
) {
  const anchor = terms(config);
  const tabId = randomBytes(32);
  const root = await vault.openPaywordTab(tabId, config.scope, config.maxTicks, config.unitPrice);
  checkActive();
  const body = { ...anchor, tab_id: bytesToHex(tabId), pay_root: bytesToHex(root) };
  const opened = await api.openPayword(body);
  checkActive();
  if (opened.opened !== true || opened.model !== TOY_MODEL || opened.tab_id !== body.tab_id ||
      opened.allowance_id !== body.allowance_id || opened.funding_leaf_index !== body.funding_leaf_index) {
    throw new Error("The daemon did not confirm the selected PayWord anchor. No tick sent.");
  }
  return { tabId, body, next: 1, stopped: false };
}

export type PaywordChannel = Awaited<ReturnType<typeof registerPayword>>;

export async function inferPayword(
  vault: VaultWasm, api: DreggFiApi, channel: PaywordChannel, config: Terms,
  prompt: string, checkActive: () => void,
) {
  const { body, next } = channel;
  const expected = terms(config);
  for (const key of Object.keys(expected) as (keyof typeof expected)[]) {
    if (body[key] !== expected[key]) throw new Error("Forget this stream before changing its anchor or terms.");
  }
  if (channel.stopped || next > body.max_ticks) throw new Error("This stream is stopped or exhausted.");
  checkActive();
  // WASM advances before the HTTP request. A timeout leaves consumption
  // uncertain. Never retry or advance again without a matching response.
  channel.stopped = true;
  const frame = await vault.emitPaywordTick(channel.tabId, next);
  checkActive();
  if (frame.tick !== next || bytesToHex(frame.tabId) !== body.tab_id ||
      bytesToHex(frame.allowanceId) !== body.allowance_id) throw new Error("Unexpected PayWord frame.");
  const response = await api.paywordInference({
    ...body, tick_frame: bytesToBase64(frame.wire), tick: next,
    model: TOY_MODEL, prompt, prove: "stapled",
  });
  checkActive();
  const receipt = response.receipt;
  const accrued = String(BigInt(next) * config.unitPrice);
  if (response.accrued_payout !== accrued || objectValue(receipt, "accrued_payout") !== accrued ||
      response.tick !== next || objectValue(receipt, "tick") !== next ||
      objectValue(receipt, "model") !== TOY_MODEL || objectValue(receipt, "tab_id") !== body.tab_id ||
      objectValue(receipt, "funding_leaf_index") !== body.funding_leaf_index ||
      objectValue(receipt, "funding_note_cm") !== body.funding_note_cm ||
      response.receipt_verified !== true || objectValue(receipt, "verified") !== true ||
      typeof response.token_output !== "string") throw new Error("Missing or inconsistent daemon receipt.");
  channel.next++;
  channel.stopped = false;
  return { output: response.token_output, receipt, tick: next };
}
