// SPDX-License-Identifier: AGPL-3.0-or-later
// One file exchange at a time per directory worker. The page gets only a
// blinded request, a PIR query, a sealed record, or the selected public fields.
import type { NamesDesk, Pin } from "../../wallet-ext/src/names.ts";
import { hex } from "../../wallet-ext/src/wire.ts";
import { asciiSkeleton, parseNameLocator, shadow } from "./zooko_resolver.ts";

export type Start = {
  action: "begin"; text: string; goal: "snapshot" | "open" | "seal";
  pin: string; token: string; descriptor: Uint8Array;
  chain: string; scheme: string;
};
export type Exchange = Start | { action: "reply" | "open"; id: string; bytes: Uint8Array }
  | { action: "seal"; id: string; bytes: Uint8Array; slot: string; expiry: string }
  | { action: "cancel"; id: string };
export type Opened = {
  step: "opened"; principal: string; sequence: string; expiry: string;
  routes: string[]; endpoint: Record<string, string> | null; pinned: boolean;
};
type Result = Opened | { step: "closed" | "absent" | "ready" | "sealed" | "blind" | "query" };
export type ExchangeResult = { kind: "v2"; id: string; data: Result; bytes: Uint8Array };

const random = (n = 32) => hex(crypto.getRandomValues(new Uint8Array(n)));
const uint = (s: string, max = 0xffffffffffffffffn) => /^(0|[1-9][0-9]{0,19})$/.test(s) && BigInt(s) <= max;
type Turn = { id: string; goal: Start["goal"]; step: Result["step"]; handle: string | undefined };

function target(input: Start) {
  const loc = parseNameLocator(input.text);
  switch (loc.kind) {
    case "GlobalHandle": return { locator: loc, handle: loc.handle };
    case "WebAttested": return { locator: loc, handle: undefined };
    case "ScopedSecret": return { locator: { ...loc, path: loc.path.join("/") }, handle: undefined };
    case "ScopedPublic": {
      const path = loc.path.join("/");
      const scoped = loc.owner.length === 64;
      const locator = scoped ? { kind: loc.kind, owner: loc.owner, path } : { kind: "GlobalHandle", handle: loc.owner };
      let route = path;
      if (path === "sol" || path === "evm") {
        if (!uint(input.chain) || !uint(input.scheme, 255n)) throw new Error("Enter the exact chain and scheme numbers for this voucher.");
        route = "chain:" + input.chain + ":" + input.scheme;
      } else if (!/^(pay|agent|guard|custody|sub\/[a-z0-9-]+)$/.test(path)) {
        if (!scoped) throw new Error("Look up a direct slot or use /sub/ followed by a mount name.");
        return { locator, handle: undefined };
      }
      return { locator, route, handle: scoped ? undefined : loc.owner };
    }
    default: throw new Error("Use a handle, scoped name, secret or web identity for a v2 record.");
  }
}

export class LivingReader {
  private turn: Turn | undefined;
  private readonly load: () => Promise<NamesDesk>;
  private readonly instance: string;
  constructor(load: () => Promise<NamesDesk>, instance: string) {
    this.load = load;
    this.instance = instance;
  }

  async exchange(input: Exchange, pins: Pin[]): Promise<ExchangeResult> {
    const prior = this.turn;
    if (input.action !== "begin" && (!prior || prior.id !== input.id)) throw new Error("This lookup is no longer open.");
    this.turn = undefined;
    const m = await this.load();
    const run = (v2: unknown, blob?: Uint8Array) => m.call<Result>({ v2 }, blob);
    let turn: Turn;
    let answer;
    try {
      if (input.action === "begin") {
        await run("cancel");
        const { locator, handle, ...route } = target(input);
        turn = { id: random(16), goal: input.goal, step: "ready", handle };
        const committee = locator.kind === "GlobalHandle" || locator.kind === "WebAttested";
        const pin = input.goal === "snapshot" ? { pin: input.pin } : committee ? { committee: input.pin } : {};
        answer = await run({ begin: { instance: this.instance, locator, ...route, ...pin,
          ...(committee ? { token: input.token } : {}), random: random() } }, input.descriptor);
      } else {
        turn = prior!;
        if (input.action === "cancel") answer = await run("cancel");
        else if (input.action === "reply" && turn.step === "blind") answer = await run("unblind", input.bytes);
        else if (input.action === "reply" && turn.step === "query") answer = await run("finish", input.bytes);
        else if (input.action === "open" && turn.goal === "open" && turn.step === "ready") answer = await run("open", input.bytes);
        else if (input.action === "seal" && turn.goal === "seal" && turn.step === "ready") {
          try { answer = await run({ seal: { slot: input.slot, expiry: input.expiry, nonce: random(24) } }, input.bytes); }
          finally { input.bytes.fill(0); }
        } else throw new Error();
      }
      if (answer.ok.step === "ready" && turn.goal === "snapshot") answer = await run({ ask: { random: random() } });
      const data = answer.ok;
      if (data.step === "opened" && turn.handle) {
        // Handles and private labels can both appear in the contact list.
        // A lookalike can veto an endpoint but can never select one.
        const skeleton = asciiSkeleton(turn.handle);
        if (shadow(pins, "DirectoryName", turn.handle, data.principal) ||
            pins.some(p => p.owner !== data.principal && p.name && asciiSkeleton(p.name) === skeleton)) throw new Error();
      }
      if (data.step === "ready" || data.step === "blind" || data.step === "query")
        this.turn = { ...turn, step: data.step };
      return { kind: "v2", id: turn.id, data, bytes: answer.blob };
    } catch {
      try { await run("cancel"); } catch { /* the worker may have stopped */ }
      throw new Error("Cannot verify this name or exchange. Check the locator, pins, ticket and selected file.");
    }
  }
}
