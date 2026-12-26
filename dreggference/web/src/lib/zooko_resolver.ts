// SPDX-License-Identifier: AGPL-3.0-or-later
import type { Pin } from "../../wallet-ext/src/names.ts";
import { address32 } from "../../wallet-ext/src/wire.ts";

const slots = ["pay", "custody", "evm", "sol", "agent", "guard"] as const;
export type Slot = typeof slots[number];
export type NameLocator =
  | { kind: "LocalPetname"; label: string; explicit: boolean }
  | { kind: "GlobalHandle"; handle: string }
  | { kind: "ScopedPublic"; owner: string; path: string[]; slot: Slot | undefined }
  | { kind: "ScopedSecret"; salt: string; path: string[] }
  | { kind: "WebAttested"; origin: string; handle: string }
  | { kind: "Direct"; hex: string };

const label = /^[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?$/i;
const global = /^[a-z0-9][a-z0-9-]{1,61}[a-z0-9]$/i;
const root = /^[a-f0-9]{64}$/i;
const unsafe = /[\p{Cc}\p{Cf}\p{Cs}\p{Default_Ignorable_Code_Point}]/u;

function directAddress(s: string): Extract<NameLocator, { kind: "Direct" }> | undefined {
  if (/^(?:0x)?[0-9a-f]{64}$/i.test(s) || /^0x[0-9a-f]{40}$/i.test(s))
    return { kind: "Direct", hex: s.replace(/^0x/i, "").toLowerCase() };
  if (/^[1-9A-HJ-NP-Za-km-z]{32,44}$/.test(s)) {
    try { return { kind: "Direct", hex: address32(s) }; } catch { /* may still be a local label */ }
  }
}

export function checkPetname(text: string): string {
  if (!text.trim() || unsafe.test(text) || new TextEncoder().encode(text).length > 256)
    throw new Error("Use a visible contact name of up to 256 bytes.");
  const value = text.trim();
  if (/[~@:/]/.test(value) || directAddress(value)) throw new Error("Use a contact label without an address or locator.");
  return value;
}

function pathOf(path: string[]) {
  if (!path.length || path.some(s => !label.test(s))) throw new Error("Use a nonempty label for each path segment.");
  return path.map(s => s.toLowerCase());
}

function web(origin: string, handle: string): NameLocator {
  if (origin.length > 253 || !origin.includes(".") || !origin.split(".").every(s => label.test(s)) ||
      !/^[a-z][a-z0-9-]*$/i.test(origin.split(".").at(-1)!) ||
      handle.length > 253 || !handle.split(".").every(s => label.test(s)))
    throw new Error("Enter a site and handle, such as web:github.com/alice.");
  return { kind: "WebAttested", origin: origin.toLowerCase(), handle: handle.toLowerCase() };
}

/** No URL decoding, Unicode folding or guessing across namespaces. Never include a secret in an error. */
export function parseNameLocator(input: string): NameLocator {
  const s = input.trim();
  if (!s || s.length > 1024 || unsafe.test(input)) throw new Error("Enter a name or address without hidden characters.");
  if (s.startsWith("~")) return { kind: "LocalPetname", label: checkPetname(s.slice(1)), explicit: true };
  if (s.startsWith("secret:")) {
    const [salt, ...path] = s.slice(7).split("/");
    if (!salt || !root.test(salt)) throw new Error("A rendezvous needs a 64-digit hex secret and a path.");
    return { kind: "ScopedSecret", salt: salt.toLowerCase(), path: pathOf(path) };
  }
  if (s.startsWith("github:")) return web("github.com", s.slice(7));
  if (s.startsWith("bsky:")) {
    const account = s.slice(5);
    return web("bsky.network", account.includes(".") ? account : account + ".bsky.social");
  }
  if (s.startsWith("web:")) {
    const parts = s.slice(4).replace(/^https:\/\//i, "").split("/");
    if (parts.length !== 2) throw new Error("Use web:site/handle.");
    return web(parts[0]!, parts[1]!);
  }
  if (s.startsWith("@")) {
    const [owner, ...segments] = s.slice(1).split("/");
    if (owner && segments.length && (global.test(owner) || root.test(owner))) {
      const path = pathOf(segments);
      return { kind: "ScopedPublic", owner: owner.toLowerCase(), path, slot: slots.find(slot => slot === path.at(-1)) };
    }
    if (!segments.length && owner && /^[a-z0-9-]+\.bsky\.social$/i.test(owner)) return web("bsky.network", owner);
    if (!owner || segments.length || !global.test(owner)) throw new Error("Use 3 to 63 letters, digits or hyphens. Start and end with a letter or digit.");
    return { kind: "GlobalHandle", handle: owner.toLowerCase() };
  }
  const address = directAddress(s);
  if (address) return address;
  if (/[:/@]/.test(s)) throw new Error("Unknown locator. Prefix a local name with ~.");
  return { kind: "LocalPetname", label: checkPetname(s), explicit: false };
}

// UTS #39 confusables.txt ASCII sources, https://www.unicode.org/Public/security/latest/confusables.txt.
// Only the ASCII repertoire is covered by this table. Never use skeletons as lookup keys.
export function uts39AsciiSkeleton(text: string): string {
  return text.normalize("NFD").replace(/\p{Default_Ignorable_Code_Point}/gu, "")
    .replace(/[I1|]/g, "l").replace(/0/g, "O").replace(/m/g, "rn")
    .replace(/`/g, "'").replace(/"/g, "''").replace(/%/g, "°/₀").normalize("NFD");
}

// Apply the wallet's additional case, width, punctuation and cross-script
// refusals as well (oblivious_naming::petname_confusable_skeleton).
export function asciiSkeleton(text: string): string {
  return uts39AsciiSkeleton(text.normalize("NFKD").toLowerCase()).toLowerCase().replace(/[\p{M}\p{Default_Ignorable_Code_Point}]/gu, "")
    .replace(/[0оοø]/g, "o").replace(/[1l|іιӏ]/g, "i").replace(/[4аα]/g, "a").replace(/[3еε]/g, "e")
    .replace(/[рρ]/g, "p").replace(/[сϲ]/g, "c").replace(/[хχ]/g, "x").replace(/[уγ]/g, "y")
    .replace(/[кκ]/g, "k").replace(/м/g, "m").replace(/[тτ]/g, "t").replace(/ν/g, "v")
    .replace(/[5ѕ]/g, "s").replace(/[\s!-/:-@[-`{-~]/g, "").replace(/m/g, "rn").replace(/w/g, "vv");
}

export type EdgeName = { label: string; name: string; principal_pin: string; changes: string };
export type PhishingShadowRefusal = {
  kind: "PhishingShadowRefusal";
  source: "EdgeName" | "DirectoryName";
  match: "exact" | "confusable" | "principal";
};

const equal = (a: string, b: string) => a.toLowerCase() === b.toLowerCase();
export function shadow(pins: readonly Pin[], source: PhishingShadowRefusal["source"], label: string, owner: string): PhishingShadowRefusal | undefined {
  const skeleton = asciiSkeleton(label);
  for (const pin of pins) {
    if (pin.owner === owner) continue;
    for (const saved of [pin.petname, pin.name]) {
      if (saved === null) continue;
      if (equal(saved, label)) return { kind: "PhishingShadowRefusal", source, match: "exact" };
      if (skeleton && asciiSkeleton(saved) === skeleton) return { kind: "PhishingShadowRefusal", source, match: "confusable" };
    }
  }
}

/** A cached edge is a hint to re-read a certified record. It cannot supply an address. */
export type Route =
  | { kind: "LocalPetname" | "EdgeName"; name: string; owner: string }
  | { kind: "DirectoryName"; name: string }
  | Exclude<NameLocator, { kind: "LocalPetname" | "GlobalHandle" }>
  | PhishingShadowRefusal;

export function resolveZooko(text: string, pins: readonly Pin[], edges: readonly EdgeName[]): Route {
  const loc = parseNameLocator(text);
  if (loc.kind !== "LocalPetname" && loc.kind !== "GlobalHandle") return loc;
  const query = loc.kind === "LocalPetname" ? loc.label : loc.handle;
  const local = pins.find(p => equal(p.petname, query));
  const matches = edges.filter(e => equal(e.label, query));
  const explicit = loc.kind === "LocalPetname" && loc.explicit;
  // Explicit public lookups must check the actual directory owner. A cached
  // edge cannot vouch for it or prevent a fresh check of a stale label.
  if (loc.kind === "GlobalHandle") return { kind: "DirectoryName", name: loc.handle };
  if (!explicit) for (const e of matches) {
    const refusal = shadow(pins, "EdgeName", e.label, e.principal_pin);
    if (refusal) return refusal;
  }
  if (local) {
    if (!local.name) throw new Error("This contact has no directory handle.");
    return { kind: "LocalPetname", name: local.name, owner: local.owner };
  }
  if (explicit) throw new Error("No saved contact has that name.");
  const edge = matches[0];
  if (edge) {
    if (matches.some(e => e.principal_pin !== edge.principal_pin)) throw new Error("Several people use that label. Enter a verified handle.");
    return { kind: "EdgeName", name: edge.name, owner: edge.principal_pin };
  }
  if (!global.test(query)) throw new Error("No saved contact has that name.");
  return { kind: "DirectoryName", name: query.toLowerCase() };
}
