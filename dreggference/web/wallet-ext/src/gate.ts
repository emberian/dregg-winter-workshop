// SPDX-License-Identifier: AGPL-3.0-or-later
// Who may tell the wallet what: windows that ask the user, sites' permissions, and rates. No browser API is called here but through
// `Windows`, so tests/gate.test.mjs runs all of it.

export type Sender = { id?: string | undefined; url?: string | undefined; origin?: string | undefined; frameId?: number | undefined; tab?: { id?: number | undefined; windowId?: number | undefined } | undefined };
export type Windows = {
  readonly extensionId: string;
  /** The URL of one of the wallet's own pages. */
  url(path: string): string;
  /** Open a window at `url`: its id and its tab's. */
  open(url: string): Promise<{ window: number; tab: number }>;
  close(window: number): void;
};

/** The pages that ask, one a kind of decision. */
export const PAGES = { intent: "confirm-intent.html", permission: "origin-permission.html", disclosure: "disclosure-picker.html",
  unlock: "unlock.html", network: "confirm-network.html", flowWait: "confirm-intent.html" } as const;
export type Kind = keyof typeof PAGES;

/** What a window may try before it answers: a passphrase, or a choice whose reading it wants to show. */
export type Attempt = (x: unknown) => Promise<unknown>;
type Waiting = { kind: Kind; details: unknown; attempt?: Attempt | undefined; url: string; token?: string; tab?: number; window?: number;
  settle(answer: unknown): void; opened: Promise<unknown>; work?: Promise<unknown> | undefined };

export type FromWindow = { request?: unknown; token?: unknown; answer?: unknown; attempt?: unknown };

const token = () => Array.from(crypto.getRandomValues(new Uint8Array(32)), x => x.toString(16).padStart(2, "0")).join("");

/**
 * Decisions of the user, each made in its own window.
 *
 * A window's URL has an opaque number and nothing else. What it asks about, and the token its answer must carry, it gets by
 * `claim`, once. Both messages are taken only from the top frame of the very tab opened for that number, at the very URL. A
 * content script's `sender.url` is its web page's and its `sender.origin` that page's, so it is neither.
 *
 * (A page in a window has a `sender.tab` in Chrome and Firefox as a content script has, so its absence is not the test.)
 */
export class Decisions {
  readonly windows: Windows;
  readonly #waiting = new Map<string, Waiting>();
  constructor(windows: Windows) { this.windows = windows; }

  /**
   * Ask, and wait for the answer. `undefined`: the user closed the window. After a yes the window stays until `work` ends, and tells the
   * user of it. (It is for more than that: an extension with no window in sight runs at the system's lowest priority, and on a busy
   * machine a proof of a second took half a minute.)
   */
  async ask<T>(kind: Kind, details: unknown, attempt?: Attempt, work?: Promise<unknown>): Promise<T | undefined> {
    // A second question about the same thing would only bury the first.
    if (this.#waiting.size >= 8) throw new Error("Answer the wallet's open windows first.");
    const id = token(), url = this.windows.url(PAGES[kind]) + "?request=" + id;
    let opened!: (v: unknown) => void;
    const answer = new Promise<unknown>(settle => this.#waiting.set(id, { kind, details, attempt, work, url, settle, opened: new Promise(r => { opened = r; }) }));
    try {
      const at = await this.windows.open(url), w = this.#waiting.get(id)!;
      w.tab = at.tab; w.window = at.window;
      opened(undefined);
      return await answer as T | undefined;
    } finally { opened(undefined); this.#waiting.delete(id); }
  }

  /** The request `id` when `sender` is the window that was opened for it. */
  #of(id: unknown, sender: Sender): Waiting | undefined {
    const w = typeof id === "string" ? this.#waiting.get(id) : undefined;
    return w && w.tab !== undefined && sender.id === this.windows.extensionId && sender.url === w.url && sender.tab?.id === w.tab
      && sender.frameId === 0 && (sender.origin === undefined || w.url.startsWith(sender.origin + "/")) ? w : undefined;
  }

  /** What the window at `sender` is to show, and its token. A window asks once. */
  async claim(id: unknown, sender: Sender): Promise<{ kind: Kind; details: unknown; token: string }> {
    // The window may load before its tab's number is known.
    if (typeof id === "string") await this.#waiting.get(id)?.opened;
    const w = this.#of(id, sender);
    if (!w || w.token !== undefined) throw new Error("This request is no longer waiting.");
    w.token = token();
    return { kind: w.kind, details: w.details, token: w.token };
  }

  /** The request a message is about, when its window sent it and it carries the window's token. */
  #held(m: FromWindow, sender: Sender): Waiting | undefined {
    const w = this.#of(m.request, sender);
    return w && w.token !== undefined && typeof m.token === "string" && m.token === w.token ? w : undefined;
  }

  async attempt(m: FromWindow, sender: Sender): Promise<unknown> {
    const w = this.#held(m, sender);
    if (!w?.attempt) throw new Error("This request is no longer waiting.");
    return w.attempt(m.attempt);
  }

  /** Take the user's answer. Whether it was one. */
  decide(m: FromWindow, sender: Sender): boolean {
    const w = this.#held(m, sender);
    if (!w) return false;
    this.#waiting.delete(m.request as string);
    w.settle(m.answer);
    const close = () => { if (w.window !== undefined) this.windows.close(w.window); };
    if (w.work && m.answer !== undefined && m.answer !== null) w.work.then(close, close); else close();
    return true;
  }

  closed(window: number): void {
    for (const [id, w] of this.#waiting) if (w.window === window) { this.#waiting.delete(id); w.settle(undefined); }
  }

  /** Every open question is answered no. */
  dismiss(): void {
    for (const [id, w] of this.#waiting) { this.#waiting.delete(id); w.settle(undefined); if (w.window !== undefined) this.windows.close(w.window); }
  }
}

/** Whether `sender` is the top frame of the wallet's own page `page`. */
export const isOwnPage = (sender: Sender, windows: Windows, page: string) =>
  sender.id === windows.extensionId && (sender.frameId ?? 0) === 0 && sender.url?.split(/[?#]/)[0] === windows.url(page)
  && (sender.origin === undefined || windows.url(page).startsWith(sender.origin + "/"));

/** What a site may be allowed, one by one. There is no name for all of them. */
export const METHODS = ["connect", "signMessage", "signTransaction", "signPqLeg", "spendNotes", "viewNotes", "requestDisclosure", "receive", "credentials"] as const;
export type Method = (typeof METHODS)[number];
export const isMethod = (x: unknown): x is Method => (METHODS as readonly unknown[]).includes(x);
export type Permissions = Record<string, Partial<Record<Method, number>>>;
/** How long a permission lasts. */
export const LASTS = 30 * 24 * 3600 * 1000;

/** Permissions as they were stored: names the wallet does not know, `*` among them, are nothing. */
export function readPermissions(stored: unknown): Permissions {
  const out: Permissions = {};
  if (!stored || typeof stored !== "object" || Array.isArray(stored)) return out;
  for (const [origin, methods] of Object.entries(stored)) {
    if (!/^https?:\/\/[^/*]+$/.test(origin) || !methods || typeof methods !== "object" || Array.isArray(methods)) continue;
    const known = Object.entries(methods).filter(([m, t]) => isMethod(m) && Number.isSafeInteger(t));
    if (known.length) out[origin] = Object.fromEntries(known);
  }
  return out;
}
export const allowed = (p: Permissions, origin: string, method: Method, now: number) => {
  const since = Object.hasOwn(p, origin) ? p[origin]![method] : undefined;
  return since !== undefined && since <= now && now < since + LASTS;
};

/** At most `most` calls in `span` milliseconds of one tab and origin. It counts before anything is awaited. */
export class Rate {
  readonly #calls = new Map<string, number[]>();
  readonly most: number;
  readonly span: number;
  constructor(most: number, span: number) { this.most = most; this.span = span; }
  take(tab: number, origin: string, now: number): boolean {
    // A tab that goes from origin to origin is one tab still.
    return [tab + " " + origin, tab + " "].map((k, i) => this.#count(k, i ? 3 * this.most : this.most, now)).every(Boolean);
  }
  #count(key: string, most: number, now: number): boolean {
    const l = (this.#calls.get(key) ?? []).filter(t => now - t < this.span);
    const ok = l.length < most;
    if (ok) l.push(now);
    this.#calls.set(key, l);
    return ok;
  }
  forget(tab: number): void { for (const k of this.#calls.keys()) if (k.startsWith(tab + " ")) this.#calls.delete(k); }
}
