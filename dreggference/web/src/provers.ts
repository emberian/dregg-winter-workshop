// SPDX-License-Identifier: AGPL-3.0-or-later
// Where this page's provers are: each a module for one thread, and one for as many as the browser gives. A page fetches one of the two (`webgpu-prover/run.ts`).
import { type Built, urlOf } from "../webgpu-prover/run";
import artModule from "./wasm/art.wasm?url";
import artThreads from "./wasm/art.threads.wasm?url";
import namesModule from "./wasm/names.wasm?url";
import namesThreads from "./wasm/names.threads.wasm?url";
import proverModule from "./wasm/prover.wasm?url";
import proverThreads from "./wasm/prover.threads.wasm?url";

export const provers: Record<"spends" | "names" | "pieces", Built> = {
  spends: { one: proverModule, threads: proverThreads }, names: { one: namesModule, threads: namesThreads }, pieces: { one: artModule, threads: artThreads },
};

/** Have a prover in the browser's cache before somebody waits for it, once the page has nothing else to do. Not where the user asked their browser to save data. */
export function ahead(which: keyof typeof provers): void {
  if ((navigator as { connection?: { saveData?: boolean } }).connection?.saveData) return;
  const get = () => { fetch(urlOf(provers[which]), { priority: "low" }).then(r => r.arrayBuffer()).catch(() => {}); };
  if ("requestIdleCallback" in globalThis) requestIdleCallback(get); else setTimeout(get, 2_000);
}
