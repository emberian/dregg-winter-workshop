// SPDX-License-Identifier: AGPL-3.0-or-later
// Where this page's provers are: each a module for one thread, and one for as many as the browser gives. A page fetches one of the two (`webgpu-prover/run.ts`).
import { type Built } from "../webgpu-prover/run";
import artModule from "./wasm/art.wasm?url";
import artThreads from "./wasm/art.threads.wasm?url";
import credentialsModule from "./wasm/prover.credentials.wasm?url";
import credentialsThreads from "./wasm/prover.credentials.threads.wasm?url";
import escapeModule from "./wasm/escape.wasm?url";
import escapeThreads from "./wasm/escape.threads.wasm?url";
import namesModule from "./wasm/names.wasm?url";
import namesThreads from "./wasm/names.threads.wasm?url";
import proverModule from "./wasm/prover.wasm?url";
import proverThreads from "./wasm/prover.threads.wasm?url";
import moveslbc from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move/guest.words.slbc?url";
import moveslrn from "../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_move/guest.words.slrn?url";

export const moveWords = [moveslbc, moveslrn] as const;

export const provers: Record<"spends" | "credentials" | "names" | "pieces" | "escape", Built> = {
  spends: { one: proverModule, threads: proverThreads },
  credentials: { one: credentialsModule, threads: credentialsThreads },
  names: { one: namesModule, threads: namesThreads },
  pieces: { one: artModule, threads: artThreads },
  escape: { one: escapeModule, threads: escapeThreads },
};

/** Have a prover in the browser's cache before somebody waits for it, once the page has nothing else to do. Not where the user asked their browser to save data. */
export function ahead(prepare: () => Promise<void>): void {
  if ((navigator as { connection?: { saveData?: boolean } }).connection?.saveData) return;
  const get = () => { void prepare().catch(e => console.warn("Wallet prover prewarm failed", e)); };
  if ("requestIdleCallback" in globalThis) requestIdleCallback(get); else setTimeout(get, 2_000);
}
