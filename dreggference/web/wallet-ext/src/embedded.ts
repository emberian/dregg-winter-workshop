// SPDX-License-Identifier: AGPL-3.0-or-later
// The wallet inside a page of ours, with nothing to install: `installEmbedded()` registers it and
// it signs without asking, so the page holds the key. Its seed is a test-network key in this origin's
// localStorage. When the extension is present it is used instead.
import { getWallets } from "@wallet-standard/core";
import { type SolanaSquaredWallet, type ZodaVerifier, WALLET_NAME, createWallet, register } from "./provider.ts";
import { type Request, Signer } from "./signer.ts";

const STORE = "solana2-embedded-seed/v1";
function storedSeed(): Uint8Array {
  const saved = localStorage.getItem(STORE);
  if (saved !== null) {
    if (!/^[0-9a-f]{64}$/.test(saved)) throw new Error("The embedded wallet's stored seed is damaged.");
    return Uint8Array.from(saved.match(/../g)!, x => parseInt(x, 16));
  }
  const seed = crypto.getRandomValues(new Uint8Array(32));
  localStorage.setItem(STORE, Array.from(seed, x => x.toString(16).padStart(2, "0")).join(""));
  return seed;
}

export function installEmbedded(options: { seed?: Uint8Array; approve?: (r: Request) => boolean | Promise<boolean>; zodaVerifier?: ZodaVerifier } = {}): SolanaSquaredWallet {
  const extension = getWallets().get().find(w => w.name === WALLET_NAME);
  if (extension) return extension as SolanaSquaredWallet;
  const signer = new Signer(options.seed ?? storedSeed());
  return register(createWallet({
    request: async r => {
      if (options.approve && !await options.approve(r)) throw new Error("The request was declined.");
      return signer.run(r);
    },
  }, options));
}
