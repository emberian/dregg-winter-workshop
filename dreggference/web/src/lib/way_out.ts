// SPDX-License-Identifier: AGPL-3.0-or-later

/** Where money goes on a page that takes it. */
export type Into = "account" | "notes" | "link" | "trade";
/** What a wallet's keys are made again of. Nothing is said for certain before that is known. */
export type Keys = "code" | "passkey" | undefined;

/** To whoever is about to make a wallet whose keys a passkey makes. */
export const NEW_PASSKEY = "Most passkeys make the account’s keys, bound to this site’s origin. There is then no recovery code: keep the passkey to sign frozen-vault withdrawals here on this site, and if this site may go offline with the network, export a signed exit bundle while it is up or use a recovery-code wallet.";

/** What becomes of it when nobody runs the network any more and its vault is frozen (docs/guide/architecture.md, "What you keep when everybody is gone"). */
export function wayOut(into: Into, keys: Keys): string {
  const over = "If this network stops for good, ";
  if (into === "link") {
    return over + "an unclaimed payment link (SOL and bridged tokens) can still be withdrawn from Frozen exit in the wallet or by `solana-squared escape --link`, using a surviving follower or coded stripes.";
  }
  if (into === "trade") {
    return over + "what lies in a pool, order book, hall, market, bounty or agent — SOL or bridged tokens — has no general way out. SOL and bridged tokens in an account or private notes can leave from Frozen exit in the wallet or by `solana-squared escape`"
      + (keys === "passkey" ? " (your passkey signs directly on this origin, or exports a signed bundle for the command while this site is up)." : ".");
  }
  const what = into === "notes" ? "SOL and bridged tokens in private notes" : "SOL and bridged tokens in this account";
  if (keys === "passkey") {
    return `${over}${what} can go back to Solana directly from Frozen exit on this site with your passkey (or via a browser-exported signed bundle with \`solana-squared escape --bundle\`), using a surviving follower or coded stripes. Passkeys answer only on this site's origin.`;
  }
  if (keys === "code") {
    return `${over}${what} can go back to Solana directly from Frozen exit in the wallet, or by \`solana-squared escape --recovery-code\`, using a surviving follower or coded stripes.`;
  }
  return `${over}${what} can go back to Solana directly from Frozen exit in the wallet (passkey or recovery code) or by \`solana-squared escape\`, using a surviving follower or coded stripes.`;
}

/** Public backup follower URL configured at build time (`VITE_SOLANA2_FOLLOWER`), if the operator runs one on another machine. */
export const FOLLOWER = (((import.meta as { env?: Record<string, string | undefined> }).env?.VITE_SOLANA2_FOLLOWER) ?? "").trim().replace(/\/$/, "");

/** Where a visitor asks for the last settled records when the network's own machine is gone. */
export function followerPlace(follower = FOLLOWER): string {
  const at = follower.trim().replace(/\/$/, "");
  return at
    ? `When the network’s own machine is gone, ask the backup follower at ${at} (on another machine, holding no keys) or a follower you run yourself. You do not need to trust it: Solana checks every opening against the frozen vault root.`
    : "When the network’s own machine is gone, ask a public follower on another machine (listed in the network’s documentation when one is published) or a follower you run yourself. You do not need to trust it: Solana checks every opening against the frozen vault root.";
}

/** Copyable `solana-squared escape` command against a follower (`--from`). */
export function escapeCommand(kind: "code" | "notes" | "signer", opts: { address?: string | undefined; follower?: string | undefined } = {}): string {
  const from = opts.follower?.trim().replace(/\/$/, "") || FOLLOWER || "<follower URL>";
  const address = opts.address?.trim() || "<your account>";
  if (kind === "notes") {
    return `solana-squared escape --manifest devnet.toml --payer-key solana.json --notes --recovery-code code.txt --to <your Solana address> --from ${from}`;
  }
  if (kind === "signer") {
    return `solana-squared escape --manifest devnet.toml --payer-key solana.json --address ${address} --signer-key owner.json --to <your Solana address> --from ${from}`;
  }
  return `solana-squared escape --manifest devnet.toml --payer-key solana.json --address ${address} --to <your Solana address> --recovery-code code.txt --from ${from}`;
}
