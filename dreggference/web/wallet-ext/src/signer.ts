// SPDX-License-Identifier: AGPL-3.0-or-later
// The keys of one wallet and every operation on them. The extension's service worker and the
// embedded provider run this same code; only where the seed lives and who approves differ.
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha512 } from "@noble/hashes/sha2.js";
import { concatBytes, utf8ToBytes } from "@noble/hashes/utils.js";
import { ml_dsa65 } from "@noble/post-quantum/ml-dsa.js";
import { base58 } from "./base58.ts";
import { type Handover, type LegStatement, WALLET_CTX, bytes, deviceDigest, handoverDigest, legDigest } from "./ssq.ts";
import { describe, isTransactionMessage, parseTransaction } from "./transaction.ts";

/** Test networks only: the wallet signs for no other chain. */
export const CHAINS = ["solana:devnet", "solana:localnet"] as const;

export type PublicAccount = { address: string; publicKey: Uint8Array; pqPublicKey: Uint8Array; pqDevice: Uint8Array };
export type PqRequest = ({ kind: "leg" } & LegStatement) | ({ kind: "handover" } & Handover);
/** One ML-DSA-65 signature of a device over the 50-byte digest of what it approved. */
export type PqSignature = { signedDigest: Uint8Array; signature: Uint8Array; publicKey: Uint8Array; device: Uint8Array };

export type Request =
  | { method: "connect"; silent: boolean }
  | { method: "disconnect" }
  | { method: "signMessage"; address: string; message: Uint8Array }
  | { method: "signTransaction"; address: string; transaction: Uint8Array; chain?: string | undefined }
  | { method: "signPqLeg"; address: string; request: PqRequest };

const hex = (b: Uint8Array) => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");

/** What the approval window says about `r`. Throws on a request the wallet never signs. */
export function review(r: Request): { title: string; lines: string[] } {
  switch (r.method) {
    case "connect": return { title: "Connect", lines: ["Show this site your public keys"] };
    case "disconnect": return { title: "Disconnect", lines: [] };
    case "signMessage": {
      // Ed25519 has no context string: a signed message that parses as a transaction is that transaction, signed.
      if (isTransactionMessage(r.message)) throw new Error("This message is a Solana transaction. Use solana:signTransaction.");
      let text: string;
      try { text = new TextDecoder("utf-8", { fatal: true }).decode(r.message); } catch { text = "0x" + hex(r.message); }
      return { title: "Sign a message", lines: [text] };
    }
    case "signTransaction": {
      if (r.chain !== undefined && !(CHAINS as readonly string[]).includes(r.chain)) throw new Error("This wallet signs for Solana test networks only.");
      const { message } = parseTransaction(r.transaction);
      if (!message.signers.includes(r.address)) throw new Error("The transaction does not ask for this account's signature.");
      return { title: "Sign a transaction", lines: describe(message) };
    }
    case "signPqLeg": {
      const q = r.request;
      if (q.kind === "handover") {
        handoverDigest(q);
        return { title: "Hand the account to a new key", lines: ["Account " + hex(q.key), "New key " + hex(q.next), "Nonce " + q.nonce, "Instance " + hex(q.chain)] };
      }
      if (q.kind !== "leg") throw new Error("Unknown post-quantum request.");
      legDigest(q);
      return { title: "Approve a SolanaSquared leg", lines: ["Account " + hex(q.key),
        ...(q.deltas.length ? q.deltas.map(d => `${d.delta < 0n ? "Pay" : "Receive"} ${d.delta < 0n ? -d.delta : d.delta} of ${d.asset ? "asset " + d.asset : "lamports"}`) : ["Moves no asset"]),
        "Transaction " + hex(q.tx), "Nonce " + q.nonce + " · slot " + q.slot] };
    }
  }
}

export class Signer {
  readonly account: PublicAccount;
  readonly #ed: Uint8Array;
  readonly #pq: Uint8Array;

  constructor(seed: Uint8Array) {
    bytes(seed, 32, "seed");
    const derive = (label: string) => sha512(concatBytes(utf8ToBytes("solana2-wallet/v1/" + label), seed)).slice(0, 32);
    this.#ed = derive("ed25519");
    const pq = ml_dsa65.keygen(derive("ml-dsa-65"));
    this.#pq = pq.secretKey;
    const publicKey = ed25519.getPublicKey(this.#ed);
    this.account = { address: base58(publicKey), publicKey, pqPublicKey: pq.publicKey, pqDevice: deviceDigest(pq.publicKey) };
  }

  /** Carry out an approved request. */
  run(r: Request): unknown {
    if ("address" in r && r.address !== this.account.address) throw new Error("Unknown account.");
    review(r);
    switch (r.method) {
      case "connect": return [this.account];
      case "disconnect": return undefined;
      case "signMessage": return { signedMessage: r.message, signature: ed25519.sign(r.message, this.#ed) };
      case "signTransaction": {
        const { message, signed, signaturesAt } = parseTransaction(r.transaction);
        const out = r.transaction.slice();
        out.set(ed25519.sign(signed, this.#ed), signaturesAt + 64 * message.signers.indexOf(r.address));
        return { signedTransaction: out };
      }
      case "signPqLeg": {
        const signedDigest = r.request.kind === "leg" ? legDigest(r.request) : handoverDigest(r.request);
        return { signedDigest, signature: ml_dsa65.sign(signedDigest, this.#pq, { context: WALLET_CTX }),
          publicKey: this.account.pqPublicKey, device: this.account.pqDevice } satisfies PqSignature;
      }
    }
  }
}
