// SPDX-License-Identifier: AGPL-3.0-or-later
// A stranger who posts bytes of a sealed entry's kind and size into the queue of a vault beside a verifier.
import { createHash } from "node:crypto";
import { ed25519 } from "@noble/curves/ed25519.js";
import { uploadTransaction } from "../wallet-ext/src/custody.ts";
import { address32, base58, hex, unhex } from "../wallet-ext/src/wire.ts";
import { getJson } from "./demo-checks.mjs";

/** Where the vault's account has the number of its next entry (`InboxSeq` of the vault's layout, as custody.test.mjs has it). */
const INBOX_SEQ = 312;
const rpc = async (net, method, ...params) => getJson(net.rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }) });

export function pda(program, ...seeds) {
  for (let bump = 255; bump >= 0; bump--) {
    const at = createHash("sha256").update(Buffer.concat([...seeds, Buffer.from([bump]), program, Buffer.from("ProgramDerivedAddress")])).digest();
    try { ed25519.Point.fromBytes(at, true); } catch { return at; }
  }
  throw new Error("No such address.");
}

/** Post `payload` as `who`, and answer with its number in the queue once Solana has it. Somebody else may take the number first. */
export async function post(net, who, payload) {
  const vault = Buffer.from(net.vault, "hex"), program = Buffer.from(net.bridge, "hex");
  for (let tries = 0; ; tries++) {
    const a = (await rpc(net, "getAccountInfo", base58(net.vault), { encoding: "base64", commitment: "confirmed" })).value;
    const seq = Buffer.from(a.data[0], "base64").subarray(INBOX_SEQ, INBOX_SEQ + 8), n = seq.readBigUInt64LE();
    const { value: { blockhash } } = await rpc(net, "getLatestBlockhash", { commitment: "confirmed" });
    const keys = [who.publicKey, vault, pda(program, Buffer.from("SSQINBOX"), vault, seq), Buffer.alloc(32), program].map(k => hex(k));
    const raw = Buffer.from(unhex(uploadTransaction(keys, address32(blockhash), payload)));
    who.sign(raw.subarray(0, -64)).copy(raw, raw.length - 64);
    try {
      const signature = await rpc(net, "sendTransaction", raw.toString("base64"), { encoding: "base64", preflightCommitment: "confirmed" });
      for (let i = 0; i < 60; i++) {
        const [s] = (await rpc(net, "getSignatureStatuses", [signature])).value;
        if (s?.err) throw new Error("Solana refused it: " + JSON.stringify(s.err));
        if (s && s.confirmationStatus !== "processed") return Number(n);
        await new Promise(r => setTimeout(r, 500));
      }
      throw new Error("Solana has not confirmed it.");
    } catch (e) { if (tries === 5) throw e; }
  }
}
