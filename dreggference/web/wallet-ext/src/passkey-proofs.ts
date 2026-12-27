// SPDX-License-Identifier: AGPL-3.0-or-later
import { keccak_256 } from "@noble/hashes/sha3.js";
import type { AuthorityRegistration, SignedAssertion } from "./passkey.ts";
import { authenticatorRp, relyingParty } from "./passkey.ts";
import { browserKey, openText, sealText, type Closed } from "./vault.ts";
import type { Store } from "./wallet.ts";
import { concat, hex, unhex } from "./wire.ts";

export type Delegation = { publicKey: Uint8Array; epoch: bigint; channel: Uint8Array; spendCap: bigint; expiry: bigint };
type Exports = { memory: WebAssembly.Memory; pz_alloc(n: number): number; pz_free(p: number, n: number): void;
  pz_result_ptr(): number; pz_result_len(): number } & Record<string, (p: number, n: number) => number>;
const text = (s: string) => new TextEncoder().encode(s);
const fresh = () => crypto.getRandomValues(new Uint8Array(32));
const u32 = (n: number) => { const b = new Uint8Array(4); new DataView(b.buffer).setUint32(0, n, true); return b; };
const u64 = (n: bigint) => {
  if (n < 0n || n >= 1n << 64n) throw new Error("Delegation field is outside uint64.");
  const b = new Uint8Array(8); new DataView(b.buffer).setBigUint64(0, n, true); return b;
};
const frame = (...fields: Uint8Array[]) => concat(fields.flatMap(b => [u32(b.length), b]));

export class PasskeyProofs {
  #module: Promise<WebAssembly.Module> | undefined;
  private readonly url: string;
  private readonly store: Store;
  private readonly sign: (id: Uint8Array, challenge: Uint8Array) => Promise<SignedAssertion>;
  constructor(url: string, store: Store, sign: (id: Uint8Array, challenge: Uint8Array) => Promise<SignedAssertion>) {
    this.url = url; this.store = store; this.sign = sign;
  }
  async #instance() {
    const m = this.#module ??= WebAssembly.compileStreaming(fetch(this.url)).catch(e => { this.#module = undefined; throw e; });
    const x = (await WebAssembly.instantiate(await m, {})).exports as unknown as Exports;
    return (name: string, ...fields: Uint8Array[]) => {
      const bytes = frame(...fields), p = x.pz_alloc(bytes.length);
      let trapped = false;
      try {
        new Uint8Array(x.memory.buffer, p, bytes.length).set(bytes);
        let status: number;
        try { status = x[name]!(p, bytes.length); }
        catch (e) {
          trapped = true;
          const hint = new Uint8Array(x.memory.buffer, x.pz_result_ptr(), Math.min(512, x.pz_result_len()));
          const message = new TextDecoder().decode(hint);
          throw new Error(name + ": " + (message.startsWith("panic:") ? message : String(e)));
        }
        const answer = new Uint8Array(x.memory.buffer, x.pz_result_ptr(), x.pz_result_len()).slice();
        if (status !== 0) throw new Error(new TextDecoder().decode(answer) || "The passkey proof was refused.");
        return answer;
      } finally { if (!trapped) x.pz_free(p, bytes.length); bytes.fill(0); }
    };
  }

  async enroll({ id, xy }: AuthorityRegistration): Promise<Uint8Array> {
    if (xy.length !== 64 || !id.length || id.length > 1023) throw new Error("Invalid authority registration.");
    const call = await this.#instance(), blind = fresh();
    try {
      const commitment = call("register_credential_commitment", xy.slice(0, 32), xy.slice(32), blind).slice(77);
      const slot = "authority/" + hex(commitment);
      await this.store.set(slot, await sealText(await browserKey(), slot, JSON.stringify([hex(id), hex(xy), hex(blind)])));
      return commitment;
    } finally { blind.fill(0); }
  }

  async approve(commitment: Uint8Array, intent: Uint8Array | Delegation): Promise<Uint8Array> {
    const slot = "authority/" + hex(commitment), kept = await this.store.get(slot) as Closed | undefined;
    if (!kept) throw new Error("This browser has no such passkey authority.");
    const [id, xy, blind] = (JSON.parse(await openText(await browserKey(), slot, kept)) as [string, string, string]).map(unhex);
    if (!id || xy?.length !== 64 || blind?.length !== 32) throw new Error("Invalid stored authority.");
    const call = await this.#instance();
    let scoped: Uint8Array | undefined;
    try {
      const rp = text(authenticatorRp(relyingParty())), origin = text(location.origin);
      const channel = intent instanceof Uint8Array ? undefined : [intent.publicKey, u64(intent.epoch), intent.channel, u64(intent.spendCap), u64(intent.expiry)];
      if (intent instanceof Uint8Array && intent.length !== 50) throw new Error("A turn digest is 50 bytes.");
      const challenge = intent instanceof Uint8Array ? keccak_256(concat([text("wallet-authority/zk-passkey-turn/v1"), intent])) : call("delegation_challenge_for", ...channel!);
      if (channel) scoped = call("derive_channel_commitment", xy.slice(0, 32), xy.slice(32), blind, ...channel);
      const held = scoped?.subarray(32) ?? commitment;
      const assertion = await this.sign(id, challenge);
      const tier = Uint8Array.of(1), uv = Uint8Array.of(1), count = u32(0), length = u32(assertion.json.length);
      const proof = call("prove_webauthn_assertion", tier, rp, origin, challenge, xy, assertion.auth, assertion.json, assertion.signature, fresh(), scoped?.subarray(0, 32) ?? blind, uv, count);
      if (channel) {
        const bundle = call("delegation_bundle_pack", tier, rp, origin, held, uv, count, length, ...channel, proof, new Uint8Array());
        call("delegation_bundle_verify", bundle);
        return bundle;
      }
      call("verify_webauthn_proof", tier, rp, origin, challenge, held, uv, count, length, proof);
      return concat([frame(rp, origin), count, length, frame(proof)]);
    } finally { blind.fill(0); scoped?.fill(0); }
  }
}
