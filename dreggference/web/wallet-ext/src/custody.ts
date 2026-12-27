// SPDX-License-Identifier: AGPL-3.0-or-later
// Direct Solana custody, including when the sequencer cannot serve a request.
// All keys are 32-byte lower-case hex. All amounts are in the smallest unit.
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import type { Party, Payer } from "./ledger.ts";
import type { Network } from "./wallet.ts";
import { type L1Snapshot, behindRelays, type NodeBatch, Node, Solana, Unanswered, Unconfirmed, U64, actionJson, type Receipt } from "./node.ts";
import { address32, base58, concat, encode, hex, unhex } from "./wire.ts";

export type VaultHead = {
  epoch: string; epochEncKeyHash: string; inboxSeq: string; consumedSeq: string; batchSeq: string;
  frozen: boolean; stateRoot: string; decider: string; inbox: string; outbox: string;
};
export type Enqueued = { inboxSeq: string; inbox: string; signature: string; parts?: Enqueued[] };
/** Keep these exact encrypted bytes in memory for a retry. Check the last
 * attempted inbox position first if the RPC response was lost. */
export class InterruptedForce extends Unconfirmed {
  readonly confirmed: readonly Enqueued[];
  readonly attempted: string | undefined;
  readonly resume: () => Promise<Enqueued>;
  constructor(records: Enqueued[], attempted: string | undefined, reason: unknown, resume: () => Promise<Enqueued>) {
    super(records.length + " of 3 entries confirmed." + (attempted ? " Check inbox entry " + attempted + " before resuming." : "") +
      " " + String(reason));
    this.confirmed = records.slice();
    this.attempted = attempted;
    this.resume = resume;
  }
}

export type LeaseUpload = { id: string; parts: string[] };
export type LeaseTerms = { treasury: string; lamports: bigint; slots: bigint };

/** Validate the complete paid upload before requesting any L1 signature. */
function leaseParts(upload: LeaseUpload, paid = true): Uint8Array[] {
  const bad = new Error("Invalid directory lease upload.");
  if (!upload || !Array.isArray(upload.parts) || upload.parts.length < 2 || upload.parts.length > 65) throw bad;
  const text = (s: string) => new TextEncoder().encode(s);
  const hash = (tag: string, ...data: Uint8Array[]) => turboshake256(concat([text(tag), ...data]), { D: 0x1f, dkLen: 32 });
  const all = upload.parts.map(p => {
    if (!p || p.length > 5120) throw bad;
    return unhex(p);
  });
  const [manifest, ...parts] = all;
  if (!manifest || manifest.length !== 8 + 32 * parts.length || hex(manifest.subarray(0, 8)) !== hex(text(paid ? "DRGNFRM2" : "DRGNFRM1")) ||
      hex(hash("DRGNAME/UPLOAD/v1", manifest)) !== upload.id) throw bad;
  const prefix = hex(text("DRGNFRP1")) + upload.id;
  parts.forEach((part, i) => {
    const body = part.subarray(42), index = Uint8Array.of(i, 0);
    if (!body.length || (i + 1 < parts.length && part.length !== 2560) ||
        hex(part.subarray(0, 42)) !== prefix + hex(index) ||
        hex(hash("DRGNAME/UPLOAD-PART/v1", index, body)) !== hex(manifest.subarray(8 + 32 * i, 40 + 32 * i))) throw bad;
  });
  if (hex(parts[0]!.subarray(42, 50)) !== hex(text("DRGNAM02"))) throw bad;
  return all;
}

/** Match the entire signed operation and the public header to the worker
 * result and the terms the user reviewed, before saving or funding it.
 * The handle is private and is matched to the approved job inside WASM. */
export function checkLeaseOperation(upload: LeaseUpload, signed: {
  record: string; signature: string; nameKey: string; principalPin: string;
}, slot: bigint, expiry: bigint) {
  const parts = leaseParts(upload), fail = new Error("The upload does not contain the approved registration.");
  const op = new TextDecoder("utf-8",{ fatal:true }).decode(concat(parts.slice(1).map(p => p.subarray(42))).subarray(8));
  const { attestation } = JSON.parse(op) as { attestation: unknown };
  const { record, signature } = signed;
  if (typeof attestation !== "string" || !/^[0-9a-f]+$/.test(attestation) ||
      op !== JSON.stringify({ op:"register",record,signature,attestation })) throw fail;
  const header = unhex(record), r = new DataView(header.buffer, header.byteOffset, header.byteLength);
  if (header.length < 340 || header[0] !== 1 || header[1] !== 2 || r.getBigUint64(4,true) !== slot ||
      hex(header.subarray(12,62)) !== signed.nameKey || r.getBigUint64(62,true) !== 1n ||
      r.getBigUint64(70,true) !== expiry || hex(header.subarray(78,110)) !== signed.principalPin) throw fail;
}

/** Unpaid v2 fallback. Order matches the Rust tagged Op::Register and
 * forced::upload encodings. A paid manifest has a different domain. */
export function registrationUpload(record: string, signature: string, attestation: string | null): LeaseUpload {
  const text = (s: string) => new TextEncoder().encode(s);
  const raw = text("DRGNAM02" + JSON.stringify({ op: "register", record, signature, attestation }));
  if (raw.length > 64 * 2518) throw new Error("This registration exceeds the Solana inbox upload limit.");
  const hash = (tag: string, ...data: Uint8Array[]) => turboshake256(concat([text(tag),...data]), { D: 31, dkLen: 32 });
  const bodies = Array.from({ length: Math.ceil(raw.length / 2518) }, (_,i) => raw.subarray(2518*i,2518*(i+1)));
  const manifest = concat([text("DRGNFRM1"),...bodies.map((b,i) => hash("DRGNAME/UPLOAD-PART/v1",Uint8Array.of(i,0),b))]);
  const id = hash("DRGNAME/UPLOAD/v1",manifest);
  return { id:hex(id), parts:[hex(manifest),...bodies.map((b,i) => hex(concat([text("DRGNFRP1"),id,Uint8Array.of(i,0),b])))] };
}

/** Single-signer Solana v1 ENQUEUE. Same header and account order as
 * bridge_vault::encode_enqueue_v3_header and enqueue_sol_v3_accounts.
 * Only an explicit external payer signs these raw directory packets. */
function leaseTransaction(keys: string[], blockhash: string, treasury: string, amount: bigint, payload: Uint8Array) {
  if (keys.length !== 5 || new Set(keys).size !== 5 ||
      [...keys, blockhash, treasury].some(k => !/^[0-9a-f]{64}$/.test(k))) throw new Error("Invalid lease account.");
  const data = new Uint8Array(113 + payload.length);
  data[0] = 2; // OP_ENQUEUE, native mint, zero decimals
  new DataView(data.buffer).setBigUint64(33, amount, true);
  data.set(unhex(keys[0]!), 41); // refundable rent
  data.set(unhex(treasury), 73);
  data[105] = 3; // KIND_SEAL
  data.set(payload, 113);
  const limits = new Uint8Array(8), v = new DataView(limits.buffer);
  v.setUint32(0, 1_400_000, true);
  v.setUint32(4, 64 << 20, true);
  return hex(concat([
    Uint8Array.of(0x81, 1, 0, 2, 12, 0, 0, 0), unhex(blockhash), Uint8Array.of(1, 5), ...keys.map(unhex),
    limits, Uint8Array.of(4, 4, data.length & 255, data.length >> 8, 0, 1, 2, 3), data, new Uint8Array(64),
  ]));
}

export type ExitProof = {
  batch: bigint; index: bigint; amount: bigint; recipient: string; mint?: string;
  /** From leaf to root, exactly eleven 32-byte hashes. */
  siblings: readonly string[];
};
type Reader = Pick<Party, "account" | "network" | "core" | "approve">;
type Snapshot = { data: Uint8Array; head: VaultHead; window: L1Snapshot | undefined };

/** Verify the exact window before reading any amount, bitmap or absence from it. */
export async function verifiedWindow(wallet: Pick<Reader, "core">, n: Network, node: Node): Promise<L1Snapshot> {
  const s = await node.l1();
  const rows = (rs: L1Snapshot["records"]) => rs.map(r => ({ seq: r.seq, dataHex: r.data_hex }));
  const window = { settled: s.settled, from: s.from, vaultHex: s.vault_hex, lightHex: s.light_hex, witnessHex: s.witness_hex,
    inbox: rows(s.inbox), records: rows(s.records) };
  wallet.core.call({ snapshot: { anchor: n.anchor, vault: n.vault, now: String(Math.floor(Date.now() / 1000)), window } });
  return s;
}
/** The account of a vault that settles by proofs, `VAULT_V3_LEN` of the wire. No other vault is so long. */
export const CLEAN_VAULT_BYTES = 424;
const SOL = "00".repeat(32);
const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const TOKEN_2022 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";

const tag = (text: string) => new TextEncoder().encode(text);
const le = (x: bigint) => {
  if (x < 0n || x > 0xffffffffffffffffn) throw new Error("Not an unsigned 64-bit integer.");
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, x, true);
  return b;
};

// The compact wire understood by book::forced_action. Keep the signature
// intact, including the optional expiry of an exit. Never round a ledger word.
export function oneTimeAction(a: Record<string, unknown>): Uint8Array | undefined {
  const order = a.kind === "fission_order" && a.signer_pubkey_hex === "";
  const exit = a.kind === "transfer_or_exit" && a.exit_recipient_hex != null && a.signer_pubkey_hex == null &&
    a.to == null && a.to_new_commitment == null && a.to_new_vk == null;
  if (!order && !exit) return;
  const bad = new Error("Expected a complete one-time order or exit.");
  function word(n: unknown) {
    if (n instanceof U64) return le(n.n);
    if (typeof n === "number" && Number.isSafeInteger(n)) return le(BigInt(n));
    throw bad;
  }
  function root(r: unknown) {
    if (!Array.isArray(r) || r.length !== 4) throw bad;
    return concat([word(r[0]), word(r[1]), word(r[2]), word(r[3])]);
  }
  const auth = order ? a.signature_hex : a.auth_hex;
  if (typeof auth !== "string" || !(auth.length === 8880 || (exit && auth.length === 8896))) throw bad;
  const sig = unhex(auth), v = new DataView(sig.buffer, sig.byteOffset, sig.byteLength);
  if (v.getUint32(16, true) !== 128 || v.getUint32(4116, true) !== 10) throw bad;
  if (order) {
    if (typeof a.sell !== "boolean") throw bad;
    return concat([Uint8Array.of(1, 1), root(a.owner_key), Uint8Array.of(+a.sell),
      word(a.amount), word(a.least), word(a.fee), word(a.until), sig]);
  }
  if (typeof a.exit_recipient_hex !== "string" || a.exit_recipient_hex.length !== 64) throw bad;
  return concat([Uint8Array.of(1, sig.length === 4440 ? 2 : 3), root(a.salt), root(a.from),
    root(a.from_new_commitment), unhex(a.exit_recipient_hex), word(a.lamports), word(a.asset),
    word(a.token_amount), word(a.fee), sig]);
}

/** The first byte of an exit's kind says that it is tokens, and the second has the mint's decimals (`ledger_run::TOKEN`). */
const isToken = (e: { kind: number }) => (e.kind & 0xff) === 5;

/** Convert the node's published native exits to the V3 tree. A call can be a
 * sibling of a value exit. Only the supplied value is claimed, after WASM
 * checks the path against Solana. Empty subtrees are shared at each level. */
export function nativeExitProof(vault: string, batch: bigint, exits: NodeBatch["exits"], index: number): ExitProof {
  const x = exits[index];
  if (!x || x.kind === 1 || isToken(x) || exits.length > 2048) throw new Error("No native value exit at this index.");
  const settler = hex(tag("SSQ exit to whoever settled this"));
  const to = (e: typeof x) => e.kind === 0 && e.recipient_hex === settler ? "ff".repeat(32) : e.recipient_hex;
  const leaf = concat([tag("SSQEXIT3"), unhex(vault)]), zero = unhex(SOL);
  const leafOf = (i: number, mint: Uint8Array, amount: bigint, decimals: bigint, to: Uint8Array, call: Uint8Array) => keccak_256(concat([leaf, le(BigInt(i)), mint, le(amount), le(decimals), to, call]));
  let layer = exits.map((e, i) => {
    // l1_clean::leaves: tokens leave from their mint's reserve, to whom their entry named.
    if (isToken(e)) return leafOf(i, unhex(e.what_hex), BigInt(e.tokens!), BigInt(e.kind >> 8), unhex(e.recipient_hex), zero);
    // Every other but a call is lamports, returned entries included.
    return leafOf(i, zero, BigInt(e.lamports), 0n, unhex(to(e)), e.kind === 1 ? unhex(e.what_hex) : zero);
  });
  const node = tag("SSQENOD3"), parent = (a: Uint8Array, b: Uint8Array) => keccak_256(concat([node, a, b]));
  const siblings = [];
  let empty = zero;
  for (let d = 0; d < 11; d++) {
    siblings.push(hex(layer[(index >> d) ^ 1] ?? empty));
    const next = [];
    for (let i = 0; i < layer.length; i += 2) next.push(parent(layer[i]!, layer[i + 1] ?? empty));
    layer = next;
    empty = parent(empty, empty);
  }
  return { batch, index: BigInt(index), recipient: to(x), amount: BigInt(x.lamports), siblings };
}

/** A client for one pinned vault. The program checks the accounts again on execution. */
export class CleanVault {
  readonly #wallet: Reader;
  readonly #network: Network;
  readonly #rpc: Solana;
  readonly #pins: { bridge: string; vault: string };

  constructor(wallet: Reader, network: Network) {
    this.#wallet = wallet;
    this.#network = network;
    // Do not ask the refusing sequencer to supply the vault's encryption key
    // or forward the transaction. Preserve the wallet's local relay policy.
    const local = ["localhost", "127.0.0.1", "[::1]"].includes(new URL(network.sequencer).hostname);
    this.#rpc = new Solana(network.rpc, local ? network.sequencer : undefined);
    this.#pins = { bridge: network.bridge, vault: network.vault };
  }

  async #account(key: string, owner: string): Promise<Uint8Array> {
    const a = await this.#rpc.account(base58(key));
    if (!a || address32(a.owner) !== owner) throw new Error("Missing Solana account or wrong owner for " + base58(key));
    return a.data;
  }

  async #read(seq?: bigint): Promise<Snapshot> {
    const n = this.#network;
    const window = await behindRelays(n.sequencer) ? await verifiedWindow(this.#wallet, n, new Node(n.sequencer)) : undefined;
    const data = window ? unhex(window.vault_hex) : await this.#account(this.#pins.vault, this.#pins.bridge);
    const head = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq } }, data);
    return { data, head, window };
  }

  async #record(s: Snapshot, seq: bigint, kind: "inbox" | "outbox", optional = false): Promise<Uint8Array | undefined> {
    if (!s.window) {
      const a = await this.#rpc.account(base58(s.head[kind]));
      if (a && address32(a.owner) !== this.#pins.bridge) throw new Error("Wrong owner for the " + kind + ".");
      if (!a && !optional) throw new Error("Missing " + kind + " record.");
      return a?.data;
    }
    const input = kind === "inbox", end = BigInt(input ? s.head.inboxSeq : s.head.batchSeq);
    if (seq < 0n || seq >= end || seq < (input ? end - 35n : BigInt(s.window.from))) throw new Error("Record outside the verified L1 window.");
    const r = (input ? s.window.inbox : s.window.records).find(r => BigInt(r.seq) === seq);
    if (!r && !optional) throw new Error("Missing " + kind + " record.");
    return r && unhex(r.data_hex);
  }

  /** Return the next inbox PDA or look up both record addresses at a specific sequence. */
  async head(seq?: bigint): Promise<VaultHead> { return (await this.#read(seq)).head; }

  async #asset(mint: string) {
    if (mint === SOL) return { decimals: 0, token2022: false };
    const a = await this.#rpc.account(base58(mint));
    if (!a || (a.owner !== TOKEN && a.owner !== TOKEN_2022) || a.data.length < 82 || a.data[45] !== 1) throw new Error("Invalid SPL mint.");
    return { decimals: a.data[44]!, token2022: a.owner === TOKEN_2022 };
  }

  async #send(s: Snapshot, operation: object, token2022 = false, tokenAccount?: string, by?: Payer): Promise<string> {
    const blockhash = address32(await this.#rpc.blockhash()), w = this.#wallet, n = await w.network();
    if (n?.vault !== this.#pins.vault || n.bridge !== this.#pins.bridge || n.rpc !== this.#network.rpc) throw new Error("The pinned vault changed.");
    const custody = encode({ vault: s.data, operation, blockhash, token2022, tokenAccount });
    const me = by?.publicKey ?? w.account?.publicKey;
    if (!me) throw new Error("The wallet is locked.");
    const transaction = w.core.call<string>({ vaultTransaction: { pins: this.#pins, custody, me } });
    const signed = by ? await by.sign(transaction) : (await w.approve({ custody })).signedTransaction;
    if (typeof signed !== "string") throw new Error("The wallet did not sign.");
    const at = transaction.startsWith("81") ? transaction.length - 128 : 2;
    if (signed.length !== transaction.length || signed.slice(0, at) !== transaction.slice(0, at) ||
        signed.slice(at + 128) !== transaction.slice(at + 128)) throw new Error("The signed transaction changed.");
    return this.#rpc.send(unhex(signed));
  }

  async #enqueue(start: Snapshot, operation: object, token2022 = false, source?: string, by?: Payer, before?: (s: Snapshot) => void): Promise<Enqueued> {
    let s = start;
    for (let tries = 1; ; tries++) {
      const { inboxSeq, inbox } = s.head;
      before?.(s);
      try {
        return { inboxSeq, inbox, signature: await this.#send(s, operation, token2022, source, by) };
      } catch (e) {
        // A missing response could mean it landed. Only a definite refusal and a
        // moved PDA permit a new signature. Never reseal for a different epoch.
        if (tries === 3 || e instanceof Unanswered || !(e instanceof Error) || !/^Solana(:| refused)/.test(e.message)) throw e;
        s = await this.#read();
        if (BigInt(s.head.inboxSeq) <= BigInt(inboxSeq)) throw e;
      }
    }
  }

  /** Deposit SOL or SPL tokens. The wallet funds the first reserve, if needed. */
  async deposit(to: string, amount: bigint, mint = SOL, source?: string, by?: Payer): Promise<Enqueued> {
    const { decimals, token2022 } = await this.#asset(mint);
    return this.#enqueue(await this.#read(), { deposit: { to, amount, mint, decimals } }, token2022, source, by);
  }

  /** Pay only on the manifest. A lost answer must not trigger another
   * payment. The owner keeps the signed parts to reconcile the inbox. */
  async enqueueLease(upload: LeaseUpload, terms: LeaseTerms, payer: Payer,
                     approval?: { assertCurrent?(): void; refresh(): Promise<void>; beforeFirst?(inboxSeq: string): Promise<void>; confirmed?(next: number, entry: Enqueued): Promise<void> }): Promise<Enqueued> {
    if (terms.lamports <= 0n || terms.lamports > 0xffffffffffffffffn || terms.treasury === SOL) throw new Error("Invalid lease terms.");
    return this.#directory(upload,leaseParts(upload),terms.treasury,terms.lamports,payer,approval);
  }

  async enqueueRegistration(upload: LeaseUpload, payer: Payer, current: () => void): Promise<Enqueued> {
    return this.#directory(upload,leaseParts(upload,false),payer.publicKey,0n,payer,{assertCurrent:current,refresh:async () => {}});
  }

  /** Check vault inbox entries for a paid manifest and any data parts
   * already on Solana, so recovery can resume without paying the lease again.
   * When `fromSeq` is saved before the paying send, the manifest PDA at that
   * exact sequence is checked directly even after many later inbox entries. */
  async leaseProgress(upload: LeaseUpload, fromSeq?: bigint): Promise<{
    next: number; manifestSeq?: string; absent?: boolean; consumed?: boolean; outsideWindow?: boolean;
  }> {
    const parts = leaseParts(upload);
    const s = await this.#read();
    const end = BigInt(s.head.inboxSeq);
    const consumed = BigInt(s.head.consumedSeq ?? "0");
    if (end === 0n) return { next: 0 };
    const seedHex = hex(tag("SSQINBOX"));
    const byPayload = new Map<string, number>();
    parts.forEach((p, idx) => byPayload.set(hex(p), idx));
    const readEntry = async (seq: bigint): Promise<{ present: boolean; match?: number | undefined }> => {
      const head = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq } }, s.data);
      const rec = await this.#record({ ...s, head }, seq, "inbox", true);
      if (!rec) return { present: false };
      if (rec.length < 200 || hex(rec.subarray(0, 8)) !== seedHex) return { present: true };
      return { present: true, match: byPayload.get(hex(rec.subarray(200))) };
    };
    const seen = new Set<number>();
    const maxScan = s.window ? 35n : 64n;
    const floor = end > maxScan ? end - maxScan : 0n;
    let manifestSeq: string | undefined;
    let wasConsumed = false;
    if (fromSeq !== undefined) {
      if (fromSeq < 0n || fromSeq >= end) return { next: 0 };
      if (s.window && fromSeq < floor) return { next: 0, outsideWindow: true, ...(fromSeq < consumed ? { consumed: true } : {}) };
      const first = await readEntry(fromSeq);
      if (first.match === 0) {
        manifestSeq = String(fromSeq);
        seen.add(0);
      } else if (first.present) {
        return { next: 0, absent: true };
      } else if (fromSeq < consumed) {
        manifestSeq = String(fromSeq);
        seen.add(0);
        wasConsumed = true;
      } else {
        return { next: 0 };
      }
      const nearEnd = fromSeq + 65n < end ? fromSeq + 65n : end;
      for (let seq = fromSeq + 1n; seq < nearEnd; seq++) {
        const m = (await readEntry(seq)).match;
        if (m !== undefined) seen.add(m);
      }
      if (seen.size < parts.length && end > nearEnd) {
        const tailStart = floor > nearEnd ? floor : nearEnd;
        for (let seq = tailStart; seq < end; seq++) {
          const m = (await readEntry(seq)).match;
          if (m !== undefined) seen.add(m);
        }
      }
    } else {
      for (let seq = end - 1n; seq >= floor; seq--) {
        const match = (await readEntry(seq)).match;
        if (match === undefined) continue;
        seen.add(match);
        if (match === 0) {
          manifestSeq = String(seq);
          break;
        }
      }
    }
    if (manifestSeq === undefined) return { next: 0 };
    let next = 1;
    while (next < parts.length && seen.has(next)) next++;
    return { next, manifestSeq, ...(wasConsumed ? { consumed: true } : {}) };
  }

  /** Recovery cannot send a manifest or pay a lease, even if the saved
   * cursor was damaged. Already accepted data parts are idempotent. */
  async resumeLease(upload: LeaseUpload, next: number, treasury: string, payer: Payer, current: () => void,
      confirmed: (next: number, entry: Enqueued) => Promise<void>): Promise<Enqueued> {
    if (!Number.isSafeInteger(next) || next < 1 || next >= upload.parts.length) throw new Error("No lease data to resume.");
    return this.#directory(upload,leaseParts(upload).slice(next),treasury,0n,payer,{
      assertCurrent:current, refresh:async () => {}, confirmed:(n,e) => confirmed(next+n,e),
    });
  }

  async #directory(upload: LeaseUpload, parts: Uint8Array[], treasury: string, lamports: bigint, payer: Payer,
      approval?: { assertCurrent?(): void; refresh(): Promise<void>; beforeFirst?(inboxSeq: string): Promise<void>; confirmed?(next: number, entry: Enqueued): Promise<void> }): Promise<Enqueued> {
    const from = payer.publicKey;
    const check = (n: Network | undefined | null) => {
      approval?.assertCurrent?.();
      if (n?.vault !== this.#pins.vault || n.bridge !== this.#pins.bridge || n.rpc !== this.#network.rpc ||
          n.instance !== this.#network.instance || from !== payer.publicKey)
        throw new Error("Changed vault or payer.");
      return n;
    };
    let last: Enqueued | undefined;
    approval?.assertCurrent?.();
    await approval?.refresh();
    const packet = (n: Network, inbox: string, hash: string, i: number) =>
      leaseTransaction([from, n.vault, inbox, SOL, n.bridge], hash, treasury, i ? 0n : lamports, parts[i]!);
    const checked = (message: string, signed: string) => {
      if (signed.length !== message.length || signed.slice(0, -128) !== message.slice(0, -128))
        throw new Error("The signed lease transaction changed.");
      return unhex(signed);
    };
    // Request all signatures together where the wallet supports it. Derive
    // each successive inbox PDA in the pinned light client. Validate every
    // returned message before sending even the one that carries the fee.
    let batch: { first: bigint; txs: Uint8Array[] } | undefined;
    if (payer.signAll) {
      const { data, head } = await this.#read();
      if (head.frozen) throw new Error("Frozen vault.");
      const first = BigInt(head.inboxSeq), hash = address32(await this.#rpc.blockhash());
      const n = check(await this.#wallet.network());
      const messages = parts.map((_, i) => {
        const { inbox } = this.#wallet.core.call<VaultHead>({ vaultV3: { pins: this.#pins, seq: first + BigInt(i) } }, data);
        return packet(n, inbox, hash, i);
      });
      const signed = await payer.signAll([...messages]);
      if (signed.length !== messages.length) throw new Error("The payer did not sign the complete upload.");
      batch = { first, txs: messages.map((m,i) => checked(m,signed[i]!)) };
    }
    for (const [i] of parts.entries()) {
      try {
        const { head } = await this.#read();
        const n = check(await this.#wallet.network());
        if (head.frozen) throw new Error("Frozen vault.");
        let tx: Uint8Array;
        if (batch && BigInt(head.inboxSeq) === batch.first + BigInt(i)) tx = batch.txs[i]!;
        else {
          // Another depositor can take a position while the payer signs.
          // Never ask for a second paid signature on an ambiguous attempt.
          if (batch && !i) throw new Error("The inbox advanced before payment. Review the lease again.");
          const message = packet(n, head.inbox, address32(await this.#rpc.blockhash()), i);
          tx = checked(message, await payer.sign(message));
        }
        // Only the manifest pays. Subsequent parts must remain recoverable
        // even if the sequencer stops answering after the payment.
        if (i === 0) await approval?.refresh();
        check(await this.#wallet.network());
        if (i === 0) await approval?.beforeFirst?.(head.inboxSeq);
        let signature;
        try { signature = await this.#rpc.send(tx); }
        catch { throw new Unconfirmed("Check the directory upload " + upload.id + " at inbox entry " + head.inboxSeq + "."); }
        last = { inbox: head.inbox, inboxSeq: head.inboxSeq, signature };
        await approval?.confirmed?.(i+1,last);
      } catch (e) {
        if (last && !(e instanceof Unconfirmed)) throw new Unconfirmed("Part of the upload landed. Reconcile upload " + upload.id + " before sending part " + i + ".");
        throw e;
      }
    }
    return last!;
  }

  /** Already signed JSON, a SealedPayload, or a compact one-time action.
   * For a detached body the receipt is for the final (executable) entry. */
  async force(plaintext: Uint8Array, key = this.#network.l1EpochKey): Promise<Enqueued> {
    if (!key) throw new Error("This network has no L1 epoch public key.");
    const detached = plaintext[0] === 1 && ((plaintext[1] === 1 && plaintext.length === 4507) ||
      (plaintext[1] === 2 && plaintext.length === 4602) || (plaintext[1] === 3 && plaintext.length === 4610));
    if (!plaintext.length || (!detached && plaintext.length > 568)) throw new Error("A forced action must fit in 568 bytes.");
    const message = plaintext.slice();
    const s = await this.#read(), random = crypto.getRandomValues(new Uint8Array(32));
    let envelope: string;
    try { envelope = this.#wallet.core.call<string>({ sealL1: { pins: this.#pins, key, plaintext: message, random } }, s.data); }
    finally { random.fill(0); message.fill(0); }
    if (!detached) return this.#enqueue(s, { force: { envelope } });
    const width = 2328 * 2; // hex digits per authenticated body part
    if (envelope.length !== 2 * width + 2089 * 2) throw new Error("Invalid sealed action length.");
    const records: Enqueued[] = [];
    const epoch = s.head.epoch, hash = s.head.epochEncKeyHash;
    let busy = false;
    const post = async (first?: Snapshot): Promise<Enqueued> => {
      if (busy) throw new Error("Already submitting this action.");
      busy = true;
      let attempted: string | undefined;
      const check = ({ head }: Snapshot) => {
        attempted = undefined;
        if (head.epoch !== epoch || head.epochEncKeyHash !== hash) throw new Error("The vault changed epoch.");
        const seq = BigInt(head.inboxSeq);
        if (records.length && (seq <= BigInt(records.at(-1)!.inboxSeq) ||
            seq + BigInt(2 - records.length) > BigInt(records[0]!.inboxSeq) + 2048n))
          throw new Error("The inbox is stale or the first part has expired.");
        attempted = head.inboxSeq;
      };
      try {
        while (records.length < 3) {
          const i = records.length, part = envelope.slice(i * width, (i + 1) * width);
          // Check the exact position used in the signed transaction on every
          // retry. A competing enqueue changes the PDA and requires a new check.
          const record = await this.#enqueue(first ?? await this.#read(), { force: { envelope: part } },
            false, undefined, undefined, check);
          records.push(record);
          first = undefined;
          attempted = undefined;
        }
        return { ...records[2]!, parts: records.slice(0, 2) };
      } catch (e) {
        if (!records.length && !(e instanceof Unanswered)) throw e;
        throw new InterruptedForce(records, attempted, e, () => post());
      } finally {
        busy = false;
      }
    };
    return post(s);
  }

  /** The program closes the outbox when the last exit is paid. */
  async claimed(batch: bigint, index: number): Promise<boolean> {
    const s = await this.#read(batch);
    if (BigInt(s.head.batchSeq) <= batch) return false;
    const d = await this.#record(s, batch, "outbox", true);
    if (!d) return true;
    if (d.length !== 344 || hex(d.subarray(0, 8)) !== hex(tag("SSQOUTBX")) ||
        !Number.isInteger(index) || index < 0 || index >= 2048 || BigInt(index) >= new DataView(d.buffer, d.byteOffset).getBigUint64(72, true)) {
      throw new Error("Invalid exit or outbox.");
    }
    return (d[88 + (index >> 3)]! & (1 << (index & 7))) !== 0;
  }

  async claimExit(proof: ExitProof, destination?: string, by?: Payer): Promise<string> {
    const s = await this.#read(proof.batch), mint = proof.mint ?? SOL;
    const outbox = (await this.#record(s, proof.batch, "outbox"))!;
    const { decimals, token2022 } = await this.#asset(mint);
    return this.#send(s, { claim: { ...proof, mint, decimals, outbox } }, token2022, destination, by);
  }

  async closeConsumedInbox(seq: bigint): Promise<string> {
    const s = await this.#read(seq), record = (await this.#record(s, seq, "inbox"))!;
    return this.#send(s, { close: { seq, record } });
  }

  async #slot(s: Snapshot): Promise<bigint> {
    return s.head.frozen ? 0n : BigInt(await this.#rpc.ask<number>("getSlot", { commitment: "confirmed" }));
  }

  async reclaimUnconsumedInbox(seq: bigint, destination?: string): Promise<string> {
    const s = await this.#read(seq), record = (await this.#record(s, seq, "inbox"))!;
    if (record.length < 200) throw new Error("Short inbox record.");
    const { token2022, decimals } = await this.#asset(hex(record.subarray(24, 56)));
    if (record[132] !== decimals) throw new Error("Wrong inbox mint decimals.");
    return this.#send(s, { reclaim: { seq, record, slot: await this.#slot(s) } }, token2022, destination);
  }

  /** The decider must already have verified the escape proof on Solana. */
  async escapeFrozen(receipt: string, destination?: string): Promise<string> {
    const s = await this.#read(), owner = s.head.decider, data = await this.#account(receipt, owner);
    if (data.length < 448) throw new Error("Short escape receipt.");
    const { token2022, decimals } = await this.#asset(hex(data.subarray(232, 264)));
    if (data[296] !== decimals) throw new Error("Wrong receipt mint decimals.");
    return this.#send(s, { escape: { receipt, owner, data: data.subarray(0, 448), slot: await this.#slot(s) } }, token2022, destination);
  }
}

/** Try the signed packet once. A sequencing receipt without a preconfirmation
 * still counts. A queued L1 entry has no batch number or fill yet. */
export async function submitOrEnqueue(wallet: Reader, n: Network, node: Node, action: Record<string, unknown>): Promise<Receipt | Enqueued> {
  // Snapshot the signed bytes before awaiting an untrusted node.
  const body = actionJson(action);
  let compact: Uint8Array | undefined, invalid: unknown;
  try { compact = oneTimeAction(action); } catch (e) { invalid = e; }
  try {
    const receipt = await node.submit(action);
    if (!receipt || receipt.seq === undefined) throw new Unanswered("The node gave no receipt.");
    return receipt;
  } catch (e) {
    if (!n.l1EpochKey || (!(e instanceof Unanswered) && !(e instanceof Error && e.message.startsWith("The node:")))) throw e;
    if (!(e instanceof Unanswered) && /^The node: (invalid (action|signature)|an order past its last slot|more than the account has|the owner's signature of an order)\b/i.test(e.message)) throw e;
    if (action.kind === "flow_curve_order") throw new Error("The ledger cannot clear a FlowCurve order inside an epoch envelope.");
    if (invalid) throw invalid;
    return new CleanVault(wallet, n).force(compact ?? new TextEncoder().encode(body));
  }
}
