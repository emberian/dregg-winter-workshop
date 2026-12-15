// Scope-specific native SOL invoices. Keep the opening private between
// recipient and payer. A v2 send publishes the capsule and commitment.
import { hmac } from "@noble/hashes/hmac.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, hexToBytes, randomBytes, readU64le, textBytes, u64le } from "./encoding";
import { invoiceIndices } from "./invoice-indices";
import type { EvmJoinSplit, EvmNote, VaultWasm } from "./vault";

export type RowSchedule = "quarter-everyday" | "quarter";
export interface RowChain { scope: Uint8Array; schedule: RowSchedule }
export interface RowSnapshot extends RowChain {
  leaves: Uint8Array;
  root: Uint8Array;
}

const asset = new Uint8Array(32);
const equal = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i]);

function header(chain: RowChain, recoverable = false) {
  const profile = chain.schedule === "quarter-everyday" ? 1 : chain.schedule === "quarter" ? 2 : 0;
  if (!profile || chain.scope.length !== 32 || !chain.scope.some(Boolean)) throw new Error("Missing row pool pin.");
  return concatBytes(textBytes(recoverable ? "DRGINV02" : "DRGINV01"), Uint8Array.of(profile), chain.scope);
}

// Reserve a receiving-only scope distinct from named audit exports. The
// custody module derives both this key and the owner from the same unlock.
// Sharing this exact scoped key would reveal the entire invoice history.
async function recoveryKey(vault: VaultWasm, prefix: Uint8Array) {
  const { ownerRoot, pkPrf } = await vault.descriptor();
  const scope = keccak_256(concatBytes(textBytes("DreggFi/Row/Receive/v2"), prefix, ownerRoot));
  const view = await vault.exportScopedViewingKey({
    scope_id: bytesToHex(scope), epoch_start: "0", epoch_end: "18446744073709551615",
    allow_incoming: true, allow_outgoing: false,
  });
  if (view.pk_prf !== bytesToHex(pkPrf)) throw new Error("Wallet changed during recovery.");
  return { ownerRoot, key: hexToBytes(view.vk_audit, 32) };
}

function mask(key: Uint8Array, nonce: Uint8Array, amount: Uint8Array) {
  const pad = hmac(sha256, key, concatBytes(Uint8Array.of(0), nonce));
  const out = amount.map((v, i) => v ^ pad[i]!);
  pad.fill(0);
  return out;
}

function invoiceSalt(key: Uint8Array, capsule: Uint8Array) {
  return hmac(sha256, key, concatBytes(Uint8Array.of(1), capsule)).subarray(0, 24);
}

/** Issue one fresh exact-value payment request. Share only over the private
 * invoice channel. Pin Keccak-256 of all 169 bytes, including the capsule. */
export async function issueRecoverableInvoice(vault: VaultWasm, chain: RowChain, amount: bigint) {
  if (amount <= 0n) throw new Error("Expected a positive invoice.");
  const prefix = header(chain, true);
  const value = u64le(amount);
  const { ownerRoot, key } = await recoveryKey(vault, prefix);
  try {
    const nonce = randomBytes(24);
    const capsule = concatBytes(nonce, mask(key, nonce, value));
    const salt = invoiceSalt(key, capsule);
    const cm = await vault.evmCommitment(asset, { ownerRoot, salt, amount });
    return concatBytes(prefix, value, ownerRoot, salt, cm, capsule);
  } finally {
    key.fill(0);
  }
}

/** Scan the authenticated SDK prefix and its ordered (index LE64, capsule)
 * records locally. Return one private opening per commitment. spendInvoice
 * still checks every matching position and its current marker separately. */
export async function recoverInvoices(vault: VaultWasm, chain: RowSnapshot, records: Uint8Array) {
  if (records.length % 40 || chain.leaves.length % 32) throw new Error("Incomplete invoice history.");
  const prefix = header(chain, true);
  const { ownerRoot, key } = await recoveryKey(vault, prefix);
  const found = new Map<string, Uint8Array>();
  try {
    let previous = -1n;
    for (let off = 0; off < records.length; off += 40) {
      const index = readU64le(records.subarray(off, off + 8));
      if (index <= previous || index >= BigInt(chain.leaves.length / 32)) throw new Error("Invalid capsule position.");
      previous = index;
      const capsule = records.slice(off + 8, off + 40);
      const value = mask(key, capsule.subarray(0, 24), capsule.subarray(24));
      const amount = readU64le(value);
      const salt = invoiceSalt(key, capsule);
      const cm = await vault.evmCommitment(asset, { ownerRoot, salt, amount });
      const start = Number(index) * 32;
      if (amount && equal(cm, chain.leaves.subarray(start, start + 32))) {
        found.set(bytesToHex(cm), concatBytes(prefix, value, ownerRoot, salt, cm, capsule));
      }
    }
    return [...found.values()];
  } finally {
    key.fill(0);
  }
}

/** Save these bytes before sending the invoice. The amount is lamports.
 * Both the owner and random salt are part of the note commitment. */
export async function issueInvoice(vault: VaultWasm, chain: RowChain, amount: bigint) {
  if (amount <= 0n) throw new Error("Expected a positive invoice.");
  const { ownerRoot } = await vault.descriptor();
  const salt = randomBytes(24);
  const cm = await vault.evmCommitment(asset, { ownerRoot, salt, amount });
  return concatBytes(header(chain), u64le(amount), ownerRoot, salt, cm);
}

async function readInvoice(vault: VaultWasm, chain: RowChain, bytes: Uint8Array) {
  const v2 = bytes.length === 169;
  if ((!v2 && bytes.length !== 137) || !equal(bytes.subarray(0, 41), header(chain, v2))) throw new Error("Wrong invoice scope or profile.");
  const note = { amount: readU64le(bytes.slice(41, 49)), ownerRoot: bytes.slice(49, 81), salt: bytes.slice(81, 105) };
  const commitment = bytes.slice(105, 137);
  const capsule = v2 ? bytes.slice(137) : undefined;
  const pin = v2 ? keccak_256(bytes) : commitment;
  if (!note.amount || !note.ownerRoot.some(Boolean) || !equal(await vault.evmCommitment(asset, note), commitment)) {
    throw new Error("Invoice opening differs from commitment.");
  }
  return { note, commitment, capsule, pin };
}

/** Explicitly authorize the v1 commitment or v2 invoice hash via a trusted channel.
 * The public destination is a local quote PDA or the full withdrawal key. */
export type RowPayment =
  | ({ kind: "send"; invoice: Uint8Array; fee: bigint; destination: Uint8Array }
      & ({ expectedPin: Uint8Array } | { expectedCommitment: Uint8Array }))
  | { kind: "exit"; destination: Uint8Array }
  | { kind: "paid-exit"; destination: Uint8Array; verifier: Uint8Array; sponsor: Uint8Array;
      writer: Uint8Array; capitalBps: number; uploadBps: number; fee: bigint; expectedNet: bigint };

function exitMemo(p: Extract<RowPayment, { kind: "paid-exit" }>, gross: bigint) {
  if (p.fee <= 0n || p.fee >= gross || gross - p.fee !== p.expectedNet) {
    throw new Error("Expected exact net exit amount and positive fee.");
  }
  const { verifier, destination, sponsor, writer, capitalBps, uploadBps } = p;
  if ([verifier, sponsor, writer].some(k => k.length !== 32 || !k.some(Boolean)) ||
      ![capitalBps, uploadBps].every(b => Number.isInteger(b) && b >= 0) ||
      capitalBps + uploadBps >= 10_000) throw new Error("Invalid exit quote.");
  const rates = Uint8Array.of(capitalBps, capitalBps >> 8, uploadBps, uploadBps >> 8);
  const memo = keccak_256(concatBytes(textBytes("ROWEXIT1"), verifier, destination, sponsor, writer, rates, u64le(p.fee)));
  if (equal(memo.subarray(12), destination.subarray(12))) throw new Error("Ambiguous exit memo.");
  return memo;
}

/** Check markers in a local authenticated snapshot or through a private
 * reader. Sending a nullifier to an ordinary RPC reveals the lookup. */
export async function spendInvoice(vault: VaultWasm, chain: RowSnapshot, retained: Uint8Array, payment: RowPayment,
  spent: (nullifier: Uint8Array) => Promise<boolean>) {
  const source = await readInvoice(vault, chain, retained);
  const { ownerRoot } = await vault.descriptor();
  if (!equal(ownerRoot, source.note.ownerRoot)) throw new Error("This wallet does not own the invoice.");
  const to = payment.destination.slice();
  if (to.length !== 32 || !to.some(Boolean)) throw new Error("Invalid payout address.");
  const recipient = payment.kind === "send" ? await readInvoice(vault, chain, payment.invoice) : undefined;
  const withdrawal = payment.kind === "send" ? payment.fee : source.note.amount;
  if (payment.kind === "send") {
    const pin = "expectedPin" in payment ? payment.expectedPin : recipient?.capsule ? undefined : payment.expectedCommitment;
    if (!recipient || !pin || !equal(pin, recipient.pin) || withdrawal <= 0n
        || recipient.note.amount + withdrawal !== source.note.amount) {
      throw new Error("Expected exact invoice and quoted fee.");
    }
  }
  const memoHash = payment.kind === "paid-exit" ? exitMemo(payment, source.note.amount)
    : recipient?.capsule ? keccak_256(concatBytes(textBytes("ROWSEND2"), to, recipient.capsule)) : to;
  if (recipient?.capsule && equal(memoHash.subarray(12), to.subarray(12))) throw new Error("Ambiguous send memo.");
  if (!chain.leaves.length || chain.leaves.length % 32 || chain.root.length !== 32) throw new Error("Incomplete prefix.");
  const empty = (): EvmNote => ({ ownerRoot, amount: 0n, salt: randomBytes(24) });
  for (const index of invoiceIndices(chain.leaves, source.commitment)) {
    // Each matching occurrence has a distinct nullifier because the index
    // is bound. The first occurrence may have been spent long ago.
    const { root, paths } = await vault.evmPaths(chain.leaves, index, 0);
    if (!equal(root, chain.root)) throw new Error("Unauthenticated invoice path.");
    const input: EvmJoinSplit = {
      asset, poolScope: chain.scope, root,
      inputs: [{ note: source.note, index, path: paths[0] },
        { note: empty(), index: 0, path: paths[1], dummy: true }],
      outputs: [recipient?.note ?? empty(), empty(), empty()],
      withdrawal, recipient: to.slice(12), memoHash,
    };
    // Both nullifiers depend only on the inputs and scope. The host can
    // recognize these exact zero notes without learning a private opening.
    let preview = await vault.previewEvm(input);
    if (recipient?.capsule || (!recipient && source.capsule)) {
      const nullifiers = preview.slice(64, 128);
      for (let slot = recipient ? 1 : 0; slot < 3; slot++) {
        const ownerRoot = keccak_256(concatBytes(textBytes("ROWPAD02"), chain.scope, nullifiers, Uint8Array.of(slot)));
        input.outputs[slot] = { ownerRoot, amount: 0n, salt: new Uint8Array(24) };
      }
      preview = await vault.previewEvm(input);
      if (!equal(preview.subarray(64, 128), nullifiers)) throw new Error("Padding changed nullifiers.");
    }
    if (!equal(preview.subarray(280, 288), u64le(withdrawal).reverse()) ||
        !equal(preview.subarray(300, 320), to.subarray(12)) || !equal(preview.subarray(320), memoHash)) {
      throw new Error("Wrong withdrawal or service terms.");
    }
    for (const [i, output] of input.outputs.entries()) {
      const expected = await vault.evmCommitment(asset, output);
      if (!equal(preview.subarray(128 + 32 * i, 160 + 32 * i), expected)) throw new Error("Wrong output.");
    }
    if (await spent(preview.slice(64, 96))) continue;
    if (await spent(preview.slice(96, 128))) throw new Error("Dummy already consumed.");
    const result = await vault.proveEvm(input, chain.schedule, true);
    if (!equal(preview, result.statement)) throw new Error("Proof differs from the approved spend.");
    return result;
  }
  return null;
}
