// Scope-specific native SOL invoices. Keep the opening private: the payer
// receives it, the relayer receives only the statement, digest and proof.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { concatBytes, randomBytes, readU64le, textBytes, u64le } from "./encoding";
import { invoiceIndices } from "./invoice-indices";
import type { EvmJoinSplit, EvmNote, VaultWasm } from "./vault";

export type RowSchedule = "quarter-everyday" | "quarter";
export interface RowChain { scope: Uint8Array; schedule: RowSchedule }
export interface RowSnapshot extends RowChain {
  leaves: Uint8Array;
  root: Uint8Array;
}

const magic = textBytes("DRGINV01");
const asset = new Uint8Array(32);
const equal = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i]);

function header(chain: RowChain) {
  const profile = chain.schedule === "quarter-everyday" ? 1 : chain.schedule === "quarter" ? 2 : 0;
  if (!profile || chain.scope.length !== 32 || !chain.scope.some(Boolean)) throw new Error("Missing row pool pin.");
  return concatBytes(magic, Uint8Array.of(profile), chain.scope);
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
  if (bytes.length !== 137 || !equal(bytes.subarray(0, 41), header(chain))) throw new Error("Wrong invoice scope or profile.");
  const note = { amount: readU64le(bytes.slice(41, 49)), ownerRoot: bytes.slice(49, 81), salt: bytes.slice(81, 105) };
  const commitment = bytes.slice(105);
  if (!note.amount || !note.ownerRoot.some(Boolean) || !equal(await vault.evmCommitment(asset, note), commitment)) {
    throw new Error("Invoice opening differs from commitment.");
  }
  return { note, commitment };
}

/** Explicitly authorize the payee commitment via a trusted invoice channel.
 * The public destination is a local quote PDA or the full withdrawal key. */
export type RowPayment =
  | { kind: "send"; invoice: Uint8Array; expectedCommitment: Uint8Array; fee: bigint; destination: Uint8Array }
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
  const memoHash = payment.kind === "paid-exit" ? exitMemo(payment, source.note.amount) : to;
  const recipient = payment.kind === "send" ? await readInvoice(vault, chain, payment.invoice) : undefined;
  const withdrawal = payment.kind === "send" ? payment.fee : source.note.amount;
  if (payment.kind === "send" && (!recipient || !equal(payment.expectedCommitment, recipient.commitment)
    || withdrawal <= 0n || recipient.note.amount + withdrawal !== source.note.amount)) {
    throw new Error("Expected exact invoice and quoted fee.");
  }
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
    const preview = await vault.previewEvm(input);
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
