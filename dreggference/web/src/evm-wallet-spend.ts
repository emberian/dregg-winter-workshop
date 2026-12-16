import { bytesToHex, hexToBytes, randomBytes, textBytes } from "./encoding";
import { encodeDeliveredSpend } from "./evm-delivered-exit";
import { evmMemoHash, evmSpendDigest, type discoverUnspentEvmPayments } from "./evm-discovery";
import type { EvmJoinSplit, EvmNote, VaultWasm, WalletDescriptor } from "./vault";

type Payment = Awaited<ReturnType<typeof discoverUnspentEvmPayments>>[number];
type Destination = { descriptor: WalletDescriptor; amount: bigint } | { address: string };
const hex = (bytes: Uint8Array) => "0x" + bytesToHex(bytes);
const same = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((v, i) => v === b[i]);

function payoutAddress(address: string, snapshot: Payment["snapshot"]) {
  const lower = address.toLowerCase();
  if (!/^0x[0-9a-fA-F]{40}$/.test(address) || BigInt(address) === 0n ||
      lower === snapshot.to || lower === snapshot.sepoliaPins?.verifier)
    throw new Error("Enter a nonzero Ethereum payout address outside the pool.");

  // Mixed-case addresses carry an EIP-55 checksum. Preserve it through review.
  const body = address.slice(2);
  if (body !== body.toLowerCase() && body !== body.toUpperCase()) {
    const checksum = bytesToHex(evmMemoHash(textBytes(body.toLowerCase())));
    const expected = body.toLowerCase().replace(/[a-f]/g, (c, i) =>
      Number.parseInt(checksum[i]!, 16) >= 8 ? c.toUpperCase() : c);
    if (body !== expected) throw new Error("Check the Ethereum payout address checksum.");
  }
  return hexToBytes(address, 20);
}

/** Build one S03 spend locally from the wallet's verified, unspent leaf.
 * The caller pins the deployment before discovery and submits to its router.
 * The digest identifies the resulting Delivery event, including on cash-out. */
export async function buildEvmSpend(vault: VaultWasm, descriptor: WalletDescriptor,
  payment: Payment, destination: Destination, spendVkDigest: string): Promise<{ data: string; digest: string }> {
  // Capture the entire review before yielding. In particular, a concurrent
  // rescan must not change the note, its membership path or the change amount.
  const { note, snapshot } = structuredClone(payment);
  const sender = descriptor.raw.slice();
  destination = structuredClone(destination);
  if ("address" in destination && ("descriptor" in destination || "amount" in destination))
    throw new Error("Choose either a private payment or a full withdrawal.");
  const { poolScope, root, paths, indices, sepoliaPins } = snapshot;
  const key = spendVkDigest.toLowerCase();
  if (!/^0x[0-9a-f]{64}$/.test(key) || BigInt(key) === 0n ||
      (sepoliaPins && (key !== sepoliaPins.spendVkDigest || snapshot.scope !== sepoliaPins.scope)) ||
      hex(await vault.evmProgramKey()) !== key)
    throw new Error("The prover key or pool scope differs from the deployment.");
  if (snapshot.state !== "verified" || hex(poolScope) !== snapshot.scope || hex(root) !== snapshot.current ||
      !Number.isInteger(indices[0]) || indices[0] < 0 || indices[0] >= snapshot.count)
    throw new Error("Refresh the wallet to verify this note's membership.");
  if (note.asset.length !== 32 || note.asset.some(Boolean))
    throw new Error("Only native ETH notes can be spent here.");
  if (typeof note.amount !== "bigint" || note.amount <= 0n || note.amount >= 1n << 128n)
    throw new Error("Invalid ETH note amount.");
  const self = await vault.descriptor();
  if (!same(sender, self.raw) || !same(note.ownerRoot, self.ownerRoot))
    throw new Error("This note does not belong to the open wallet.");
  if (!same(note.commitment, snapshot.commitments[0]!) ||
      !same(note.commitment, await vault.evmCommitment(note.asset, note)))
    throw new Error("The note does not match its published commitment.");

  const fresh = (amount = 0n, ownerRoot = self.ownerRoot): EvmNote => ({ amount, ownerRoot, salt: randomBytes(24) });
  let outputs: EvmJoinSplit["outputs"], memo: Uint8Array, recipient: Uint8Array, withdrawal: bigint;
  if ("address" in destination) {
    recipient = payoutAddress(destination.address, snapshot);
    withdrawal = note.amount;
    // The cash-out router recognizes exactly three canonical empty preimages.
    const empty = () => ({ amount: 0n, ownerRoot: new Uint8Array(32), salt: new Uint8Array(24) });
    outputs = [empty(), empty(), empty()];
    memo = new Uint8Array();
  } else {
    const { amount } = destination;
    if (typeof amount !== "bigint" || amount <= 0n || amount > note.amount)
      throw new Error("Send a positive amount no larger than the selected ETH note.");
    const receiver = await vault.validateDescriptor(destination.descriptor.raw);
    if (!same(receiver.ownerRoot, destination.descriptor.ownerRoot))
      throw new Error("The recipient differs from the receiving address.");
    outputs = [fresh(amount, receiver.ownerRoot), fresh(note.amount - amount), fresh()];
    memo = await vault.sealEvmMemo(poolScope, note.asset, outputs, [receiver, self, self]);
    withdrawal = 0n;
    recipient = new Uint8Array(20);
  }
  const spend: EvmJoinSplit = {
    asset: note.asset, poolScope, root, outputs, withdrawal, recipient, memoHash: evmMemoHash(memo),
    inputs: [
      { note, index: indices[0], path: paths[0] },
      { note: fresh(), index: indices[1], path: paths[1], dummy: true },
    ],
  };
  const preview = await vault.previewEvm(spend);
  const { statement, proofBytes, digest } = await vault.proveEvmDirect(spend);
  if (!same(statement, preview) || !same(digest, evmSpendDigest(statement)))
    throw new Error("The proof differs from the reviewed spend.");
  const data = encodeDeliveredSpend(statement, memo, proofBytes);
  // NativePayment.cashOut verifies the above statement but publishes absent
  // slots in place of its three empty-note commitments.
  const delivery = withdrawal ? evmSpendDigest(statement.slice().fill(0, 128, 224)) : digest;
  return { data, digest: hex(delivery) };
}
