import { bytesToHex, hexToBytes, randomBytes, textBytes } from "./encoding";
import { encodeScanMemo } from "./evm-scan-memo";
import { encodeDeliveredSpend, encodeExitP } from "./evm-delivered-exit";
import { evmMemoHash, evmSpendDigest, type discoverUnspentEvmPayments } from "./evm-discovery";
import type { DeploymentPins } from "./evm-snapshot";
import type { EvmJoinSplit, EvmNote, VaultWasm, WalletDescriptor } from "./vault";

type Payment = Awaited<ReturnType<typeof discoverUnspentEvmPayments>>[number];
export type EvmRecipient = { descriptor: WalletDescriptor; amount: bigint };
export type EvmSpendDeployment = DeploymentPins & {
  vault: string; profile: string; rate: number; atomicPublication?: true; exitP?: true;
  contracts: { name: string; address: string; runtimeHash: string }[];
};
type Destination = { recipients: EvmRecipient[]; scan?: boolean } |
  { address: string; withdrawal?: bigint; scan?: boolean; exitP?: EvmSpendDeployment };
const hex = (bytes: Uint8Array) => "0x" + bytesToHex(bytes);
const same = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((v, i) => v === b[i]);

/** The caller authenticates the release record and checks each runtime at
 * the discovery block. An atomic S03 router alone does not support ExitP.
 * The router is linked for the record's chain and reverts on any other. */
export function checkExitPDeployment(d: EvmSpendDeployment) {
  if (d.exitP !== true || d.atomicPublication !== true || !Number.isSafeInteger(d.chainId) || d.chainId <= 0 ||
      d.profile !== "DWWP3S03" || d.rate !== 8)
    throw new Error("ExitP requires a deployment with the ExitP router.");
  const pins = new Map(d.contracts.map(c => [c.name, c]));
  if (pins.size !== d.contracts.length || pins.get("router")?.address !== d.verifier ||
      pins.get("vault")?.address !== d.vault)
    throw new Error("Inconsistent ExitP deployment addresses.");
  const modules = ["ring", "transcript", "merkle", "fold", "constraints", "pcs", "regular", "book", "ordinary", "air"];
  for (const name of ["router", "vault", ...modules.map(n => "exit_" + n)]) {
    const c = pins.get(name);
    if (!c || !/^0x[0-9a-f]{40}$/.test(c.address) || BigInt(c.address) === 0n ||
        !/^0x[0-9a-f]{64}$/.test(c.runtimeHash) || BigInt(c.runtimeHash) === 0n)
      throw new Error("Missing ExitP deployment pin for " + name + ".");
  }
}

function payoutAddress(address: string, snapshot: Payment["snapshot"]) {
  const lower = address.toLowerCase();
  if (!/^0x[0-9a-fA-F]{40}$/.test(address) || BigInt(address) === 0n ||
      lower === snapshot.to || lower === snapshot.pins?.verifier)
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

// Ordinary transfers and partial exits only. The RFQ protocol fixes its payout
// slot by agreement. Keep the encryption key and note together in every swap.
function permuteDelivery(notes: EvmJoinSplit["outputs"], keys: [WalletDescriptor, WalletDescriptor, WalletDescriptor]) {
  for (let i = 2; i > 0; i--) {
    const limit = 256 - 256 % (i + 1);
    let r;
    do { r = randomBytes(1)[0]!; } while (r >= limit);
    const j = r % (i + 1);
    [notes[i], notes[j]] = [notes[j]!, notes[i]!];
    [keys[i], keys[j]] = [keys[j]!, keys[i]!];
  }
  return keys;
}

/** Build an S03 spend, or opt into ExitP for one full ETH withdrawal.
 * The caller pins the deployment before discovery and submits to its router.
 * The digest identifies the resulting Delivery event, including on cash-out. */
export async function buildEvmSpend(vault: VaultWasm, descriptor: WalletDescriptor,
  payment: Payment, target: Destination, spendVkDigest: string, additional?: Payment): Promise<{ data: string; digest: string }> {
  // Capture the entire review before yielding. In particular, a concurrent
  // rescan must not change the note, its membership path or the change amount.
  const [first, second] = structuredClone([payment, additional] as const);
  const { note, snapshot } = first;
  const sender = descriptor.raw.slice();
  const destination = structuredClone(target);
  if (("address" in destination && ("recipients" in destination || "descriptor" in destination || "amount" in destination)) ||
      ("recipients" in destination && ("withdrawal" in destination || "exitP" in destination)))
    throw new Error("Choose either a private payment or a withdrawal.");
  const { poolScope, root, paths, indices, pins } = snapshot;
  const key = spendVkDigest.toLowerCase();
  const exitP = "exitP" in destination;
  if (exitP) {
    const d = destination.exitP;
    if (!d) throw new Error("Missing ExitP deployment record.");
    checkExitPDeployment(d);
    if (BigInt(snapshot.chainId) !== BigInt(d.chainId) || snapshot.to !== d.vault || (pins && pins.verifier !== d.verifier) ||
        snapshot.scope !== d.scope || d.spendVkDigest !== key || destination.address.toLowerCase() === d.verifier)
      throw new Error("Check the ExitP deployment and payout address.");
    if (second || indices[1] !== 0 || (destination.withdrawal !== undefined && destination.withdrawal !== note.amount))
      throw new Error("ExitP requires a full withdrawal from one ETH note.");
  }
  if (!/^0x[0-9a-f]{64}$/.test(key) || BigInt(key) === 0n ||
      (pins && (key !== pins.spendVkDigest || snapshot.scope !== pins.scope)) ||
      hex(await vault.evmProgramKey()) !== key)
    throw new Error("The prover key or pool scope differs from the deployment.");
  const self = await vault.descriptor();
  if (!same(sender, self.raw)) throw new Error("The open wallet changed.");
  if (second && second.snapshot.indices[0] === indices[0])
    throw new Error("Choose two different notes.");
  for (const { note: input, snapshot: s } of second ? [first, second] : [first]) {
    if (s.state !== "verified" || hex(s.poolScope) !== snapshot.scope || hex(s.root) !== snapshot.current ||
        s.scope !== snapshot.scope || s.current !== snapshot.current || s.chainId !== snapshot.chainId ||
        s.to !== snapshot.to || s.hash !== snapshot.hash || s.block !== snapshot.block || s.count !== snapshot.count ||
        !Number.isInteger(s.indices[0]) || s.indices[0] < 0 || s.indices[0] >= s.count)
      throw new Error("Refresh the wallet to verify both paths at the same block.");
    if (input.asset.length !== 32 || input.asset.some(Boolean) || input.appTag?.some(Boolean))
      throw new Error("Only standard native ETH notes can be spent here.");
    if (typeof input.amount !== "bigint" || input.amount <= 0n || input.amount >= 1n << 128n)
      throw new Error("Invalid ETH note amount.");
    if (!same(input.ownerRoot, self.ownerRoot))
      throw new Error("This note does not belong to the open wallet.");
    if (!same(input.commitment, s.commitments[0]!) ||
        !same(input.commitment, await vault.evmCommitment(input.asset, input)))
      throw new Error("The note does not match its published commitment.");
  }
  const total = note.amount + (second?.note.amount ?? 0n);
  if (total >= 1n << 128n) throw new Error("The combined amount exceeds the vault limit.");

  const fresh = (amount = 0n, ownerRoot = self.ownerRoot): EvmNote => ({ amount, ownerRoot, salt: randomBytes(24) });
  let outputs: EvmJoinSplit["outputs"], memo: Uint8Array, recipient: Uint8Array, withdrawal: bigint;
  if ("address" in destination) {
    recipient = payoutAddress(destination.address, snapshot);
    withdrawal = destination.withdrawal === undefined ? total : destination.withdrawal;
    if (typeof withdrawal !== "bigint" || withdrawal <= 0n || withdrawal > total)
      throw new Error("Withdraw a positive amount within the selected balance.");
    if (withdrawal === total) {
      // The cash-out router recognizes exactly three canonical empty preimages.
      const empty = () => ({ amount: 0n, ownerRoot: new Uint8Array(32), salt: new Uint8Array(24) });
      outputs = [empty(), empty(), empty()];
      memo = new Uint8Array();
    } else {
      outputs = [fresh(total - withdrawal), fresh(), fresh()];
      const keys = permuteDelivery(outputs, [self, self, self]);
      const sealed = await vault.sealEvmMemo(poolScope, note.asset, outputs, keys, 3);
      memo = destination.scan ? encodeScanMemo(sealed, keys) : sealed;
    }
  } else {
    const { recipients } = destination;
    if (!Array.isArray(recipients) || recipients.length < 1 || recipients.length > 3)
      throw new Error("Choose one to three recipients.");
    outputs = [fresh(),fresh(),fresh()];
    const keys: [WalletDescriptor,WalletDescriptor,WalletDescriptor] = [self,self,self];
    let change = total;
    for (const [i,{descriptor: target,amount}] of recipients.entries()) {
      if (typeof amount !== "bigint" || amount <= 0n || amount > change)
        throw new Error("Send a positive amount within the selected balance.");
      const receiver = await vault.validateDescriptor(target.raw);
      if (!same(receiver.ownerRoot, target.ownerRoot))
        throw new Error("The recipient differs from the reviewed address.");
      outputs[i] = fresh(amount, receiver.ownerRoot);
      keys[i] = receiver;
      change -= amount;
    }
    if (change && recipients.length === 3) throw new Error("Three recipients require an exact input total.");
    if (change) outputs[recipients.length] = fresh(change);
    permuteDelivery(outputs,keys);
    const sealed = await vault.sealEvmMemo(poolScope, note.asset, outputs, keys);
    memo = destination.scan ? encodeScanMemo(sealed, keys) : sealed;
    withdrawal = 0n;
    recipient = new Uint8Array(20);
  }
  const spend: EvmJoinSplit = {
    asset: note.asset, poolScope, root, outputs, withdrawal, recipient, memoHash: evmMemoHash(memo),
    inputs: [
      { note, index: indices[0], path: paths[0] },
      second ? { note: second.note, index: second.snapshot.indices[0], path: second.snapshot.paths[0] }
        : { note: fresh(), index: indices[1], path: paths[1], dummy: true },
    ],
  };
  const preview = await vault.previewEvm(spend);
  const { statement, proofBytes, digest } = await (exitP ? vault.proveEvmExitP(spend) : vault.proveEvmDirect(spend));
  if (!same(statement, preview) || !same(digest, evmSpendDigest(statement)))
    throw new Error("The proof differs from the reviewed spend.");
  const data = exitP ? encodeExitP(statement, proofBytes) : encodeDeliveredSpend(statement, memo, proofBytes);
  // Both withdrawal routes verify the above statement but publish absent
  // slots in place of its three empty-note commitments.
  const delivery = memo.length === 0 ? evmSpendDigest(statement.slice().fill(0, 128, 224)) : digest;
  return { data, digest: hex(delivery) };
}
