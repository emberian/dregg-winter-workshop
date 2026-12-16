import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, hexToBytes, textBytes } from "./encoding";
import { inserted, type Provider, type readEvmHeader } from "./evm-snapshot";

const topic = (s: string) => "0x" + bytesToHex(keccak_256(textBytes(s)));
const spend = topic("ShieldedSpend(bytes32,bytes32,bytes32,uint128,address)");
const memo = topic("SpendMemo(bytes32,bytes32)");
const deposit = topic("ShieldedDeposit(bytes32,uint128,uint32,bytes32)");
const flash = topic("FlashCoReceiptSettled(bytes32,bytes32,address,uint128,uint128,bytes32,bytes32)");
const escrow = topic("CrossChainIntentEscrowed(bytes32,bytes32,bytes32,bytes32,uint128,uint64)");
const zero = "0x" + "00".repeat(32);
const quantity = (n: bigint) => "0x" + n.toString(16);
function hex(value: unknown, length: number) {
  if (typeof value !== "string" || value.length !== 2 + 2 * length || !/^0x[0-9a-f]*$/i.test(value))
    throw new Error("Malformed vault event field");
  return value.toLowerCase();
}

type Delivery = { statement: Uint8Array; transactionHash: string; blockNumber: bigint; blockHash: string };
type Header = Awaited<ReturnType<typeof readEvmHeader>>["status"];
export type EthDeposit = {
  index: number; commitment: string; amount: bigint;
  tx: string; blockNumber: bigint; blockHash: string;
};

/** Bound both the router and vault queries to the same pinned block ranges. */
export async function* evmLogPages(provider: Provider, address: string, topics: (string | string[])[],
  deployment: bigint, block: string) {
  const last = BigInt(block);
  for (let start = deployment; start <= last; start += 2000n) {
    const end = start + 1999n < last ? start + 1999n : last;
    const logs = await provider.request({ method: "eth_getLogs", params: [{
      address, topics, fromBlock: quantity(start), toBlock: quantity(end),
    }] });
    if (!Array.isArray(logs)) throw new Error("Missing vault or delivery history");
    for (const log of logs) {
      if (!log || log.removed || hex(log.address, 20) !== address || !Array.isArray(log.topics)
          || !/^0x[0-9a-f]+$/i.test(log.blockNumber) || BigInt(log.blockNumber) < start || BigInt(log.blockNumber) > end)
        throw new Error("Unexpected vault or delivery log");
    }
    yield logs;
  }
}

/** Delivery-only DreggFiVault. Every successful spend has a router statement
 * and two vault logs. Flash settlement and origin escrow share its nullifier
 * map. As with delivery, we trust the RPC to supply complete chain history. */
export async function readEvmSpendHistory(provider: Provider, { to, block, total, count }: Header,
  deployment: bigint, deliveries: readonly Delivery[], includeDeposits = false,
  prefix?: { leaves: Uint8Array; nullifiers: Uint8Array }) {
  const topics = [inserted, spend, memo, flash, escrow];
  if (includeDeposits) topics.push(deposit);
  const deposits: EthDeposit[] = [];
  const statements = new Map<string, Delivery>();
  const positions = new Map<Delivery, number[]>();
  const word = (d: Delivery, offset: number) => "0x" + bytesToHex(d.statement.subarray(offset, offset + 32));
  for (const d of deliveries) {
    const first = word(d, 64);
    if (statements.has(first)) throw new Error("Duplicate delivery nullifier");
    statements.set(first, d);
  }
  const spent = new Set<string>();
  const burn = (nf: string) => {
    if (nf === zero || spent.has(nf)) throw new Error("Invalid or repeated vault nullifier");
    spent.add(nf);
  };
  const leaves = new Uint8Array(Number(count) * 32);
  let next = 0, pending: Delivery | undefined;
  // A checkpoint ends on a complete block with every insertion published.
  // Event pairs belong to one transaction, so no partial pair can cross it.
  if (prefix) {
    leaves.set(prefix.leaves);
    next = prefix.leaves.length / 32;
    for (let i = 0; i < prefix.nullifiers.length; i += 32)
      burn("0x" + bytesToHex(prefix.nullifiers.subarray(i, i + 32)));
  }
  const recent: Omit<EthDeposit, "amount">[] = [];
  for await (const logs of evmLogPages(provider, to, [topics], deployment, block)) {
    for (const log of logs) {
      const tx = hex(log.transactionHash, 32);
      const blockHash = hex(log.blockHash, 32);
      const blockNumber = BigInt(log.blockNumber);
      const matches = (d: Delivery) =>
        tx === d.transactionHash && blockNumber === d.blockNumber && blockHash === d.blockHash;
      const kind = hex(log.topics[0], 32);
      if (log.topics.length !== (kind === memo ? 2 : kind === inserted ? 3 : 4))
        throw new Error("Unexpected vault topics");
      const a = hex(log.topics[1], 32);
      if (pending && kind !== memo) throw new Error("Missing SpendMemo");
      if (kind === memo) {
        if (!pending || !matches(pending) || a !== word(pending, 64)
            || hex(log.data, 32) !== word(pending, 320)) throw new Error("Unmatched SpendMemo");
        pending = undefined;
        continue;
      }
      const b = hex(log.topics[2], 32);
      if (kind === inserted) {
        if (hex(log.data, 0) !== "0x" || BigInt(a) !== BigInt(next) || next >= total)
          throw new Error("Invalid vault leaf sequence");
        if (next < count) leaves.set(hexToBytes(b), 32 * next);
        recent.push({ index: next++, commitment: b, tx, blockNumber, blockHash });
        if (recent.length > 3) recent.shift();
        continue;
      }
      const c = hex(log.topics[3], 32);
      if (kind === deposit && includeDeposits) {
        // Both deposit methods emit NoteInserted followed by ShieldedDeposit.
        // Equal commitments in separate transactions are distinct notes.
        const leaf = recent.pop();
        if (!leaf || leaf.tx !== tx || BigInt(b) !== BigInt(leaf.index) || c !== leaf.commitment ||
            leaf.blockNumber !== blockNumber || leaf.blockHash !== blockHash)
          throw new Error("Deposit differs from vault leaf");
        if (a === zero) {
          const amount = BigInt(hex(log.data, 32));
          if (!amount || amount >= 1n << 128n) throw new Error("Invalid ETH deposit amount");
          deposits.push({ ...leaf, amount });
        }
      } else if (kind === spend) {
        const d = statements.get(a);
        if (!d || !matches(d) || b !== word(d, 96) || c !== word(d, 224)
            || hex(log.data, 64) !== "0x" + bytesToHex(d.statement.subarray(256, 320)))
          throw new Error("Spend differs from delivery");
        burn(a);
        burn(b);
        // spendPrivate appends nonzero outputs in order before ShieldedSpend.
        // Match backwards so identical commitments retain distinct leaf indices.
        const indices = [-1, -1, -1];
        for (let slot = 2; slot >= 0; slot--) {
          const commitment = word(d, 128 + slot * 32);
          if (commitment === zero) continue;
          const leaf = recent.pop();
          if (!leaf || leaf.tx !== tx || leaf.commitment !== commitment ||
              leaf.blockNumber !== blockNumber || leaf.blockHash !== blockHash)
            throw new Error("Spend output differs from vault leaf");
          indices[slot] = leaf.index;
        }
        positions.set(d, indices);
        pending = d;
      } else if (kind === flash || kind === escrow) {
        hex(log.data, kind === flash ? 128 : 96);
        burn(b);
      } else throw new Error("Unknown vault event");
      recent.length = 0;
    }
  }
  if (pending || positions.size !== statements.size || BigInt(next) !== total)
    throw new Error("Incomplete vault spend history");
  const nullifiers = new Uint8Array(spent.size * 32);
  let offset = 0;
  for (const nf of spent) {
    nullifiers.set(hexToBytes(nf), offset);
    offset += 32;
  }
  return { leaves, nullifiers, positions, deposits };
}
