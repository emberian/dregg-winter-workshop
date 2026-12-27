// SPDX-License-Identifier: AGPL-3.0-or-later
// What a page reads of an EVM chain for an order that leaves the ledger (`panzk_zkvm::solana_squared::reverse_order`), by the user's own Ethereum wallet: that the contract is the one it knows, and
// what a block which the network follows shows of the receipt. The bytes are checked here against the hash that the network has, and every node checks them again.
import type { Node } from "../../wallet-ext/src/node.ts";
import type { Outbound, Unpaid } from "../../wallet-ext/src/ledger.ts";
import { hex, unhex } from "../../wallet-ext/src/wire.ts";
import type { Eip1193 } from "../evm_onboarding.ts";
import { type Bytes, accountKey, be, big, decodeAccount, decodeHeader, keccak, mptLookup, openSlot, rlpBytes, rlpList } from "../interchain_atomic.ts";
import { followedHeads } from "./venue.ts";

type Row = Record<string, unknown>;
const NUMBER = true, BYTES = false;
/** An execution header's fields in their order, and after the first fifteen those that some fork added. One of a fork to come gives another hash, and the block is refused. */
const FIRST = [["parentHash", BYTES], ["sha3Uncles", BYTES], ["miner", BYTES], ["stateRoot", BYTES], ["transactionsRoot", BYTES], ["receiptsRoot", BYTES], ["logsBloom", BYTES], ["difficulty", NUMBER],
  ["number", NUMBER], ["gasLimit", NUMBER], ["gasUsed", NUMBER], ["timestamp", NUMBER], ["extraData", BYTES], ["mixHash", BYTES], ["nonce", BYTES]] as const;
const LATER = [["baseFeePerGas", NUMBER], ["withdrawalsRoot", BYTES], ["blobGasUsed", NUMBER], ["excessBlobGas", NUMBER], ["parentBeaconBlockRoot", BYTES], ["requestsHash", BYTES],
  ["blockAccessListHash", BYTES], ["slotNumber", NUMBER]] as const;

function bytes(v: unknown, what: string): Bytes {
  if (typeof v !== "string" || !/^0x(?:[0-9a-fA-F]{2})*$/.test(v)) throw new Error(`The Ethereum wallet answered with no ${what}.`);
  return unhex(v.slice(2).toLowerCase());
}
function quantity(v: unknown, what: string): Bytes {
  if (typeof v !== "string" || !/^0x[0-9a-fA-F]{1,64}$/.test(v)) throw new Error(`The Ethereum wallet answered with no ${what}.`);
  const n = BigInt(v).toString(16);
  return n === "0" ? new Uint8Array() : unhex(n.length % 2 ? "0" + n : n);
}
/** The header of the block that `eth_getBlockByHash` tells of, which has the hash `want`. */
export function headerOf(block: unknown, want: string): Bytes {
  if (!block || typeof block !== "object") throw new Error("The Ethereum wallet’s node does not have the block that the network follows.");
  const b = block as Row, one = ([name, number]: readonly [string, boolean]) => rlpBytes(number ? quantity(b[name], name) : bytes(b[name], name));
  const raw = rlpList([...FIRST.map(one), ...LATER.filter(([name]) => b[name] !== undefined && b[name] !== null).map(one)]);
  if (hex(keccak(raw)) !== want) throw new Error("The Ethereum wallet’s node gave another block than the network follows.");
  return raw;
}

/** What a followed block shows of an order. `claimant` is the Solana address that whoever paid has the lamports at, and `null` where nobody has paid. */
export type Seen = { block: bigint; time: bigint; claimant: string | null; shown: Unpaid };

const chainOf = (o: Outbound) => "0x" + BigInt(o.asked.chainId).toString(16);
async function onChain(wallet: Eip1193, o: Outbound): Promise<void> {
  if (await wallet.request({ method: "eth_chainId" }) !== chainOf(o)) throw new Error("Switch the Ethereum wallet to the chain of this order.");
}

/** Read the order's receipt after the highest block of its chain that the network follows. */
export async function receipt(wallet: Eip1193, node: Pick<Node, "chains">, o: Outbound): Promise<Seen> {
  await onChain(wallet, o);
  const chains = await node.chains(), head = chains && followedHeads(chains).find(h => h.kind === "EVM" && h.chain === o.asked.chainId);
  if (!head?.hash || head.height === null) throw new Error("The network follows no block of this chain yet.");
  const at = "0x" + head.height.toString(16);
  const [block, proof] = await Promise.all([wallet.request({ method: "eth_getBlockByHash", params: ["0x" + head.hash, false] }),
    wallet.request({ method: "eth_getProof", params: ["0x" + o.asked.delivery, ["0x" + o.slot], at] })]);
  const header = headerOf(block, head.hash), h = decodeHeader(header, "The block");
  const p = proof as { accountProof?: unknown; storageProof?: { proof?: unknown }[] } | null;
  const nodes = (l: unknown) => { if (!Array.isArray(l)) throw new Error("The Ethereum wallet’s node gives no proofs of storage."); return l.map(x => bytes(x, "proof")); };
  const account = nodes(p?.accountProof), storage = nodes(p?.storageProof?.[0]?.proof);
  const leaf = mptLookup(h.stateRoot, accountKey(unhex(o.asked.delivery)), account, "The contract");
  if (!leaf) throw new Error("There is no delivery contract at this address in that block.");
  const word = openSlot(decodeAccount(leaf, "The contract"), big(unhex(o.slot)), storage, "The receipt");
  return { block: head.height, time: h.timestamp, claimant: word === 0n ? null : hex(be(word, 32)), shown: { header: hex(header), account: account.map(hex), storage: storage.map(hex) } };
}

/** Whether what `seen` shows gives the lamports back: nobody paid, and nobody can any more, since the contract takes no payment after the last time. */
export const overdue = (o: Outbound, seen: Seen): boolean => seen.claimant === null && seen.time > BigInt(o.asked.expiry);

/** That the contract, whose word alone sends the lamports away, has the code that this page was built for. */
export async function checkDeliveryCode(wallet: Eip1193, chainId: number, delivery: string, codeHash: string): Promise<void> {
  if (await wallet.request({ method: "eth_chainId" }) !== "0x" + chainId.toString(16)) throw new Error("Switch the Ethereum wallet to the chain that you send to.");
  const code = bytes(await wallet.request({ method: "eth_getCode", params: ["0x" + delivery, "latest"] }), "code");
  if (!code.length || hex(keccak(code)) !== codeHash) throw new Error("The delivery contract has another code than this page was built for. Nothing was locked.");
}
