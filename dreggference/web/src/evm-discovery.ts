import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes } from "./encoding";
import { readEvmHeader, verifyEvmPaths, type Provider } from "./evm-snapshot";
import { appendEvmPaths, checkEvmOpening, refreshEvmPaths, type EvmOpening } from "./evm-path-refresh";
import { evmLogPages, readEvmSpendHistory, type EthDeposit } from "./evm-spent";
import type { EvmNote, VaultWasm } from "./vault";

export const evmMemoHash = (bytes: Uint8Array) => keccak_256(bytes);

/** Spend statements pack uint128 amount and address recipient without ABI
 * padding. Reject noncanonical padding before reproducing that digest. */
export function evmSpendDigest(statement: Uint8Array): Uint8Array {
  if (statement.length !== 352 || statement.subarray(256,272).some(Boolean) ||
      statement.subarray(288,300).some(Boolean)) throw new Error("Invalid delivery statement");
  return keccak_256(concatBytes(textBytes("DRGPOOL5/EVM/SPEND/v1"),
    statement.subarray(0,256),statement.subarray(272,288),statement.subarray(300,352)));
}

function rpcHex(value: unknown, bytes?: number): string {
  if (typeof value !== "string" || !/^0x[0-9a-f]+$/i.test(value) ||
      (bytes !== undefined && value.length !== 2 + bytes * 2))
    throw new Error("Malformed Ethereum RPC result");
  return value.toLowerCase();
}

async function readDeliveries(provider: Provider, router: string, deployment: bigint, block: string, scope: Uint8Array) {
  const topic="0x"+bytesToHex(keccak_256(textBytes("Delivery(bytes32,bytes32,bytes)")));
  const deliveries=[];
  for await (const logs of evmLogPages(provider,router,[topic],deployment,block)) for (const log of logs) {
    if (log.topics.length!==3 || rpcHex(log.topics[0],32)!==topic)
      throw new Error("Unexpected delivery log");
    const statementHash=rpcHex(log.topics[1],32);
    const cash = typeof log.data === "string" && log.data.length === 2 + 416 * 2;
    const raw=hexToBytes(log.data,cash ? 416 : 6816);
    const word=(at:number)=>BigInt("0x"+bytesToHex(raw.subarray(at,at+32)));
    if(word(0)!==32n || word(32)!==(cash ? 352n : 6738n) || raw.subarray(6802).some(x=>x!==0))
      throw new Error("Invalid delivery framing");
    const statement=raw.subarray(64,416);
    if(cash && (statement.subarray(128,224).some(x=>x!==0) || !word(320) || !word(352)))
      throw new Error("Invalid cash-out statement");
    if(bytesToHex(statement.subarray(0,32))!==bytesToHex(scope))
      throw new Error("Invalid delivery statement");
    const digest=evmSpendDigest(statement);
    if("0x"+bytesToHex(digest)!==statementHash) throw new Error("Delivery statement digest mismatch");
    const memo=raw.subarray(416,6802);
    const memoHash=bytesToHex(keccak_256(memo));
    if("0x"+memoHash!==rpcHex(log.topics[2],32) || memoHash!==bytesToHex(statement.subarray(320,352)))
      throw new Error("Delivery digest mismatch");
    deliveries.push({statement,memo,transactionHash:rpcHex(log.transactionHash,32),
      blockNumber:BigInt(log.blockNumber),blockHash:rpcHex(log.blockHash,32)});
  }
  return deliveries;
}

type Placed = {statement: Uint8Array; memo: Uint8Array; indices: number[]};
async function openDeliveries(wallet: VaultWasm, scope: Uint8Array, deliveries: Placed[]) {
  const owned=[];
  for (const delivery of deliveries) {
    const {statement,memo}=delivery;
    if(!memo.length) continue;
    let opened;
    try { opened=await wallet.discoverEvmNotes(scope,memo); }
    catch (error) {
      // The proof commits to ciphertext bytes, not their decryptability.
      // One malformed delivery cannot suppress later legitimate records.
      if (error instanceof Error && error.message.includes("Invalid EVM memo")) continue;
      throw error;
    }
    for (const note of opened) {
      const id=bytesToHex(note.commitment);
      // Authenticated ciphertext can still contain an unrelated old note.
      // Only its exact output slot in this verified spend is a delivery.
      if(!Number.isInteger(note.slot) || note.slot<0 || note.slot>2 ||
          id!==bytesToHex(statement.subarray(128+32*note.slot,160+32*note.slot))) continue;
      owned.push({note,delivery});
    }
  }
  return owned;
}

type WalletNote = EvmNote & { slot: number; asset: Uint8Array; commitment: Uint8Array };
const ethSelectors = ["depositEth", "depositEthAndCommit"].map(name =>
  "0x" + bytesToHex(keccak_256(textBytes(name + "(bytes32,bytes32,bytes24)")).slice(0,4)));

/** Fetch every ETH deposit transaction before filtering for this wallet.
 * Internal calls (e.g. from a factory) don't expose the vault calldata here. */
async function readEthDeposits(provider: Provider, wallet: VaultWasm, vault: string, deposits: EthDeposit[]) {
  const direct = [];
  for (const { tx, blockHash, blockNumber, amount, commitment, index } of deposits) {
    const transaction = await provider.request({method:"eth_getTransactionByHash", params:[tx]}) as
      {hash:unknown; blockHash:unknown; blockNumber:unknown; to:unknown; value:unknown; input:unknown} | null;
    if (!transaction || rpcHex(transaction.hash,32)!==tx || rpcHex(transaction.blockHash,32)!==blockHash ||
        BigInt(rpcHex(transaction.blockNumber))!==blockNumber)
      throw new Error("Missing or inconsistent ETH deposit transaction");
    if (transaction.to===null || rpcHex(transaction.to,20)!==vault) continue;
    // The vault accepts extra calldata beyond its three fixed ABI arguments.
    const input = rpcHex(transaction.input);
    if (!ethSelectors.includes(input.slice(0,10)) || input.length < 202 || input.length%2 ||
        BigInt(rpcHex(transaction.value))!==amount)
      throw new Error("Invalid ETH deposit calldata or value");
    const data = hexToBytes(input.slice(0,202),100);
    if (data.subarray(92).some(Boolean)) throw new Error("Invalid ETH deposit salt padding");
    const note = {slot:-1, asset:new Uint8Array(32), amount, ownerRoot:data.slice(4,36),
      appTag:data.slice(36,68), salt:data.slice(68,92), commitment:hexToBytes(commitment)};
    if ("0x"+bytesToHex(await wallet.evmCommitment(note.asset,note))!==commitment)
      throw new Error("ETH deposit commitment mismatch");
    // The ordinary JoinSplit circuit accepts only standard inputs.
    if (!note.appTag.some(Boolean)) direct.push({index,note});
  }
  return direct;
}

/** Published delivery history, including already spent notes. Every output
 * must have its own vault insertion, even when its root is still pending. */
export async function discoverEvmPayments(provider: Provider, wallet: VaultWasm,
  vault: string, router: string, deployment = 0n) {
  return scanPayments(provider,wallet,vault,router,deployment,"history");
}

/** Published, owned and unspent encrypted deliveries only. */
export async function discoverUnspentEvmPayments(provider: Provider, wallet: VaultWasm,
  vault: string, router: string, deployment = 0n) {
  return scanPayments(provider,wallet,vault,router,deployment,"unspent");
}

/** Also recover direct, standard ETH deposits (slot -1) after a cold start.
 * The public RPC transcript is independent of which notes this wallet opens. */
export async function discoverWalletEvmPayments(provider: Provider, wallet: VaultWasm,
  vault: string, router: string, deployment = 0n) {
  return scanPayments(provider,wallet,vault,router,deployment,"wallet");
}

type Header = Awaited<ReturnType<typeof readEvmHeader>>["status"];
type Checkpoint = {
  status: Header; router: string; deployment: bigint; ethLiability: bigint;
  leaves: Uint8Array; nullifiers: Uint8Array;
  direct: Awaited<ReturnType<typeof readEthDeposits>>;
  placed: Placed[]; edge: [EvmOpening,EvmOpening] | undefined;
};

/** One instance per unlocked session. Cache public chain inputs only. Which
 * payments open, their value and whether they survive never affect the cursor. */
export function createEvmWalletScanner() {
  const cursor: { head?: Checkpoint } = {};
  return (provider: Provider, wallet: VaultWasm, vault: string, router: string, deployment = 0n,
    expectedEthLiability?: bigint, previous?: Displayed) =>
    scanPayments(provider,wallet,vault,router,deployment,"wallet",cursor,expectedEthLiability,previous);
}

async function extendsCheckpoint(provider: Provider, status: Header, router: string,
  deployment: bigint, saved: Checkpoint) {
  const prev = saved.status;
  if (saved.router !== router || saved.deployment !== deployment || prev.to !== status.to ||
      prev.chainId !== status.chainId || prev.scope !== status.scope ||
      prev.count > status.count || BigInt(prev.block) > BigInt(status.block)) return false;
  if (prev.block === status.block) return prev.hash === status.hash;
  const header = await provider.request({method:"eth_getBlockByNumber", params:[prev.block,false]}) as
    { hash: unknown } | null;
  return header !== null && rpcHex(header.hash,32) === prev.hash;
}

type Snapshot = Awaited<ReturnType<typeof verifyEvmPaths>>;
type Displayed = readonly {snapshot: Snapshot}[];

// Retain just the public frontier and dummy path. Borrow owned paths from
// the live display. Missing positions use ordinary Wasm reconstruction.
async function walletPaths(wallet: VaultWasm, status: Header, leaves: Uint8Array,
  indices: number[], prefix: Checkpoint | undefined, previous: Displayed) {
  const last = Number(status.count)-1;
  const wanted = new Set([0,last,...indices]);
  const known = new Map<number,EvmOpening>();
  if (prefix?.edge) {
    const old = prefix.status;
    const [boundary,zero] = prefix.edge;
    known.set(boundary.index,boundary);
    known.set(0,zero);
    for (const {snapshot:s} of previous) {
      const i = s.indices[0];
      if (!wanted.has(i) || known.has(i) || s.current !== old.current || s.count !== old.count ||
          s.chainId !== old.chainId || s.to !== old.to || s.scope !== old.scope) continue;
      known.set(i,{index:i,commitment:leaves.slice(32*i,32*i+32),path:s.paths[0].slice()});
    }
    if (status.count > old.count) {
      const extra = indices.filter(i=>i >= old.count);
      const {update,boundary:next,openings} = appendEvmPaths(old,status,boundary,
        leaves.subarray(32*Number(old.count)),extra);
      const retained = [...known.values()].filter(o=>wanted.has(o.index));
      known.clear();
      for (const o of refreshEvmPaths(old,status,retained,update)) known.set(o.index,o);
      for (const o of openings) known.set(o.index,o);
      known.set(last,next);
    } else {
      for (const o of known.values()) checkEvmOpening(status,o);
    }
  }
  // Each Wasm traversal already returns two arbitrary paths. On cold
  // recovery, collect the boundary, dummy and owned positions in pairs.
  const missing = [...wanted].filter(i => !known.has(i));
  for (let n = 0; n < missing.length; n += 2) {
    const a = missing[n]!, b = missing[n+1] ?? a;
    const s = await verifyEvmPaths(wallet,status,leaves,[a,b]);
    known.set(a,{index:a,commitment:s.commitments[0]!,path:s.paths[0]});
    if (b !== a) known.set(b,{index:b,commitment:s.commitments[1]!,path:s.paths[1]});
  }
  const zero = known.get(0)!;
  const edge: [EvmOpening,EvmOpening] = [known.get(last)!,zero];
  const snapshot = (i: number): Snapshot => {
    const note = known.get(i)!;
    return {...status,state:"verified",root:hexToBytes(status.current,32),poolScope:hexToBytes(status.scope,32),
      paths:[note.path.slice(),zero.path.slice()],indices:[i,0],commitments:[note.commitment.slice(),zero.commitment.slice()]};
  };
  return {edge,snapshot};
}

async function scanPayments(provider: Provider, wallet: VaultWasm, vault: string, router: string,
  deployment: bigint, mode: "history" | "unspent" | "wallet", cursor?: { head?: Checkpoint },
  expectedEthLiability?: bigint, previous?: Displayed) {
  const includeDeposits=mode==="wallet";
  const {status,checkRoot,stable}=await readEvmHeader(provider,vault,deployment);
  const scope=hexToBytes(status.scope,32);
  if (status.count) await checkRoot();
  router=rpcHex(router.trim(),20);
  const saved=cursor?.head;
  const prefix=saved && await extendsCheckpoint(provider,status,router,deployment,saved) ? saved : undefined;
  const from=prefix ? BigInt(prefix.status.block)+1n : deployment;
  const deliveries=await readDeliveries(provider,router,from,status.block,scope);
  const {positions,leaves,nullifiers,deposits}=await readEvmSpendHistory(provider,status,from,deliveries,includeDeposits,prefix);
  // Only the standalone paymentVault has exactly these ETH liability writers.
  // Its pinned liability also catches an omitted full exit with no new leaf.
  let ethLiability=prefix?.ethLiability ?? 0n;
  for (const deposit of deposits) ethLiability+=deposit.amount;
  const placed=prefix?.placed.slice() ?? [];
  for (const d of deliveries) {
    // A cash-out can burn funds without changing the root or delivering a memo.
    if (!d.statement.subarray(224,256).some(Boolean))
      ethLiability-=BigInt("0x"+bytesToHex(d.statement.subarray(272,288)));
    if (d.memo.length) placed.push({statement:d.statement,memo:d.memo,indices:positions.get(d)!});
  }
  if (expectedEthLiability !== undefined && expectedEthLiability !== ethLiability)
    throw new Error("ETH history disagrees with vault liability. Check the provider and reload.");
  const direct=prefix?.direct.slice() ?? [];
  const owned=new Map<number,WalletNote>();
  if (includeDeposits) {
    for (const d of await readEthDeposits(provider,wallet,status.to,deposits)) direct.push(d);
    const owner=bytesToHex((await wallet.descriptor()).ownerRoot);
    for (const {index,note} of direct) if (bytesToHex(note.ownerRoot)===owner)
      owned.set(index,cursor ? structuredClone(note) : note);
  }
  for (const {note,delivery} of await openDeliveries(wallet,scope,placed)) {
    const index=delivery.indices[note.slot];
    if (index===undefined || index<0) throw new Error("Missing delivery position");
    owned.set(index,note);
  }
  const available: number[]=[];
  for (const [index,note] of owned) {
    // spendPrivate inserts immediately. A later commitRoot can publish
    // the verified placement, so pending leaves are not yet spendable.
    if (index>=status.count) continue;
    if (mode!=="history" && await wallet.evmNoteSpent(scope,note.commitment,index,nullifiers)) continue;
    available.push(index);
  }
  const local = previous && status.count ? await walletPaths(wallet,status,leaves,available,prefix,previous) : undefined;
  const found=[];
  for (const index of available) {
    const snapshot=local ? local.snapshot(index) : await verifyEvmPaths(wallet,status,leaves,[index,0]);
    found.push({note:owned.get(index)!,snapshot});
  }
  // Verify the root even when no surviving payment needs a membership path.
  if (!local && status.count && !found.length) await verifyEvmPaths(wallet,status,leaves,[0,0]);
  await stable();
  if (cursor && cursor.head === saved) {
    // Keep the last complete prefix while a commit is pending or the public
    // history exceeds the session budget. Replay the entire tail next time.
    if (!prefix) delete cursor.head;
    if (status.count === status.total && status.count <= 65536n && nullifiers.length <= 65536*32 &&
        placed.length <= 2048 && direct.length <= 16384)
      cursor.head={status,router,deployment,ethLiability,leaves,nullifiers,placed,direct,edge:local?.edge};
  }
  return found;
}
