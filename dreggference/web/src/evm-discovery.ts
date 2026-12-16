import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes } from "./encoding";
import { EvmInvoiceMissing, readEvmSnapshot, readEvmHeader, verifyEvmPaths, type Provider } from "./evm-snapshot";
import { readEvmSpendHistory } from "./evm-spent";
import type { VaultWasm } from "./vault";

export const evmMemoHash = (bytes: Uint8Array) => keccak_256(bytes);

function rpcHex(value: unknown, bytes?: number): string {
  if (typeof value !== "string" || !/^0x[0-9a-f]+$/i.test(value) ||
      (bytes !== undefined && value.length !== 2 + bytes * 2))
    throw new Error("Malformed Ethereum RPC result");
  return value.toLowerCase();
}

/** Discover authenticated delivery at a caller-pinned vault and router.
 * The RPC still supplies chain truth. This reader does not prove finality. */
export async function discoverEvmPayments(provider: Provider, wallet: VaultWasm,
  vault: string, router: string, deployment = 0n) {
  vault=rpcHex(vault.trim(),20);
  router=rpcHex(router.trim(),20);
  const rpc=(method:string,...params:unknown[])=>provider.request({method,params});
  const chain=rpcHex(await rpc("eth_chainId"));
  const block=rpcHex(await rpc("eth_blockNumber"));
  if(deployment<0n || deployment>BigInt(block)) throw new Error("Check the deployment block");
  const blockHash=async()=>rpcHex((await rpc("eth_getBlockByNumber",block,false) as
    {hash?:unknown}|null)?.hash,32);
  const before=await blockHash();
  // readEvmSnapshot normally chooses the current head. All candidates must
  // instead use the same historical block as this delivery scan, even while
  // the chain advances. Its own chain/header checks still reach the provider.
  const pinned: Provider={request:args=>args.method==="eth_blockNumber"
    ? Promise.resolve(block) : provider.request(args)};
  const scopeRaw=await rpc("eth_call",{to:vault,data:"0xccd666bf"},block) as string;
  const scope=hexToBytes(scopeRaw,32);
  const deliveries=await readDeliveries(provider,router,deployment,block,scope);
  const found=[];
  const seen=new Set<string>();
  for (const {note,id} of await openDeliveries(wallet,scope,deliveries)) {
    if(seen.has(id)) continue;
    let s;
    try { s=await readEvmSnapshot(pinned,wallet,vault,deployment,{invoice:note.commitment}); }
    catch(error) {
      // Ciphertext authentication is not proof that its plaintext is an
      // output. Ignore invented/unpublished candidates, not RPC failures.
      if(error instanceof EvmInvoiceMissing) continue;
      throw error;
    }
    if(s.hash!==before || s.chainId!==chain || s.scope!==scopeRaw.toLowerCase())
      throw new Error("Delivery snapshot changed");
    if(s.state!=="verified") continue;
    if(bytesToHex(s.commitments[0]!)!==id) throw new Error("Wrong delivered commitment");
    seen.add(id);
    found.push({note,snapshot:s});
  }
  if(await blockHash()!==before || rpcHex(await rpc("eth_chainId"))!==chain)
    throw new Error("Delivery snapshot changed");
  return found;
}

async function readDeliveries(provider: Provider, router: string, deployment: bigint, block: string, scope: Uint8Array) {
  const rpc=(method:string,...params:unknown[])=>provider.request({method,params});
  const topic="0x"+bytesToHex(keccak_256(textBytes("Delivery(bytes32,bytes32,bytes)")));
  const logs=await rpc("eth_getLogs",{address:router,topics:[topic],
    fromBlock:"0x"+deployment.toString(16),toBlock:block});
  if (!Array.isArray(logs)) throw new Error("Missing delivery history");
  const deliveries=[];
  for (const log of logs) {
    if (!log || log.removed || rpcHex(log.address,20)!==router ||
        log.topics?.length!==3 || rpcHex(log.topics[0],32)!==topic)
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
    // Spend statements pack uint128 amount and address recipient without ABI
    // padding. Reject noncanonical padding before reproducing that digest.
    if(statement.subarray(256,272).some(x=>x!==0) || statement.subarray(288,300).some(x=>x!==0) ||
        bytesToHex(statement.subarray(0,32))!==bytesToHex(scope))
      throw new Error("Invalid delivery statement");
    const digest=keccak_256(concatBytes(textBytes("DRGPOOL5/EVM/SPEND/v1"),
      statement.subarray(0,256),statement.subarray(272,288),statement.subarray(300,352)));
    if("0x"+bytesToHex(digest)!==statementHash) throw new Error("Delivery statement digest mismatch");
    const memo=raw.slice(416,6802);
    const memoHash=bytesToHex(keccak_256(memo));
    if("0x"+memoHash!==rpcHex(log.topics[2],32) || memoHash!==bytesToHex(statement.subarray(320,352)))
      throw new Error("Delivery digest mismatch");
    deliveries.push({statement,memo,transactionHash:log.transactionHash as unknown});
  }
  return deliveries;
}

async function openDeliveries(wallet: VaultWasm, scope: Uint8Array, deliveries: Awaited<ReturnType<typeof readDeliveries>>) {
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
      owned.push({note,id,delivery});
    }
  }
  return owned;
}

/** Published, owned and unspent at one block on the delivery-only deployment.
 * The public RPC transcript is independent of which notes this wallet opens. */
export async function discoverUnspentEvmPayments(provider: Provider, wallet: VaultWasm,
  vault: string, router: string, deployment = 0n) {
  const {status,checkRoot,stable}=await readEvmHeader(provider,vault,deployment);
  const scope=hexToBytes(status.scope,32);
  if (status.count) await checkRoot();
  const deliveries=await readDeliveries(provider,rpcHex(router.trim(),20),deployment,status.block,scope);
  const {positions,leaves,nullifiers}=await readEvmSpendHistory(provider,status,deployment,deliveries);
  const found=[];
  const seen=new Set<number>();
  for (const {note,delivery} of await openDeliveries(wallet,scope,deliveries)) {
    const index=positions.get(delivery)?.[note.slot];
    if (index===undefined || index<0) throw new Error("Missing delivery position");
    if (index>=status.count || seen.has(index)) continue;
    seen.add(index);
    if (await wallet.evmNoteSpent(scope,note.commitment,index,nullifiers)) continue;
    const snapshot=await verifyEvmPaths(wallet,status,leaves,[index,0]);
    found.push({note,snapshot});
  }
  // Verify the root even when no surviving payment needs a membership path.
  if (status.count && !found.length) await verifyEvmPaths(wallet,status,leaves,[0,0]);
  await stable();
  return found;
}
