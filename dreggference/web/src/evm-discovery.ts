import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, hexToBytes, textBytes } from "./encoding";
import { readEvmSnapshot, type Provider } from "./evm-snapshot";
import type { VaultWasm } from "./vault";

export const evmMemoHash = (bytes: Uint8Array) => keccak_256(bytes);

/** Discover authenticated delivery at a caller-pinned vault and router.
 * The RPC still supplies chain truth. This reader does not prove finality. */
export async function discoverEvmPayments(provider: Provider, wallet: VaultWasm,
  vault: string, router: string, deployment = 0n) {
  const rpc=(method:string,...params:unknown[])=>provider.request({method,params});
  const topic="0x"+bytesToHex(keccak_256(textBytes("Delivery(bytes32,bytes32,bytes)")));
  const block=await rpc("eth_blockNumber") as string;
  const before=await rpc("eth_getBlockByNumber",block,false) as {hash:string};
  const scopeRaw=await rpc("eth_call",{to:vault,data:"0xccd666bf"},block) as string;
  const scope=hexToBytes(scopeRaw,32);
  const logs=await rpc("eth_getLogs",{address:router,topics:[topic],
    fromBlock:"0x"+deployment.toString(16),toBlock:block});
  if (!Array.isArray(logs)) throw new Error("Missing delivery history");
  const found=[];
  const seen=new Set<string>();
  for (const log of logs) {
    if (log.removed || log.address.toLowerCase()!==router.toLowerCase() ||
        log.topics?.length!==3 || log.topics[0]!==topic)
      throw new Error("Unexpected delivery log");
    const raw=hexToBytes(log.data,6464);
    const word=(at:number)=>BigInt("0x"+bytesToHex(raw.subarray(at,at+32)));
    if(word(0)!==32n || word(32)!==6386n || raw.subarray(6450).some(x=>x!==0))
      throw new Error("Invalid delivery framing");
    const memo=raw.slice(64,6450);
    if("0x"+bytesToHex(keccak_256(memo))!==log.topics[2])
      throw new Error("Delivery digest mismatch");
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
      if(seen.has(id)) continue;
      const s=await readEvmSnapshot(provider,wallet,vault,deployment,{invoice:note.commitment});
      if(s.state!=="verified" || s.hash!==before.hash)
        throw new Error("Delivery snapshot changed or note unpublished");
      if(bytesToHex(s.commitments[0]!)!==id) throw new Error("Wrong delivered commitment");
      seen.add(id);
      found.push({note,snapshot:s});
    }
  }
  const after=await rpc("eth_getBlockByNumber",block,false) as {hash:string};
  if(after.hash!==before.hash) throw new Error("Delivery snapshot changed");
  return found;
}
