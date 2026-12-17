// DirectP3Lab local-only wallet transaction encoder. The caller pins the
// deployment and supplies a distinct local fee account for this exit.
import {keccak_256} from "@noble/hashes/sha3.js";
import {bytesToHex, concatBytes, textBytes} from "./encoding";
import type {Provider} from "./evm-snapshot";

const word = (x:number) => x.toString(16).padStart(64,"0");
const selector = (s:string) => "0x"+bytesToHex(keccak_256(textBytes(s)).slice(0,4));

function encodeBytesCall(signature:string, ...args:Uint8Array[]) {
  let head="",body="";
  for(const bytes of args) {
    head+=word(32*args.length+body.length/2);
    body+=word(bytes.length)+bytesToHex(bytes).padEnd(Math.ceil(bytes.length/32)*64,"0");
  }
  return selector(signature)+head+body;
}

function checkFullWithdrawal(statement:Uint8Array) {
  const empty = bytesToHex(keccak_256(concatBytes(textBytes("DRGPN5K"),
    statement.subarray(224, 256), new Uint8Array(16 + 32 + 32 + 24))));
  if (bytesToHex(statement.subarray(128, 224)) !== empty.repeat(3)
      || statement.subarray(256, 272).some(Boolean) || !statement.subarray(272, 288).some(Boolean)
      || statement.subarray(288, 300).some(Boolean) || !statement.subarray(300, 320).some(Boolean))
    throw new Error("Full withdrawal requires a positive payout, destination and three empty notes");
}

export function encodeDeliveredSpend(statement:Uint8Array, memo:Uint8Array, proof:Uint8Array) {
  const cash = memo.length === 0 && bytesToHex(proof.slice(0,8)) === bytesToHex(textBytes("DWWP3S03"));
  if(statement.length!==352 || (!cash && memo.length!==6386) || bytesToHex(keccak_256(memo))!==bytesToHex(statement.slice(320)) ||
      !["DWWP3N01","DWWP3S03"].some(tag=>bytesToHex(proof.slice(0,8))===bytesToHex(textBytes(tag)))) throw new Error("Invalid delivered spend");
  if (cash) checkFullWithdrawal(statement);
  return encodeBytesCall("spendDelivered(bytes,bytes,bytes)",statement,memo,proof);
}

/** ExitP has no envelope. Check the frame length from p3_exit_wire::frame
 * and P3ExitPCS.profile. Only the number of Merkle siblings varies. */
export function checkExitPBody(body:Uint8Array) {
  const fixed = 2600 + (3696 - 536) + 3624 + 27*128 + (22+18)*192 + (27+22+18)*64;
  const siblings = (body.length - fixed) / 32;
  if (!Number.isInteger(siblings) || siblings < 0 || siblings > 27*19 + 22*18 + 18*17)
    throw new Error("Unexpected ExitP proof length.");
}

/** Local atomicWithExit router. Keep the original eleven statement words intact. */
export function encodeExitP(statement:Uint8Array, proofBytes:Uint8Array) {
  const a = statement.subarray(64,96), b = statement.subarray(96,128);
  if (statement.length !== 352 || !a.some(Boolean) || !b.some(Boolean) || bytesToHex(a) === bytesToHex(b)
      || statement.subarray(224,256).some(Boolean)
      || bytesToHex(statement.subarray(320)) !== bytesToHex(keccak_256(new Uint8Array())))
    throw new Error("ExitP requires a full ETH withdrawal with distinct nullifiers and no memo.");
  checkFullWithdrawal(statement);
  checkExitPBody(proofBytes);
  return encodeBytesCall("exitPrivate(bytes,bytes)",statement,proofBytes);
}

export async function submitLocalExit(provider:Provider, from:string, router:string, vault:string,
  statement:Uint8Array,memo:Uint8Array,proof:Uint8Array) {
  if(await provider.request({method:"eth_chainId",params:[]})!=="0x7a69") throw new Error("Expected local Osaka");
  const send=async (to:string,data:string)=>{
    const result=await provider.request({method:"eth_sendTransaction",params:[{from,to,data,value:"0x0"}]});
    if(typeof result!=="string" || !/^0x[0-9a-f]{64}$/i.test(result)) throw new Error("Missing transaction ID");
    // The node may return a transaction ID before mining the next block.
    // Poll only the submitted ID and never send a second spend on timeout.
    for(let i=0;i<100;i++) {
      const r=await provider.request({method:"eth_getTransactionReceipt",params:[result]}) as
        {status?:string,transactionHash?:string,from?:string,to?:string}|null;
      if(r) {
        if(r.status!=="0x1" || r.transactionHash!==result || r.from!==from || r.to!==to)
          throw new Error("Local transaction did not settle");
        return result;
      }
      await new Promise(resolve=>setTimeout(resolve,20));
    }
    throw new Error("Local confirmation timed out for "+result);
  };
  const spend=await send(router,encodeDeliveredSpend(statement,memo,proof));
  const publication=memo.length ? await send(vault,selector("commitRoot()")) : null;
  return {spend,publication};
}
