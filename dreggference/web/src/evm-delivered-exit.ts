// Wallet transaction encoders for the S03 router. The caller pins the deployment.
import {keccak_256} from "@noble/hashes/sha3.js";
import {bytesToHex, concatBytes, textBytes} from "./encoding";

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
  // WHIR folds 7 then 3: 27 rows of 128 Poly64 words, 17 rows of 8 Poly192.
  const fixed = 2600 + (4480 - 560) + 3624 + 27*1024 + 17*192 + (27+17)*64;
  const siblings = (body.length - fixed) / 32;
  if (!Number.isInteger(siblings) || siblings < 0 || siblings > 27*17 + 17*19)
    throw new Error("Unexpected ExitP proof length.");
}

/** The atomicWithExit router. Keep the original eleven statement words intact. */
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
