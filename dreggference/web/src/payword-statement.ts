import { keccak_256 } from "@noble/hashes/sha3.js";
import { checkedReceipt, poolInfo, statement, type Account, type Tx } from "./coreceipt";
import { base58ToBytes, bytesToHex as hex, concatBytes, textBytes } from "./encoding";
import { PROGRAM, programAddress, type Deployment } from "./pool5-deployment";

export const PAYWORD = "3YAK5GhTe5g5rn1T6JqrvUT5ZewM22u7BvyvNKZJ51YZovxorTvsyikt3brj4ymMJ8eC3w7QLzee9bZcx33GvjtK";
export const BROWSER_PAYWORD = "6pWotjc1so3jzLtd5b7G9TM7s2eMr5Mz2btEBPCVGG8mPcJWLJYbN5wmEe9j5oicmPXga14mp7rgsbmkN3Lq63h";

function check(ok: unknown, message: string): asserts ok {
  if (!ok) throw Error(message);
}

// Mirrors settle_or_refund_pool5_payword (opcode 102, direct D12) and
// Pool5PayWordSettlePublic. A tick count or payment amount isn't public.
export function inspectPayword(tx: Tx, p: Account, sig: string, active: Deployment) {
  const { meta, slot } = tx, m = tx.transaction.message, l = meta.loadedAddresses;
  const keys = [...m.accountKeys, ...(l?.writable ?? []), ...(l?.readonly ?? [])];
  const calls = m.instructions.filter(i => keys[i.programIdIndex] === PROGRAM &&
    i.data.length <= 1800 && base58ToBytes(i.data)[0] === 102);
  if (!calls.length) return;
  const ix = calls[0]!, b = base58ToBytes(ix.data);
  const info = poolInfo(p, active), pool = { ...info, vk: info.paywordKey };
  const key = (i: number) => keys[ix.accounts[i]!]!;
  const stage = key(1), solver = key(0), marker = key(3);
  check(calls.length === 1 && b.length === 177 && tx.transaction.signatures[0] === sig &&
    meta.err === null && Number.isSafeInteger(slot) && slot > 0 && slot <= pool.slot &&
    [7, 8].includes(ix.accounts.length) && ix.accounts[0]! < m.header.numRequiredSignatures &&
    key(2) === pool.address && key(5) === pool.verifier && key(6) === "11111111111111111111111111111111" &&
    ix.accounts.every(i => keys[i] && keys[i]!.length <= 44 && base58ToBytes(keys[i]!).length === 32) &&
    new Set([stage, solver, marker, pool.address]).size === 4, "Expected a successful Pool5 PayWord close");
  const close = meta.innerInstructions.find(x => x.index === m.instructions.indexOf(ix))
    ?.instructions.filter(i => keys[i.programIdIndex] === pool.verifier);
  const prefix = "Program return: " + pool.verifier + " ";
  const logs = meta.logMessages.filter(s => s.startsWith(prefix));
  check(close?.length === 1 && close[0]!.accounts.length === 2 && keys[close[0]!.accounts[0]!] === solver &&
    keys[close[0]!.accounts[1]!] === stage && close[0]!.data.length === 1 && base58ToBytes(close[0]!.data)[0] === 7 &&
    meta.postBalances[ix.accounts[1]!] === 0 && logs.length === 1, "Missing PayWord verifier close");
  const receipt = checkedReceipt(logs[0]!, pool.vk, pool);
  const nf = b.slice(33, 65), payee = b.slice(65, 97), refund = b.slice(97, 129);
  const view = new DataView(b.buffer, b.byteOffset, b.byteLength);
  const expiry = view.getBigUint64(129, true), settle = view.getBigUint64(137, true);
  check(nf.some(Boolean) && hex(base58ToBytes(marker)) ===
    hex(programAddress(PROGRAM, textBytes("poolnull"), pool.id, nf)), "PayWord nullifier marker mismatch");
  check((settle === 0n && payee.some(Boolean)) ||
    (settle === 1n && BigInt(slot) >= expiry && !payee.some(Boolean) && refund.some(Boolean)),
    "Invalid PayWord mode, expiry or output");
  const mode: "ticks" | "refund" = settle === 0n ? "ticks" : "refund";
  const token = ix.accounts.length === 8 ? base58ToBytes(key(7)) : new Uint8Array(32);
  const binding = keccak_256(concatBytes(textBytes("DRGPAYW/SETTLE/v1"), base58ToBytes(PROGRAM),
    pool.id, pool.scope, b.slice(129, 145), base58ToBytes(key(4)), token, b.slice(145)));
  const words = concatBytes(b.slice(1, 33), pool.scope, b.slice(33, 145), binding);
  const expected = hex(receipt.slice(40, 72));
  check(statement(words) === expected, "PayWord statement differs from verifier receipt");
  function rootForEdit(changed: boolean) {
    const offset = mode === "ticks" ? 96 : 128;
    const trial = words.slice();
    if (changed) trial[offset] = trial[offset]! ^ 1;
    return statement(trial);
  }
  const released = meta.preBalances[ix.accounts[1]!]!;
  const pre = meta.preBalances[ix.accounts[3]!]!, post = meta.postBalances[ix.accounts[3]!]!;
  check([released, pre, post].every(Number.isSafeInteger) && released > 0 && pre >= 0 && post >= pre,
    "Invalid PayWord stage or nullifier balance");
  return {
    pool, stage, expected, words, rootForEdit, nf: hex(nf), proceeds: hex(mode === "ticks" ? payee : refund),
    payee: hex(payee), refund: hex(refund), mode, expiry, solver, marker, inputRoot: hex(b.slice(1, 33)),
    released, retained: post - pre, receipt: hex(receipt), tier: receipt[74]!,
    proofBytes: new DataView(receipt.buffer).getUint32(76, true),
  };
}
