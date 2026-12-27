// SPDX-License-Identifier: AGPL-3.0-or-later
// Solana's JSON-RPC of a local network, passed on as it is, until it is told to damage what one node sends: then a bit of each piece of a
// batch's proof is turned over on its way to the vault, and the transaction is signed again with the node's own key. Everything else of the
// settlement goes through unharmed, the committee's certificate too. What the vault then does is the program's own doing.
//   PUT /fault/damage   that     PUT /fault/withhold   the pieces are not passed on at all, and the node is told that they were
//   DELETE /fault   stop         GET /fault            {on, touched, refused: [...]}
// For a local network only: it reads the keys of the node it stands before.
import { createPrivateKey, createPublicKey, sign } from "node:crypto";
import { createServer } from "node:http";

const CHECK_WRITE = 46;   // dsig_solana_wire::bridge_vault
const A = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
export const base58 = b => { let n = BigInt("0x" + (Buffer.from(b).toString("hex") || "0")), s = ""; for (; n; n /= 58n) s = A[Number(n % 58n)] + s; for (const x of b) { if (x) break; s = "1" + s; } return s; };
export const unbase58 = s => {
  let n = 0n;
  for (const c of s) { const d = A.indexOf(c); if (d < 0) throw new Error("not base58"); n = n * 58n + BigInt(d); }
  const h = n.toString(16);
  return Buffer.concat([Buffer.alloc(/^1*/.exec(s)[0].length), n ? Buffer.from(h.length % 2 ? "0" + h : h, "hex") : Buffer.alloc(0)]);
};

/** The parts of a transaction's bytes: legacy, version 0 and version 1. `of` is a region of the same bytes, so what is changed there is changed in the transaction. */
export function parts(tx) {
  let at = 0;
  const byte = () => { if (at >= tx.length) throw new Error("short transaction"); return tx[at++]; };
  const take = n => { if (at + n > tx.length) throw new Error("short transaction"); return tx.subarray(at, at += n); };
  const compact = () => { let n = 0; for (let s = 0; s < 21; s += 7) { const b = byte(); n |= (b & 127) << s; if (!(b & 128)) return n; } throw new Error("long length"); };
  if (tx[0] === 0x81) {
    at = 1;
    const signers = byte(); take(2);
    const mask = take(4).readUInt32LE(); take(32);
    const count = byte(), keys = Array.from({ length: byte() }, () => take(32));
    let bits = 0; for (let m = mask; m; m &= m - 1) bits++;
    take(4 * bits);
    const heads = Array.from({ length: count }, () => ({ program: byte(), accounts: byte(), size: take(2).readUInt16LE() }));
    const instructions = heads.map(h => { take(h.accounts); return { program: keys[h.program], data: take(h.size) }; });
    return { keys, instructions, message: tx.subarray(0, at), signatures: Array.from({ length: signers }, () => take(64)) };
  }
  const signatures = Array.from({ length: compact() }, () => take(64)), from = at;
  if (tx[at] & 128) at++;
  take(3);
  const keys = Array.from({ length: compact() }, () => take(32));
  take(32);
  const instructions = Array.from({ length: compact() }, () => { const program = keys[byte()]; take(compact()); return { program, data: take(compact()) }; });
  return { keys, instructions, message: tx.subarray(from), signatures };
}

const PKCS8 = Buffer.from("302e020100300506032b657004220420", "hex");
export function keyOf(seed) {
  const key = createPrivateKey({ key: Buffer.concat([PKCS8, seed]), format: "der", type: "pkcs8" });
  return { key, address: base58(Buffer.from(createPublicKey(key).export({ format: "jwk" }).x, "base64url")) };
}

const pieces = (p, program) => p.instructions.filter(i => base58(i.program) === program && i.data[0] === CHECK_WRITE);
/** Turn over a bit of each piece of a proof in `tx`, and sign it again. False when it has none, or somebody signed whose key is not here. */
export function damage(tx, program, keys) {
  const p = parts(tx), all = pieces(p, program);
  const signers = p.signatures.map((_, n) => keys.get(base58(p.keys[n])));
  if (!all.length || !signers.every(Boolean)) return false;
  for (const i of all) i.data[i.data.length - 1] ^= 1;
  p.signatures.forEach((s, n) => sign(null, p.message, signers[n]).copy(s));
  return true;
}

/** Stand at `port` before the RPC at `rpc`. `seeds` are the 32-byte secrets of whoever signs the node's transactions. */
export async function faultyL1({ port, rpc, program, seeds }) {
  const keys = new Map(seeds.map(s => { const k = keyOf(s); return [k.address, k.key]; }));
  const names = new Map(), told = { on: false, touched: 0, refused: [] };
  const through = async body => (await fetch(rpc, { method: "POST", headers: { "content-type": "application/json" }, body: JSON.stringify(body) })).json();
  const one = async call => {
    if (told.on && call.method === "sendTransaction" && call.params?.[1]?.encoding === "base64") {
      const tx = Buffer.from(call.params[0], "base64"), p = parts(tx), was = base58(p.signatures[0]);
      if (told.on === "withhold" && pieces(p, program).length) { told.touched++; return { jsonrpc: "2.0", id: call.id, result: was }; }
      if (told.on === "damage" && damage(tx, program, keys)) {
        names.set(was, base58(parts(tx).signatures[0]));
        told.touched++;
        call = { ...call, params: [tx.toString("base64"), ...call.params.slice(1)] };
        const reply = await through(call);
        if (reply.result) reply.result = was;
        return reply;
      }
    }
    // The node knows its transaction by the signature that it gave it.
    if (call.method === "getSignatureStatuses") call = { ...call, params: [call.params[0].map(s => names.get(s) ?? s), ...call.params.slice(1)] };
    if (call.method === "getTransaction") call = { ...call, params: [names.get(call.params[0]) ?? call.params[0], ...call.params.slice(1)] };
    const reply = await through(call);
    if (told.on && call.method === "sendTransaction" && reply.error) told.refused.push(String(reply.error.message).slice(0, 300));
    return reply;
  };
  const server = createServer(async (q, r) => {
    const say = (status, v) => { r.writeHead(status, { "content-type": "application/json" }); r.end(JSON.stringify(v)); };
    try {
      if (/^\/fault(\/damage|\/withhold)?$/.test(q.url)) {
        if (q.method === "PUT") Object.assign(told, { on: q.url.split("/")[2] ?? "damage", touched: 0, refused: [] });
        if (q.method === "DELETE") told.on = false;
        return say(200, told);
      }
      const chunks = []; for await (const c of q) chunks.push(c);
      const body = JSON.parse(Buffer.concat(chunks));
      say(200, Array.isArray(body) ? await Promise.all(body.map(one)) : await one(body));
    } catch (e) { say(502, { error: String(e) }); }
  });
  await new Promise((done, failed) => { server.once("error", failed); server.listen(port, "127.0.0.1", done); });
  return server;
}
