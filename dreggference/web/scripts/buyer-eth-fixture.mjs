// Local-only test adapter. The browser has no request path to an external
// wallet. Anvil's unlocked first fixture account pays each real deposit.
import assert from "node:assert/strict";
import { keccak_256 } from "@noble/hashes/sha3.js";

export async function anvilFixture(port, service) {
  assert(Number.isInteger(port) && port > 1023 && port < 65536);
  assert.equal(service.chain_id, 31337);
  assert.equal(service.network, "ethereum-anvil");
  const rpc = async (method, params = []) => {
    const result = await fetch("http://127.0.0.1:" + port, {
      method: "POST", redirect: "error", signal: AbortSignal.timeout(15000),
      headers: { "content-type": "application/json" },
      body: JSON.stringify({ jsonrpc: "2.0", method, params, id: 1 }),
    });
    const { error, result: value } = await result.json();
    if (error) throw Error(method + " " + error.message);
    return value;
  };
  assert.match(await rpc("web3_clientVersion"), /^anvil/i);
  assert.equal(await rpc("eth_chainId"), "0x7a69");
  const [payer] = await rpc("eth_accounts");
  const code = await rpc("eth_getCode", [service.pool, "latest"]);
  assert(code.length > 2);
  const code_hash = "0x" + Buffer.from(keccak_256(Buffer.from(code.slice(2), "hex"))).toString("hex");
  const sends = [];
  const request = async ({ method, params }) => {
    if (method === "eth_requestAccounts" || method === "eth_accounts") return [payer];
    if (method === "eth_sendTransaction") {
      const [tx] = params;
      assert.equal(tx.chainId, "0x7a69");
      assert.equal(tx.from, payer);
      assert.equal(tx.to, service.pool);
      assert.equal(await rpc("eth_chainId"), "0x7a69");
      sends.push(tx);
    } else assert(["eth_chainId", "eth_getBlockByNumber", "eth_getCode", "eth_getBalance", "eth_call",
      "eth_getTransactionReceipt"].includes(method));
    return rpc(method, params);
  };
  return { deployment: { service, code_hash }, request, payer, sends, rpc };
}
