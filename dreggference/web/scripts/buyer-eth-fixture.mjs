// Local-only test adapter. The browser has no request path to an external
// wallet. Anvil's unlocked first fixture account pays each real deposit.
// The escrow is the operator's own, named in its verified offer; its code is
// checked against the escrow code of the local deployment record
// (BUYER_ETH_RECORD: the inference-deployment.json eth-deploy wrote for this
// Anvil chain), which the installed pins carry as `escrow_code`.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

export async function anvilFixture(port, service, escrow, record = process.env.BUYER_ETH_RECORD) {
  assert(Number.isInteger(port) && port > 1023 && port < 65536);
  assert.equal(service.chain_id, 31337);
  assert.equal(service.network, "ethereum-anvil");
  assert(record, "Set BUYER_ETH_RECORD to the local inference-deployment.json");
  const deployed = JSON.parse(readFileSync(record, "utf8"));
  assert.equal(deployed.chainId, 31337);
  assert.equal(deployed.p12, service.p12);
  assert(deployed.operators.some(o => o.escrow === escrow), "The offer's escrow is not in the local record.");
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
  assert((await rpc("eth_getCode", [escrow, "latest"])).length > 2);
  const sends = [];
  const request = async ({ method, params }) => {
    if (method === "eth_requestAccounts" || method === "eth_accounts") return [payer];
    if (method === "eth_sendTransaction") {
      const [tx] = params;
      assert.equal(tx.chainId, "0x7a69");
      assert.equal(tx.from, payer);
      assert.equal(tx.to, escrow);
      assert.equal(await rpc("eth_chainId"), "0x7a69");
      sends.push(tx);
    } else assert(["eth_chainId", "eth_getBlockByNumber", "eth_getCode", "eth_getBalance", "eth_call",
      "eth_getTransactionReceipt"].includes(method));
    return rpc(method, params);
  };
  const escrow_code = { masked_hash: deployed.escrowCode.maskedRuntimeHash, immutables: deployed.escrowCode.immutables };
  return { deployment: { service, escrow_code }, request, payer, sends, rpc };
}
