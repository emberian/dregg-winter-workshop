// Run from web/ with node scripts/evm-preflight-check.mjs. No live RPC.
import assert from "node:assert/strict";
import { createServer } from "vite";

const server = await createServer({ server: { middlewareMode: true, hmr: false } });
try {
  const { readEvmSnapshot } = await server.ssrLoadModule("/src/evm-snapshot.ts");
  const word = n => "0x" + BigInt(n).toString(16).padStart(64, "0");
  const address = "0x" + "aa".repeat(20);
  const pins = { chainId: 11155111, scope: word(123), verifier: "0x" + "ab".repeat(20), spendVkDigest: word(9) };
  const views = {
    "0x082febf0": word(4 ** 16), "0x7fa417b3": word(pins.verifier), "0x9a6a9474": pins.spendVkDigest,
    "0xccd666bf": pins.scope, "0xfdab463d": word(4), "0x7861eda1": word(0), "0x0be4f422": word(1),
  };
  async function read({ chain = "0xaa36a7", switchChain = false, missing, patch, expected = pins } = {}) {
    let chainReads = 0;
    const provider = { request: async ({method,params}) => {
      switch (method) {
        case "eth_chainId": return switchChain && chainReads++ ? "0x1" : chain;
        case "eth_blockNumber": return "0x8";
        case "eth_getBlockByNumber": return { hash: word(10) };
        case "eth_getCode":
          assert.equal(params[1], "0x8");
          return params[0] === missing ? "0x" : "0x6000";
        case "eth_call":
          assert.equal(params[0].to, address);
          assert.equal(params[1], "0x8");
          return {...views, ...patch}[params[0].data];
        default: assert.fail("Unexpected request " + method);
      }
    }};
    return readEvmSnapshot(provider, {}, address, 1n, [0,0], expected);
  }
  assert.equal((await read()).state, "pending");
  assert.deepEqual((await read()).pins, pins);
  assert.equal((await read({chain:"0x7a69", expected:null})).state, "pending");
  await assert.rejects(read({chain:"0x1"}), /Select the deployment.s chain \(11155111\)/);
  await assert.rejects(read({chain:"0xaa36a7", expected:{...pins, chainId:31337}}), /Select the deployment.s chain \(31337\)/);
  await assert.rejects(read({switchChain:true}), /Chain or block changed/);
  await assert.rejects(read({expected:{...pins, scope:word(0)}}), /nonzero/);
  await assert.rejects(read({missing:address}), /No vault runtime/);
  await assert.rejects(read({missing:pins.verifier}), /No verifier runtime/);
  await assert.rejects(read({patch:{"0x082febf0":word(4 ** 12)}}), /depth-16/);
  await assert.rejects(read({patch:{"0x7fa417b3":word(3)}}), /verifier address differs/);
  await assert.rejects(read({patch:{"0x9a6a9474":word(3)}}), /spend key digest differs/);
  await assert.rejects(read({patch:{"0xccd666bf":word(3)}}), /pool scope differs/);
  console.log("Read-only snapshot preflight passed with a simulated provider.");
} finally {
  await server.close();
}
