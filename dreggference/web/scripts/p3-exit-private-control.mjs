// Read-only RPC reader, synthetic local seeds only.
// Each invocation starts fresh and discovers notes from public history.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

import { createServer } from "vite";

const [wasm, op, vault, router, vk, destination, port] = process.argv.slice(2);
assert.match(port,/^[0-9]{1,5}$/);
const provider = {async request({method,params}) {
  assert.ok(["eth_chainId","eth_getBlockByNumber","eth_getLogs","eth_getTransactionByHash",
    "eth_call","eth_blockNumber"].includes(method));
  const response=await fetch("http://127.0.0.1:"+port,{method:"POST",redirect:"error",
    headers:{"Content-Type":"application/json"},body:JSON.stringify({jsonrpc:"2.0",id:1,method,params})});
  const {result,error}=await response.json();
  assert.equal(error,undefined);
  return result;
}};
const server = await createServer({optimizeDeps:{noDiscovery:true}, logLevel:"error",
  server:{middlewareMode:true,hmr:false,ws:false}});
let wallet;
try {
  const {VaultWasm} = await server.ssrLoadModule("/src/vault.ts");
  const {buildEvmSpend} = await server.ssrLoadModule("/src/evm-wallet-spend.ts");
  const {discoverWalletEvmPayments,evmMemoHash} = await server.ssrLoadModule("/src/evm-discovery.ts");
  const {encodeDeliveredSpend} = await server.ssrLoadModule("/src/evm-delivered-exit.ts");
  const {bytesToHex,hexToBytes,randomBytes} = await server.ssrLoadModule("/src/encoding.ts");
  const singleThreadUrl = new URL("data:application/wasm;base64,"+readFileSync(wasm).toString("base64"));
  wallet = await VaultWasm.load({threads:1,singleThreadUrl});
  const hex = x => "0x"+bytesToHex(x);
  assert.equal(hex(await wallet.evmProgramKey()),vk);
  const bob = await wallet.open(new Uint8Array(32).fill(23));
  const scan = () => discoverWalletEvmPayments(provider,wallet,vault,router);
  async function run() {
    if (op === "owners") {
      await wallet.clear();
      const alice=await wallet.open(new Uint8Array(32).fill(17));
      await wallet.clear();
      const other=await wallet.open(new Uint8Array(32).fill(41));
      return {alice:hex(alice.ownerRoot),other:hex(other.ownerRoot)};
    }
    if (op === "send") {
      await wallet.clear();
      const alice = await wallet.open(new Uint8Array(32).fill(17));
      const notes = await scan();
      assert.equal(notes.length,1);
      assert.equal(notes[0].note.amount,1003n);
      assert.equal(notes[0].note.slot,-1);
      const tx = await buildEvmSpend(wallet,alice,notes[0],
        {recipients:[{descriptor:bob,amount:739n}],scan:true},vk);
      return {data:tx.data};
    }
    const notes = await scan();
    if (op === "spent") {
      assert.equal(notes.length,0);
      return {spendable:0};
    }
    assert.equal(notes.length,1);
    const {note,snapshot:s} = notes[0];
    assert.equal(note.amount,739n);
    assert.ok([0,1,2].includes(note.slot));
    assert.deepEqual(note.ownerRoot,bob.ownerRoot);
    const index=s.indices[0];
    if (op === "recover") return {index,cm:hex(note.commitment)};
    assert.equal(op,"withdraw");
    const empty = {amount:0n,ownerRoot:new Uint8Array(32),salt:new Uint8Array(24)};
    const dummy = {...empty,salt:randomBytes(24)};
    const spend = {asset:note.asset,poolScope:s.poolScope,root:s.root,
      inputs:[{index,path:s.paths[0],note},{index:0,path:s.paths[1],note:dummy,dummy:true}],
      outputs:[empty,empty,empty],withdrawal:note.amount,recipient:hexToBytes(destination,20),
      memoHash:evmMemoHash(new Uint8Array())};
    const preview = await wallet.previewEvm(spend);
    const {statement,proofBytes} = await wallet.proveEvmDirect(spend);
    assert.deepEqual(statement,preview);
    const data = encodeDeliveredSpend(statement,new Uint8Array(),proofBytes);
    const salt=dummy.salt;
    dummy.salt=randomBytes(24);
    const alternate=await wallet.previewEvm(spend);
    assert.deepEqual(alternate.slice(0,96),statement.slice(0,96));
    assert.notDeepEqual(alternate.slice(96,128),statement.slice(96,128));
    assert.deepEqual(alternate.slice(128),statement.slice(128));
    // Only the synthetic test driver needs these fixture fields to supply
    // the identical opening to the standalone experimental native issuer.
    return {data,request:hex(statement),index,salt:hex(note.salt),dummy:hex(salt),alternate:hex(alternate),newDummy:hex(dummy.salt),
      path:hex(s.paths[0]),cm:hex(note.commitment)};
  }
  console.log(JSON.stringify({result:await run()}));
} finally {
  await wallet?.clear();
  wallet?.dispose();

  await server.close();
}
