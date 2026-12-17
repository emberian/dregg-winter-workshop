// Each invocation starts with an empty wallet and reads public loopback history.
// Synthetic credentials only. Both runtimes use the same browser Wasm module.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { createRequire } from "node:module";
import { createServer } from "vite";

const [wasm,op,vault,router,vk,destination,port] = process.argv.slice(2);
assert.match(port,/^[0-9]{1,5}$/);
async function readAnvil({method,params}) {
  assert.ok(["eth_chainId","eth_getBlockByNumber","eth_getLogs","eth_getTransactionByHash",
    "eth_call","eth_blockNumber"].includes(method));
  const response=await fetch("http://127.0.0.1:"+port,{method:"POST",redirect:"error",
    headers:{"Content-Type":"application/json"},body:JSON.stringify({jsonrpc:"2.0",id:1,method,params})});
  const {result,error}=await response.json();
  assert.equal(error,undefined);
  return result;
}

// Self-contained for page.evaluate. The Node runner supplies Vite's module loader.
async function control({op,vault,router,vk,destination,deployment,threads,url,load=path=>import(path),request=globalThis.readAnvil}) {
  const {VaultWasm} = await load("/src/vault.ts");
  const {buildEvmSpend} = await load("/src/evm-wallet-spend.ts");
  const {discoverWalletEvmPayments,evmMemoHash,evmSpendDigest} = await load("/src/evm-discovery.ts");
  const {encodeDeliveredSpend,encodeExitP} = await load("/src/evm-delivered-exit.ts");
  const {bytesToHex,hexToBytes,randomBytes} = await load("/src/encoding.ts");
  const hex = x => "0x"+bytesToHex(x);
  const check = (ok,message) => { if (!ok) throw new Error(message); };
  const wallet = await VaultWasm.load({threads,singleThreadUrl:new URL(url)});
  check(wallet.prover.threads===threads,"Wrong test wallet threading mode");
  // Wasm linear memory grows monotonically within a wallet. Measure
  // separate cold wallets for send and wallet-exit, plus the paired comparison.
  const timings = {};
  async function measured(label, run) {
    const start=performance.now();
    const value=await run();
    const wallMs=Math.round(performance.now()-start);
    const {memoryBytes,threadHighWater}=await wallet.stats();
    timings[label]={wallMs,memoryBytes,threadHighWater};
    return value;
  }
  try {
    check(hex(await wallet.evmProgramKey())===vk,"Wrong deployment key");
    if (op === "owners") {
      const alice=await wallet.open(new Uint8Array(32).fill(17));
      await wallet.clear();
      const other=await wallet.open(new Uint8Array(32).fill(41));
      return {alice:hex(alice.ownerRoot),other:hex(other.ownerRoot)};
    }
    const bob = await wallet.open(new Uint8Array(32).fill(23));
    const scan = () => discoverWalletEvmPayments({request},wallet,vault,router);
    if (op === "send") {
      await wallet.clear();
      const alice = await wallet.open(new Uint8Array(32).fill(17));
      const notes = await scan();
      check(notes.length===1 && notes[0].note.amount===1003n && notes[0].note.slot===-1,"Wrong deposit");
      const tx = await measured("sendAction",()=>buildEvmSpend(wallet,alice,notes[0],
        {recipients:[{descriptor:bob,amount:739n}],scan:true},vk));
      return {data:tx.data,timings};
    }
    const notes = await scan();
    if (op === "spent") return {spendable:notes.length};
    check(notes.length===1,"Expected a single received note");
    const {note,snapshot:s} = notes[0];
    check(note.amount===739n && [0,1,2].includes(note.slot) && hex(note.ownerRoot)===hex(bob.ownerRoot),
      "Wrong received note");
    if (op==="wallet-exit") {
      const {data,digest}=await measured("exitAction",()=>buildEvmSpend(wallet,bob,notes[0],
        {address:destination,exitP:deployment},vk));
      const req=data.slice(2+2*100,2+2*(100+352));
      check(digest===hex(evmSpendDigest(hexToBytes("0x"+req,352).fill(0,128,224))),"Wrong wallet delivery digest");
      return {req:"0x"+req,data,timings};
    }
    const empty = {amount:0n,ownerRoot:new Uint8Array(32),salt:new Uint8Array(24)};
    const dummy = {...empty,salt:randomBytes(24)};
    const spend = {asset:note.asset,poolScope:s.poolScope,root:s.root,
      inputs:[{index:s.indices[0],path:s.paths[0],note},{index:0,path:s.paths[1],note:dummy,dummy:true}],
      outputs:[empty,empty,empty],withdrawal:note.amount,recipient:hexToBytes(destination,20),
      memoHash:evmMemoHash(new Uint8Array())};
    const preview = await wallet.previewEvm(spend);
    if (op === "recover") return {nullifier:hex(preview.slice(64,96))};
    check(op==="withdraw","Unknown wallet operation");
    function packet({statement,digest,proofBytes},expected,encode) {
      check(hex(statement)===hex(expected),"Proof differs from reviewed statement");
      check(hex(digest)===hex(evmSpendDigest(statement)),"Wrong proof digest");
      return {req:hex(statement),data:encode(statement,proofBytes)};
    }
    const ordinary=packet(await measured("s03Proof",()=>wallet.proveEvmDirect(spend)),preview,
      (statement,proof)=>encodeDeliveredSpend(statement,new Uint8Array(),proof));
    const specialized=packet(await measured("exitProofAfterS03",()=>wallet.proveEvmExitP(spend)),preview,encodeExitP);
    return {ordinary,private:specialized,timings};
  } finally {
    await wallet.clear();
    wallet.dispose();
  }
}

const chrome=process.env.POOL5_CHROME==="1";
const server=await createServer({logLevel:"error",server:{middlewareMode:!chrome,hmr:false,ws:false,
  host:"127.0.0.1",port:0,strictPort:false},optimizeDeps:{noDiscovery:!chrome}});
const threads=Number(process.env.POOL5_THREADS??1);
assert.ok(threads===1 || (chrome && threads===2));
const args={op,threads,vault,router,vk,destination,deployment:process.argv[9] ? JSON.parse(process.argv[9]) : undefined};
let browser;
try {
  let result;
  if (chrome) {
    await server.listen();
    const {chromium}=createRequire(import.meta.url)("playwright");
    browser=await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
    const page=await browser.newPage();
    const {origin}=new URL(server.resolvedUrls.local[0]);
    await page.route("**/*",route=>{
      const url=new URL(route.request().url());
      if (url.origin!==origin || route.request().method()!=="GET") return route.abort();
      if (url.pathname==="/") return route.fulfill({contentType:"text/html",headers:{"Cross-Origin-Opener-Policy":"same-origin","Cross-Origin-Embedder-Policy":"require-corp"},body:"<!doctype html>"});
      if (url.pathname==="/dreggfi_vault.wasm") return route.fulfill({contentType:"application/wasm",path:wasm});
      if (url.pathname==="/dreggfi_vault_mt.wasm") return route.fulfill({contentType:"application/wasm",path:join(dirname(wasm),"dreggfi_vault_mt.wasm")});
      return route.continue();
    });
    await page.exposeFunction("readAnvil",readAnvil);
    await page.goto(origin);
    result=await page.evaluate(control,{...args,url:origin+"/dreggfi_vault.wasm"});
  } else {
    const url="data:application/wasm;base64,"+readFileSync(wasm).toString("base64");
    result=await control({...args,url,request:readAnvil,load:path=>server.ssrLoadModule(path)});
  }
  console.log(JSON.stringify({result}));
} finally {
  await browser?.close();
  await server.close();
}
