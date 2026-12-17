// Isolated browser custody and direct-prover check. No RPC or private fixture export.
import assert from "node:assert/strict";
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { createRequire } from "node:module";
import { createServer } from "vite";
import { checkNativeWalletKey, installNativeVault } from "./p3-native-browser.mjs";

const wasm = process.argv[2];
// Pass a directory containing both release modules. Exercise the actual
// wallet client on each backend, without injecting a replacement method.
const standard = process.argv.includes("--with-standard-abi");
// Optional public-only output for measuring independent verifier instances.
const batch = process.argv.indexOf("--export-eight");
const out = batch < 0 ? null : process.argv[batch+1];
if (batch >= 0) {
  assert.ok(!standard, "Batch export is for the direct-only test module");
  assert.ok(out);
  mkdirSync(out,{mode:0o700});
}
const repeat = process.argv.includes("--repeat");
assert.ok(wasm, "Pass a direct-only WASM file or a wallet directory with --with-standard-abi");
const modules = new Map();
if (standard) {
  const gate = process.argv.indexOf("--check-build");
  let key;
  if (gate >= 0) {
    const server = await createServer({ server:{ middlewareMode:true, hmr:false }, optimizeDeps:{ noDiscovery:true } });
    try {
      key = (await server.ssrLoadModule("/src/vault.ts")).DIRECT_P3_PROGRAM;
    } finally {
      await server.close();
    }
  }
  for (const [file, target] of [["dreggfi_vault.wasm","wasm32-unknown-unknown"],
    ["dreggfi_vault_mt.wasm","wasm32-wasip1-threads"]]) {
    const body = readFileSync(join(wasm, file));
    const mod = new WebAssembly.Module(body);
    const imports = WebAssembly.Module.imports(mod);
    if (target === "wasm32-unknown-unknown") assert.deepEqual(imports, [], "Unexpected single-threaded host imports");
    else assert.ok(imports.some(e => e.module === "wasi" && e.name === "thread-spawn"), "Missing worker support");
    const names = new Set(WebAssembly.Module.exports(mod).map(e => e.name));
    for (const name of ["dw_payword_lease", "dw_prove_joinsplit_sbf", "dw_evm_prove", "dw_evm_program_key",
      "dw_evm_prove_direct", "dw_evm_seal", "dw_evm_discover", "dw_evm_spent"]) {
      assert.ok(names.has(name), file + " is missing " + name);
    }
    if (gate >= 0) {
      const path = join(process.argv[gate+1],target,"release/dreggfi_web_vault.wasm");
      const baseline = new WebAssembly.Module(readFileSync(path));
      for (const {name} of WebAssembly.Module.exports(baseline))
        assert.ok(names.has(name), file + " lost " + name);
      checkNativeWalletKey(join(wasm,file), key, true);
    }
    modules.set(file, body);
  }
  if (gate >= 0) process.exit(0);
}
const { chromium } = createRequire(import.meta.url)("playwright");
const browser = await chromium.launch({ channel:process.env.CHROME_CHANNEL || "chrome" });
const server = await createServer({ server:{ host:"127.0.0.1", port:0, strictPort:false, hmr:false } });
try {
  await server.listen();
  const url = new URL(server.resolvedUrls.local[0]);
  async function fresh() {
    const page = await browser.newPage();
    await page.route("**/*", route => {
      const request = new URL(route.request().url());
      if (request.origin !== url.origin || route.request().method() !== "GET") return route.abort();
      const body = modules.get(request.pathname.slice(1));
      return body ? route.fulfill({body, contentType:"application/wasm"}) : route.continue();
    });
    if (!standard) await installNativeVault(page,wasm);
    await page.goto(url.href);
    return page;
  }
  const invoice = await fresh();
  const address = await invoice.evaluate(async () => {
    const { VaultWasm } = await import("/src/vault.ts");
    const v = await VaultWasm.load({threads:1});
    try {
      return Array.from((await v.open(new Uint8Array(32).fill(23))).ownerRoot);
    } finally { await v.clear(); v.dispose(); }
  });
  await invoice.context().close();
  let published = [];
  for (const [index,exit] of (out ? Array(8).fill(false) : [false,true]).entries()) {
    const page = await fresh();
    const result = await page.evaluate(async ({exit,address,published,repeat,index,save,standard}) => {
      const { VaultWasm } = await import("/src/vault.ts");
      const { randomBytes } = await import("/src/encoding.ts");
      const equalBytes = (a,b) => a.length===b.length && a.every((v,i)=>v===b[i]);
      const threads = standard && exit ? 2 : 1;
      const vault = await VaultWasm.load({threads});
      const bytes = (n,v=0) => new Uint8Array(n).fill(v);
      const seed = exit ? 23 : 17+index;
      try {
        if (vault.prover.threads !== threads) throw new Error("Wrong wallet backend");
        if (standard) await vault.evmProgramKey();
        const { ownerRoot } = await vault.open(bytes(32,seed));
        const asset = bytes(32);
        const note = (amount,salt,owner=ownerRoot) => ({amount,salt:bytes(24,salt),ownerRoot:owner});
        const payment = note(150n,4,new Uint8Array(address));
        const left = exit ? payment : note(100n,1);
        const right = exit ? note(0n,2) : note(100n,2);
        const cm = await vault.evmCommitment(asset,left);
        const leaves = exit ? new Uint8Array(published)
          : new Uint8Array([...cm,...await vault.evmCommitment(asset,right)]);
        if (!equalBytes(cm,leaves.slice(0,32))) throw new Error("Wrong recovered invoice");
        const { root,paths } = await vault.evmPaths(leaves,0,exit ? 0 : 1);
        const spend = { asset,root,poolScope:bytes(32,9),memoHash:randomBytes(32),
          inputs:[{index:0,note:left,path:paths[0]},
                  {index:exit ? 0 : 1,note:right,path:paths[1],dummy:exit}],
          outputs:exit ? [note(0n,5),note(0n,6),note(0n,7)] : [payment,note(45n,5),note(5n,6)],
          withdrawal:exit ? 150n : 0n, recipient:bytes(20,exit ? 0x56 : 0) };
        const preview = await vault.previewEvm(spend);
        const prove = s => standard ? vault.proveEvmDirect(s) : vault.proveEvm(s,"quarter-everyday",true);
        async function refuse(action,reason) {
          try { await action(); } catch(e) {
            if (reason.test(String(e))) return;
            throw e;
          }
          throw new Error("Unexpected acceptance");
        }
        await refuse(()=>prove({...spend,root:bytes(32)}),/MerklePathMismatch/);
        await refuse(()=>prove({...spend,withdrawal:1n}),/ConservationViolation/);
        if (!standard) await refuse(()=>vault.proveEvm(spend,"quarter",true),/single-threaded/);
        const start = performance.now();
        const {statement,digest,proofBytes} = await prove(spend);
        const elapsed = performance.now()-start;
        if (!equalBytes(preview,statement)||digest.length!==32) throw new Error("Wrong public response");
        if (standard && (!await vault.evmNoteSpent(spend.poolScope, cm, 0, statement.slice(64,128)) ||
            await vault.evmNoteSpent(spend.poolScope, cm, 1, statement.slice(64,128))))
          throw new Error("Spend history does not match the proven payment");
        if (proofBytes.length <= 8+32+1632+72+1080+24+3256)
          throw new Error("Incomplete direct proof");
        if (repeat) {
          const again = await prove(spend);
          if (!equalBytes(statement,again.statement) || !equalBytes(digest,again.digest) ||
              equalBytes(proofBytes.slice(8,40),again.proofBytes.slice(8,40)))
            throw new Error("A fresh proof must change its commitment and preserve its statement.");
        }
        const {memoryBytes} = await vault.stats();
        await vault.clear();
        await refuse(()=>prove(spend),/locked/);
        await vault.open(bytes(32,seed+1));
        await refuse(()=>prove(spend),/OwnerRootMismatch/);
        return { ...(save ? {publicBytes:Array.from(statement),proof:Array.from(proofBytes)} : {}),
          published:Array.from(statement.slice(128,224)),bytes:proofBytes.length,
          ms:Math.round(elapsed), memoryBytes, threads };
      } finally { await vault.clear(); vault.dispose(); }
    },{exit,address,published,repeat,index,save:Boolean(out),standard});
    await page.context().close();
    if (out) {
      const dest=join(out,String(index));
      mkdirSync(dest,{mode:0o700});
      assert.equal(Buffer.from(result.proof.slice(0,8)).toString(),"DWWP3N01");
      for(const [name,bytes] of [["public",result.publicBytes],["proof",result.proof.slice(8)]])
        writeFileSync(join(dest,name+".bin"),Buffer.from(bytes),{flag:"wx",mode:0o600});
      delete result.proof;
      delete result.publicBytes;
    }
    published=result.published;
    delete result.published;
    console.log(JSON.stringify({phase:exit ? "withdrawal" : "payment",repeat,...result}));
  }
} finally {
  await browser.close();
  await server.close();
}
