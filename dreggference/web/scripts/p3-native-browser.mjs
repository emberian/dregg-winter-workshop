// Opt-in loopback Playwright transport, isolated to one Chrome page.
// Call immediately after newPage() for every sender or recipient context.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const directMethod = `async proveEvm(input, schedule = EVM_DEMO_SCHEDULE, rowLab = false) {
    if (schedule !== "quarter-everyday" || !rowLab || this.prover.mode !== "st")
      throw new Error("Use the local single-threaded direct payment profile.");
    const entropy = randomBytes(32);
    try {
      const fields = fieldsExactly(await this.call("dw_evm_prove_direct", [
        ...evmJoinSplitFields(input), entropy
      ]), 3, "Direct proof");
      const proofBytes = fields[2];
      if (proofBytes.length <= 8 || !equalBytes(proofBytes.slice(0,8), textBytes("DWWP3N01")))
        throw new Error("Wrong direct proof envelope");
      return {statement: expectLength(fields[0],352,"Statement"),
        digest: expectLength(fields[1],32,"Spend digest"), proofBytes};
    } finally { entropy.fill(0); }
  }
  `;

function threadedModule(module) {
  const imports = WebAssembly.Module.imports(module);
  if (!imports.length) return false;
  assert.ok(imports.some(i => i.module === "env" && i.name === "memory" && i.kind === "memory"));
  assert.ok(imports.some(i => i.module === "wasi" && i.name === "thread-spawn"));
  return true;
}

// Key is checked before the local browser receives funded notes.
export function checkNativeWalletKey(path, key, requireKey) {
  const module=new WebAssembly.Module(readFileSync(path));
  const imports = {};
  if (threadedModule(module)) {
    // This local key read must never perform I/O or start workers.
    imports.env = {memory:new WebAssembly.Memory({initial:512, maximum:65536, shared:true})};
    for (const entry of WebAssembly.Module.imports(module)) {
      if (entry.kind === "memory") continue;
      assert.ok(["wasi_snapshot_preview1", "wasi"].includes(entry.module) && entry.kind === "function");
      (imports[entry.module] ??= {})[entry.name] = () => { throw new Error("Unexpected host call during key check"); };
    }
  }
  const exports=new WebAssembly.Instance(module,imports).exports;
  if(typeof exports.dw_evm_program_key!=="function") {
    assert.ok(!requireKey, "Expected a wallet with a compiled program key");
    return;
  }
  assert.equal(exports.dw_evm_program_key(),0);
  const ptr=exports.dw_result_ptr();
  assert.equal(exports.dw_result_len(),32);
  const actual="0x"+Buffer.from(exports.memory.buffer,ptr,32).toString("hex");
  exports.dw_result_clear();
  assert.equal(actual,key,"Wallet and deployment proof keys differ");
}

export async function installNativeVault(page, path, combined=false) {
  assert.equal(page.url(), "about:blank", "Install the opt-in vault before navigation");
  const format=process.env.P3_NATIVE_FORMAT || "DWWP3N01";
  assert.ok(["DWWP3N01","DWWP3S03"].includes(format));
  const wasm = readFileSync(path);
  const module = new WebAssembly.Module(wasm);
  const threaded = threadedModule(module);
  const walletPath = threaded ? "/dreggfi_vault_mt.wasm" : "/dreggfi_vault.wasm";
  const method = threaded ? directMethod.replace('"st"', '"mt"').replace("single-threaded","threaded") : directMethod;
  const names = new Set(WebAssembly.Module.exports(module).map(({name}) => name));
  assert.ok(names.has("dw_evm_prove_direct") && names.has("dw_evm_prove") === combined,
    combined ? "Expected the combined browser vault" : "Expected direct-only vault");
  const local = url => url.protocol === "http:" && url.hostname === "127.0.0.1";
  await page.route(url => local(url) && url.pathname === walletPath, async route => {
    if (route.request().method() !== "GET" ||
        new URL(page.url()).origin !== new URL(route.request().url()).origin) return route.abort();
    await route.fulfill({ status: 200, contentType: "application/wasm", body: wasm,
      headers: { "Cache-Control": "no-store", "Cross-Origin-Resource-Policy": "same-origin" } });
  });
  if (combined) return threaded ? 2 : 1;
  await page.route(url => local(url) && url.pathname === "/src/vault.ts", async route => {
    if (route.request().method() !== "GET" ||
        new URL(page.url()).origin !== new URL(route.request().url()).origin) return route.abort();
    const original = await route.fetch({maxRedirects:0});
    assert.equal(original.status(), 200);
    const text = await original.text();
    const start = text.indexOf("async proveEvm(");
    const end = text.indexOf("async proveJoinSplit(", start);
    assert.ok(start >= 0 && end > start && text.slice(start,end).includes('"dw_evm_prove"'),
      "Vault client ABI changed. Refuse the older proof path.");
    await route.fulfill({ status:200, contentType:"text/javascript",
      body: text.slice(0,start) + method.replace("DWWP3N01",format) + text.slice(end),
      headers: { "Cache-Control": "no-store" } });
  });
  return threaded ? 2 : 1;
}
