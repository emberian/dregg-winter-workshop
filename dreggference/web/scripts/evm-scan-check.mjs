// Real encryption and recovery, synthetic custody, no network. Run from web/.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { createServer } from "vite";

const server = await createServer({server:{middlewareMode:true,hmr:false,ws:false},
  optimizeDeps:{noDiscovery:true}});
try {
  const {VaultWasm} = await server.ssrLoadModule("/src/vault.ts");
  const {encodeScanMemo,scanCandidate,isScanMemo} = await server.ssrLoadModule("/src/evm-scan-memo.ts");
  const {buildEvmSpend} = await server.ssrLoadModule("/src/evm-wallet-spend.ts");
  const {bytesToHex} = await server.ssrLoadModule("/src/encoding.ts");
  globalThis.document = {baseURI:"https://test.invalid/"};
  globalThis.fetch = async url => {
    assert.equal(url.pathname,"/dreggfi_vault.wasm");
    return new Response(readFileSync(process.argv[2] ?? "public/dreggfi_vault.wasm"),
      {headers:{"Content-Type":"application/wasm"}});
  };
  const vault = await VaultWasm.load({threads:1});
  const raw = n => new Uint8Array(32).fill(n);
  try {
    const keys = [];
    for (const seed of [1,2,3]) {
      keys.push(await vault.open(raw(seed)));
      await vault.clear();
    }
    const scope = raw(23), asset = raw(0);
    const outputs = keys.map(({ownerRoot}, i) => ({ownerRoot, amount:BigInt(i+1), salt:raw(130+i).slice(8)}));
    const sealed = await vault.sealEvmMemo(scope,asset,outputs,keys);
    const encoded = encodeScanMemo(sealed,keys), copy = encoded.slice();
    assert.equal(isScanMemo(sealed),false);
    assert.equal(isScanMemo(encoded),true);
    assert.throws(()=>encodeScanMemo(sealed,[keys[1],keys[0],keys[2]]));
    for (const at of [8,2134,4260]) {
      assert.equal(Buffer.from(encoded.subarray(at,at+8)).toString(),"DRGSCAN1");
      assert.deepEqual([...encoded.slice(at+8,at+10)],[0,0]);
      for (const off of [at,at+8,at+9]) {
        const bad=encoded.slice();
        bad[off]^=1;
        assert.throws(()=>scanCandidate(bad,keys[0].dirId));
      }
    }
    for (const seed of [1,2,3,4]) {
      const desc = await vault.open(raw(seed));
      const local = scanCandidate(encoded,desc.dirId);
      const found = await vault.discoverEvmNotes(scope,local);
      assert.deepEqual(found,await vault.discoverEvmNotes(scope,sealed));
      assert.deepEqual(await vault.discoverEvmNotes(raw(24),encoded),[]);
      assert.deepEqual(await vault.discoverEvmNotes(scope,encoded),found);
      assert.deepEqual(found.map(n=>n.slot),seed===4?[]:[seed-1]);
      assert.deepEqual(await vault.discoverEvmNotes(raw(24),local),[]);
      if (seed !== 4) {
        const at=8+(seed-1)*2126;
        for (const off of [at+10,at+1578,at+2125]) {
          const bad=encoded.slice(); bad[off]^=1;
          assert.deepEqual(await vault.discoverEvmNotes(scope,scanCandidate(bad,desc.dirId)),[]);
        }
      }
      assert.deepEqual(encoded,copy);
      await vault.clear();
    }
    await assert.rejects(vault.discoverEvmNotes(scope,encoded), /locked/);
    // The final preceding wallet cached this memo as a miss. A different
    // credential in the very same instance must still open it.
    await vault.open(raw(1));
    assert.equal((await vault.discoverEvmNotes(scope,encoded))[0].amount,1n);
    await vault.clear();
    const self = await vault.open(raw(7));
    // Same 64 foreign memos in both passes. Include local hint computation
    // and all three real trial decryptions. No log fetching or path building.
    const sample = [];
    for (let i=0; i<64; i++) {
      const standard = await vault.sealEvmMemo(scope,asset,outputs,keys);
      sample.push({standard,scan:encodeScanMemo(standard,keys)});
    }
    const measure = async scan => {
      const start=performance.now();
      for (const m of sample) {
        const candidate = scan ? scanCandidate(m.scan,self.dirId) : m.standard;
        assert.deepEqual(await vault.discoverEvmNotes(scope,candidate),[]);
      }
      return performance.now()-start;
    };
    await measure(false); await measure(true);
    const rows=[];
    for (let i=0; i<3; i++) rows.push({standardMs:await measure(false), scanMs:await measure(true)});
    const fullPass = async () => {
      const begin = performance.now();
      for (const {scan} of sample) assert.deepEqual(await vault.discoverEvmNotes(scope,scan),[]);
      return performance.now()-begin;
    };
    const initial = await fullPass(), repeat = await fullPass();
    await vault.clear();
    await vault.open(raw(7));
    const afterLock = await fullPass();
    console.log(JSON.stringify({foreignMemos:sample.length, runs:rows, initial, repeat, afterLock}));
    const cm = async note => vault.evmCommitment(asset,note);
    const note = {ownerRoot:self.ownerRoot, amount:9n, salt:raw(44).slice(8)};
    const commitment = await cm(note);
    const digest = "0x"+bytesToHex(await vault.evmProgramKey());
    const first = {note:{...note,asset,commitment},snapshot:{state:"verified",
      scope:"0x"+bytesToHex(scope), current:"0x"+bytesToHex(raw(5)), poolScope:scope,
      hash:"a",block:"0x5",chainId:"0x7a69",to:"0x"+"77".repeat(20),count:3n,
      root:raw(5),indices:[0,0], commitments:[commitment]}};
    const second={...first,snapshot:{...first.snapshot,indices:[1,0]}};
    const cash={address:"0x"+"12".repeat(20)};
    const spend=(second,d=cash)=>buildEvmSpend(vault,self,first,d,digest,second);
    await assert.rejects(spend(first),/different notes/);
    await assert.rejects(spend({...second,snapshot:{...second.snapshot,hash:"b"}}),/same block/);
    await assert.rejects(spend({...second,note:{...second.note,amount:8n}}),/published commitment/);
    await assert.rejects(spend({...second,note:{...second.note,ownerRoot:raw(1)}}),/belong/);
    await assert.rejects(spend(second,{...cash,withdrawal:19n}),/selected balance/);
    await assert.rejects(spend(second,{...cash,withdrawal:0n}),/positive/);
    const recipients = keys.map(descriptor => ({descriptor,amount:5n}));
    await assert.rejects(spend(second,{recipients}),/exact/);
    await assert.rejects(spend(second,{recipients:[]}),/recipients/);
    await assert.rejects(spend(second,{recipients:[...recipients,recipients[0]]}),/recipients/);
    await assert.rejects(spend(second,{recipients:recipients.map(r=>({...r,amount:7n}))}),/balance/);
    await assert.rejects(spend(second,{...cash,recipients}),/either/);
    await assert.rejects(spend(second,{recipients:[{descriptor:keys[1],amount:0n}]}),/positive/);
    await assert.rejects(spend(second,{recipients:[{descriptor:{...keys[1],ownerRoot:raw(33)},amount:1n}]}),/reviewed/);
    console.log("Three scan slots matched standard recovery. Foreign wallet, wrong scope, framing, payload, duplicate and mixed inputs refused.");
  } finally {
    await vault.clear();
    vault.dispose();
  }
} finally { await server.close(); }
