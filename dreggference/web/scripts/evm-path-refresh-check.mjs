// Local differential against the actual browser Wasm. No provider or keys.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { createServer } from "vite";

const server = await createServer({optimizeDeps:{noDiscovery:true},
  server:{middlewareMode:true,hmr:false,ws:false}});
let vault;
try {
  const {VaultWasm} = await server.ssrLoadModule("/src/vault.ts");
  const {checkEvmOpening, evmPathUpdateBytes, publishEvmPathUpdate, refreshEvmPaths, appendEvmPaths} =
    await server.ssrLoadModule("/src/evm-path-refresh.ts");
  const wasm = readFileSync(process.argv[2] ?? "public/dreggfi_vault.wasm");
  const singleThreadUrl = new URL("data:application/wasm;base64,"+wasm.toString("base64"));
  vault = await VaultWasm.load({threads:1,singleThreadUrl});

  const pin = (count,root) => ({
    chainId:"0x7a69", to:"0x"+"11".repeat(20), scope:"0x"+"ab".repeat(32),
    current:"0x"+Buffer.from(root).toString("hex"), count:BigInt(count),
  });
  const leaves = new Uint8Array(65537*32);
  const words = new DataView(leaves.buffer);
  for (let i=0;i<leaves.length/32;i++) words.setUint32(32*i,i+1,true);
  leaves.copyWithin(33*32,32,64); // Equal commitments at positions 1 and 33.
  const prefix = n => leaves.subarray(0,n*32);
  const suffix = (n,m) => leaves.subarray(n*32,m*32);
  const range = n => Array.from({length:n},(_,i)=>i);
  const flip = (data,i) => { const out=data.slice(); out[i]^=1; return out; };
  const millis = () => performance.now();
  let wasmCalls=0, oldCount=0, newCount=0, damaged=0;
  async function rebuild(n,indices) {
    const found = new Map();
    let snapshot;
    for (let i=0;i<indices.length;i+=2) {
      const first=indices[i], second=indices[i+1] ?? first;
      const {root,paths} = await vault.evmPaths(prefix(n),first,second);
      wasmCalls++;
      if (snapshot) assert.deepEqual(pin(n,root),snapshot);
      snapshot=pin(n,root);
      for (const [j,index] of [first,second].entries())
        found.set(index,{index,commitment:suffix(index,index+1).slice(),path:paths[j]});
    }
    return {snapshot,get:index => found.get(index)};
  }

  let sample;
  async function compare(n,m,all=false) {
    const retained = all ? range(n) : [...new Set([0,1,33,n-2,n-1,n>>1,Math.min(4096,n-1)])];
    const added = all ? range(m-n).map(i=>i+n) : [...new Set([n,Math.floor((m+n)/2),m-1])];
    const a=await rebuild(n,retained), b=await rebuild(m,[...retained,...added]);
    const old=a.snapshot, next=b.snapshot;
    const saved=retained.map(a.get), inputCopy=structuredClone(saved);
    const update = publishEvmPathUpdate(old,next,b.get(n-1));
    assert.equal(update.length,evmPathUpdateBytes(old,next));
    assert.ok(update.length<=1536);
    const result=refreshEvmPaths(old,next,saved,update);
    assert.deepEqual(result,retained.map(b.get));
    assert.deepEqual(saved,inputCopy);
    const local=appendEvmPaths(old,next,a.get(n-1),suffix(n,m),added);
    assert.deepEqual(local.update,update);
    assert.deepEqual(local.openings,added.map(b.get));
    assert.deepEqual(local.boundary,b.get(m-1));
    oldCount+=retained.length;
    newCount+=added.length;
    if (all) {
      // Any given old leaf needs only some of the payload. Every transmitted
      // hash must affect at least one old leaf, so check the entire old set.
      for (let i=0;i<update.length;i+=32) {
        assert.throws(()=>refreshEvmPaths(old,next,saved,flip(update,i)),/root mismatch/);
        damaged++;
      }
      if (n===35) sample={old,next,saved,update,last:b.get(n-1)};
    }
    return {n,m,bytes:update.length,retained:retained.length,added:added.length};
  }
  const table=[];
  for (const n of [1,2,3,4,5,7,8,10,13,15,16,17,31,33,35,47,63,64,65]) {
    await compare(n,n+1,true);
    const row=await compare(n,n+64,true);
    if ([1,35,63,64,65].includes(n)) table.push(row);
  }
  for (const [n,m] of [[4096,36864],[4137,36905],[7232,40000],[65535,65536],[65536,65537]])
    table.push(await compare(n,m));
  console.table(table);

  const {old,next,saved,update,last}=sample;
  const advance = (openings=saved,bytes=update) => refreshEvmPaths(old,next,openings,bytes);
  const first=saved[0], boundary=saved.at(-1);
  assert.equal(checkEvmOpening(old,first),undefined);
  assert.throws(()=>checkEvmOpening({...old,count:0n},first));
  assert.throws(()=>checkEvmOpening({...old,count:2n**32n+1n},first));
  assert.throws(()=>checkEvmOpening({...old,scope:"0x"},first));
  assert.throws(()=>checkEvmOpening(next,first),/root mismatch/);
  assert.throws(()=>checkEvmOpening(old,{...first,index:Number(old.count)}));
  assert.throws(()=>checkEvmOpening(old,{...first,path:flip(first.path,1)}),/root mismatch/);
  assert.throws(()=>advance([]));
  assert.throws(()=>advance(saved,update.slice(1)));
  assert.throws(()=>advance(saved,new Uint8Array(update.length+32)));
  for (const opening of [{...first,path:first.path.slice(1)}, {...first,index:-1}, {...first,index:35},
      {...first,path:flip(first.path,15*97)},{...first,path:flip(first.path,33)},
      {...first,commitment:flip(first.commitment,5)}])
    assert.throws(()=>advance([opening]));
  for (const bad of [{count:0n},{count:old.count},{count:old.count-1n},{count:(1n<<32n)+1n},
      {chainId:"0x1"},{scope:"0x"+"aa".repeat(32)},{to:"0x"+"22".repeat(20)},{current:old.current}])
    assert.throws(()=>refreshEvmPaths(old,{...next,...bad},saved,update));
  assert.throws(()=>publishEvmPathUpdate(old,next,boundary),/root mismatch/);
  assert.throws(()=>publishEvmPathUpdate({...old,current:next.current},next,last),/prefix root mismatch/);
  assert.throws(()=>publishEvmPathUpdate(old,next,first),/boundary/);
  const feed=suffix(35,99);
  assert.throws(()=>appendEvmPaths(old,next,boundary,feed.slice(32)));
  assert.throws(()=>appendEvmPaths(old,next,boundary,flip(feed,5)),/root mismatch/);
  assert.throws(()=>appendEvmPaths(old,next,boundary,feed,[34]));
  assert.throws(()=>appendEvmPaths(old,next,boundary,feed,[99]));
  // No locally selected indices needed to continue following the public tip.
  const emptyWallet=appendEvmPaths(old,next,boundary,feed);
  assert.deepEqual(emptyWallet.update,update);
  const later=await rebuild(141,[0,98,100,140]);
  const second=appendEvmPaths(next,later.snapshot,emptyWallet.boundary,suffix(99,141),[100]);
  assert.deepEqual(second.openings,[later.get(100)]);
  assert.deepEqual(second.boundary,later.get(140));
  assert.deepEqual(refreshEvmPaths(next,later.snapshot,[advance([first])[0]],second.update),[later.get(0)]);

  // Extreme counts via a homogeneous tree of 2^32 identical leaves. Only
  // smaller cases above and the benchmark below materialize a Wasm prefix.
  const tag=Buffer.from("DRGQN5K");
  const hash = children => keccak_256(Buffer.concat([tag,...children]));
  let full=first.commitment, almost=first.commitment;
  const fullPath=new Uint8Array(1552), almostPath=new Uint8Array(1552);
  for (let level=0;level<16;level++) {
    const left=level===0 ? 2 : 3;
    almostPath[97*level]=left;
    const same=[full,full,full,full];
    const row=[full,full,full,level===0 ? new Uint8Array(32) : almost];
    fullPath.set(Buffer.concat(same.slice(1)),97*level+1);
    almostPath.set(Buffer.concat(row.filter((_,i)=>i!==left)),97*level+1);
    almost=hash(row);
    full=hash(same);
  }
  const one=await rebuild(1,[0]), end=pin(2**32,full), prev=pin(2**32-1,almost);
  const max=publishEvmPathUpdate(one.snapshot,end,{...first,path:fullPath});
  assert.equal(max.length,1536);
  assert.deepEqual(refreshEvmPaths(one.snapshot,end,[one.get(0)],max)[0].path,fullPath);
  const penultimate={...first,index:2**32-2,path:almostPath};
  const final=appendEvmPaths(prev,end,penultimate,first.commitment,[2**32-1]);
  assert.equal(final.boundary.index,2**32-1);
  assert.deepEqual(final.openings,[final.boundary]);
  checkEvmOpening(end,final.boundary);
  final.openings[0].path.fill(0);
  final.openings[0].commitment.fill(0);
  checkEvmOpening(end,final.boundary);
  assert.equal(final.update.length,16*32);
  assert.deepEqual(refreshEvmPaths(prev,end,[penultimate],final.update)[0].path.slice(1,97),fullPath.slice(1,97));

  console.log({wasmCalls,oldCount,newCount,damaged,maxBytes:max.length,finalAppendBytes:final.update.length});
  // Same target, two retained openings, varying suffix lengths. Include
  // boundary extraction only in the local route, which also updates the tip.
  const m=65537, benchmark=[];
  for (const delta of [1,64,1024,4096,32768]) {
    const n=m-delta;
    const a=await rebuild(n,[0,n-1]), b=await rebuild(m,[0,n-1]);
    const savedPair=[a.get(0),a.get(n-1)], expected=[b.get(0),b.get(n-1)];
    const msg=publishEvmPathUpdate(a.snapshot,b.snapshot,b.get(n-1));
    const measure=async run=>{
      const times=[];
      for (let i=0;i<11;i++) {
        const start=millis();
        const paths=await run();
        const end=millis();
        assert.deepEqual(paths,expected);
        if (i) times.push(end-start);
      }
      times.sort((a,b)=>a-b);
      return Number(((times[4]+times[5])/2).toFixed(3));
    };
    const wasmMs=await measure(async()=>{
      const actual=await rebuild(m,[0,n-1]);
      return [actual.get(0),actual.get(n-1)];
    });
    const refreshMs=await measure(()=>refreshEvmPaths(a.snapshot,b.snapshot,savedPair,msg));
    const localMs=await measure(()=>{
      const appended=appendEvmPaths(a.snapshot,b.snapshot,a.get(n-1),suffix(n,m));
      return refreshEvmPaths(a.snapshot,b.snapshot,savedPair,appended.update);
    });
    benchmark.push({from:n,to:m,delta,bytes:msg.length,wasmMs,refreshMs,localMs});
  }
  console.table(benchmark);

  // Use the wallet's actual two-input statement preview. First note held at
  // the checkpoint, second independently received in the new suffix.
  const {ownerRoot}=await vault.open(new Uint8Array(32).fill(17));
  const asset=new Uint8Array(32), poolScope=new Uint8Array(32).fill(0xab);
  const notes=[6,97].map(index=>({index,note:{
    ownerRoot,amount:BigInt(index),salt:new Uint8Array(24).fill(index),
  }}));
  for (const {index,note} of notes) leaves.set(await vault.evmCommitment(asset,note),index*32);
  const start=await rebuild(35,[6,34]), target=await rebuild(99,[6,97]);
  const appended=appendEvmPaths(start.snapshot,target.snapshot,start.get(34),suffix(35,99),[97]);
  const refreshed=refreshEvmPaths(start.snapshot,target.snapshot,[start.get(6)],appended.update);
  const preview=paths=>vault.previewEvm({
    asset,poolScope,root:Buffer.from(target.snapshot.current.slice(2),"hex"),
    inputs:notes.map((p,i)=>({...p,path:paths[i].path})),
    withdrawal:103n,recipient:new Uint8Array(20).fill(1),memoHash:keccak_256(new Uint8Array()),
    outputs:range(3).map(()=>({ownerRoot:new Uint8Array(32),amount:0n,salt:new Uint8Array(24)})),
  });
  const result=await preview([...refreshed,...appended.openings]);
  assert.equal(result.length,352);
  assert.deepEqual(result,await preview([target.get(6),target.get(97)]));
  console.log("Two-input Wasm preview matched cold recovery. No spend submitted.");
  await vault.clear();
} finally {
  vault?.dispose();
  await server.close();
}
