// A private, persistent pipe into the linked Rust relay test. No keys or
// openings for transfer outputs leave the browser. The deposit is public.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { createInterface } from "node:readline";
import { resolve } from "node:path";

export function pairedBank() {
  const runner = process.env.DREGG_PAIR_DAEMON_TEST;
  const test = "joinsplit_pair::paired_session::signed_wallet";
  const flags = ["--ignored","--exact",test,"--test-threads=1","--nocapture"];
  const proc = spawn(runner || "cargo", runner ? flags : [
    "test","--locked","--offline","-j2","-p","dreggference-node","--bin","dreggfi-devnetd",
    "--features","litesvm-harness,pool5-pair-lab","--",...flags,
  ], {cwd:resolve("../.."),stdio:["pipe","pipe","inherit"]});
  const lines = createInterface({input:proc.stdout})[Symbol.asyncIterator]();
  const result = new Promise(r => proc.once("close", r));
  function write(field) {
    const len = Buffer.alloc(4);
    len.writeUInt32LE(field.length);
    proc.stdin.write(len);
    proc.stdin.write(field);
  }
  let count=0, last;
  return {
    get snapshot() { return last; },
    async submit(data, deposit, memo) {
      assert.ok(count < 2);
      if (!count) { write(deposit); write(Buffer.from(memo,"base64")); }
      write(data);
      for (;;) {
        const {value, done} = await lines.next();
        assert.ok(!done,"Rust receiver exited without a payment receipt");
        const at = value.indexOf("DWW_RECEIPT ");
        if (at < 0) { console.log(value); continue; }
        const {receipt,sync,observation} = JSON.parse(value.slice(at+12));
        assert.equal(receipt.poi_verified,true);
        assert.equal(receipt.output_tree_root,sync.pool_root);
        assert.equal(sync.leaf_count,3+count*2);
        assert.equal(sync.spent_nullifiers.length,2+count*2);
        assert.equal(sync.drgdisc3_pairs.length,count+1);
        assert.equal(sync.drgdisc3_pairs[count].tx_signature,receipt.tx_signature);
        if (observation) {
          assert.equal(observation.signature,receipt.tx_signature);
          assert.equal(observation.root,sync.pool_root);
          assert.equal(observation.commitment,"finalized");
        } else assert.ok(!process.env.DREGG_PAIR_AGAVE_RUNNER,"missing finalized receipt");
        last=sync;
        count++;
        console.log("BANK "+JSON.stringify({leg:count,body:data.length,receipt,observation}));
        return receipt;
      }
    },
    async finish() {
      proc.stdin.end();
      assert.equal(count,2);
      for await (const line of lines) console.log(line);
      assert.equal(await result,0);
    },
    close(){ if(proc.exitCode===null) proc.kill(); },
  };
}
