// Compare the wallet's local selection with every singleton and pair.
import assert from "node:assert/strict";
import { createServer } from "vite";
const server = await createServer({optimizeDeps:{noDiscovery:true},
  server:{middlewareMode:true,hmr:false,ws:false}});
try {
  const {selectEvmPayment:select} = await server.ssrLoadModule("/src/evm-select.ts");
  const notes = amounts => amounts.map((amount,i) => ({note:{amount:BigInt(amount)},snapshot:{indices:[i,0]}}));
  const sum = xs => xs.reduce((v,x) => v+x.note.amount,0n);
  let cases=0;
  const check = (xs,target,exact = false) => {
    for (const preferPair of [false,true]) {
      cases++;
      const eligible = xs.flatMap((a,i) => [[a], ...xs.slice(i+1).map(b => [a,b])])
        .filter(set => (!exact || sum(set) === target) && sum(set) >= target && sum(set) < (1n<<128n))
        .sort((a,b) => (preferPair ? -1 : 1)*(a.length-b.length) || (sum(a)<sum(b) ? -1 : sum(a)>sum(b) ? 1 : 0));
      if (!eligible.length) {
        assert.throws(() => select(xs,target,exact,preferPair), /balance|pair|exact/);
        continue;
      }
      const original = xs.slice();
      const got = select(xs,target,exact,preferPair);
      assert.deepEqual(xs,original);
      assert.ok(got.every(x => xs.includes(x)));
      assert.equal(new Set(got).size,got.length);
      assert.equal(got.length,eligible[0].length);
      assert.equal(sum(got),sum(eligible[0]));
      assert.deepEqual(select(xs.slice().reverse(),target,exact,preferPair),got);
    }
  };
  // Exhaust all multisets of up to five notes of value 1 through 7.
  function visit(values) {
    const xs = notes(values);
    for(let target=1n;target<=15n;target++) { check(xs,target); check(xs,target,true); }
    if(values.length<5) for(let v=values.at(-1) ?? 1;v<=7;v++) visit([...values,v]);
  }
  visit([]);
  const max = (1n<<128n)-1n;
  check(notes([max-4n,6n,4n]),max);
  check(notes([max-1n,2n]),max);
  check(notes([max-3n,1n,1n,1n]),max);
  check(notes([max,1n,max-1n]),max);
  const [copy] = notes([5]);
  assert.throws(()=>select([copy,structuredClone(copy)],10n),/Refresh/);
  assert.throws(()=>select(notes([1]),0n),/Invalid/);
  assert.throws(()=>select(notes([max+1n]),1n),/Refresh/);
  console.log(cases,"selection comparisons passed including equal amounts, exact pairs, fragmentation and uint128 limits.");
} finally { await server.close(); }
