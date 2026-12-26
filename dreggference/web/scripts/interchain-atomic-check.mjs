// SPDX-License-Identifier: AGPL-3.0-or-later
// What `src/interchain_atomic.ts` promises, checked on the proofs taken from mainnet: `node scripts/interchain-atomic-check.mjs` (Node 23.6 or later reads the TypeScript as it is).
// `--all` turns a bit in every byte of every trie node and header, where otherwise it is one byte in thirteen. The short parts are turned byte by byte either way.
// `--chain base --lots 120`, or `--chain robinhood --units 2000000000 --floor 12600 --cap 16200`, composes one transaction, checks it and prints what it does.
import { readFileSync } from "node:fs";
import { isMainThread, parentPort, Worker, workerData } from "node:worker_threads";
import { keccak_256 } from "@noble/hashes/sha3.js";
import * as i from "../src/interchain_atomic.ts";

const capture = JSON.parse(readFileSync(new URL("../src/interchain_capture.json", import.meta.url), "utf8"));
const un = h => Uint8Array.from(Buffer.from(h, "hex")), hx = b => Buffer.from(b).toString("hex"), text = s => new TextEncoder().encode(s);
const SECRET = keccak_256(text("a key for this check")), maker = i.addressOf(SECRET);
const world = (chain, confirmedOnly = false) => {
  const trust = i.trustOf(capture, chain, confirmedOnly), proof = i.partsOf(capture, chain), followed = i.follow(proof, i.trustOf(capture, chain)), state = i.startState(chain, trust, followed, maker);
  return { trust, proof, followed, state };
};
const spot = w => w.followed.price.usdE8 / 100_000_000n * 100n;
const wishOf = (chain, w) => chain === "base" ? { kind: "swap", lots: 120n } : { kind: "collar", units: 2_000_000_000n, floor: spot(w) * 9n / 1000n * 100n, cap: spot(w) * 115n / 10000n * 100n };
const make = (w, wish, fault) => i.compose(w.state, w.proof, w.trust, w.followed, wish, SECRET, fault);

if (!isMainThread) {
  // One bit of one byte, over a share of all the bytes.
  const { chain, share, of, all } = workerData, w = world(chain), parts = make(w, wishOf(chain, w)), before = hx(i.stateDigest(w.state)), codes = {}, taken = [];
  let n = 0, k = 0;
  for (const [name, b] of Object.entries(parts)) for (let at = 0; at < b.length; at++) {
    const long = /\[\d+\]$|^code$|^payload$/.test(name);
    if (long && !all && at % 13 !== name.length % 13 && at > 3 && at < b.length - 1) continue;
    if (k++ % of !== share) continue;
    const v = i.verify(w.state, i.flip(parts, name, at, (at * 5 + name.length) % 8), w.trust);
    n++;
    if (v.ok) taken.push(`${name}[${at}]`); else (codes[v.refusal.code] ??= new Set()).add(name.replace(/\[\d+\]$/, ""));
  }
  parentPort.postMessage({ n, taken, codes, same: hx(i.stateDigest(w.state)) === before });
} else {
  const arg = n => { const at = process.argv.indexOf("--" + n); return at < 0 ? undefined : process.argv[at + 1]; };
  if (arg("chain")) {
    const w = world(arg("chain")), wish = arg("chain") === "base" ? { kind: "swap", lots: BigInt(arg("lots")) } : { kind: "collar", units: BigInt(arg("units")), floor: BigInt(arg("floor")), cap: BigInt(arg("cap")) };
    const v = i.verify(w.state, make(w, wish), w.trust);
    console.log(v.ok ? JSON.stringify({ transaction: "0x" + hx(v.executed.tx), stateRootAfter: "0x" + hx(v.executed.stateAfter), legs: Object.fromEntries(v.executed.rows.map(r => [r.name, Object.fromEntries(r.deltas.map(([a, n]) => [i.assetName(a), String(n)]))])) }, null, 2) : `${v.refusal.code} at ${v.refusal.part}: ${v.refusal.message}`);
    process.exit(v.ok ? 0 : 1);
  }

  let failed = 0, checks = 0;
  const check = (name, ok, detail = "") => { checks++; if (!ok) failed++; console.log(`${ok ? "ok  " : "FAIL"} ${name}${!ok && detail ? ": " + detail : ""}`); };
  const code = run => { try { run(); return "taken"; } catch (e) { if (!(e instanceof i.Refusal)) throw e; return e.code; } };
  const is = (name, got, want) => check(`${name}: ${want}`, got === want, got);

  // 1. Hashes and encodings by their published answers.
  check("Keccak-256 of nothing and of abc", hx(i.keccak()) === "c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470" && hx(i.keccak(text("abc"))) === "4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45");
  check("the root of a trie without keys", hx(i.EMPTY_TRIE) === "56e81f171bcc55a6ff8345e692c0f86e5b48e01b996cadc001622fb5e363b421");
  check("under it every key is absent", i.mptLookup(i.EMPTY_TRIE, i.slotKey(5n), [Uint8Array.of(0x80)], "t") === null);
  is("and nothing may follow its one node", code(() => i.mptLookup(i.EMPTY_TRIE, i.slotKey(5n), [Uint8Array.of(0x80), Uint8Array.of(0x80)], "t")), "MptPathInvalid");
  for (const [name, b] of [["a byte below 0x80 with a length", "8105"], ["a short length in the long form", "b801ff"], ["a length with a zero in front", "b90001ff"], ["bytes cut short", "83abcd"], ["nothing", ""]]) is(`RLP, ${name}`, code(() => i.rlpTake(un(b))), "RlpNonCanonical");
  check("RLP of the list [cat, dog]", i.rlpItems(un("c88363617483646f67"), 2).map(x => new TextDecoder().decode(x.body)).join() === "cat,dog" && hx(i.rlpList([i.rlpBytes(text("cat")), i.rlpBytes(text("dog"))])) === "c88363617483646f67");

  // 2. The two chains, from the beacon block down.
  for (const chain of ["base", "robinhood"]) {
    const w = world(chain), f = w.followed, wish = wishOf(chain, w), good = make(w, wish), v = i.verify(w.state, good, w.trust), before = hx(i.stateDigest(w.state));
    console.log(`     ${w.trust.name}: block ${f.blockNumber}, state 0x${hx(f.stateRoot)}, ${w.trust.token.symbol} $${(Number(f.price.usdE8) / 1e8).toFixed(2)}, ${f.steps.length} steps, ${f.confirmed ? "confirmed" : "pending"}, ${v.ms.toFixed(1)} ms`);
    check(`${chain}: the transaction is taken`, v.ok, v.ok ? "" : `${v.refusal.code} at ${v.refusal.part}: ${v.refusal.message} (${v.refusal.expected} / ${v.refusal.got})`);
    if (!v.ok) continue;
    check(`${chain}: every asset adds up to nothing`, i.balanced(v.executed.rows.flatMap(r => r.deltas)));
    check(`${chain}: seventeen public words, from the followed root to the one after`, v.executed.publicWords.length === 136 && i.same(v.executed.publicWords.subarray(0, 32), f.stateRoot) && i.same(v.executed.publicWords.subarray(32, 64), v.executed.stateAfter) && !i.same(f.stateRoot, v.executed.stateAfter));
    is(`${chain}: the same transaction again`, i.verify(v.executed.state, good, w.trust).refusal?.code, "SvmWriteMismatch");
    const done = { ...w.state, done: [hx(v.executed.tx)] };
    is(`${chain}: a transaction that was done`, i.verify(done, good, w.trust).refusal?.code, "AlreadyDone");
    is(`${chain}: a nullifier that was spent`, i.verify({ ...w.state, pool: { ...w.state.pool, spent: v.executed.state.pool.spent } }, good, w.trust).refusal?.code, "NullifierSpent");
    is(`${chain}: a market without the means`, i.verify({ ...w.state, venue: { ...w.state.venue, port: [] } }, good, w.trust).refusal?.code, "PortInsolvent");
    is(`${chain}: another beacon block`, i.verify(w.state, good, { ...w.trust, beacon: i.keccak(w.trust.beacon) }).refusal?.code, "BeaconRootMismatch");
    is(`${chain}: a token with other code`, i.verify(w.state, good, { ...w.trust, token: { ...w.trust.token, codeHash: i.EMPTY_TRIE } }).refusal?.code, "EvmCodeHashMismatch");
    is(`${chain}: signed by somebody else`, i.verify(w.state, i.compose(w.state, w.proof, w.trust, f, wish, keccak_256(text("another key"))), w.trust).refusal?.code, "IntentSignatureMismatch");

    // Whoever makes these signs them too.
    for (const [fault, want] of [["svm.credit", "AtomicFlowUnbalanced"], ["evm.overdraw", "EvmStorageUnderflow"], ["evm.root", "EvmStateRootMismatch"], ["pool.inflate", "AtomicFlowUnbalanced"], ["venue.underpay", "VenueQuoteMismatch"], ...(chain === "robinhood" ? [["vc.absent", "VcCompliancePortMissing"], ["vc.scope", "VcCompliancePortMissing"]] : [])])
      is(`${chain}: ${fault}`, i.verify(w.state, make(w, wish, fault), w.trust).refusal?.code, want);
    check(`${chain}: the ledger is as it was after every refusal`, hx(i.stateDigest(w.state)) === before);
    if (chain === "robinhood") is("a pending assertion where only a confirmed one is taken", i.verify(w.state, good, { ...w.trust, confirmedOnly: true }).refusal?.code ?? "taken", f.confirmed ? "taken" : "OrbitAssertionUnconfirmed");
  }

  // 3. What the page signs is what an Ethereum wallet signs for the typed data that it shows. The signature is Foundry's, `cast wallet sign --data` of `typedExec` under the key 0x0707...07.
  { const of = b => new Uint8Array(32).fill(b), key = of(7), digest = i.execDigest(8453n, of(0x11), of(0x22), of(0x33));
    check("EIP-712 as another wallet has it", hx(i.addressOf(key)) === "4a62316623ad457f02cdc5d997ded67a383ec569" && hx(i.signExec(key, digest)) === "61fd5b76b8eeba34b63d74b3e778e34c3fab388f608ba08ee18c0a5bf4a5ec395642fcf2cfdc6531b93ac70e96b14ffdecdaf8a7d6c9dac6deaffc505f9bab1a1c");
    const m = i.typedExec(8453n, of(0x11), of(0x22), of(0x33)); check("and it shows the order, the transaction and the state", [m.message.order, m.message.transaction, m.message.anchorState].join() === [0x11, 0x22, 0x33].map(b => "0x" + hx(of(b))).join()); }

  // 4. The collar: both sides have something at every price, and together they have the backing.
  { const units = 1_370_000_000n, floor = 12_600n, cap = 16_200n; let ok = true;
    for (let c = 0n; c < 60_000n; c += 7n) { const s = i.settleCollar(units, floor, cap, c); ok &&= s.holder >= 0n && s.dealer >= 0n && s.holder + s.dealer === s.backing && s.holder >= i.settleCollar(units, floor, cap, floor).holder && s.holder <= i.settleCollar(units, floor, cap, cap).holder; }
    check("the collar is backed at every price from nothing up", ok); }

  // 5. The way back to Base.
  { const w = world("base"), p = make(w, wishOf("base", w)), order = i.keccak(text("DRGXC/TERMS/v1"), p.terms), payee = i.addressOf(keccak_256(text("a solver"))), record = i.fillRecord(order, i.EXPIRY - 1n, i.EMPTY_TRIE, payee), leaf = i.recordLeaf(order, record);
    const leaves = Array.from({ length: 9 }, (_, k) => k === 6 ? leaf : i.keccak(Uint8Array.of(k))), { root, path } = i.recordTree(leaves, 6), paid = i.settle(order, p.terms, record, 6, path, root);
    check("a fill in time pays its payee the order's ether", i.same(paid.to, payee) && paid.wei === i.big(p.terms.subarray(128, 144)));
    let refused = 0; for (let at = 0; at < path.length; at++) { const bad = path.slice(); bad[at] ^= 1 << at % 8; if (code(() => i.settle(order, p.terms, record, 6, bad, root)) === "RecordPathMismatch") refused++; }
    for (let at = 0; at < record.length; at++) { const bad = record.slice(); bad[at] ^= 1 << at % 8; if (code(() => i.settle(order, p.terms, bad, 6, path, root)) === "RecordPathMismatch") refused++; }
    check("a changed byte of the path or the record pays nobody", refused === path.length + record.length, String(refused));
    const late = i.fillRecord(order, i.EXPIRY + 1n, i.EMPTY_TRIE, payee), t = i.recordTree([i.recordLeaf(order, late)], 0);
    is("a fill after the order's end", code(() => i.settle(order, p.terms, late, 0, t.path, t.root)), "RecordPathMismatch"); }

  // 6. A bit of any byte.
  const all = process.argv.includes("--all"), of = 4;
  for (const chain of ["base", "robinhood"]) {
    const got = await Promise.all(Array.from({ length: of }, (_, share) => new Promise((yes, no) => { const w = new Worker(new URL(import.meta.url), { workerData: { chain, share, of, all }, argv: [] }); w.once("message", yes); w.once("error", no); })));
    const codes = {}; for (const g of got) for (const [c, names] of Object.entries(g.codes)) for (const n of names) (codes[c] ??= new Set()).add(n);
    const n = got.reduce((a, g) => a + g.n, 0), taken = got.flatMap(g => g.taken);
    check(`${chain}: ${n} transactions with one bit changed are refused, and none changes the ledger`, taken.length === 0 && got.every(g => g.same), taken.slice(0, 12).join(", "));
    for (const [c, names] of Object.entries(codes).sort()) console.log(`     ${c}: ${[...names].join(", ")}`);
  }
  console.log(failed ? `${failed} of ${checks} failed` : `all ${checks} hold`);
  process.exit(failed ? 1 : 0);
}
