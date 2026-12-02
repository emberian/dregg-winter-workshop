const { test } = require("node:test");
const assert = require("node:assert/strict");
const { H5, Q5, settleQ5Lift, loadVector, verifyAll } = require("../docs/verifier.js");
const fixture = require("../docs/vectors/real_bonsai27b_proof.json");

test("settlement preserves unit differences for positive and negative large lifts", () => {
  const root = new Uint8Array(32);
  const weights = new Int8Array(321).fill(125);
  weights[320] = 1;
  for (const sign of [-1, 1]) {
    const bc = Array(321).fill(sign * Number(H5));
    bc[320] = sign * 20000;
    const exact = bc.reduce((acc, b, i) => acc + BigInt(b) * BigInt(weights[i]), 0n);
    const z = sign * 20000;
    assert.equal(exact, Q5 * BigInt(z));
    assert.ok(exact * BigInt(sign) > 2n ** 53n);
    const check = y => settleQ5Lift(bc, weights, [y], [z], 1, 321, 1, root);
    assert.equal(check(0).ok, true);
    for (const y of [-1, 1]) {
      const verdict = check(y);
      assert.equal(verdict.ok, false);
      assert.deepEqual(verdict.badRows, { p61: [0], m61: [0] });
    }
  }
});

test("registered fixture requires every opening and the winning settlement slice", () => {
  const good = loadVector(fixture);
  const result = verifyAll(good);
  assert.equal(result.ok, true, result.verdict);
  for (const key of ["registered_ptq1", "ptq1_opening", "bc", "w", "y5", "z", "w_col_offset"]) {
    const partial = { ...good };
    delete partial[key];
    assert.equal(verifyAll(partial).ok, false, key);
  }
  assert.equal(verifyAll({ ...good, t_tok: 0 }).ok, false);
  const col = result.proof.j * good.dims.r + result.proof.sv * 16;
  assert.equal(verifyAll({ ...good, w_col_offset: col + 1 }).ok, false);
});

test("a vector whose planes are not the registered five primes is rejected", () => {
  const good = loadVector(fixture);
  const { PRIMES5 } = require("../docs/verifier.js");
  assert.deepEqual(good.primes, PRIMES5);
  for (const primes of [
    [251, 241, 239, 233, 227],
    [241, 251, 239, 233, 229],
    [251, 241, 239, 233],
    [251, 241, 239, 233, 229, 227],
    [255, 241, 239, 233, 229],
    undefined,
  ]) {
    const r = verifyAll({ ...good, primes });
    assert.equal(r.ok, false, String(primes));
    assert.deepEqual(r.steps.filter(s => !s.ok).map(s => s.id), ["coordinates"], String(primes));
  }
});

test("a full 34816-column projection crosses exact accumulation chunks", () => {
  const n = 34816;
  const weights = Int8Array.from({ length: n }, (_, i) => (i % 3 - 1) * 127);
  const y = Int16Array.from(weights, w => -127 * w);
  const result = settleQ5Lift([-127], weights, y, new Int32Array(n), 1, 1, n, new Uint8Array(32));
  assert.equal(result.ok, true, result.reason);
});

test("a sparsely perturbed separable block fails the full-width projection", () => {
  const { blockAdmissible } = require("../docs/verifier.js");
  const r = 128, p = 251;
  const block = new Uint8Array(r * r);
  for (let i = 0; i < block.length; ++i) {
    let v = Math.floor(i / r) & (i % r), sign = 1;
    while (v) { v &= v - 1; sign = -sign; }
    block[i] = sign > 0 ? 1 : p - 1;
  }
  for (let i = 0; i < 13; ++i) block[131 * i] = 0;
  const verdict = blockAdmissible(block, r, p);
  assert.equal(verdict.ok, false);
  assert.match(verdict.reason, /Kronecker/);
});

test("each browser demo reaches its designated security check", () => {
  const { tampers } = require("../docs/verifier.js");
  const v = loadVector(fixture);
  for (const [name, id, reason] of [
    ["stackedH", "weight-opening", "strip-mismatch"],
    ["lowRankShift", "block-rank", "off-diagonal"],
    ["kroneckerH128", "block-rank", "kronecker"],
    ["flipPtq1Trit", "weight-opening", "registered-root"],
    ["forgeY", "freivalds", "product-mismatch"],
  ]) {
    const { pub } = tampers[name](v);
    const r = verifyAll(pub);
    assert.equal(r.ok, false, name);
    assert.deepEqual(r.steps.filter(s => !s.ok).map(s => [s.id, s.reason]), [[id, reason]], name);
    assert.ok(r.steps.some(s => s.id === "noise-replay" && s.ok), name);
    if (["stackedH", "lowRankShift", "kroneckerH128"].includes(name)) {
      const pf = r.proof, p = pub.primes[pf.t], { r: width, k } = pub.dims;
      const col = pf.j * width + pf.sv * 16 - pub.w_col_offset;
      const reduce = x => ((x % p) + p) % p;
      for (let row = 0; row < 16; row++) for (let j = 0; j < width; j++) {
        const i = pf.i * width + pf.su * 16 + row, l = pf.l * width + j;
        assert.equal(pf.a_strip[row * width + j], i < pub.t_tok ? reduce(pub.bc[i * k + l]) : 0, name);
        assert.equal(pf.b_strip[j * 16 + row], reduce(pub.w[l * pub.n_settle + col + row]), name);
      }
      const settled = settleQ5Lift(pub.bc, pub.w, pub.y5, pub.z, pub.t_tok, k, pub.n_settle, pub.header.root);
      assert.equal(settled.ok, true, name + " settlement: " + settled.reason);
    }
  }
});
