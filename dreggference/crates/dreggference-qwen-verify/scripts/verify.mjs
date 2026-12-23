// SPDX-License-Identifier: AGPL-3.0-or-later
// node verify.mjs <wasm> <model_root> <evidence> <ordinary|drain> [repeats]
// `verifier(bytes)` takes the module's bytes and runs unchanged in a browser.

export async function verifier(wasm) {
  const { exports: x } = (await WebAssembly.instantiate(wasm, {})).instance;
  return (root, evidence, drain) => {
    const len = root.length + evidence.length;
    const at = x.reserve(len) >>> 0;
    const input = new Uint8Array(x.memory.buffer, at, len);
    input.set(root);
    input.set(evidence, root.length);
    const ruling = ["refused", "clean", "suspicious"][x.verify(at, len, drain ? 1 : 0)];
    return { ruling, memory: x.memory.buffer.byteLength };
  };
}

if (typeof process !== "undefined" && process.argv?.[1]?.endsWith("verify.mjs")) {
  const { readFile } = await import("node:fs/promises");
  const mode = process.argv[5];
  if (mode !== "ordinary" && mode !== "drain") {
    console.error(`unknown withdrawal ${mode}: ordinary | drain`);
    process.exit(2);
  }
  const [wasm, root, evidence] = await Promise.all(process.argv.slice(2, 5).map((p) => readFile(p)));
  const run = await verifier(wasm);
  for (let i = 0; i < Number(process.argv[6] ?? 1); i++) {
    const t = performance.now();
    const r = run(root, evidence, mode === "drain");
    console.log(`${r.ruling} in ${(performance.now() - t).toFixed(0)} ms, ${(r.memory / 2 ** 20).toFixed(0)} MiB of memory`);
  }
}
