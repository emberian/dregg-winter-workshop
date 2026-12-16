// Run after build.sh with DREGG_BONSAI_2B_GGUF=/path/to/model.gguf.
// Replay a public test prompt through the actual guest and browser WASI
// adapter. All lease identifiers are synthetic. No wallet or worker.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { transform } from "esbuild";

const path = process.env.DREGG_BONSAI_2B_GGUF;
assert(path, "Set DREGG_BONSAI_2B_GGUF to the pinned 2B GGUF");
const load = (name) => readFile(new URL("../" + name, import.meta.url));
const src = await transform(await load("src/buyer/runtime.wasi.ts"), { loader: "ts", format: "esm" });
const { BuyerFiles, runBuyer } = await import("data:text/javascript;base64," + Buffer.from(src.code).toString("base64"));
const wasm = await WebAssembly.compile(await load("public/confidential-buyer.wasm"));
const files = new BuyerFiles(await readFile(path));

// Native DRGVTOK2 for [760,6511,314,9338,369] with local ColMaxNorm7,
// 10-bit activations and the registered W=8 ChunkBuf configuration.
const bytes = (hex) => [...Buffer.from(hex, "hex")];
const prompt = bytes("e284ae02888ecb61125cf756227482f4bed7db71570ba10256e6a943baf9fa2c");
const plan = bytes("2daecd7226b6c1b6865a191c8781f96909b0130dc6d01dc9390a7c39292ad021");
const tips = [
  bytes("5ed11f2ef40766baba50c19e08c1993657f0dc4164b0f200688795256679dbf4"),
  bytes("46e45e419c56dcaf1ff5038bd280c58b6b46a64ab20669fbd05677e7f203ed58"),
];
const tokens = [11751, 13, 198];
function deny() {
  throw new Error("Unexpected transport or wallet activity during replay");
}

function replay(corrupt) {
  files.setPrompt("The capital of France is");
  const output = [];
  let previous = Array(32).fill(0);
  files.entries.set("/outbox", files.entries.get("/sketch"));
  for (let i = 0; i < tips.length; i++) {
    const dir = "/outbox/step-" + (i + 1);
    const tip = [...tips[i]];
    // Re-pin the false record so rejection must come from model replay.
    if (corrupt && i === 1) tip[0] ^= 1;
    const data = Buffer.from(JSON.stringify({
      target: 2, leaf: Array(32).fill(1), previous, prompt, plan, tip,
      tokens: tokens.slice(0, i + 2), text: i ? " Paris.\n" : " Paris.",
    }));
    const pin = createHash("sha256").update(data).digest();
    files.entries.set(dir, files.entries.get("/sketch"));
    for (const [name, body] of [["result.json", data], ["result.pin", pin]]) {
      // The model entry constructor gives the fixture the same read-only
      // byte-backed semantics as a caller-supplied file.
      files.entries.set(dir + "/" + name, new BuyerFiles(body).entries.get("/model"));
    }
    previous = [...pin];
  }
  try {
    runBuyer(wasm, {
      args: ["confidential-buyer", "verify", "/prompt", "/outbox"],
      env: { DREGG_BONSAI_2B_GGUF: "/model" }, files,
      stdout: (buf) => output.push(Buffer.from(buf)), stdin: deny,
      open: deny, close: deny, read: deny, write: deny, progress() {},
    });
    return JSON.parse(Buffer.concat(output));
  } finally {
    files.clear(false);
  }
}

assert.deepEqual(replay(false), {
  tokens, text: " Paris.\n", paid_tokens: 2, requested: 2, complete: true,
});
assert.throws(() => replay(true), /saved prefix disagrees with model replay/);
console.log("Bonsai 2B guest replay matched both native prefix digests and rejected a re-pinned false tip.");
