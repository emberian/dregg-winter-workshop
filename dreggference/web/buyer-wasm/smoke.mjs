// Exercise the shipped WebAssembly module with the browser's actual WASI
// adapter. No worker, lease, GGUF or network access is needed.
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { readFile } from "node:fs/promises";
import { transform } from "esbuild";

const load = (name) => readFile(new URL("../" + name, import.meta.url));
const bytes = await load("public/confidential-buyer.wasm");
const manifest = JSON.parse(await load("public/confidential-buyer.json"));
assert.equal(createHash("sha256").update(bytes).digest("hex"), manifest.sha256);
const wasm = await WebAssembly.compile(bytes);
const imports = WebAssembly.Module.imports(wasm);
assert.deepEqual(imports.filter(i => i.module !== "wasi_snapshot_preview1")
  .map(i => i.module + "." + i.name).sort(), [
    "dpw.close", "dpw.open", "dpw.read", "dpw.save_query", "dpw.save_reply", "dpw.write", "gpu.contract",
  ]);
assert(imports.some(i => i.name === "random_get"));
const src = await transform(await load("src/buyer/runtime.wasi.ts"), { loader: "ts", format: "esm" });
const { BuyerFiles, runBuyer } = await import("data:text/javascript;base64," + Buffer.from(src.code).toString("base64"));

function deny() {
  throw new Error("unexpected transport, wallet or stdout activity");
}
function reject(args, expected, model = new Uint8Array(7)) {
  const files = new BuyerFiles(model);
  files.setPrompt("Paris");
  const env = { DREGG_BONSAI_2B_GGUF: "/model", PRIVATE_SKETCH_DIR: "/sketch" };
  assert.throws(() => runBuyer(wasm, {
    args: ["confidential-buyer", ...args], env, files,
    stdin: deny, stdout: deny, open: deny, close: deny, read: deny, write: deny,
    progress() {},
  }), expected);
  assert.deepEqual([...files.entries.keys()].sort(), ["/", "/model", "/prompt", "/sketch"]);
  files.clear(false);
}
reject(["buy", "/prompt", "/outbox", "--tokens", "0"], /expected 1 to 64 paid tokens/);
reject(["buy", "/prompt", "/outbox", "--tokens", "65"], /expected 1 to 64 paid tokens/);
reject(["prepare", "/prompt"], /Expected the pinned 429183456-byte model/);
reject(["buy", "/prompt", "/outbox"], /Expected the pinned 429183456-byte model/);
if (process.argv.includes("--full-size")) {
  const pins = JSON.parse(await load("src/flows/service-pins.json"));
  reject(["prepare", "/prompt"], new RegExp("Wrong .* SHA-256, expected " + pins.model_sha256),
    new Uint8Array(429183456));
}
if (process.argv.includes("--gpu-error")) {
  // Start a real preparation with a simulated local device failure. A
  // missing error, another dispatch, or a published cache would be a bug.
  const path = process.env.DREGG_BONSAI_2B_GGUF;
  assert(path, "Set DREGG_BONSAI_2B_GGUF to the pinned 2B GGUF");
  const files = new BuyerFiles(await readFile(path));
  files.setPrompt("Paris");
  let calls = 0;
  try {
    assert.throws(() => runBuyer(wasm, {
      args: ["confidential-buyer", "prepare", "/prompt"],
      env: { DREGG_BONSAI_2B_GGUF: "/model", PRIVATE_SKETCH_DIR: "/sketch", DREGG_WEBGPU: "1" },
      files, stdin: deny, stdout: deny, open: deny, close: deny, read: deny, write: deny,
      gpu() { calls++; return -1; },
      progress() {},
    }), /Stream\(Weight\)/);
    assert.equal(calls, 1);
    assert(!files.entries.has("/sketch/packed"));
  } finally {
    files.clear(false);
  }
}
console.log("Buyer WASM, imports, limits and model rejection passed.");
