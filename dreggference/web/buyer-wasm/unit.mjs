// Cargo runner for Rust unit tests only. The only preopen is a fresh scratch
// directory. Any attempt to open a DPW connection is an immediate test failure.
import assert from "node:assert/strict";
import { readFile, mkdtemp, rm } from "node:fs/promises";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { WASI } from "node:wasi";

const [, , path, ...args] = process.argv;
const scratch = await mkdtemp(join(tmpdir(), "buyer-wasm-"));
try {
  const wasi = new WASI({
    version: "preview1",
    args: ["buyer-unit", "--test-threads=1", "--no-capture", ...args],
    preopens: { "/tmp": scratch },
  });
  const deny = () => assert.fail("unit tests must be offline");
  const { instance } = await WebAssembly.instantiate(await readFile(path), {
    ...wasi.getImportObject(),
    dpw: { open: deny, read: deny, write: deny, close: deny, save_query: deny, save_reply: deny },
    gpu: { contract: deny },
  });
  process.exitCode = wasi.start(instance);
} finally {
  await rm(scratch, { recursive: true });
}
