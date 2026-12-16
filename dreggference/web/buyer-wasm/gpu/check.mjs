// Run entirely locally. Only code is routed. The GGUF is opened with an
// HTML file input. Private probes stay in the two nested buyer workers.
import { readFile } from "node:fs/promises";
import { createRequire } from "node:module";
import { resolve } from "node:path";
import { createServer } from "node:http";
import { build } from "esbuild";

const { chromium } = createRequire(import.meta.url)("playwright");
const [wasmPath, ggufPath, ...requested] = process.argv.slice(2);
if (!wasmPath || !ggufPath) throw new Error("Expected MODULE.wasm MODEL.gguf [--prepare | --tamper | LAYER ...]");
const layers = requested.length ? requested : ["1"];
const resources = new Map([
  ["/", ["text/html", '<!doctype html><link rel="icon" href="data:,"><input type="file">']],
  ["/probe.wasm", ["application/wasm", await readFile(wasmPath)]],
]);
for (const script of ["worker.js", "probe.js"]) {
  const { outputFiles } = await build({
    entryPoints: [resolve(import.meta.dirname, script)], format: "esm", bundle: true,
    loader: { ".wgsl": "text" }, write: false,
  });
  resources.set("/" + script, ["text/javascript", outputFiles[0].contents]);
}
const browser = await chromium.launch({ channel: "chrome", headless: true });
const server = createServer((req, response) => {
  const res = resources.get(req.url);
  if (!res || req.method !== "GET") return response.writeHead(404).end();
  response.writeHead(200, {
    "Content-Type": res[0], "Cross-Origin-Opener-Policy": "same-origin",
    "Cross-Origin-Embedder-Policy": "require-corp",
  });
  response.end(res[1]);
});
try {
  await new Promise(resolve => server.listen(0, "127.0.0.1", resolve));
  const origin = "http://127.0.0.1:" + server.address().port;
  const context = await browser.newContext();
  const page = await context.newPage();
  page.on("console", m => console.log(m.text()));
  page.on("pageerror", err => console.error(err.message));
  await page.goto(origin);
  await page.locator("input").setInputFiles(resolve(ggufPath));
  await page.evaluate(async layers => {
    const wasm = await WebAssembly.compileStreaming(fetch("/probe.wasm"));
    const imports = WebAssembly.Module.imports(wasm);
    if (!imports.some(i => i.module === "gpu" && i.name === "contract") ||
        imports.some(i => i.module === "dpw") !== (layers[0] === "--prepare")) {
      throw new Error("Use the buyer module for --prepare and gpu-parity.wasm for all other checks.");
    }
    const worker = new Worker("/probe.js", { type: "module" });
    await new Promise((resolve, reject) => {
      worker.onmessage = ({ data }) => data === true ? resolve() : reject(new Error(data));
      worker.onerror = event => reject(new Error(event.message));
      worker.postMessage({ wasm, model: document.querySelector("input").files[0], layers });
    });
  }, layers);
} finally {
  server.close();
  await browser.close();
}
