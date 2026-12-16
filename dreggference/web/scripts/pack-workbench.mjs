// Pack the checked-in records, the tab program and local WASM verifiers.
// No wallet state, session data, server credentials or remote connections.
import { readFileSync, writeFileSync } from "node:fs";
import { resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const path = process.argv[2];
if (!path) throw Error("Usage: node scripts/pack-workbench.mjs OUTPUT.html");
const file = resolve(path);
process.chdir(fileURLToPath(new URL("../", import.meta.url)));
const read = (name) => readFileSync(name, "utf8");
const encode = (name) => readFileSync(name).toString("base64");
const archive = Object.fromEntries(
  [
    "coreceipt-devnet.json",
    "coreceipt-cost.json",
    "coreceipt-proof.bin",
    "coreceipt-vk.bin",
    "dregg_explorer.wasm",
    "dregg_history.wasm",
    "dreggfi_vault.wasm",
  ].map((key) => [key, encode("public/" + key)]),
);
const { outputFiles } = await build({
  define: { "import.meta.url": "document.baseURI" },
  entryPoints: ["src/flows/app.ts"],
  write: false,
  bundle: true,
  minify: true,
  format: "iife",
  target: "es2022",
  plugins: [
    {
      name: "tab-program",
      setup(builder) {
        builder.onResolve({ filter: /\.(wprog|sembook|ssp1)\?url$/ }, (args) => ({
          path: resolve(dirname(args.importer), args.path.split("?")[0]),
          namespace: "tab-program",
        }));
        builder.onLoad({ filter: /.*/, namespace: "tab-program" }, (args) => ({
          contents: 'export default "data:application/octet-stream;base64,' + encode(args.path) + '";',
        }));
      },
    },
  ],
});
const content = read("flows/index.html")
  .replace("script-src 'self'", "script-src 'unsafe-inline'")
  .replace("style-src 'self'", "style-src 'unsafe-inline'")
  .replace("connect-src 'self' data: http://127.0.0.1:47920", "connect-src data:")
  .replace(
    '<link rel="stylesheet" href="/src/flows/style.css">',
    () => "<style>" + read("src/flows/style.css").replace('@import "./network.css";',read("src/flows/network.css")) + "</style>",
  )
  .replace(
    '<script type="module" src="/src/flows/app.ts"></script>',
    () => "<script>window.DREGG_FILES=" + JSON.stringify(archive) + ";" + outputFiles[0].text + "</script>",
  );
if (content.includes('src="/src/') || content.includes('href="/src/') || !content.includes("DREGG_FILES="))
  throw Error("Could not inline the workbench");
writeFileSync(file, content, { flag: "wx" });
console.log("Wrote", file, content.length, "characters");
