// Pack the checked-in records, the tab program and local WASM verifiers.
// No wallet state, session data, server credentials or remote connections.
import { readFileSync, writeFileSync } from "node:fs";
import { resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";

const path = process.argv[2];
if (!path || (process.argv[3] && !["--finality", "--receipts", "--native"].includes(process.argv[3])))
  throw Error("Usage: node scripts/pack-workbench.mjs OUTPUT.html [--finality|--receipts|--native]");
const entry = process.argv[3] === "--finality"
  ? 'if (!location.hash) location.replace("#protocol/interchain/sol-eth-paid/finality/mainnet");'
  : process.argv[3] === "--receipts" ? 'if (!location.hash) location.replace("#activity/receipts");'
  : process.argv[3] === "--native" ? 'if (!location.hash) location.replace("#buy/native");' : "";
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
    "dregg_notice.wasm",
    "dregg_history.wasm",
    "dregg_finality.wasm",
    "finality/mainnet.json",
    "finality/paid.bin",
    "finality/run10.bin",
    "dreggfi_vault.wasm",
  ].map((key) => [key, encode("public/" + key)]),
);
// Use the same worker and pinned circuit when opened from a file.
// The existing explorer Wasm in the archive is shared by both verifiers.
for (const worker of ["local-claim", "finality/check", "notice"]) {
  const claim = await build({
    entryPoints: [(worker === "notice" ? "src/" : "src/flows/") + worker + ".worker.ts"],
    define: { "import.meta.env.BASE_URL": '""' },
    loader: { ".gz": "dataurl" },
    write: false, bundle: true, minify: true, format: "iife", target: "es2022",
  });
  archive[worker + ".worker.js"] = Buffer.from(claim.outputFiles[0].contents).toString("base64");
}
const { outputFiles } = await build({
  define: { "import.meta.url": "document.baseURI" },
  entryPoints: ["src/flows/app.ts"],
  loader: { ".css": "empty" },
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
const icon = "data:image/svg+xml;base64," + encode("public/dreggfi.svg");
const styles = ["desk", "protocol", "compute", "native-r1", "flows/network", "activity", "notice"].map(name => read("src/" + name + ".css")).join("\n");
const appearance = read("index.html").match(/<label class="df-theme"[^>]*>[\s\S]*?<\/label>/)?.[0];
if (!appearance?.includes('id="appearance"')) throw Error("Missing appearance selector");
const content = `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="referrer" content="no-referrer">
  <meta name="theme-color" content="#f6f6f2">
  <meta http-equiv="Content-Security-Policy" content="default-src 'none'; script-src 'unsafe-inline' 'wasm-unsafe-eval'; style-src 'unsafe-inline'; img-src data:; connect-src data:; worker-src blob:; base-uri 'none'; form-action 'none'">
  <title>Workshop · DreggFi</title>
  <link rel="icon" href="${icon}">
  <script>${read("public/appearance.js")}</script>
  <style>${styles}</style>
</head>
<body>
  <header class="df-top"><div class="df-top-inner">
    <a class="df-brand" href="#protocol"><img src="${icon}" width="30" height="30" alt="">DreggFi</a>
    <nav class="df-nav" aria-label="Main">
      <a href="#protocol">Workshop</a>
      <a href="#buy">Compute</a>
      <a href="#network">Network</a>
      <a href="#activity/receipts">Receipts</a>
    </nav>
    <div class="df-end">${appearance}Offline edition</div>
  </div></header>
  <main id="desk-page">
    <noscript>Enable JavaScript for local verification.</noscript>
    <div id="protocol-view" hidden></div>
    <div id="compute-view" hidden></div>
    <div id="pool-view" hidden></div>
  </main>
  <footer class="df-footer">
    <span>DreggFi · Recorded runs and local tools</span>
    <nav><a href="https://fi-demo.dregg.pro/#wallet" target="_blank" rel="noopener">Devnet wallet ↗</a>
    <a href="https://fi-demo.dregg.pro/#explorer" target="_blank" rel="noopener">Explorer ↗</a>
    <a href="https://fi-demo.dregg.pro/#lab" target="_blank" rel="noopener">Lab ↗</a></nav>
  </footer>
  <script>${entry}window.DREGG_FILES=${JSON.stringify(archive)};${outputFiles[0].text}</script>
</body>
</html>`;
writeFileSync(file, content, { flag: "wx" });
console.log("Wrote", file, content.length, "characters");
