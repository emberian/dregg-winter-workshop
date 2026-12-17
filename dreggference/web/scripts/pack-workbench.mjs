// Pack the offline edition: the recorded runs, the receipt reader, the
// Inference reference terms and the local WASM verifiers in one HTML file.
// No wallet state, session data, server credentials or remote connections;
// everything else links to the hosted site.
import { createHash } from "node:crypto";
import { existsSync, readFileSync, readdirSync, statSync, writeFileSync } from "node:fs";
import { resolve, dirname } from "node:path";
import { fileURLToPath } from "node:url";
import { build } from "esbuild";
import { capturesDir, descriptionPath, esbuildSite } from "./site-deployment.ts";

const path = process.argv[2];
if (!path || (process.argv[3] && !["--finality", "--receipts", "--native"].includes(process.argv[3])))
  throw Error("Usage: node scripts/pack-workbench.mjs OUTPUT.html [--finality|--receipts|--native] [--attach-notice FILE.notice EXPECTED_SHA256]");
// Only explicit private copies carry a receipt. An embedded fingerprint
// checks file consistency; it cannot independently authenticate the sender.
const attach = process.argv[3] === "--receipts" && process.argv[4] === "--attach-notice";
if (attach ? process.argv.length !== 7 : process.argv.length > 4)
  throw Error("Usage: node scripts/pack-workbench.mjs OUTPUT.html --receipts --attach-notice FILE.notice EXPECTED_SHA256");
let included;
if (attach) {
  const input = process.argv[5];
  const pin = process.argv[6].toLowerCase();
  const size = statSync(input).size;
  if (size <= 130 || size > 130 + (8 << 20) || !/^[0-9a-f]{64}$/.test(pin))
    throw Error("Supply a bounded .notice and the independently retained SHA-256.");
  const bytes = readFileSync(input);
  if (bytes.length !== size || bytes.subarray(0, 8).toString("ascii") !== "DRGFIAC1" ||
      createHash("sha256").update(bytes).digest("hex") !== pin)
    throw Error("The original receipt and buyer fingerprint must match.");
  included = { "included.notice": bytes.toString("base64"), "included.sha256": pin };
}
const entry = process.argv[3] === "--finality"
  ? 'if (!location.hash) location.replace("#protocol/interchain/sol-eth-paid/finality/mainnet");'
  : process.argv[3] === "--receipts" ? 'if (!location.hash) location.replace("#verify");'
  : process.argv[3] === "--native" ? 'if (!location.hash) location.replace("#buy/native");' : "";
const file = resolve(path);
process.chdir(fileURLToPath(new URL("../", import.meta.url)));
const read = (name) => readFileSync(name, "utf8");
const encode = (name) => readFileSync(name).toString("base64");
// The captures recorded on the deployment (the recorded swap run replays its swap).
const network = JSON.parse(read(descriptionPath(".", process.env.VITE_DREGG_NETWORK || "devnet"))).network;
const captures = capturesDir("public", network);
const recorded = existsSync(captures) ? readdirSync(captures).map(name => "captures/" + network + "/" + name) : [];
const archive = Object.fromEntries(
  [
    ...recorded,
    "dregg_explorer.wasm",
    "dregg_notice.wasm",
    "dregg_history.wasm",
    "dregg_finality.wasm",
    "finality/sepolia-2026-12-17.json",
    "finality/mainnet.json",
    "finality/paid.bin",
    "finality/run10.bin",
    "dreggfi_vault.wasm",
  ].map((key) => [key, encode("public/" + key)]),
);
if (included) Object.assign(archive, included);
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
    // The deployment the hosted site is built for (VITE_DREGG_NETWORK, default devnet).
    esbuildSite(process.env.VITE_DREGG_NETWORK || "devnet", async file => readFileSync(file)),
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
const styles = ["desk", "enamel", "bench", "protocol", "compute", "native-r1", "flows/network", "activity", "notice"].map(name => read("src/" + name + ".css")).join("\n")
  .replace('url("./signal-traces.svg")', 'url("data:image/svg+xml;base64,' + encode("src/signal-traces.svg") + '")');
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
  <title>Recorded runs and local tools · DreggFi</title>
  <link rel="icon" href="${icon}">
  <script>${read("public/appearance.js")}</script>
  <style>${styles}</style>
</head>
<body>
  <header class="df-top"><div class="df-top-inner">
    <a class="df-brand" href="#protocol"><img src="${icon}" width="30" height="30" alt="">DreggFi</a>
    <nav class="df-nav" aria-label="Main">
      <a href="#protocol">Recorded runs</a>
      <a href="#buy">Inference</a>
      <a href="#verify">Receipt</a>
      <a href="#network">Deployment</a>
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
    <nav><a href="https://fi-demo.dregg.pro/#desk" target="_blank" rel="noopener">Live demo ↗</a>
    <a href="https://fi-demo.dregg.pro/#wallet" target="_blank" rel="noopener">Wallet ↗</a>
    <a href="https://fi-demo.dregg.pro/#proofs" target="_blank" rel="noopener">Proofs ↗</a></nav>
  </footer>
  <script>${entry}window.DREGG_FILES=${JSON.stringify(archive)};${outputFiles[0].text}</script>
</body>
</html>`;
writeFileSync(file, content, { flag: "wx", mode: included ? 0o600 : 0o644 });
console.log("Wrote", file, content.length, "characters");
