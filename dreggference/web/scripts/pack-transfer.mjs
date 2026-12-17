// Bundle the private send recorded on the site's deployment (VITE_DREGG_NETWORK, default
// devnet), with its key and the verifier, into one page that needs no network.
import { readFileSync, writeFileSync } from "node:fs";
import { build } from "esbuild";
import { capturesDir, descriptionPath, esbuildSite } from "./site-deployment.ts";
const output = process.argv[2];
if (!output) throw new Error("Usage: node scripts/pack-transfer.mjs OUTPUT.html");
const source = process.env.VITE_DREGG_NETWORK || "devnet";
const network = JSON.parse(readFileSync(descriptionPath(".", source), "utf8")).network;
const dir = capturesDir("public", network);
const manifest = JSON.parse(readFileSync(dir + "/captures.json", "utf8"));
const send = manifest.captures.transfer;
if (!send) throw new Error("No private send is recorded on " + network + "; run scripts/rebuild-proof-history.mjs");
const read = async file => readFileSync(file);
const bundle = async name => (await build({
  entryPoints:["src/"+name+".ts"],write:false,bundle:true,minify:true,format:"iife",
  loader:{".html":"text"},plugins:[esbuildSite(source, read)],
  target:"es2022",define:{"import.meta.url":"document.baseURI"},
})).outputFiles[0].text;
const recorded = [send.file, ...send.proofs.map(p => p.file), ...send.proofs.map(p => manifest.keys[p.kind].file)];
const files = Object.fromEntries([...recorded.map(file => "captures/" + network + "/" + file), "dregg_explorer.wasm"]
  .map(file=>[file,readFileSync("public/"+file).toString("base64")]));
const pack = JSON.stringify({files,worker:await bundle("explorer-worker")}).replaceAll("<","\\u003c");
const app = await bundle("explorer-page");
const html = `<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta name="referrer" content="no-referrer">
  <meta http-equiv="Content-Security-Policy" content="default-src 'none'; connect-src 'none'; worker-src blob:; script-src 'unsafe-inline' 'wasm-unsafe-eval'; style-src 'unsafe-inline'">
  <title>JoinSplit archive · DreggFi</title>
  <style>${readFileSync("src/explorer.css","utf8")}</style>
</head>
<body>
  <main id="explorer-view"></main>
  <script>window.transferPack=${pack};${app}</script>
</body>
</html>`;
writeFileSync(output,html,{flag:"wx"});
console.log("Wrote",output,html.length,"characters");
