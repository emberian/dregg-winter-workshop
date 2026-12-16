// Bundle the public JoinSplit proof and verifier for use without a network.
import { readFileSync, writeFileSync } from "node:fs";
import { build } from "esbuild";
const output = process.argv[2];
if (!output) throw new Error("Usage: node scripts/pack-transfer.mjs OUTPUT.html");
const bundle = async name => (await build({
  entryPoints:["src/"+name+".ts"],write:false,bundle:true,minify:true,format:"iife",
  loader:{".html":"text"},
  target:"es2022",define:{"import.meta.url":"document.baseURI"},
})).outputFiles[0].text;
const files = Object.fromEntries(["transfer-devnet.json","transfer-proof.bin","transfer-vk.bin","dregg_explorer.wasm"]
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
