// Serve only completed Vite builds on loopback. Never inject the reload
// client into a deployment or serve arbitrary paths in the working tree.
import { createServer } from "node:http";
import { createReadStream, existsSync, mkdtempSync, readFileSync, realpathSync, rmSync, statSync, watch } from "node:fs";
import { spawn } from "node:child_process";
import { fileURLToPath } from "node:url";
import { tmpdir } from "node:os";
import { extname, join, sep } from "node:path";
import { randomUUID } from "node:crypto";

const root = fileURLToPath(new URL("../", import.meta.url));
const port = Number(process.env.PREVIEW_PORT || 4186);
const host = "127.0.0.1:" + port;
const work = realpathSync(mkdtempSync(join(tmpdir(), "dreggfi-local-")));
const types = {".html":"text/html; charset=utf-8",".js":"text/javascript",".css":"text/css",".svg":"image/svg+xml",
  ".json":"application/json",".pdf":"application/pdf",".wasm":"application/wasm",".woff2":"font/woff2",".png":"image/png"};
const reads=new Set(["/v1/status","/v1/eth/activity","/v1/eth/inference/offer","/v1/inference/offer","/v1/inference/status","/v1/lab/catalog"]);
const prior=[];
let active, building = false, pending = false, timer;
function rebuild() {
  if (building) { pending = true; return; }
  building = true;
  const next = join(work, randomUUID());
  const child = spawn(process.execPath, [join(root, "node_modules/vite/bin/vite.js"), "build", "--logLevel", "warn", "--emptyOutDir", "--outDir", next],
    {cwd:root, stdio:["ignore","inherit","inherit"]});
  child.once("close", code => {
    if (code === 0 && existsSync(join(next,"index.html"))) {
      if (active) prior.unshift(active);
      active = {dir:next, revision:randomUUID()};
      console.log(new Date().toISOString(), "http://" + host + "/#image", active.revision);
      if (prior.length>2) rmSync(prior.pop().dir,{recursive:true,force:true});
    } else {
      console.warn(new Date().toISOString(), "Build failed. Keeping last release.");
      rmSync(next,{recursive:true,force:true});
    }
    building = false;
    if (pending) { pending = false; schedule(); }
  });
}
function schedule() { clearTimeout(timer); timer = setTimeout(rebuild,450); }
function file(dir, pathname) {
  try {
    const path = realpathSync(join(dir,pathname));
    if (path.startsWith(dir+sep) && statSync(path).isFile()) return path;
  } catch {}
}
const server = createServer(async (request,response) => {
  const reply = (code,mime,body) => {response.writeHead(code,{"Content-Type":mime});response.end(body)};
  response.setHeader("Cache-Control","no-store");
  response.setHeader("Cross-Origin-Opener-Policy","same-origin");
  response.setHeader("Cross-Origin-Embedder-Policy","require-corp");
  response.setHeader("Cross-Origin-Resource-Policy","same-origin");
  if (request.headers.host !== host || !["GET","HEAD"].includes(request.method)) return reply(403,"text/plain","Local preview only");
  let pathname;
  try { pathname = decodeURIComponent(new URL(request.url,"http://"+host).pathname); }
  catch { return reply(400,"text/plain","Invalid URL"); }
  if (!active) return reply(503,"text/html",'<meta http-equiv="refresh" content="2"><p>Building DreggFi…</p>');
  if (reads.has(pathname)) {
    try {
      // Public snapshots only. Never forward credentials, query or body.
      const source=await fetch("https://fi-demo.dregg.pro"+pathname, {
        redirect:"error", signal:AbortSignal.timeout(8000)
      });
      if (!source.ok) throw Error();
      return reply(200,"application/json", JSON.stringify(await source.json()));
    } catch {return reply(503,"application/json","{}");}
  }
  if (pathname === "/__revision") return reply(200,"text/plain",active.revision);
  if (pathname === "/__reload.js") return reply(200,"text/javascript",`
    const current = new URL(document.currentScript.src).search;
    let refreshPending = false;
    async function poll(){
      try {
        const r = await fetch('/__revision', {cache:'no-store'});
        if (r.ok && '?' + (await r.text()) !== current && !refreshPending) {
          refreshPending = true;
          location.reload();
        }
      } catch {} finally { setTimeout(poll,1250); }
    }
    poll();
  `);
  if (pathname.endsWith("/")) pathname += "index.html";
  const filename = file(active.dir,pathname) ||
    (pathname.startsWith("/assets/") && prior.map(r=>file(r.dir,pathname)).find(Boolean));
  if (!filename) return reply(404,"text/plain","Missing file");
  const type = types[extname(filename)] || "application/octet-stream";
  if (extname(filename)===".html") return reply(200,type,readFileSync(filename,"utf8")
    .replace("</head>",'<meta name="fi-local-preview" content="read-only"><script defer src="/__reload.js?'+active.revision+'"></script></head>'));
  response.writeHead(200,{"Content-Type":type});
  createReadStream(filename).on("error",()=>response.destroy()).pipe(response);
});
server.listen(port,"127.0.0.1",()=>{
  for (const dir of ["src","public","flows","explorer"]) {
    if (existsSync(join(root,dir))) watch(join(root,dir),{recursive:true},schedule).on("error",console.error);
  }
  watch(root,(_,name)=>{ if (["index.html","vite.config.ts","package.json",".env",".env.local"].includes(name)) schedule(); });
  process.on("SIGHUP",schedule);
  rebuild();
});
