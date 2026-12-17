// Node 24 + local Google Chrome. The browser never opens a debugging socket.
import assert from "node:assert/strict";
import { spawn } from "node:child_process";
import { mkdtemp, readFile, rm, writeFile } from "node:fs/promises";
import { resolve, dirname } from "node:path";
import { pathToFileURL } from "node:url";
import { setTimeout as delay } from "node:timers/promises";

if (process.argv.length !== 3) throw Error("Pass the path to issue.json");
const file = resolve(process.argv[2]);
const issue = JSON.parse(await readFile(file, "utf8"));
const tmp = await mkdtemp("/dev/shm/press-reader-");
const chrome = spawn("/usr/bin/google-chrome", [
  "--headless=new", "--remote-debugging-pipe", "--disable-background-networking",
  "--disable-component-update", "--disable-sync", "--disable-default-apps",
  "--disable-extensions", "--no-first-run", "--no-default-browser-check",
  "--host-resolver-rules=MAP * ~NOTFOUND", "--disable-breakpad",
  "--user-data-dir=" + tmp + "/profile", "about:blank"
], {stdio: ["ignore", "ignore", "pipe", "pipe", "pipe"]});
const exited = new Promise(resolve => {
  chrome.on("exit", resolve);
  chrome.on("error", resolve);
});
let seq = 0, stream = "", diagnostics = "";
const waiting = new Map();
const exceptions = [];
chrome.stderr.setEncoding("utf8").on("data", text => {
  diagnostics = (diagnostics + text).slice(-1000);
});
chrome.stdio[4].setEncoding("utf8").on("data", chunk => {
  stream += chunk;
  let boundary;
  while ((boundary = stream.indexOf("\0")) >= 0) {
    const reply = JSON.parse(stream.slice(0, boundary));
    stream = stream.slice(boundary + 1);
    if (reply.method === "Runtime.exceptionThrown")
      exceptions.push(reply.params.exceptionDetails.exception?.description);
    waiting.get(reply.id)?.(reply);
  }
});

function command(method, params = {}, sessionId) {
  return new Promise((resolve, reject) => {
    const id = ++seq;
    const timeout = setTimeout(() => {
      waiting.delete(id);
      reject(Error(method + " timed out. " + diagnostics));
    }, 8000);
    waiting.set(id, ({result, error}) => {
      clearTimeout(timeout);
      waiting.delete(id);
      if (error) reject(Error(method + " " + error.message));
      else resolve(result);
    });
    chrome.stdio[3].write(JSON.stringify({id,method,params,sessionId})+"\0");
  });
}

async function until(check, description) {
  for (let i = 0; i < 100; i++) {
    if (await check()) return;
    await delay(50);
  }
  throw Error(description + " failed. " + exceptions.join(" "));
}

try {
  const {targetId} = await command("Target.createTarget", {url:"about:blank"});
  const {sessionId} = await command("Target.attachToTarget", {targetId,flatten:true});
  const page = (method, params) => command(method, params, sessionId);
  await command("Browser.setDownloadBehavior", {behavior:"allow",downloadPath:tmp});
  await page("Runtime.enable");
  await page("Network.enable");
  await page("Network.setBlockedURLs", {urls:["http://*","https://*","ws://*","wss://*"]});
  await page("Emulation.setDeviceMetricsOverride", {width:1120,height:1360,deviceScaleFactor:1,mobile:false});
  await page("Page.navigate", {url:pathToFileURL(resolve(dirname(file), "issue.html")).href});
  async function js(expression) {
    const {result,exceptionDetails} = await page("Runtime.evaluate",
      {expression,userGesture:true,returnByValue:true});
    if (exceptionDetails) throw Error(exceptionDetails.exception?.description || "script error");
    return result.value;
  }
  await until(() => js("document.querySelectorAll('#pads button').length===32"), "page load");
  await until(() => js("document.getElementById('title')?.textContent") .then(x => x===issue.title), "embedded edition");
  if (process.env.PRESS_SCREENSHOT) {
    const {data} = await page("Page.captureScreenshot", {format:"png"});
    await writeFile(process.env.PRESS_SCREENSHOT, Buffer.from(data,"base64"), {flag:"wx"});
  }
  const {root} = await page("DOM.getDocument");
  const {nodeId} = await page("DOM.querySelector", {nodeId:root.nodeId,selector:"#open"});
  const open = path => page("DOM.setFileInputFiles", {nodeId,files:[path]});
  await open(file);
  await until(() => js("$('mode').textContent==='Issue score'||!!$('fileStatus').textContent"), "issue");
  assert.equal(await js("$('fileStatus').textContent"), "");
  assert.equal(await js("$('title').textContent"), issue.title);
  assert.deepEqual(await js("notes()"), issue.score);
  await js("$('play').click()");
  await until(() => js("context?.state==='running' && ! $('cursor').hidden"), "play");
  await js("$('play').click()");
  assert.ok(await js("$('cursor').hidden"));

  const wrong = structuredClone(issue);
  wrong.score[0][1]++;
  await writeFile(tmp+"/invalid.json",JSON.stringify(wrong));
  await open(tmp+"/invalid.json");
  await until(() => js("!!$('fileStatus').textContent"), "corruption refusal");
  assert.deepEqual(await js("notes()"), issue.score);
  await writeFile(tmp+"/altered.json",JSON.stringify({...issue,text:issue.text+"!"}));
  await open(tmp+"/altered.json");
  await until(() => js("$('fileStatus').textContent==='Edition checksum mismatch.'"), "body refusal");
  assert.equal(await js("$('story').textContent"),issue.text);

  let expected = [...issue.taps];
  if (expected.length === 64) {
    await js("$('clear').click()");
    expected = [];
  }
  const pad = Array.from({length:32}, (_,i) => i).find(i => !expected.includes(i*15));
  if (pad === undefined) expected = expected.filter(tick => tick !== 0);
  else expected = [...expected, pad*15].sort((a,b) => a-b);
  await js("document.querySelectorAll('#pads button')["+(pad??0)+"].click()");
  assert.equal(await js("$('mode').textContent"),"Your draft");
  await js("$('export').click()");
  const download = () => readFile(tmp+"/taps.json","utf8");
  await until(async () => {
    try { return !!(await download()); }
    catch(error) { if (error.code !== "ENOENT") throw error; }
  }, "download");
  assert.deepEqual(JSON.parse(await download()), expected);
  if (process.env.PRESS_TAPS) await writeFile(process.env.PRESS_TAPS, await download(), {flag:"wx"});
  await js("$('reset').click()");
  assert.deepEqual(await js("notes()"), issue.score);
  assert.deepEqual(exceptions, []);
  console.log("Chrome offline reader passed. Issue", issue.issue, "played", issue.taps.length,
    "taps, rejected altered score and text, exported", expected.length, "draft taps and restored original.");
} finally {
  chrome.stdio[3].end();
  const timeout = setTimeout(() => chrome.kill(), 3000);
  await exited;
  clearTimeout(timeout);
  await rm(tmp,{recursive:true,force:true,maxRetries:3});
}
