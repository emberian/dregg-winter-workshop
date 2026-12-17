// Default: a local relay fixture, real browser vault, proofs and memo scan.
// --devnet: one faucet request and two actual Devnet transfers. Never retry.
import assert from "node:assert/strict";
import { writeFileSync } from "node:fs";
import { resolve } from "node:path";
import { execFileSync } from "node:child_process";
import { createRequire } from "node:module";
import { createServer } from "vite";
import { fixture } from "./pool5-fixture.mjs";
const { chromium } = createRequire(import.meta.url)("playwright");
const args = process.argv.slice(2);
const pairOnly = args[0] === "--pair-wire-only";
const pairLab = args[0] === "--pair-lab";
if ((pairLab || pairOnly) && (!process.env.DREGGFI_WASM_OUT || !args[1])) throw new Error("Expected private pair Wasm directory and empty fixture directory");
const save = (name,data) => writeFileSync(resolve(args[1],name),data,{flag:"wx",mode:0o600});
const live = args[0] === "--devnet";
const swapOnly = live && args[1] === "--swap-only";
const swap = !live || args[1] === "--swap" || swapOnly;
if (args.length !== (pairLab || pairOnly ? 2 : live ? swap ? 2 : 1 : 0)) throw new Error("Usage: node scripts/pool5-wallet-check.mjs [--pair-wire-only DIR | --pair-lab DIR | --devnet [--swap | --swap-only]]");
let server, browser, relay;
try {
  let origin = "https://fi-demo.dregg.pro";
  if (!live) {
    server = await createServer({define:{"import.meta.env.VITE_POOL5_PAIR_LAB":JSON.stringify(pairOnly?"1":"0")},optimizeDeps:{include:["@noble/curves/ed25519.js"]},server:{host:"127.0.0.1",port:0,strictPort:false,hmr:false}});
    await server.listen();
    origin = new URL(server.resolvedUrls.local[0].replace("127.0.0.1","localhost")).origin;
    relay = await fixture(server);
    relay.status.joinsplit_wire = "DRGJSB01";
    if (pairOnly) {
      relay.status.joinsplit_pair_wire = "DRGJSP01";
      relay.status.relayer_pubkey = "ea4a6c63e29c520abef5507b132ec5f9954776aebebe7b92421eea691446d22c";
    }
  }
  const url = new URL("/?task=wallet",origin);
  if (!live) url.searchParams.set("api",origin);
  browser = await chromium.launch({channel:process.env.CHROME_CHANNEL || "chrome"});
  const posts = [], errors = [];
  async function device() {
    // Chrome's virtual authenticator is attached to a tab. Keep only that
    // device across cross-origin navigation, destroying the wallet document,
    // Wasm workers and storage. No private credential leaves Chrome.
    const page = await browser.newPage({viewport:{width:390,height:850}});
    const cdp = await page.context().newCDPSession(page);
    await cdp.send("WebAuthn.enable");
    await cdp.send("WebAuthn.addVirtualAuthenticator", {options:{
      protocol:"ctap2",transport:"internal",hasResidentKey:true,hasUserVerification:true,
      isUserVerified:true,hasPrf:true,
    }});
    if (!live) await cdp.send("Emulation.setHardwareConcurrencyOverride",{hardwareConcurrency:pairLab ? 1 : 2});
    if (pairLab) await page.exposeFunction("recordLabPair",wire=>save("pair.bin",Buffer.from(wire,"base64")));
    page.setDefaultTimeout(30_000);
    page.on("pageerror", e=>{ errors.push(e.message); console.error(e.message); });
    await page.route("**/*",async route=>{
      const req = route.request();
      const target = new URL(req.url());
      if (target.origin !== origin) return route.abort();
      if ((pairOnly || pairLab) && /^\/dreggfi_vault(_mt)?\.wasm$/.test(target.pathname))
        return route.fulfill({path:resolve(process.env.DREGGFI_WASM_OUT,target.pathname.slice(1)),contentType:"application/wasm"});
      if (req.method() === "POST") {
        const allowed = ["/v1/devnet/faucet"];
        if (!swapOnly) allowed.push("/v1/relay/joinsplit","/v1/relay/joinsplit");
        if (swap) allowed.push("/v1/intent/swap");
        if (allowed[posts.length] !== target.pathname) return route.abort();
        posts.push(target.pathname);
      } else if (req.method() !== "GET") return route.abort();
      if (!relay || !target.pathname.startsWith("/v1/")) return route.continue();
      try {
        let body, checkedPair;
        if (target.pathname === "/v1/relay/joinsplit" && relay.status.joinsplit_pair_wire) {
          const data = req.postDataBuffer();
          assert.equal(req.headers()["content-type"],"application/octet-stream");
          assert.equal(data.subarray(0,8).toString(),"DRGJSP01");
          const pins = await relay.handle("/v1/sync");
          save("fixture-pins",Buffer.from(pins.pool_root+pins.clean_assoc_root+pins.bad_gap_root,"hex"));
          save("fixture-leaves",Buffer.concat(pins.association_witnesses.map(w=>Buffer.from(w.note_cm,"hex"))));
          save("request.pair",data);
          let offset=28;
          const [meta,spend,pair,left,right]=Array.from({length:5},(_,i)=>{
            const n=data.readUInt32LE(8+4*i), field=data.subarray(offset,offset+n);
            assert.equal(field.length,n); offset+=n;
            return field;
          });
          assert.equal(offset,data.length);
          body=JSON.parse(meta);
          assert.equal(body.association_proofs,undefined);
          body.drgdisc3_memos=[left.toString("base64"),right.toString("base64")];
          // Publish no fixture effects until the full Rust host checks the
          // packet, rechecks its policy and reproduces this root after restart.
          const expectedRoot = relay.previewJoinRoot(body.joinsplit.statement);
          save("committed-root",Buffer.from(expectedRoot,"hex"));
          const test = "joinsplit_pair::rehearsal::paired_browser_capture_survives_mirror_restart";
          const runner = process.env.DREGG_PAIR_DAEMON_TEST;
          const flags = ["--ignored","--exact",test,"--test-threads=1","--nocapture"];
          const result = execFileSync(runner || "cargo", runner ? flags : [
            "test","--locked","--offline","-j2","-p","dreggference-node","--bin","dreggfi-devnetd",
            "--features","pool5-pair-lab","--",...flags,
          ],{cwd:resolve("../.."),encoding:"utf8",env:{...process.env,DREGG_PAIR_CAPTURE:resolve(args[1])}});
          assert.match(result,/test result: ok\. 1 passed; 0 failed/);
          console.log("Rust relay admitted the paired-only payment and recovered the exact mirror.");
          checkedPair={links:[body.joinsplit.statement.poi_link_commit0,body.joinsplit.statement.poi_link_commit1],
            clean:pins.clean_assoc_root,gap:pins.bad_gap_root,expectedRoot};
          console.log("Paired-only payment",JSON.stringify({body:data.length,metadata:meta.length,
            spend:spend.length,pair:pair.length,memos:left.length+right.length}));
        } else if (target.pathname === "/v1/relay/joinsplit" && relay.status.joinsplit_wire) {
          assert.equal(req.headers()["content-type"],"application/octet-stream");
          const data = req.postDataBuffer();
          const json = execFileSync("../../scripts/check-pool5-association-wire",["--decode"],
            {input:data,maxBuffer:16*1024*1024});
          body = JSON.parse(json);
          if (pairLab) {
            // Freeze the independently built fixture roots before this
            // operation changes either tree. Never take pins from the POST.
            const pins = await relay.handle("/v1/sync");
            save("fixture-pins",Buffer.from(pins.pool_root+pins.clean_assoc_root+pins.bad_gap_root,"hex"));
            save("request.bin",data);
            save("request.json",json);
            // In lab mode both the ordinary evidence and a fresh pair-only
            // receiver must accept before the fixture credits the outputs.
            execFileSync("../../scripts/check-pool5-association-reader",
              [args[1],"--chrome-wallet","--pair-lab"],{stdio:"inherit"});
          }
          console.log("Chrome sent",data.length,"binary bytes. Same fields use",json.length,"JSON bytes.");
        } else {
          if (target.pathname === "/v1/relay/joinsplit") assert.equal(req.headers()["content-type"],"application/json");
          body = req.postDataJSON();
        }
        const json = await relay.handle(target.pathname,body,checkedPair);
        if (checkedPair) assert.equal(json.output_tree_root,checkedPair.expectedRoot);
        await route.fulfill({json});
      } catch(e) {
        errors.push(e.message);
        console.error(e);
        await route.fulfill({status:500,json:{error:e.message}});
      }
    });
    let address;
    async function open() {
      await page.goto(url.href);
      await page.waitForSelector("#prover-dot.online", {state:"attached"});
      await page.click(address ? "#unlock-passkey" : "#create-passkey");
      await page.waitForFunction(()=> !document.querySelector("#workspace").hidden ||
        document.querySelector("#toast.error:not([hidden])"));
      if (!await page.isVisible("#workspace")) throw new Error(await page.textContent("#toast"));
      await page.waitForSelector("#refresh-sync:not([disabled])");
      assert.match(await page.textContent("#scan-status-text"), /owned notes/);
      const observed = await page.textContent("#receiving-address");
      if (address) assert.equal(address, observed);
      else address = observed;
      assert.ok(await page.evaluate(()=>document.documentElement.scrollWidth <= innerWidth));
      return address;
    }
    async function cold() {
      await page.goto("about:blank");
      await cdp.send("Storage.clearDataForOrigin",{origin,storageTypes:"all"});
    }
    async function balance(expected) {
      assert.equal(await page.textContent("#balance-usdc"),expected);
    }
    async function action(id) {
      assert.equal(await page.isEnabled("#"+id+"-submit"),true, id+" disabled");
      await page.click("#"+id+"-submit");
      await page.waitForSelector("#"+id+"-submit:not(.is-busy)", {timeout:1_000_000,state:"attached"});
      const result = page.locator("#"+id+"-result");
      if (!await result.evaluate(el=>el.classList.contains("success"))) throw new Error(await result.innerText());
      if (live) console.log(id,await result.locator(".explorer-link").getAttribute("href"));
    }
    async function send(to, amount) {
      await page.click("#tab-send");
      await page.fill("#send-recipient",to);
      await page.fill("#send-amount",amount);
      assert.equal(await page.isChecked("#settlement-direct"),true);
      await action("send");
      assert.match(await page.textContent("#send-placement"),/Found both outputs.*Pool5/);
      assert.equal(await page.textContent("#poi-status"),"VERIFIED");
    }
    return {page,open,cold,balance,action,send};
  }
  const alice = await device(), bob = await device();
  const destination = await bob.open();
  await bob.balance("0");
  await bob.cold();
  const sender = await alice.open();
  assert.notEqual(sender,destination);
  console.log(live ? "Live Devnet" : "Local relay fixture",await alice.page.textContent("#pool-link"),
    await alice.page.textContent("#prover-label"));
  await alice.action("faucet");
  await alice.balance("25");
  await alice.cold();
  await alice.open();
  await alice.balance("25");
  console.log("Deposit recovered on reopening.");
  if (!swapOnly) {
    if (pairLab) {
      // Offline only. Produce a second proof locally from the same witnesses.
      // The ordinary POST still contains both existing Qrom128 proofs.
      await alice.page.evaluate(async () => {
        const {VaultWasm} = await import("/src/vault.ts");
        const {bytesToBase64,randomBytes} = await import("/src/encoding.ts");
        const proto = VaultWasm.prototype;
        const join = proto.proveJoinSplit, poi = proto.provePoi;
        let payment;
        proto.proveJoinSplit = async function(input) {
          payment = await join.call(this,input);
          return payment;
        };
        proto.provePoi = async function(input) {
          const start = performance.now();
          const normal = await poi.call(this,input);
          const middle = performance.now();
          const pair = await this.provePoiPairLab({...input,entropy:[randomBytes(32),randomBytes(32)]},payment);
          const end = performance.now();
          await window.recordLabPair(bytesToBase64(pair));
          window.publicPair = {pairBytes:pair.length-184,dummy:input.witnesses[1].isDummy,
            normalMs:middle-start, pairMs:end-middle,normalBytes:normal[0].proofBytes.length+normal[1].proofBytes.length};
          return normal;
        };
      });
    }
    if (pairOnly) {
      await alice.page.click("#tab-send");
      assert.equal(await alice.page.isChecked("#pair-proof"),false);
      await alice.page.check("#pair-proof");
      // A profile change while proving must not silently send another
      // construction. Require a new explicit choice after the refusal.
      await alice.page.fill("#send-recipient",destination);
      await alice.page.fill("#send-amount","1");
      const before = posts.length;
      delete relay.status.joinsplit_pair_wire;
      await alice.page.click("#send-submit");
      await alice.page.locator("#send-result").filter({hasText:"relay or association roots changed"}).waitFor({timeout:120000});
      assert.equal(posts.length,before);
      assert.equal(await alice.page.isChecked("#pair-proof"),false);
      relay.status.joinsplit_pair_wire = "DRGJSP01";
      await alice.page.check("#pair-proof");
    }
    await alice.send(destination,"1");
    if (pairOnly) {
      assert.equal(await alice.page.isChecked("#pair-proof"),false);
      assert.match(await alice.page.innerText("#send-result"),/Paired Qrom148 Uniform/);
    }
    if (pairLab) {
      const timing = await alice.page.evaluate(()=>window.publicPair);
      assert.equal(timing.dummy,true);
      console.log("Chrome D6 association",JSON.stringify(timing));
    }
    await alice.balance("24");
    await alice.cold();
    await bob.open();
    await bob.balance("1");
    console.log("The recipient recovered 1 USDC with only the device passkey.");
    // Switch capability while the recipient tab is open. The wallet
    // must use the status it reconfirms immediately before submission.
    if (relay) {
      delete relay.status.joinsplit_pair_wire;
      delete relay.status.joinsplit_wire;
    }
    await bob.send(sender,"0.5");
    await bob.balance("0.5");
    await bob.cold();
    await alice.open();
    await alice.balance("24.5");
    console.log("Recipient spent 0.5 USDC. Original sender recovered 24.5 USDC.");
  }
  let swapped = false;
  if (swap && await alice.page.isEnabled("#swap-submit")) {
    await alice.page.click("#tab-swap");
    await alice.page.waitForSelector("#swap-privacy");
    assert.match(await alice.page.textContent("#swap-privacy"), /Devnet.*owner root.*relay.*fill secret.*encrypts.*change note/s);
    const sendCount = await alice.page.locator("#recovered-send option").count();
    if (relay) {
      // Compare actual outbound browser requests to the synthetic private
      // witness in memory. Only the pass/fail flags leave this test tab.
      await alice.page.evaluate(async () => {
        const { VaultWasm } = await import("/src/vault.ts");
        const { bytesToBase64, bytesToBase64Url, bytesToHex } = await import("/src/encoding.ts");
        const prove = VaultWasm.prototype.proveCoReceipt, fetch = window.fetch;
        VaultWasm.prototype.proveCoReceipt = async function(input) {
          const notes = [input.changeNote,input.feeNote,...input.inputs.map(i=>i.note)];
          const forbidden = [...notes,...notes.map(n=>n.subarray(111)),input.entropy]
            .flatMap(b=>[bytesToBase64(b),bytesToBase64Url(b),bytesToHex(b),JSON.stringify([...b])]);
          window.privacy = {seen:false,leak:false};
          window.fetch = (url,options) => {
            const wire = String(url)+JSON.stringify(options?.headers)+String(options?.body);
            if (forbidden.some(value=>wire.includes(value))) window.privacy.leak = true;
            if (String(url).endsWith("/v1/intent/swap")) window.privacy.seen = true;
            return fetch.call(window,url,options);
          };
          return prove.call(this,input);
        };
      });
    }
    assert.equal(await alice.page.inputValue("#swap-sell-asset"),"usdc");
    assert.equal(await alice.page.inputValue("#swap-sell-amount"),"10");
    assert.equal(await alice.page.inputValue("#swap-min-out"),"0.01");
    await alice.action("swap");
    if (relay) assert.deepEqual(await alice.page.evaluate(()=>window.privacy),{seen:true,leak:false});
    await alice.cold();
    await alice.open();
    assert.equal(await alice.page.locator("#recovered-send option").count(),sendCount,
      "a swap pair must not appear in recovered sends");
    const remaining=swapOnly ? "15" : "14.5";
    await alice.balance(remaining);
    const bought = await alice.page.textContent("#balance-wsol");
    assert.ok(Number(bought) >= 0.01);
    console.log("Swap recovered after reopening,",remaining,"USDC and",bought,"wSOL.");
    swapped = true;
  } else if (swap) {
    throw new Error("Swap requested but relay registration unavailable.");
  }
  if (relay) {
    relay.status.direct_joinsplit_vk_digest = relay.status.spine_joinsplit_vk_digest;
    delete relay.status.atomic_swap_change;
    await alice.cold();
    await alice.open();
    assert.equal(await alice.page.isEnabled("#settlement-direct"),false);
    assert.equal(await alice.page.isEnabled("#settlement-layerless"),true);
    assert.equal(await alice.page.isEnabled("#swap-submit"),false);
  }
  assert.equal(posts.length,swapOnly ? 2 : swapped ? 4 : 3);
  assert.deepEqual(errors,[]);
  console.log(live ? "Real Devnet relay receipts and wallet snapshots." : "Local fixture only, no RPC or chain submission.");
} finally {
  await browser?.close();
  await server?.close();
}
