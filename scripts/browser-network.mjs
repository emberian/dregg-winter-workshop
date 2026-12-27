// SPDX-License-Identifier: AGPL-3.0-or-later
// Run a command from the built web directory on a fresh local proof network.
import assert from "node:assert/strict";
import { spawn, execFileSync } from "node:child_process";
import { once } from "node:events";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const { getJson, readyNode, localProofEnv } = await import(pathToFileURL(resolve("scripts/demo-checks.mjs")));
const { SOLANA_SQUARED_BIN: bin, SOLANA_SQUARED_SBF_SO: program, SOURCE_COMMIT: commit } = process.env;
assert.ok(bin && program && commit && process.argv[2]);
assert.equal(execFileSync(bin, ["--version"], { encoding: "utf8" }).trim(), "solana-squared " + commit);
const free = port => new Promise(done => {
  const s = createServer();
  s.once("error", () => done(false));
  s.listen(port, "127.0.0.1", () => s.close(() => done(true)));
});
let base = 21000 + (process.pid % 300) * 100;
for (let n = 0; !(await Promise.all(Array.from({ length: 96 }, (_, i) => free(base + i)))).every(Boolean); n++) {
  assert.ok(n < 300, "no free localnet port range");
  base = base >= 50900 ? 21000 : base + 100;
}
const url = offset => "http://127.0.0.1:" + (base + offset);
const dir = mkdtempSync(join(tmpdir(), "journeys-")), net = join(dir, "net");
const localnet = (action, ...args) => execFileSync(bin, ["localnet", action, "--dir", net, ...args], { env: action === "up" ? localProofEnv(program) : process.env, stdio: "inherit", timeout: 600_000 });
const children = [];
function service(name, args) {
  const child = spawn(bin, args, { stdio: ["ignore", "inherit", "inherit"] });
  children.push(child);
  writeFileSync(join(dir, name + ".pid"), String(child.pid));
  child.on("exit", (code, signal) => { if (code) console.error(name, code, signal); });
}
try {
  localnet("up", "--program", program, "--execution", "l1-proof", "--credentials", "--slot-orders",
    "--slot-len", "1", "--provers", "1", "--base-port", String(base));
  // The credentials issuer pays a separate, once-a-day claim. The payment
  // and private-note journeys start with the public demo grant of 0.02 SOL.
  service("faucet", ["faucet", "--network", join(net, "network.toml"), "--key-file", join(net, "keys/credential-faucet.key"),
    "--ledger", join(dir, "public-payments"), "--bind-addr", "127.0.0.1:" + (base + 87), "--here", "20000000", "--above", "0", "--daily", "100"]);
  const config = join(dir, "front.toml");
  writeFileSync(config, `bind_addr = "127.0.0.1:${base + 90}"
web_root = ${JSON.stringify(resolve("dist"))}
node = "${url(2)}"
others = ["${url(1)}"]
faucet = "${url(87)}"
explorer = "${url(8)}"
sequencer = "${url(1)}"
limits = { looks = 3000, actions = 200, all_actions = 300, faucet = 80, sockets = 60, keys = 40, all_keys = 80, queries = 600, all_queries = 900, solana = 400 }
`);
  service("front", ["front", "--config", config]);
  const site = "http://localhost:" + (base + 90), node = site + "/node";
  await readyNode(site, node, 420_000, true);
  const status = await getJson(node + "/status"), network = await getJson(node + "/network");
  assert.equal(status.build, commit);
  assert.equal(BigInt((await getJson(node + "/faucet")).lamports), 20_000_000n);
  assert.equal((await getJson(node + "/manifest")).execution.mode, "l1-zk-proof");
  console.log("Browser network", JSON.stringify({ commit, site, base, vault: network.vault, settledBy: network.settledBy, l1: status.l1_seq }));
  service("maker", ["seed-demo", "--dir", net, "--payer-key", join(net, "keys/payer.key"), "--keep"]);
  service("onion", ["onion-gateway", "--network", join(net, "network.toml"), "--bind-addr", "127.0.0.1:" + (base + 89)]);
  const cmd = spawn(process.argv[2], process.argv.slice(3), { stdio: "inherit",
    env: { ...process.env, DEMO_SITE: site, DEMO_NODE: node, ONION_URL: url(89), DEMO_BASE: String(base), DEMO_NET_DIR: net } });
  const [code] = await once(cmd, "exit");
  process.exitCode = code ?? 1;
} finally {
  const stopped = await Promise.allSettled(children.map(async child => {
    if (child.exitCode !== null || child.signalCode !== null) return;
    const args = execFileSync("ps", ["-ww", "-o", "pid,etime,args", "-p", String(child.pid)], { encoding: "utf8" });
    assert.ok(args.includes(dir), "unexpected service process");
    const ended = once(child, "exit");
    child.kill("SIGTERM");
    await ended;
  }));
  localnet("down");
  for (const result of stopped) if (result.status === "rejected") throw result.reason;
  rmSync(dir, { recursive: true, force: true });
}
