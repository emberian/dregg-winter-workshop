// SPDX-License-Identifier: AGPL-3.0-or-later
// Run a command from the built web directory on a fresh local proof network.
//   node browser-network.mjs [--markets] [--faulty-l1] [--two-provers] [--no-maker] [--bounty] COMMAND...
// --two-provers lets a new batch make progress during a long L1 proof. --no-maker leaves the order book idle.
// --bounty: with the bounty that a deployed network begins with (`seed-demo --bounty-only`), a treasury that pays the faucet, which draws on it (`--purse-key`).
// --markets: with the public pool and order book. --faulty-l1: the sequencer reaches Solana through `l1-fault.mjs`, whose switch is at $DEMO_L1_FAULT.
import assert from "node:assert/strict";
import { spawn, execFileSync } from "node:child_process";
import { once } from "node:events";
import { existsSync, mkdtempSync, openSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createServer } from "node:net";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { pathToFileURL } from "node:url";

const { getJson, readyNode, localProofEnv } = await import(pathToFileURL(resolve("scripts/demo-checks.mjs")));
const command = process.argv.slice(2), options = command.splice(0, Math.max(command.findIndex(a => !a.startsWith("--")), 0));
for (const o of options) assert.ok(["--markets", "--faulty-l1", "--two-provers", "--no-maker", "--bounty"].includes(o), "unknown option " + o);
const { SOLANA_SQUARED_BIN: bin, SOLANA_SQUARED_SBF_SO: program, SOURCE_COMMIT: commit } = process.env;
assert.ok(bin && program && commit && command.length);
assert.equal(execFileSync(bin, ["--version"], { encoding: "utf8" }).trim(), "solana-squared " + commit);
const free = port => new Promise(done => {
  const s = createServer();
  s.once("error", () => done(false));
  s.listen(port, "127.0.0.1", () => s.close(() => done(true)));
});
// Under 32768, from where Linux takes the ports of outgoing connections: one of those came between the look and the listener.
let base = 21000 + (process.pid % 116) * 100;
for (let n = 0; !(await Promise.all(Array.from({ length: 96 }, (_, i) => free(base + i)))).every(Boolean); n++) {
  assert.ok(n < 116, "no free localnet port range");
  base = base >= 32500 ? 21000 : base + 100;
}
const url = offset => "http://127.0.0.1:" + (base + offset);
const dir = mkdtempSync(join(tmpdir(), "journeys-")), net = join(dir, "net");
const localnet = (action, ...args) => execFileSync(bin, ["localnet", action, "--dir", net, ...args], { env: action === "up" ? localProofEnv(program) : process.env, stdio: "inherit", timeout: 600_000 });
const children = [], servers = [];
function service(name, args) {
  const child = spawn(bin, args, { stdio: ["ignore", "inherit", "inherit"] });
  children.push(child);
  writeFileSync(join(dir, name + ".pid"), String(child.pid));
  child.on("exit", (code, signal) => { if (code) console.error(name, code, signal); });
}
const ended = pid => { try { process.kill(pid, 0); return false; } catch { return true; } };
/** Start the sequencer again on a manifest of its own, in which Solana is at the proxy. It finds its batches in its log. */
async function throughProxy() {
  const { base58, faultyL1 } = await import(pathToFileURL(resolve("scripts/l1-fault.mjs")));
  const config = join(net, "sequencer.toml"), pidFile = join(net, "pids/sequencer.pid"), pid = Number(readFileSync(pidFile, "utf8")), manifest = readFileSync(join(net, "network.toml"), "utf8");
  const seeds = ["payer", "operator", "prover-0"].map(k => Buffer.from(readFileSync(join(net, "keys", k + ".key"), "utf8").trim(), "hex"));
  servers.push(await faultyL1({ port: base + 91, rpc: url(0), seeds, program: base58(Buffer.from(/^program_id_hex = "([0-9a-f]{64})"/m.exec(manifest)[1], "hex")) }));
  assert.ok(manifest.includes(`l1_rpc_url = "${url(0)}"`));
  writeFileSync(join(net, "network-sequencer.toml"), manifest.replace(`l1_rpc_url = "${url(0)}"`, `l1_rpc_url = "${url(91)}"`));
  writeFileSync(config, readFileSync(config, "utf8").replace(join(net, "network.toml"), join(net, "network-sequencer.toml")), { mode: 0o600 });
  assert.ok(readFileSync(config, "utf8").includes("network-sequencer.toml"));
  const args = execFileSync("ps", ["-ww", "-o", "args", "-p", String(pid)], { encoding: "utf8" });
  assert.ok(args.includes(config), "unexpected sequencer process");
  process.kill(pid, "SIGTERM");
  while (!ended(pid)) await new Promise(done => setTimeout(done, 100));
  const log = openSync(join(net, "logs/sequencer.log"), "a"), child = spawn(bin, ["node", "--config", config], { stdio: ["ignore", log, log] });
  writeFileSync(pidFile, String(child.pid));      // `localnet down` stops it with the others.
}
try {
  localnet("up", "--program", program, "--slot-orders",
    "--slot-len", "1", "--provers", options.includes("--two-provers") ? "2" : "1", "--base-port", String(base), ...(options.includes("--markets") ? ["--demo-cohort"] : []), "--credentials");
  if (options.includes("--faulty-l1")) await throughProxy();
  // The credentials issuer pays a separate, once-a-day claim when present. The payment
  // and private-note journeys start with the public demo grant of 0.02 SOL.
  const faucetKey = existsSync(join(net, "keys/credential-faucet.key")) ? join(net, "keys/credential-faucet.key") : join(net, "keys/faucet.key");
  service("faucet", ["faucet", "--network", join(net, "network.toml"), "--key-file", faucetKey,
    "--ledger", join(dir, "public-payments"), "--bind-addr", "127.0.0.1:" + (base + 87), "--here", "20000000", "--above", "0", "--daily", "100",
    ...(options.includes("--bounty") ? ["--purse-key", join(net, "keys/user-faucet-purse.key")] : [])]);
  const config = join(dir, "front.toml");
  // One browser holds the connections of several visitors, more than the front lets one address have (32, `front::CONNECTIONS`), and
  // it closes the next unanswered. So it takes this machine for a proxy of its own; it lets that run only where Linux confines it.
  writeFileSync(config, `bind_addr = "127.0.0.1:${base + 90}"
web_root = ${JSON.stringify(resolve("dist"))}
node = "${url(2)}"
others = ["${url(1)}"]
faucet = "${url(87)}"
explorer = "${url(8)}"
sequencer = "${url(1)}"
${process.platform === "linux" ? 'behind = ["127.0.0.1"]\n' : ""}limits = { looks = 3000, actions = 200, all_actions = 300, faucet = 80, sockets = 60, keys = 40, all_keys = 80, queries = 600, all_queries = 900, solana = 400 }
`);
  service("front", ["front", "--config", config]);
  const site = "http://localhost:" + (base + 90), node = site + "/node";
  await readyNode(site, node, 420_000, true);
  const status = await getJson(node + "/status"), network = await getJson(node + "/network");
  assert.equal(status.build, commit);
  assert.equal(BigInt((await getJson(node + "/faucet")).lamports), 20_000_000n);
  assert.equal((await getJson(node + "/manifest")).execution.mode, "l1-zk-proof");
  console.log("Browser network", JSON.stringify({ commit, site, base, vault: network.vault, settledBy: network.settledBy, l1: status.l1_seq }));
  if (options.includes("--bounty")) execFileSync(bin, ["seed-demo", "--bounty-only", "--dir", net, "--payer-key", join(net, "keys/payer.key")], { stdio: "inherit", timeout: 900_000 });
  if (!options.includes("--no-maker")) service("maker", ["seed-demo", "--dir", net, "--payer-key", join(net, "keys/payer.key"), "--keep"]);
  service("onion", ["onion-gateway", "--network", join(net, "network.toml"), "--bind-addr", "127.0.0.1:" + (base + 89)]);
  const cmd = spawn(command[0], command.slice(1), { stdio: "inherit",
    env: { ...process.env, DEMO_SITE: site, DEMO_NODE: node, ONION_URL: url(89), DEMO_BASE: String(base), DEMO_NET_DIR: net, ...(options.includes("--faulty-l1") && { DEMO_L1_FAULT: url(91) + "/fault" }) } });
  const [code] = await once(cmd, "exit");
  process.exitCode = code ?? 1;
} catch (e) {
  // Said here: what the end below has to say of a network that never was would take its place.
  console.error(e);
  process.exitCode = 1;
} finally {
  const stopped = await Promise.allSettled(children.map(async child => {
    if (child.exitCode !== null || child.signalCode !== null) return;
    const args = execFileSync("ps", ["-ww", "-o", "pid,etime,args", "-p", String(child.pid)], { encoding: "utf8" });
    assert.ok(args.includes(dir), "unexpected service process");
    const ended = once(child, "exit");
    child.kill("SIGTERM");
    await ended;
  }));
  if (existsSync(net)) localnet("down");
  for (const s of servers) { s.close(); s.closeAllConnections(); }
  for (const result of stopped) if (result.status === "rejected") throw result.reason;
  rmSync(dir, { recursive: true, force: true });
}
