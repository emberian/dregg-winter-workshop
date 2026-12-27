// SPDX-License-Identifier: AGPL-3.0-or-later
// Production page builds must specify VITE_SOLANA2_NODE so a bare `npm run build` cannot ship a dead 127.0.0.1:18902 page.
import assert from "node:assert/strict";
import { resolve } from "node:path";
import { test } from "node:test";
import { resolveConfig } from "vite";

const root = resolve(import.meta.dirname, "..");
const configFile = resolve(root, "vite.config.ts");

async function withNodeEnv(value, fn) {
  const prev = process.env.VITE_SOLANA2_NODE;
  if (value === undefined) delete process.env.VITE_SOLANA2_NODE;
  else process.env.VITE_SOLANA2_NODE = value;
  try {
    return await fn();
  } finally {
    if (prev === undefined) delete process.env.VITE_SOLANA2_NODE;
    else process.env.VITE_SOLANA2_NODE = prev;
  }
}

test("production vite build refuses to run without VITE_SOLANA2_NODE", async () => {
  await withNodeEnv(undefined, async () => {
    await assert.rejects(
      resolveConfig({ root, configFile, logLevel: "silent" }, "build"),
      /VITE_SOLANA2_NODE/,
      "bare build must fail instead of defaulting to http://127.0.0.1:18902",
    );
  });
  await withNodeEnv("   ", async () => {
    await assert.rejects(
      resolveConfig({ root, configFile, logLevel: "silent" }, "build"),
      /VITE_SOLANA2_NODE/,
      "blank VITE_SOLANA2_NODE must also be refused",
    );
  });
});

test("vite build accepts explicit VITE_SOLANA2_NODE, and dev/serve or spend-phases harness still work without it", async () => {
  await withNodeEnv("node", async () => {
    const cfg = await resolveConfig({ root, configFile, logLevel: "silent" }, "build");
    assert.equal(cfg.command, "build");
  });
  await withNodeEnv("http://127.0.0.1:18902", async () => {
    const cfg = await resolveConfig({ root, configFile, logLevel: "silent" }, "build");
    assert.equal(cfg.command, "build");
  });
  await withNodeEnv(undefined, async () => {
    const devCfg = await resolveConfig({ root, configFile, logLevel: "silent" }, "serve");
    assert.equal(devCfg.command, "serve");
    const harnessCfg = await resolveConfig({
      root, configFile, logLevel: "silent",
      build: { rollupOptions: { input: resolve(root, "scripts/spend-phases/index.html") } },
    }, "build");
    assert.equal(harnessCfg.command, "build");
  });
});
