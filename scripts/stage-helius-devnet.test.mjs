// SPDX-License-Identifier: AGPL-3.0-or-later
// `network` of the staging script, with a program that only writes down how it is called.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { existsSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

const script = fileURLToPath(new URL("stage-helius-devnet.sh", import.meta.url));

/** What the script says, and what it asked of a program whose build has no `vulkan`. */
function network(...options) {
    const dir = mkdtempSync(join(tmpdir(), "stage-"));
    try {
        const at = (...names) => join(dir, ...names);
        for (const d of [["l1", "rooms"], ["l1", "verifier"], ["deploy"]]) mkdirSync(at(...d), { recursive: true });
        writeFileSync(at("l1", "solana_squared_root.semstate"), "a root");
        writeFileSync(at("any.so"), "a program");
        writeFileSync(at("program"), `#!/bin/sh
echo "$1" >> ${at("asked")}
[ "$1" = keygen ] && { echo "keys are made"; exit 7; }
echo "error: a device needs a build with the vulkan feature" >&2
exit 1
`, { mode: 0o755 });
        const ran = spawnSync("bash", [script, "--execute-stage", "--vault", "checks", "--rev", "trial1", "--deploy-dir", at("deploy"), "--bin", at("program"),
            "--base-port", "28800", ...options, "network"], {
            encoding: "utf8",
            env: { PATH: process.env.PATH, HOME: dir, SSQ_L1_DIR: at("l1", "rooms"), SSQ_CHECKS_SO: at("any.so"), DSIG_SOLANA_SBF_SO: at("any.so"), SOLANA_SQUARED_TRAMPOLINE_SO: at("any.so"),
                SSQ_STAGE_BIND_ADDR: "127.0.0.1:28947", SSQ_STAGE_FAUCET_ADDR: "127.0.0.1:28990", SSQ_STAGE_EXPLORER_ADDR: "127.0.0.1:28992", SSQ_STAGE_ONION_GW_ADDR: "127.0.0.1:28995" }
        });
        if (ran.error) throw ran.error;
        return { status: ran.status, said: ran.stdout + ran.stderr, asked: existsSync(at("asked")) ? readFileSync(at("asked"), "utf8").trim().split("\n") : [] };
    } finally {
        rmSync(dir, { recursive: true });
    }
}

test("no keys are made for provers that cannot use a graphics card", () => {
    const { status, said, asked } = network();
    assert.notEqual(status, 0);
    assert.deepEqual(asked, ["prove-bench"], said);
    assert.match(said, /--no-gpu/);
});

test("without a graphics card none is asked for", () => {
    const { said, asked } = network("--no-gpu");
    assert.deepEqual(asked, ["keygen"], said);
});
