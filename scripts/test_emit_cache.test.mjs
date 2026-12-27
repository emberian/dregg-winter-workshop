// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

test("generated files follow lane edits and reject corrupt entries", () => {
    const run = spawnSync("python3", ["-B", "test_emit_cache.py", "-v"], {
        cwd: new URL(".", import.meta.url),
        encoding: "utf8",
    });
    if (run.error) throw run.error;
    assert.equal(run.status, 0, run.stdout + run.stderr);
    assert.match(run.stderr, /Ran [1-9]/);
});
