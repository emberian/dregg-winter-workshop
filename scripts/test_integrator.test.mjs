// SPDX-License-Identifier: AGPL-3.0-or-later
// Run the relay and check desk regressions through the integrator's Node runner.
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

test("the integrator selects the right programs and invalidates stale test results", () => {
    const run = spawnSync("python3", ["-B", "test_integrator.py", "-v"], {
        cwd: new URL(".", import.meta.url),
        encoding: "utf8",
    });
    if (run.error) throw run.error;
    assert.equal(run.status, 0, run.stdout + run.stderr);
    assert.match(run.stderr, /\.\.\. ok$/m, "no Python test passed");
});
