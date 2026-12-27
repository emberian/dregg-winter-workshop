// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

const options = { cwd: new URL(".", import.meta.url), encoding: "utf8" };
function run(...tests) {
    const p = spawnSync("python3", ["-B", "test_lockcheck.py", "-v", ...tests], options);
    if (p.error) throw p.error;
    assert.equal(p.status, 0, p.stdout + p.stderr);
    assert.match(p.stderr, /\.\.\. ok$/m);
}

test("Cargo requirements and local dependency edges", () => {
    run("Locks.test_requirements", "Locks.test_inherited_alias_and_optional_path");
});

test("historical Cargo lock failures and repairs", t => {
    // The integrator exports sources without .git. Never fetch history for a gate.
    for (const rev of ["1f406d016", "8d3fa2d2c2^", "ff719a77ec^", "b219e8b045"]) {
        if (spawnSync("git", ["rev-parse", "--verify", "--quiet", rev + "^{commit}"], options).status)
            return t.skip("local Git history lacks " + rev);
    }
    run("Locks.test_history");
});
