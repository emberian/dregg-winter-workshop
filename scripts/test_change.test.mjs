// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

test("change selects and lands only the checked files", () => {
    const result = spawnSync("python3", ["-B", "-m", "unittest", "-v", "test_change", "test_landing", "test_rust_look"], {
        cwd: new URL(".", import.meta.url), encoding: "utf8"
    });
    if (result.error) throw result.error;
    assert.equal(result.status, 0, result.stdout + result.stderr);
    assert.match(result.stderr, /\.\.\. ok$/m);
});
