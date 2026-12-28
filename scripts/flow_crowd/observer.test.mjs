// SPDX-License-Identifier: AGPL-3.0-or-later
import assert from "node:assert/strict";
import { spawnSync } from "node:child_process";
import { test } from "node:test";

test("Flow submission, inclusion, settlement and independent wallet outcomes", () => {
  const result = spawnSync("python3", ["-B", "test_observer.py", "-v"], {
    cwd: new URL(".", import.meta.url), encoding: "utf8",
  });
  if (result.error) throw result.error;
  assert.equal(result.status, 0, result.stderr);
  assert.match(result.stderr, /Ran [1-9]\d* tests? /);
});
