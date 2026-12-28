// SPDX-License-Identifier: AGPL-3.0-or-later
// Test observer only. A restricted wallet never sends a lookup selector.
import assert from "node:assert/strict";
import { swapResult } from "../wallet-ext/src/node.ts";
import { createHash } from "node:crypto";
import { setTimeout as delay } from "node:timers/promises";

export function swapId(vault, path, bytes) {
  assert.match(vault, /^[0-9a-f]{64}$/i);
  assert.ok(path === "/swap" || path === "/swap/keeper");
  return createHash("sha256").update("SSQSWAP1").update(Buffer.from(vault, "hex"))
    .update(path).update(Buffer.of(0)).update(bytes).digest("hex");
}

// The observer has the same captured POST bytes even after the socket
// closes. Never send the packet again or follow a redirect to a new host.
export async function swapAnswer(response, url, vault, timeout, needFill = false) {
  assert.ok(response, "missing submitted order");
  const request = response.request();
  const route = request.url();
  assert.ok(route === url + "/swap" || route === url + "/swap/keeper", "wrong order node");
  const id = swapId(vault, route.slice(url.length), request.postDataBuffer());
  const end = Date.now() + timeout;
  let status = response.status(), body = await response.json().catch(() => null);
  for (;;) {
    if (status === 200) {
      assert.ok(body?.receipt === id && body.state === "included" && typeof body.seq === "string" &&
        /^(0|[1-9][0-9]{0,19})$/.test(body.seq) && BigInt(body.seq) < (1n << 64n) &&
        swapResult(body.ok) && !("error" in body) && !("pending" in body), "expected the exact order's batch");
      if (!needFill || body.ok.waits !== true) return body;
    } else if (status === 202) {
      assert.ok(body?.pending?.receipt === id && ["received","unknown"].includes(body.pending.state) &&
        !("ok" in body) && !("error" in body), "invalid pending swap response");
    } else if (status >= 400 && status < 500 && status !== 429) {
      assert.fail("Order refused with HTTP " + status);
    }
    if (Date.now() >= end) throw new Error("No exact batch result for the submitted order");
    await delay(750);
    const r = await fetch(url + "/swap/status", {
      method: "POST", headers: { "Content-Type": "application/json" },
      body: JSON.stringify({ receipt: id }), cache: "no-store", redirect: "error",
      signal: AbortSignal.timeout(5000),
    }).catch(() => null);
    status = r?.status ?? 0;
    body = r && await r.json().catch(() => null);
  }
}
