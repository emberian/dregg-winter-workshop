// SPDX-License-Identifier: AGPL-3.0-or-later
/** A wallet may ask for the next batch again. Record the responses in arrival
 * order, before waiting for any of their bodies. A write cannot clear a read. */
export function nextReads() {
  const waiting = new Set(), reported = new Map();
  return {
    waiting,
    response(r) {
      const url = r.url();
      if (r.request().method() !== "GET" || !new URL(url).pathname.endsWith("/next")) return false;
      if (r.status() === 200) waiting.delete(url);
      if (r.status() !== 503) return false;
      waiting.add(url);
      reported.set(url, (reported.get(url) ?? 0) + 1);
      return true;
    },
    // Chromium logs one line for the same HTTP failure. The response above
    // remains a failure until the exact URL has answered successfully.
    consoleLine(m) {
      const url = m.location().url, n = reported.get(url);
      if (!n || !/^Failed to load resource: .*status of 503\b/.test(m.text())) return false;
      reported.set(url, n - 1);
      return true;
    },
  };
}
