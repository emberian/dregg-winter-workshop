// Local Anvil only. Export counts, never the node dump or browser inputs.
import { gunzipSync } from "node:zlib";
import assert from "node:assert/strict";

export async function capture(rpc, vault, verifier) {
  const read = async () => {
    const raw = await rpc("anvil_dumpState");
    const {accounts} = JSON.parse(gunzipSync(Buffer.from(raw.slice(2), "hex")));
    return [vault, verifier].map(address => {
      const storage = accounts[address.toLowerCase()].storage;
      return new Map(Object.entries(storage).filter(([,v]) => BigInt(v) !== 0n));
    });
  };
  const verifierAddress = verifier.toLowerCase();
  let before = await read();
  assert(before[0].size > 0);
  const rows = [];
  return {rows, async record(phase, receipt, data) {
    const after = await read();
    const [vault, verifier] = after.map((slots,i) => {
      const prev = before[i];
      let added = 0, changed = 0, cleared = 0;
      for (const [k,v] of slots) {
        if (!prev.has(k)) added++;
        else if (prev.get(k) !== v) changed++;
      }
      for (const k of prev.keys()) if (!slots.has(k)) cleared++;
      return {added,changed,cleared};
    });
    // DreggFiVaultHelpers.vSlotFrontierBase, 16 rows of three plus the full-tree root.
    const frontier = [...after[0].keys()].filter(k =>
      !before[0].has(k) && BigInt(k) >= 30n && BigInt(k) <= 78n).length;
    assert.equal(vault.added - frontier, phase === "Publish root" ? 1 :
      (receipt.to.toLowerCase() === verifierAddress && verifier.cleared && !verifier.added ? 2 : 0));
    rows.push({phase,frontier,gas:Number(BigInt(receipt.gasUsed)),bytes:(data.length-2)/2,vault,verifier});
    before = after;
  }};
}
