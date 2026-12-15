import { bytesToHex, hexToBytes } from "./encoding";
import { EvmRootMismatch, readEvmSnapshot, type Provider } from "./evm-snapshot";
import snapshot from "./evm-recovery.json";

type Read = Parameters<Provider["request"]>[0] & {result: unknown};
const reads: Read[] = snapshot.reads;

// Use the wallet's normal snapshot reader. Answer only recorded requests,
// including both block checks. The invoice never appears in a query.
function replay(changeLeaf: boolean): Provider {
  const pending = reads.slice();
  return {
    async request({method, params}) {
      const index = pending.findIndex(r => r.method === method &&
        JSON.stringify(r.params) === JSON.stringify(params));
      if (index < 0) throw new Error("Missing recorded read for " + method);
      const {result} = pending.splice(index, 1)[0]!;
      if (!changeLeaf || method !== "eth_getLogs") return result;
      const logs = structuredClone(result) as {topics: string[]}[];
      const other = logs.find(log => log.topics[2] !== "0x" + snapshot.invoice);
      if (!other) throw new Error("No second commitment in this snapshot.");
      const bytes = hexToBytes(other.topics[2]!, 32);
      bytes[0] = bytes[0]! ^ 1;
      other.topics[2] = "0x" + bytesToHex(bytes);
      return logs;
    },
  };
}

export function mountRecovery() {
  const good = document.querySelector<HTMLButtonElement>("#rebuild")!;
  const changed = document.querySelector<HTMLButtonElement>("#tamper")!;
  const output = document.getElementById("outcome")!;
  const computed = document.getElementById("computed")!;
  const rebuilt = document.getElementById("rebuilt")!;
  const download = document.querySelector<HTMLAnchorElement>("#snapshot")!;
  download.href = URL.createObjectURL(new Blob([JSON.stringify(snapshot, null, 2)], {type:"application/json"}));
  const root = reads.find(r => r.method === "eth_call" &&
    (r.params[0] as {data: string}).data === "0xfdab463d")?.result;
  document.getElementById("root")!.textContent = String(root);
  document.getElementById("invoice")!.textContent = "0x" + snapshot.invoice;

  async function check(changeLeaf: boolean) {
    good.disabled = changed.disabled = true;
    computed.hidden = true;
    output.dataset.state = "loading";
    output.textContent = "Rebuilding the published tree…";
    try {
      const { VaultWasm } = await import("./vault");
      const vault = await VaultWasm.load({ threads: 1 });
      try {
        const state = await readEvmSnapshot(replay(changeLeaf), vault, snapshot.address, 0n,
          { invoice: hexToBytes(snapshot.invoice, 32) });
        if (state.state !== "verified" || state.current !== root) throw new Error("No matching published root.");
        rebuilt.textContent = "0x" + bytesToHex(state.root);
        computed.hidden = false;
        output.dataset.state = "verified";
        output.textContent = "Found leaf #" + state.indices[0] + " in " + state.count +
          " commitments. The rebuilt root matches at block " + BigInt(state.block) + ".";
      } finally {
        vault.dispose();
      }
    } catch (error) {
      if (error instanceof EvmRootMismatch) {
        rebuilt.textContent = error.rebuilt;
        computed.hidden = false;
        output.dataset.state = "rejected";
        output.textContent = "Rejected. The invoice still matches a leaf, but the rebuilt root differs from the vault.";
      } else {
        output.dataset.state = "error";
        output.textContent = "Check unavailable. " + (error instanceof Error ? error.message : String(error));
      }
    } finally {
      good.disabled = changed.disabled = false;
    }
  }
  good.onclick = () => check(false);
  changed.onclick = () => check(true);
}
