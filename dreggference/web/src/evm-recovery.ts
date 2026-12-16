import { bytesToHex, hexToBytes } from "./encoding";
import { EvmInvoiceMissing, EvmRootMismatch, readEvmSnapshot, type Provider } from "./evm-snapshot";
import snapshot from "./evm-recovery.json";

type Read = Parameters<Provider["request"]>[0] & {result: unknown};
const reads: Read[] = snapshot.reads;

// Use the wallet's normal snapshot reader. Answer only recorded requests,
// including both block checks. The invoice never appears in a query.
function replay(changeLeaf: boolean, invoice: string): Provider {
  const pending = reads.slice();
  return {
    async request({method, params}) {
      const index = pending.findIndex(r => r.method === method &&
        JSON.stringify(r.params) === JSON.stringify(params));
      if (index < 0) throw new Error("Missing recorded read for " + method);
      const {result} = pending.splice(index, 1)[0]!;
      if (!changeLeaf || method !== "eth_getLogs") return result;
      const logs = structuredClone(result) as {topics: string[]}[];
      const other = logs.find(log => log.topics[2] !== "0x" + invoice);
      if (!other) throw new Error("No second commitment in this snapshot.");
      const bytes = hexToBytes(other.topics[2]!, 32);
      bytes[0] = bytes[0]! ^ 1;
      other.topics[2] = "0x" + bytesToHex(bytes);
      return logs;
    },
  };
}

export function mountRecovery(view: HTMLElement) {
  const el = <T extends HTMLElement = HTMLElement>(id: string) => view.querySelector<T>("#evm-" + id)!;
  const good = el<HTMLButtonElement>("rebuild");
  const changed = el<HTMLButtonElement>("tamper");
  const reset = el<HTMLButtonElement>("reset");
  const invoice = el<HTMLInputElement>("invoice");
  const output = el("outcome");
  const computed = el("computed");
  const rebuilt = el("rebuilt");
  const download = el<HTMLAnchorElement>("snapshot");
  download.href = URL.createObjectURL(new Blob([JSON.stringify(snapshot, null, 2)], {type:"application/json"}));
  const root = reads.find(r => r.method === "eth_call" &&
    (r.params[0] as {data: string}).data === "0xfdab463d")?.result;
  const block = reads.find(r => r.method === "eth_blockNumber")!.result;
  el("block").textContent = "Local replay · Block " + BigInt(String(block));
  el("root").textContent = String(root);
  function clear() {
    computed.hidden = true;
    rebuilt.textContent = "";
    output.textContent = "";
    delete output.dataset.state;
    invoice.removeAttribute("aria-invalid");
  }
  function restore() {
    invoice.value = "0x" + snapshot.invoice;
    clear();
  }
  reset.onclick = restore;
  invoice.oninput = clear;
  restore();

  async function check(changeLeaf: boolean) {
    clear();
    const commitment = invoice.value.trim().toLowerCase().replace(/^0x/, "");
    if (!/^[0-9a-f]{64}$/.test(commitment)) {
      invoice.setAttribute("aria-invalid", "true");
      output.dataset.state = "error";
      output.textContent = "Enter a 32-byte commitment as 64 hex digits.";
      return;
    }
    good.disabled = changed.disabled = reset.disabled = invoice.readOnly = true;
    output.dataset.state = "loading";
    output.textContent = "Rebuilding the published tree…";
    try {
      const { VaultWasm } = await import("./vault");
      const vault = await VaultWasm.load({ threads: 1 });
      try {
        const state = await readEvmSnapshot(replay(changeLeaf, commitment), vault, snapshot.address, 0n,
          { invoice: hexToBytes(commitment, 32) });
        if (state.state !== "verified" || state.current !== root) throw new Error("No matching published root.");
        rebuilt.textContent = "0x" + bytesToHex(state.root);
        computed.hidden = false;
        output.dataset.state = "verified";
        output.textContent = "Root matches · Leaf #" + state.indices[0] + " in " + state.count + " commitments.";
      } finally {
        vault.dispose();
      }
    } catch (error) {
      if (error instanceof EvmRootMismatch) {
        rebuilt.textContent = error.rebuilt;
        computed.hidden = false;
        output.dataset.state = "rejected";
        output.textContent = "Root mismatch. The modified tree fails verification.";
      } else if (error instanceof EvmInvoiceMissing) {
        output.dataset.state = "missing";
        output.textContent = "Root matches. This commitment is absent from the snapshot.";
      } else {
        output.dataset.state = "error";
        output.textContent = "Check unavailable. " + (error instanceof Error ? error.message : String(error));
      }
    } finally {
      good.disabled = changed.disabled = reset.disabled = invoice.readOnly = false;
    }
  }
  good.onclick = () => check(false);
  invoice.onkeydown = e => { if (e.key === "Enter" && !good.disabled) void check(false); };
  changed.onclick = () => check(true);
}
