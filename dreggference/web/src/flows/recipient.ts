import { keccak_256 } from "@noble/hashes/sha3.js";
import { base64ToBytes, bytesToBase64, bytesToHex, concatBytes, hexToBytes, textBytes } from "../encoding";
import { decodeSolanaOrder, recoverSolanaOpening } from "../solana-opening";
import { VaultWasm } from "../vault";
import { inlineVault } from "../vault-urls";
import osaka from "./osaka.json";

// Pin the SDK's public solana-fill.bin order and recipient separately from
// the submitted path. The root is RootCommitted(6, ...) in the wire suite's
// five-fill.bin. scripts/recipient-check.mjs checks these against both files.
const orderHash = "206ac313971ff27f0cf6ac6d30f9ce50904311a62936e1db6fdea3eebc196516";
const recipient = "d6f4f64b7c0932421eec932847004a302a30c4c1816c63984a0531ab03e504b0";
const rootPin = "16a5e35fe463f72b3966b7b09e89a152a9ba5933f1210e2deaf2e04e77810181";
const index = 5;

// Snapshot::destination_opening, using only public data. The last RLP
// field of this DRGFEV04 capture is the 64-byte left frontier for leaf 5.
// All subtrees to its right were empty when the sixth leaf was published.
function opening(amount: bigint, frontier: Uint8Array) {
  const packet = new Uint8Array(52 + 16 * 96);
  packet.set(hexToBytes(rootPin, 32));
  const view = new DataView(packet.buffer);
  view.setBigUint64(32, amount >> 64n);
  view.setBigUint64(40, amount);
  view.setUint32(48, index);
  let used = 0;
  let empty: Uint8Array = new Uint8Array(32);
  for (let level = 0; level < 16; level++) {
    const left = ((index >>> (2 * level)) & 3) * 32;
    const row = 52 + 96 * level;
    packet.set(frontier.subarray(used, used + left), row);
    used += left;
    for (let offset = left; offset < 96; offset += 32) packet.set(empty, row + offset);
    empty = keccak_256(concatBytes(textBytes("DRGQN5K"), empty, empty, empty, empty));
  }
  if (used !== frontier.length) throw Error("Incomplete deposit path.");
  return packet;
}

// This is a fixture of public Merkle siblings and index. It contains no
// note opening, signer key, wallet data or material from the user's tab.
export function publicDeposit(raw: Uint8Array, witness: Uint8Array) {
  if (bytesToHex(keccak_256(raw)) !== orderHash || witness.length !== 4356)
    throw Error("The archive differs from the test order.");
  const { order, terms } = decodeSolanaOrder(raw);
  const minimum = BigInt("0x" + bytesToHex(terms.subarray(176, 192)));
  const frontier = witness.slice(-64);
  const packet = opening(100n, frontier);
  async function verify(amount = 100n) {
    const singleThreadUrl = window.DREGG_FILES
      ? new URL("data:application/wasm;base64," + window.DREGG_FILES["dreggfi_vault.wasm"])
      : new URL(inlineVault, document.baseURI);
    const vault = await VaultWasm.load({ threads: 1, singleThreadUrl });
    try {
      const path = amount === 100n ? packet : opening(amount, frontier);
      const recovered = await recoverSolanaOpening(vault, order, terms, hexToBytes(recipient, 32), path);
      if (bytesToHex(recovered.root) !== rootPin || recovered.asset.some(Boolean))
        throw Error("Unexpected vault root or asset.");
      return {
        commitment: bytesToHex(await vault.evmCommitment(recovered.asset, recovered.input.note)),
        amountWei: recovered.input.note.amount, index: recovered.input.index, root: rootPin,
      };
    } finally {
      vault.dispose();
    }
  }
  return { recipient, rootPin, index, minimum, packet, verify };
}

export function mountRecipient(root: HTMLElement): void {
  root.innerHTML = `<h3>ETH deposit recovery</h3>
    <p>Separate Osaka order · Minimum <b></b> wei. The recovered commitment must match the published vault root.</p>
    <label>Delivered · wei<input type="text" inputmode="numeric" autocomplete="off" maxlength="39" value="100"></label>
    <button type="button">Check deposit</button>
    <button type="button" class="plain">Reset</button>
    <output aria-live="polite"></output>
    <small>This separate Osaka test assumes the recorded recipient and published vault root. Membership alone cannot show ownership, finality or whether the deposit is still unspent.</small>
    <details><summary>Inspect the order and opening</summary>
      <p>Order hash · Keccak-256</p><code>${orderHash}</code>
      <p>Recipient</p><code>${recipient}</code>
      <p>Vault root after six deposits</p><code>${rootPin}</code>
      <p>Recovered commitment</p><code></code>
      <a download="osaka-order.bin">Download the 596-byte order ↓</a>
      <a download="osaka-opening.bin">Download the original 1,588-byte opening ↓</a>
    </details>`;
  const out = root.querySelector("output")!;
  const input = root.querySelector("input")!;
  const commitment = root.querySelectorAll("code")[3]!;
  const [check, reset] = root.querySelectorAll("button");
  const controls = root.querySelectorAll<HTMLInputElement | HTMLButtonElement>("input,button");
  const report = (message: string, status = "") => {
    out.textContent = message;
    out.dataset.status = status;
  };
  const raw = base64ToBytes(osaka[1]!);
  let deposit: ReturnType<typeof publicDeposit>;
  try {
    deposit = publicDeposit(raw, base64ToBytes(osaka[3]!));
  } catch {
    controls.forEach((c) => (c.disabled = true));
    report("Check unavailable · The archive differs from the test order.", "error");
    return;
  }
  const { minimum, packet, verify } = deposit;
  root.querySelector("b")!.textContent = String(minimum);
  root.querySelectorAll("a").forEach((a, i) => {
    a.href = "data:application/octet-stream;base64," + bytesToBase64(i ? packet : raw);
  });
  function edit() {
    commitment.textContent = "Check the deposit first.";
    if (!/^[0-9]{1,39}$/.test(input.value) || BigInt(input.value) >= 1n << 128n)
      return report("Enter a whole number of wei that fits in 128 bits.", "error");
    const amount = BigInt(input.value);
    if (amount < minimum)
      return report("Rejected · Below the order minimum of " + minimum + " wei.", "refused");
    report("Ready to rebuild the deposit from the original order and 64 bytes of neighboring hashes.");
    return amount;
  }
  async function run() {
    const amount = edit();
    if (amount === undefined) return;
    controls.forEach((c) => (c.disabled = true));
    report("Rebuilding the recipient’s deposit and checking 16 tree levels…");
    try {
      const recovered = await verify(amount);
      commitment.textContent = recovered.commitment;
      report(
        `Verified · ${recovered.amountWei} wei at leaf #${recovered.index}. The recipient and all 16 levels match the pinned vault root.`,
        "ok",
      );
    } catch (error) {
      const reason = error instanceof Error ? error.message : "Could not open the deposit.";
      if (reason === "Note does not open under the recovered root.") {
        commitment.textContent = "No matching opening.";
        report("The deposit for " + amount + " wei leads to a different vault root.", "refused");
      } else report("Check unavailable · " + reason, "error");
    } finally {
      controls.forEach((c) => (c.disabled = false));
    }
  }
  input.oninput = edit;
  check!.onclick = run;
  reset!.onclick = () => {
    input.value = "100";
    edit();
  };
  edit();
}
