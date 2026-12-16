import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex } from "../encoding";
import tabUrl from "../../../../panzk/crates/panzk-zkvm/artifacts/tab_step.wprog?url";

// Same program and SHA-256 pin as TabStepCircuit::pinned in bushel_host.rs.
// The input context is supplied here. Authentication happens outside this circuit.
const tabDigest = "36edd308bf5525979638f3591c3d7fa15fecb33377df2d81d88018494921ce8e";
let program: Promise<DataView> | undefined;

async function loadProgram(): Promise<DataView> {
  const response = await fetch(tabUrl);
  if (!response.ok) throw new Error("Missing tab program");
  const bytes = await response.arrayBuffer();
  if (bytesToHex(sha256(new Uint8Array(bytes))) !== tabDigest) throw new Error("Unexpected tab program");
  return new DataView(bytes);
}

// Lean WPRG v1, dsig-slab/src/word_ops.rs. This pinned program has only
// AND rows, with three XOR expressions per row and four distinct shifts.
function evaluate(code: DataView, args: bigint[], cells: bigint[]): BigUint64Array {
  const u32 = (offset: number) => code.getUint32(offset, true);
  const words = new BigUint64Array(u32(8));
  const inputs = u32(12),
    out = u32(16),
    rows = u32(24);
  const offsets = 36 + rows * 3 * 8;
  const terms = offsets + (rows * 3 + 1) * 4;
  words.set(args);
  words.set(cells, 22);
  words.set([4n, 1n], 34); // TAB_FUEL and ok

  function expression(i: number): bigint {
    let value = code.getBigUint64(36 + i * 8, true);
    const end = terms + u32(offsets + (i + 1) * 4) * 6;
    for (let p = terms + u32(offsets + i * 4) * 6; p < end; p += 6) {
      const x = words[u32(p)]!;
      switch (code.getUint8(p + 4)) {
        case 0:
          value ^= x;
          break;
        case 1:
          value ^= BigInt.asUintN(64, x << 1n);
          break;
        case 2:
          value ^= x >> 63n;
          break;
        case 3:
          value ^= BigInt.asUintN(64, BigInt.asIntN(64, x) >> 63n);
          break;
        default:
          throw new Error("Unexpected tab instruction");
      }
    }
    return value;
  }

  // Row r defines word inputs+r. Its only feedback is a left shift by one,
  // so each correction fixes at least the lowest outstanding bit. Check
  // the complete equation after solving each row, including carry chains.
  for (let r = 0; r < rows; r++) {
    const i = 3 * r,
      dst = inputs + r;
    for (let pass = 0; ; pass++) {
      const error = (expression(i) & expression(i + 1)) ^ expression(i + 2);
      if (!error) break;
      if (pass === 64) throw new Error("Tab row did not resolve");
      words[dst] = words[dst]! ^ error;
    }
  }
  if (words[out + 34] !== 0n || words[out + 35] !== 1n || words[out + 37] !== 1n) {
    throw new Error("Invalid tab result");
  }
  return words.slice(out + 22, out + 34);
}

const choices = {
  grant: [
    ["payee", "Payee"],
    ["auditor", "Auditor"],
  ],
  quote: [
    ["bound", "Approval for 350"],
    ["missing", "No quote"],
    ["unbound", "No action specified"],
  ],
  restart: [
    ["reuse", "Request 351 with used approval"],
    ["repeat", "Resend the request for 350"],
    ["delegate", "Payee asks to extend to 200"],
    ["owner", "Payer asks to extend to 200"],
  ],
} as const;

export function checkTab(code: DataView, run: string, choice: string, total: number): string {
  const roll = choice === "delegate" || choice === "owner";
  const caller = choice === "auditor" ? 3n : choice === "owner" ? 1n : 2n;
  const actsFor = roll || caller === 3n ? caller : 1n;
  const limit = caller === 2n ? 500n : 0xffffffffffffffffn;
  const settled = run === "restart" ? 350n : 0n;
  const era = run === "grant" ? 50n : run === "restart" ? 1n : 0n;
  // TabOp::args and TabState::cells. Test contexts from mesh_release.rs,
  // bushel_cap_fold.rs and bushel_cap_fold/tests/cold.rs respectively.
  const result = evaluate(
    code,
    [roll ? 1n : 0n, BigInt(total), caller, actsFor, 0n, limit, era],
    [run === "grant" ? 71n : 7n, 1000n, 10n, 100n, settled, 0n, 1n, 2n],
  );
  // The host checks signatures, sequence numbers and approvals before this
  // rule. Keep the tab calculation distinct from those recorded outcomes.
  let rule: string;
  switch (result[10]) {
    case 0n:
      rule = roll
        ? `The tab allows the payer to extend the deadline to ${result[3]}. The total stays at ${result[4]}.`
        : `The total of ${result[4]} fits the 500-unit grant.`;
      break;
    case 1n:
      return roll
        ? "The payee can settle the tab. Only the payer can extend its deadline."
        : "The auditor can read the grant. The tab allows only the named payee to settle.";
    case 2n:
      rule = `The total exceeds the 500-unit limit by ${total - 500}.`;
      break;
    case 5n:
      rule =
        settled === 0n
          ? "The total must be above zero."
          : `The total must exceed the ${settled} already recorded.`;
      break;
    default:
      throw new Error("Unexpected tab decision");
  }
  if (choice === "repeat") return `Bushel refused the original sequence number after restart. ${rule}`;
  if (choice === "reuse") return `Bushel refused 351 because approval 73 was already used. ${rule}`;
  if (choice === "missing") return `The required price quote is missing. ${rule}`;
  if (choice === "unbound") return `The approval fails because it leaves the action unspecified. ${rule}`;
  if (choice === "bound")
    return total === 350
      ? `${rule} The approval matches, and Bushel recorded 350 once in the test.`
      : `The approval covers only 350. ${rule}`;
  return rule;
}

export function tabProgram() {
  return program ??= loadProgram().catch((error) => {
    program = undefined;
    throw error;
  });
}

export function mountPermissionCheck(container: HTMLElement, run: string): void {
  const controls = document.createElement("fieldset");
  const legend = document.createElement("legend");
  legend.textContent = "Tab execution";
  const action = document.createElement("label");
  action.textContent = run === "grant" ? "Signer" : run === "quote" ? "Quote evidence" : "After restart";
  const select = document.createElement("select");
  const options = run === "restart" ? choices.restart : run === "quote" ? choices.quote : choices.grant;
  for (const [id, name] of options) select.add(new Option(name, id));
  action.append(select);
  const label = document.createElement("label");
  label.textContent = "Proposed total";
  const input = document.createElement("input");
  input.type = "number";
  input.min = "0";
  input.max = "1000";
  input.step = "1";
  input.value = run === "quote" ? "351" : "350";
  label.append(input);
  const result = document.createElement("output");
  result.textContent = "Loading the tab rules…";
  const note = document.createElement("small");
  note.textContent =
    "The pinned Bushel tab program runs locally with the selected permissions. Signature checks, proof verification and payout are outside this program.";
  controls.append(legend, action);
  if (run !== "restart") controls.append(label);
  controls.append(result, note);
  container.replaceChildren(controls);

  const failed = () => {
    controls.disabled = true;
    result.textContent = "The tab program could not be checked. No decision is available.";
  };
  void tabProgram().then((code) => {
    const update = () => {
      const choice = select.value;
      const total =
        run !== "restart" ? input.valueAsNumber : choice === "repeat" ? 350 : choice === "reuse" ? 351 : 200;
      if (!Number.isInteger(total) || total < 0 || total > 1000) {
        result.textContent = "Enter a whole number from 0 to 1,000.";
        return;
      }
      try {
        result.textContent = checkTab(code, run, choice, total);
      } catch {
        failed();
      }
    };
    select.addEventListener("change", update);
    input.addEventListener("input", update);
    update();
  }, failed);
}
