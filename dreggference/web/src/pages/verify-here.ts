// One instrument for checking a recorded Solana proof in this browser:
// "Verify" runs every proof stage of the transaction through the WebAssembly
// build of the on-chain verifier; "Change one byte" flips one bit of one
// stage's proof first and runs the same check. Each run is a turn in a log.
// The Desk and the Proofs gallery both use it.
import { busy, h, key, short, type turnLog } from "../bench";
import type { EvidenceBundle, ProofEvidence } from "../evidence";
import type { ProofRecord } from "./proof-records";
import { captured } from "../site";

export type Capture = NonNullable<ProofRecord["verify"]>;

type Log = ReturnType<typeof turnLog>;
export type Verdict = { ok: boolean; ms: number; bytes: number; changed?: { stage: string; at: number } };

const stageName: Record<ProofEvidence["kind"], string> = {
  transfer: "JoinSplit", funding: "Funding", fill: "CoReceipt fill", payword: "PayWord close",
};

let evidence: Promise<typeof import("../evidence")> | undefined;
const bundles = new Map<Capture, Promise<EvidenceBundle>>();
const recordedName: Record<Capture, string> = { transfer: "private send", swap: "swap", payword: "PayWord close", inference: "inference purchase" };
function bundle(capture: Capture) {
  let found = bundles.get(capture);
  if (!found) {
    found = (evidence ??= import("../evidence")).then(m => {
      const sig = captured(capture)?.signature;
      if (!sig) throw new Unrecorded(capture);
      return m.loadEvidence(sig);
    });
    found.catch(() => bundles.delete(capture));
    bundles.set(capture, found);
  }
  return found;
}

class Unrecorded extends Error {
  constructor(capture: Capture) { super("No " + recordedName[capture] + " was recorded on this deployment."); }
}

export type VerifyOptions = {
  log: Log;
  signal: AbortSignal;
  /** Prefix for the log title when several artifacts share one log. */
  name?: string;
  onVerdict?: (verdict: Verdict) => void;
};

export function verifyHere(capture: Capture, { log, signal, name, onVerdict }: VerifyOptions) {
  const verify = key("Verify in this browser", "primary");
  const flip = key("Change one byte and verify");
  const title = (text: string) => name ? name + " · " + text : text;

  async function run(changed: boolean) {
    try {
      const { verifyProof } = await (evidence ??= import("../evidence"));
      const { proofs } = await bundle(capture);
      const target = changed ? Math.floor(Math.random() * proofs.length) : -1;
      let at = -1, ms = 0, bytes = 0, refused: [ProofEvidence, number] | undefined;
      const rows: string[] = [];
      for (const [i, stage] of proofs.entries()) {
        const proof = stage.proof!.slice();
        if (i === target) {
          at = 4096 + Math.floor(Math.random() * (proof.length - 8192));
          proof[at] = proof[at]! ^ 1;
        }
        const started = performance.now();
        const code = await verifyProof({ ...stage, proof }, signal);
        const took = performance.now() - started;
        ms += took;
        bytes += proof.length;
        rows.push(stageName[stage.kind] + " " + proof.length.toLocaleString() + " B · " + Math.round(took) + " ms");
        if (code !== 0) { refused = [stage, code]; break; }
      }
      const total = Math.round(ms);
      if (!refused) {
        const last = proofs.at(-1)!;
        log.add({ kind: "ok", title: title("Accepted"), tag: total + " ms",
          detail: [rows.join(" · "), " · statement root ", h("code", {}, short(last.receipt.slice(80, 144), 10, 8))] });
        onVerdict?.({ ok: true, ms: total, bytes });
        return;
      }
      const [stage, code] = refused;
      const where = stageName[stage.kind];
      if (code < 0) {
        log.add({ kind: "refused", title: title("verifier input error " + code), tag: total + " ms",
          detail: ["The ", where, " proof could not be read by the verifier."] });
      } else {
        log.add({ kind: "refused", title: title(changed ? `byte ${at.toLocaleString()} of the ${where} proof differs` : where + " proof, code " + code),
          tag: total + " ms", detail: ["Same verifier, statement and key; the proof no longer satisfies them (code ", String(code), ")."] });
      }
      onVerdict?.({ ok: false, ms: total, bytes, ...(changed && { changed: { stage: where, at } }) });
    } catch (error) {
      if (signal.aborted) return;
      const reason = error instanceof Error ? error.message : String(error);
      if (error instanceof Unrecorded) {
        log.add({ kind: "note", title: title("not checked: nothing recorded"),
          detail: [reason, " The verifier did not run. Captures are recorded on each deployment with scripts/rebuild-proof-history.mjs."] });
        return;
      }
      log.add({ kind: "refused", title: title("could not run"), detail: [reason] });
    }
  }
  busy(verify, () => run(false));
  busy(flip, () => run(true));
  return { verify, flip, run };
}
