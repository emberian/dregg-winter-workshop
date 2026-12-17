// One instrument for checking a captured Solana Devnet proof in this browser:
// "Verify" runs every proof stage of the transaction through the WebAssembly
// build of the on-chain verifier; "Change one byte" flips one bit of one
// stage's proof first and runs the same check. Each run is a turn in a log.
// The Desk and the Proofs gallery both use it.
import { busy, h, key, short, type turnLog } from "../bench";
import type { EvidenceBundle, ProofEvidence } from "../evidence";
import type { ProofRecord } from "./proof-records";

export type Capture = NonNullable<ProofRecord["verify"]>;

type Log = ReturnType<typeof turnLog>;
export type Verdict = { ok: boolean; ms: number; bytes: number; changed?: { stage: string; at: number } };

const stageName: Record<ProofEvidence["kind"], string> = {
  transfer: "JoinSplit", funding: "Funding", fill: "CoReceipt fill", payword: "PayWord close",
};

let evidence: Promise<typeof import("../evidence")> | undefined;
const bundles = new Map<Capture, Promise<EvidenceBundle>>();
async function signature(capture: Capture) {
  const [{ TRANSFER, SAMPLE }, { FUNDED_SWAP }, { PAYWORD }] = await Promise.all([
    import("../coreceipt"), import("../proof-history"), import("../payword-statement")]);
  return { transfer: TRANSFER, fill: SAMPLE, "funded-swap": FUNDED_SWAP, payword: PAYWORD }[capture];
}
function bundle(capture: Capture) {
  let found = bundles.get(capture);
  if (!found) {
    found = Promise.all([evidence ??= import("../evidence"), signature(capture)]).then(([m, sig]) => m.loadEvidence(sig));
    found.catch(() => bundles.delete(capture));
    bundles.set(capture, found);
  }
  return found;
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
      // The capture's pool account is read with the layout this build was made for.
      if (reason === "Unexpected Pool5 deployment") {
        log.add({ kind: "note", title: title("not checked: the capture is of an earlier deployment"),
          detail: ["This build reads the pool account of the deployment it was made for, and the bundled capture was recorded on the one before it. The verifier did not run. The captures are recorded again with each deployment."] });
        return;
      }
      log.add({ kind: "refused", title: title("could not run"), detail: [reason] });
    }
  }
  busy(verify, () => run(false));
  busy(flip, () => run(true));
  return { verify, flip, run };
}
