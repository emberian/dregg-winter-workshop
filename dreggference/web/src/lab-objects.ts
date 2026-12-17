// Project known public response fields onto the live image. Do not recursively
// import daemon JSON or retain request bodies, credentials, notes or witnesses.
import type { JsonObject } from "./api";
import { base64ToBytes, bytesToHex, concatBytes, hexToBytes, randomBytes } from "./encoding";
import type { Inspectable } from "./image";
import { labLayout } from "./lab-layout";
import { checkAction, checkCiphertext, checkGap, checkPayWord, checkProjection } from "./lab-checks";
import type { BenchProof, BenchReport } from "./prover-bench";

type Fields = Inspectable["fields"];
type PublicObject = Inspectable & { refs: Record<string, string> };
export interface LabGraph {
  root: PublicObject;
  children: PublicObject[];
}

function record(input: unknown): JsonObject {
  return input && typeof input === "object" && !Array.isArray(input) ? input as JsonObject : {};
}

function rows(input: unknown): JsonObject[] {
  return Array.isArray(input) ? input.slice(0, 65).map(record) : [];
}

function fields(data: JsonObject, keys: string): Fields {
  const out: Fields = {};
  for (const k of keys.split(" ")) {
    const value = data[k];
    if (typeof value === "string" && value.length <= 4096 || typeof value === "number" && Number.isFinite(value)
        || typeof value === "boolean") out[k] = value;
  }
  return out;
}

function decode(value: unknown, size?: unknown, base64 = false): Uint8Array {
  if (typeof value !== "string" || !value.length) throw new Error("Missing encoded bytes.");
  const bytes = base64 ? base64ToBytes(value) : hexToBytes(value);
  if (!bytes.length || size !== undefined && bytes.length !== size) throw new Error("Encoded length differs from the report.");
  return bytes;
}

function siblings(path: unknown) {
  if (!Array.isArray(path) || path.length !== 8) throw new Error("Expected eight lab siblings.");
  return concatBytes(...path.map(s => decode(s, 50)));
}

function graph(kind: string, title: string, source: string, props: Fields): LabGraph {
  const id = "lab/" + bytesToHex(randomBytes(16));
  return { root: { id, kind, title, source, fields: props, refs: {} }, children: [] };
}

function add(g: LabGraph, kind: string, title: string, props: Fields, bytes?: Uint8Array) {
  const id = g.root.id + "/" + g.children.length;
  const child: PublicObject = { id, kind, title, source: g.root.source, fields: props, refs: { run: g.root.id },
    ...(bytes ? {bytes} : {}) };
  if (bytes) {
    const parts = labLayout(kind, bytes);
    if (parts.length) child.layout = () => parts;
  }
  g.root.refs[title] = id;
  g.children.push(child);
  return child;
}

// A local decision names the exact object and the limited relation it checked.
function calculation(g: LabGraph, obj: PublicObject, label: string, run: (wire: Uint8Array) => Fields) {
  const message = {
    name: label,
    run(): Inspectable {
      let outcome: Fields;
      try {
        outcome = run(obj.bytes!);
      } catch (error) {
        outcome = { matches: false, reason: error instanceof Error ? error.message : "Unreadable evidence." };
      }
      return { id: obj.id + "/check", kind: "LocalCheck", title: label, fields: outcome,
        source: "Browser · " + obj.kind, state: outcome.matches ? "accepted" : "rejected",
        refs: { candidate: obj.id, run: g.root.id } };
    },
  };
  obj.actions = [message];
  (g.root.actions ??= []).push(message);
}

function naming(g: LabGraph, data: JsonObject, registration?: PublicObject) {
  const directory = add(g, "DirectoryRoot", "Directory snapshot", fields(data,
    "epoch directory_root_hex gap_root_hex record_root_hex directory_scope_hex registered_count capacity current_slot depth next_free_idx"));
  if (data.proof_b64) {
    const io = add(g, "ZeroRevealStatement", "Public I/O", fields(data,
      "public_io_words name_key_hex owner_auth_root_hex directory_scope_hex lease_era action_digest_hex fee_nullifier_hex"),
      decode(data.public_io_le_b64, Number(data.public_io_words) * 8, true));
    const proof = add(g, "MicroVoleithProof", "Registration proof", fields(data, "proof_backend proof_bytes tx_digest_hex"),
      decode(data.proof_b64, data.proof_bytes, true));
    calculation(g, io, "Match registration inputs", wire => checkAction(wire, io.fields));
    proof.fields.verifier = "Lab daemon";
    proof.refs.statement = io.id;
    proof.refs["finalized directory"] = directory.id;
  }
  if (data.result === "gap_miss" && data.gap_merkle_path_hex) {
    const props = fields(data, "gap_lo_hex gap_hi_hex gap_slot_idx name_key_hex non_existence_verified depth next_free_idx gap_root_hex");
    const gap = add(g, "GapNonExistenceProof", "Gap siblings", props, siblings(data.gap_merkle_path_hex));
    gap.refs.directory = directory.id;
    calculation(g, gap, "Rebuild gap root", wire => checkGap(props, wire));
  }
  if (data.record) {
    const r = record(data.record);
    const resolved = add(g, "ResolvedNameRecord", "Resolved record", fields(r,
      "slot_idx owner_auth_root_hex pk_prf_hex dir_id_hex ek_mlkem1024_sha256_hex owner_cap_commit_hex lease_era record_seq"));
    resolved.refs.directory = directory.id;
    // Connect a lookup to the actual registration in this panel only when
    // the finalized directory, committed key and returned slot agree.
    if (registration && data.result === "hit" && typeof data.directory_root_hex === "string"
        && typeof data.name_key_hex === "string" && Number.isSafeInteger(r.slot_idx)
        && registration.fields.name_key_hex === data.name_key_hex && registration.fields.slot_idx === r.slot_idx
        && registration.fields.directory_root_hex === data.directory_root_hex) {
      resolved.refs.registration = registration.id;
      g.root.refs.registration = registration.id;
    }
    for (const type of ["gap", "record"]) {
      const path = r[type + "_merkle_path_hex"];
      if (path) resolved.refs[type] = add(g, "MerklePath", type + " siblings", { depth: 8, digestBytes: 50 }, siblings(path)).id;
    }
  }
}

function kernel(g: LabGraph, data: JsonObject) {
  const stmt = add(g, "SemVmStatement", "Public statement", {
    ...fields(data, "statement sembook rule book_digest stmt_digest goal_expr_hash base_env_root ext_env_root"),
    ...fields(record(data.public_statement), "entry_region arg0 arg1 fuel_limit fuel_out pre_root_hex ret0 outcome settled_root_hex"),
  });
  let wire: Uint8Array | undefined;
  if (data.cert_b64) {
    const bytes = decode(data.cert_b64, data.cert_bytes, true);
    if (!Number.isSafeInteger(data.proof_offset) || Number(data.proof_offset) <= 0
        || Number(data.proof_offset) + Number(data.proof_bytes) !== bytes.length) throw new Error("Invalid certificate proof bounds.");
    wire = bytes.subarray(Number(data.proof_offset));
    const cert = add(g, "ZoleanCert", "Certificate", fields(data, "cert_bytes proof_offset"), bytes);
    cert.refs.statement = stmt.id;
  } else if (data.proof_b64) wire = decode(data.proof_b64, data.proof_bytes, true);
  if (wire) {
    const proof = add(g, "SemVmZkProof", data.tamper ? "Tampered proof" : "Kernel proof", {
      ...fields(data, "proof_bytes profile accepted refusal_stage plain_verify_accepted"),
      ...fields(record(data.tamper), "offset byte_before byte_after of"),
    }, wire);
    proof.refs.statement = stmt.id;
    if (g.root.refs.Certificate) proof.refs.certificate = g.root.refs.Certificate;
  }
  if (data.proof_bytes === null) g.root.fields.evidence = "Stopped before producing a proof.";
}

function encryption(g: LabGraph, data: JsonObject) {
  const cuckoo = record(data.cuckoo);
  for (const who of ["alice", "bob"]) {
    const registration = record(cuckoo[who]);
    const props = fields(registration, "slot choice_index evictions");
    if (Array.isArray(registration.candidate_slots) && registration.candidate_slots.every(Number.isSafeInteger)) {
      props.choices = registration.candidate_slots.join(", ");
    }
    add(g, "CuckooRegistration", who === "alice" ? "Alice" : "Bob", props);
  }
  if (!data.anchor_hex) return;
  const anchor = decode(data.anchor_hex, 96);
  const pin = add(g, "OnChainBleAnchor", "Anchor", {
    noteCommit: bytesToHex(anchor.subarray(0, 48)), daRoot: bytesToHex(anchor.subarray(48)),
  }, anchor);
  if (!data.proof_b64) return;
  const receipt = decode(data.proof_b64, data.proof_bytes, true);
  const proof = add(g, "DaEscrowReceipt", "Escrow receipt", fields(data, "proof_bytes proof_paths proof_verified"), receipt);
  const ct = add(g, "CuckooBleCiphertext", "Ciphertext", fields(data, "tier directory_root_digest_hex"),
    decode(data.ciphertext_b64, data.ciphertext_bytes, true));
  proof.refs.anchor = pin.id;
  proof.refs.ciphertext = ct.id;
  ct.refs.anchor = pin.id;
  calculation(g, ct, "Match ciphertext to anchor", wire => checkCiphertext(anchor, receipt, wire));
}

function role(g: LabGraph, data: JsonObject) {
  const metrics = new Set(["Eligible endpoints", "Primary", "Alternate", "Encrypted query", "Key upload", "Encrypted answer",
    "Key reads · rejected / accepted", "Worker", "Creator royalty", "Treasury", "Payer refund"]);
  for (const { label, value } of rows(data.metrics)) {
    if (typeof label === "string" && metrics.has(label) && typeof value === "string" && value.length < 512) {
      g.root.fields[label] = value;
    }
  }
  if (data.tab) {
    const tab = record(data.tab);
    const props = fields(tab, "payword_id_hex chain_id_hex pay_root_hex ticks max_ticks unit_price deposit gross worker royalty treasury refund");
    const claim = add(g, "ClaimPqTabTicks", "Claim instruction", props, decode(tab.claim_instruction_hex, 37));
    calculation(g, claim, "Reconcile claim and refund", wire => checkPayWord(props, wire));
  }
  for (const p of rows(data.projections)) {
    const receipt = add(g, "SignedStreamReceipt", p.altered ? "Altered answer" : "Honest answer", {
      ...fields(p, "query_root_hex altered key_reads"), ...(p.altered ? {} : fields(data, "receipt_digest_hex output_digest_hex")),
    }, decode(p.receipt_b64, p.receipt_bytes, true));
    const query = receipt.fields.query_root_hex;
    if (typeof query === "string") calculation(g, receipt, "Check Ed25519 · " + receipt.title, wire => checkProjection(wire, query));
  }
  const offers: PublicObject[] = [];
  for (const [i, ad] of rows(data.adverts).entries()) {
    const offer = add(g, "SignedWorkerAdvert", "Offer " + (i + 1), fields(ad,
      "endpoint_url manifest_root_hex operator_pubkey model_id min_unit_price max_packed_rows announced_slot ed448_pk_hex mldsa44_pk_hex"));
    const range = record(record(ad.hosted_layers).Range);
    Object.assign(offer.fields, fields(range, "first count"));
    offers.push(offer);
    const route = ad.endpoint_url === data.primary ? "Primary" : ad.endpoint_url === data.alternate ? "Alternate" : undefined;
    if (route) g.root.refs[route] = offer.id;
    for (const [scheme, size] of [["ed448", 114], ["mldsa44", 2420]] as const) {
      const signature = add(g, "Signature", scheme + " · offer " + (i + 1), { scheme }, decode(ad[scheme + "_signature_hex"], size));
      offer.refs[scheme] = signature.id;
      signature.refs.offer = offer.id;
    }
  }
  if (offers.length) {
    // This fixture requires the complete two-layer range. The daemon performs
    // signature/bond admission and a weighted draw, separately from this quote.
    g.root.actions = [{
      name: "Compare two-layer prices",
      run() {
        const whole = offers.filter(({ fields: f }) => f.first === 0 && typeof f.count === "number" && f.count >= 2
          && typeof f.min_unit_price === "number" && Number.isSafeInteger(f.min_unit_price) && f.min_unit_price >= 0);
        whole.sort((a, b) => Number(a.fields.min_unit_price) - Number(b.fields.min_unit_price));
        const cheapest = whole[0];
        if (!cheapest) throw new Error("No quoted endpoint covers both layers.");
        return { id: g.root.id + "/quotes", title: "Two-layer offers", kind: "QuoteComparison", source: "Browser · lab offers",
          fields: { covering: whole.length, total: offers.length, lowest: cheapest.fields.min_unit_price!,
            scope: "Advertised prices before unbonding. The actual draw also considers operator bonds." },
          refs: { cheapest: cheapest.id, run: g.root.id, ...Object.fromEntries(whole.map((o, i) => ["quote " + (i + 1), o.id])) } };
      },
    }];
  }
}

function lair(g: LabGraph, data: JsonObject) {
  if (data.action === "umem_turn") {
    const frame = add(g, "BlindFrameSpine", "Blind frame", fields(data,
      "root_before_hex root_after_hex active_prefix frame_statement_digest_hex frame_verified blind_frame_bytes twist_init_root_hex twist_final_root_hex"));
    for (const [i, s] of rows(data.blind_siblings).entries()) {
      frame.refs["sibling " + i] = add(g, "Digest50", "Sibling " + (i + 1), fields(s, "prefix"), decode(s.root_hex, 50)).id;
    }
  } else if (data.action === "ratchet") {
    for (const step of ["before", "proposed", "after"]) {
      const features = data["features_" + step];
      const props = fields(data, step === "after" ? "current_measure" : "measure_" + step);
      if (Array.isArray(features) && features.every(v => typeof v === "string")) props.features = features.join(", ");
      add(g, "ClassVersion", "Class " + step, props, decode(data["vk_" + step + "_hex"], 50));
    }
  } else if (data.action === "reactive_stream") {
    add(g, "ReactiveTrigger", "Trigger", fields(data, "trigger_id trigger_active cursor_seq fire_count bitmap_window bitmap_base_seq"));
  } else if (data.action === "soonvar_pipeline") {
    for (const [i, call] of rows(data.calls).entries()) {
      add(g, "Soonvar", "Call " + (i + 1), fields(call, "soon_id target arg resolved_value state resolved_port_opens"));
    }
  } else if (data.action === "lvar_narrow") {
    const intervals: Fields = {};
    for (const [i, step] of rows(data.steps).entries()) {
      if (Array.isArray(step.write) && step.write.every(Number.isSafeInteger)) intervals["write " + i] = step.write.join(" … ");
    }
    add(g, "LVar", "Interval writes", intervals);
  }
}

const routes: Record<string, [string, string, string]> = {
  "/v1/lab/naming/register": ["Registration", "Directory registration", "mode name_key_hex slot_idx epoch directory_root_hex proof_backend offline_dictionary_resistance"],
  "/v1/lab/naming/pir-query": ["EpochPirLookup", "Directory lookup", "mode name_key_hex result epoch non_existence_verified sk_reads"],
  "/v1/lab/ble/demo": ["CuckooBleRound", "Cuckoo encryption", "tier proof_verified decrypted_ok directory_root_digest_hex"],
  "/v1/lab/zolean/prove": ["SemVmRun", "Reflective kernel", "tactic trap profile rule semvm_activations active_regions outcome refusal_stage"],
  "/v1/lab/market/run": ["DiscoveryRound", "Operator selection", "profile manifest_root_hex primary alternate"],
  "/v1/lab/projection/run": ["EncryptedProjection", "Encrypted projection", "profile receipt_digest_hex output_digest_hex"],
  "/v1/lab/tab/run": ["PayWordSettlement", "Tab settlement", "profile"],
  "/v1/lab/lair/step": ["LairStep", "Lair", "action trial turn_index replay_refused resolved unsatisfiable journal_verifies"],
  "/v1/lab/poa/step": ["KeeperStep", "Operatorless agent", "action wakeup attack proposed_spend seal_slot beacon_slot prompt_tokens thought cortex receipt_digest_hex floor_holds"],
  "/v1/inference/status": ["InferenceStatus", "Inference status", "model_commitment phase ready verified_ticks max_ticks updated_unix_s gguf_sha256"],
};

// Path is the browser-selected operation, never the route echoed by a peer.
export function labGraph(path: string, data: JsonObject, registration?: PublicObject): LabGraph | undefined {
  const route = routes[path];
  if (!route) return;
  const [kind, title, keys] = route;
  const g = graph(kind, title, path.startsWith("/v1/lab/") ? "Daemon lab · test data · " + path : path,
    fields(data, keys + " total_ms accepted proof_bytes verify_ms prove_ms"));
  if (data.accepted === false) g.root.state = "rejected";
  if (typeof data.proof_bytes === "number" && data.proof_bytes > 0 && !data.proof_b64 && !data.cert_b64) {
    g.root.fields.evidence = "The daemon returned a size only. No proof is available for this run.";
  }
  if (path.includes("/naming/")) naming(g, data, registration);
  if (path.includes("/zolean/")) kernel(g, data);
  if (path.includes("/ble/")) encryption(g, data);
  if (path.endsWith("/run")) role(g, data);
  if (path.includes("/lair/")) lair(g, data);
  if (path.includes("/poa/")) {
    if (data.state) {
      const treasury = add(g, "CommonsMindState", "Treasury", fields(record(data.state),
        "vault_free agent_treasury floor_reserve mail_gas_escrow epoch epoch_spent max_epoch_spend episode_seq tree_root_hex extension_root_hex pending_mails slot"));
      const { vault_free, floor_reserve, max_epoch_spend, epoch_spent } = treasury.fields;
      if ([vault_free, floor_reserve, max_epoch_spend, epoch_spent].every(Number.isSafeInteger)) {
        const reserve = Number(vault_free) - Number(floor_reserve);
        const budget = Number(max_epoch_spend) - Number(epoch_spent);
        treasury.actions = g.root.actions = [{
          name: "Calculate spendable balance",
          run: () => ({ id: treasury.id + "/budget", kind: "SpendingLimit", title: "Self-scheduled wakeups",
            source: "Browser · agent snapshot", refs: { treasury: treasury.id },
            fields: { spendable: Math.max(0, Math.min(reserve, budget)), "above reserve": reserve, "epoch remaining": budget,
              scope: "External mail uses its own escrow. The daemon checks each proposed spend against current state." } }),
        }];
      }
    }
    // One DRGRPL01 receipt per generated token: 312 signed bytes, then the ML-DSA-44 signature.
    if (Array.isArray(data.replay_receipts_hex)) {
      const thought = Array.isArray(data.thought) ? data.thought : [];
      data.replay_receipts_hex.forEach((hex, i) =>
        add(g, "SignedReplayReceipt", "Thought token " + i,
          { ...fields(data, "derived_seed_hex prompt_tokens"), step: i, token: Number(thought[i]) }, decode(hex, 2732)));
    }
  }
  return g;
}

export function benchmarkGraph(report: BenchReport, samples: Map<string, BenchProof[]>): LabGraph {
  const g = graph("ProverBenchmark", "Browser prover", "WebAssembly · synthetic notes", {
    workload: report.workload, settled: false, sample: "Final repetition in each mode",
  });
  for (const run of report.runs) {
    const mode = run.mode.toUpperCase();
    for (const [i, p] of (samples.get(run.mode) ?? []).entries()) {
      const label = mode + " · " + (i + 1);
      const stmt = p.statement instanceof Uint8Array
        ? add(g, "PublicStatement", "Statement " + label, {}, p.statement)
        : add(g, "PublicStatement", "Statement " + label, { ...p.statement });
      const proof = add(g, "ProverSample", "Proof " + label, {
        mode, workload: report.workload, repetition: run.proofMs.length, modeProofBytes: run.proofBytes,
        ...(p.digest && { digest: bytesToHex(p.digest) }), ...(p.vkDigest && { vkDigest: bytesToHex(p.vkDigest) }),
        ...(p.statementsRoot && { statementsRoot: bytesToHex(p.statementsRoot) }),
      }, p.proofBytes);
      proof.refs.statement = stmt.id;
      stmt.refs.proof = proof.id;
    }
  }
  return g;
}
