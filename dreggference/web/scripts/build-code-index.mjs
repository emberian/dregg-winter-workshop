// Regenerate with node scripts/build-code-index.mjs in a checkout with the
// cited revisions, or use --check to audit the checked-in offline excerpts.
// The app itself needs neither Git nor GitHub access to read the index.
import { execFileSync } from "node:child_process";
import { existsSync, readFileSync, readdirSync, writeFileSync } from "node:fs";
import { gunzipSync } from "node:zlib";
import { CAPTURE_KEYS } from "./site-deployment.ts";

const indexFile = new URL("../src/code-index.json", import.meta.url);
const root = new URL("../../../", import.meta.url);
const workshop = "5afda45773704adb101087a7f69e37be831fe68e";
const payment32 = "5817ee797d7994efa03f91ecc87f2fe88c0fafea";
const sepolia = "d422d898df96fb976db6611c0897f2aba8bff244";

/** @typedef {{path:string, from:number, to:number, name:string, scope:string,
 *  language:"Rust"|"Lean", revision:string, excerpt:string}} Anchor */
/** @type {Map<string, string[]>} */
const files = new Map();

/** Lines are inclusive. For a focused excerpt inside a long function we
 * check the preceding declaration rather than relying on a name in a comment.
 * @param {string} path
 * @param {string} name
 * @param {number} from
 * @param {number} to
 * @param {number} line
 * @param {string} scope
 * @param {string} [revision]
 * @returns {Anchor}
 */
function cite(path, name, from, to, line, scope, revision = workshop) {
  const key = revision + ":" + path;
  let lines = files.get(key);
  if (!lines) {
    const source = execFileSync("git", ["show", key], { cwd: root, encoding: "utf8", maxBuffer: 8 << 20 });
    lines = source.replace(/\n$/, "").split("\n");
    files.set(key, lines);
  }
  const language = path.endsWith(".rs") ? "Rust" : "Lean";
  const excerpt = lines[line - 1]?.trim();
  if (!/^[0-9a-f]{40}$/.test(revision) || !/\.(rs|lean)$/.test(path) || !excerpt ||
      from < 1 || to > lines.length || line < from || line > to || !scope) {
    throw Error(`Invalid citation ${key}#L${from}-L${to}`);
  }
  const [owner, symbol = owner] = name.split("::");
  const block = lines.slice(from - 1, to).join("\n");
  const before = lines.slice(0, from - 1);
  const enclosing = before.findLast(row => /\b(fn|def|theorem) \w+/.test(row));
  const declaration = symbol.startsWith("OP_")
    ? new RegExp(`^\\s*\\(${symbol},`, "m")
    : new RegExp(`\\b(fn|def|theorem|structure) ${symbol}\\b`);
  if (!declaration.test(block) && !declaration.test(enclosing ?? "")) {
    throw Error(`Missing symbol ${name} at ${key}#L${from}-L${to}`);
  }
  if (owner !== symbol && !new RegExp(`\\b${owner}\\b`).test(before.findLast(row => /^impl\b/.test(row)) ?? "")) {
    throw Error(`Wrong impl for ${name} at ${key}#L${from}-L${to}`);
  }
  return { path, from, to, name, scope, language, revision, excerpt };
}

const wire = "dreggference/crates/dreggference-wire/src/";
const solana = "dsig-v2/crates/dsig-solana-wire/src/";
const program = "dsig-v2/crates/dsig-solana-sbf/src/program.rs";
const auth = "panzk/lean/PanZk/Authmesh/";
const dsig = "dsig-v2/lean/Dsig/";
const zk = "panzk/crates/panzk-zkvm/";
const lean = "panzk/lean/PanZk/Zkvm/";
const sheetpan = "dsig-v2/crates/dsig-sheetpan/src/";
const inference = "dreggference/crates/dreggference-node/examples/confidential_buyer.rs";
const stream = "hfhss/crates/dark-pouw/src/stream_reinspire.rs";
const pool = wire + "pool5.rs";
const pay = wire + "pool5_payword.rs";
const spend = auth + "Pool5SpendSlabEmit.lean";
const joinsplit = auth + "Pool5JoinSplitAndPoiSlabEmit.lean";
const channel = auth + "Pool5PayWordSlabEmit.lean";
const slab = solana + "slab.rs";
const prover = solana + "prover.rs";
const binary = dsig + "Spine/BinPcsVerify.lean";
const evm = wire + "solana_fill/evidence.rs";
const names = "dreggference/crates/dreggference-sdk/src/oblivious_naming.rs";
const contracts = "dreggference/lean/Dreggference/Evm/";
const direct = contracts + "NativePayment.lean";
const native = "dreggference/scripts/p3_native.rs";
const evmJoinSplit = wire + "pool5_joinsplit_evm.rs";
const payments = zk + "tests/sem_payment/PaymentCheckpoint.lean";

/** @type {Record<string, Anchor[]>} */
const topics = {
  sepolia: [
    cite("dreggference/web/scripts/p3-native-custody.rs", "WasmPool5Vault::prove_evm_direct", 4, 42, 22,
      "The wallet checks the public prefix of its witness and wraps one direct proof.", sepolia),
    cite(direct, "sepoliaDelivery", 218, 247, 247,
      "The Sepolia router accepts spendDelivered with one salted proof. Shared-book batching is disabled.", sepolia),
    cite(direct, "sepoliaDelivery_refines", 317, 323, 321,
      "For matching compiled code and an empty initial stack, EVM execution agrees with the program on exit. This concerns compilation, not proof privacy.", sepolia),
  ],
  ethVault: [
    cite(evmJoinSplit, "Pool5JoinSplitEvmWitness::build_with_layout", 558, 605, 598,
      "The witness builder checks ownership and paths for real notes, then balances all three outputs plus the withdrawal.", sepolia),
    cite(contracts + "DreggFiVault.lean", "vFnCommitRoot", 143, 182, 169,
      "Permissionless publication folds the four-way tree frontier into a known root.", sepolia),
    cite(direct, "paymentVault", 252, 271, 264,
      "The vault gates private spending on the linked verifier and exposes deposit and commitRoot separately.", sepolia),
  ],
  ethStatement: [
    cite(evmJoinSplit, "Pool5JoinSplitEvmPublic::fields", 201, 226, 224,
      "Each of the eleven ABI fields supplies four little-endian 64-bit circuit words.", sepolia),
    cite(direct, "delivered", 170, 187, 176,
      "The router checks the memo hash, two fresh nullifiers and a proof before applying the spend and emitting Delivery.", sepolia),
    cite(evmJoinSplit, "Pool5JoinSplitEvmPublic::vault_spend_digest", 250, 271, 266,
      "Keccak binds scope and spend fields, packing withdrawal and recipient without ABI padding.", sepolia),
    cite(direct, "cashOut", 192, 212, 210,
      "A full exit proves three canonical empty notes. The vault call and event replace those commitments with zero slots.", sepolia),
  ],
  ethProof: [
    cite(native, "prove", 117, 179, 135,
      "Commit two shares, bind the program and statement to the root, then reduce gate and wiring claims to one evaluation.", sepolia),
    cite(direct, "reduce", 62, 74, 68,
      "The AIR returns the root, point and value. A separate opening check binds them to the salted packet and public fields.", sepolia),
    cite(native, "prove", 181, 235, 215,
      "The opening carries folded ring advice, query rows, salts and shared authentication hashes. The local disclosure screen alone cannot establish hiding.", sepolia),
    cite("dreggference/scripts/p3_native_pcs.rs", "transcribe", 190, 261, 193,
      "Log inverse rate 8 selects 27, 22 and 17 rows in the three trees.", sepolia),
  ],
  transfer: [
    cite(wire + "pool5_joinsplit.rs", "Pool5JoinSplitWitness::build_statement_and_trace_in", 830, 872, 870,
      "Checks distinct nullifiers and balances both outputs, public withdrawal and relay fee."),
    cite(joinsplit, "pool5JoinSplitCircuit_sat_implies_valid", 838, 852, 851,
      "A satisfying flat circuit witness yields a valid JoinSplit under the stated size bounds."),
    cite(wire + "pool5_joinsplit.rs", "Pool5JoinSplitPublic::public_words", 364, 410, 384,
      "Orders the 42 public words and computes the single-transfer statement root."),
  ],
  funding: [
    cite(pool, "check_pool5_conservation", 563, 612, 607,
      "Balances the two inputs against three notes and the public amount in the funding spend."),
    cite(spend, "pool5SpendCircuit_sat_implies_valid", 784, 804, 802,
      "The spend circuit conserves value and requires two different nullifiers."),
    cite(pool, "Pool5SpendPublic::public_words", 513, 553, 525,
      "Places the two nullifiers at words 8 and 12 and the three commitments at 16, 20 and 24."),
  ],
  fill: [
    cite(wire + "coreceipt_flash.rs", "CoReceiptFillWitness::build_statement_and_trace", 2103, 2120, 2105,
      "Rejects delivery below the order minimum before committing the proceeds."),
    cite(auth + "CoReceiptFillSlabEmit.lean", "tooth_fill_underpay_buy_unsat", 1247, 1274, 1259,
      "No witness satisfies the fill circuit when the delivered amount falls below the stated minimum."),
    cite(wire + "coreceipt_flash.rs", "CoReceiptFillPublic::public_words", 1889, 1944, 1915,
      "Encodes the minimum, delivered amount and proceeds commitment in the 50-word statement."),
  ],
  payword: [
    cite(pay, "Pool5PayWordSettleWitness::build_statement_and_trace", 688, 725, 701,
      "Selects the authorized owner and computes the payment and unused deposit from the tick count."),
    cite(channel, "pool5PayWordSettleCircuit_host_sound", 884, 898, 893,
      "Circuit satisfaction plus the modeled host check implies valid settlement and gates refunds by expiry."),
    cite(pay, "ShieldedPayWordVerifier::verify_wire_tick", 495, 520, 513,
      "Checks the voucher domain, increasing tick number and hash chain."),
    cite(pay, "Pool5PayWordSettlePublic::public_words", 592, 634, 605,
      "Encodes proceeds and refund commitments in the 26 public words. The tick count stays private."),
  ],
  proof: [
    cite("dreggference/web/explorer/verify/src/lib.rs", "verify", 25, 53, 48,
      "Browser verifier checks the Solana key digest and replays a single Everyday80 proof."),
    cite(prover, "verify_solana_slab_host", 1149, 1176, 1168,
      "Runs the staged SLAB verifier to completion on the host."),
    cite(contracts + "KeccakSlabFront.lean", "fOuter", 392, 414, 396,
      "Related EVM verifier program binds the SLAB transcript. Its accepted keys and tiers differ from Solana."),
  ],
  key: [
    cite(solana + "keccak.rs", "sbf_vk_digest", 86, 96, 87,
      "Small verification keys hash directly. Larger keys bind the length and two leaf hashes."),
    cite(slab, "validate_proof_prefix", 674, 700, 698,
      "Checks the SLAB header dimensions against the parsed key."),
  ],
  receipt: [
    cite(solana + "wire.rs", "check_receipt_min_tier", 536, 566, 557,
      "Checks the PQVERF02 receipt against an expected key, statement root, batch size and minimum tier."),
    cite(program, "OP_FINALIZE_EPHEMERAL_CLOSE", 649, 654, 652,
      "Reads a verified stage, emits the receipt and returns the stage rent."),
    cite("dreggference/lean/Dreggference/ZkPoolSpend.lean", "zkReceipt_encoded_length", 292, 308, 307,
      "The shared PQVERF02 field encoding occupies 80 bytes. This theorem concerns the codec only."),
  ],
  stage: [
    cite(program, "OP_FREEZE_STAGE", 546, 599, 568, "Binds the written proof to the frozen verification key."),
    cite(program, "OP_VERIFY_CRANK", 604, 643, 636, "Advances verification within the instruction’s step budget."),
    cite(program, "OP_FINALIZE_EPHEMERAL_CLOSE", 649, 654, 651, "Emits a receipt only after the stage passes verification."),
  ],
  statement: [
    cite(prover, "encode_public_io", 998, 1025, 1019,
      "Encodes indexed little-endian words and commits to the ordered batch of statement digests."),
    cite(contracts + "KeccakSlabFront.lean", "fPrefix", 343, 365, 365,
      "Related EVM code checks the single-block SLAB statement root."),
  ],
  pool: [
    cite(pool, "Pool5State::insert_leaf", 930, 958, 953,
      "Appends a commitment, updates the four-way frontier and records the new root."),
    cite(spend, "pool5SpendCircuit_sound", 874, 904, 890,
      "Each real input resolves to the matching slot, an empty leaf commitment or a path hash collision."),
  ],
  tree: [
    cite(wire + "pool_spend.rs", "quad_path_root", 149, 192, 189,
      "Hashes the current node and three ordered siblings at every level using TurboSHAKE."),
    cite(spend, "cur_path5", 593, 609, 597,
      "The path rows reconstruct both the climbing hash and the low base-four digits of the leaf index."),
  ],
  opening: [
    cite(pool, "SparsePool5Tree::opening_at", 1137, 1158, 1154,
      "Builds the three sibling hashes at each level for a chosen prefix of the pool."),
    cite(spend, "cur_path5", 593, 609, 598,
      "Satisfying path rows agree with the root and indexed position in the spend circuit."),
  ],
  spent: [
    cite("dreggference/crates/dreggference-program/src/coreceipt_flash.rs", "create_pool5_nullifier", 430, 472, 442,
      "Rejects an occupied marker account and records a fresh nullifier under the pool address."),
    cite(pool, "pool5_nullifier", 377, 389, 388,
      "Derives a spend marker from the spend key, note commitment, index and pool scope."),
    cite(joinsplit, "tooth_joinsplit_distinct_nullifiers_unsat", 1444, 1461, 1454,
      "Repeated nullifiers are impossible within one JoinSplit. The ledger checks reuse across spends."),
  ],
  wprg: [
    cite(solana + "wprg.rs", "eval_row", 473, 501, 495, "Evaluates three XOR expressions and checks each AND row."),
    cite(auth + "PoolSpendSlabEmit.lean", "encodeSlabCircuitWprg", 745, 768, 756,
      "Emits WPRG v1 constants, offsets and terms for the circuit’s AND rows."),
  ],
  sumcheck: [
    cite(slab, "crank_outer", 1542, 1578, 1576, "Checks the final cubic sumcheck claim against the weighted gate residual."),
    cite(dsig + "Crypto/ZkSumcheckChar2.lean", "Consistent", 211, 217, 217,
      "Defines consistency of honest round polynomials, including the first and last claims."),
  ],
  ring: [
    cite(prover, "prove_solana_slab_batch_tier", 2332, 2357, 2342,
      "Accumulates one weighted evaluation for each of the 64 bit positions."),
    cite(dsig + "Crypto/RingSwitchSubfield.lean", "query_eq_sigma_row", 120, 135, 133,
      "Algebraic identity expressing a packed query as a polynomial in the bit rows."),
  ],
  slabQueries: [
    cite(prover, "prove_solana_slab_batch_tier", 2658, 2702, 2664,
      "Samples distinct queries, fills missing slots and emits shared authentication siblings."),
    cite(binary, "queryPhase", 581, 601, 586, "Related binary PCS query model with its own wire format and folding rules."),
  ],
  folding: [
    cite(slab, "crank_bf_sumcheck", 3412, 3438, 3427,
      "Replays the BaseFold rounds and absorbs each scheduled tree root."),
    cite(solana + "pcs.rs", "BaseFoldParams::everyday80", 315, 338, 335,
      "Both D12 word widths use thirteen folds across seven trees."),
    cite(contracts + "KeccakSlabPcs.lean", "fSum", 504, 534, 523,
      "Related EVM implementation of the quadratic BaseFold claim update and scheduled roots."),
  ],
  work: [
    cite(solana + "transcript.rs", "verify_pow", 205, 224, 219,
      "Checks the POW1 nonce and binds it before sampling queries."),
    cite(contracts + "KeccakSlabPcs.lean", "fPowQ", 618, 643, 625,
      "Related EVM code for checking the work nonce and drawing query indices."),
  ],
  compute: [
    cite(inference, "buy", 646, 703, 688, "Native Bonsai buyer replays each continuation before releasing the final tick."),
    cite("hfhss/lean/Hfhss/StreamReinsPire.lean", "PreDecryptSketchBlocksReactionOracle", 2326, 2344, 2344,
      "Model bounds active distinguishing advantage using passive leakage, sketch forgery and noise events."),
  ],
  encrypted: [
    cite(stream, "PackedDirectStreamSketch::verify_packed_slice", 7051, 7109, 7108,
      "Compares two private probe equations for each packed response row."),
    cite("hfhss/lean/Hfhss/StreamReinsPire.lean", "scan_probe_adjoint", 523, 533, 524,
      "Proves the matrix identity behind moving a probe from the output to the input."),
    cite(stream, "PackedStreamServerLayer::apply_prestaged_scan_slice", 6569, 6596, 6586,
      "Adds the precomputed mask to each live result coefficient to produce b*."),
  ],
  recurrence: [
    cite(zk + "src/word_ivc/sem.rs", "EndpointIvc::verify", 389, 400, 398,
      "Native verification pins genesis, call count and final frontier. Browser replay checks a subset.", payment32),
    cite("docs/notes/EndpointInduction.lean", "accepted_suffix", 123, 136, 131,
      "The endpoint model derives a legal suffix or identifies a mismatch, collision or proof failure under its stated assumptions."),
    cite(zk + "src/lair/tests/journal.rs", "worker", 332, 362, 344,
      "The cold verification test also changes the history digest, count and frame padding.", payment32),
  ],
  paymentBook: [
    cite(zk + "tests/sem_payment/PaymentBook.lean", "paymentBook", 17, 62, 19,
      "Defines one or two transfers per invocation, charging one unit per transfer.", payment32),
    cite(zk + "src/lair/tests/journal.rs", "block", 263, 287, 283,
      "Builds the invocation sequence and payment witness in the induction experiment.", payment32),
  ],
  paymentStep: [
    cite(zk + "src/word_ivc/sem.rs", "EndpointIvc::extend", 262, 274, 270,
      "Extends the history digest with each invocation and the preceding frontier commitment.", payment32),
    cite("docs/notes/EndpointInduction.lean", "advance", 12, 22, 22,
      "Defines the corresponding update in the abstract endpoint model."),
  ],
  paymentProof: [
    cite(sheetpan + "step.rs", "SheetpanStepProof::to_bytes", 77, 97, 81,
      "Serializes the SSP1 statement, five length-prefixed proof parts and the canopy digests.", payment32),
    cite(payments, "recursive_payments", 227, 233, 231,
      "Under an extraction hypothesis, acceptance of a prepared payment suffix implies a path or a located failure."),
  ],
  paymentGkr: [
    cite(sheetpan + "keccak_gkr.rs", "KeccakGkrLayout::emit_rows", 139, 166, 143,
      "Emits the Keccak GKR region constraints and prepares the twelve layer witnesses.", payment32),
  ],
  authority: [
    cite(zk + "src/bushel_host.rs", "TabStepCircuit::pinned", 1980, 1986, 1983,
      "Pins the Lean-emitted tab program by its SHA-256 digest."),
    cite("panzk/lean/PanZk/Bushel/TabStepEmit.lean", "tab_step_circuit_refines", 291, 308, 302,
      "A satisfying encoded call decodes to the specified tab step. Caller authentication is external."),
    cite(zk + "src/bushel_host.rs", "TabStepCircuit::run", 2019, 2036, 2026,
      "Evaluates the pinned circuit with supplied context, state cells and fuel."),
  ],
  recovery: [
    cite(pay, "Pool5PayWordChannelTerms::recover_refund", 360, 382, 372,
      "Tries each permitted tick count to recover a positive refund from its commitment."),
    cite(channel, "payword_refund_recoverable", 375, 384, 380,
      "For a valid settlement with a nonzero refund, some bounded tick count reconstructs its commitment."),
    cite(wire + "pool5/refresh.rs", "refresh", 291, 325, 321,
      "Checks a pool opening against the old root and validates its update against the new root."),
  ],
  history: [
    cite("consensus/examples/history_web.rs", "run", 30, 50, 50,
      "The browser checks Osaka order evidence from a supplied tip. The caller chooses that tip."),
    cite("docs/notes/HistoryQuery.lean", "same_answers", 92, 98, 96,
      "A successful shared parent scan answers the same queries as separate walks using the same checker."),
    cite(evm, "verify", 489, 501, 500, "Checks ordered receipt evidence for a fill under the checkpoint."),
    cite(evm, "verify_empty", 560, 588, 567, "Requires a missing fill key after expiry under the checkpoint."),
  ],
  pricing: [
    cite("dreggference/scripts/p3_batch_axis.rs", "main", 137, 174, 162,
      "Constructs the shared wiring certificate inputs for the batch gas experiments."),
    cite(contracts + "NativePayment.lean", "saltedDelivery_refines", 273, 279, 277,
      "Relates compiled EVM execution to the salted delivery program. Gas costs come from the measured runs."),
  ],
  research: [
    cite("dreggference/crates/dreggference-sdk/src/provider_market.rs", "Plan::check_budget", 411, 427, 421,
      "Checks awarded leases against the buyer’s price, tick and reserve limits."),
    cite("docs/notes/MarketAllocation.lean", "settlement", 78, 85, 83,
      "Accounting model for an approved award. Paid and unused amounts sum to the reserve."),
  ],
  lab: [
    cite("dreggference/crates/dreggference-node/src/protocol_lab/mod.rs", "handle_lab_request", 79, 121, 93,
      "Routes requests to the native protocol experiments and limits concurrent work."),
  ],
  semvm: [
    cite(zk + "src/sem_vm.rs", "SemVmProgram::verify_zk", 5305, 5323, 5311,
      "Verifies a SemVM proof against a statement and security profile in uniform mode."),
    cite(lean + "SemVmRefine.lean", "entry_sound", 2385, 2403, 2398,
      "Satisfying compiled regions with matched calls, reads, hashes and tables imply the entry semantics."),
    cite(zk + "src/zolean.rs", "ZoleanCert::verify_closed", 5026, 5053, 5046,
      "Pins the goal and environment and refuses imported hypotheses in a closed certificate."),
  ],
  naming: [
    cite(names, "verify_non_existence_proof", 3425, 3453, 3447,
      "Checks that the requested name lies inside a live gap authenticated by the directory root."),
    cite("dreggference/lean/Dreggference/ObliviousNaming.lean", "pir_lookup_gap_verifies_existence_and_nonexistence",
      2219, 2246, 2239, "A valid interior gap implies absence or a hash collision, assuming a partitioned directory."),
    cite(names, "verify_zero_reveal_action", 897, 941, 915,
      "Binds a registration or update to its action digest and verifies the supplied proof."),
  ],
  cuckoo: [
    cite("dsig-v2/crates/dsig-dark-coord/src/cuckoo_module_ble.rs", "DaIntermediatedBleEscrow::verify",
      2381, 2413, 2401, "Checks the ciphertext against the availability root, directory, recipient tag and receipt."),
    cite(dsig + "Crypto/CuckooModuleBleRbe.lean", "hiding_lnp_ble_escrow_grief_free_sound", 3798, 3820, 3819,
      "With a valid registered path, noise bound and escrow witness, decryption recovers the committed key or exposes a hash collision."),
  ],
};

// The flat and banked JoinSplit circuits have separate theorems. Compare
// complete programs so a key change can't leave a plausible wrong reference:
// every key recorded with a deployment's captures (public/captures/<network>/).
function checkCircuits() {
  const captures = new URL("../public/captures/", import.meta.url);
  const networks = existsSync(captures) ? readdirSync(captures) : [];
  for (const network of networks) {
    const { keys } = JSON.parse(readFileSync(new URL(network + "/captures.json", captures), "utf8"));
    for (const [kind, program] of Object.entries(CAPTURE_KEYS)) {
      const path = "dreggference/crates/dreggference-wire/artifacts/" + program + ".wprg.gz";
      const circuit = gunzipSync(execFileSync("git", ["show", workshop + ":" + path], { cwd: root }));
      const payload = readFileSync(new URL(network + "/" + keys[kind].file, captures));
      if (!gunzipSync(payload).equals(circuit))
        throw Error(`Recheck the circuit citations for ${network}'s ${kind} key against ${path} at ${workshop}`);
    }
  }
}

function checkPlates() {
  const plates = new URL("../src/plates/", import.meta.url);
  for (const file of readdirSync(plates).filter(name => name.endsWith(".tsx"))) {
    const source = readFileSync(new URL(file, plates), "utf8");
    for (const [, topic] of source.matchAll(/<CodeRef\b[^>]*?\btopic=["']([^"']+)["']/g)) {
      if (!Object.hasOwn(topics, topic)) throw Error(`Unknown code topic ${topic} in ${file}`);
    }
  }
}

const generated = JSON.stringify(topics, null, 2) + "\n";
if (process.argv.includes("--check")) {
  if (readFileSync(indexFile, "utf8") !== generated) throw Error("Stale code index. Run node scripts/build-code-index.mjs");
  checkCircuits();
  checkPlates();
} else {
  writeFileSync(indexFile, generated);
}
console.log(`${Object.keys(topics).length} topics, ${Object.values(topics).flat().length} citations, ${files.size} source files`);
