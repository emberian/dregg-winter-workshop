// Construct the same public object graph for the Research inspector and
// download. Only fixture inputs and published outputs enter this module.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex } from "./encoding";
import { paymentHistory } from "./flows/history-check";
import { checkInferenceReport, publishedInference } from "./flows/inference-receipt";
import { deliveryQuote } from "./flows/interchain";
import { marketChecks } from "./flows/market-check";
import type { Flow, Run } from "./flows/model";
import { osakaCapture, queryOsaka, witnessLayout } from "./flows/osaka-history";
import { checkTab, tabProgram } from "./flows/permission-check";
import { publicDeposit } from "./flows/recipient";
import { flows, paymentBatch } from "./flows/records";
import { cases, reserveSplit } from "./flows/recovery";
import { offerObject, type Inspectable } from "./image";
import { decodeSolanaOrder } from "./solana-opening";
import { captured } from "./site";

export function coverage(flow: Flow, run: Run): string {
  switch (flow.id) {
    case "swap": return captured("swap") ? "Includes the recorded transaction, its proofs, verification keys and upload history."
      : "No swap was recorded on this deployment; there is nothing to include.";
    case "recursion": return "Includes the complete SSP1 frame, payment book and replayed final frontier.";
    case "interchain": return run.id.startsWith("sol-")
      ? "Includes a separate Osaka test capture with public proof, orders, headers and checkpoint. The recorded bank run has no archived proof here."
      : "The archive contains the recorded events and balances. The relay proof is unavailable.";
    case "authority": return "Includes the pinned tab program. Grant, quote and approval proofs are unavailable.";
    case "payments": return "Includes per-wallet proof lengths, roots and gas receipts. Batch proofs are unavailable. Use New proof to create a local example.";
    case "inference": return "Includes published totals. The claim proof, signed receipts and vouchers are unavailable.";
    default: return "Includes the test terms and recorded amounts. The auction proofs are unavailable.";
  }
}

async function sheetpan(id: string): Promise<Inspectable[]> {
  const { frame, book, statement, check } = await paymentHistory();
  const { genesis, tip, key, roots, size } = statement;
  const original = check("original");
  const source = "payment-32.ssp1 · journal::induction · 5817ee797";
  const scope = "Checks endpoints, frame fingerprint and both Merkle canopies. Full recursive verification requires native Sheetpan.";
  const replay = (change: "original" | "swap"): Inspectable => {
    const result = check(change);
    return {
      id: id + "/" + change, kind: "StatementReplay", title: result.match ? "Endpoints match" : "Same balances, different history",
      source, state: result.match ? "accepted" : "live", refs: { frame: id },
      fields: { scope, change, genesis: result.genesis, tip: result.tip, expected: tip,
        payer: result.payer, received: result.received, fees: result.fees },
    };
  };
  return [{
    id, kind: "SheetpanFrame", title: "Final SSP1 proof frame", source, bytes: frame,
    fields: { scope, proofOffset: 8, proofLength: size, keyDigest: key, genesis, tip,
      tree0: roots[0]!, tree1: roots[1]!, callCount: original.calls.length },
    layout: () => statement.layout,
    refs: { program: id + "/book", frontier: id + "/frontier" },
    actions: [
      { name: "Replay 32 calls", run: () => replay("original") },
      { name: "Compare call order", run: () => replay("swap") },
      { name: "Extract SSP1 proof", run: () => ({
        id: id + "/proof", kind: "SheetpanProof", title: "Unframed SSP1 proof", source,
        bytes: frame.slice(8, 8 + size), fields: { keyDigest: key, genesis, tip }, refs: { frame: id },
      }) },
    ],
  }, {
    id: id + "/book", kind: "PaymentBook", title: "Payment program and call sequence",
    source: "panzk/crates/panzk-zkvm/tests/sem_payment/payment.sembook", bytes: book,
    fields: { startingBalance: 1_000_000, fee: 1, callsPerBlock: 4, fuelPerCall: 2,
      ...Object.fromEntries(original.calls.map(({ a, b }, i) => ["Call " + (i + 1), b ? a + " + " + b : String(a)])) },
  }, {
    id: id + "/frontier", kind: "Frontier", title: "Final public frontier", source: "Replayed from payment.sembook and 32 public calls",
    bytes: original.frontier, fields: { root: bytesToHex(original.frontier.slice(0, 32)),
      history: bytesToHex(original.frontier.slice(32)), payer: original.payer, received: original.received, fees: original.fees },
  }];
}

async function osaka(id: string, paid: boolean): Promise<Inspectable[]> {
  const capture = osakaCapture(paid);
  const { pin, tip, target, chain, headers, proof, paidOrder, refundOrder } = capture;
  const source = "Separate local Osaka capture · flows/osaka.json";
  const scope = "Execution evidence under the supplied checkpoint. Chain selection and Solana settlement are outside this check.";
  const verify = async (): Promise<Inspectable> => {
    const { ok, bytes, result } = await queryOsaka(capture);
    return {
      id: id + "/check", kind: "HistoryCheck", title: result, source,
      state: ok ? "accepted" : "rejected", refs: { evidence: id },
      fields: { scope, result, bytesRead: bytes },
    };
  };
  // Refuse a partial or damaged fixture instead of issuing a new checksum for it.
  const checked = await verify();
  if (checked.state !== "accepted") throw Error(checked.title);
  const order = (key: number, bytes: Uint8Array): Inspectable => {
    const { order, terms } = decodeSolanaOrder(bytes);
    return {
      id: id + "/order" + key, kind: "SolanaOrder", source, bytes,
      title: key === 1 ? "Payment order" : "Expired order",
      fields: { key, keccak256: bytesToHex(keccak_256(bytes)), chainId: order.chainId, vault: bytesToHex(order.vault),
        spineScope: bytesToHex(order.spineScope), minimumWei: BigInt("0x" + bytesToHex(terms.slice(176, 192))) },
    };
  };
  const view = new DataView(pin.buffer, pin.byteOffset, pin.byteLength);
  const refs: Record<string, string> = { checkpoint: id + "/pin", headers: id + "/headers",
    order: id + (paid ? "/order1" : "/order2"), otherVerifierInput: id + (paid ? "/order2" : "/order1") };
  const items: Inspectable[] = [{
    id, kind: paid ? "FillEvidence" : "AbsenceEvidence", source, bytes: proof, refs,
    title: paid ? "Osaka payment witness" : "Osaka absence witness",
    layout: () => witnessLayout(capture),
    fields: { scope, tag: new TextDecoder().decode(proof.subarray(4, 12)), key: paid ? 3 : 4,
      mask: paid ? 1 : 2, limit: 64, target, result: checked.title },
    actions: [{ name: "Verify Osaka history", run: verify }],
  }, {
    id: refs.checkpoint!, kind: "Checkpoint", source, title: "Supplied execution checkpoint", bytes: pin,
    fields: { key: 0, height: tip, blockHash: bytesToHex(pin.slice(0, 32)), chainId: view.getBigUint64(32),
      vault: bytesToHex(pin.slice(40, 60)), codeHash: bytesToHex(pin.slice(60, 92)), timestamp: view.getBigUint64(92) },
  }, order(1, paidOrder), order(2, refundOrder), {
    id: refs.headers!, kind: "HeaderChain", title: "Ethereum headers " + tip + "–" + (target + 1),
    layout: () => headers.map((h, i) => ({
      label: "Block " + (tip - i), detail: "Keccak-256 · " + bytesToHex(keccak_256(h)),
      start: h.byteOffset, end: h.byteOffset + h.length,
    })),
    source, bytes: chain, refs: { witness: id }, fields: { encoding: "Concatenated RLP lists in descending height order",
      first: tip, last: target + 1, count: headers.length, lengths: headers.map(h => h.length).join(",") },
  }];
  if (paid) {
    const { packet, rootPin, index, recipient, minimum, verify } = publicDeposit(paidOrder, proof);
    refs.deposit = id + "/deposit";
    items.push({
      id: refs.deposit, kind: "DepositPath", title: "Public vault membership path", source: "Reconstructed from the Osaka witness",
      bytes: packet, refs: { witness: id }, fields: { root: rootPin, index, recipient, amountWei: 100, minimumWei: minimum, levels: 16 },
      actions: [{ name: "Check vault membership", run: async () => ({
        id: id + "/deposit/membership", kind: "VaultMembership", title: "Deposit matches the published root",
        source, refs: { path: id + "/deposit" }, state: "accepted",
        fields: { ...await verify(), scope: "Membership only. Ownership and spend status require a wallet." },
      }) }],
    });
  }
  return items;
}

function payments(id: string, run: Run): Inspectable[] {
  const batch = paymentBatch(run.id);
  const { phases, result } = batch;
  const source = "rankCheck" in batch ? "docs/notes/p3-salted-joint.json" : "docs/notes/p3-joint-delivery.json";
  const wallets: Inspectable[] = Array.from({ length: result.width }, (_, i) => {
    const fields: Inspectable["fields"] = { recipient: i + 1,
      scope: "Per-wallet calls. See each phase for shared certificate and publication costs." };
    for (const p of phases) {
      const label = p.exit ? "Withdrawal" : "Transfer";
      fields[label + " proof length"] = p.proofBytes[i]!;
      fields[label + " wallet ms"] = p.walletMs[i]!;
      fields[label + " shared gas"] = p.spends[i]!.gas;
      fields[label + " direct gas"] = p.control[i]!;
      fields[label + " calldata bytes"] = p.spends[i]!.bytes;
      if ("attempts" in p) {
        fields[label + " proof attempts"] = p.attempts[i]!;
        fields[label + " wallet memory bytes"] = p.walletMemoryBytes[i]!;
      }
    }
    return { id: id + "/wallet/" + (i + 1), kind: "RecipientCosts", title: "Recipient " + (i + 1),
      fields, source, refs: { batch: id, transfer: id + "/transfer", withdrawal: id + "/withdrawal" } };
  });
  const recipients = Object.fromEntries(wallets.map(wallet => [wallet.title, wallet.id]));
  const recount = (): Inspectable => {
    let shared = 0, direct = 0;
    for (const p of phases) {
      shared += p.spends.reduce((sum, spend) => sum + spend.gas, p.batch.gas + p.publication);
      direct += p.control.reduce((sum, gas) => sum + gas, p.ordinaryPublication);
    }
    const match = shared === result.throughExit && direct === result.controlThroughExit;
    return {
      id: id + "/gas", kind: "GasComparison", title: match ? "Gas totals match" : "Inconsistent gas receipts",
      source, fields: { shared, direct, saved: direct - shared }, refs: { measurements: id }, state: match ? "accepted" : "rejected",
    };
  };
  return [{
    id, kind: "PaymentBatch", title: run.name, source,
    fields: { width: result.width, rate: result.rate, throughExit: result.throughExit,
      controlThroughExit: result.controlThroughExit, allPaidWei: result.allPaidWei, memoBytes: result.memoBytes },
    refs: { transfer: id + "/transfer", withdrawal: id + "/withdrawal", ...recipients },
    actions: [{ name: "Recalculate gas from receipts", run: recount }],
  }, ...phases.map(p => ({
    id: id + (p.exit ? "/withdrawal" : "/transfer"), kind: "BatchMeasurements",
    title: p.exit ? "Withdrawal measurements" : "Payment measurements", source, refs: recipients,
    fields: {
      scope: p.scope, roots: p.roots.join(", "), publicationGas: p.publication, directPublicationGas: p.ordinaryPublication,
      certificateGas: p.batch.gas, certificateBytes: p.batch.bytes, gas: p.total, directGas: p.controlTotal,
    },
  })), ...wallets];
}

async function tab(id: string, run: Run): Promise<Inspectable> {
  const code = await tabProgram();
  const source = "panzk/crates/panzk-zkvm/artifacts/tab_step.wprog";
  const scope = "Executes the tab rule with a supplied caller. Host authentication and approval outcomes come from the recorded test.";
  const scenarios: [string, number][] = run.id === "restart" ? [["delegate", 200], ["owner", 200]]
    : run.id === "quote" ? [["bound", 350], ["bound", 351]] : [["payee", 350], ["auditor", 350]];
  return {
    id, kind: "TabProgram", title: "Bushel tab rule", source, bytes: new Uint8Array(code.buffer).slice(),
    fields: { scope, format: "WPRG v1", words: code.getUint32(8, true), rows: code.getUint32(24, true) },
    actions: scenarios.map(([caller, total]) => ({
      name: caller === "bound" ? "Settle " + total + " with approval for 350" : "Evaluate " + caller + " · " + total,
      run: () => ({
        id: id + "/" + caller + "/" + total, kind: "TabDecision", title: "Tab rule", source, refs: { program: id },
        fields: { scope, scenario: caller, total, result: checkTab(code, run.id, caller, total) },
      }),
    })),
  };
}

async function artifacts(flow: Flow, run: Run, id: string): Promise<Inspectable[]> {
  if (flow.id === "recursion") return sheetpan(id);
  if (flow.id === "interchain" && run.id.startsWith("sol-")) return osaka(id, run.id === "sol-eth-paid");
  if (flow.id === "interchain") {
    const source = "Local ETH → SOL invoice · Funding gas excluded";
    const net = 48_000_000n;
    return [{
      id, kind: "Invoice", title: "Delivery terms", source, fields: { netLamports: net,
        withdrawalFeeLamports: 2_000_000n, weiPerLamport: 20_000_000n, serviceWei: 250_000_000_000_000n },
      actions: [{ name: "Price delivery and escrow", run: () => {
        const { gross, cost } = deliveryQuote(net);
        return { id: id + "/quote", kind: "EscrowQuote", title: "Invoice cost", source, refs: { terms: id },
          fields: { grossLamports: gross, escrowWei: cost, netLamports: net } };
      } }],
    }];
  }
  if (flow.id === "payments") return payments(id, run);
  if (flow.id === "authority") return [await tab(id, run)];
  if (flow.id === "inference") {
    const split = reserveSplit(run);
    const reserve: Inspectable = {
      id: id + "/reserve", kind: "PayWordReserve", source: flow.environment, title: "Payment allocation",
      fields: { reserve: 10, pricePerVoucher: 2, ...split },
      actions: [{ name: "Trace the worker payout", run: () => ({
        id: id + "/allocation", kind: "Payout", source: flow.environment, title: "Voucher settlement",
        refs: { reserve: id + "/reserve" }, fields: { ...split,
          payableAnswers: 24 * split.vouchers, immediateChange: 130, returnedToBuyer: split.unused },
      }) }],
    };
    if (run.id !== "full") return [reserve];
    const source = "docs/notes/compute-log.md · Full purchase";
    return [{
      id, kind: "InferenceTotals", title: "Published Bonsai totals", source, fields: { ...publishedInference },
      refs: { reserve: reserve.id },
      actions: [{ name: "Check payload and payout totals", run: () => ({
        id: id + "/check", kind: "AccountingCheck", source, title: "Bonsai totals match",
        refs: { totals: id }, fields: { ...checkInferenceReport(publishedInference), scope: "Sizes and accounting only" },
      }) }],
    }, reserve];
  }
  if (flow.id === "market") {
    const check = marketChecks[run.id]!;
    const source = "Local auction test terms";
    const inputs = (a: bigint, b: bigint) => ({ [check.fields[0]]: a, [check.fields[1]]: b });
    const compare = (a: bigint, b: bigint): Inspectable => {
      const [matches, title, equation] = check.compare(a, b);
      return { id: id + "/" + a + "/" + b, kind: "PayoutComparison", title, source, refs: { terms: id },
        fields: { ...inputs(a, b), matches, equation } };
    };
    const [name, a, b] = check.example;
    return [{
      id, kind: "AuctionTerms", title: check.question, source, fields: { terms: check.terms, ...inputs(...check.recorded) },
      actions: [{ name: "Check recorded amounts", run: () => compare(...check.recorded) }, { name, run: () => compare(a, b) }],
    }];
  }
  return [];
}

export const researchId = (flow: Flow, run: Run) => "research/" + flow.id + "/" + run.id;

export async function researchEvidence(flow: Flow, run: Run): Promise<Inspectable[]> {
  const id = researchId(flow, run);
  const source = flow.environment;
  const inputs = await artifacts(flow, run, id + "/evidence");
  const events = run.steps.map((step, i) => ({
    id: id + "/event/" + (i + 1), kind: "RecordedEvent", title: step.label, source,
    fields: { from: flow.actors[step.from]!, to: flow.actors[step.to]!, event: step.body, ...Object.fromEntries(step.facts) },
    refs: { record: id, ...(i + 1 < run.steps.length && { next: id + "/event/" + (i + 2) }) },
  }));
  const first = inputs[0];
  const refs: Record<string, string> = {};
  if (first) refs[first.title] = first.id;
  const recovery = cases.find(([, operation, variant]) => operation === flow.id && variant === run.id);
  if (recovery) {
    const [role, , , title, action] = recovery;
    refs.recovery = id + "/recovery";
    inputs.push({
      id: refs.recovery, kind: "RecoveryCase", title, source,
      fields: { role, action, retained: run.retained, limitations: run.limit },
      refs: { record: id, ...(first && { evidence: first.id }) },
    });
  }
  events.forEach((event, i) => refs[(i + 1) + " · " + event.title] = event.id);
  return [{
    id, kind: "ResearchRun", title: flow.title + " · " + run.name, source, state: "archived",
    fields: { evidence: coverage(flow, run), ...Object.fromEntries(run.metrics), outcome: run.outcome,
      recovery: run.retained, limitations: run.limit },
    refs, actions: first?.actions ?? [],
  }, ...inputs, ...events];
}

// A deep link may name a fixture or a local calculation from that fixture.
// Never read a URL, executable action, or wallet data from the supplied ID.
export async function restoreResearchObject(id: string): Promise<Inspectable | undefined> {
  const [prefix, operation, variant] = id.split("/");
  if (prefix !== "research" || operation === "swap") return;
  const flow = flows.find(f => f.id === operation);
  const run = flow?.runs.find(r => r.id === variant);
  if (!flow || !run) return;
  const items = await researchEvidence(flow, run);
  items.forEach(offerObject);
  const item = items.find(o => o.id === id);
  if (item) return item;
  if (!id.startsWith(items[0]!.id + "/evidence/")) return;
  const actions = new Set(items.flatMap(o =>
    o.kind !== "DepositPath" || id === o.id + "/membership" ? o.actions ?? [] : []));
  for (const action of actions) {
    const derived = await action.run();
    if (derived.id === id) {
      offerObject(derived);
      return derived;
    }
  }
}
