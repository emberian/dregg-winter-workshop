import type { BuyerCommand, BuyerMessage, BuyerRequest, BuyerResult, RecoveredAnswer } from "./runtime";
import { BuyerFiles, runBuyer } from "./runtime.wasi";
import { localAdjoint, type LocalAdjoint } from "../../buyer-wasm/gpu/bridge.js";

const scope = self as unknown as {
  onmessage: (event: MessageEvent<BuyerCommand>) => void;
  postMessage(message: BuyerMessage, transfer?: Transferable[]): void;
};
const decoder = new TextDecoder("utf-8", { fatal: true });
let files: BuyerFiles;
let wasm: WebAssembly.Module;
let status: Int32Array;
let payload: Uint8Array;
let prepared = false;

function exchange(request: BuyerRequest): Uint8Array {
  Atomics.store(status, 0, 0);
  scope.postMessage(request, request.type === "write" ? [request.data.buffer] :
    request.type === "checkpoint" ? [request.bytes.buffer] : []);
  while (Atomics.load(status, 0) === 0) Atomics.wait(status, 0, 0);
  const size = Atomics.load(status, 0) - 1;
  if (size < 0 || size > payload.length) throw new Error("Buyer session interrupted.");
  const data = payload.slice(0, size);
  payload.fill(0, 0, size);
  return data;
}

// No stdin, network or payment callbacks are installed for a recovery.
// Rust authenticates the original encrypted answer and emits one JSON verdict.
function resume({ prompt, pins, input }: Extract<BuyerCommand, { type: "resume" }>): RecoveredAnswer {
  function offline(): never { throw new Error("Unexpected transport request during recovery."); }
  const output = new Uint8Array(65_536);
  let offset = 0;
  prepared = false;
  try {
    files.setResume(input.query, input.reply);
    files.setPrompt(prompt);
    runBuyer(wasm, {
      files, args: ["confidential-buyer", "resume", "/prompt", "/resume"],
      env: {
        DREGG_BONSAI_2B_GGUF: "/model", DPW_WORKER_ED448_PK: pins.ed448,
        DPW_WORKER_MLDSA44_HASH: pins.mldsa44, DWW_RESUME_CHANNEL: input.channel,
        DWW_RESUME_PIN: input.pin, DWW_RESUME_REPLY_PIN: input.replyPin, DWW_RESUME_SEQ: "96",
      },
      open: offline, close: offline, read: offline, write: offline, stdin: offline,
      progress: progress => scope.postMessage({ type: "progress", progress }),
      stdout(chunk) {
        if (offset + chunk.length > output.length) throw new Error("Oversized buyer output.");
        output.set(chunk, offset);
        offset += chunk.length;
      },
    });
    return JSON.parse(decoder.decode(output.subarray(0, offset)));
  } finally {
    files.clear(false);
    output.fill(0);
  }
}

// Rust stdio is a byte stream. A newline anywhere in a binary voucher can
// split one frame across several writes. Never forward an incomplete frame.
function execute(command: Exclude<BuyerCommand, { type: "init" }>, helper?: LocalAdjoint): BuyerResult | undefined {
  if (command.type === "resume") return resume(command);
  const buying = command.type === "buy";
  if (buying && !prepared) throw new Error("Prepare the model before buying.");
  const target = buying ? command.tokens : 0;
  const args = ["confidential-buyer", command.type, "/prompt"];
  const env: Record<string, string> = { DREGG_BONSAI_2B_GGUF: "/model", PRIVATE_SKETCH_DIR: "/sketch" };
  if (helper) env.DREGG_WEBGPU = "1";
  if (buying) {
    args.push("/outbox", "--tokens", String(target));
    env.DPW_WORKER_ED448_PK = command.pins.ed448;
    env.DPW_WORKER_MLDSA44_HASH = command.pins.mldsa44;
    if (target === 1) env.DWW_SAVE_PRIVATE = "1";
  }
  let result: BuyerResult | undefined;
  let lease = 0, maxTick = 0, tick = 0, paid = 0;
  let opened = false, connected = false;
  let input: Uint8Array = new Uint8Array();
  const frame = new Uint8Array(108);
  let length = 0;
  function stdin(dest: Uint8Array): number {
    if (!input.length) {
      if (!buying || maxTick || paid === target) throw new Error("Unexpected request for a new lease.");
      input = exchange({ type: "lease" });
      lease++;
      maxTick = Math.min(target - paid, 4) * 4;
      tick = 0;
      opened = false;
    }
    const n = Math.min(input.length, dest.length);
    dest.set(input.subarray(0, n));
    input.fill(0, 0, n);
    input = input.subarray(n);
    return n;
  }
  function stdout(data: Uint8Array): void {
    const end = tick === maxTick;
    const expected = end ? 8 : 108;
    if (!maxTick || input.length || end === connected || length + data.length > expected) {
      throw new Error("Unexpected buyer output.");
    }
    frame.set(data, length);
    length += data.length;
    if (length !== expected) return;
    const magic = decoder.decode(frame.subarray(0, 8));
    if (end) {
      if (magic !== "LEASEOK1") throw new Error("Incomplete lease handoff.");
      exchange({ type: "done" });
      maxTick = 0;
    } else {
      if (magic !== "DTIK0001" || new DataView(frame.buffer).getUint32(72, true) !== tick + 1) {
        throw new Error("Out-of-order voucher from the buyer.");
      }
      const receipts = Array.from({ length: 24 }, (_, i) => {
        const pair = files.take(`/outbox/lease-${lease}/receipt-${24 * tick + i + 1}`);
        if (pair.byteLength !== 315 + 4135) throw new Error("Incomplete signed projection receipt.");
        return pair;
      });
      tick++;
      const complete = tick % 4 === 0;
      if (complete) {
        const dir = `/outbox/step-${++paid}`;
        const record = files.take(dir + "/result.json");
        const pin = files.take(dir + "/result.pin");
        const { tokens, text } = JSON.parse(decoder.decode(record));
        if (pin.length !== 32 || !Array.isArray(tokens) || tokens.length !== paid + 1 || typeof text !== "string") {
          throw new Error("Incomplete continuation from the buyer.");
        }
        result = { tokens, text, record, pin };
      }
      input = exchange({ type: "tick", voucher: frame, result: complete ? result : undefined, receipts });
      if (input.length !== 1 || input[0] !== tick) throw new Error("Wrong voucher acknowledgement.");
    }
    frame.fill(0);
    length = 0;
  }

  try {
    files.setPrompt(command.prompt);
    runBuyer(wasm, {
      files, args, env, stdin, stdout,
      checkpoint(part, bytes) {
        if (!connected || lease !== 1 || tick !== 3 || target !== 1) {
          bytes.fill(0);
          throw new Error("Unexpected recovery checkpoint.");
        }
        exchange({ type: "checkpoint", part, bytes });
      },
      ...(helper ? { gpu: helper.gpu } : {}),
      progress: progress => scope.postMessage({
        type: "progress", progress: { ...progress, backend: helper ? "webgpu" : "cpu" },
      }),
      open() {
        if (!maxTick || input.length || opened) throw new Error("Expected one connection per funded lease.");
        exchange({ type: "open" });
        opened = connected = true;
        // An interrupted or trapped guest may never have persisted a sketch
        // retirement. Keep the cache only after a clean exit and final ACK.
        prepared = false;
      },
      close() {
        if (!connected) throw new Error("No active compute stream.");
        exchange({ type: "close" });
        connected = false;
      },
      read(dest, timeoutMs) {
        if (!connected) throw new Error("No active compute stream.");
        if (!dest.length) return 0;
        const bytes = exchange({ type: "read", max: Math.min(dest.length, payload.length), timeoutMs });
        dest.set(bytes);
        return bytes.length;
      },
      write(data, timeoutMs) {
        if (!connected) throw new Error("No active compute stream.");
        if (!data.length) return 0;
        const n = Math.min(data.length, payload.length);
        // Never transfer a view into guest memory: copy only wire bytes.
        exchange({ type: "write", data: data.slice(0, n), timeoutMs });
        return n;
      },
    });
    if (length || maxTick || input.length || paid !== target) throw new Error("Incomplete buyer session.");
    prepared = true;
    return result;
  } finally {
    frame.fill(0);
    input.fill(0);
    files.clear(prepared);
  }
}

scope.onmessage = async ({ data }) => {
  let helper: LocalAdjoint | undefined;
  try {
    if (data.type === "init") {
      wasm = data.wasm;
      files = new BuyerFiles(data.model);
      status = new Int32Array(data.reply, 0, 1);
      payload = new Uint8Array(data.reply, 4);
      return;
    }
    if (data.type === "prepare" && data.webgpu && !prepared && "gpu" in navigator) {
      // CPU fallback is safe only before the guest starts. A fault during
      // contraction invalidates the whole preparation, including the MAC key.
      helper = await localAdjoint().catch(() => undefined);
    }
    scope.postMessage({ type: "finished", result: execute(data, helper) });
  } catch (error) {
    scope.postMessage({ type: "error", message: error instanceof Error ? error.message : "Buyer failed." });
  } finally {
    helper?.close();
  }
};
