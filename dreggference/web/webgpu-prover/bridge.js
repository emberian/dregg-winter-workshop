// SPDX-License-Identifier: AGPL-3.0-or-later
// The prover's side: the `dregg_gpu` imports of a prover module, answered by the GPU's worker (device.js) while this one waits.
// Use it from a worker of a cross-origin-isolated page.
import { DATA, H, STATUS } from "./mailbox.js";

/** A job the GPU did not do. The prover module that asked for it is not to be used again. */
export class GpuError extends Error {
  constructor(message) {
    super(message);
    this.name = "GpuError";
  }
}

/** Start the GPU's worker, or say why there is none. `url` is that of device.js as it is served. */
export async function openGpu(url, { timeout = 30_000 } = {}) {
  if (!globalThis.crossOriginIsolated) throw new GpuError("The page is not cross-origin isolated.");
  const worker = new Worker(url, { type: "module" });
  let timer;
  try {
    const ready = await new Promise((resolve, reject) => {
      timer = setTimeout(() => reject(new GpuError("The GPU did not start in time.")), timeout);
      worker.onmessage = ({ data }) => resolve(data);
      worker.onerror = (event) => reject(new GpuError(event.message || "The GPU's worker did not start."));
    });
    if (!ready.ready) throw new GpuError(ready.message);
    return new Gpu(worker, ready.adapter, timeout);
  } catch (e) {
    worker.terminate();
    throw e;
  } finally { clearTimeout(timer); }
}

class Gpu {
  /** Flip a bit on the GPU's side: `{ in, at, bit }`, `in` one of coefficients, code, tree, product, factors. The first job that
   * has such numbers takes it. */
  tamper = undefined;
  /** What the jobs took: here (with the copies), and in the GPU's worker. */
  spent = { jobs: 0, ms: 0, deviceMs: 0, by: {} };
  #worker;
  #timeout;
  #box = new SharedArrayBuffer(DATA + (1 << 20));

  constructor(worker, adapter, timeout) {
    this.#worker = worker;
    this.#timeout = timeout;
    this.adapter = adapter;
  }

  close() {
    this.#worker.postMessage({ close: true });
  }

  /** One job: `input` parts, laid end to end, for `outputs`, filled in turn. The shared buffer is zeroed after. */
  #run(job, args, input, outputs) {
    const began = performance.now();
    const total = (parts) => parts.reduce((n, p) => n + p.byteLength, 0);
    const used = Math.max(total(input), total(outputs));
    if (this.#box.byteLength < DATA + used) this.#box = new SharedArrayBuffer(DATA + used);
    const box = this.#box;
    const head = new Int32Array(box, 0, DATA / 4);
    head.set(args, H.ARGS);
    let at = DATA;
    for (const part of input) {
      new Uint8Array(box, at, part.byteLength).set(part);
      at += part.byteLength;
    }
    const holds = { code: ["coefficients", "code", "tree"], multiply: ["product"], factor: ["factors"] };
    const tamper = holds[job]?.includes(this.tamper?.in) ? this.tamper : undefined;
    if (tamper) this.tamper = undefined;
    Atomics.store(head, H.STATUS, STATUS.WAITING);
    this.#worker.postMessage({ job, box, tamper });
    if (Atomics.wait(head, H.STATUS, STATUS.WAITING, this.#timeout) === "timed-out") {
      this.#worker.terminate();
      new Uint8Array(box).fill(0);
      throw new GpuError("The GPU did not answer.");
    }
    const status = Atomics.load(head, H.STATUS);
    const deviceMs = head[H.MICROS] / 1000;
    if (status === STATUS.DONE) {
      at = DATA;
      for (const part of outputs) {
        part.set(new Uint8Array(box, at, part.byteLength));
        at += part.byteLength;
      }
    }
    const text = new TextDecoder().decode(new Uint8Array(box, 4 * H.TEXT, head[H.TEXT_BYTES]).slice());
    new Uint8Array(box, 0, DATA + used).fill(0);
    if (status !== STATUS.DONE) throw new GpuError(text);
    this.spent.jobs += 1;
    this.spent.ms += performance.now() - began;
    this.spent.deviceMs += deviceMs;
    (this.spent.by[job] ??= []).push(deviceMs);
  }

  /** Run `prove`, a call into the prover module. A module that stops, as it does when the GPU's numbers fail the checks it makes of
   * them, ends in a GpuError as well. */
  proving(prove) {
    try {
      return prove();
    } catch (error) {
      if (error instanceof WebAssembly.RuntimeError) throw new GpuError("the prover, which stopped on the GPU's numbers");
      throw error;
    }
  }

  /** The module's imports. `memory()` is its linear memory, which may have grown since the last call. */
  imports(memory) {
    const bytes = (at, length) => new Uint8Array(memory().buffer, at, length);
    return {
      code_and_tree: (args, coeffs, coeffBytes, twiddles, twiddleBytes, code, codeBytes, nodes, nodeBytes) => {
        const words = new Uint32Array(bytes(args, 28).slice().buffer);
        this.#run("code", words, [bytes(coeffs, coeffBytes), bytes(twiddles, twiddleBytes)], [bytes(code, codeBytes), bytes(nodes, nodeBytes)]);
      },
      multiply: (rows, inner, columns, limbs, left, right, out) =>
        this.#run("multiply", [rows, inner, columns, limbs], [bytes(left, 8 * rows * inner * limbs), bytes(right, 8 * inner * columns)],
          [bytes(out, 8 * rows * columns * limbs)]),
      factor: (rows, columns, matrix, pivots) => {
        const m = bytes(matrix, 8 * rows * columns);
        this.#run("factor", [rows, columns], [m], [m, bytes(pivots, 4 * columns)]);
      },
      grind: (state, lane, rounds, bits) => {
        const nonce = new Uint8Array(8);
        this.#run("grind", [lane, rounds, bits], [bytes(state, 200)], [nonce]);
        return new DataView(nonce.buffer).getBigInt64(0, true);
      },
    };
  }
}
