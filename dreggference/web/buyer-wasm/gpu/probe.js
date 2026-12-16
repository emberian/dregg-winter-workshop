import { BuyerFiles, runBuyer } from "../../src/buyer/runtime.wasi.ts";
import { localAdjoint } from "./bridge.js";

self.onmessage = async ({ data: { wasm, model, layers } }) => {
  const files = new BuyerFiles(model);
  const full = layers[0] === "--prepare";
  const tamper = layers[0] === "--tamper";
  const start = performance.now();
  let helper;
  try {
    helper = await localAdjoint();
    console.log("GPU adapter", helper.vendor);
    let calls = 0, gpuTime = 0, peak = 0;
    files.setPrompt("The capital of France is");
    const args = full ? ["confidential-buyer", "prepare", "/prompt"] : ["probe", ...(tamper ? ["1"] : layers)];
    try {
      runBuyer(wasm, {
        args, files, env: { DREGG_BONSAI_2B_GGUF: "/model", PRIVATE_SKETCH_DIR: "/sketch", DREGG_WEBGPU: "1" },
        stdout(data) { console.log(new TextDecoder().decode(data).trim()); },
        progress() {},
        gpu(memory, ...parameters) {
          const before = performance.now();
          const status = helper.gpu(memory, ...parameters);
          const ms = performance.now() - before;
          if (status !== 0) throw new Error("GPU call failed");
          calls++;
          gpuTime += ms;
          peak = Math.max(peak, memory.byteLength);
          // Flip one canonical low bit in a private contraction. The CPU
          // runs independently with the original probes in the WASM guest.
          if (tamper) new Uint8Array(memory, parameters[5] + 2 * 2048 * 8, 1)[0] ^= 1;
          if (!full) console.log("GPU ms", ms.toFixed(1));
          else if (calls % 12 === 0) console.log("prepared", calls, "elapsed ms", (performance.now() - start).toFixed());
          return status;
        },
      });
      if (tamper) throw new Error("Accepted corrupted contraction");
    } catch (err) {
      if (!tamper || calls !== 1 || !err.message.includes("GPU/CPU disagreement") ||
          !err.message.includes("Weight")) throw err;
      console.log("CPU audit refused a one-bit contraction change");
    }
    if (full) {
      const memos = [...files.entries.keys()].filter(path => path.startsWith("/sketch/registration-"));
      const packed = files.entries.get("/sketch/packed")?.size;
      if (calls !== 96 || memos.length !== 96 || packed !== 43786990) throw new Error("Incomplete GPU preparation");
      console.log("DRGSKT04 bytes", packed, "registration files", memos.length);
    } else if (calls !== args.length - 1) throw new Error("Unexpected number of GPU calls");
    console.log("total ms", (performance.now()-start).toFixed(1), "GPU ms", gpuTime.toFixed(1),
                "WASM MiB at GPU calls", (peak / 2**20).toFixed(1));
    self.postMessage(true);
  } catch (e) {
    self.postMessage(e.message);
  } finally {
    files.clear(false);
    helper?.close();
  }
};
