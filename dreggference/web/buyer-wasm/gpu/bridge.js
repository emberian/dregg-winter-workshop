// A synchronous WASI import cannot await GPUBuffer.mapAsync. Keep the
// asynchronous device in another worker with a private, reusable mailbox.
export async function localAdjoint() {
  const worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
  let deadline, data;
  try {
    const vendor = await new Promise((resolve, reject) => {
      deadline = setTimeout(() => reject(new Error("WebGPU initialization timed out.")), 30000);
      worker.onerror = event => {
        // Handle this locally. Bubbling a startup error to the WASI worker
        // would abort the CPU fallback before it can run.
        event.preventDefault();
        reject(new Error("WebGPU worker could not start."));
      };
      worker.onmessage = ({ data }) => data.ok ? resolve(data.vendor) : reject(new Error(data.message));
    });
    function gpu(memory, k, n, w, a, p, o) {
      const slots = Math.ceil(n / 2048) * 2048;
      const polySize = (8 + Math.ceil(k / 2048)) * 2048 * 8;
      const at = 4 + k * n, probe = at + polySize, dst = probe + slots * 16;
      const bytes = dst + slots * 34 * 8;
      if (k < 2048 || k > 32768 || n < 1 || n > 32768 || k * n > (64 << 20)) return -1;
      if (!data || data.byteLength < bytes) {
        const pages = Math.ceil(bytes / 65536);
        data = typeof SharedArrayBuffer === "function" ? new SharedArrayBuffer(bytes)
          : new WebAssembly.Memory({ initial: pages, maximum: pages, shared: true }).buffer;
      }
      const payload = new Uint8Array(data, 0, bytes);
      const flag = new Int32Array(data, 0, 1);
      try {
        Atomics.store(flag, 0, 0);
        payload.set(new Uint8Array(memory, w, k * n), 4);
        payload.set(new Uint8Array(memory, a, polySize), at);
        payload.set(new Uint8Array(memory, p, slots * 16), probe);
        worker.postMessage({ data, k, n, bytes });
        Atomics.wait(flag, 0, 0, 90000);
        if (Atomics.load(flag, 0) !== 1) {
          worker.terminate();
          return -1;
        }
        new Uint8Array(memory, o, bytes - dst).set(payload.subarray(dst));
        return 0;
      } finally {
        payload.fill(0);
      }
    }
    return { vendor, gpu, close: () => worker.terminate() };
  } catch (e) {
    worker.terminate();
    throw e;
  } finally {
    clearTimeout(deadline);
  }
}
