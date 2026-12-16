import { replay } from "./replay-proof";

self.onmessage = async ({data, ports}) => {
  const reply = ports[0]!;
  try {
    const { wasm, receipt, vk, proof } = data;
    reply.postMessage({ code: await replay(wasm, receipt, vk, proof) });
  } catch (e) {
    reply.postMessage({ error: String(e) });
  } finally {
    reply.close();
  }
};
