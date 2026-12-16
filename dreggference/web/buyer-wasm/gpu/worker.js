// Nested, buyer-local worker. The outer WASI worker blocks until an entire
// contraction succeeds. This worker never accesses DPW or any network API.
import code from "./adjoint.wgsl?raw";

const N = 2048, batch = 4, steps = 64;
const stages = ["prepare", "columns", "rows", "chain"];

function twiddles() {
  const q = (1n << 58n) - (9n << 28n) + 1n;
  // Same primitive 4096-th root selected by Rust NttQ::new.
  const psi = 185928891928916190n;
  let x = (1n << 60n) % q;
  const powers = [];
  for (let i = 0; i < 2 * N; i++) {
    powers.push([Number(x & 0x3fffffffn), Number(x >> 30n)]);
    x = x * psi % q;
  }
  const table = new Uint32Array((2 * N + N/2) * 2);
  for (let i = 0; i < N; i++) {
    let index = 0;
    for (let j = 0; j < 11; j++) index = 2 * index + ((i >> j) & 1);
    table.set(powers[index], 2 * i);
    table.set(powers[(2 * N - index) % (2 * N)], 2 * (N + i));
  }
  for (let k = 0, h = 1; k < N/2; k++, h = (h * 3277) % (2 * N)) {
    table[2 * (2 * N + k)] = h;
  }
  return table;
}

async function initialize() {
  const adapter = await navigator.gpu?.requestAdapter();
  if (!adapter || adapter.info?.isFallbackAdapter) throw new Error("No hardware WebGPU adapter.");
  const device = await adapter.requestDevice();
  const module = device.createShaderModule({ code });
  const group = device.createBindGroupLayout({
    entries: ["uniform", "read-only-storage", "storage", "storage", "storage", "storage", "read-only-storage"]
      .map((type, binding) => ({ binding, visibility: GPUShaderStage.COMPUTE,
        buffer: { type, hasDynamicOffset: binding === 0 } })),
  });
  const layout = device.createPipelineLayout({ bindGroupLayouts: [group] });
  const pipelines = await Promise.all(stages.map(entryPoint =>
    device.createComputePipelineAsync({ layout, compute: { module, entryPoint } })));
  const tw = twiddles();
  const table = device.createBuffer({ size: tw.byteLength, usage: GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST });
  device.queue.writeBuffer(table, 0, tw);
  return { device, group, pipelines, table, vendor: adapter.info?.vendor };
}

async function contract(gpu, packet) {
  const { device, group, pipelines, table } = gpu;
  const { k, n, data } = packet;
  const blocks = Math.ceil(n / N);
  const polys = 8 + Math.ceil(k / N);
  const dstBytes = 34 * blocks * N * 8;
  const read = 4 + k * n, probe = read + polys * N * 8, dst = probe + 2 * blocks * N * 8;
  if (packet.bytes !== dst + dstBytes || k * n > (64 << 20) || blocks > 16) throw new Error("Bad shape.");
  const allocated = [];
  function buffer(size, usage) {
    const b = device.createBuffer({ size, usage });
    allocated.push(b);
    return b;
  }
  function input(start, end) {
    const b = buffer(end-start, GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST);
    device.queue.writeBuffer(b, 0, new Uint8Array(data, start, end-start));
    return b;
  }
  device.pushErrorScope("out-of-memory");
  device.pushErrorScope("internal");
  device.pushErrorScope("validation");
  try {
    const slices = Math.ceil(blocks / batch) * (N / 2 / steps);
    const jobs = new Uint32Array(slices * 64);
    const uniform = buffer(jobs.byteLength, GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST);
    const weights = input(4, read);
    const keys = input(read, probe);
    const probes = input(probe, dst);
    const scratch = buffer(Math.min(batch, blocks) * N * N * 8, GPUBufferUsage.STORAGE);
    const result = buffer(dstBytes, GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_SRC | GPUBufferUsage.COPY_DST);
    const reply = buffer(dstBytes, GPUBufferUsage.MAP_READ | GPUBufferUsage.COPY_DST);
    const bindings = device.createBindGroup({
      layout: group,
      entries: [uniform, weights, keys, probes, scratch, result, table].map((b, binding) =>
        ({ binding, resource: { buffer: b, size: binding === 0 ? 24 : b.size } })),
    });
    const encoder = device.createCommandEncoder();
    const pass = encoder.beginComputePass();
    let index = 0;
    function dispatch(stage, count) {
      pass.setPipeline(pipelines[stage]);
      pass.setBindGroup(0, bindings, [256 * index]);
      pass.dispatchWorkgroups(count);
    }
    dispatch(0, polys);
    for (let first = 0; first < blocks; first += batch) {
      const count = Math.min(batch, blocks-first);
      dispatch(1, count * N);
      dispatch(2, count * N);
      for (let hi = N/2; hi > 0; hi -= steps) {
        jobs.set([k, n, blocks, first, hi, hi-steps], index * 64);
        dispatch(3, count * 2);
        index++;
      }
    }
    pass.end();
    encoder.copyBufferToBuffer(result, 0, reply, 0, dstBytes);
    encoder.clearBuffer(probes);
    encoder.clearBuffer(result);
    device.queue.writeBuffer(uniform, 0, jobs);
    device.queue.submit([encoder.finish()]);
    const errors = await Promise.all([device.popErrorScope(), device.popErrorScope(), device.popErrorScope()]);
    for (const error of errors) if (error) throw error;
    await reply.mapAsync(GPUMapMode.READ);
    new Uint8Array(data, dst, dstBytes).set(new Uint8Array(reply.getMappedRange()));
    reply.unmap();
  } finally {
    for (const b of allocated) b.destroy();
  }
}

initialize().then(gpu => {
  self.onmessage = async ({ data }) => {
    const flag = new Int32Array(data.data, 0, 1);
    let result = -1;
    try {
      await contract(gpu, data);
      result = 1;
    } catch {
      // Only a status code crosses the local boundary on device failure.
    } finally {
      Atomics.store(flag, 0, result);
      Atomics.notify(flag, 0);
    }
  };
  self.postMessage({ ok: true, vendor: gpu.vendor });
}).catch(error => self.postMessage({ ok: false, message: error.message }));
