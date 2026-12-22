// SPDX-License-Identifier: AGPL-3.0-or-later
// The GPU's side: a worker that owns the WebGPU device and answers one job at a time out of a shared buffer. The prover's worker
// waits for it with `Atomics.wait` (bridge.js), so the prover, which is synchronous, needs no change. Nothing here can reach the
// network: the shaders come with the module, and the worker is given numbers and gives back numbers.
import keccak from "./shaders/keccak.wgsl";
import gf64 from "./shaders/gf64.wgsl";
import fft from "./shaders/gf64_lch_fft.wgsl";
import merkle from "./shaders/turboshake_merkle.wgsl";
import pow from "./shaders/pow_grind.wgsl";
import product from "./shaders/gf64_product.wgsl";
import eliminate from "./shaders/gf64_eliminate.wgsl";
import { DATA, H, STATUS } from "./mailbox.js";

const TILE_BITS = 10;
const SLOT = 256; // of the uniform buffer: the largest offset alignment there is
const { STORAGE, UNIFORM, COPY_SRC, COPY_DST, MAP_READ } = GPUBufferUsage;

async function open() {
  const adapter = await navigator.gpu?.requestAdapter({ powerPreference: "high-performance" });
  if (!adapter) throw new Error("This browser has no WebGPU adapter.");
  const { vendor, architecture, description, isFallbackAdapter } = adapter.info;
  if (isFallbackAdapter) throw new Error("The WebGPU adapter is a software one.");
  // The default limits are enough but for the largest codes' buffers.
  const { maxStorageBufferBindingSize, maxBufferSize } = adapter.limits;
  const device = await adapter.requestDevice({ requiredLimits: { maxStorageBufferBindingSize, maxBufferSize } });
  const pipeline = async (name, code, entryPoint, ...storage) => {
    const module = device.createShaderModule({ code, label: name });
    const bad = (await module.getCompilationInfo()).messages.filter((m) => m.type === "error");
    if (bad.length) throw new Error(bad.map((m) => `${name}:${m.lineNum}: ${m.message}`).join("\n"));
    const types = ["uniform", ...storage];
    const group = device.createBindGroupLayout({
      entries: types.map((type, binding) =>
        ({ binding, visibility: GPUShaderStage.COMPUTE, buffer: { type, hasDynamicOffset: binding === 0 } })),
    });
    const layout = device.createPipelineLayout({ bindGroupLayouts: [group] });
    return { group, run: await device.createComputePipelineAsync({ layout, compute: { module, entryPoint } }) };
  };
  const [IN, OUT] = ["read-only-storage", "storage"];
  const names = ["encode", "leaves", "parents", "search", "product", "first", "lead", "update"];
  const made = await Promise.all([
    pipeline("gf64_lch_fft", gf64 + fft, "encode", IN, IN, OUT),
    pipeline("turboshake_merkle", keccak + merkle, "leaves", IN, OUT),
    pipeline("turboshake_merkle", keccak + merkle, "parents", IN, OUT),
    pipeline("pow_grind", keccak + pow, "search", OUT),
    pipeline("gf64_product", gf64 + product, "product", IN, IN, OUT),
    pipeline("gf64_eliminate", gf64 + eliminate, "first", OUT, OUT, OUT),
    pipeline("gf64_eliminate", gf64 + eliminate, "lead", OUT, OUT, OUT),
    pipeline("gf64_eliminate", gf64 + eliminate, "update", OUT, OUT, OUT),
  ]);
  const pipelines = Object.fromEntries(names.map((name, i) => [name, made[i]]));
  return { device, adapter: { vendor, architecture, description }, ...pipelines, buffers: new Map() };
}

// A buffer of a role, kept from job to job and made again when a job needs a larger one.
function buffer(gpu, role, size, usage) {
  const kept = gpu.buffers.get(role);
  if (kept && kept.size >= size) return kept;
  kept?.destroy();
  const made = gpu.device.createBuffer({ label: role, size, usage });
  gpu.buffers.set(role, made);
  return made;
}

function bind(gpu, pipeline, uniform, uniformSize, ...storage) {
  return gpu.device.createBindGroup({
    layout: pipeline.group,
    entries: [{ buffer: uniform, size: uniformSize }, ...storage].map((resource, binding) => ({ binding, resource })),
  });
}

function dispatch(pass, pipeline, group, slot, groups) {
  pass.setPipeline(pipeline.run);
  pass.setBindGroup(0, group, [SLOT * slot]);
  // More than 65,535 groups go in rows; the shaders skip what is past the end.
  const x = Math.min(groups, 32768);
  pass.dispatchWorkgroups(x, Math.ceil(groups / x));
}

// Run `job`, with a validation, memory or internal error as its failure.
async function checked(device, job) {
  for (const scope of ["out-of-memory", "internal", "validation"]) device.pushErrorScope(scope);
  let result, failure;
  try { result = await job(); } catch (error) { failure = error; }
  const errors = await Promise.all([device.popErrorScope(), device.popErrorScope(), device.popErrorScope()]);
  const error = errors.find(Boolean) ?? failure;
  if (error) throw error;
  return result;
}

const flip = (bytes, { at, bit }) => { bytes[at % bytes.length] ^= 1 << bit; };

// Uniform words for each of up to `most` dispatches: `slot` lays one's words down and returns its place.
function uniforms(gpu, most) {
  const uniform = buffer(gpu, "uniform", most * SLOT, UNIFORM | COPY_DST);
  const table = new Uint32Array(most * SLOT / 4);
  let used = 0;
  const slot = (...words) => {
    table.set(words, used * SLOT / 4);
    return used++;
  };
  return { slot, uniform, write: () => gpu.device.queue.writeBuffer(uniform, 0, table, 0, used * SLOT / 4) };
}

async function codeAndTree(gpu, box, tamper) {
  const { device, encode, leaves, parents } = gpu;
  const head = new Uint32Array(box, 0, DATA / 4);
  const [given, columns, vars, domain, fiberBits, tree, digest] = head.subarray(H.ARGS, H.ARGS + 7);
  if (vars < TILE_BITS || vars > TILE_BITS + 9 || domain < vars || domain > 26 || columns < 1 || columns > 5 || tree > 255 ||
      ![4, 5, 6].includes(digest) || columns << fiberBits > 1024) throw new Error("A code of a shape this device does not make.");
  const coeffBytes = 8 * columns * given, twiddleBytes = 8 * 32 * vars;
  const codeBytes = 8 * columns * 2 ** domain, count = 2 ** (domain - fiberBits), nodeBytes = 2 * count * 48;

  const coeffs = buffer(gpu, "coefficients", coeffBytes, STORAGE | COPY_DST);
  const twiddles = buffer(gpu, "twiddles", twiddleBytes, STORAGE | COPY_DST);
  const code = buffer(gpu, "code", codeBytes, STORAGE | COPY_SRC | COPY_DST);
  const nodes = buffer(gpu, "tree", nodeBytes, STORAGE | COPY_SRC | COPY_DST);
  const reply = buffer(gpu, "reply", codeBytes + nodeBytes, MAP_READ | COPY_DST);
  if (tamper?.in === "coefficients") flip(new Uint8Array(box, DATA, coeffBytes), tamper);
  device.queue.writeBuffer(coeffs, 0, new Uint8Array(box, DATA, coeffBytes));
  device.queue.writeBuffer(twiddles, 0, new Uint8Array(box, DATA + coeffBytes, twiddleBytes));

  const { slot, uniform, write } = uniforms(gpu, 32);
  const encoder = device.createCommandEncoder();
  const pass = encoder.beginComputePass();
  const coder = bind(gpu, encode, uniform, 32, { buffer: coeffs, size: coeffBytes }, { buffer: twiddles, size: twiddleBytes }, { buffer: code, size: codeBytes });
  // The high layers in one pass of columns, then the last ten.
  const strided = vars - TILE_BITS;
  if (strided) dispatch(pass, encode, coder, slot(vars, columns, TILE_BITS, strided, 1, given), columns * 2 ** (domain - TILE_BITS));
  dispatch(pass, encode, coder, slot(vars, columns, 0, TILE_BITS, strided ? 0 : 1, given), columns * 2 ** (domain - TILE_BITS));
  const words = columns << fiberBits;
  const bound = [{ buffer: code, size: codeBytes }, { buffer: nodes, size: nodeBytes }];
  dispatch(pass, leaves, bind(gpu, leaves, uniform, 32, ...bound), slot(count, 0, words, digest, tree), Math.ceil(count / 64));
  const up = bind(gpu, parents, uniform, 32, ...bound);
  for (let level = 1, width = count / 2; width >= 1; level++, width /= 2)
    dispatch(pass, parents, up, slot(width, level, words, digest, tree), Math.ceil(width / 64));
  pass.end();
  encoder.copyBufferToBuffer(code, 0, reply, 0, codeBytes);
  encoder.copyBufferToBuffer(nodes, 0, reply, codeBytes, nodeBytes);
  // What was committed is secret.
  for (const b of [coeffs, code, nodes]) encoder.clearBuffer(b);
  write();
  await answer(gpu, encoder, reply, codeBytes + nodeBytes, (out) => {
    if (tamper?.in === "code") flip(out, tamper);
    // Node 1 is the root, 2 and 3 its children.
    if (tamper?.in === "tree") flip(out.subarray(codeBytes), tamper);
    new Uint8Array(box, DATA, out.length).set(out);
  });
}

// Submit, and read `size` bytes of `reply`, which are zeroed after.
async function answer(gpu, encoder, reply, size, read) {
  gpu.device.queue.submit([encoder.finish()]);
  await reply.mapAsync(GPUMapMode.READ, 0, size);
  read(new Uint8Array(reply.getMappedRange(0, size)));
  reply.unmap();
  const wipe = gpu.device.createCommandEncoder();
  wipe.clearBuffer(reply, 0, size);
  gpu.device.queue.submit([wipe.finish()]);
}

async function grind(gpu, box) {
  const { device, search } = gpu;
  const head = new Uint32Array(box, 0, DATA / 4);
  const [lane, rounds, bits] = head.subarray(H.ARGS, H.ARGS + 3);
  // A run holds a hit with probability 1 - e^-2 or more; an offset past the last one says there is none.
  const run = 2 ** Math.min(24, Math.max(16, bits + 1)), none = 0xffffffff;
  const uniform = buffer(gpu, "uniform", 32 * SLOT, UNIFORM | COPY_DST);
  const best = buffer(gpu, "best", 4, STORAGE | COPY_SRC | COPY_DST);
  const reply = buffer(gpu, "best reply", 4, MAP_READ | COPY_DST);
  const words = new Uint32Array(60);
  words.set(new Uint32Array(box, DATA, 50));
  words.set([bits >= 32 ? none : 2 ** bits - 1, bits > 32 ? 2 ** (bits - 32) - 1 : 0, lane, rounds], 54);
  const group = bind(gpu, search, uniform, 240, { buffer: best, size: 4 });
  for (let from = 0; ; from += run) {
    if (from >= 2 ** 48) throw new Error("No nonce.");
    words.set([from % 2 ** 32, Math.floor(from / 2 ** 32)], 52);
    device.queue.writeBuffer(uniform, 0, words);
    device.queue.writeBuffer(best, 0, new Uint32Array([none]));
    const encoder = device.createCommandEncoder();
    const pass = encoder.beginComputePass();
    dispatch(pass, search, group, 0, run / 1024);
    pass.end();
    encoder.copyBufferToBuffer(best, 0, reply, 0, 4);
    let offset = none;
    await answer(gpu, encoder, reply, 4, (out) => { offset = new DataView(out.buffer, out.byteOffset, 4).getUint32(0, true); });
    if (offset !== none) {
      new BigUint64Array(box, DATA, 1)[0] = BigInt(from) + BigInt(offset);
      return;
    }
  }
}

async function multiply(gpu, box, tamper) {
  const { device, product } = gpu;
  const [rows, inner, columns, limbs] = new Uint32Array(box, 4 * H.ARGS, 4);
  const sizes = [8 * rows * inner * limbs, 8 * inner * columns, 8 * rows * columns * limbs];
  const [left, right] = [buffer(gpu, "left", sizes[0], STORAGE | COPY_DST), buffer(gpu, "right", sizes[1], STORAGE | COPY_DST)];
  const out = buffer(gpu, "product", sizes[2], STORAGE | COPY_SRC);
  const reply = buffer(gpu, "reply", sizes[2], MAP_READ | COPY_DST);
  device.queue.writeBuffer(left, 0, new Uint8Array(box, DATA, sizes[0]));
  device.queue.writeBuffer(right, 0, new Uint8Array(box, DATA + sizes[0], sizes[1]));
  const { slot, uniform, write } = uniforms(gpu, 1);
  const encoder = device.createCommandEncoder();
  const pass = encoder.beginComputePass();
  const group = bind(gpu, product, uniform, 16, ...[left, right, out].map((buffer, i) => ({ buffer, size: sizes[i] })));
  dispatch(pass, product, group, slot(rows, inner, columns, limbs), Math.ceil(rows * columns * limbs / 64));
  pass.end();
  encoder.copyBufferToBuffer(out, 0, reply, 0, sizes[2]);
  write();
  await answer(gpu, encoder, reply, sizes[2], (bytes) => {
    if (tamper?.in === "product") flip(bytes, tamper);
    new Uint8Array(box, DATA, bytes.length).set(bytes);
  });
}

async function factor(gpu, box, tamper) {
  const { device, first, lead, update } = gpu;
  const [rows, columns] = new Uint32Array(box, 4 * H.ARGS, 2);
  if (rows > 65535 || columns > 4096) throw new Error("A matrix of a shape this device does not factor.");
  const matrixBytes = 8 * rows * columns, pivotBytes = 4 * columns, stateBytes = pivotBytes + 4 * rows;
  const matrix = buffer(gpu, "matrix", matrixBytes, STORAGE | COPY_SRC | COPY_DST);
  const row = buffer(gpu, "pivot row", 8 * (columns + 1), STORAGE);
  const state = buffer(gpu, "pivots", stateBytes, STORAGE | COPY_SRC | COPY_DST);
  const reply = buffer(gpu, "reply", matrixBytes + pivotBytes, MAP_READ | COPY_DST);
  device.queue.writeBuffer(matrix, 0, new Uint8Array(box, DATA, matrixBytes));
  device.queue.writeBuffer(state, 0, new Uint32Array(columns + rows).fill(0xffffffff, 0, columns));
  const { slot, uniform, write } = uniforms(gpu, columns);
  const encoder = device.createCommandEncoder();
  const pass = encoder.beginComputePass();
  const bound = [{ buffer: matrix, size: matrixBytes }, { buffer: row, size: 8 * (columns + 1) }, { buffer: state, size: stateBytes }];
  const [begin, take, clear] = [first, lead, update].map((p) => bind(gpu, p, uniform, 16, ...bound));
  for (let c = 0; c < columns; c++) {
    const at = slot(rows, columns, c);
    if (c === 0) dispatch(pass, first, begin, at, Math.ceil(rows / 64));
    dispatch(pass, lead, take, at, 1);
    dispatch(pass, update, clear, at, rows);
  }
  pass.end();
  encoder.copyBufferToBuffer(matrix, 0, reply, 0, matrixBytes);
  encoder.copyBufferToBuffer(state, 0, reply, matrixBytes, pivotBytes);
  write();
  await answer(gpu, encoder, reply, matrixBytes + pivotBytes, (bytes) => {
    if (tamper?.in === "factors") flip(bytes, tamper);
    new Uint8Array(box, DATA, bytes.length).set(bytes);
  });
}

const jobs = { code: codeAndTree, grind, multiply, factor };

open().then((gpu) => {
  let lost;
  gpu.device.lost.then((info) => { lost = `The GPU was lost: ${info.message || info.reason}`; });
  self.onmessage = async ({ data }) => {
    if (data.close) {
      gpu.device.destroy();
      return self.close();
    }
    const { job, box, tamper } = data;
    const head = new Int32Array(box, 0, DATA / 4);
    const began = performance.now();
    let status = STATUS.DONE;
    try {
      if (lost) throw new Error(lost);
      await checked(gpu.device, () => jobs[job](gpu, box, tamper));
    } catch (error) {
      status = STATUS.FAILED;
      // The job may have left the table in them.
      for (const b of gpu.buffers.values()) b.destroy();
      gpu.buffers.clear();
      const text = new TextEncoder().encode(String(lost ?? error.message ?? error)).subarray(0, DATA - 4 * H.TEXT);
      new Uint8Array(box, 4 * H.TEXT, text.length).set(text);
      head[H.TEXT_BYTES] = text.length;
    }
    head[H.MICROS] = Math.round(1000 * (performance.now() - began));
    Atomics.store(head, H.STATUS, status);
    Atomics.notify(head, H.STATUS);
  };
  self.postMessage({ ready: true, adapter: gpu.adapter });
}).catch((error) => self.postMessage({ ready: false, message: error.message }));
