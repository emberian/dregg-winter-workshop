// SPDX-License-Identifier: AGPL-3.0-or-later
// The GPU's worker (`webgpu-prover/device.js`) with its calls timed: what is written to the device, what its passes take by its own clock, and the wait for an answer.
const now = () => performance.timeOrigin + performance.now(), said = new BroadcastChannel("spend-phases-gpu");
let job;
self.addEventListener("message", ({ data }) => { if (data.job) job = { job: data.job, at: now(), writes: 0, written: 0, read: 0, wait: 0, passes: [] }; });

const { requestDevice } = GPUAdapter.prototype, { writeBuffer, submit } = GPUQueue.prototype, { beginComputePass, finish } = GPUCommandEncoder.prototype, { mapAsync } = GPUBuffer.prototype;
let set, resolved, reply, used = 0;
GPUAdapter.prototype.requestDevice = async function (d) {
  const stamps = this.features.has("timestamp-query"), device = await requestDevice.call(this, { ...d, requiredFeatures: stamps ? ["timestamp-query"] : [] });
  if (stamps) {
    set = device.createQuerySet({ type: "timestamp", count: 2 });
    resolved = device.createBuffer({ size: 16, usage: GPUBufferUsage.QUERY_RESOLVE | GPUBufferUsage.COPY_SRC });
    reply = device.createBuffer({ size: 16, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
  }
  return device;
};
GPUQueue.prototype.writeBuffer = function (...a) {
  const t = now(); writeBuffer.apply(this, a);
  if (job) { job.writes += now() - t; job.written += a[4] !== undefined ? a[4] * (a[2].BYTES_PER_ELEMENT ?? 1) : a[2].byteLength; }
};
GPUCommandEncoder.prototype.beginComputePass = function () {
  if (!set) return beginComputePass.call(this);
  used = 1;
  return beginComputePass.call(this, { timestampWrites: { querySet: set, beginningOfPassWriteIndex: 0, endOfPassWriteIndex: 1 } });
};
GPUCommandEncoder.prototype.finish = function (...a) {
  if (used === 1) { this.resolveQuerySet(set, 0, 2, resolved, 0); this.copyBufferToBuffer(resolved, 0, reply, 0, 16); used = 2; }
  return finish.apply(this, a);
};
let submitted = 0;
GPUQueue.prototype.submit = function (...a) { submitted = now(); return submit.apply(this, a); };
GPUBuffer.prototype.mapAsync = async function (...a) {
  await mapAsync.apply(this, a);
  const mine = job, waited = now() - submitted;
  mine.wait += waited; mine.read += a[2] ?? 0;
  if (used === 2) {
    used = 0;
    await mapAsync.call(reply, GPUMapMode.READ);
    const [from, to] = new BigUint64Array(reply.getMappedRange());
    mine.passes.push(Number(to - from) / 1e6);
    reply.unmap();
  }
  said.postMessage(mine);
};
import("../../webgpu-prover/device.js");
