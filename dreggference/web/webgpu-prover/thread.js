// SPDX-License-Identifier: AGPL-3.0-or-later
// A thread of the prover's pool, as ../src/vault-thread.worker.ts for a module that also imports the GPU. The GPU belongs to the
// thread that proves: a pool's thread never calls it.
import { CTRL, SLOT, SLOT_STATE, releaseSlot, slotIndex, wasiImports } from "../src/wasi-threads.ts";

const none = () => { throw new Error("A pool's thread has no GPU."); };

self.onmessage = async ({ data: init }) => {
  const { control, slot } = init;
  let start;
  try {
    const imports = { ...wasiImports(init, `thread ${slot + 1}`), dregg_gpu: { code_and_tree: none, grind: none, multiply: none, factor: none } };
    start = (await WebAssembly.instantiate(init.module, imports)).exports.wasi_thread_start;
    self.postMessage({ ready: true });
  } catch (error) {
    return self.postMessage({ ready: false, message: error.message });
  }
  const state = slotIndex(slot, SLOT.STATE);
  for (;;) {
    const current = Atomics.load(control, state);
    if (current === SLOT_STATE.SHUTDOWN) return;
    if (current !== SLOT_STATE.START) {
      Atomics.wait(control, state, current);
      continue;
    }
    Atomics.store(control, state, SLOT_STATE.RUNNING);
    try {
      start(Atomics.load(control, slotIndex(slot, SLOT.TID)), Atomics.load(control, slotIndex(slot, SLOT.ARG)));
    } catch (error) {
      Atomics.store(control, CTRL.POISONED, 1);
      console.error(`Prover thread ${slot + 1} trapped:`, error);
    }
    releaseSlot(control, slot);
  }
};
