// One prover thread of the multi-threaded vault: instantiate the module on the shared memory,
// report ready, then park on this worker's control slot and run each thread handed to it. The
// worker never returns to its event loop after that; the vault worker terminating ends it.

import { CTRL, SLOT, SLOT_STATE, type ThreadHostInit, releaseSlot, slotIndex, wasiImports } from "./wasi-threads";

interface ThreadInit extends ThreadHostInit {
  slot: number;
}

type ThreadStart = (tid: number, arg: number) => void;

const scope = self as unknown as {
  onmessage: ((event: MessageEvent<ThreadInit>) => void) | null;
  postMessage(message: unknown): void;
};

scope.onmessage = (event) => {
  const init = event.data;
  const { control, slot } = init;
  let start: ThreadStart;
  try {
    const instance = new WebAssembly.Instance(init.module, wasiImports(init, `thread ${slot + 1}`));
    const exported = instance.exports.wasi_thread_start;
    if (typeof exported !== "function") throw new Error("The threaded vault does not export wasi_thread_start.");
    start = exported as ThreadStart;
  } catch (error) {
    scope.postMessage({ ready: false, message: error instanceof Error ? error.message : String(error) });
    return;
  }
  scope.postMessage({ ready: true });

  const state = slotIndex(slot, SLOT.STATE);
  for (;;) {
    const current = Atomics.load(control, state);
    if (current === SLOT_STATE.SHUTDOWN) return;
    if (current !== SLOT_STATE.START) {
      Atomics.wait(control, state, current);
      continue;
    }
    const tid = Atomics.load(control, slotIndex(slot, SLOT.TID));
    const arg = Atomics.load(control, slotIndex(slot, SLOT.ARG));
    Atomics.store(control, state, SLOT_STATE.RUNNING);
    try {
      start(tid, arg);
    } catch (error) {
      // A trap leaves locks and allocator state wherever the thread stopped.
      Atomics.store(control, CTRL.POISONED, 1);
      console.error(`Vault prover thread ${tid} trapped:`, error);
    }
    releaseSlot(control, slot);
  }
};
