// Host side of the `wasm32-wasip1-threads` vault: the WASI preview-1 calls its Rust standard
// library makes (clocks, randomness, environment, stdio, no files), and `wasi.thread-spawn` over a
// fixed pool of pre-started workers.
//
// A Worker created by a thread that then blocks may not start until that thread yields, and every
// prover thread blocks (joins, futex waits). So the pool is started before the first call into the
// module, and spawning a thread never involves an event loop: the spawner claims an idle slot in a
// shared control block and wakes the worker parked on it with `Atomics.notify`. When the thread
// returns, the worker marks its slot idle and parks again; the same instance serves the next
// thread, since `wasi_thread_start` sets the stack pointer and TLS base from its argument.

/** Control block layout (`Int32Array` over a `SharedArrayBuffer`). */
export const CTRL = {
  NEXT_TID: 0,
  /** Threads running now; the high-water mark of that; a slot went idle (wake-up counter). */
  LIVE: 1,
  HIGH_WATER: 2,
  IDLE_EPOCH: 3,
  /** Non-zero once a thread trapped: the module's state can no longer be trusted. */
  POISONED: 4,
  SLOTS: 8,
  SLOT_INTS: 4,
} as const;

export const SLOT = { STATE: 0, TID: 1, ARG: 2 } as const;
export const SLOT_STATE = { IDLE: 0, CLAIMED: 1, START: 2, RUNNING: 3, SHUTDOWN: 4 } as const;

export function controlInts(workers: number): number {
  return CTRL.SLOTS + workers * CTRL.SLOT_INTS;
}

export function slotIndex(slot: number, field: number): number {
  return CTRL.SLOTS + slot * CTRL.SLOT_INTS + field;
}

/** Everything a thread needs to instantiate the module on the shared memory. */
export interface ThreadHostInit {
  module: WebAssembly.Module;
  memory: WebAssembly.Memory;
  control: Int32Array;
  workers: number;
  env: string[];
}

const ERRNO = { SUCCESS: 0, AGAIN: 6, BADF: 8, NOTCAPABLE: 76 } as const;
const SPAWN_WAIT_MS = 5_000;

class WasiExit extends Error {
  constructor(readonly code: number) {
    super(`The vault module exited with code ${code}.`);
  }
}

/** Find an idle worker, hand it `(tid, arg)`, and wake it; a negative errno when none frees up. */
function spawnThread(control: Int32Array, workers: number, arg: number): number {
  const deadline = performance.now() + SPAWN_WAIT_MS;
  for (;;) {
    const epoch = Atomics.load(control, CTRL.IDLE_EPOCH);
    for (let slot = 0; slot < workers; slot += 1) {
      const state = slotIndex(slot, SLOT.STATE);
      if (Atomics.compareExchange(control, state, SLOT_STATE.IDLE, SLOT_STATE.CLAIMED) !== SLOT_STATE.IDLE) continue;
      const tid = (Atomics.add(control, CTRL.NEXT_TID, 1) % 0x1fff_ffff) + 1;
      Atomics.store(control, slotIndex(slot, SLOT.TID), tid);
      Atomics.store(control, slotIndex(slot, SLOT.ARG), arg);
      const live = Atomics.add(control, CTRL.LIVE, 1) + 1;
      for (let high = Atomics.load(control, CTRL.HIGH_WATER); live > high; high = Atomics.load(control, CTRL.HIGH_WATER)) {
        if (Atomics.compareExchange(control, CTRL.HIGH_WATER, high, live) === high) break;
      }
      Atomics.store(control, state, SLOT_STATE.START);
      Atomics.notify(control, state, 1);
      return tid;
    }
    const remaining = deadline - performance.now();
    if (remaining <= 0) return -ERRNO.AGAIN;
    // Every caller is a worker, where blocking is allowed; a slot going idle bumps the epoch.
    Atomics.wait(control, CTRL.IDLE_EPOCH, epoch, Math.min(remaining, 50));
  }
}

/** Mark a thread's slot idle again and wake any spawner waiting for one. */
export function releaseSlot(control: Int32Array, slot: number): void {
  Atomics.sub(control, CTRL.LIVE, 1);
  Atomics.store(control, slotIndex(slot, SLOT.STATE), SLOT_STATE.IDLE);
  Atomics.add(control, CTRL.IDLE_EPOCH, 1);
  Atomics.notify(control, CTRL.IDLE_EPOCH);
}

/** Read the shared memory the module imports: `(initial, maximum)` pages. */
export function importedMemoryLimits(bytes: Uint8Array): { initial: number; maximum: number } {
  let offset = 8;
  const leb = (): number => {
    let result = 0;
    let shift = 0;
    for (;;) {
      const byte = bytes[offset++];
      if (byte === undefined) throw new Error("Truncated vault module.");
      result += (byte & 0x7f) * 2 ** shift;
      if ((byte & 0x80) === 0) return result;
      shift += 7;
    }
  };
  const skipName = (): void => {
    const length = leb();
    offset += length;
  };
  const skipLimits = (): void => {
    const flags = bytes[offset++]!;
    leb();
    if (flags & 1) leb();
  };
  while (offset < bytes.length) {
    const id = bytes[offset++];
    const size = leb();
    const end = offset + size;
    if (id === 2) {
      for (let count = leb(); count > 0; count -= 1) {
        skipName();
        skipName();
        const kind = bytes[offset++];
        if (kind === 0x00) leb();
        else if (kind === 0x01) { offset += 1; skipLimits(); }
        else if (kind === 0x02) {
          const flags = bytes[offset++]!;
          const initial = leb();
          if ((flags & 1) === 0 || (flags & 2) === 0) throw new Error("The threaded vault must import a bounded shared memory.");
          return { initial, maximum: leb() };
        } else if (kind === 0x03) offset += 2;
        else if (kind === 0x04) { offset += 1; leb(); }
        else throw new Error(`Unknown import kind ${kind} in the vault module.`);
      }
    }
    offset = end;
  }
  throw new Error("The threaded vault module imports no memory.");
}

/** WASI preview-1 and `wasi.thread-spawn` imports for one instance on the shared memory. */
export function wasiImports(host: ThreadHostInit, label: string): WebAssembly.Imports {
  const { memory, control, workers } = host;
  const env = host.env.map((entry) => new TextEncoder().encode(`${entry}\0`));
  const view = (): DataView => new DataView(memory.buffer);
  const bytesAt = (pointer: number, length: number): Uint8Array => new Uint8Array(memory.buffer, pointer, length);
  const lines = new Map<number, string>();
  const decoder = new TextDecoder();

  const flush = (fd: number, text: string): void => {
    const pending = (lines.get(fd) ?? "") + text;
    const parts = pending.split("\n");
    lines.set(fd, parts.pop() ?? "");
    for (const line of parts) {
      if (fd === 2) console.error(`[vault ${label}] ${line}`);
      else console.info(`[vault ${label}] ${line}`);
    }
  };

  return {
    env: { memory },
    wasi: {
      "thread-spawn": (arg: number): number => spawnThread(control, workers, arg),
    },
    wasi_snapshot_preview1: {
      random_get(pointer: number, length: number): number {
        // `getRandomValues` refuses views of shared memory: fill a private buffer, then copy.
        for (let done = 0; done < length; done += 65_536) {
          const chunk = crypto.getRandomValues(new Uint8Array(Math.min(65_536, length - done)));
          bytesAt(pointer + done, chunk.length).set(chunk);
        }
        return ERRNO.SUCCESS;
      },
      environ_sizes_get(countPointer: number, sizePointer: number): number {
        const v = view();
        v.setUint32(countPointer, env.length, true);
        v.setUint32(sizePointer, env.reduce((sum, entry) => sum + entry.length, 0), true);
        return ERRNO.SUCCESS;
      },
      environ_get(environPointer: number, bufferPointer: number): number {
        const v = view();
        let cursor = bufferPointer;
        env.forEach((entry, index) => {
          v.setUint32(environPointer + index * 4, cursor, true);
          bytesAt(cursor, entry.length).set(entry);
          cursor += entry.length;
        });
        return ERRNO.SUCCESS;
      },
      clock_time_get(id: number, _precision: bigint, timePointer: number): number {
        // Realtime (0) from the wall clock; the monotonic clocks from the shared time origin, so
        // instants taken on different threads compare.
        const ms = id === 0 ? Date.now() : performance.timeOrigin + performance.now();
        view().setBigUint64(timePointer, BigInt(Math.round(ms * 1_000_000)), true);
        return ERRNO.SUCCESS;
      },
      fd_write(fd: number, iovs: number, iovsLength: number, writtenPointer: number): number {
        if (fd !== 1 && fd !== 2) return ERRNO.BADF;
        const v = view();
        let written = 0;
        let text = "";
        for (let index = 0; index < iovsLength; index += 1) {
          const base = v.getUint32(iovs + index * 8, true);
          const length = v.getUint32(iovs + index * 8 + 4, true);
          text += decoder.decode(bytesAt(base, length).slice(), { stream: true });
          written += length;
        }
        flush(fd, text);
        v.setUint32(writtenPointer, written, true);
        return ERRNO.SUCCESS;
      },
      fd_read(fd: number, _iovs: number, _iovsLength: number, readPointer: number): number {
        if (fd !== 0) return ERRNO.BADF;
        view().setUint32(readPointer, 0, true);
        return ERRNO.SUCCESS;
      },
      fd_fdstat_get(fd: number, statPointer: number): number {
        if (fd > 2) return ERRNO.BADF;
        const v = view();
        v.setUint8(statPointer, 2); // character device
        v.setUint16(statPointer + 2, 0, true);
        v.setBigUint64(statPointer + 8, 0xffff_ffffn, true);
        v.setBigUint64(statPointer + 16, 0xffff_ffffn, true);
        return ERRNO.SUCCESS;
      },
      fd_close: (fd: number): number => (fd > 2 ? ERRNO.BADF : ERRNO.SUCCESS),
      fd_prestat_get: (): number => ERRNO.BADF,
      fd_prestat_dir_name: (): number => ERRNO.BADF,
      path_open: (): number => ERRNO.NOTCAPABLE,
      sched_yield: (): number => ERRNO.SUCCESS,
      proc_exit(code: number): never {
        throw new WasiExit(code);
      },
    },
  };
}
