// WASI preview 1 subset for the single-threaded buyer CLI. No host paths,
// network access or ambient environment. Guest files live for one invocation
// except /sketch, which lives in RAM across invocations in this Worker.
import type { BuyerProgress, CheckpointPart } from "./runtime";

declare const FileReaderSync: new () => { readAsArrayBuffer(blob: Blob): ArrayBuffer };
const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8", { fatal: true });
const BADF = 8, EXIST = 20, INVAL = 28, ISDIR = 31, NOENT = 44, NOTDIR = 54, NOTCAPABLE = 76;
const DIRECTORY = 3, FILE = 4, CHARACTER = 2;
const CREATE = 1, OPEN_DIR = 2, EXCLUSIVE = 4, TRUNCATE = 8;
const MAX_FILE = 128 * 1024 * 1024;

class Entry {
  bytes: Uint8Array;
  size: number;
  constructor(readonly type: number, source?: File | Uint8Array, readonly readOnly = false) {
    this.bytes = source instanceof Uint8Array ? source : new Uint8Array();
    if (source && !(source instanceof Uint8Array)) this.model = source;
    this.size = this.model?.size ?? this.bytes.length;
  }
  readonly model?: File;

  read(at: number, dest: Uint8Array, progress: Host["progress"]): number {
    const count = Math.max(0, Math.min(this.size - at, dest.length));
    if (this.model) {
      const reader = new FileReaderSync();
      // Rust's fs::read can request the entire GGUF in one call. Avoid a
      // second model-size allocation while still allowing a single read.
      for (let pos = 0; pos < count; pos += 4 << 20) {
        const end = Math.min(pos + (4 << 20), count);
        const chunk = reader.readAsArrayBuffer(this.model.slice(at + pos, at + end));
        if (chunk.byteLength !== end - pos) throw new Error("The selected model file changed.");
        dest.set(new Uint8Array(chunk), pos);
        progress({ phase: "model", bytes: at + end });
      }
    } else dest.set(this.bytes.subarray(at, at + count));
    return count;
  }

  resize(size: number): void {
    if (size > MAX_FILE || this.readOnly) throw new Error("Invalid buyer file size or access.");
    if (size > this.bytes.length) {
      const next = new Uint8Array(Math.min(MAX_FILE, Math.max(size, this.bytes.length * 2, 256)));
      next.set(this.bytes.subarray(0, this.size));
      this.bytes.fill(0);
      this.bytes = next;
    } else if (size < this.size) this.bytes.fill(0, size, this.size);
    this.size = size;
  }
}

export class BuyerFiles {
  readonly entries = new Map<string, Entry>();
  constructor(model: File | Uint8Array) {
    this.entries.set("/", new Entry(DIRECTORY));
    this.entries.set("/model", new Entry(FILE, model, true));
    this.entries.set("/sketch", new Entry(DIRECTORY));
  }
  setPrompt(text: string): void {
    const bytes = encoder.encode(text);
    if (!bytes.length || bytes.length > 16384) throw new Error("Enter a prompt of 1 to 16,384 UTF-8 bytes.");
    this.entries.set("/prompt", new Entry(FILE, bytes, true));
  }
  setResume(query: Uint8Array, reply: Uint8Array): void {
    this.entries.set("/resume", new Entry(DIRECTORY));
    this.entries.set("/resume/query", new Entry(FILE, query, true));
    this.entries.set("/resume/reply", new Entry(FILE, reply, true));
  }
  take(path: string): Uint8Array {
    const file = this.entries.get(path);
    if (!file || file.type !== FILE || !path.startsWith("/outbox/")) throw new Error("Missing buyer output.");
    this.entries.delete(path);
    return file.bytes.subarray(0, file.size);
  }
  clear(keepSketch: boolean): void {
    for (const [path, file] of this.entries) {
      if (path === "/" || path === "/model" || path === "/sketch") continue;
      if (keepSketch && path.startsWith("/sketch/")) continue;
      file.bytes.fill(0);
      this.entries.delete(path);
    }
  }
}

interface Host {
  args: string[];
  env: Record<string, string>;
  files: BuyerFiles;
  stdin(buffer: Uint8Array): number;
  stdout(data: Uint8Array): void;
  progress(event: BuyerProgress): void;
  checkpoint?(part: CheckpointPart, bytes: Uint8Array): void;
  open(): void;
  close(): void;
  read(buffer: Uint8Array, timeout: number): number;
  write(data: Uint8Array, timeout: number): number;
  /** Optional local contraction for an instrumented browser GPU build. */
  gpu?(memory: ArrayBuffer, k: number, n: number, weights: number, polys: number, probes: number, dst: number): number;
}

class Exit {
  constructor(readonly code: number) {}
}

export function runBuyer(wasm: WebAssembly.Module, host: Host): void {
  const argv = host.args.map(value => encoder.encode(value + "\0"));
  const env = Object.entries(host.env).map(([k, v]) => encoder.encode(k + "=" + v + "\0"));
  const files = host.files.entries;
  const handles = new Map([[3, { file: files.get("/")!, path: "/", at: 0, append: false }]]);
  let nextFd = 4;
  let memory: WebAssembly.Memory;
  // Never hold views across calls. Rust can grow linear memory even on a read.
  const bytes = (p: number, n: number) => new Uint8Array(memory.buffer, p >>> 0, n >>> 0);
  const view = () => new DataView(memory.buffer);
  const put = (p: number, n: number) => view().setUint32(p >>> 0, n, true);
  const put64 = (p: number, n: number) => view().setBigUint64(p >>> 0, BigInt(n), true);
  const resolve = (fd: number, p: number, n: number) => {
    const dir = handles.get(fd);
    if (dir?.file.type !== DIRECTORY) throw new Error("Invalid buyer directory.");
    const parts = decoder.decode(bytes(p, n)).split("/").filter(s => s && s !== ".");
    if (parts.some(s => s === ".." || s.includes("\0"))) throw new Error("Invalid buyer path.");
    return parts.length ? (dir.path === "/" ? "" : dir.path) + "/" + parts.join("/") : dir.path;
  };
  const parent = (path: string) => files.get(path.slice(0, path.lastIndexOf("/")) || "/");
  const writable = (path: string) => path.startsWith("/sketch/") || path.startsWith("/outbox/") || path === "/outbox";
  function sizes(values: Uint8Array[], count: number, len: number) {
    put(count, values.length);
    put(len, values.reduce((a, v) => a + v.length, 0));
    return 0;
  }
  function strings(values: Uint8Array[], pointers: number, p: number) {
    for (const item of values) {
      put(pointers, p);
      bytes(p, item.length).set(item);
      pointers += 4;
      p += item.length;
    }
    return 0;
  }
  function stat(file: Entry, p: number) {
    bytes(p, 64).fill(0);
    view().setUint8((p + 16) >>> 0, file.type);
    put64(p + 24, 1);
    put64(p + 32, file.size);
    return 0;
  }

  // Rust stderr stays local, bounded and out of browser logs.
  let err = "";
  let sketch = 0, reported = 0;
  function io(write: boolean, fd: number, ptr: number, count: number, out: number, at?: bigint) {
    const h = handles.get(fd);
    if (!h && !(write ? fd === 1 || fd === 2 : fd === 0)) return BADF;
    if (h?.file.type === DIRECTORY) return ISDIR;
    if (write && h?.file.readOnly) return NOTCAPABLE;
    let pos = at === undefined ? (write && h?.append ? h.file.size : h?.at ?? 0) : Number(at);
    if (pos < 0 || !Number.isSafeInteger(pos)) return INVAL;
    const v = view();
    let total = 0;
    for (let i = 0; i < count; i++, ptr += 8) {
      const buf = bytes(v.getUint32(ptr >>> 0, true), v.getUint32((ptr + 4) >>> 0, true));
      if (!buf.length) continue;
      let n = buf.length;
      if (fd === 0) n = host.stdin(buf);
      else if (fd === 1) host.stdout(buf);
      else if (fd === 2) {
        if (err.length < 2048) err += new TextDecoder().decode(buf.subarray(0, 2048 - err.length));
      } else if (h) {
        if (write) {
          if (pos + n > h.file.size) h.file.resize(pos + n);
          h.file.bytes.set(buf, pos);
          if (h.path.startsWith("/sketch/") && (sketch += n) - reported >= 256 * 1024) {
            host.progress({ phase: "sketch", bytes: sketch });
            reported = sketch;
          }
        } else {
          n = h.file.read(pos, buf, host.progress);
          if (h.path === "/model" && !h.file.model && n) host.progress({ phase: "model", bytes: pos + n });
        }
      }
      total += n;
      pos += n;
      if (fd === 0 || n < buf.length) break;
    }
    if (h && at === undefined) h.at = pos;
    put(out, total);
    return 0;
  }

  const wasi = {
    args_sizes_get: (p: number, n: number) => sizes(argv, p, n),
    args_get: (p: number, n: number) => strings(argv, p, n),
    environ_sizes_get: (p: number, n: number) => sizes(env, p, n),
    environ_get: (p: number, n: number) => strings(env, p, n),
    random_get(p: number, n: number) {
      const dest = bytes(p, n);
      for (let i = 0; i < dest.length; i += 65536) crypto.getRandomValues(dest.subarray(i, i + 65536));
      return 0;
    },
    clock_time_get(id: number, _precision: bigint, p: number) {
      view().setBigUint64(p >>> 0, id === 0 ? BigInt(Date.now()) * 1000000n : BigInt(Math.round(performance.now() * 1e6)), true);
      return 0;
    },
    sched_yield: () => 0,
    proc_exit(code: number) { throw new Exit(code); },
    fd_prestat_get(fd: number, p: number) {
      if (fd !== 3) return BADF;
      put(p, 0);
      put(p + 4, 1);
      return 0;
    },
    fd_prestat_dir_name(fd: number, p: number, len: number) {
      if (fd !== 3 || !len) return BADF;
      view().setUint8(p >>> 0, 47); // "/"
      return 0;
    },
    fd_fdstat_get(fd: number, p: number) {
      const h = handles.get(fd);
      if (!h && (fd < 0 || fd > 2)) return BADF;
      bytes(p, 24).fill(0);
      view().setUint8(p >>> 0, h?.file.type ?? CHARACTER);
      view().setUint16((p + 2) >>> 0, h?.append ? 1 : 0, true);
      put64(p + 8, 0x3fff_ffff);
      put64(p + 16, 0x3fff_ffff);
      return 0;
    },
    fd_filestat_get(fd: number, p: number) {
      const h = handles.get(fd);
      return h ? stat(h.file, p) : BADF;
    },
    fd_filestat_set_size(fd: number, size: bigint) {
      const h = handles.get(fd);
      if (!h || h.file.type !== FILE) return BADF;
      if (size < 0 || size > MAX_FILE) return INVAL;
      h.file.resize(Number(size));
      return 0;
    },
    path_filestat_get(fd: number, _flags: number, p: number, n: number, out: number) {
      const file = files.get(resolve(fd, p, n));
      return file ? stat(file, out) : NOENT;
    },
    path_create_directory(fd: number, p: number, n: number) {
      const path = resolve(fd, p, n);
      if (files.has(path)) return EXIST;
      if (!writable(path)) return NOTCAPABLE;
      if (parent(path)?.type !== DIRECTORY) return NOENT;
      files.set(path, new Entry(DIRECTORY));
      return 0;
    },
    path_open(fd: number, _lookup: number, p: number, n: number, flags: number,
              _base: bigint, _inherit: bigint, fdflags: number, out: number) {
      const path = resolve(fd, p, n);
      let file = files.get(path);
      if (file && (flags & CREATE) && (flags & EXCLUSIVE)) return EXIST;
      if (!file) {
        if (!(flags & CREATE) || parent(path)?.type !== DIRECTORY) return NOENT;
        if (!writable(path)) return NOTCAPABLE;
        file = new Entry(FILE);
        files.set(path, file);
      }
      if ((flags & OPEN_DIR) && file.type !== DIRECTORY) return NOTDIR;
      if (flags & TRUNCATE) {
        if (file.readOnly || file.type !== FILE) return NOTCAPABLE;
        file.resize(0);
      }
      handles.set(nextFd, { file, path, at: 0, append: !!(fdflags & 1) });
      put(out, nextFd++);
      return 0;
    },
    path_link: () => NOTCAPABLE,
    path_rename(fd: number, p: number, n: number, dest: number, q: number, m: number) {
      const from = resolve(fd, p, n), to = resolve(dest, q, m);
      const file = files.get(from);
      if (!file || parent(to)?.type !== DIRECTORY) return NOENT;
      if (!writable(from) || !writable(to) || file.type !== FILE || files.get(to)?.type === DIRECTORY) return NOTCAPABLE;
      if (from !== to) {
        files.get(to)?.bytes.fill(0);
        files.delete(from);
        files.set(to, file);
      }
      return 0;
    },
    path_unlink_file(fd: number, p: number, n: number) {
      const path = resolve(fd, p, n);
      const file = files.get(path);
      if (!file) return NOENT;
      if (!writable(path) || file.type !== FILE) return NOTCAPABLE;
      file.bytes.fill(0);
      files.delete(path);
      return 0;
    },
    fd_seek(fd: number, delta: bigint, whence: number, out: number) {
      const h = handles.get(fd);
      if (!h || h.file.type !== FILE) return BADF;
      if (whence < 0 || whence > 2) return INVAL;
      const at = (whence === 0 ? 0 : whence === 1 ? h.at : h.file.size) + Number(delta);
      if (!Number.isSafeInteger(at) || at < 0) return INVAL;
      put64(out, h.at = at);
      return 0;
    },
    fd_tell(fd: number, p: number) { return wasi.fd_seek(fd, 0n, 1, p); },
    fd_read: (fd: number, p: number, n: number, out: number) => io(false, fd, p, n, out),
    fd_write: (fd: number, p: number, n: number, out: number) => io(true, fd, p, n, out),
    fd_pread: (fd: number, p: number, n: number, at: bigint, out: number) => io(false, fd, p, n, out, at),
    fd_pwrite: (fd: number, p: number, n: number, at: bigint, out: number) => io(true, fd, p, n, out, at),
    // Writes have already reached worker-local RAM. Persistence, where needed,
    // occurs at the separate checkpoint imports and BuyerHandlers.tick.
    fd_sync: (fd: number) => handles.has(fd) ? 0 : BADF,
    fd_datasync: (fd: number) => handles.has(fd) ? 0 : BADF,
    fd_close: (fd: number) => handles.delete(fd) ? 0 : BADF,
  };
  function save(part: CheckpointPart, p: number, n: number) {
    if (!host.checkpoint || n <= 0 || n > (part === "query" ? 4096 : 2 << 20)) return -1;
    // Only the exact capsule crosses the boundary, never a view into guest memory.
    host.checkpoint(part, bytes(p, n).slice());
    return 0;
  }
  const instance = new WebAssembly.Instance(wasm, {
    wasi_snapshot_preview1: wasi,
    gpu: {
      contract: (k: number, n: number, w: number, a: number, p: number, o: number) =>
        host.gpu?.(memory.buffer, k, n, w >>> 0, a >>> 0, p >>> 0, o >>> 0) ?? -1,
    },
    dpw: {
      save_query: (p: number, n: number) => save("query", p, n),
      save_reply: (p: number, n: number) => save("reply", p, n),
      open() { host.open(); return 0; },
      close() { host.close(); return 0; },
      read: (p: number, n: number, ms: number) => host.read(bytes(p, n), ms),
      write: (p: number, n: number, ms: number) => host.write(bytes(p, n), ms),
    },
  });
  memory = instance.exports.memory as WebAssembly.Memory;
  try {
    (instance.exports._start as () => void)();
  } catch (e) {
    if (e instanceof Exit && !e.code) return;
    if (!(e instanceof Exit || e instanceof WebAssembly.RuntimeError)) throw e;
    const reason = e instanceof Exit ? `exit ${e.code}` : e.message;
    throw new Error(err.trim() || `Browser buyer stopped (${reason}).`);
  } finally {
    new Uint8Array(memory.buffer).fill(0);
  }
}
