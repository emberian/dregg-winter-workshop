import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex } from "../encoding";
import pins from "../flows/service-pins.json";

export const modelSize = 429_183_456;
const path = "/models/ternary-bonsai-2-2b.gguf";
const name = "dreggfi-bonsai-" + pins.model_sha256 + ".gguf";
type Progress = (label: string, bytes: number) => void;
type Loaded = { file: File; source: "cached" | "downloaded" | "temporary" };

export class ModelError extends Error {}

// The file picker never touches origin storage. Hash on every load, even if
// the browser previously stored a file under the expected digest.
export async function checkFile(file: File, signal: AbortSignal, progress: Progress) {
  if (file.size !== modelSize) return false;
  const hash = sha256.create();
  const step = 2 ** 21;
  for (let start = 0; start < file.size; start += step) {
    signal.throwIfAborted();
    const end = Math.min(start + step, file.size);
    hash.update(new Uint8Array(await file.slice(start, end).arrayBuffer()));
    progress("Checking SHA-256", end);
  }
  signal.throwIfAborted();
  return bytesToHex(hash.digest()) === pins.model_sha256;
}

// No model metadata, quota checks or cache probes during application startup.
// Serialize changes across tabs, including cleanup of an interrupted transfer.
async function exclusive<T>(fn: () => Promise<T>): Promise<T> {
  if (!navigator.locks) return fn();
  return await navigator.locks.request(name, { ifAvailable: true }, lock => {
    if (!lock) throw new ModelError("Another tab is using the model cache. Retry when it finishes.");
    return fn();
  });
}

async function remove(dir: FileSystemDirectoryHandle) {
  try {
    await dir.removeEntry(name);
    return true;
  } catch (error) {
    if (error instanceof DOMException && error.name === "NotFoundError") return false;
    throw error;
  }
}

export function deleteModel() {
  return exclusive(async () => remove(await navigator.storage.getDirectory()));
}

async function cached(dir: FileSystemDirectoryHandle, signal: AbortSignal, progress: Progress) {
  try {
    const handle = await dir.getFileHandle(name);
    const file = await handle.getFile();
    if (await checkFile(file, signal, progress)) return file;
  } catch (error) {
    if (error instanceof DOMException && error.name === "NotFoundError") return;
    throw error;
  }
  signal.throwIfAborted();
  await remove(dir);
  throw new ModelError("The cached model failed verification and was removed. Retry to download it again.");
}

// The transform bounds the transfer even when there is no Content-Length.
// A failed final digest aborts the destination *before* OPFS commits the file.
async function download(signal: AbortSignal, progress: Progress) {
  progress("Downloading", 0);
  const response = await fetch(path, {
    signal, mode: "same-origin", credentials: "omit", cache: "no-store",
    redirect: "error", referrerPolicy: "no-referrer",
  });
  const length = response.headers.get("content-length");
  if (response.status !== 200 || !response.body ||
      (length && !response.headers.has("content-encoding") && Number(length) !== modelSize)) {
    await response.body?.cancel();
    throw new ModelError(response.status !== 200 ?
      "Model download unavailable (HTTP " + response.status + "). Retry or select a local GGUF." :
      "Wrong model size. Retry or select the 429,183,456-byte GGUF.");
  }
  let size = 0;
  let next = 0;
  const hash = sha256.create();
  return response.body.pipeThrough(new TransformStream<Uint8Array, Uint8Array>({
    transform(chunk, controller) {
      signal.throwIfAborted();
      size += chunk.byteLength;
      if (size > modelSize) throw new ModelError("The download exceeded the pinned model size.");
      hash.update(chunk);
      if (size >= next || size === modelSize) {
        progress("Downloading", size);
        next = size + 1_000_000;
      }
      controller.enqueue(chunk);
    },
    flush() {
      signal.throwIfAborted();
      if (size !== modelSize) throw new ModelError("Download incomplete. Retry or select a local GGUF.");
      if (bytesToHex(hash.digest()) !== pins.model_sha256)
        throw new ModelError("Downloaded model failed SHA-256 verification. No model was saved.");
    },
  }));
}

export function loadModel(signal: AbortSignal, progress: Progress): Promise<Loaded> {
  return exclusive<Loaded>(async () => {
    signal.throwIfAborted();
    const dir = navigator.storage?.getDirectory
      ? await navigator.storage.getDirectory().catch(() => undefined) : undefined;
    signal.throwIfAborted();
    if (dir) {
      const file = await cached(dir, signal, progress);
      if (file) return { file, source: "cached" };
    }
    signal.throwIfAborted();
    // Some browsers expose a directory but lack writable file streams.
    // Use a bounded, tab-local Blob there. No persistent fallback store.
    if (!dir || typeof FileSystemFileHandle === "undefined" || !FileSystemFileHandle.prototype.createWritable) {
      const blob = await new Response(await download(signal, progress)).blob();
      signal.throwIfAborted();
      return { file: new File([blob], name), source: "temporary" };
    }
    const handle = await dir.getFileHandle(name, { create: true });
    try {
      const writer = await handle.createWritable();
      try {
        const stream = await download(signal, progress);
        await stream.pipeTo(writer, { signal });
      } catch (error) {
        await writer.abort().catch(() => {});
        throw error;
      }
      const file = await handle.getFile();
      signal.throwIfAborted();
      if (file.size !== modelSize) throw new ModelError("Model cache incomplete. Retry or select a local GGUF.");
      return { file, source: "downloaded" };
    } catch (error) {
      await remove(dir);
      if (error instanceof DOMException && error.name === "QuotaExceededError")
        throw new ModelError("Insufficient browser storage. Free space or select a local GGUF.");
      throw error;
    }
  });
}
