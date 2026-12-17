// A fresh worker per notice keeps the receipt and verifier memory off the page.
export type VerifiedNotice = {
  proofBytes: number;
  redacted: number;
  policyLimit: number;
  callId: string;
  amount: number;
  charge: string;
  recipient: string;
  form: string;
  sha256: string;
  bytes: number;
};

type Reply =
  | { progress: string }
  | { error: string }
  | { verified: VerifiedNotice };

function noticeWorker(packed?: Record<string, string>) {
  if (!packed) return new Worker(new URL("./notice.worker.ts", import.meta.url), { type: "module" });
  const code = packed["notice.worker.js"];
  if (!code || !packed["dregg_notice.wasm"]) throw Error("Missing offline verifier");
  const bytes = Uint8Array.from(atob(code), c => c.charCodeAt(0));
  const url = URL.createObjectURL(new Blob([bytes], { type: "text/javascript" }));
  try {
    return new Worker(url);
  } finally {
    URL.revokeObjectURL(url);
  }
}

export function startCheck(file: File, pin: string, onProgress: (message: string) => void) {
  let cancel = () => {};
  const result = new Promise<VerifiedNotice>((resolve, reject) => {
    const packed = window.DREGG_FILES;
    let active: Worker;
    try {
      active = noticeWorker(packed);
    } catch {
      reject(Error("This browser could not start the private verifier."));
      return;
    }
    let closed = false;
    let phase = "Checking the file…";
    const started = performance.now();
    const clock = window.setInterval(() => {
      const seconds = Math.floor((performance.now() - started) / 1000);
      onProgress(`${phase} · ${seconds} s elapsed`);
    }, 5000);
    const timeout = window.setTimeout(() => fail(Error("Verification timed out. No result was confirmed.")), 300_000);
    function stop() {
      closed = true;
      window.clearInterval(clock);
      window.clearTimeout(timeout);
      active.terminate();
    }
    function fail(error: Error) {
      if (closed) return;
      stop();
      reject(error);
    }
    cancel = () => fail(new DOMException("Verification cancelled.", "AbortError"));
    active.onerror = active.onmessageerror = () => fail(Error("The local verifier stopped. No result was confirmed."));
    active.onmessage = ({ data }: MessageEvent<Reply>) => {
      if (closed) return;
      if ("progress" in data) {
        phase = data.progress;
        onProgress(phase);
      } else if ("error" in data) {
        fail(Error(data.error));
      } else {
        stop();
        resolve(data.verified);
      }
    };
    try {
      // Transfer the browser's immutable File handle. Never read or log its contents here.
      active.postMessage({ file, pin, wasm: packed?.["dregg_notice.wasm"] });
    } catch {
      fail(Error("Could not pass this notice to the local verifier."));
    }
  });
  return { result, cancel: () => cancel() };
}
