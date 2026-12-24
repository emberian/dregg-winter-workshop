// SPDX-License-Identifier: AGPL-3.0-or-later
// One thread of a prover (`threads.ts`).
import { type ThreadStart, serveThreads } from "./threads";

self.onmessage = ({ data }: MessageEvent<ThreadStart>) => {
  // An error that is thrown here, and not in a promise, reaches whoever made this worker.
  serveThreads(data).catch(e => setTimeout(() => { throw e; }));
};
