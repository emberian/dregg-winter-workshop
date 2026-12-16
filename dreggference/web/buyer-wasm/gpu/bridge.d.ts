/** Calls run only in the buyer's dedicated, cross-origin isolated worker. */
export interface LocalAdjoint {
  vendor?: string;
  gpu(memory: ArrayBuffer, k: number, n: number, weights: number, polys: number, probes: number, dst: number): number;
  close(): void;
}

export function localAdjoint(): Promise<LocalAdjoint>;
