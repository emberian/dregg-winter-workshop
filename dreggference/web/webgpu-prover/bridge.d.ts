// SPDX-License-Identifier: AGPL-3.0-or-later
export class GpuError extends Error {}
export interface Gpu {
  adapter: { vendor: string; architecture: string; description: string };
  spent: { jobs: number; ms: number; deviceMs: number; by: Record<string, number[]> };
  close(): void;
  proving<T>(prove: () => T): T;
  imports(memory: () => WebAssembly.Memory): Record<"code_and_tree" | "multiply" | "factor" | "grind", (...args: never[]) => unknown>;
}
export function openGpu(url: string | URL, options?: { timeout?: number }): Promise<Gpu>;
