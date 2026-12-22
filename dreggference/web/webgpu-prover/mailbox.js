// SPDX-License-Identifier: AGPL-3.0-or-later
// The shared buffer between the prover's worker and the GPU's: a head of 32-bit words, then a job's numbers, which its answer
// overwrites.
export const DATA = 1024; // where the numbers begin
export const H = { STATUS: 0, MICROS: 1, TEXT_BYTES: 2, ARGS: 8, TEXT: 32 };
export const STATUS = { WAITING: 0, DONE: 1, FAILED: 2 };
