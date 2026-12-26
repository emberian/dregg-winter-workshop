// SPDX-License-Identifier: AGPL-3.0-or-later
// What the whole page shares: the lens it is read through (`Trade | Verify / Math | Wire / Agent`), the theme (`System | Dark | Light`),
// how long the last quote took here, and whether a proof is being made.
import { createSignal } from "solid-js";
import { type Proving, type Ran, planned } from "../webgpu-prover/plan";

export type Lens = "trade" | "verify" | "wire";
export const LENSES: readonly (readonly [Lens, string])[] = [
  ["trade", "Trade"],
  ["verify", "Verify / Math"],
  ["wire", "Wire / Agent"],
];

export type ThemePref = "system" | "dark" | "light";
export const THEMES: readonly (readonly [ThemePref, string])[] = [
  ["system", "System"],
  ["dark", "Dark"],
  ["light", "Light"],
];

/** The prover says when it begins and when it is done, and nothing between: so this has no phase of a proof in it. */
export type ProverPhase = "idle" | "proving" | "done";
/** The stages of a proof, in their order, for a legend. */
export const PROVER_STAGES = ["Commit", "Sumcheck", "Merkle"] as const;

const LENS_KEY = "solana2/lens";
const THEME_KEY = "solana2/theme";

function initialLens(): Lens {
  try {
    const saved = localStorage.getItem(LENS_KEY);
    if (saved === "trade" || saved === "verify" || saved === "wire") return saved;
  } catch { /* sandboxed context */ }
  return "trade";
}

function initialTheme(): ThemePref {
  try {
    const saved = localStorage.getItem(THEME_KEY);
    if (saved === "system" || saved === "dark" || saved === "light") return saved;
  } catch { /* sandboxed context */ }
  return "system";
}

function applyThemeDom(pref: ThemePref): void {
  if (typeof document === "undefined") return;
  const root = document.documentElement;
  if (pref === "system") {
    root.removeAttribute("data-theme");
  } else {
    root.setAttribute("data-theme", pref);
  }
}

function applyLensDom(l: Lens): void {
  if (typeof document === "undefined") return;
  document.documentElement.setAttribute("data-lens", l);
}

const [lensSignal, setLensSignal] = createSignal<Lens>(initialLens());
const [themeSignal, setThemeSignal] = createSignal<ThemePref>(initialTheme());
const [lastQuoteMsSignal, setLastQuoteMsSignal] = createSignal<number | null>(null);
const [quoteTicksSignal, setQuoteTicksSignal] = createSignal<number>(0);
const [proverPhaseSignal, setProverPhaseSignal] = createSignal<ProverPhase>("idle");
const [lastProofSignal, setLastProofSignal] = createSignal<Ran | null>(null);

applyThemeDom(themeSignal());
applyLensDom(lensSignal());

export const lens = lensSignal;
export function setLens(next: Lens): void {
  setLensSignal(next);
  applyLensDom(next);
  try { localStorage.setItem(LENS_KEY, next); } catch { /* ignore */ }
}

export const theme = themeSignal;
export function setTheme(next: ThemePref): void {
  setThemeSignal(next);
  applyThemeDom(next);
  try { localStorage.setItem(THEME_KEY, next); } catch { /* ignore */ }
}

export const lastQuoteMs = lastQuoteMsSignal;
export const quoteTicks = quoteTicksSignal;
export function recordQuoteMs(ms: number): void {
  setLastQuoteMsSignal(Math.max(0.001, ms));
  setQuoteTicksSignal(n => n + 1);
}

export const proverPhase = proverPhaseSignal;
/** What the last proof of this page's wallet ran on. */
export const lastProof = lastProofSignal;

/** The worker of the page's wallet, whose prover says when it begins and what it ran on. */
export function heard(worker: Worker): Worker {
  // One that was stopped in the middle of a proof says no more.
  setProverPhaseSignal("idle");
  worker.addEventListener("message", ({ data }: MessageEvent<Proving>) => {
    if (data.proving) { setProverPhaseSignal("proving"); return; }
    if (data.ran) setLastProofSignal(data.ran);
    setProverPhaseSignal(data.ran ? "done" : "idle");
  });
  return worker;
}

/** In words. From four threads on the GPU is left alone, for the processor is done sooner. */
export const provesOn = ({ threads, gpu }: { threads: number; gpu: boolean | string | null }): string =>
  `${threads}T WASM SIMD${gpu ? " + " + (typeof gpu === "string" ? gpu : "WebGPU") : ""}`;
export const proverPlan = planned;
