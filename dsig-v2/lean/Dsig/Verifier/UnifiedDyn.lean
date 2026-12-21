import Dsig.Spine.Radix4FftGkr
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Verifier.UnifiedDyn`: the proof-dependent part of `UnifiedStepCo`'s verifier

`UnifiedStepCo::verify_with` (`dsig-sheetpan/src/unified.rs`) in the transparent mode, for a
spec with word and extension regions and no BinExtShout or RingFrob part, with or without a
Radix-4 FFT-GKR argument (`spec.fft_gkr`), the transcript's word-duplex identity
(`spec.transcript`) and the squeeze's (`spec.squeeze`) (a child of a cycle registration has all
three: `Maps::check`, `Query::evaluate_at`), split as the compiled verifier `V` is split per coprocessor:

* **Static**: the two values `linear_query` computes from the key and the drawn points alone,
  the public target (`correction`) and the table weight at `rho` (`weight`). They are
  `PanZk.Zkvm.KeyWeight.Key.correction` and `Key.weight` (`Query::evaluate_at`), which
  `Dsig.Sheetpan.KeyWeightC` computes. This file does not compute them.
* **Dyn** (`dyn`): everything that reads the proof and the transcript, with the two static
  values taken as inputs `c` and `w`: the merged ragged outer sum-check and its terminal check,
  the FFT-GKR verifier, the proof- and statement-dependent part of the inner target (the region
  finals, the FFT obligation's two claims, the prior claims and the dynamic pins' term, each at
  its power of `alpha_in`), the inner
  degree-two sum-check from `hidden + c`, and the final check
  `f_inner + table_val (w + Σ_i alpha_in^i eq(z_i, rho)) = 0`. It returns the points the static
  values are read at and the table claim `(rho, table_val)` the opening must verify.

The verifier `verify_with` accepts and returns a claim exactly when `dyn` does at the static
values; that split, with the static values read from `KeyWeight.Key` at `dyn`'s points
(lifted ladders at successive squares), is the statement `PanZk.Zkvm.CycleResolve.Split` asks
of a cycle child.

Like `Dsig.Spine.Radix4FftGkr`, it is written over any commutative ring `F` (`^` read as `+`;
`1 ^ r` as `1 - r`) with interpolation nodes `node` and inverse `inv` for the cubic outer
rounds and an embedding `emb` of `GF(2^64)` for the FFT twiddles; at `F = BinExt320` it makes
the Rust function's checks in its order. The transcript enters as what the verifier draws:
`ch k` is the `k`-th challenge in draw order (`schedule`): `tau` (`w_max`), `alpha`, the outer
rounds (`w_max`), the FFT-GKR argument's draws, `alpha_in`, `gamma_w` (when there are word
regions), `gamma_be` (when there are extension regions), the extension tails, `tau_b`,
`tau_r`, `tau_l`, `tau_p`, `beta_t`, `beta_f`, the transcript's `zeta` and `eta` (when the spec has
that part), the squeeze's `zeta` (when it has that part) (`Shape.rest`; of these only `tau_r` and `beta_f` are read here, by the pins' term), then
the inner rounds (`bitVars`). That
the prover's messages were absorbed before each draw, and the header (`bind_header`) before the
first, is the transcript's statement, not this file's.

In-circuit pieces proved against the parts `dyn` is made of: the FFT-GKR finals and rounds
(`Dsig.Sheetpan.FftSound.verifies_rows`, against `Radix4FftGkr.verify`), the degree-three and
degree-two round chains (`Dsig.Sheetpan.ChainSound.deg3_chain` against `Sumcheck.rounds`,
`deg2_chain` against `Sumcheck.quadRounds`). The outer terminal check, the inner target, the
prior claims' lift and the final check are hand-written rows (`standard_claims.rs`).
-/

namespace Dsig.Verifier.UnifiedDyn

open Lean.Grind Dsig.BinField Dsig.Spine

set_option autoImplicit false

/-- What `dyn` reads of a `UnifiedStepSpec` and its layout. -/
structure Shape where
  /-- `StructWordRegion::outer_vars` of each word region, in order. -/
  words : List Nat
  /-- `RowBinExtRegion::outer_vars` of each extension region, in order. -/
  exts : List Nat
  /-- The FFT-GKR argument (`spec.fft_gkr`), when the spec has one. -/
  fft : Option Radix4FftGkr.Spec
  /-- `Layout::bit_vars`: the inner rounds. -/
  bitVars : Nat
  /-- The extension regions' tail draws (`SLOT_BIT_VARS` and the widest slot and lane
      variables), zero without extension regions. -/
  tails : Nat
  /-- `link_dims`: the variables of `tau_r`, `tau_l` and `tau_p`. -/
  linkR : Nat
  linkL : Nat
  linkP : Nat
  /-- `spec.transcript.is_some()`: the linear query draws that part's `zeta` and `eta`. -/
  transcript : Bool
  /-- `spec.squeeze.is_some()`: the linear query draws that part's `zeta`. -/
  squeeze : Bool
  deriving Repr, DecidableEq

/-- The linear query's draws after `alpha_in` and the gammas: the tails, `tau_b` (6), `tau_r`,
    `tau_l`, `tau_p`, `beta_t`, `beta_f`, the transcript's `zeta` and `eta` when the spec has
    that part, the squeeze's `zeta` when it has that one. Only `tau_r` and `beta_f` are read here (the dynamic pins' term). -/
def Shape.rest (sh : Shape) : Nat :=
  sh.tails + 6 + sh.linkR + sh.linkL + sh.linkP + 2 + (if sh.transcript then 2 else 0) +
    (if sh.squeeze then 1 else 0)

/-- `max_outer_vars`. -/
def Shape.maxOuter (sh : Shape) : Nat := (sh.words ++ sh.exts).foldr max 0

/-- `k_w + k_be`. -/
def Shape.regions (sh : Shape) : Nat := sh.words.length + sh.exts.length

/-- The challenges the FFT-GKR verifier draws: `r0`, `r_batch`, and per layer its rounds and
    two betas. -/
def fftDraws (s : Radix4FftGkr.Spec) : Nat :=
  s.d + s.batchVars + ((List.range s.layers).map fun l => s.q l + 2).sum

/-- The draws of the spec's FFT-GKR argument: none without one. -/
def Shape.fftDraws (sh : Shape) : Nat :=
  match sh.fft with
  | none => 0
  | some s => UnifiedDyn.fftDraws s

/-- The coordinates of its obligation: `r0`, `r_batch` and `r_coeffs`. -/
def Shape.fftCoords (sh : Shape) : Nat :=
  match sh.fft with
  | none => 0
  | some s => s.d + s.batchVars + s.finalVars

/-- The draw positions, in transcript order. -/
structure Schedule where
  /-- First outer round challenge (`tau` is `0 .. w_max`, `alpha` is `w_max`). -/
  outer : Nat
  /-- First FFT-GKR draw. -/
  fft : Nat
  /-- `alpha_in`. -/
  alphaIn : Nat
  /-- `gamma_w`, `gamma_be` (meaningful only when the regions exist). -/
  gammaW : Nat
  gammaBe : Nat
  /-- First draw of `tau_r`, and `beta_f`. -/
  tauR : Nat
  betaF : Nat
  /-- First inner round challenge. -/
  inner : Nat

/-- Where `verify_with` draws each challenge. With no region the outer sum-check is skipped
    and draws nothing. -/
def schedule (sh : Shape) : Schedule :=
  let m := sh.maxOuter
  let fft := if sh.regions = 0 then 0 else 2 * m + 1
  let a := fft + sh.fftDraws
  let gw := a + 1
  let gb := gw + (if sh.words.isEmpty then 0 else 1)
  let rest := gb + (if sh.exts.isEmpty then 0 else 1)
  let tr := rest + sh.tails + 6
  { outer := m + 1, fft, alphaIn := a, gammaW := gw, gammaBe := gb, tauR := tr,
    betaF := tr + sh.linkR + sh.linkL + sh.linkP + 1, inner := rest + sh.rest }

/-- `UnifiedStepProof` without the BinExtShout and RingFrob parts. -/
structure Proof (F : Type) where
  /-- The outer rounds, `[e1, e2, e3]` each. -/
  outer : List (List F)
  /-- `[va, vb, vc]` per word region and per extension region. -/
  wordFinals : List (F × F × F)
  extFinals : List (F × F × F)
  fft : Option (Radix4FftGkr.Proof F)
  /-- The inner rounds, `[c0, c2]` each. -/
  inner : List (F × F)
  tableVal : F

/-- What `dyn` returns: the points the static values are read at, and the table claim. -/
structure Out (F : Type) where
  /-- `tau`, `alpha` and the outer point `r_outer` (empty with no region). -/
  tau : List F
  alpha : F
  rOuter : List F
  /-- The FFT-GKR obligation, when the spec has that argument: its points and its two claims. -/
  fft : Option (Radix4FftGkr.Obligation F)
  /-- `alpha_in`, the gammas and the `rest` draws, in draw order. -/
  query : List F
  /-- The inner point and the table's value there: the claim the opening verifies. -/
  rho : List F
  tableVal : F

/-- The points of an FFT-GKR obligation, none without one. -/
def fftPoints {F : Type} : Option (Radix4FftGkr.Obligation F) → List F
  | none => []
  | some ob => ob.r0 ++ ob.rBatch ++ ob.rCoeffs

/-- The coordinates the static values are read at, in `Query::new`'s order (the `coords` of
    `PanZk.Zkvm.KeyWeight.Key.point`): `r_outer`, the FFT obligation's `r0`, `r_batch` and
    `r_coeffs` when there is one, `rho`, then `alpha_in`, the gammas and the `rest` draws. -/
def Out.coords {F : Type} (o : Out F) : List F :=
  o.rOuter ++ fftPoints o.fft ++ o.rho ++ o.query

section model

variable {F : Type} [CommRing F] [DecidableEq F]

/-- `a ^ n`. -/
def pow (a : F) : Nat → F
  | 0 => 1
  | n + 1 => pow a n * a

/-- `Σ_m f m x_m`, in list order, from index `i`. -/
def sumIdx {α : Type} (f : Nat → α → F) : Nat → List α → F
  | _, [] => 0
  | i, x :: xs => f i x + sumIdx f (i + 1) xs

/-- `suf_1_r[v] = Π_{v ≤ q < w_max} (1 - r_q)`. -/
def suffix (r : List F) (v : Nat) : F := ((r.drop v).map fun x => 1 - x).foldr (· * ·) 1

/-- The outer terminal check's right side: `f_outer + Σ_m (va vb + vc) alpha^m eq(tau, r) suf[v_m]`
    over the word regions then the extension regions. -/
def outerExpected (vars : List Nat) (finals : List (F × F × F)) (tau r : List F) (alpha fOuter : F) :
    F :=
  fOuter + sumIdx (fun m (p : Nat × (F × F × F)) =>
    (p.2.1 * p.2.2.1 + p.2.2.2) * (pow alpha m * Sumcheck.eqEval tau r * suffix r p.1)) 0 (vars.zip finals)

/-- One region's contribution to the inner target: `(va + vb gamma + vc gamma^2) alpha_in^j`. -/
def finalTerm (gamma aIn : F) (j : Nat) (v : F × F × F) : F :=
  (v.1 + v.2.1 * gamma + v.2.2 * (gamma * gamma)) * pow aIn j

/-- The inner target's part before the FFT obligation's: prior `i` at
    `alpha_in^i`, word region `m` at `alpha_in^(p + m)` with `gamma_w`, extension region `m`
    at `alpha_in^(p + k_w + m)` with `gamma_be`, the dynamic pins' term
    `alpha_in^(p + k) beta_f Σ_i eq(tau_r, i) pins_i` (`dyn_sum`; the static correction is
    read with no pins), for `p` priors and `k` regions. -/
def hiddenHead (emb : GF2_64 → F) (sh : Shape) (priors : List (List F × F)) (pins : List GF2_64) (pf : Proof F)
    (ch : Nat → F) : F :=
  let sc := schedule sh
  let aIn := ch sc.alphaIn
  let p := priors.length
  let k := sh.regions
  let tauR := (List.range sh.linkR).map fun i => ch (sc.tauR + i)
  sumIdx (fun i (z : List F × F) => pow aIn i * z.2) 0 priors +
    sumIdx (fun m v => finalTerm (ch sc.gammaW) aIn (p + m) v) 0 pf.wordFinals +
    sumIdx (fun m v => finalTerm (ch sc.gammaBe) aIn (p + sh.words.length + m) v) 0 pf.extFinals +
    pow aIn (p + k) * ch sc.betaF * sumIdx (fun i v => Sumcheck.eqAt tauR i * emb v) 0 pins

/-- The statement-dependent and proof-dependent part of the inner target: `hiddenHead`, and with
    an FFT obligation its two claims at `alpha_in^(p + k + 1)` and `alpha_in^(p + k + 2)`. Without
    one no power of `alpha_in` is spent on it. -/
def hidden (emb : GF2_64 → F) (sh : Shape) (priors : List (List F × F)) (pins : List GF2_64) (pf : Proof F)
    (ob : Option (Radix4FftGkr.Obligation F)) (ch : Nat → F) : F :=
  let aIn := ch (schedule sh).alphaIn
  let p := priors.length
  let k := sh.regions
  let head := hiddenHead emb sh priors pins pf ch
  match ob with
  | none => head
  | some ob => head + ob.cwVal * pow aIn (p + k + 1) + ob.coeffsVal * pow aIn (p + k + 2)

/-- The proof-dependent half of the weight at `rho`: prior `i`'s `alpha_in^i eq(z_i, rho)`. -/
def priorWeight (priors : List (List F × F)) (aIn : F) (rho : List F) : F :=
  sumIdx (fun i (z : List F × F) => pow aIn i * Sumcheck.eqEval z.1 rho) 0 priors

variable (node : Nat → F) (inv : F → F) (emb : GF2_64 → F)

/-- The outer sum-check and its terminal check: `tau`, `alpha` and `r_outer`, or `none`. -/
def outer (sh : Shape) (pf : Proof F) (ch : Nat → F) : Option (List F × F × List F) :=
  if pf.wordFinals.length ≠ sh.words.length ∨ pf.extFinals.length ≠ sh.exts.length then none
  else if sh.regions = 0 then (if pf.outer.isEmpty then some ([], 0, []) else none)
  else
    let m := sh.maxOuter
    let tau := (List.range m).map ch
    let alpha := ch m
    match Sumcheck.verifyRounds node inv 0 pf.outer m 3 ch (m + 1) with
    | none => none
    | some (r, f) =>
      if outerExpected (sh.words ++ sh.exts) (pf.wordFinals ++ pf.extFinals) tau r alpha f = 0
      then some (tau, alpha, r) else none

/-- The FFT-GKR phase of `verify_prefix_in`: the argument's verifier when the spec and the proof
    both have one, nothing (no draw, no obligation) when neither does, refused when one does. -/
def fftVerify (spec : Option Radix4FftGkr.Spec) (ch : Nat → F) (pf : Option (Radix4FftGkr.Proof F)) :
    Option (Option (Radix4FftGkr.Obligation F)) :=
  match spec, pf with
  | some s, some p => (Radix4FftGkr.verify emb s ch p).map some
  | none, none => some none
  | _, _ => none

/-- **The proof-dependent part of `UnifiedStepCo::verify_with`**, at the static values `c`
    (the public target) and `w` (the table weight at `rho`) and the prior claims `priors`. -/
def dyn (sh : Shape) (priors : List (List F × F)) (pins : List GF2_64) (pf : Proof F) (ch : Nat → F)
    (c w : F) :
    Option (Out F) :=
  let sc := schedule sh
  match outer node inv sh pf ch with
  | none => none
  | some (tau, alpha, rOuter) =>
    match fftVerify emb sh.fft (fun k => ch (sc.fft + k)) pf.fft with
    | none => none
    | some ob =>
      let aIn := ch sc.alphaIn
      let target := hidden emb sh priors pins pf ob ch + c
      match Sumcheck.verifyQuad target pf.inner sh.bitVars ch sc.inner with
      | none => none
      | some (rho, fInner) =>
        if fInner + pf.tableVal * (w + priorWeight priors aIn rho) = 0 then
          some { tau, alpha, rOuter, fft := ob,
                 query := (List.range (sc.inner - sc.alphaIn)).map fun i => ch (sc.alphaIn + i),
                 rho, tableVal := pf.tableVal }
        else none

/-! ## What `dyn` returns -/

/-- **`dyn` unfolded.** It accepts exactly when the outer sum-check and its terminal check, the
    FFT-GKR verifier and the inner sum-check from `hidden + c` accept and the final equation holds
    at `w`; it returns the outer and FFT points, the draws from `alpha_in` to the inner rounds,
    and the inner point with the table's value. The static values enter only the inner
    sum-check's claim (`c`) and the final equation (`w`). -/
theorem dyn_eq {sh : Shape} {priors : List (List F × F)} {pins : List GF2_64} {pf : Proof F} {ch : Nat → F} {c w : F}
    {o : Out F} (h : dyn node inv emb sh priors pins pf ch c w = some o) :
    ∃ tau alpha rOuter ob fInner, outer node inv sh pf ch = some (tau, alpha, rOuter) ∧
      fftVerify emb sh.fft (fun k => ch ((schedule sh).fft + k)) pf.fft = some ob ∧
      Sumcheck.verifyQuad (hidden emb sh priors pins pf ob ch + c) pf.inner sh.bitVars ch (schedule sh).inner = some (o.rho, fInner) ∧
      fInner + pf.tableVal * (w + priorWeight priors (ch (schedule sh).alphaIn) o.rho) = 0 ∧
      o = { tau, alpha, rOuter, fft := ob,
            query := (List.range ((schedule sh).inner - (schedule sh).alphaIn)).map
              fun i => ch ((schedule sh).alphaIn + i),
            rho := o.rho, tableVal := pf.tableVal } := by
  unfold dyn at h
  dsimp only at h
  cases ho : outer node inv sh pf ch with
  | none => rw [ho] at h; simp at h
  | some v =>
    obtain ⟨tau, alpha, rOuter⟩ := v
    rw [ho] at h
    dsimp only at h
    cases hf : fftVerify emb sh.fft (fun k => ch ((schedule sh).fft + k)) pf.fft with
    | none => rw [hf] at h; simp at h
    | some ob =>
      rw [hf] at h
      dsimp only at h
      cases hq : Sumcheck.verifyQuad (hidden emb sh priors pins pf ob ch + c) pf.inner sh.bitVars ch (schedule sh).inner with
      | none => rw [hq] at h; simp at h
      | some v =>
        obtain ⟨rho, fInner⟩ := v
        rw [hq] at h
        dsimp only at h
        split at h
        · rename_i hfin
          simp only [Option.some.injEq] at h
          subst h
          exact ⟨tau, alpha, rOuter, ob, fInner, rfl, rfl, hq, hfin, rfl⟩
        · simp at h

/-- The inner point `dyn` returns is the inner rounds' challenges: the static weight is read at
    draws of the transcript. -/
theorem dyn_rho {sh : Shape} {priors : List (List F × F)} {pins : List GF2_64} {pf : Proof F} {ch : Nat → F} {c w : F}
    {o : Out F} (h : dyn node inv emb sh priors pins pf ch c w = some o) :
    o.rho = (List.range sh.bitVars).map (fun i => ch ((schedule sh).inner + i)) := by
  obtain ⟨_, _, _, _, _, _, _, hq, _⟩ := dyn_eq node inv emb h
  unfold Sumcheck.verifyQuad at hq
  split at hq
  · simp at hq
  · simp only [Option.some.injEq, Prod.mk.injEq] at hq
    exact hq.1.symm

/-- **What makes `dyn` accept.** The converse of `dyn_eq`: the outer sum-check with its terminal
    check, the FFT-GKR verifier, the inner sum-check from `hidden + c` and the final equation at
    `w`. Each premise is what one part of the in-circuit child verifier establishes: the outer
    rounds `Dsig.Sheetpan.ChainSound.deg3_chain` (as `Sumcheck.rounds`), the FFT-GKR argument
    `Dsig.Sheetpan.FftSound.verifies_rows`, the inner rounds `ChainSound.deg2_chain` (as
    `Sumcheck.quadRounds`); the terminal check, the inner target and the final equation are the
    hand-written rows of `standard_claims.rs`. -/
theorem dyn_of {sh : Shape} {priors : List (List F × F)} {pins : List GF2_64} {pf : Proof F} {ch : Nat → F} {c w : F}
    {tau : List F} {alpha : F} {rOuter : List F} {ob : Option (Radix4FftGkr.Obligation F)} {rho : List F} {fInner : F}
    (ho : outer node inv sh pf ch = some (tau, alpha, rOuter))
    (hf : fftVerify emb sh.fft (fun k => ch ((schedule sh).fft + k)) pf.fft = some ob)
    (hq : Sumcheck.verifyQuad (hidden emb sh priors pins pf ob ch + c) pf.inner sh.bitVars ch (schedule sh).inner = some (rho, fInner))
    (hfin : fInner + pf.tableVal * (w + priorWeight priors (ch (schedule sh).alphaIn) rho) = 0) :
    dyn node inv emb sh priors pins pf ch c w = some
      { tau, alpha, rOuter, fft := ob,
        query := (List.range ((schedule sh).inner - (schedule sh).alphaIn)).map
          fun i => ch ((schedule sh).alphaIn + i),
        rho, tableVal := pf.tableVal } := by
  unfold dyn
  dsimp only
  rw [ho]
  dsimp only
  rw [hf]
  dsimp only
  rw [hq]
  dsimp only
  simp only [hfin, ↓reduceIte]

end model

#assert_std_axioms dyn_eq dyn_rho dyn_of

end Dsig.Verifier.UnifiedDyn
