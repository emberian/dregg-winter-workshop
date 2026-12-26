-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Tactics.StdAxioms
import Dsig.Tooth
import Dsig.Prelude.FinDist
import Dsig.Crypto.CosetZkBaseFold

/-!
# `Dsig.Crypto.PadCouplingZk` — Straightline Prefix-Causal Pad-Bijection Zero-Knowledge & Novel-Basis Subspace-Vanishing Pads

Ports the prefix-causal whole-tape triangular pad bijection (`shiftTape`, `unshiftTape`, `padMap`,
`padUnmap`) to characteristic-2 multi-round committed Fiat–Shamir transcripts, composes it with
Diamond's Lin–Chung–Han novel-basis high-end subspace-vanishing pads (`ePrint 2025/1015`, §1.1 &
Construction 4.1) and direct characteristic-2 lane/sumcheck/Stage-1 virtual masking, and connects
the bijection to `Dsig.Prelude.FinDist` (`SampleDist.tv = 0`, `ε_zk = 0`) without runtime
Gaussian elimination or rejection-sampling retry loops:

1. **Prefix-Causal Triangular Pad Bijection (`shiftTape_unshiftTape`, `unshiftTape_shiftTape`,
   `padUnmap_padMap`, `padMap_padUnmap`, `evalProg_pad_bijection`):**
   Over any characteristic-2 group `Char2Group R` (`∀ a, a + a = 0`), a multi-round protocol whose
   committed hidden payloads have witness-independent length induces a prefix-causal shift log
   `progPadLog`. Constructive nonce-by-nonce inversion (`unshiftPrefix` / `unshiftTape`) yields a
   two-sided inverse bijection on `PadTape R` preserving the entire public transcript and every
   adaptively squeezed Fiat–Shamir challenge.

2. **Exact `ε_zk = 0` Finite Tape Simulation (`padCoupling_sampleDist_tv_zero`):**
   Uses an explicit index permutation for `padMap` and `padUnmap` on a finite coin space
   (`FinitePadSpace`, instantiated constructively over `(UInt64)^3 ≅ Fin (2^192)` with zero
   brute-force enumeration), discharging `FinDist.sampleDist_tv_zero_of_bijection`
   (`SampleDist.tv = 0`, zero retry-count side channel, zero runtime rank check).

3. **Diamond Novel-Basis High-End Subspace-Vanishing Pads & Direct Affine Masking
   (`normNovelBasis_two_pow_add`, `novelHighPad_vanishes_on_subspace`,
   `novelHighPad_disjoint_coset_surjective`, `otpRoundPoly_sum01`, `otpRoundPoly_round_bijection`,
   `diamondVirtualComb_causal_cancellation`, `diamondVirtualComb_involutive`):**
   Proves `X̂_{2^ℓ + j}(X) = Ŵ_ℓ(X) · X̂_j(X)` for `j < 2^ℓ`, vanishing of high-end pads on the
   evaluation subspace `U_ℓ`, full-rank surjectivity onto any `q ≤ 2^κ` distinct disjoint-coset
   Stage-0 fiber queries, challenge-division-free one-time-pad sumcheck blinding (`ε_zk = 0` even at
   `r_t = 0`), and pre-challenge `β`-cancellation for Diamond's virtual Stage-1 combination.

4. **Inhabited Multi-Round Adaptive Witness & Negative Teeth
   (`padCoupling_threeRound_adaptive_witness`, `tooth_mismatched_length_breaks_bijection`,
   `tooth_unpadded_commit_breaks_bijection`, `tooth_unshifted_subspace_highNovelPad_leaks_word0`):**
   Inhabits all hypotheses on a 3-round adaptive 64-bit Fiat–Shamir protocol (`2^192` coin space)
   with distinct witnesses, and proves that mismatched payload lengths, unpadded rounds, or
   unshifted LCH domains refute the bijection.
-/

namespace Dsig.Crypto.PadCouplingZk

set_option autoImplicit false

open Lean.Grind
open Dsig.Prelude.FinDist (QProb SampleDist sampleDist_tv_zero_of_bijection sampleDist_tv_zero_le)
open Dsig.Crypto.ZkSumcheckChar2 (psum psum_add psum_congr pprod pprod_congr)
open Dsig.Crypto.PadsInterpolation (subspacePt subspacePoly novelBasis interpolate
  novelBasis_eq_basis inSpan_of_poly poly_mono basis)
open Dsig.Crypto.CosetZkBaseFold (normSubspacePoly normNovelBasis normScale lchEval
  cosetPt psum_split psum_zero_of normNovelBasis_eq_pprod
  normNovelBasis_eq_scale_mul_novelBasis normScale_ne_zero normSubspacePoly_vanishes_on_subspace
  normNovelBasis_zero normNovelBasis_pos_at_zero testBit_mul_two_pow_add
  disjoint_coset_prefactor_nonzero subspacePoly_basis_ne_zero cosetPt_ne_of_ne)

/-! ## 1. Characteristic-2 Streams & Prefix-Causal Whole-Tape Triangular Bijection -/

/-- Constructive characteristic-2 abelian group (`a + a = 0`). -/
structure Char2Group (R : Type) where
  zero : R
  add : R → R → R
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_zero : ∀ a : R, add a zero = a
  add_self : ∀ a : R, add a a = zero

namespace Char2Group

theorem add_cancel_left {R : Type} (G : Char2Group R) (a b : R) :
    G.add a (G.add a b) = b := by
  rw [← G.add_assoc, G.add_self, G.zero_add]

theorem add_cancel_right {R : Type} (G : Char2Group R) (a b : R) :
    G.add (G.add a b) b = a := by
  rw [G.add_assoc, G.add_self, G.add_zero]

theorem xor_shift_elem {R : Type} (G : Char2Group R) (x y pad : R) :
    G.add x pad = G.add y (G.add pad (G.add x y)) := by
  calc G.add x pad
      = G.add pad x := G.add_comm x pad
    _ = G.add pad (G.add (G.add x y) y) := by rw [G.add_cancel_right x y]
    _ = G.add (G.add pad (G.add x y)) y := (G.add_assoc pad (G.add x y) y).symm
    _ = G.add y (G.add pad (G.add x y)) := G.add_comm _ y

/-- Canonical `Char2Group` on `BitVec w` under bitwise XOR. -/
def ofBitVec (w : Nat) : Char2Group (BitVec w) where
  zero := 0#w
  add a b := a ^^^ b
  add_assoc a b c := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, Bool.xor_assoc]
  add_comm a b := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, Bool.xor_comm]
  zero_add a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, Bool.false_xor]
  add_zero a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_zero, Bool.xor_false]
  add_self a := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_xor, Bool.xor_self, BitVec.getLsbD_zero]

/-- Canonical `Char2Group` on `UInt64` under bitwise XOR. -/
def ofUInt64 : Char2Group UInt64 where
  zero := 0
  add a b := a ^^^ b
  add_assoc a b c := by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor]
    exact (ofBitVec 64).add_assoc a.toBitVec b.toBitVec c.toBitVec
  add_comm a b := by
    apply UInt64.eq_of_toBitVec_eq
    simp only [UInt64.toBitVec_xor]
    exact (ofBitVec 64).add_comm a.toBitVec b.toBitVec
  zero_add a := by
    apply UInt64.eq_of_toBitVec_eq
    exact (ofBitVec 64).zero_add a.toBitVec
  add_zero a := by
    apply UInt64.eq_of_toBitVec_eq
    exact (ofBitVec 64).add_zero a.toBitVec
  add_self a := by
    apply UInt64.eq_of_toBitVec_eq
    exact (ofBitVec 64).add_self a.toBitVec

/-- Canonical `Char2Group` from any commutative ring satisfying `∀ a, a + a = 0`. -/
def ofCommRingChar2 {F : Type} [CommRing F] (h2 : ∀ a : F, a + a = 0) : Char2Group F where
  zero := 0
  add a b := a + b
  add_assoc := Semiring.add_assoc
  add_comm := Semiring.add_comm
  zero_add a := by rw [Semiring.add_comm, Semiring.add_zero]
  add_zero := Semiring.add_zero
  add_self := h2

end Char2Group

/-- An unbounded stream of pad elements for one commitment round. -/
abbrev PadStream (R : Type) := Nat → R

/-- A pad tape: one optional pad stream per commitment nonce. -/
abbrev PadTape (R : Type) := Nat → Option (PadStream R)

/-- The pair of payloads committed by run 1 and run 2 at a single nonce. -/
abbrev PadPair (R : Type) := List R × List R

/-- Structural lookup returning `G.zero` past the end of the list (`0` WF recursion). -/
def getAtZero {R : Type} (G : Char2Group R) : List R → Nat → R
  | [], _ => G.zero
  | x :: _, 0 => x
  | _ :: xs, i + 1 => getAtZero G xs i

theorem getAtZero_ge_length {R : Type} (G : Char2Group R) :
    ∀ (xs : List R) (i : Nat), xs.length ≤ i → getAtZero G xs i = G.zero
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: xs, i + 1, h => getAtZero_ge_length G xs i (Nat.le_of_succ_le_succ h)

/-- Mask a payload `xs` word-by-word against `pads`. -/
def maskStream {R : Type} (G : Char2Group R) (pads : PadStream R) : List R → List R
  | [] => []
  | x :: xs => G.add x (pads 0) :: maskStream G (fun i => pads (i + 1)) xs

/-- Shift a pad stream by the pointwise difference of `xs` and `ys`. -/
def shiftStream {R : Type} (G : Char2Group R) (xs ys : List R) (pads : PadStream R) : PadStream R :=
  fun i => G.add (pads i) (G.add (getAtZero G xs i) (getAtZero G ys i))

theorem maskStream_length {R : Type} (G : Char2Group R) (pads : PadStream R) :
    ∀ (xs : List R), (maskStream G pads xs).length = xs.length
  | [] => rfl
  | _ :: xs => congrArg Nat.succ (maskStream_length G (fun i => pads (i + 1)) xs)

theorem shiftStream_involutive {R : Type} (G : Char2Group R) (xs ys : List R) (pads : PadStream R) :
    shiftStream G xs ys (shiftStream G xs ys pads) = pads := by
  funext i
  exact G.add_cancel_right (pads i) (G.add (getAtZero G xs i) (getAtZero G ys i))

theorem shiftStream_symm_involutive {R : Type} (G : Char2Group R) (xs ys : List R) (pads : PadStream R) :
    shiftStream G ys xs (shiftStream G xs ys pads) = pads := by
  funext i
  unfold shiftStream
  rw [G.add_comm (getAtZero G ys i) (getAtZero G xs i)]
  exact G.add_cancel_right (pads i) (G.add (getAtZero G xs i) (getAtZero G ys i))

theorem shiftStream_same {R : Type} (G : Char2Group R) (xs : List R) (pads : PadStream R) :
    shiftStream G xs xs pads = pads := by
  funext i
  unfold shiftStream
  rw [G.add_self, G.add_zero]

theorem shiftStream_beyond {R : Type} (G : Char2Group R) (xs ys : List R) (pads : PadStream R)
    (i : Nat) (hx : xs.length ≤ i) (hy : ys.length ≤ i) :
    shiftStream G xs ys pads i = pads i := by
  unfold shiftStream
  rw [getAtZero_ge_length G xs i hx, getAtZero_ge_length G ys i hy, G.add_self, G.add_zero]

theorem maskStream_shift {R : Type} (G : Char2Group R) :
    ∀ (xs ys : List R), xs.length = ys.length → ∀ (pads : PadStream R),
      maskStream G pads xs = maskStream G (shiftStream G xs ys pads) ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | x :: xs, y :: ys, h, pads => by
    unfold maskStream
    have hHead : G.add x (pads 0) = G.add y (shiftStream G (x :: xs) (y :: ys) pads 0) :=
      G.xor_shift_elem x y (pads 0)
    have hTail : maskStream G (fun i => pads (i + 1)) xs =
        maskStream G (fun i => shiftStream G (x :: xs) (y :: ys) pads (i + 1)) ys :=
      maskStream_shift G xs ys (Nat.succ.inj h) (fun i => pads (i + 1))
    exact congr (congrArg List.cons hHead) hTail

/-- Shift every nonce of `T` by the payload pair recorded in `d`. -/
def shiftTape {R : Type} (G : Char2Group R) (d : Nat → PadPair R) (T : PadTape R) : PadTape R :=
  fun n => (T n).map (shiftStream G (d n).1 (d n).2)

/-- Constructive prefix-by-prefix preimage of `T` for the first `k` nonces. -/
def unshiftPrefix {R : Type} (G : Char2Group R) (d : PadTape R → Nat → PadPair R) (T : PadTape R) :
    Nat → PadTape R
  | 0 => T
  | k + 1 => fun m =>
    if m = k then
      (T k).map (shiftStream G (d (unshiftPrefix G d T k) k).1 (d (unshiftPrefix G d T k) k).2)
    else
      unshiftPrefix G d T k m

/-- Whole-tape inverse of `T ↦ shiftTape G (d T) T`. -/
def unshiftTape {R : Type} (G : Char2Group R) (d : PadTape R → Nat → PadPair R) (T : PadTape R) :
    PadTape R :=
  fun n => unshiftPrefix G d T (n + 1) n

theorem unshiftPrefix_lt {R : Type} (G : Char2Group R) (d : PadTape R → Nat → PadPair R)
    (T : PadTape R) :
    ∀ (k m : Nat), m < k → unshiftPrefix G d T k m = unshiftTape G d T m
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | k + 1, m, h =>
    if hm : m = k then
      hm ▸ rfl
    else by
      have hlt : m < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hm
      show (if m = k then _ else unshiftPrefix G d T k m) = unshiftTape G d T m
      rw [ite_eq_right hm]
      exact unshiftPrefix_lt G d T k m hlt

theorem unshiftTape_apply {R : Type} (G : Char2Group R) (d : PadTape R → Nat → PadPair R)
    (hd : ∀ (T T' : PadTape R) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : PadTape R) (n : Nat) :
    unshiftTape G d T n =
      (T n).map (shiftStream G (d (unshiftTape G d T) n).1 (d (unshiftTape G d T) n).2) := by
  have e : d (unshiftTape G d T) n = d (unshiftPrefix G d T n) n :=
    hd (unshiftPrefix G d T n) (unshiftTape G d T) n
      (fun m hm => (unshiftPrefix_lt G d T n m hm).symm)
  rw [e]
  show (if n = n then _ else _) = _
  rw [ite_eq_left rfl]

/-- **Right-inverse law (`shiftTape_unshiftTape`):** prefix causality makes `unshiftTape` a right
inverse to `T ↦ shiftTape G (d T) T`. -/
theorem shiftTape_unshiftTape {R : Type} (G : Char2Group R) (d : PadTape R → Nat → PadPair R)
    (hd : ∀ (T T' : PadTape R) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : PadTape R) :
    shiftTape G (d (unshiftTape G d T)) (unshiftTape G d T) = T := by
  funext n
  show (unshiftTape G d T n).map _ = T n
  rw [unshiftTape_apply G d hd T n]
  cases T n with
  | none => rfl
  | some pads => exact congrArg some (shiftStream_involutive G _ _ pads)

/-- **Left-inverse law (`unshiftTape_shiftTape`):** prefix causality makes `unshiftTape` a left
inverse to `T ↦ shiftTape G (d T) T`. -/
theorem unshiftTape_shiftTape {R : Type} (G : Char2Group R) (d : PadTape R → Nat → PadPair R)
    (hd : ∀ (T T' : PadTape R) (n : Nat), (∀ m, m < n → T' m = T m) → d T' n = d T n)
    (T : PadTape R) :
    unshiftTape G d (shiftTape G (d T) T) = T := by
  have key : ∀ (n m : Nat), m < n → unshiftTape G d (shiftTape G (d T) T) m = T m := by
    intro n
    induction n with
    | zero => intro m hm; exact absurd hm (Nat.not_lt_zero m)
    | succ k ih =>
      intro m hm
      if hmk : m = k then
        subst hmk
        rw [unshiftTape_apply G d hd]
        have e : d (unshiftTape G d (shiftTape G (d T) T)) m = d T m := hd T _ m ih
        rw [e]
        show ((T m).map _).map _ = T m
        cases T m with
        | none => rfl
        | some pads => exact congrArg some (shiftStream_involutive G _ _ pads)
      else
        exact ih m (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hm) hmk)
  funext n
  exact key (n + 1) n (Nat.lt_succ_self n)

/-! ## 2. Multi-Round Adaptive Fiat–Shamir Committed Transcript Machine -/

/-- One public framed record appended to the Fiat–Shamir transcript: domain tag, whether a pad
stream was provisioned at that nonce, explicit payload length, and masked (or raw) words. -/
structure FramedMsg (Tag R : Type) where
  tag : Tag
  provisioned : Bool
  payloadLen : Nat
  words : List R
  deriving DecidableEq, Repr

/-- Emit a framed commitment record under an optional pad stream. -/
def emitCommit {Tag R : Type} (G : Char2Group R) (tag : Tag) (xs : List R) :
    Option (PadStream R) → FramedMsg Tag R
  | some pads => ⟨tag, true, xs.length, maskStream G pads xs⟩
  | none => ⟨tag, false, xs.length, xs⟩

theorem emitCommit_shift {Tag R : Type} (G : Char2Group R) (tag : Tag) (xs ys : List R)
    (hLen : xs.length = ys.length) (pads : PadStream R) :
    emitCommit G tag ys (some (shiftStream G xs ys pads)) = emitCommit G tag xs (some pads) := by
  simp only [emitCommit, hLen, maskStream_shift G xs ys hLen pads]

/-- One step of a multi-round public-coin / Fiat–Shamir protocol with secret witness `W`. -/
inductive FsStep (W Ch Tag R : Type) where
  | commit (tag : Tag) (payload : W → List Ch → List R)
  | publicMsg (tag : Tag) (pubWords : List Ch → List R)
  | squeeze (ro : List (FramedMsg Tag R) → Ch)

/-- Machine state of an adaptive multi-round transcript run. -/
structure FsState (Ch Tag R : Type) where
  transcript : List (FramedMsg Tag R)
  challenges : List Ch
  nonce : Nat
  padTape : PadTape R

/-- Public observation projection erasing the private `padTape` field. -/
structure PublicFsOut (Ch Tag R : Type) where
  transcript : List (FramedMsg Tag R)
  challenges : List Ch
  nonce : Nat
  deriving DecidableEq, Repr

def retapeFs {Ch Tag R : Type} (T : PadTape R) (st : FsState Ch Tag R) : FsState Ch Tag R :=
  { st with padTape := T }

def eraseTapeFs {Ch Tag R : Type} (st : FsState Ch Tag R) : PublicFsOut Ch Tag R :=
  ⟨st.transcript, st.challenges, st.nonce⟩

@[simp] theorem eraseTapeFs_retapeFs {Ch Tag R : Type} (T : PadTape R) (st : FsState Ch Tag R) :
    eraseTapeFs (retapeFs T st) = eraseTapeFs st := rfl

def evalStep {W Ch Tag R : Type} (G : Char2Group R) (w : W) (st : FsState Ch Tag R) :
    FsStep W Ch Tag R → FsState Ch Tag R
  | .commit tag payload =>
    let xs := payload w st.challenges
    let msg := emitCommit G tag xs (st.padTape st.nonce)
    { st with transcript := st.transcript ++ [msg], nonce := st.nonce + 1 }
  | .publicMsg tag pubWords =>
    let ws := pubWords st.challenges
    { st with transcript := st.transcript ++ [⟨tag, false, ws.length, ws⟩] }
  | .squeeze ro =>
    { st with challenges := st.challenges ++ [ro st.transcript] }

def evalProg {W Ch Tag R : Type} (G : Char2Group R) :
    List (FsStep W Ch Tag R) → W → FsState Ch Tag R → FsState Ch Tag R
  | [], _, st => st
  | s :: rest, w, st => evalProg G rest w (evalStep G w st s)

/-- Count the number of `.commit` steps in a multi-round program. -/
def commitCount {W Ch Tag R : Type} : List (FsStep W Ch Tag R) → Nat
  | [] => 0
  | .commit _ _ :: rest => commitCount rest + 1
  | .publicMsg _ _ :: rest => commitCount rest
  | .squeeze _ :: rest => commitCount rest

/-- Fixed-width requirement on all committed payloads across witnesses. -/
def IsFixedWidthProg {W Ch Tag R : Type} : List (FsStep W Ch Tag R) → Prop
  | [] => True
  | .commit _ payload :: rest =>
    (∀ (chs : List Ch) (w₁ w₂ : W), (payload w₁ chs).length = (payload w₂ chs).length) ∧
      IsFixedWidthProg rest
  | .publicMsg _ _ :: rest => IsFixedWidthProg rest
  | .squeeze _ :: rest => IsFixedWidthProg rest

/-- Prefix-causal pad-shift log recording `(payload w₁ chs, payload w₂ chs)` at each nonce `n`
along `w₁`'s execution on `st`. -/
def progPadLog {W Ch Tag R : Type} (G : Char2Group R) :
    List (FsStep W Ch Tag R) → W → W → FsState Ch Tag R → Nat → PadPair R
  | [], _, _, _, _ => ([], [])
  | .commit tag payload :: rest, w₁, w₂, st, n =>
    if n = st.nonce then
      (payload w₁ st.challenges, payload w₂ st.challenges)
    else
      progPadLog G rest w₁ w₂ (evalStep G w₁ st (.commit tag payload)) n
  | .publicMsg tag pubWords :: rest, w₁, w₂, st, n =>
    progPadLog G rest w₁ w₂ (evalStep G w₁ st (.publicMsg tag pubWords)) n
  | .squeeze ro :: rest, w₁, w₂, st, n =>
    progPadLog G rest w₁ w₂ (evalStep G w₁ st (.squeeze ro)) n

theorem progPadLog_lt_nonce {W Ch Tag R : Type} (G : Char2Group R) :
    ∀ (p : List (FsStep W Ch Tag R)) (w₁ w₂ : W) (st : FsState Ch Tag R) (n : Nat),
      n < st.nonce → progPadLog G p w₁ w₂ st n = ([], [])
  | [], _, _, _, _, _ => rfl
  | .commit tag payload :: rest, w₁, w₂, st, n, hlt => by
    have hne : n ≠ st.nonce := Nat.ne_of_lt hlt
    simp only [progPadLog, hne, ↓reduceIte]
    exact progPadLog_lt_nonce G rest w₁ w₂ (evalStep G w₁ st (.commit tag payload)) n
      (Nat.lt_succ_of_lt hlt)
  | .publicMsg tag pubWords :: rest, w₁, w₂, st, n, hlt =>
    progPadLog_lt_nonce G rest w₁ w₂ (evalStep G w₁ st (.publicMsg tag pubWords)) n hlt
  | .squeeze ro :: rest, w₁, w₂, st, n, hlt =>
    progPadLog_lt_nonce G rest w₁ w₂ (evalStep G w₁ st (.squeeze ro)) n hlt

/-- **Prefix causality of `progPadLog` (`progPadLog_prefix`):** the payload pair recorded at nonce
`n` depends on `padTape` strictly through nonces `m < n`. -/
theorem progPadLog_prefix {W Ch Tag R : Type} (G : Char2Group R) :
    ∀ (p : List (FsStep W Ch Tag R)) (w₁ w₂ : W) (st₁ st₂ : FsState Ch Tag R) (n : Nat),
      eraseTapeFs st₁ = eraseTapeFs st₂ →
      (∀ m, m < n → st₂.padTape m = st₁.padTape m) →
      progPadLog G p w₁ w₂ st₂ n = progPadLog G p w₁ w₂ st₁ n
  | [], _, _, _, _, _, _, _ => rfl
  | .commit tag payload :: rest, w₁, w₂, st₁, st₂, n, hPub, hPre => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    if hn : n < st₁.nonce then
      have hn2 : n < st₂.nonce := hNo ▸ hn
      rw [progPadLog_lt_nonce G _ w₁ w₂ st₂ n hn2, progPadLog_lt_nonce G _ w₁ w₂ st₁ n hn]
    else if heq : n = st₁.nonce then
      subst heq
      simp only [progPadLog, ← hNo, ↓reduceIte, hCh]
    else
      have hgt : st₁.nonce < n :=
        Nat.lt_of_le_of_ne (Nat.not_lt.mp hn) (fun h => heq h.symm)
      have heq2 : n ≠ st₂.nonce := hNo ▸ heq
      have hTapeAt : st₂.padTape st₂.nonce = st₁.padTape st₁.nonce := by
        rw [← hNo]
        exact hPre st₁.nonce hgt
      simp only [progPadLog, heq, heq2, ↓reduceIte]
      apply progPadLog_prefix G rest w₁ w₂
        (evalStep G w₁ st₁ (.commit tag payload))
        (evalStep G w₁ st₂ (.commit tag payload)) n _ hPre
      simp only [evalStep, eraseTapeFs, hTapeAt, hTr, hCh, hNo]
  | .publicMsg tag pubWords :: rest, w₁, w₂, st₁, st₂, n, hPub, hPre => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    simp only [progPadLog]
    apply progPadLog_prefix G rest w₁ w₂
      (evalStep G w₁ st₁ (.publicMsg tag pubWords))
      (evalStep G w₁ st₂ (.publicMsg tag pubWords)) n _ hPre
    simp only [evalStep, eraseTapeFs, hTr, hCh, hNo]
  | .squeeze ro :: rest, w₁, w₂, st₁, st₂, n, hPub, hPre => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    simp only [progPadLog]
    apply progPadLog_prefix G rest w₁ w₂
      (evalStep G w₁ st₁ (.squeeze ro))
      (evalStep G w₁ st₂ (.squeeze ro)) n _ hPre
    simp only [evalStep, eraseTapeFs, hTr, hCh, hNo]

/-- Forward whole-tape pad coupling map `padMap`. -/
def padMap {W Ch Tag R : Type} (G : Char2Group R) (p : List (FsStep W Ch Tag R))
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R) (T : PadTape R) : PadTape R :=
  shiftTape G (progPadLog G p w₁ w₂ (retapeFs T st₀)) T

/-- Inverse whole-tape pad coupling map `padUnmap`. -/
def padUnmap {W Ch Tag R : Type} (G : Char2Group R) (p : List (FsStep W Ch Tag R))
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R) (T : PadTape R) : PadTape R :=
  unshiftTape G (fun T' => progPadLog G p w₁ w₂ (retapeFs T' st₀)) T

theorem padUnmap_padMap {W Ch Tag R : Type} (G : Char2Group R) (p : List (FsStep W Ch Tag R))
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R) (T : PadTape R) :
    padUnmap G p w₁ w₂ st₀ (padMap G p w₁ w₂ st₀ T) = T :=
  unshiftTape_shiftTape G (fun T' => progPadLog G p w₁ w₂ (retapeFs T' st₀))
    (fun T₁ T₂ n hPre => progPadLog_prefix G p w₁ w₂ (retapeFs T₁ st₀) (retapeFs T₂ st₀) n rfl hPre)
    T

theorem padMap_padUnmap {W Ch Tag R : Type} (G : Char2Group R) (p : List (FsStep W Ch Tag R))
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R) (T : PadTape R) :
    padMap G p w₁ w₂ st₀ (padUnmap G p w₁ w₂ st₀ T) = T :=
  shiftTape_unshiftTape G (fun T' => progPadLog G p w₁ w₂ (retapeFs T' st₀))
    (fun T₁ T₂ n hPre => progPadLog_prefix G p w₁ w₂ (retapeFs T₁ st₀) (retapeFs T₂ st₀) n rfl hPre)
    T

/-- Every nonce consumed by `p` starting at `st.nonce` is provisioned with `some pads`. -/
def AllProvisioned {R : Type} (T : PadTape R) (start : Nat) : Nat → Prop
  | 0 => True
  | k + 1 => (∃ pads, T start = some pads) ∧ AllProvisioned T (start + 1) k

/-- A constant pad tape `fun _ => some s` is provisioned for any nonce window. -/
theorem allProvisioned_const {R : Type} (s : PadStream R) (start : Nat) :
    ∀ k : Nat, AllProvisioned (fun _ => some s) start k
  | 0 => trivial
  | k + 1 => ⟨⟨s, rfl⟩, allProvisioned_const s (start + 1) k⟩

private theorem evalProg_coupled_transport {W Ch Tag R : Type} (G : Char2Group R) :
    ∀ (p : List (FsStep W Ch Tag R)),
      IsFixedWidthProg p →
      ∀ (w₁ w₂ : W) (st₁ st₂ : FsState Ch Tag R) (log : Nat → PadPair R),
        eraseTapeFs st₁ = eraseTapeFs st₂ →
        AllProvisioned st₁.padTape st₁.nonce (commitCount p) →
        (∀ n, st₁.nonce ≤ n → log n = progPadLog G p w₁ w₂ st₁ n) →
        (∀ n, st₁.nonce ≤ n → st₂.padTape n = (st₁.padTape n).map (shiftStream G (log n).1 (log n).2)) →
        eraseTapeFs (evalProg G p w₂ st₂) = eraseTapeFs (evalProg G p w₁ st₁)
  | [], _, _, _, st₁, st₂, _, hPub, _, _, _ => hPub.symm
  | .commit tag payload :: rest, hFixedAll, w₁, w₂, st₁, st₂, log, hPub, hProvAll, hLog, hShift => by
    obtain ⟨hFixed, hRest⟩ := hFixedAll
    obtain ⟨⟨pads, hSome⟩, hProv⟩ := hProvAll
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    have hAt : log st₁.nonce = (payload w₁ st₁.challenges, payload w₂ st₁.challenges) := by
      rw [hLog st₁.nonce (Nat.le_refl _)]
      simp only [progPadLog, ↓reduceIte]
    have hTape2 : st₂.padTape st₂.nonce =
        some (shiftStream G (payload w₁ st₁.challenges) (payload w₂ st₁.challenges) pads) := by
      rw [← hNo, hShift st₁.nonce (Nat.le_refl _), hSome, hAt]
      rfl
    have hEmit : emitCommit G tag (payload w₂ st₂.challenges) (st₂.padTape st₂.nonce) =
        emitCommit G tag (payload w₁ st₁.challenges) (st₁.padTape st₁.nonce) := by
      rw [hTape2, hSome, ← hCh]
      exact emitCommit_shift G tag (payload w₁ st₁.challenges) (payload w₂ st₁.challenges)
        (hFixed st₁.challenges w₁ w₂) pads
    let st₁' := evalStep G w₁ st₁ (.commit tag payload)
    let st₂' := evalStep G w₂ st₂ (.commit tag payload)
    have hPub' : eraseTapeFs st₁' = eraseTapeFs st₂' := by
      dsimp only [st₁', st₂', evalStep, eraseTapeFs]
      rw [hEmit, hTr, hCh, hNo]
    apply evalProg_coupled_transport G rest hRest w₁ w₂ st₁' st₂' log hPub' hProv
    · intro n hn
      have hle : st₁.nonce ≤ n := Nat.le_of_lt hn
      have hne : n ≠ st₁.nonce := Nat.ne_of_gt hn
      rw [hLog n hle]
      simp only [progPadLog, hne, ↓reduceIte, st₁']
    · intro n hn
      exact hShift n (Nat.le_of_lt hn)
  | .publicMsg tag pubWords :: rest, hRest, w₁, w₂, st₁, st₂, log, hPub, hProv, hLog, hShift => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    let st₁' := evalStep G w₁ st₁ (.publicMsg tag pubWords)
    let st₂' := evalStep G w₂ st₂ (.publicMsg tag pubWords)
    have hPub' : eraseTapeFs st₁' = eraseTapeFs st₂' := by
      dsimp only [st₁', st₂', evalStep, eraseTapeFs]
      rw [hTr, hCh, hNo]
    exact evalProg_coupled_transport G rest hRest w₁ w₂ st₁' st₂' log hPub' hProv hLog hShift
  | .squeeze ro :: rest, hRest, w₁, w₂, st₁, st₂, log, hPub, hProv, hLog, hShift => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    let st₁' := evalStep G w₁ st₁ (.squeeze ro)
    let st₂' := evalStep G w₂ st₂ (.squeeze ro)
    have hPub' : eraseTapeFs st₁' = eraseTapeFs st₂' := by
      dsimp only [st₁', st₂', evalStep, eraseTapeFs]
      rw [hTr, hCh, hNo]
    exact evalProg_coupled_transport G rest hRest w₁ w₂ st₁' st₂' log hPub' hProv hLog hShift

/-- **Whole-Tape Adaptive Multi-Round Pad-Coupling Bijection (`evalProg_pad_bijection`):**
For any fixed-width multi-round adaptive Fiat–Shamir program `p` and any two witnesses `w₁, w₂`:
1. `padMap` and `padUnmap` are exact two-sided inverses on `PadTape R` (`0` Gaussian elimination,
   `0` rejection-sampling retries);
2. On every provisioned tape `T`, executing `p` under `w₂` on `padMap G p w₁ w₂ st₀ T` produces
   the exact same public transcript, adaptive challenges, and final nonce as `w₁` on `T`. -/
theorem evalProg_pad_bijection {W Ch Tag R : Type} (G : Char2Group R)
    (p : List (FsStep W Ch Tag R)) (hFixed : IsFixedWidthProg p)
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R) :
    (∀ T : PadTape R, padUnmap G p w₁ w₂ st₀ (padMap G p w₁ w₂ st₀ T) = T) ∧
    (∀ T : PadTape R, padMap G p w₁ w₂ st₀ (padUnmap G p w₁ w₂ st₀ T) = T) ∧
    (∀ T : PadTape R,
      AllProvisioned T st₀.nonce (commitCount p) →
      eraseTapeFs (evalProg G p w₂ (retapeFs (padMap G p w₁ w₂ st₀ T) st₀)) =
        eraseTapeFs (evalProg G p w₁ (retapeFs T st₀))) := by
  refine ⟨padUnmap_padMap G p w₁ w₂ st₀, padMap_padUnmap G p w₁ w₂ st₀, fun T hProv => ?_⟩
  exact evalProg_coupled_transport G p hFixed w₁ w₂
    (retapeFs T st₀) (retapeFs (padMap G p w₁ w₂ st₀ T) st₀)
    (progPadLog G p w₁ w₂ (retapeFs T st₀))
    rfl hProv (fun _ _ => rfl) (fun _ _ => rfl)

/-- Tape-blind event invariance corollary (`evalProg_pad_events`). -/
theorem evalProg_pad_events {W Ch Tag R : Type} (G : Char2Group R)
    (p : List (FsStep W Ch Tag R)) (hFixed : IsFixedWidthProg p)
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R)
    (Q : PublicFsOut Ch Tag R → Prop) (T : PadTape R)
    (hProv : AllProvisioned T st₀.nonce (commitCount p)) :
    Q (eraseTapeFs (evalProg G p w₂ (retapeFs (padMap G p w₁ w₂ st₀ T) st₀))) ↔
      Q (eraseTapeFs (evalProg G p w₁ (retapeFs T st₀))) := by
  rw [(evalProg_pad_bijection G p hFixed w₁ w₂ st₀).2.2 T hProv]

/-! ## 3. Exact `ε_zk = 0` (`SampleDist.tv = 0`) Finite Tape-Bijection Simulation -/

/-- A finite indexed sampler with inverse permutations on indices. Its forward
permutation agrees with `padMap` on the nonces `p` reads. -/
structure FinitePadSpace {W Ch Tag R : Type} (G : Char2Group R)
    (p : List (FsStep W Ch Tag R)) (st₀ : FsState Ch Tag R) where
  card : Nat
  cardPos : 0 < card
  toTape : Fin card → PadTape R
  provisioned : ∀ i : Fin card, AllProvisioned (toTape i) st₀.nonce (commitCount p)
  mapIdx : W → W → Fin card → Fin card
  unmapIdx : W → W → Fin card → Fin card
  unmap_map : ∀ (w₁ w₂ : W) (i : Fin card), unmapIdx w₁ w₂ (mapIdx w₁ w₂ i) = i
  map_unmap : ∀ (w₁ w₂ : W) (j : Fin card), mapIdx w₁ w₂ (unmapIdx w₁ w₂ j) = j
  toTape_map_eq : ∀ (w₁ w₂ : W) (i : Fin card) (n : Nat),
    st₀.nonce ≤ n → n < st₀.nonce + commitCount p →
    toTape (mapIdx w₁ w₂ i) n = padMap G p w₁ w₂ st₀ (toTape i) n

private theorem evalProg_local_tape {W Ch Tag R : Type} (G : Char2Group R) :
    ∀ (p : List (FsStep W Ch Tag R)) (w : W) (st₁ st₂ : FsState Ch Tag R),
      eraseTapeFs st₁ = eraseTapeFs st₂ →
      (∀ n, st₁.nonce ≤ n → n < st₁.nonce + commitCount p → st₁.padTape n = st₂.padTape n) →
      eraseTapeFs (evalProg G p w st₁) = eraseTapeFs (evalProg G p w st₂)
  | [], _, st₁, st₂, hPub, _ => hPub
  | .commit tag payload :: rest, w, st₁, st₂, hPub, hLoc => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    have hLt : st₁.nonce < st₁.nonce + (commitCount rest + 1) :=
      Nat.lt_add_of_pos_right (Nat.succ_pos (commitCount rest))
    have hTapeEq : st₁.padTape st₁.nonce = st₂.padTape st₂.nonce := by
      rw [← hNo]
      exact hLoc st₁.nonce (Nat.le_refl _) hLt
    apply evalProg_local_tape G rest w
      (evalStep G w st₁ (.commit tag payload))
      (evalStep G w st₂ (.commit tag payload))
    · dsimp only [evalStep, eraseTapeFs]
      rw [hTapeEq, hTr, hCh, hNo]
    · intro n hGe hUpper
      have hGe0 : st₁.nonce ≤ n := Nat.le_of_lt hGe
      have hUpper0 : n < st₁.nonce + (commitCount rest + 1) := by
        have hAssoc : (st₁.nonce + 1) + commitCount rest = st₁.nonce + (commitCount rest + 1) := by
          rw [Nat.add_assoc, Nat.add_comm 1 (commitCount rest)]
        exact hAssoc ▸ hUpper
      exact hLoc n hGe0 hUpper0
  | .publicMsg tag pubWords :: rest, w, st₁, st₂, hPub, hLoc => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    apply evalProg_local_tape G rest w
      (evalStep G w st₁ (.publicMsg tag pubWords))
      (evalStep G w st₂ (.publicMsg tag pubWords))
    · dsimp only [evalStep, eraseTapeFs]
      rw [hTr, hCh, hNo]
    · intro n hGe hUpper
      exact hLoc n hGe hUpper
  | .squeeze ro :: rest, w, st₁, st₂, hPub, hLoc => by
    have hTr : st₁.transcript = st₂.transcript := congrArg PublicFsOut.transcript hPub
    have hCh : st₁.challenges = st₂.challenges := congrArg PublicFsOut.challenges hPub
    have hNo : st₁.nonce = st₂.nonce := congrArg PublicFsOut.nonce hPub
    apply evalProg_local_tape G rest w
      (evalStep G w st₁ (.squeeze ro))
      (evalStep G w st₂ (.squeeze ro))
    · dsimp only [evalStep, eraseTapeFs]
      rw [hTr, hCh, hNo]
    · intro n hGe hUpper
      exact hLoc n hGe hUpper

/-- Sample distribution of the public transcript emitted by witness `w` over `S : FinitePadSpace`. -/
def realTranscriptDist {W Ch Tag R : Type} (G : Char2Group R)
    (p : List (FsStep W Ch Tag R)) (st₀ : FsState Ch Tag R)
    (S : FinitePadSpace G p st₀) (w : W) : SampleDist (PublicFsOut Ch Tag R) where
  card := S.card
  cardPos := S.cardPos
  sample i := eraseTapeFs (evalProg G p w (retapeFs (S.toTape i) st₀))

/-- **Exact `ε_zk = 0` Total-Variation Simulation (`padCoupling_sampleDist_tv_zero`):**
Without runtime Gaussian elimination or retry loops, any fixed-width multi-round adaptive protocol
over a `FinitePadSpace` achieves exact `SampleDist.tv = 0` (`QProb.le ... QProb.zero`) between any
two witnesses `w₁` and `w₂`. -/
theorem padCoupling_sampleDist_tv_zero {W Ch Tag R : Type} [DecidableEq Ch] [DecidableEq Tag] [DecidableEq R]
    (G : Char2Group R) (p : List (FsStep W Ch Tag R)) (hFixed : IsFixedWidthProg p)
    (st₀ : FsState Ch Tag R) (S : FinitePadSpace G p st₀) (w₁ w₂ : W) :
    (SampleDist.tv (realTranscriptDist G p st₀ S w₁) (realTranscriptDist G p st₀ S w₂)).num = 0 ∧
    QProb.le (SampleDist.tv (realTranscriptDist G p st₀ S w₁) (realTranscriptDist G p st₀ S w₂)) QProb.zero := by
  have hNum : (SampleDist.tv (realTranscriptDist G p st₀ S w₁) (realTranscriptDist G p st₀ S w₂)).num = 0 := by
    apply sampleDist_tv_zero_of_bijection
      (realTranscriptDist G p st₀ S w₁)
      (realTranscriptDist G p st₀ S w₂)
      rfl
      (S.mapIdx w₁ w₂)
      (S.unmapIdx w₁ w₂)
      (S.unmap_map w₁ w₂)
      (S.map_unmap w₁ w₂)
    intro i
    dsimp only [realTranscriptDist]
    have hLoc := evalProg_local_tape G p w₂
      (retapeFs (S.toTape (S.mapIdx w₁ w₂ i)) st₀)
      (retapeFs (padMap G p w₁ w₂ st₀ (S.toTape i)) st₀)
      rfl
      (fun n hGe hLt => S.toTape_map_eq w₁ w₂ i n hGe hLt)
    rw [hLoc]
    exact (evalProg_pad_bijection G p hFixed w₁ w₂ st₀).2.2 (S.toTape i) (S.provisioned i)
  exact ⟨hNum, sampleDist_tv_zero_le hNum⟩

/-! ## 4. Diamond Novel-Basis High-End Subspace-Vanishing Pads & Direct Affine Blinding -/

section NovelBasisAndDirectMasking

variable {F : Type} [Field F]

/-- **Diamond (2025/1015) §1.1 Novel-Basis High-End Factorization (`normNovelBasis_two_pow_add`):**
For every `ℓ : Nat` and `j < 2 ^ ℓ`, the `(2^ℓ + j)`-th normalized Lin–Chung–Han novel-basis
polynomial factors as `Ŵ_ℓ(X) · X̂_j(X)`. -/
theorem normNovelBasis_two_pow_add (β : Nat → F) {ℓ j : Nat} (hj : j < 2 ^ ℓ) (X : F) :
    normNovelBasis β (2 ^ ℓ + j) X = normSubspacePoly β ℓ X * normNovelBasis β j X := by
  have hTop : 2 ^ ℓ + j < 2 ^ (ℓ + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left hj (2 ^ ℓ)
  rw [normNovelBasis_eq_pprod β hTop X, normNovelBasis_eq_pprod β hj X]
  have hSplit : pprod (ℓ + 1) (fun b => if (2 ^ ℓ + j).testBit b then normSubspacePoly β b X else 1) =
      pprod ℓ (fun b => if (2 ^ ℓ + j).testBit b then normSubspacePoly β b X else 1) *
        (if (2 ^ ℓ + j).testBit ℓ then normSubspacePoly β ℓ X else 1) := rfl
  rw [hSplit]
  have hLow : pprod ℓ (fun b => if (2 ^ ℓ + j).testBit b then normSubspacePoly β b X else 1) =
      pprod ℓ (fun b => if j.testBit b then normSubspacePoly β b X else 1) := by
    refine pprod_congr ℓ _ _ fun b hb => ?_
    have htb := testBit_mul_two_pow_add (q := 1) (κ := ℓ) (yLo := j) (j := b) hj
    rw [Nat.one_mul] at htb
    simp only [htb, hb, ↓reduceIte]
  have hBitTop : (2 ^ ℓ + j).testBit ℓ = true := by
    have htb := testBit_mul_two_pow_add (q := 1) (κ := ℓ) (yLo := j) (j := ℓ) hj
    rw [Nat.one_mul] at htb
    have hNotLt : ¬ (ℓ < ℓ) := Nat.lt_irrefl ℓ
    simp only [htb, hNotLt, ↓reduceIte, Nat.sub_self]
    rfl
  rw [hLow, hBitTop, ite_eq_left rfl, CommRing.mul_comm]

/-- Concatenate `2^ℓ` low novel-basis coefficients `low` with `2^κ` (`κ ≤ ℓ`) high-end novel-basis
pad coefficients `pad` at positions `[2^ℓ, 2^ℓ + 2^κ)`. -/
def appendHighNovel (ℓ κ : Nat) (low pad : Nat → F) (S : Nat) : F :=
  if S < 2 ^ ℓ then
    low S
  else if S < 2 ^ ℓ + 2 ^ κ then
    pad (S - 2 ^ ℓ)
  else
    0

/-- Evaluating `appendHighNovel ℓ κ low pad` at order `ℓ + 1` equals
`lchEval β ℓ low X + Ŵ_ℓ(X) * lchEval β κ pad X`. -/
theorem lchEval_appendHighNovel (β : Nat → F) {ℓ κ : Nat} (hκ : κ ≤ ℓ)
    (low pad : Nat → F) (X : F) :
    lchEval β (ℓ + 1) (appendHighNovel ℓ κ low pad) X =
      lchEval β ℓ low X + normSubspacePoly β ℓ X * lchEval β κ pad X := by
  unfold lchEval
  have hPow : 2 ^ (ℓ + 1) = 2 ^ ℓ + 2 ^ ℓ := by rw [Nat.pow_succ, Nat.mul_two]
  rw [hPow, psum_split (2 ^ ℓ) (2 ^ ℓ)]
  have hFirst : psum (2 ^ ℓ) (fun S => appendHighNovel ℓ κ low pad S * normNovelBasis β S X) =
      psum (2 ^ ℓ) (fun S => low S * normNovelBasis β S X) := by
    refine psum_congr (2 ^ ℓ) _ _ fun S hS => ?_
    simp only [appendHighNovel, hS, ↓reduceIte]
  have hLePow : 2 ^ κ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hκ
  have hSubSplit : 2 ^ ℓ = 2 ^ κ + (2 ^ ℓ - 2 ^ κ) := (Nat.add_sub_of_le hLePow).symm
  have hSecond :
      psum (2 ^ ℓ) (fun j => appendHighNovel ℓ κ low pad (2 ^ ℓ + j) * normNovelBasis β (2 ^ ℓ + j) X) =
        normSubspacePoly β ℓ X * psum (2 ^ κ) (fun j => pad j * normNovelBasis β j X) := by
    conv => lhs; arg 1; rw [hSubSplit]
    rw [psum_split (2 ^ κ) (2 ^ ℓ - 2 ^ κ)]
    have hTailZero :
        psum (2 ^ ℓ - 2 ^ κ) (fun i =>
          appendHighNovel ℓ κ low pad (2 ^ ℓ + (2 ^ κ + i)) *
            normNovelBasis β (2 ^ ℓ + (2 ^ κ + i)) X) = 0 := by
      refine psum_zero_of _ _ fun i _ => ?_
      have hNotLow : ¬ (2 ^ ℓ + (2 ^ κ + i) < 2 ^ ℓ) :=
        Nat.not_lt_of_ge (Nat.le_add_right (2 ^ ℓ) _)
      have hNotMid : ¬ (2 ^ ℓ + (2 ^ κ + i) < 2 ^ ℓ + 2 ^ κ) :=
        Nat.not_lt_of_ge (Nat.add_le_add_left (Nat.le_add_right (2 ^ κ) i) (2 ^ ℓ))
      simp only [appendHighNovel, hNotLow, hNotMid, ↓reduceIte, Semiring.zero_mul]
    rw [hTailZero, Semiring.add_zero, ← Dsig.Crypto.ZkSumcheckChar2.psum_mul_left]
    refine psum_congr (2 ^ κ) _ _ fun j hj => ?_
    have hjℓ : j < 2 ^ ℓ := Nat.lt_of_lt_of_le hj hLePow
    have hNotLow : ¬ (2 ^ ℓ + j < 2 ^ ℓ) := Nat.not_lt_of_ge (Nat.le_add_right (2 ^ ℓ) j)
    have hMid : 2 ^ ℓ + j < 2 ^ ℓ + 2 ^ κ := Nat.add_lt_add_left hj (2 ^ ℓ)
    simp only [appendHighNovel, hNotLow, hMid, ↓reduceIte, Nat.add_sub_cancel_left,
      normNovelBasis_two_pow_add β hjℓ X]
    rw [← Semiring.mul_assoc, CommRing.mul_comm (pad j) (normSubspacePoly β ℓ X), Semiring.mul_assoc]
  rw [hFirst, hSecond]

/-- **Subspace Vanishing of High-End Novel-Basis Pads (`novelHighPad_vanishes_on_subspace`):**
At every point `subspacePt β u` (`u < 2^ℓ`) of the evaluation subspace `U_ℓ`, high-end novel-basis
pads vanish identically, leaving `lchEval β ℓ low` untouched regardless of `pad`. -/
theorem novelHighPad_vanishes_on_subspace (β : Nat → F) {ℓ κ u : Nat}
    (hκ : κ ≤ ℓ) (hu : u < 2 ^ ℓ) (low pad : Nat → F) :
    lchEval β (ℓ + 1) (appendHighNovel ℓ κ low pad) (subspacePt β u) =
      lchEval β ℓ low (subspacePt β u) := by
  rw [lchEval_appendHighNovel β hκ low pad (subspacePt β u),
    normSubspacePoly_vanishes_on_subspace β hu, Semiring.zero_mul, Semiring.add_zero]

/-- **Diamond (2025/1015) Lemma 4.4 Surjectivity of High-End Novel-Basis Pads on Disjoint Cosets
(`novelHighPad_disjoint_coset_surjective`):**
For any `κ ≤ ℓ < d0`, any `q ≤ 2^κ` distinct coset points `cosetPt β shift (qIdx i)` on a disjoint
affine coset (`shift ∉ U_{d0}`), any low data polynomial `low`, and any target fiber evaluations
`target`, there exists `pad : Nat → F` such that `appendHighNovel ℓ κ low pad` evaluates to
`target i` at every queried coset point `i < q` while agreeing identically with `low` on `U_ℓ`. -/
theorem novelHighPad_disjoint_coset_surjective (β : Nat → F) (shift : F)
    {ℓ κ d0 q : Nat} (qIdx : Nat → Nat) (low target : Nat → F)
    (hκ : κ ≤ ℓ) (hℓ : ℓ < d0) (hq : q ≤ 2 ^ κ)
    (hinj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → subspacePt β a = subspacePt β b → a = b)
    (hdisj : ∀ a b, a < 2 ^ d0 → b < 2 ^ d0 → cosetPt β shift a ≠ subspacePt β b)
    (hqIdx : ∀ i, i < q → qIdx i < 2 ^ d0)
    (hqDist : ∀ i j, i < q → j < q → i ≠ j → qIdx i ≠ qIdx j) :
    ∃ pad : Nat → F,
      (∀ u, u < 2 ^ ℓ →
        lchEval β (ℓ + 1) (appendHighNovel ℓ κ low pad) (subspacePt β u) =
          lchEval β ℓ low (subspacePt β u)) ∧
      (∀ i, i < q →
        lchEval β (ℓ + 1) (appendHighNovel ℓ κ low pad) (cosetPt β shift (qIdx i)) = target i) := by
  let x : Nat → F := fun i => cosetPt β shift (qIdx i)
  let w : Nat → F := fun i => normSubspacePoly β ℓ (x i)
  have hw : ∀ i, i < q → w i ≠ 0 := fun i hi =>
    (disjoint_coset_prefactor_nonzero β shift (Nat.le_refl ℓ) (Nat.le_of_lt hℓ)
      (hqIdx i hi) hinj hdisj).2.1 ℓ hℓ
  have hdist : ∀ i j, i < q → j < q → i ≠ j → x i ≠ x j := fun i j hi hj hij =>
    cosetPt_ne_of_ne β shift hinj (hqIdx i hi) (hqIdx j hj) (hqDist i j hi hj hij)
  obtain ⟨g, hg, hgx⟩ := interpolate x
    (fun i => (target i - lchEval β ℓ low (x i)) * (w i)⁻¹) q hdist
  obtain ⟨C, _, hlead, hbasis⟩ := novelBasis_eq_basis β
  obtain ⟨p, hp⟩ := inSpan_of_poly C hlead (poly_mono hq hg)
  let pad : Nat → F := fun j => p j * (normScale β j)⁻¹
  have hnorm : ∀ b, b < d0 → subspacePoly β b (β b) ≠ 0 :=
    fun b hb => subspacePoly_basis_ne_zero β hb hinj
  have hPadEval : ∀ α, lchEval β κ pad α = g α := by
    intro α
    rw [hp α]
    unfold lchEval
    refine psum_congr (2 ^ κ) _ _ fun j hj => ?_
    have hκd0 : κ ≤ d0 := Nat.le_trans hκ (Nat.le_of_lt hℓ)
    have hj_d0 : j < 2 ^ d0 :=
      Nat.lt_of_lt_of_le hj (Nat.pow_le_pow_right (by decide) hκd0)
    have hsc : normScale β j ≠ 0 := normScale_ne_zero β hj_d0 hnorm
    rw [normNovelBasis_eq_scale_mul_novelBasis, hbasis j α]
    have hinv := Field.mul_inv_cancel hsc
    dsimp only [pad]
    calc p j * (normScale β j)⁻¹ * (normScale β j * basis C j α)
        = p j * ((normScale β j * (normScale β j)⁻¹) * basis C j α) := by
            rw [Semiring.mul_assoc (p j), ← Semiring.mul_assoc (normScale β j)⁻¹,
              CommRing.mul_comm (normScale β j)⁻¹ (normScale β j)]
      _ = p j * basis C j α := by rw [hinv, Semiring.one_mul]
  refine ⟨pad, fun u hu => novelHighPad_vanishes_on_subspace β hκ hu low pad, fun i hi => ?_⟩
  rw [lchEval_appendHighNovel β hκ low pad (x i), hPadEval (x i), hgx i hi]
  have hwinv := Field.mul_inv_cancel (hw i hi)
  calc lchEval β ℓ low (x i) + w i * ((target i - lchEval β ℓ low (x i)) * (w i)⁻¹)
      = lchEval β ℓ low (x i) + (target i - lchEval β ℓ low (x i)) * (w i * (w i)⁻¹) := by grind
    _ = lchEval β ℓ low (x i) + (target i - lchEval β ℓ low (x i)) := by rw [hwinv]; grind
    _ = target i := by grind

end NovelBasisAndDirectMasking

/-! ### Direct Characteristic-2 Sumcheck One-Time-Pad & Diamond Virtual Combination Algebra -/

section DirectChar2Masking

variable {R : Type} [CommRing R]

/-- Telescoping degree-2 characteristic-2 one-time-pad sumcheck mask polynomial:
`m_t(X) = μ₀ + X * (Δ + μ₂) + X² * μ₂`. Requires **zero** division by round challenges `r_t`. -/
def otpRoundPoly (μ₀ μ₂ Δ X : R) : R :=
  μ₀ + X * (Δ + μ₂) + (X * X) * μ₂

/-- **Exact Hypercube Sum Preservation (`otpRoundPoly_sum01`):**
Over any characteristic-2 commutative ring (`∀ a, a + a = 0`), `m_t(0) + m_t(1) = Δ` identically
for every `(μ₀, μ₂)`. -/
theorem otpRoundPoly_sum01 (h2 : ∀ a : R, a + a = 0) (μ₀ μ₂ Δ : R) :
    otpRoundPoly μ₀ μ₂ Δ 0 + otpRoundPoly μ₀ μ₂ Δ 1 = Δ := by
  unfold otpRoundPoly
  simp only [Semiring.zero_mul, Semiring.add_zero, Semiring.one_mul]
  have hCancel₂ : Δ + μ₂ + μ₂ = Δ := (Char2Group.ofCommRingChar2 h2).add_cancel_right Δ μ₂
  rw [Semiring.add_assoc μ₀ (Δ + μ₂) μ₂, hCancel₂]
  exact (Char2Group.ofCommRingChar2 h2).add_cancel_left μ₀ Δ

/-- **Zero-Bad-Coin Sumcheck Round Bijection (`otpRoundPoly_round_bijection`):**
Shifting `(μ₀, μ₂)` by `(c₀₁ + c₀₂, c₂₁ + c₂₂)` is a self-inverse bijection preserving the masked
round message `(c₀ + μ₀, c₂ + μ₂)` for **every** verifier challenge `r ∈ R` (`r = 0` included!). -/
theorem otpRoundPoly_round_bijection (h2 : ∀ a : R, a + a = 0)
    (c₀₁ c₂₁ c₀₂ c₂₂ μ₀ μ₂ : R) :
    let μ₀' := μ₀ + (c₀₁ + c₀₂)
    let μ₂' := μ₂ + (c₂₁ + c₂₂)
    (μ₀' + (c₀₁ + c₀₂) = μ₀) ∧
    (μ₂' + (c₂₁ + c₂₂) = μ₂) ∧
    (c₀₂ + μ₀' = c₀₁ + μ₀) ∧
    (c₂₂ + μ₂' = c₂₁ + μ₂) := by
  let G := Char2Group.ofCommRingChar2 h2
  refine ⟨G.add_cancel_right μ₀ (c₀₁ + c₀₂), G.add_cancel_right μ₂ (c₂₁ + c₂₂),
    (G.xor_shift_elem c₀₁ c₀₂ μ₀).symm, (G.xor_shift_elem c₂₁ c₂₂ μ₂).symm⟩

/-- The two masked evaluations agree for every candidate challenge. The combined
pad and the virtual polynomial agree at that same challenge. -/
theorem diamondVirtualComb_identities (h2 : ∀ a : R, a + a = 0)
    (ip : (Nat → R) → R)
    (hIpAdd : ∀ a b : Nat → R, ip (fun i => a i + b i) = ip a + ip b)
    (hIpScale : ∀ (c : R) (a : Nat → R), ip (fun i => c * a i) = c * ip a)
    (P₁ P₂ M : Nat → R) (σ τ β : R) :
    let ΔP : Nat → R := fun i => P₁ i + P₂ i
    let ΔC : R := ip P₁ + ip P₂
    let σ' : R := σ + ΔC
    let τ' : R := τ + β * ΔC
    let M' : Nat → R := fun i => M i + β * ΔP i
    (ip P₂ + σ' = ip P₁ + σ) ∧
    (ip M' + τ' = ip M + τ) ∧
    (β * σ' + τ' = β * σ + τ) ∧
    (∀ i, β * P₂ i + M' i = β * P₁ i + M i) := by
  let G := Char2Group.ofCommRingChar2 h2
  intro ΔP ΔC σ' τ' M'
  have hIpΔ : ip ΔP = ΔC := hIpAdd P₁ P₂
  have hCancel : β * ΔC + (β * ΔC + τ) = τ := G.add_cancel_left (β * ΔC) τ
  refine ⟨(G.xor_shift_elem (ip P₁) (ip P₂) σ).symm, ?_, ?_, fun i => ?_⟩
  · show ip (fun i => M i + β * ΔP i) + (τ + β * ΔC) = ip M + τ
    rw [hIpAdd M (fun i => β * ΔP i), hIpScale β ΔP, hIpΔ,
      Semiring.add_comm τ (β * ΔC), Semiring.add_assoc (ip M), hCancel]
  · show β * (σ + ΔC) + (τ + β * ΔC) = β * σ + τ
    rw [Semiring.left_distrib β σ ΔC,
      Semiring.add_comm τ (β * ΔC), Semiring.add_assoc (β * σ), hCancel]
  · show β * P₂ i + (M i + β * (P₁ i + P₂ i)) = β * P₁ i + M i
    have hDist : β * (P₁ i + P₂ i) = β * P₁ i + β * P₂ i := Semiring.left_distrib β (P₁ i) (P₂ i)
    rw [hDist]
    exact (G.xor_shift_elem (β * P₁ i) (β * P₂ i) (M i)).symm

/-- Append both masked evaluations to the current transcript in a single frame.
The input to this step contains no challenge from the new frame. -/
def diamondFrame (h2 : ∀ a : R, a + a = 0) (st : FsState R Nat R) (tag : Nat)
    (ip : (Nat → R) → R) (P M : Nat → R) (σ τ : R) : FsState R Nat R :=
  evalStep (Char2Group.ofCommRingChar2 h2) P st
    (.publicMsg tag (fun _ => [ip P + σ, ip M + τ]))

/-- Execute the pre-challenge frame, then squeeze. All candidate shifts give the
same frame, so the challenge read from that frame selects a consistent shift
without a fixed-point assumption. Both executions append that very challenge. -/
theorem diamondVirtualComb_causal_cancellation (h2 : ∀ a : R, a + a = 0)
    (ip : (Nat → R) → R)
    (hIpAdd : ∀ a b : Nat → R, ip (fun i => a i + b i) = ip a + ip b)
    (hIpScale : ∀ (c : R) (a : Nat → R), ip (fun i => c * a i) = c * ip a)
    (P₁ P₂ M : Nat → R) (σ τ : R) (st : FsState R Nat R) (tag : Nat)
    (ro : List (FramedMsg Nat R) → R) :
    let G := Char2Group.ofCommRingChar2 h2
    let ΔC := ip P₁ + ip P₂
    let σ' := σ + ΔC
    let τ' := fun b => τ + b * ΔC
    let M' := fun b i => M i + b * (P₁ i + P₂ i)
    let left := diamondFrame h2 st tag ip P₁ M σ τ
    let right := fun b => diamondFrame h2 st tag ip P₂ (M' b) σ' (τ' b)
    let β := ro left.transcript
    (∀ b, right b = left) ∧
    (evalStep G P₁ left (.squeeze ro)).challenges = st.challenges ++ [β] ∧
    (evalStep G P₂ (right β) (.squeeze ro)).challenges = st.challenges ++ [β] ∧
    ip P₂ + σ' = ip P₁ + σ ∧ ip (M' β) + τ' β = ip M + τ ∧
    β * σ' + τ' β = β * σ + τ ∧
    (∀ i, β * P₂ i + M' β i = β * P₁ i + M i) := by
  intro G ΔC σ' τ' M' left right β
  have ids := diamondVirtualComb_identities h2 ip hIpAdd hIpScale P₁ P₂ M σ τ
  have eq : ∀ b, right b = left := by
    intro b
    have e₁ : ip P₂ + σ' = ip P₁ + σ := (ids b).1
    have e₂ : ip (M' b) + τ' b = ip M + τ := (ids b).2.1
    dsimp only [right, left, diamondFrame, evalStep]
    rw [e₁, e₂]
  exact ⟨eq, rfl, by rw [eq β]; rfl, ids β⟩

/-- Changing the second masked evaluation without compensating its pad changes
the pre-squeeze transcript, even if the first evaluation still matches. -/
#tooth tooth_diamond_uncompensated_frame :
    ∀ (h2 : ∀ a : R, a + a = 0) (st : FsState R Nat R) (tag : Nat)
      (ip : (Nat → R) → R) (P M M' : Nat → R) (σ τ : R), ip M ≠ ip M' →
      (diamondFrame h2 st tag ip P M σ τ).transcript ≠
        (diamondFrame h2 st tag ip P M' σ τ).transcript := by
  intro h2 st tag ip P M M' σ τ hdiff he
  dsimp only [diamondFrame, evalStep] at he
  have hw := congrArg FramedMsg.words (List.cons.inj (List.append_inj_right' he rfl)).1
  have hlast : ip M + τ = ip M' + τ := (List.cons.inj (List.cons.inj hw).2).1
  let G := Char2Group.ofCommRingChar2 h2
  apply hdiff
  exact (G.add_cancel_right (ip M) τ).symm.trans
    ((congrArg (fun a => G.add a τ) hlast).trans (G.add_cancel_right (ip M') τ))

theorem diamondVirtualComb_involutive (h2 : ∀ a : R, a + a = 0)
    (ΔP M : Nat → R) (ΔC σ τ β : R) :
    let σ' := σ + ΔC
    let τ' := τ + β * ΔC
    let M' : Nat → R := fun i => M i + β * ΔP i
    (σ' + ΔC = σ) ∧
    (τ' + β * ΔC = τ) ∧
    ((fun i => M' i + β * ΔP i) = M) := by
  let G := Char2Group.ofCommRingChar2 h2
  refine ⟨G.add_cancel_right σ ΔC, G.add_cancel_right τ (β * ΔC), ?_⟩
  funext i
  exact G.add_cancel_right (M i) (β * ΔP i)

end DirectChar2Masking

/-! ## 5. Inhabited Multi-Round Adaptive Positive Witness & Negative `#tooth` Theorems -/

/-- Three-tuple secret 64-bit witness `(s₀, s₁, s₂)` over `UInt64`. -/
abbrev ThreeRoundWitness64 := UInt64 × UInt64 × UInt64

/-- Deterministic Fiat–Shamir challenge squeeze folding all masked 64-bit words seen so far. -/
def squeezeU64 (tr : List (FramedMsg Nat UInt64)) : UInt64 :=
  tr.foldl (fun acc m => m.words.foldl (· ^^^ ·) (acc ^^^ UInt64.ofNat m.tag)) 0x9E3779B97F4A7C15

/-- Concrete 3-round adaptive 64-bit Fiat–Shamir protocol:
1. Round 0 commits secret `w.1` under tag `1`;
2. Squeezes adaptive challenge `ch₀` from the masked Round-0 transcript;
3. Round 1 commits `w.2.1 &&& ch₀` under tag `2` (adaptive shift depends on Round 0's pad!);
4. Squeezes adaptive challenge `ch₁` from the masked Round-0..1 transcript;
5. Round 2 commits `w.2.2 ^^^ ch₀ ^^^ ch₁` under tag `3`. -/
def adaptiveThreeRoundProg64 : List (FsStep ThreeRoundWitness64 UInt64 Nat UInt64) :=
  [ .commit 1 (fun w _ => [w.1]),
    .squeeze squeezeU64,
    .commit 2 (fun w chs => [w.2.1 &&& chs.headD 0]),
    .squeeze squeezeU64,
    .commit 3 (fun w chs => [w.2.2 ^^^ chs.headD 0 ^^^ chs.getLastD 0]) ]

theorem adaptiveThreeRoundProg64_fixedWidth : IsFixedWidthProg adaptiveThreeRoundProg64 :=
  ⟨fun _ _ _ => rfl, ⟨fun _ _ _ => rfl, ⟨fun _ _ _ => rfl, trivial⟩⟩⟩

private abbrev u64Base : Nat := 2 ^ 64

private theorem u64Base_pos : 0 < u64Base := Nat.two_pow_pos 64

private theorem u64_radix_step {B a m : Nat} (ha : a < B) (hm : m < B * B) :
    a + B * m < B * (B * B) := by
  have hm1 : m + 1 ≤ B * B := Nat.succ_le_of_lt hm
  have hMul : B * (m + 1) ≤ B * (B * B) := Nat.mul_le_mul_left B hm1
  have hStep : B * m + a < B * m + B := Nat.add_lt_add_left ha (B * m)
  rw [Nat.add_comm a (B * m)]
  exact Nat.lt_of_lt_of_le hStep (by rw [Nat.mul_add, Nat.mul_one] at hMul; exact hMul)

private theorem u64_radix_pair {B b c : Nat} (hb : b < B) (hc : c < B) :
    b + B * c < B * B := by
  have hc1 : c + 1 ≤ B := Nat.succ_le_of_lt hc
  have hMul : B * (c + 1) ≤ B * B := Nat.mul_le_mul_left B hc1
  have hStep : B * c + b < B * c + B := Nat.add_lt_add_left hb (B * c)
  rw [Nat.add_comm b (B * c)]
  exact Nat.lt_of_lt_of_le hStep (by rw [Nat.mul_add, Nat.mul_one] at hMul; exact hMul)

private def decodeTapeU64x3 (i : Fin (u64Base * (u64Base * u64Base))) : PadTape UInt64 :=
  let v := i.val
  let a := UInt64.ofNat (v % u64Base)
  let b := UInt64.ofNat ((v / u64Base) % u64Base)
  let c := UInt64.ofNat (v / (u64Base * u64Base))
  fun n =>
    match n with
    | 0 => some (fun k => if k = 0 then a else 0)
    | 1 => some (fun k => if k = 0 then b else 0)
    | 2 => some (fun k => if k = 0 then c else 0)
    | _ => none

private def encodeTapeU64x3 (T : PadTape UInt64) : Fin (u64Base * (u64Base * u64Base)) :=
  let a : UInt64 := match T 0 with | some p => p 0 | none => 0
  let b : UInt64 := match T 1 with | some p => p 0 | none => 0
  let c : UInt64 := match T 2 with | some p => p 0 | none => 0
  ⟨a.toNat + u64Base * (b.toNat + u64Base * c.toNat),
   u64_radix_step a.toBitVec.isLt (u64_radix_pair b.toBitVec.isLt c.toBitVec.isLt)⟩

private theorem encode_decode_u64x3 (i : Fin (u64Base * (u64Base * u64Base))) :
    encodeTapeU64x3 (decodeTapeU64x3 i) = i := by
  apply Fin.ext
  dsimp only [encodeTapeU64x3, decodeTapeU64x3]
  have hModA : (i.val % u64Base) % u64Base = i.val % u64Base :=
    Nat.mod_eq_of_lt (Nat.mod_lt i.val u64Base_pos)
  have hModB : ((i.val / u64Base) % u64Base) % u64Base = (i.val / u64Base) % u64Base :=
    Nat.mod_eq_of_lt (Nat.mod_lt (i.val / u64Base) u64Base_pos)
  have hCLt : i.val / (u64Base * u64Base) < u64Base :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm (u64Base * u64Base) u64Base]; exact i.isLt)
  have hModC : (i.val / (u64Base * u64Base)) % u64Base = i.val / (u64Base * u64Base) :=
    Nat.mod_eq_of_lt hCLt
  have hToNat (x : Nat) : (UInt64.ofNat x).toNat = x % u64Base := UInt64.toNat_ofNat
  simp only [↓reduceIte, hToNat, hModA, hModB, hModC]
  rw [← Nat.div_div_eq_div_mul i.val u64Base u64Base,
    Nat.mod_add_div (i.val / u64Base) u64Base,
    Nat.mod_add_div i.val u64Base]

private theorem u64_ofNat_toNat (x : UInt64) : UInt64.ofNat x.toNat = x :=
  UInt64.ofNat_toNat

private theorem decode_encode_at (T : PadTape UInt64)
    (h0 : ∃ a, T 0 = some (fun k => if k = 0 then a else 0))
    (h1 : ∃ b, T 1 = some (fun k => if k = 0 then b else 0))
    (h2 : ∃ c, T 2 = some (fun k => if k = 0 then c else 0))
    (hHi : ∀ n, 3 ≤ n → T n = none) :
    decodeTapeU64x3 (encodeTapeU64x3 T) = T := by
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h1
  obtain ⟨c, hc⟩ := h2
  have haLt : a.toNat < u64Base := a.toBitVec.isLt
  have hbLt : b.toNat < u64Base := b.toBitVec.isLt
  have hVal : (encodeTapeU64x3 T).val = a.toNat + u64Base * (b.toNat + u64Base * c.toNat) := by
    dsimp only [encodeTapeU64x3]
    rw [ha, hb, hc]
    simp only [↓reduceIte]
  have hExtA : (encodeTapeU64x3 T).val % u64Base = a.toNat := by
    rw [hVal, Nat.mul_comm u64Base _, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt haLt
  have hDiv1 : (encodeTapeU64x3 T).val / u64Base = b.toNat + u64Base * c.toNat := by
    rw [hVal, Nat.mul_comm u64Base _, Nat.add_mul_div_right _ _ u64Base_pos,
      Nat.div_eq_of_lt haLt, Nat.zero_add]
  have hExtB : ((encodeTapeU64x3 T).val / u64Base) % u64Base = b.toNat := by
    rw [hDiv1, Nat.mul_comm u64Base _, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt hbLt
  have hExtC : (encodeTapeU64x3 T).val / (u64Base * u64Base) = c.toNat := by
    rw [← Nat.div_div_eq_div_mul, hDiv1, Nat.mul_comm u64Base _,
      Nat.add_mul_div_right _ _ u64Base_pos, Nat.div_eq_of_lt hbLt, Nat.zero_add]
  funext n
  cases n with
  | zero =>
    change some (fun k => if k = 0 then UInt64.ofNat ((encodeTapeU64x3 T).val % u64Base) else 0) = T 0
    rw [hExtA, u64_ofNat_toNat, ha]
  | succ n1 =>
    cases n1 with
    | zero =>
      change some (fun k => if k = 0 then UInt64.ofNat (((encodeTapeU64x3 T).val / u64Base) % u64Base) else 0) = T 1
      rw [hExtB, u64_ofNat_toNat, hb]
    | succ n2 =>
      cases n2 with
      | zero =>
        change some (fun k => if k = 0 then UInt64.ofNat ((encodeTapeU64x3 T).val / (u64Base * u64Base)) else 0) = T 2
        rw [hExtC, u64_ofNat_toNat, hc]
      | succ n3 =>
        change none = T (n3 + 3)
        exact (hHi (n3 + 3) (Nat.le_add_left 3 n3)).symm

private theorem shift_singleWord_shape (pair : PadPair UInt64) (a : UInt64)
    (h1 : pair.1.length ≤ 1) (h2 : pair.2.length ≤ 1) :
    ∃ a', shiftStream Char2Group.ofUInt64 pair.1 pair.2 (fun k => if k = 0 then a else 0) =
      (fun k => if k = 0 then a' else 0) := by
  refine ⟨shiftStream Char2Group.ofUInt64 pair.1 pair.2 (fun k => if k = 0 then a else 0) 0, ?_⟩
  funext k
  if hk : k = 0 then
    subst hk; rfl
  else
    have hGe1 : 1 ≤ k := Nat.pos_of_ne_zero hk
    rw [ite_eq_right hk,
      shiftStream_beyond Char2Group.ofUInt64 pair.1 pair.2 _ k
        (Nat.le_trans h1 hGe1) (Nat.le_trans h2 hGe1),
      ite_eq_right hk]

private def MaxCommitLen {W Ch Tag R : Type} (k : Nat) : List (FsStep W Ch Tag R) → Prop
  | [] => True
  | .commit _ payload :: rest =>
    (∀ (w : W) (chs : List Ch), (payload w chs).length ≤ k) ∧ MaxCommitLen k rest
  | .publicMsg _ _ :: rest => MaxCommitLen k rest
  | .squeeze _ :: rest => MaxCommitLen k rest

private theorem progPadLog_len_le {W Ch Tag R : Type} (G : Char2Group R) (k : Nat) :
    ∀ (p : List (FsStep W Ch Tag R)),
      MaxCommitLen k p →
      ∀ (w₁ w₂ : W) (st : FsState Ch Tag R) (n : Nat),
        (progPadLog G p w₁ w₂ st n).1.length ≤ k ∧ (progPadLog G p w₁ w₂ st n).2.length ≤ k
  | [], _, _, _, _, _ => ⟨Nat.zero_le k, Nat.zero_le k⟩
  | .commit tag payload :: rest, hMax, w₁, w₂, st, n =>
    if h : n = st.nonce then by
      obtain ⟨hCur, _⟩ := hMax
      simp only [progPadLog, h, ↓reduceIte]
      exact ⟨hCur w₁ st.challenges, hCur w₂ st.challenges⟩
    else by
      obtain ⟨_, hRest⟩ := hMax
      simp only [progPadLog, h, ↓reduceIte]
      exact progPadLog_len_le G k rest hRest w₁ w₂ (evalStep G w₁ st (.commit tag payload)) n
  | .publicMsg tag pubWords :: rest, hRest, w₁, w₂, st, n =>
    progPadLog_len_le G k rest hRest w₁ w₂ (evalStep G w₁ st (.publicMsg tag pubWords)) n
  | .squeeze ro :: rest, hRest, w₁, w₂, st, n =>
    progPadLog_len_le G k rest hRest w₁ w₂ (evalStep G w₁ st (.squeeze ro)) n

private theorem progPadLog_threeRound_len_le_one (w₁ w₂ : ThreeRoundWitness64)
    (st : FsState UInt64 Nat UInt64) (n : Nat) :
    (progPadLog Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st n).1.length ≤ 1 ∧
    (progPadLog Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st n).2.length ≤ 1 :=
  progPadLog_len_le Char2Group.ofUInt64 1 adaptiveThreeRoundProg64
    ⟨fun _ _ => Nat.le_refl 1, ⟨fun _ _ => Nat.le_refl 1, ⟨fun _ _ => Nat.le_refl 1, trivial⟩⟩⟩
    w₁ w₂ st n

private theorem decode_encode_padMap64 (w₁ w₂ : ThreeRoundWitness64)
    (i : Fin (u64Base * (u64Base * u64Base))) :
    let st₀ : FsState UInt64 Nat UInt64 := ⟨[], [], 0, fun _ => none⟩
    decodeTapeU64x3 (encodeTapeU64x3 (padMap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st₀ (decodeTapeU64x3 i))) =
      padMap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st₀ (decodeTapeU64x3 i) := by
  intro st₀
  let T := decodeTapeU64x3 i
  let log := progPadLog Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ (retapeFs T st₀)
  apply decode_encode_at
  · obtain ⟨hL1, hL2⟩ := progPadLog_threeRound_len_le_one w₁ w₂ (retapeFs T st₀) 0
    obtain ⟨a', ha'⟩ := shift_singleWord_shape (log 0) (UInt64.ofNat (i.val % u64Base)) hL1 hL2
    exact ⟨a', congrArg some ha'⟩
  · obtain ⟨hL1, hL2⟩ := progPadLog_threeRound_len_le_one w₁ w₂ (retapeFs T st₀) 1
    obtain ⟨b', hb'⟩ := shift_singleWord_shape (log 1) (UInt64.ofNat ((i.val / u64Base) % u64Base)) hL1 hL2
    exact ⟨b', congrArg some hb'⟩
  · obtain ⟨hL1, hL2⟩ := progPadLog_threeRound_len_le_one w₁ w₂ (retapeFs T st₀) 2
    obtain ⟨c', hc'⟩ := shift_singleWord_shape (log 2) (UInt64.ofNat (i.val / (u64Base * u64Base))) hL1 hL2
    exact ⟨c', congrArg some hc'⟩
  · intro n hn
    cases n with
    | zero => exact absurd hn (by decide)
    | succ n1 =>
      cases n1 with
      | zero => exact absurd hn (by decide)
      | succ n2 =>
        cases n2 with
        | zero => exact absurd hn (by decide)
        | succ _ => rfl

private theorem decode_encode_padUnmap64 (w₁ w₂ : ThreeRoundWitness64)
    (j : Fin (u64Base * (u64Base * u64Base))) :
    let st₀ : FsState UInt64 Nat UInt64 := ⟨[], [], 0, fun _ => none⟩
    decodeTapeU64x3 (encodeTapeU64x3 (padUnmap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st₀ (decodeTapeU64x3 j))) =
      padUnmap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st₀ (decodeTapeU64x3 j) := by
  intro st₀
  let T := decodeTapeU64x3 j
  let U := padUnmap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ st₀ T
  have hPre : ∀ T₁ T₂ n, (∀ m, m < n → T₂ m = T₁ m) →
      progPadLog Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ (retapeFs T₂ st₀) n =
        progPadLog Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ (retapeFs T₁ st₀) n :=
    fun T₁ T₂ n h => progPadLog_prefix Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂
      (retapeFs T₁ st₀) (retapeFs T₂ st₀) n rfl h
  apply decode_encode_at
  · have hApp := unshiftTape_apply Char2Group.ofUInt64 _ hPre T 0
    obtain ⟨hL1, hL2⟩ := progPadLog_threeRound_len_le_one w₁ w₂ (retapeFs U st₀) 0
    obtain ⟨a', ha'⟩ := shift_singleWord_shape _ (UInt64.ofNat (j.val % u64Base)) hL1 hL2
    exact ⟨a', hApp.trans (congrArg some ha')⟩
  · have hApp := unshiftTape_apply Char2Group.ofUInt64 _ hPre T 1
    obtain ⟨hL1, hL2⟩ := progPadLog_threeRound_len_le_one w₁ w₂ (retapeFs U st₀) 1
    obtain ⟨b', hb'⟩ := shift_singleWord_shape _ (UInt64.ofNat ((j.val / u64Base) % u64Base)) hL1 hL2
    exact ⟨b', hApp.trans (congrArg some hb')⟩
  · have hApp := unshiftTape_apply Char2Group.ofUInt64 _ hPre T 2
    obtain ⟨hL1, hL2⟩ := progPadLog_threeRound_len_le_one w₁ w₂ (retapeFs U st₀) 2
    obtain ⟨c', hc'⟩ := shift_singleWord_shape _ (UInt64.ofNat (j.val / (u64Base * u64Base))) hL1 hL2
    exact ⟨c', hApp.trans (congrArg some hc')⟩
  · intro n hn
    have hApp := unshiftTape_apply Char2Group.ofUInt64 _ hPre T n
    have hTNone : T n = none := by
      cases n with
      | zero => exact absurd hn (by decide)
      | succ n1 =>
        cases n1 with
        | zero => exact absurd hn (by decide)
        | succ n2 =>
          cases n2 with
          | zero => exact absurd hn (by decide)
          | succ _ => rfl
    rw [hTNone] at hApp
    exact hApp

/-- Constructive `2^192`-coin (`(UInt64)^3`) finite pad space for `adaptiveThreeRoundProg64`. -/
def threeRoundFinSpace64 :
    FinitePadSpace Char2Group.ofUInt64 adaptiveThreeRoundProg64
      ⟨[], [], 0, fun _ => none⟩ where
  card := u64Base * (u64Base * u64Base)
  cardPos := Nat.mul_pos u64Base_pos (Nat.mul_pos u64Base_pos u64Base_pos)
  toTape := decodeTapeU64x3
  provisioned := fun _ => ⟨⟨_, rfl⟩, ⟨⟨_, rfl⟩, ⟨⟨_, rfl⟩, trivial⟩⟩⟩
  mapIdx := fun w₁ w₂ i =>
    encodeTapeU64x3 (padMap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂
      ⟨[], [], 0, fun _ => none⟩ (decodeTapeU64x3 i))
  unmapIdx := fun w₁ w₂ j =>
    encodeTapeU64x3 (padUnmap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂
      ⟨[], [], 0, fun _ => none⟩ (decodeTapeU64x3 j))
  unmap_map := fun w₁ w₂ i => by
    rw [decode_encode_padMap64 w₁ w₂ i,
      padUnmap_padMap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ _ (decodeTapeU64x3 i),
      encode_decode_u64x3 i]
  map_unmap := fun w₁ w₂ j => by
    rw [decode_encode_padUnmap64 w₁ w₂ j,
      padMap_padUnmap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂ _ (decodeTapeU64x3 j),
      encode_decode_u64x3 j]
  toTape_map_eq := fun w₁ w₂ i n _ _ => by
    rw [decode_encode_padMap64 w₁ w₂ i]

/-- Hold the second and every subsequent pad fixed. The two adjacent sampler
indices change only the first word. Observe the second pad after coupling. -/
def SecondShiftDiffers (w₁ w₂ : ThreeRoundWitness64) : Prop :=
  let tape := threeRoundFinSpace64.toTape
  let word := fun (T : PadTape UInt64) n => (T n).map (fun pads => pads 0)
  let shift := padMap Char2Group.ofUInt64 adaptiveThreeRoundProg64 w₁ w₂
    ⟨[], [], 0, fun _ => none⟩
  let i : Fin threeRoundFinSpace64.card := ⟨0, by decide⟩
  let j : Fin threeRoundFinSpace64.card := ⟨1, by decide⟩
  word (tape i) 0 ≠ word (tape j) 0 ∧
    (∀ n, tape i (n + 1) = tape j (n + 1)) ∧
    word (shift (tape i)) 1 ≠ word (shift (tape j)) 1

#tooth tooth_second_shift_depends_on_first_pad :
    SecondShiftDiffers (0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC)
      (0xCAFE_BABE_DEAD_BEEF, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210) := by
  unfold SecondShiftDiffers
  refine ⟨by decide +kernel, ?_, by decide +kernel⟩
  intro n
  match n with
  | 0 | 1 | _ + 2 => rfl

/-- **Inhabited 3-Round 64-Bit Adaptive Positive Witness (`padCoupling_threeRound_adaptive_witness`):**
Exhibits distinct 64-bit witnesses `w₁ ≠ w₂` on `adaptiveThreeRoundProg64` satisfying:
1. Genuine distinctness (`w₁ ≠ w₂`) and adaptive Round-1 pad shift dependence on Round 0's pad;
2. Whole-tape `padMap` / `padUnmap` invertibility (`0` Gaussian elimination, `0` retries);
3. Identical 3-round masked transcripts and squeezed Fiat–Shamir challenges under `padMap`;
4. Exact `SampleDist.tv = 0` (`ε_zk = 0`) across the `2^192`-element multi-round coin space. -/
theorem padCoupling_threeRound_adaptive_witness :
    let G := Char2Group.ofUInt64
    let st₀ : FsState UInt64 Nat UInt64 := ⟨[], [], 0, fun _ => none⟩
    let w₁ : ThreeRoundWitness64 := (0x1111_2222_3333_4444, 0x5555_6666_7777_8888, 0x9999_AAAA_BBBB_CCCC)
    let w₂ : ThreeRoundWitness64 := (0xCAFE_BABE_DEAD_BEEF, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210)
    let T₀ : PadTape UInt64 := fun _ => some (fun _ => 0xA5A5_5A5A_F0F0_0F0F)
    w₁ ≠ w₂ ∧ SecondShiftDiffers w₁ w₂ ∧
    IsFixedWidthProg adaptiveThreeRoundProg64 ∧
    padUnmap G adaptiveThreeRoundProg64 w₁ w₂ st₀ (padMap G adaptiveThreeRoundProg64 w₁ w₂ st₀ T₀) = T₀ ∧
    eraseTapeFs (evalProg G adaptiveThreeRoundProg64 w₂
      (retapeFs (padMap G adaptiveThreeRoundProg64 w₁ w₂ st₀ T₀) st₀)) =
      eraseTapeFs (evalProg G adaptiveThreeRoundProg64 w₁ (retapeFs T₀ st₀)) ∧
    (SampleDist.tv
      (realTranscriptDist G adaptiveThreeRoundProg64 st₀ threeRoundFinSpace64 w₁)
      (realTranscriptDist G adaptiveThreeRoundProg64 st₀ threeRoundFinSpace64 w₂)).num = 0 := by
  intro G st₀ w₁ w₂ T₀
  have hBij := evalProg_pad_bijection G adaptiveThreeRoundProg64 adaptiveThreeRoundProg64_fixedWidth w₁ w₂ st₀
  have hProv : AllProvisioned T₀ 0 3 := ⟨⟨_, rfl⟩, ⟨⟨_, rfl⟩, ⟨⟨_, rfl⟩, trivial⟩⟩⟩
  have hTv := (padCoupling_sampleDist_tv_zero G adaptiveThreeRoundProg64
    adaptiveThreeRoundProg64_fixedWidth st₀ threeRoundFinSpace64 w₁ w₂).1
  exact ⟨by decide, tooth_second_shift_depends_on_first_pad,
    adaptiveThreeRoundProg64_fixedWidth, hBij.1 T₀, hBij.2.2 T₀ hProv, hTv⟩

/-- **Negative Tooth 1 (`tooth_mismatched_length_breaks_bijection`):**
If a `.commit` round emits payloads of different lengths for `w₁` and `w₂`, then **no** pair of pad
tapes `(T₁, T₂)` can ever equalize the public transcripts (refuting `evalProg_pad_bijection` when
`IsFixedWidthProg` is omitted). -/
theorem tooth_mismatched_length_breaks_bijection {W Ch Tag R : Type}
    (G : Char2Group R) (tag : Tag) (payload : W → List Ch → List R)
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R)
    (hMismatch : (payload w₁ st₀.challenges).length ≠ (payload w₂ st₀.challenges).length) :
    ∀ (T₁ T₂ : PadTape R),
      (evalProg G [.commit tag payload] w₁ (retapeFs T₁ st₀)).transcript ≠
        (evalProg G [.commit tag payload] w₂ (retapeFs T₂ st₀)).transcript := by
  intro T₁ T₂ hEq
  dsimp only [evalProg, evalStep, retapeFs] at hEq
  have hLast : emitCommit G tag (payload w₁ st₀.challenges) (T₁ st₀.nonce) =
      emitCommit G tag (payload w₂ st₀.challenges) (T₂ st₀.nonce) :=
    (List.cons.inj (List.append_inj_right' hEq rfl)).1
  have hLen1 : (emitCommit G tag (payload w₁ st₀.challenges) (T₁ st₀.nonce)).payloadLen =
      (payload w₁ st₀.challenges).length := by
    cases T₁ st₀.nonce <;> rfl
  have hLen2 : (emitCommit G tag (payload w₂ st₀.challenges) (T₂ st₀.nonce)).payloadLen =
      (payload w₂ st₀.challenges).length := by
    cases T₂ st₀.nonce <;> rfl
  have hSameLen : (payload w₁ st₀.challenges).length = (payload w₂ st₀.challenges).length := by
    rw [← hLen1, ← hLen2, hLast]
  exact hMismatch hSameLen

/-- **Negative Tooth 2 (`tooth_unpadded_commit_breaks_bijection`):**
If a `.commit` nonce is unprovisioned (`T₁ st₀.nonce = none`) and `payload w₁ ≠ payload w₂`, then
**no** pad tape `T₂` (whether `none` or `some pads`) can make `w₂`'s public transcript match `w₁`'s
transcript on `T₁`. -/
theorem tooth_unpadded_commit_breaks_bijection {W Ch Tag R : Type}
    (G : Char2Group R) (tag : Tag) (payload : W → List Ch → List R)
    (w₁ w₂ : W) (st₀ : FsState Ch Tag R) (T₁ : PadTape R)
    (hNone : T₁ st₀.nonce = none)
    (hDiff : payload w₁ st₀.challenges ≠ payload w₂ st₀.challenges) :
    ∀ (T₂ : PadTape R),
      (evalProg G [.commit tag payload] w₁ (retapeFs T₁ st₀)).transcript ≠
        (evalProg G [.commit tag payload] w₂ (retapeFs T₂ st₀)).transcript := by
  intro T₂ hEq
  dsimp only [evalProg, evalStep, retapeFs] at hEq
  have hLast : emitCommit G tag (payload w₁ st₀.challenges) (T₁ st₀.nonce) =
      emitCommit G tag (payload w₂ st₀.challenges) (T₂ st₀.nonce) :=
    (List.cons.inj (List.append_inj_right' hEq rfl)).1
  rw [hNone] at hLast
  cases hT2 : T₂ st₀.nonce with
  | some pads =>
    rw [hT2] at hLast
    have hProv : (emitCommit G tag (payload w₁ st₀.challenges) none).provisioned =
        (emitCommit G tag (payload w₂ st₀.challenges) (some pads)).provisioned :=
      congrArg FramedMsg.provisioned hLast
    cases hProv
  | none =>
    rw [hT2] at hLast
    have hWords : payload w₁ st₀.challenges = payload w₂ st₀.challenges :=
      congrArg FramedMsg.words hLast
    exact hDiff hWords

/-- **Negative Tooth 3 (`tooth_unshifted_subspace_highNovelPad_leaks_word0`):**
On an unshifted LCH domain containing `0 ∈ U_ℓ`, high-end novel-basis pads vanish at `α = 0`,
exposing `low 0` in cleartext and refuting fiber hiding between any `low₁ 0 ≠ low₂ 0` under every
pair of high-end pads `(pad₁, pad₂)`. -/
theorem tooth_unshifted_subspace_highNovelPad_leaks_word0 {F : Type} [Field F]
    (β : Nat → F) {ℓ κ : Nat} (hκ : κ ≤ ℓ) (low₁ low₂ : Nat → F)
    (hDiff0 : low₁ 0 ≠ low₂ 0) :
    ∀ (pad₁ pad₂ : Nat → F),
      lchEval β (ℓ + 1) (appendHighNovel ℓ κ low₁ pad₁) 0 ≠
        lchEval β (ℓ + 1) (appendHighNovel ℓ κ low₂ pad₂) 0 := by
  intro pad₁ pad₂ hEq
  have hAt0 : ∀ (low pad : Nat → F),
      lchEval β (ℓ + 1) (appendHighNovel ℓ κ low pad) 0 = low 0 := by
    intro low pad
    have hu0 : 0 < 2 ^ ℓ := Nat.two_pow_pos ℓ
    have hSub0 : subspacePt β 0 = 0 := rfl
    rw [← hSub0, novelHighPad_vanishes_on_subspace β hκ hu0 low pad, hSub0]
    unfold lchEval
    have hSingle : psum (2 ^ ℓ) (fun S => low S * normNovelBasis β S 0) =
        psum (2 ^ ℓ) (fun S => if S = 0 then low S * normNovelBasis β S 0 else 0) := by
      refine psum_congr (2 ^ ℓ) _ _ fun S _ => ?_
      if hS : S = 0 then
        simp only [hS, ↓reduceIte]
      else
        simp only [hS, ↓reduceIte, normNovelBasis_pos_at_zero β (Nat.pos_of_ne_zero hS),
          Semiring.mul_zero]
    rw [hSingle, Dsig.Crypto.ZkSumcheckChar2.psum_single]
    simp only [hu0, ↓reduceIte, normNovelBasis_zero, Semiring.mul_one]
  rw [hAt0 low₁ pad₁, hAt0 low₂ pad₂] at hEq
  exact hDiff0 hEq

end Dsig.Crypto.PadCouplingZk

#assert_std_axioms
  Dsig.Crypto.PadCouplingZk.Char2Group.add_cancel_left
  Dsig.Crypto.PadCouplingZk.Char2Group.add_cancel_right
  Dsig.Crypto.PadCouplingZk.Char2Group.xor_shift_elem
  Dsig.Crypto.PadCouplingZk.shiftStream_involutive
  Dsig.Crypto.PadCouplingZk.shiftStream_symm_involutive
  Dsig.Crypto.PadCouplingZk.shiftStream_same
  Dsig.Crypto.PadCouplingZk.shiftStream_beyond
  Dsig.Crypto.PadCouplingZk.maskStream_length
  Dsig.Crypto.PadCouplingZk.maskStream_shift
  Dsig.Crypto.PadCouplingZk.shiftTape_unshiftTape
  Dsig.Crypto.PadCouplingZk.unshiftTape_shiftTape
  Dsig.Crypto.PadCouplingZk.progPadLog_prefix
  Dsig.Crypto.PadCouplingZk.padUnmap_padMap
  Dsig.Crypto.PadCouplingZk.padMap_padUnmap
  Dsig.Crypto.PadCouplingZk.evalProg_pad_bijection
  Dsig.Crypto.PadCouplingZk.evalProg_pad_events
  Dsig.Crypto.PadCouplingZk.padCoupling_sampleDist_tv_zero
  Dsig.Crypto.PadCouplingZk.normNovelBasis_two_pow_add
  Dsig.Crypto.PadCouplingZk.lchEval_appendHighNovel
  Dsig.Crypto.PadCouplingZk.novelHighPad_vanishes_on_subspace
  Dsig.Crypto.PadCouplingZk.novelHighPad_disjoint_coset_surjective
  Dsig.Crypto.PadCouplingZk.otpRoundPoly_sum01
  Dsig.Crypto.PadCouplingZk.otpRoundPoly_round_bijection
  Dsig.Crypto.PadCouplingZk.diamondVirtualComb_identities
  Dsig.Crypto.PadCouplingZk.tooth_diamond_uncompensated_frame
  Dsig.Crypto.PadCouplingZk.tooth_second_shift_depends_on_first_pad
  Dsig.Crypto.PadCouplingZk.diamondVirtualComb_causal_cancellation
  Dsig.Crypto.PadCouplingZk.diamondVirtualComb_involutive
  Dsig.Crypto.PadCouplingZk.padCoupling_threeRound_adaptive_witness
  Dsig.Crypto.PadCouplingZk.tooth_mismatched_length_breaks_bijection
  Dsig.Crypto.PadCouplingZk.tooth_unpadded_commit_breaks_bijection
  Dsig.Crypto.PadCouplingZk.tooth_unshifted_subspace_highNovelPad_leaks_word0
