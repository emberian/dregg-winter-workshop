import Dsig.Verifier.ClaimBatchCRecord
import Dsig.Spine.IntMulSound

/-! # The compiled claim-batch receiver at the model: its steps

`Dsig.Verifier.ClaimBatchC.receive` is the claim batch's whole verifier, which `dsig-slab` runs
compiled (`claim_batch_lean.rs`). Here its operations act on a field `F` itself and on a state
`St` (`model`), as `Dsig.Verifier.IntMulCSound`'s do: the ring operations, a zero test that
answers true only for zero (`Env.isZ`), the point `Env.x` (the claims' logical points, then the
challenges in the order drawn) and `eq` on it as `ClaimBatchCSound.instModel` reads them, the
scratch list with `push` appending and `get` reading an entry (zero past the end), `recv`
appending the prover's message for the challenges drawn so far (`Env.P`, a prover strategy),
`draw` appending the next challenge (`Env.ch`), `assertZero` conjoining `h = 0` to the state's
verdict, and `absorb`, `absorbWord` leaving the state as it is (the transcript's absorptions are
what the challenges are drawn from; here the challenges are given). That the Rust operations
compute these is the contract of `dsig-slab/src/claim_batch_lean.rs` and
`dsig-slab/src/intmul_lean.rs` (the arena's `coord`, `coord_eq`, `recv`, `draw`,
`assert_zero`), outside the proof.

* `hom`: the identity on values and `St.s` on states carry every weight operation of `model` to
  `ClaimBatchCSound.instModel` at the same point, so `ClaimBatchCRecord`'s `*_hom` theorems move
  `ClaimBatchCSound`'s results here: `wordsOk_model`, `batchWeight_model`.
* `absorbFrom_model`: absorbing leaves the state; `rlcGo_model`: `Σ_j γ^j x_(b+j)`.
* `roundNext_eval`: in characteristic two the receiver's next claim is the round polynomial
  `Dsig.Spine.IntMulSound.roundCoeffs 2` evaluated at the challenge.
* `rounds_model`: the rounds push four entries each, draw one challenge each, keep the verdict,
  and end at `Dsig.Spine.IntMulSound.scRunC` of the messages along the challenges.
-/

namespace Dsig.Verifier.ClaimBatchCDyn

open Dsig.Verifier.ClaimBatchC hiding zero one bit eqBit top
open Dsig.Verifier.ClaimBatchCSound (decode claimPoints rhoAt vecN)
open Dsig.Piop Dsig.Piop.Twist Dsig.Spine.ClaimBatch CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (roundCoeffs scRunC)
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

/-! ## The model -/

/-- The environment of an evaluation: the claim view's words, the zero test, the claims'
logical points (their coordinates in order), the prover's strategy (the message of tag `k`
after the challenges drawn so far) and the challenges in the order drawn. -/
structure Env (F : Type) [LawfulCommRing F] where
  w : UInt64 → UInt64
  isZ : F → Bool
  isZ_ok : ∀ v, isZ v = true → v = CommRingOps.zero
  pts : List F
  P : List F → Nat → List F
  ch : List F

/-- The state of an evaluation: the scratch list, the number of challenges drawn, and whether
every `assertZero` so far held. -/
structure St (F : Type) where
  s : List F
  d : Nat
  ok : Bool

section base

variable {F : Type} [LawfulCommRing F]

/-- Field elements of the model. -/
abbrev Model (_ : Env F) : Type := F

/-- `h = 0` as a Boolean (the model's check). -/
noncomputable def isZeroB (h : F) : Bool := @decide (h = zero) (Classical.propDecidable _)

theorem isZeroB_iff (h : F) : isZeroB h = true ↔ h = zero := by
  unfold isZeroB; exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- The point the weight reads: the claims' points, then the challenges. -/
def Env.x (env : Env F) : List F := env.pts ++ env.ch

/-- The weight's environment (`ClaimBatchCSound`'s) at the same point, words and zero test. -/
def Env.wenv (env : Env F) : WiringCSound.Env F := ⟨env.x, env.w, env.isZ, env.isZ_ok⟩

noncomputable instance model (env : Env F) : RecvOps (Model env) (St F) where
  mul a b := (mul (a : F) (b : F) : F)
  add a b := (add (a : F) (b : F) : F)
  zero := (zero : F)
  one := (one : F)
  coord i := env.x.getD i.toNat (zero : F)
  eq b n i := (eqVec (WiringCSound.vec env.x b n) i.toNat : F)
  word := env.w
  push t h := { t with s := t.s ++ [(h : F)] }
  get t i := t.s.getD i.toNat zero
  len t := UInt64.ofNat t.s.length
  isZero v := env.isZ v
  recv t tag k :=
    { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero }
  draw t := { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 }
  assertZero t h := { t with ok := t.ok && isZeroB (h : F) }
  absorb t _ _ := t
  absorbWord t _ _ := t

section model

variable {env : Env F}

@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = (mul (a : F) (b : F) : F) := rfl
@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = (add (a : F) (b : F) : F) := rfl
@[simp] theorem zero_def : (ClaimBatchC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (ClaimBatchC.one : Model env) = (one : F) := rfl
@[simp] theorem word_def (i : UInt64) : Ops.word (Model env) i = env.w i := rfl
@[simp] theorem push_def (t : St F) (h : Model env) :
    Ops.push (H := Model env) t h = { t with s := t.s ++ [(h : F)] } := rfl
@[simp] theorem get_def (t : St F) (i : UInt64) : (Ops.get t i : Model env) = t.s.getD i.toNat zero := rfl
@[simp] theorem len_def (t : St F) : Ops.len (H := Model env) t = UInt64.ofNat t.s.length := rfl
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.x.getD i.toNat zero := rfl
@[simp] theorem recv_def (t : St F) (tag k : UInt64) :
    RecvOps.recv (H := Model env) t tag k
      = { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero } := rfl
@[simp] theorem draw_def (t : St F) :
    RecvOps.draw (H := Model env) t = { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 } := rfl
@[simp] theorem assertZero_def (t : St F) (h : Model env) :
    RecvOps.assertZero t h = { t with ok := t.ok && isZeroB (h : F) } := rfl
@[simp] theorem absorb_def (t : St F) (tag : UInt64) (h : Model env) : RecvOps.absorb t tag h = t := rfl
@[simp] theorem absorbWord_def (t : St F) (tag w : UInt64) : RecvOps.absorbWord (H := Model env) t tag w = t := rfl

end model

/-! ## The weight, moved from `ClaimBatchCSound` -/

/-- **The model's weight operations are `ClaimBatchCSound`'s at the same point**: the identity
on values, `St.s` on states. -/
theorem hom (env : Env F) :
    ClaimBatchCRecord.Hom (H₁ := Model env) (T₁ := St F) (H₂ := WiringCSound.Model env.wenv) (T₂ := List F)
      (fun x => (x : F)) St.s where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord _ := rfl
  eq _ _ _ := rfl
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl

theorem wordsOk_model (env : Env F) : wordsOk (Model env) = wordsOk (WiringCSound.Model env.wenv) :=
  ClaimBatchCRecord.wordsOk_hom (hom env)

/-- **The weight the receiver checks against is `ClaimBatch.weightAt`** of the claims' linear
claims on the decoded layout, `γ` the point's coordinate `K n` and `ρ` its `nc` coordinates from
`K n + 1` (`ClaimBatchCSound.batchWeight_eq_weightAt'`). Hypotheses: `Char2 F`; `hok`, the
receiver's first check; `hK`, its `countOk`; `hvs`, one value per claim (the weight does not read
them). -/
theorem batchWeight_model (h2 : Char2 F) (env : Env F) (hok : wordsOk (Model env) = true) (K : UInt64)
    (hK : K.toNat < 2 ^ 24) (vs : List F) (hvs : vs.length = K.toNat) :
    (ClaimBatchC.batchWeight (H := Model env) K : F)
      = weightAt (env.x.getD (K * env.w 1).toNat zero)
          (((claimPoints env.wenv K.toNat).zip vs).map (decode env.w).linClaim)
          (vecN env.x (rhoAt env.wenv K) (env.w 2).toNat) := by
  rw [wordsOk_model] at hok
  exact (ClaimBatchCRecord.batchWeight_hom (hom env) K).trans
    (ClaimBatchCSound.batchWeight_eq_weightAt' (env := env.wenv) h2 hok K hK vs hvs)

/-! ## The receiver's loops -/

section loops

variable {env : Env F}

theorem toNat_succ {j k : UInt64} (h : j < k) : (j + 1).toNat = j.toNat + 1 := by
  have h' : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hk : k.toNat < 2 ^ 64 := k.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

/-- Absorbing leaves the model's state. -/
theorem absorbFrom_model (tag e i : UInt64) (t : St F) : absorbFrom (H := Model env) tag e i t = t := by
  induction i, t using absorbFrom.induct (H := Model env) tag e with
  | case1 i t h ih => rw [absorbFrom, dite_eq_left_of_eq_true (eq_true h)]; exact ih
  | case2 i t h => rw [absorbFrom, dite_eq_right_of_eq_false (eq_false h)]

/-- `rlcGo` is `acc + pw Σ_{i ≤ j < K} γ^(j - i) x_(b + j)`, `x` the scratch entries. -/
theorem rlcGo_model (t : St F) (b K : UInt64) (γ : Model env) (i : UInt64) (pw acc : Model env) (hi : i ≤ K)
    (hb : b.toNat + K.toNat < 2 ^ 64) :
    (rlcGo (H := Model env) t b K γ i pw acc : F)
      = add (acc : F) (mul (pw : F) (Dsig.Spine.rlc (γ : F)
          ((List.range' i.toNat (K.toNat - i.toNat)).map fun j => t.s.getD (b.toNat + j) zero))) := by
  generalize hm : K.toNat - i.toNat = m
  induction m generalizing i pw acc with
  | zero =>
    have h : ¬ i < K := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [rlcGo, dite_eq_right_of_eq_false (eq_false h)]
    simp only [List.range'_zero, List.map_nil]
    show _ = add _ (mul _ zero)
    rw [LawfulCommRing.mul_zero, add_zero]
  | succ m ih =>
    have h : i < K := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hi' := UInt64.lt_iff_toNat_lt.1 h
    rw [rlcGo, dite_eq_left_of_eq_true (eq_true h), ih (i + 1) _ _ (UInt64.le_iff_toNat_le.2 (by rw [toNat_succ h]; omega))
      (by rw [toNat_succ h]; omega)]
    rw [List.range'_succ, List.map_cons, toNat_succ h]
    have hbi : (b + i).toNat = b.toNat + i.toNat := by rw [UInt64.toNat_add]; omega
    show add (add (acc : F) (mul pw (t.s.getD (b + i).toNat zero))) (mul (mul pw γ) _)
      = add acc (mul pw (add (t.s.getD (b.toNat + i.toNat) zero) (mul γ _)))
    rw [hbi, add_assoc, left_distrib, mul_assoc]
    rfl

/-- The last entry of a list, zero for an empty one. -/
def last (s : List F) : F := s.getD (s.length - 1) zero

theorem last_snoc (s : List F) (x : F) : last (s ++ [x]) = x := by
  simp [last]

theorem top_model (t : St F) (h : t.s.length < 2 ^ 64) : (ClaimBatchC.top (H := Model env) t : F) = last t.s := by
  show t.s.getD (UInt64.ofNat t.s.length - 1).toNat zero = _
  unfold last
  by_cases h0 : t.s.length = 0
  · simp [h0]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [UInt64.toNat_ofNat_of_lt' h]; simp; omega)), UInt64.toNat_ofNat_of_lt' h]
    simp

end loops

end base

section rounds

variable {F : Type} [LawfulIntegralDomain F] {env : Env F}

/-- **In characteristic two the receiver's round is the decompressed one**: `roundNext` at the
message's first two entries is `roundCoeffs 2` of the message, evaluated at the challenge. -/
theorem roundNext_eval (h2 : Char2 F) (c r : F) (m : List F) :
    (ClaimBatchC.roundNext (H := Model env) c (m.getD 0 zero) (m.getD 1 zero) r : F)
      = UniPoly.eval ⟨roundCoeffs 2 c m⟩ r := by
  have hc : roundCoeffs 2 c m = [m.getD 0 zero, sub (sub (sub c (m.getD 0 zero)) (m.getD 0 zero)) (m.getD 1 zero),
      m.getD 1 zero] := rfl
  show add (m.getD 0 zero) (mul r (add (add c (m.getD 1 zero)) (mul r (m.getD 1 zero))))
    = UniPoly.evalCoeffs (roundCoeffs 2 c m) r
  rw [hc]
  show _ = add (m.getD 0 zero) (mul r (add (sub (sub (sub c (m.getD 0 zero)) (m.getD 0 zero)) (m.getD 1 zero))
    (mul r (add (m.getD 1 zero) (mul r zero)))))
  have hcc : add (add c (m.getD 0 zero)) (m.getD 0 zero) = c := by rw [add_assoc, add_self_char2 h2, add_zero]
  rw [LawfulCommRing.mul_zero, add_zero, sub_char2 h2, sub_char2 h2, sub_char2 h2, hcc]

/-- **The rounds.** From a state whose last entry is the claim `c`, `rounds` over the challenges
`rs` (the next `|rs|` the environment draws) pushes four entries per round, draws `|rs|`
challenges, keeps the verdict, and ends at `scRunC Q 2 pref c rs`, the compressed rounds of the
messages `Q` (`hP`: the round after `j` more challenges is `Q (pref ++ rs.take j)`). -/
theorem rounds_model (h2 : Char2 F) (Q : List F → List F) :
    ∀ (rs pref : List F) (t : St F) (k : UInt64), k.toNat = rs.length →
      t.s.length + 4 * rs.length < 2 ^ 64 →
      (∀ j, j < rs.length → env.ch.getD (t.d + j) zero = rs.getD j zero) →
      (∀ j, j < rs.length → env.P (env.ch.take (t.d + j)) 2 = Q (pref ++ rs.take j)) →
      (rounds (H := Model env) k t).d = t.d + rs.length ∧ (rounds (H := Model env) k t).ok = t.ok ∧
        (rounds (H := Model env) k t).s.length = t.s.length + 4 * rs.length ∧
        (∃ mid, (rounds (H := Model env) k t).s = t.s ++ mid) ∧
        last (rounds (H := Model env) k t).s = scRunC Q 2 pref (last t.s) rs
  | [], pref, t, k, hk, _, _, _ => by
    have h : ¬ 0 < k := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at hk this; omega
    rw [rounds, dite_eq_right_of_eq_false (eq_false h)]
    exact ⟨rfl, rfl, by simp, ⟨[], by simp⟩, rfl⟩
  | r :: rs, pref, t, k, hk, hlen, hch, hP => by
    have h : 0 < k := UInt64.lt_iff_toNat_lt.2 (by simp at hk ⊢; omega)
    have hk' : (k - 1).toNat = rs.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp at hk ⊢; omega)), hk]; simp
    have hr : env.ch.getD t.d zero = r := by simpa using hch 0 (by simp)
    have hm : env.P (env.ch.take t.d) 2 = Q pref := by simpa using hP 0 (by simp)
    simp only [List.length_cons] at hlen
    have h2' : (2 : UInt64).toNat = 2 := rfl
    have hsz : UInt64.size = 2 ^ 64 := rfl
    have g3 : (UInt64.ofNat (t.s.length + 3) - 3).toNat = t.s.length := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp)), UInt64.toNat_ofNat_of_lt' (by omega)]; simp
    have g2 : (UInt64.ofNat (t.s.length + 3) - 2).toNat = t.s.length + 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp)), UInt64.toNat_ofNat_of_lt' (by omega)]; simp
    have g1 : (UInt64.ofNat (t.s.length + 3) - 1).toNat = t.s.length + 2 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
        rw [UInt64.toNat_ofNat_of_lt' (by omega)]; simp)), UInt64.toNat_ofNat_of_lt' (by omega)]; simp
    have e2 : List.map (fun i => (Q pref).getD i zero) (List.range 2)
        = [(Q pref).getD 0 zero, (Q pref).getD 1 zero] := rfl
    have hs3 : t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero] ++ [r]
        = t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r] := by simp
    have q0 : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).getD t.s.length zero = (Q pref).getD 0 zero := by
      simp [List.getD_eq_getElem?_getD]
    have q1 : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).getD (t.s.length + 1) zero
        = (Q pref).getD 1 zero := by
      simp [List.getD_eq_getElem?_getD]
    have q2 : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).getD (t.s.length + 2) zero = r := by
      simp [List.getD_eq_getElem?_getD]
    have hstep : rounds (H := Model env) k t = rounds (H := Model env) (k - 1)
        { s := t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r, UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r],
          d := t.d + 1, ok := t.ok } := by
      rw [rounds, dite_eq_left_of_eq_true (eq_true h)]
      simp only [recv_def, draw_def, len_def, get_def, push_def, h2', hm, hr, e2, hs3]
      have hlen : (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r]).length = t.s.length + 3 := by simp
      rw [hlen, g3, g2, g1, q0, q1, q2, top_model t (by omega), roundNext_eval (env := env) h2]
      simp
    have ih := rounds_model h2 Q rs (pref ++ [r])
      { s := t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r, UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r],
        d := t.d + 1, ok := t.ok } (k - 1) hk' (by simp; omega)
      (fun j hj => by
        have := hch (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
      (fun j hj => by
        have := hP (j + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 j, List.take_succ_cons] using this)
    rw [hstep]
    obtain ⟨hd, hok, hl, ⟨mid, hmid⟩, hlast⟩ := ih
    refine ⟨by rw [hd]; simp; omega, hok, by rw [hl]; simp; omega, ⟨[(Q pref).getD 0 zero, (Q pref).getD 1 zero, r,
      UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r] ++ mid, by rw [hmid]; simp⟩, ?_⟩
    rw [hlast]
    have hl4 : last (t.s ++ [(Q pref).getD 0 zero, (Q pref).getD 1 zero, r,
        UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r]) = UniPoly.eval ⟨roundCoeffs 2 (last t.s) (Q pref)⟩ r := by
      simp [last]
    rw [hl4]
    rfl

end rounds

#assert_std_axioms absorbFrom_model rlcGo_model batchWeight_model roundNext_eval rounds_model

end Dsig.Verifier.ClaimBatchCDyn
