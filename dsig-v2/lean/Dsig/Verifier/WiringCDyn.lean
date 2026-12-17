import Dsig.Verifier.WiringCRecord
import Dsig.Spine.IntMulSound

/-! # The compiled wiring receiver at the model: its steps

`Dsig.Verifier.WiringC.receive` is the wiring's whole verifier after its header, which
`dsig-slab` runs compiled (`wiring_lean.rs`). Here its operations act on a field `F` itself and on
a state `St`, as `Dsig.Verifier.ClaimBatchCDyn`'s do: the ring operations, a zero test that
answers true only for zero (`Env.isZ`), the point (the challenges in the order drawn, `Env.ch`)
and `eq` on it as `WiringCSound.instModel` reads them, the scratch list, `recv` appending the
prover's message for the challenges drawn so far (`Env.P`, a prover strategy), `draw` appending
the next challenge, `assertZero` conjoining `h = 0` to the state's verdict. That the Rust
operations compute these is the contract of `dsig-slab/src/wiring_lean.rs` and
`dsig-slab/src/intmul_lean.rs`, outside the proof.

* `hom`: the identity on values and `St.s` on states carry every evaluator operation of `model`
  to `WiringCSound.instModel` at the point `Env.ch`, so `WiringCRecord.evalAt_hom` moves
  `WiringCEval`'s results here.
* `roundNext_eval`: in characteristic two the receiver's next claim is the round polynomial
  `Dsig.Spine.IntMulSound.roundCoeffs 2` evaluated at the challenge.
* `rounds_model`: the rounds push four entries each, draw one challenge each, keep the verdict,
  and end at `Dsig.Spine.IntMulSound.scRunC` of the messages along the challenges.
* `drawN_model`: drawing `k` challenges pushes them and keeps the verdict.
* `focusPoint`, `Env.fenv`: the point a block's weight is evaluated at, `r ‖ ρ_B ‖ bits(sel)`, and
  the evaluator's environment there. `focusEq_model` (with `Char2`): `WiringC.focusEq` is `eq` on
  that point for every run, inside `r`, past it, or neither. `focusHom`: the identity on values and
  `s ↦ ⟨s, d, ok⟩` on states carry `WiringCSound.instModel` at `focusPoint` to
  `WiringC.instFocus` over `model`; `evalAt_focus`: a block's weight at the receiver's model is
  `WiringCSound`'s evaluation at the focused point, the challenges drawn and the verdict kept.
  `homBack`, `evalAt_model`: the same at the challenges themselves (the target).
-/

namespace Dsig.Verifier.WiringCDyn

open Dsig.Verifier.WiringC hiding zero one bit eqBit
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Spine.IntMulSound (roundCoeffs scRunC)
open Dsig.Compiler.UniformRowBlockSound (eqVec)

set_option autoImplicit false

/-! ## The model -/

/-- The environment of an evaluation: the statement's words, the zero test, the prover's strategy
(the message of tag `k` after the challenges drawn so far) and the challenges in the order drawn. -/
structure Env (F : Type) [LawfulCommRing F] where
  w : UInt64 → UInt64
  isZ : F → Bool
  isZ_ok : ∀ v, isZ v = true → v = CommRingOps.zero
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

/-- The evaluator's environment (`WiringCSound`'s) at the point of the challenges. -/
def Env.wenv (env : Env F) : WiringCSound.Env F := ⟨env.ch, env.w, env.isZ, env.isZ_ok⟩

noncomputable instance model (env : Env F) : RecvOps (Model env) (St F) where
  mul a b := (mul (a : F) (b : F) : F)
  add a b := (add (a : F) (b : F) : F)
  zero := (zero : F)
  one := (one : F)
  coord i := env.ch.getD i.toNat (zero : F)
  eq b n i := (eqVec (WiringCSound.vec env.ch b n) i.toNat : F)
  word := env.w
  push t h := { t with s := t.s ++ [(h : F)] }
  get t i := t.s.getD i.toNat zero
  len t := UInt64.ofNat t.s.length
  isZero v := env.isZ v
  addEqMul a h b n i := (add (a : F) (mul (h : F) (eqVec (WiringCSound.vec env.ch b n) i.toNat)) : F)
  recv t tag k :=
    { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero }
  draw t := { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 }
  assertZero t h := { t with ok := t.ok && isZeroB (h : F) }

section model

variable {env : Env F}

@[simp] theorem mul_def (a b : Model env) : (Ops.mul a b : Model env) = (mul (a : F) (b : F) : F) := rfl
@[simp] theorem add_def (a b : Model env) : (Ops.add a b : Model env) = (add (a : F) (b : F) : F) := rfl
@[simp] theorem zero_def : (WiringC.zero : Model env) = (zero : F) := rfl
@[simp] theorem one_def : (WiringC.one : Model env) = (one : F) := rfl
@[simp] theorem word_def (i : UInt64) : Ops.word (Model env) i = env.w i := rfl
@[simp] theorem push_def (t : St F) (h : Model env) :
    Ops.push (H := Model env) t h = { t with s := t.s ++ [(h : F)] } := rfl
@[simp] theorem get_def (t : St F) (i : UInt64) : (Ops.get t i : Model env) = t.s.getD i.toNat zero := rfl
@[simp] theorem len_def (t : St F) : Ops.len (H := Model env) t = UInt64.ofNat t.s.length := rfl
@[simp] theorem coord_def (i : UInt64) : (Ops.coord i : Model env) = env.ch.getD i.toNat zero := rfl
@[simp] theorem recv_def (t : St F) (tag k : UInt64) :
    RecvOps.recv (H := Model env) t tag k
      = { t with s := t.s ++ (List.range k.toNat).map fun i => (env.P (env.ch.take t.d) tag.toNat).getD i zero } := rfl
@[simp] theorem draw_def (t : St F) :
    RecvOps.draw (H := Model env) t = { t with s := t.s ++ [env.ch.getD t.d zero], d := t.d + 1 } := rfl
@[simp] theorem assertZero_def (t : St F) (h : Model env) :
    RecvOps.assertZero t h = { t with ok := t.ok && isZeroB (h : F) } := rfl

end model

/-- **The model's evaluator operations are `WiringCSound`'s at the point of the challenges**: the
identity on values, `St.s` on states. -/
theorem hom (env : Env F) :
    WiringCRecord.Hom (H₁ := Model env) (T₁ := St F) (H₂ := WiringCSound.Model env.wenv) (T₂ := List F)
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
  addEqMul _ _ _ _ _ := rfl

theorem muOf_model (env : Env F) : muOf (Model env) = muOf (WiringCSound.Model env.wenv) :=
  WiringCRecord.muOf_hom (hom env)

/-! ## The receiver's loops -/

section loops

variable {env : Env F}

/-- The last entry of a list, zero for an empty one. -/
def last (s : List F) : F := s.getD (s.length - 1) zero

theorem top_model (t : St F) (h : t.s.length < 2 ^ 64) : (WiringC.top (H := Model env) t : F) = last t.s := by
  show t.s.getD (UInt64.ofNat t.s.length - 1).toNat zero = _
  unfold last
  by_cases h0 : t.s.length = 0
  · simp [h0]
  · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by
      rw [UInt64.toNat_ofNat_of_lt' h]; simp; omega)), UInt64.toNat_ofNat_of_lt' h]
    simp

/-- **Drawing `k` challenges** pushes the next `k` of `Env.ch` and keeps the verdict. -/
theorem drawN_model : ∀ (m : Nat) (k : UInt64) (t : St F), k.toNat = m →
    drawN (H := Model env) k t
      = { s := t.s ++ (List.range m).map (fun j => env.ch.getD (t.d + j) zero), d := t.d + m, ok := t.ok }
  | 0, k, t, hk => by
    have h : ¬ 0 < k := by intro h; have := UInt64.lt_iff_toNat_lt.1 h; simp at this; omega
    rw [drawN, dite_eq_right_of_eq_false (eq_false h)]
    simp
  | m + 1, k, t, hk => by
    have h : 0 < k := UInt64.lt_iff_toNat_lt.2 (by simp; omega)
    have hk' : (k - 1).toNat = m := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.2 (by simp; omega)), hk]; simp
    rw [drawN, dite_eq_left_of_eq_true (eq_true h), drawN_model m (k - 1) _ hk', draw_def]
    simp only [St.mk.injEq]
    refine ⟨?_, by omega, trivial⟩
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc]
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

end loops

end base

section rounds

variable {F : Type} [LawfulIntegralDomain F] {env : Env F}

theorem roundNext_eval (h2 : Char2 F) (c r : F) (m : List F) :
    (WiringC.roundNext (H := Model env) c (m.getD 0 zero) (m.getD 1 zero) r : F)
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
      (∀ j, j < rs.length → env.P (env.ch.take (t.d + j)) 1 = Q (pref ++ rs.take j)) →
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
    have hm : env.P (env.ch.take t.d) 1 = Q pref := by simpa using hP 0 (by simp)
    simp only [List.length_cons] at hlen
    have h2' : (2 : UInt64).toNat = 2 := rfl
    have h1' : (1 : UInt64).toNat = 1 := rfl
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
      simp only [recv_def, draw_def, len_def, get_def, push_def, h2', h1', hm, hr, e2, hs3]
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

/-! ## The focused point -/

section focus

open Dsig.Compiler.UniformRowBlockSound (eqVec_append)
open Dsig.Verifier.WiringCSound (vec u_add u_sub u_ofNat u_shr low_toNat)

variable {F : Type} [LawfulCommRing F]

/-- The point a block's weight is evaluated at (`WiringC.Focus`): the first `μ` challenges, the
block's `v` challenges from `pb`, then the bits of `sel` (zero past bit 63). -/
def focusPoint (ch : List F) (mu pb v sel : UInt64) : List F :=
  (List.range mu.toNat).map (fun i => ch.getD i zero) ++
  (List.range v.toNat).map (fun j => ch.getD (pb.toNat + j) zero) ++
  (List.range 64).map (fun k => bitVal (sel.toNat.testBit k))

/-- The evaluator's environment at the focused point. -/
def Env.fenv (env : Env F) (mu pb v sel : UInt64) : WiringCSound.Env F :=
  ⟨focusPoint env.ch mu pb v sel, env.w, env.isZ, env.isZ_ok⟩

theorem testBit_ge64 (x : UInt64) (k : Nat) (hk : 64 ≤ k) : x.toNat.testBit k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) hk))

theorem focusPoint_getD (ch : List F) (mu pb v sel : UInt64) (j : Nat) :
    (focusPoint ch mu pb v sel).getD j zero =
      if j < mu.toNat then ch.getD j zero
      else if j < mu.toNat + v.toNat then ch.getD (pb.toNat + (j - mu.toNat)) zero
      else bitVal (sel.toNat.testBit (j - (mu.toNat + v.toNat))) := by
  unfold focusPoint
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : j < mu.toNat
  · rw [List.append_assoc, List.getElem?_append_left (by simpa using h1)]
    simp [h1]
  · by_cases h2 : j < mu.toNat + v.toNat
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, h1, h2, ite_false, ite_true]
      rw [List.getElem?_map, List.getElem?_range (by omega)]
      rfl
    · rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range, h1, h2, ite_false]
      by_cases h3 : j - (mu.toNat + v.toNat) < 64
      · rw [List.getElem?_map, List.getElem?_range h3]
        rfl
      · rw [List.getElem?_eq_none (by simp; omega), testBit_ge64 _ _ (by omega)]
        rfl

theorem bit_toNat (x u : UInt64) : WiringC.bit x u = x.toNat.testBit u.toNat := by
  by_cases hu : u.toNat < 64
  · have h := WiringCSound.bit_eq x u.toNat hu
    rwa [UInt64.ofNat_toNat] at h
  · rw [testBit_ge64 x _ (by omega)]
    have : ¬ u < 64 := fun h => hu (UInt64.lt_iff_toNat_lt.1 h)
    simp [WiringC.bit, this]

theorem focusCoord_model (env : Env F) (mu pb v sel : UInt64) (hmv : mu.toNat + v.toNat < 2 ^ 64)
    (hpv : pb.toNat + v.toNat < 2 ^ 64) (i : UInt64) :
    (focusCoord (H := Model env) mu pb v sel i : F) = (focusPoint env.ch mu pb v sel).getD i.toNat zero := by
  rw [focusPoint_getD]
  have hmv' : (mu + v).toNat = mu.toNat + v.toNat := u_add hmv
  unfold focusCoord
  by_cases h1 : i < mu
  · have h1' := UInt64.lt_iff_toNat_lt.1 h1
    simp only [h1, h1', ite_true, coord_def]
  · have h1' : ¬ i.toNat < mu.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.2 h)
    by_cases h2 : i < mu + v
    · have h2' : i.toNat < mu.toNat + v.toNat := by rw [← hmv']; exact UInt64.lt_iff_toNat_lt.1 h2
      simp only [h1, h2, h1', h2', ite_false, ite_true, coord_def]
      rw [u_add (by rw [u_sub (by omega)]; omega), u_sub (by omega)]
    · have h2' : ¬ i.toNat < mu.toNat + v.toNat := fun h => h2 (UInt64.lt_iff_toNat_lt.2 (by rw [hmv']; exact h))
      simp only [h1, h2, h1', h2', ite_false]
      rw [bit_toNat, u_sub (by omega), hmv']
      cases sel.toNat.testBit (i.toNat - (mu.toNat + v.toNat)) <;> rfl

theorem toNat_succ' {j k : UInt64} (h : j < k) : (j + 1).toNat = j.toNat + 1 := by
  have h' : j.toNat < k.toNat := UInt64.lt_iff_toNat_lt.1 h
  have hk : k.toNat < 2 ^ 64 := k.toNat_lt
  rw [UInt64.toNat_add]; simp; omega

theorem eqVec_cons' (z : F) (zs : List F) (idx : Nat) :
    eqVec (z :: zs) idx = mul (if idx % 2 = 1 then z else add one z) (eqVec zs (idx / 2)) := rfl

theorem focusProd_model (env : Env F) (mu pb v sel b n i : UInt64) (hmv : mu.toNat + v.toNat < 2 ^ 64)
    (hpv : pb.toNat + v.toNat < 2 ^ 64) :
    ∀ (m : Nat) (u : UInt64) (acc : F), n.toNat - u.toNat = m → u.toNat ≤ n.toNat →
      (focusProd (H := Model env) mu pb v sel b n i u acc : F)
        = mul acc (eqVec ((List.range m).map fun k =>
            (focusPoint env.ch mu pb v sel).getD (b + UInt64.ofNat (u.toNat + k)).toNat zero)
            (i.toNat / 2 ^ u.toNat))
  | 0, u, acc, hm, hu => by
    have h : ¬ u < n := fun h => by have := UInt64.lt_iff_toNat_lt.1 h; omega
    rw [focusProd, dite_eq_right_of_eq_false (eq_false h)]
    show acc = mul acc one
    rw [LawfulCommRing.mul_one]
  | m + 1, u, acc, hm, hu => by
    have h : u < n := UInt64.lt_iff_toNat_lt.2 (by omega)
    have hu1 : (u + 1).toNat = u.toNat + 1 := toNat_succ' h
    rw [focusProd, dite_eq_left_of_eq_true (eq_true h), focusProd_model env mu pb v sel b n i hmv hpv m (u + 1) _ (by rw [hu1]; omega)
      (by rw [hu1]; omega)]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, eqVec_cons', hu1, ← mul_assoc]
    have hb : (focusCoord (H := Model env) mu pb v sel (b + u) : F)
        = (focusPoint env.ch mu pb v sel).getD (b + UInt64.ofNat (u.toNat + 0)).toNat zero := by
      rw [focusCoord_model env mu pb v sel hmv hpv, Nat.add_zero, UInt64.ofNat_toNat]
    have hd : i.toNat / 2 ^ (u.toNat + 1) = i.toNat / 2 ^ u.toNat / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    have hf : ((fun k => (focusPoint env.ch mu pb v sel).getD (b + UInt64.ofNat (u.toNat + k)).toNat zero)
        ∘ Nat.succ) = fun k => (focusPoint env.ch mu pb v sel).getD (b + UInt64.ofNat (u.toNat + 1 + k)).toNat zero := by
      funext k; simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1 k, Nat.succ_eq_add_one]
    rw [hd, hf]
    congr 2
    rw [hb, bit_toNat, Nat.testBit_eq_decide_div_mod_eq]
    show (if decide _ then _ else add one _) = _
    by_cases hc : i.toNat / 2 ^ u.toNat % 2 = 1 <;> simp [hc]


theorem add_noov {b n : UInt64} (h : b ≤ b + n) : (b + n).toNat = b.toNat + n.toNat := by
  have h' := UInt64.le_iff_toNat_le.1 h
  have hb := b.toNat_lt
  have hn := n.toNat_lt
  rw [UInt64.toNat_add] at h' ⊢
  by_cases hc : b.toNat + n.toNat < 2 ^ 64
  · exact Nat.mod_eq_of_lt hc
  · exfalso
    have e : (b.toNat + n.toNat) % 2 ^ 64 = b.toNat + n.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at h'
    omega

theorem shr_toNat (x s : UInt64) : (shr x s).toNat = x.toNat / 2 ^ s.toNat := by
  unfold shr
  by_cases hs : s ≥ 64
  · have hs' : 64 ≤ s.toNat := UInt64.le_iff_toNat_le.1 hs
    rw [ite_eq_left_of_eq_true _ _ (eq_true hs), Nat.div_eq_of_lt (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by omega) hs'))]
    rfl
  · have hs' : s.toNat < 64 := by
      have : ¬ 64 ≤ s.toNat := fun h => hs (UInt64.le_iff_toNat_le.2 h)
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false hs), u_shr x s hs']

theorem lowEq_iff (a b l : UInt64) (hl : l.toNat ≤ 64) :
    lowEq a b l = true ↔ a.toNat % 2 ^ l.toNat = b.toNat % 2 ^ l.toNat := by
  unfold lowEq
  by_cases h : l ≥ 64
  · have h' : l.toNat = 64 := by have := UInt64.le_iff_toNat_le.1 h; simp at this; omega
    rw [ite_eq_left_of_eq_true _ _ (eq_true h), h', Nat.mod_eq_of_lt a.toNat_lt, Nat.mod_eq_of_lt b.toNat_lt]
    simp [← UInt64.toNat_inj]
  · have h' : l.toNat < 64 := by
      have : ¬ 64 ≤ l.toNat := fun hh => h (UInt64.le_iff_toNat_le.2 hh)
      omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h), ← low_toNat a l h', ← low_toNat b l h']
    simp [← UInt64.toNat_inj]

theorem mod_two_pow_succ_iff (j s m : Nat) :
    j % 2 ^ (m + 1) = s % 2 ^ (m + 1) ↔ j % 2 = s % 2 ∧ j / 2 % 2 ^ m = s / 2 % 2 ^ m := by
  rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul, Nat.mod_mul]
  omega

/-- `eq` at the bits of `s` is the indicator that the low `m` bits of the index are `s`'s. -/
theorem eqVec_bits (h2 : Char2 F) : ∀ (m s j : Nat),
    eqVec ((List.range m).map fun u => (bitVal (s.testBit u) : F)) j
      = if j % 2 ^ m = s % 2 ^ m then one else zero
  | 0, s, j => by simp [Nat.mod_one]; rfl
  | m + 1, s, j => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, eqVec_cons']
    have hf : ((fun u => (bitVal (s.testBit u) : F)) ∘ Nat.succ) = fun u => bitVal ((s / 2).testBit u) := by
      funext u
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show s / 2 = s / 2 ^ 1 by rfl, Nat.testBit_div_two_pow]
    rw [hf, eqVec_bits h2 m (s / 2) (j / 2), Nat.testBit_zero]
    simp only [mod_two_pow_succ_iff]
    have hs := Nat.mod_two_eq_zero_or_one s
    have hj := Nat.mod_two_eq_zero_or_one j
    by_cases hq : j / 2 % 2 ^ m = s / 2 % 2 ^ m
    · simp only [hq, and_true, ite_true, LawfulCommRing.mul_one]
      rcases hs with hs | hs <;> rcases hj with hj | hj <;>
        simp [hs, hj, bitVal, add_self_char2 h2, add_zero]
    · simp only [hq, and_false, ite_false, LawfulCommRing.mul_zero]

theorem vec_toNat_add (x : List F) (b n : UInt64) (hbn : b.toNat + n.toNat < 2 ^ 64) :
    vec x b n = (List.range n.toNat).map fun u => x.getD (b.toNat + u) zero := by
  unfold vec
  refine List.map_congr_left (fun u hu => ?_)
  have hu' := List.mem_range.1 hu
  rw [u_add (by rw [u_ofNat (by omega)]; omega), u_ofNat (by omega)]

theorem nInB_toNat (mu v b n : UInt64) (hmv : mu.toNat + v.toNat < 2 ^ 64) (hbn : b.toNat + n.toNat < 2 ^ 64) :
    (nInB mu v b n).toNat = if b.toNat < mu.toNat + v.toNat then
      (if b.toNat + n.toNat ≤ mu.toNat + v.toNat then n.toNat else mu.toNat + v.toNat - b.toNat) else 0 := by
  have hmv' : (mu + v).toNat = mu.toNat + v.toNat := u_add hmv
  have hbn' : (b + n).toNat = b.toNat + n.toNat := u_add hbn
  unfold nInB
  by_cases h1 : b < mu + v
  · have h1' : b.toNat < mu.toNat + v.toNat := by rw [← hmv']; exact UInt64.lt_iff_toNat_lt.1 h1
    by_cases h2 : b + n ≤ mu + v
    · have h2' : b.toNat + n.toNat ≤ mu.toNat + v.toNat := by
        rw [← hmv', ← hbn']; exact UInt64.le_iff_toNat_le.1 h2
      simp only [h1, h2, h1', h2', ite_true]
    · have h2' : ¬ b.toNat + n.toNat ≤ mu.toNat + v.toNat := fun h =>
        h2 (UInt64.le_iff_toNat_le.2 (by rw [hmv', hbn']; exact h))
      simp only [h1, h2, h1', h2', ite_true, ite_false]
      rw [u_sub (by rw [hmv']; omega), hmv']
  · have h1' : ¬ b.toNat < mu.toNat + v.toNat := fun h => h1 (UInt64.lt_iff_toNat_lt.2 (by rw [hmv']; exact h))
    simp only [h1, h1', ite_false]
    rfl

/-- **`focusEq` is `eq` on the focused point**, for every run. -/
theorem focusEq_model (h2 : Char2 F) (env : Env F) (mu pb v sel : UInt64) (hmv : mu.toNat + v.toNat < 2 ^ 64)
    (hpv : pb.toNat + v.toNat < 2 ^ 64) (b n i : UInt64) :
    (focusEq (H := Model env) mu pb v sel b n i : F) = eqVec (vec (focusPoint env.ch mu pb v sel) b n) i.toNat := by
  unfold focusEq
  by_cases c1 : (plainRun b n && b + n ≤ mu) = true
  · rw [ite_eq_left_of_eq_true _ _ (eq_true c1)]
    simp only [plainRun, Bool.and_eq_true, decide_eq_true_eq] at c1
    obtain ⟨⟨-, hbb⟩, hbm⟩ := c1
    have hbn := add_noov hbb
    have hbm' := UInt64.le_iff_toNat_le.1 hbm
    rw [hbn] at hbm'
    show eqVec (vec env.ch b n) i.toNat = _
    rw [vec_toNat_add _ _ _ (by rw [← hbn]; exact UInt64.toNat_lt _),
      vec_toNat_add _ _ _ (by rw [← hbn]; exact UInt64.toNat_lt _)]
    congr 1
    refine List.map_congr_left (fun u hu => ?_)
    have hu' := List.mem_range.1 hu
    rw [focusPoint_getD, WiringCSound.ite_t _ _ (by omega)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false c1)]
    by_cases c2 : (plainRun b n && mu ≤ b) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true c2)]
      simp only [plainRun, Bool.and_eq_true, decide_eq_true_eq] at c2
      obtain ⟨⟨hn64, hbb⟩, hmb⟩ := c2
      have hn64' : n.toNat ≤ 64 := UInt64.le_iff_toNat_le.1 hn64
      have hbn := add_noov hbb
      have hbn2 : b.toNat + n.toNat < 2 ^ 64 := by rw [← hbn]; exact UInt64.toNat_lt _
      have hmb' := UInt64.le_iff_toNat_le.1 hmb
      have hK := nInB_toNat mu v b n hmv hbn2
      generalize hk : nInB mu v b n = k at hK ⊢
      generalize hKn : k.toNat = K at hK
      have hKN : K ≤ n.toNat := by (split at hK) <;> (try split at hK) <;> omega
      have hKb : K = 0 ∨ b.toNat + K ≤ mu.toNat + v.toNat := by (split at hK) <;> (try split at hK) <;> omega
      have hKb' : n.toNat - K = 0 ∨ mu.toNat + v.toNat ≤ b.toNat + K := by (split at hK) <;> (try split at hK) <;> omega
      -- the focused coordinates split into the block's and the selector's
      have hsplit : vec (focusPoint env.ch mu pb v sel) b n
          = vec env.ch (pb + (b - mu)) k ++ (List.range (n.toNat - K)).map
              (fun u => (bitVal ((sel.toNat / 2 ^ (b.toNat + K - (mu.toNat + v.toNat))).testBit u) : F)) := by
        rw [vec_toNat_add _ _ _ hbn2, show n.toNat = K + (n.toNat - K) by omega, List.range_add, List.map_append,
          List.map_map, Nat.add_sub_cancel_left]
        congr 1
        · rcases hKb with h0 | hle
          · have hk0 : k = 0 := by rw [← UInt64.toNat_inj, hKn, h0]; rfl
            rw [hk0, h0]; rfl
          · have hpb : (pb + (b - mu)).toNat = pb.toNat + (b.toNat - mu.toNat) := by
              rw [u_add (by rw [u_sub hmb']; omega), u_sub hmb']
            rw [vec_toNat_add _ _ _ (by rw [hpb, hKn]; omega), hpb, hKn]
            refine List.map_congr_left (fun u hu => ?_)
            have hu' := List.mem_range.1 hu
            rw [focusPoint_getD, WiringCSound.ite_f _ _ (by omega), WiringCSound.ite_t _ _ (by omega)]
            congr 1
            omega
        · refine List.map_congr_left (fun u hu => ?_)
          have hu' := List.mem_range.1 hu
          simp only [Function.comp]
          rw [focusPoint_getD, WiringCSound.ite_f _ _ (by omega), WiringCSound.ite_f _ _ (by omega), Nat.testBit_div_two_pow]
          congr 2
          omega
      have hlen : (vec env.ch (pb + (b - mu)) k).length = K := by rw [WiringCSound.vec_length, hKn]
      rw [hsplit, eqVec_append, hlen, eqVec_bits h2]
      -- the selector test
      have hsm : selMatch mu v sel b n i = true ↔
          i.toNat / 2 ^ K % 2 ^ (n.toNat - K)
            = sel.toNat / 2 ^ (b.toNat + K - (mu.toNat + v.toNat)) % 2 ^ (n.toNat - K) := by
        unfold selMatch
        rw [hk, lowEq_iff _ _ _ (by rw [u_sub (by omega), hKn]; omega), shr_toNat, shr_toNat, hKn,
          u_sub (by omega), hKn]
        rcases hKb' with h | h
        · rw [h]; simp [Nat.mod_one]
        · have hbk : (b + k).toNat = b.toNat + K := by rw [u_add (by rw [hKn]; omega), hKn]
          rw [u_sub (by rw [hbk, u_add hmv]; omega), hbk, u_add hmv]
      by_cases hm : selMatch mu v sel b n i = true
      · rw [WiringCSound.ite_t _ _ (hsm.1 hm), LawfulCommRing.mul_one]
        simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases hk0 : k = 0
        · subst hk0
          simp only [beq_self_eq_true, ite_true]
          show (one : F) = eqVec (vec env.ch (pb + (b - mu)) 0) i.toNat
          rfl
        · simp only [beq_iff_eq, hk0, ite_false]
          rfl
      · have hm' : selMatch mu v sel b n i = false := by simpa using hm
        rw [WiringCSound.ite_f _ _ (fun h => hm (hsm.2 h)), LawfulCommRing.mul_zero]
        simp only [hm', Bool.not_false, ite_true]
        rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false c2)]
      refine (focusProd_model env mu pb v sel b n i hmv hpv n.toNat 0 (one : F) (by simp) (by simp)).trans ?_
      simp only [UInt64.toNat_zero, Nat.zero_add, Nat.pow_zero, Nat.div_one, LawfulCommRing.one_mul]
      rfl

theorem focusAddEqMul_model (env : Env F) (mu pb v sel : UInt64) (a h : F) (b n i : UInt64) :
    (focusAddEqMul (H := Model env) mu pb v sel a h b n i : F)
      = add a (mul h (focusEq (H := Model env) mu pb v sel b n i : F)) := by
  unfold focusAddEqMul focusEq
  by_cases c1 : (plainRun b n && b + n ≤ mu) = true
  · simp only [c1, ite_true]; rfl
  · simp only [c1, Bool.false_eq_true, ite_false]
    by_cases c2 : (plainRun b n && mu ≤ b) = true
    · simp only [c2, ite_true]
      by_cases hm : selMatch mu v sel b n i = true
      · simp only [hm, Bool.not_true, Bool.false_eq_true, ite_false]
        by_cases hk : nInB mu v b n = 0
        · simp only [hk, beq_self_eq_true, ite_true]
          show add a h = add a (mul h one)
          rw [LawfulCommRing.mul_one]
        · simp only [beq_iff_eq, hk, ite_false]; rfl
      · have hm' : selMatch mu v sel b n i = false := by simpa using hm
        simp only [hm', Bool.not_false, ite_true]
        show a = add a (mul h zero)
        rw [LawfulCommRing.mul_zero, add_zero]
    · simp only [c2, Bool.false_eq_true, ite_false]; rfl

/-- **The run's operations at the focused point are `WiringCSound`'s there.** The identity on
values and `s ↦ ⟨s, d, ok⟩` on states carry every evaluator operation of `WiringCSound.instModel`
at `focusPoint` to `WiringC.instFocus` over `model`, so `WiringCRecord.evalAt_hom` runs a block's
weight at the model of the receiver: it pushes `WiringCSound`'s entries and keeps `d` and `ok`.
Hypotheses: `Char2 F`; `hmv`, `hpv`: the block's coordinates `μ + v` and `pb + v` do not wrap
(`recvOk` bounds `μ` and `v` below 64, and the receiver's `pb` is `μ` plus the variables of the
blocks before). -/
theorem focusHom (h2 : Char2 F) (env : Env F) (mu pb v sel : UInt64) (hmv : mu.toNat + v.toNat < 2 ^ 64)
    (hpv : pb.toNat + v.toNat < 2 ^ 64) (d : Nat) (ok : Bool) :
    WiringCRecord.Hom (H₁ := WiringCSound.Model (env.fenv mu pb v sel)) (T₁ := List F)
      (H₂ := Focus (Model env) mu pb v sel) (T₂ := St F) (fun x => (x : F)) (fun s => ⟨s, d, ok⟩) where
  mul _ _ := rfl
  add _ _ := rfl
  zero := rfl
  one := rfl
  coord i := (focusCoord_model env mu pb v sel hmv hpv i).symm
  eq b n i := (focusEq_model h2 env mu pb v sel hmv hpv b n i).symm
  word _ := rfl
  push _ _ := rfl
  get _ _ := rfl
  len _ := rfl
  isZero _ := rfl
  addEqMul a h b n i := by
    show add a (mul h (eqVec (vec (focusPoint env.ch mu pb v sel) b n) i.toNat))
      = (focusAddEqMul (H := Model env) mu pb v sel a h b n i : F)
    rw [focusAddEqMul_model, focusEq_model h2 env mu pb v sel hmv hpv]

/-- The model's evaluator operations from `WiringCSound`'s at the challenges, with `s ↦ ⟨s, d, ok⟩`
on states (`hom` the other way). -/
theorem homBack (env : Env F) (d : Nat) (ok : Bool) :
    WiringCRecord.Hom (H₁ := WiringCSound.Model env.wenv) (T₁ := List F) (H₂ := Model env) (T₂ := St F)
      (fun x => (x : F)) (fun s => ⟨s, d, ok⟩) where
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
  addEqMul _ _ _ _ _ := rfl

/-- **A block's weight at the receiver's model** pushes `WiringCSound`'s entries at the focused
point and keeps the challenges drawn and the verdict. -/
theorem evalAt_focus (h2 : Char2 F) (env : Env F) (mu pb v sel : UInt64) (hmv : mu.toNat + v.toNat < 2 ^ 64)
    (hpv : pb.toNat + v.toNat < 2 ^ 64) (tgt : Bool) (t : St F) (mu' n : UInt64) :
    evalAt (H := Focus (Model env) mu pb v sel) tgt t mu' n
      = ⟨evalAt (H := WiringCSound.Model (env.fenv mu pb v sel)) tgt t.s mu' n, t.d, t.ok⟩ :=
  (WiringCRecord.evalAt_hom (focusHom h2 env mu pb v sel hmv hpv t.d t.ok) tgt t.s mu' n).symm

/-- **The target at the receiver's model** pushes `WiringCSound`'s entries at the challenges and
keeps the challenges drawn and the verdict. -/
theorem evalAt_model (env : Env F) (tgt : Bool) (t : St F) (mu' n : UInt64) :
    evalAt (H := Model env) tgt t mu' n = ⟨evalAt (H := WiringCSound.Model env.wenv) tgt t.s mu' n, t.d, t.ok⟩ :=
  (WiringCRecord.evalAt_hom (homBack env t.d t.ok) tgt t.s mu' n).symm

end focus

#assert_std_axioms hom drawN_model roundNext_eval rounds_model focusEq_model focusHom homBack evalAt_focus
  evalAt_model

end Dsig.Verifier.WiringCDyn
