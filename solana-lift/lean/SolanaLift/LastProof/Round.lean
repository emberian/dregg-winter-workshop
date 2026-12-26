-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.LastProof.Elts
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# A round of a sum-check, as the program makes it

`roundF d` takes the claim at `r1` against the round polynomial sent as `(c0, c2, …, cd)` at `r2`, `c1` being what makes the
sum over `0` and `1` the claim, to its value at the element at `r3`. `roundF_spec`: from canonical elements, the claim becomes
`roundVal` of them, canonical, and only the claim's bytes and the round's scratch element below `fp` change.
`roundVal_eval`: that is the polynomial with coefficients `c0, c1, c2, …, cd` at the challenge, and its values at `0` and `1`
add up to the claim.
-/

namespace SolanaLift.LastProof
open Trjitt.Sbpf SolanaLift.Asm Dsig.LastProof.Ext Dsig.Piop

set_option autoImplicit false

/-! ## The calls -/

def rClaim : Reg × Int32 := (r6, 0)
def rCoef (i : Nat) : Reg × Int32 := (r7, 24 * Int32.ofNat i)
def rPoint : Reg × Int32 := (r8, 0)
def rTemp : Reg × Int32 := (fp, -24)

/-- `roundF d`'s calls. -/
def roundOps (d : Nat) : List COp :=
  [⟨.sub, rTemp, rClaim, rCoef 0⟩, ⟨.sub, rTemp, rTemp, rCoef 0⟩] ++
    ((List.range (d - 1)).map fun i => ⟨.sub, rTemp, rTemp, rCoef (i + 1)⟩) ++
    [⟨.mul, rClaim, rCoef (d - 1), rPoint⟩] ++
    ((List.range (d - 2)).reverse.flatMap fun i => [⟨.add, rClaim, rClaim, rCoef (i + 1)⟩, ⟨.mul, rClaim, rClaim, rPoint⟩]) ++
    [⟨.add, rClaim, rClaim, rTemp⟩, ⟨.mul, rClaim, rClaim, rPoint⟩, ⟨.add, rClaim, rClaim, rCoef 0⟩]

theorem roundF_eq (d : Nat) : roundF d = .seq (.ops [mov r6 r1, mov r7 r2, mov r8 r3]) (.all ((roundOps d).map COp.code)) := by
  simp only [roundF, roundOps, List.map_append, List.map_cons, List.map_nil, List.map_map, List.map_flatMap]
  rfl

/-! ## Two elements written -/

section Two
variable (Ca Ta : UInt64) (M0 : UInt64 → Ext)

/-- The map with `c` at `Ca`, `t` at `Ta` and `M0` elsewhere. -/
def mk2 (c t : Ext) : UInt64 → Ext := fun A => if A = Ca then c else if A = Ta then t else M0 A

/-- What a call writing `Ca` or `Ta` does to the two. -/
def stepCT (R : Reg → UInt64) (p : Ext × Ext) (o : COp) : Ext × Ext :=
  let v := o.op.val (mk2 Ca Ta M0 p.1 p.2 (place R o.d)) (mk2 Ca Ta M0 p.1 p.2 (place R o.a)) (mk2 Ca Ta M0 p.1 p.2 (place R o.b))
  if place R o.d = Ca then (v, p.2) else (p.1, v)

theorem apply_mk2 (R : Reg → UInt64) (hCT : Ta ≠ Ca) (o : COp) (hd : place R o.d = Ca ∨ place R o.d = Ta) (c t : Ext) :
    o.apply R (mk2 Ca Ta M0 c t) = mk2 Ca Ta M0 (stepCT Ca Ta M0 R (c, t) o).1 (stepCT Ca Ta M0 R (c, t) o).2 := by
  funext A
  unfold COp.apply stepCT
  rcases hd with hd | hd
  · simp only [hd, ↓reduceIte]
    unfold mk2
    by_cases e : A = Ca
    · simp [e]
    · simp [e]
  · have : ¬ place R o.d = Ca := by rw [hd]; exact hCT
    simp only [this, ↓reduceIte]
    rw [hd]
    unfold mk2
    by_cases e : A = Ca
    · simp [e, Ne.symm hCT]
    · by_cases f : A = Ta
      · simp [f, hCT]
      · simp [e, f]

theorem fold_mk2 (R : Reg → UInt64) (hCT : Ta ≠ Ca) :
    ∀ (L : List COp), (∀ o ∈ L, place R o.d = Ca ∨ place R o.d = Ta) → ∀ c t,
      L.foldl (fun M o => o.apply R M) (mk2 Ca Ta M0 c t) =
        mk2 Ca Ta M0 (L.foldl (stepCT Ca Ta M0 R) (c, t)).1 (L.foldl (stepCT Ca Ta M0 R) (c, t)).2
  | [], _, _, _ => rfl
  | o :: L, h, c, t => by
    rw [List.foldl_cons, apply_mk2 Ca Ta M0 R hCT o (h o List.mem_cons_self), fold_mk2 R hCT L
      (fun o' ho => h o' (List.mem_cons_of_mem _ ho))]
    rfl

theorem mk2_C (c t : Ext) : mk2 Ca Ta M0 c t Ca = c := by simp [mk2]
theorem mk2_T (hCT : Ta ≠ Ca) (c t : Ext) : mk2 Ca Ta M0 c t Ta = t := by simp [mk2, hCT]
theorem mk2_M {A : UInt64} (h1 : A ≠ Ca) (h2 : A ≠ Ta) (c t : Ext) : mk2 Ca Ta M0 c t A = M0 A := by simp [mk2, h1, h2]

end Two

/-! ## What the round leaves -/

/-- The claim after `roundF d`, as the program computes it: `c1`, then the value by Horner's rule from the top. -/
def roundVal (claim : Ext) (cs : Nat → Ext) (z : Ext) (d : Nat) : Ext :=
  let t := (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs (i + 1)))
    (CommRingOps.sub (CommRingOps.sub claim (cs 0)) (cs 0))
  let cl := (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (cs (i + 1))) z)
    (CommRingOps.mul (cs (d - 1)) z)
  CommRingOps.add (CommRingOps.mul (CommRingOps.add cl t) z) (cs 0)

/-- Where `roundF`'s coefficient `i` is. -/
def kAt (s : St) (i : Nat) : UInt64 := s.reg 2 + sext32To64 (24 * Int32.ofNat i)
/-- Its scratch element. -/
def tAt (s : St) : UInt64 := s.reg 10 + sext32To64 (-24)

/-- The places `roundF d` reads and writes. -/
def roundAs (s : St) (d : Nat) : List UInt64 := [s.reg 1, s.reg 3, tAt s] ++ (List.range d).map (kAt s)

theorem sext_zero : sext32To64 0 = 0 := by decide

theorem roundOps_shape (d : Nat) (hd : 2 ≤ d) : ∀ o ∈ roundOps d, (o.d = rTemp ∨ o.d = rClaim) ∧ (o.a = rTemp ∨ o.a = rClaim ∨ ∃ i, i < d ∧ o.a = rCoef i) ∧
    (o.b = rTemp ∨ o.b = rClaim ∨ o.b = rPoint ∨ ∃ i, i < d ∧ o.b = rCoef i) ∧ (o.op = .mul ∨ o.op = .mulAdd → o.b = rPoint) ∧ o.op ≠ .mulAdd := by
  intro o ho
  simp only [roundOps, List.mem_append, List.mem_cons, List.mem_map, List.mem_range, List.mem_flatMap, List.mem_reverse,
    List.mem_nil_iff, or_false] at ho
  rcases ho with ((((rfl | rfl) | ⟨i, hi, rfl⟩) | rfl) | ⟨i, hi, rfl | rfl⟩) | (rfl | rfl | rfl)
  · exact ⟨.inl rfl, .inr (.inl rfl), .inr (.inr (.inr ⟨0, by omega, rfl⟩)), (fun h => by rcases h with h | h <;> cases h), fun h => by cases h⟩
  · exact ⟨.inl rfl, .inl rfl, .inr (.inr (.inr ⟨0, by omega, rfl⟩)), (fun h => by rcases h with h | h <;> cases h), fun h => by cases h⟩
  · exact ⟨.inl rfl, .inl rfl, .inr (.inr (.inr ⟨i + 1, by omega, rfl⟩)), (fun h => by rcases h with h | h <;> cases h), fun h => by cases h⟩
  · exact ⟨.inr rfl, .inr (.inr ⟨d - 1, by omega, rfl⟩), .inr (.inr (.inl rfl)), (fun _ => rfl), fun h => by cases h⟩
  · exact ⟨.inr rfl, .inr (.inl rfl), .inr (.inr (.inr ⟨i + 1, by omega, rfl⟩)), (fun h => by rcases h with h | h <;> cases h), fun h => by cases h⟩
  · exact ⟨.inr rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), (fun _ => rfl), fun h => by cases h⟩
  · exact ⟨.inr rfl, .inr (.inl rfl), .inl rfl, (fun h => by rcases h with h | h <;> cases h), fun h => by cases h⟩
  · exact ⟨.inr rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), (fun _ => rfl), fun h => by cases h⟩
  · exact ⟨.inr rfl, .inr (.inl rfl), .inr (.inr (.inr ⟨0, by omega, rfl⟩)), (fun h => by rcases h with h | h <;> cases h), fun h => by cases h⟩

theorem roundOps_head (d : Nat) : roundOps d = ⟨.sub, rTemp, rClaim, rCoef 0⟩ :: (roundOps d).tail := rfl

/-- The fold over `roundF d`'s calls, for any step. -/
theorem roundOps_foldl {β : Type} (g : β → COp → β) (init : β) (d : Nat) :
    (roundOps d).foldl g init =
      g (g (g ((List.range (d - 2)).reverse.flatMap (fun i => [⟨.add, rClaim, rClaim, rCoef (i + 1)⟩, ⟨.mul, rClaim, rClaim, rPoint⟩])
        |>.foldl g (g (((List.range (d - 1)).map fun i => (⟨.sub, rTemp, rTemp, rCoef (i + 1)⟩ : COp)).foldl g
          (g (g init ⟨.sub, rTemp, rClaim, rCoef 0⟩) ⟨.sub, rTemp, rTemp, rCoef 0⟩)) ⟨.mul, rClaim, rCoef (d - 1), rPoint⟩))
        ⟨.add, rClaim, rClaim, rTemp⟩) ⟨.mul, rClaim, rClaim, rPoint⟩) ⟨.add, rClaim, rClaim, rCoef 0⟩ := by
  simp only [roundOps, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The fold of `roundF d`'s calls, at the claim, over any map from addresses to elements. -/
theorem round_fold (d : Nat) (hd : 2 ≤ d) (R : Reg → UInt64) (C Z T : UInt64) (k : Nat → UInt64) (M0 : UInt64 → Ext)
    (pC : place R rClaim = C) (pZ : place R rPoint = Z) (pT : place R rTemp = T) (pK : ∀ i, place R (rCoef i) = k i)
    (hZC : Z ≠ C) (hTC : T ≠ C) (hTZ : T ≠ Z) (hkC : ∀ i, i < d → k i ≠ C) (hkT : ∀ i, i < d → k i ≠ T) :
    (roundOps d).foldl (fun M o => o.apply R M) M0 C = roundVal (M0 C) (fun i => M0 (k i)) (M0 Z) d := by
  have hCT : T ≠ C := hTC
  have dst : ∀ o ∈ roundOps d, place R o.d = C ∨ place R o.d = T := by
    intro o ho
    obtain ⟨sd, -⟩ := roundOps_shape d hd o ho
    rcases sd with e | e <;> rw [e]
    · exact .inr pT
    · exact .inl pC
  have e0 : M0 = mk2 (C) (T) M0 (M0 (C)) (M0 (T)) := by
    funext A
    unfold mk2
    by_cases e : A = C
    · subst e; simp
    · by_cases f : A = T
      · subst f; simp [e]
      · simp [e, f]
  have fold := fold_mk2 (C) (T) M0 R hCT (roundOps d) dst (M0 (C)) (M0 (T))
  rw [← e0] at fold
  -- each call on the two
  let cs : Nat → Ext := fun i => M0 (k i)
  let z := M0 (Z)
  have rk (i : Nat) (hi : i < d) (c t : Ext) : mk2 (C) (T) M0 c t (k i) = cs i :=
    mk2_M _ _ _ (hkC i hi) (hkT i hi) c t
  have rz (c t : Ext) : mk2 (C) (T) M0 c t (Z) = z := mk2_M _ _ _ hZC (fun h => hTZ h.symm) c t
  have rc (c t : Ext) : mk2 (C) (T) M0 c t (C) = c := mk2_C _ _ _ c t
  have rt (c t : Ext) : mk2 (C) (T) M0 c t (T) = t := mk2_T _ _ _ hCT c t
  have nT : ¬ T = C := hCT
  have subs : ∀ (L : List Nat), (∀ i ∈ L, i + 1 < d) → ∀ c t,
      (L.map fun i => (⟨.sub, rTemp, rTemp, rCoef (i + 1)⟩ : COp)).foldl (stepCT (C) (T) M0 R) (c, t) =
        (c, L.foldl (fun acc i => CommRingOps.sub acc (cs (i + 1))) t) := by
    intro L
    induction L with
    | nil => intro _ _ _; rfl
    | cons i L ih =>
      intro hL c t
      rw [List.map_cons, List.foldl_cons, List.foldl_cons]
      have : stepCT (C) (T) M0 R (c, t) ⟨.sub, rTemp, rTemp, rCoef (i + 1)⟩ = (c, CommRingOps.sub t (cs (i + 1))) := by
        simp only [stepCT, pT, pK, nT, ↓reduceIte, rt, rk (i + 1) (hL i List.mem_cons_self), FOp.val]
      rw [this]
      exact ih (fun j hj => hL j (List.mem_cons_of_mem _ hj)) c _
  have horner : ∀ (L : List Nat), (∀ i ∈ L, i + 1 < d) → ∀ c t,
      (L.flatMap fun i => ([⟨.add, rClaim, rClaim, rCoef (i + 1)⟩, ⟨.mul, rClaim, rClaim, rPoint⟩] : List COp)).foldl
          (stepCT (C) (T) M0 R) (c, t) =
        (L.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (cs (i + 1))) z) c, t) := by
    intro L
    induction L with
    | nil => intro _ _ _; rfl
    | cons i L ih =>
      intro hL c t
      rw [List.flatMap_cons, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil, List.foldl_cons]
      have e1 : stepCT (C) (T) M0 R (c, t) ⟨.add, rClaim, rClaim, rCoef (i + 1)⟩ =
          (CommRingOps.add c (cs (i + 1)), t) := by
        simp only [stepCT, pC, pK, ↓reduceIte, rc, rk (i + 1) (hL i List.mem_cons_self), FOp.val]
      have e2 (c' : Ext) : stepCT (C) (T) M0 R (c', t) ⟨.mul, rClaim, rClaim, rPoint⟩ = (CommRingOps.mul c' z, t) := by
        simp only [stepCT, pC, pZ, ↓reduceIte, rc, rz, FOp.val]
      rw [e1, e2]
      exact ih (fun j hj => hL j (List.mem_cons_of_mem _ hj)) _ t
  have whole : (roundOps d).foldl (stepCT (C) (T) M0 R) (M0 (C), M0 (T)) =
      (roundVal (M0 (C)) cs z d, (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs (i + 1)))
        (CommRingOps.sub (CommRingOps.sub (M0 (C)) (cs 0)) (cs 0))) := by
    rw [roundOps_foldl]
    have a1 : stepCT (C) (T) M0 R (M0 (C), M0 (T)) ⟨.sub, rTemp, rClaim, rCoef 0⟩ =
        (M0 (C), CommRingOps.sub (M0 (C)) (cs 0)) := by
      simp only [stepCT, pT, pC, pK, nT, ↓reduceIte, rc, rk 0 (by omega), FOp.val]
    have a2 (c t : Ext) : stepCT (C) (T) M0 R (c, t) ⟨.sub, rTemp, rTemp, rCoef 0⟩ = (c, CommRingOps.sub t (cs 0)) := by
      simp only [stepCT, pT, pK, nT, ↓reduceIte, rt, rk 0 (by omega), FOp.val]
    have a3 (c t : Ext) : stepCT (C) (T) M0 R (c, t) ⟨.mul, rClaim, rCoef (d - 1), rPoint⟩ =
        (CommRingOps.mul (cs (d - 1)) z, t) := by
      simp only [stepCT, pC, pK, pZ, ↓reduceIte, rk (d - 1) (by omega), rz, FOp.val]
    have a4 (c t : Ext) : stepCT (C) (T) M0 R (c, t) ⟨.add, rClaim, rClaim, rTemp⟩ = (CommRingOps.add c t, t) := by
      simp only [stepCT, pC, pT, ↓reduceIte, rc, rt, FOp.val]
    have a5 (c t : Ext) : stepCT (C) (T) M0 R (c, t) ⟨.mul, rClaim, rClaim, rPoint⟩ = (CommRingOps.mul c z, t) := by
      simp only [stepCT, pC, pZ, ↓reduceIte, rc, rz, FOp.val]
    have a6 (c t : Ext) : stepCT (C) (T) M0 R (c, t) ⟨.add, rClaim, rClaim, rCoef 0⟩ = (CommRingOps.add c (cs 0), t) := by
      simp only [stepCT, pC, pK, ↓reduceIte, rc, rk 0 (by omega), FOp.val]
    rw [a1, a2, subs _ (fun i hi => by simp only [List.mem_range] at hi; omega), a3,
      horner _ (fun i hi => by simp only [List.mem_reverse, List.mem_range] at hi; omega), a4, a5, a6]
    rfl
  rw [fold, whole, rc]

/-- **A round of a sum-check.** -/
theorem roundF_spec {fs : List Code} (F : HasField fs) {D n : Nat} (d : Nat) (hd : 2 ≤ d) {s u : St}
    (h : Exec fs D (roundF d) s n u)
    (lay : ∀ x ∈ roundAs s d, ∀ y ∈ roundAs s d, x = y ∨ Sep x y)
    (hZC : s.reg 3 ≠ s.reg 1) (hTC : tAt s ≠ s.reg 1) (hTZ : tAt s ≠ s.reg 3)
    (hkC : ∀ i, i < d → kAt s i ≠ s.reg 1) (hkT : ∀ i, i < d → kAt s i ≠ tAt s)
    (hc : Canon s.mem.byte (s.reg 1)) (hz : Canon s.mem.byte (s.reg 3)) (hk : ∀ i, i < d → Canon s.mem.byte (kAt s i)) :
    Canon u.mem.byte (s.reg 1) ∧
    eltAt u.mem.byte (s.reg 1) =
      roundVal (eltAt s.mem.byte (s.reg 1)) (fun i => eltAt s.mem.byte (kAt s i)) (eltAt s.mem.byte (s.reg 3)) d ∧
    (∀ z, ¬ (z - s.reg 1 < 24) → ¬ (z - tAt s < 24) → u.mem.byte z = s.mem.byte z) ∧
    u.mem.rd = s.mem.rd ∧ u.mem.wr = s.mem.wr ∧ u.reg 10 = s.reg 10 := by
  rw [roundF_eq] at h
  obtain ⟨s1, n1, n2, h1, h2, -⟩ := exec_seq h
  obtain ⟨-, rfl⟩ := exec_ops h1 (fun k e => by cases e)
  generalize hR : (run [mov r6 r1, mov r7 r2, mov r8 r3] s).reg = R
  have m1 : (run [mov r6 r1, mov r7 r2, mov r8 r3] s).mem = s.mem := by asm []
  have R6 : R 6 = s.reg 1 := by rw [← hR]; asm []
  have R7 : R 7 = s.reg 2 := by rw [← hR]; asm []
  have R8 : R 8 = s.reg 3 := by rw [← hR]; asm []
  have R10 : R 10 = s.reg 10 := by rw [← hR]; asm []
  have pC : place R rClaim = s.reg 1 := by simp only [place, rClaim, r6, R6, sext_zero, UInt64.add_zero]
  have pZ : place R rPoint = s.reg 3 := by simp only [place, rPoint, r8, R8, sext_zero, UInt64.add_zero]
  have pT : place R rTemp = tAt s := by simp only [place, rTemp, fp, R10, tAt]
  have pK (i : Nat) : place R (rCoef i) = kAt s i := by simp only [place, rCoef, r7, R7, kAt]
  have shape := roundOps_shape d hd
  let As := roundAs s d
  let Ws := [s.reg 1, tAt s]
  have mC : s.reg 1 ∈ As := by simp [As, roundAs]
  have mZ : s.reg 3 ∈ As := by simp [As, roundAs]
  have mT : tAt s ∈ As := by simp [As, roundAs]
  have mK (i : Nat) (hi : i < d) : kAt s i ∈ As := by simp only [As, roundAs, List.mem_append, List.mem_map, List.mem_range]; exact .inr ⟨i, hi, rfl⟩
  have lay' : Laid R (roundOps d) As Ws := by
    refine ⟨fun o ho A hA => ?_, fun o ho => ?_, lay, fun o ho => ?_, fun o ho hp => ?_⟩
    · obtain ⟨sd, sa, sb, -, -⟩ := shape o ho
      simp only [COp.places, List.mem_cons, List.mem_nil_iff, or_false] at hA
      rcases hA with rfl | rfl | rfl
      · rcases sd with e | e <;> rw [e] <;> simp only [pT, pC, mT, mC]
      · rcases sa with e | e | ⟨i, hi, e⟩ <;> rw [e]
        · rw [pT]; exact mT
        · rw [pC]; exact mC
        · rw [pK]; exact mK i hi
      · rcases sb with e | e | e | ⟨i, hi, e⟩ <;> rw [e]
        · rw [pT]; exact mT
        · rw [pC]; exact mC
        · rw [pZ]; exact mZ
        · rw [pK]; exact mK i hi
    · obtain ⟨sd, -⟩ := shape o ho
      rcases sd with e | e <;> rw [e] <;> simp [pT, pC, Ws]
    · obtain ⟨sd, sa, sb, -⟩ := shape o ho
      have r1 : 6 ≤ o.d.1 ∧ o.d.1 ≤ 10 := by rcases sd with e | e <;> rw [e] <;> decide
      have r2 : 6 ≤ o.a.1 ∧ o.a.1 ≤ 10 := by
        rcases sa with e | e | ⟨i, _, e⟩ <;> rw [e]
        · decide
        · decide
        · exact show (6 : Reg) ≤ 7 ∧ (7 : Reg) ≤ 10 by decide
      have r3 : 6 ≤ o.b.1 ∧ o.b.1 ≤ 10 := by
        rcases sb with e | e | e | ⟨i, _, e⟩ <;> rw [e]
        · decide
        · decide
        · decide
        · exact show (6 : Reg) ≤ 7 ∧ (7 : Reg) ≤ 10 by decide
      simp [COp.regsOk, r1, r2, r3]
    · obtain ⟨sd, -, -, sp, -⟩ := shape o ho
      rw [sp hp, pZ]
      rcases sd with e | e <;> rw [e]
      · rw [pT]; exact fun h => hTZ h.symm
      · rw [pC]; exact hZC
  -- what is known: the claim, the point, the coefficients, and the scratch element after the first call
  let Kn0 : UInt64 → Prop := fun A => A = s.reg 1 ∨ A = s.reg 3 ∨ ∃ i, i < d ∧ A = kAt s i
  have kn : KnownOk R (roundOps d) Kn0 := by
    have e := roundOps_head d
    rw [e]
    refine ⟨⟨by rw [pC]; exact .inl rfl, by rw [pK]; exact .inr (.inr ⟨0, by omega, rfl⟩), fun h => by cases h⟩,
      knownOk_of R (fun A => Kn0 A ∨ A = tAt s) _ _ (fun A h => by rw [pT] at *; exact h) (fun o ho => ?_)⟩
    have ho' : o ∈ roundOps d := by rw [e]; exact List.mem_cons_of_mem _ ho
    obtain ⟨-, sa, sb, -, sm⟩ := shape o ho'
    refine ⟨?_, ?_, fun hm => ?_⟩
    · rcases sa with e | e | ⟨i, hi, e⟩ <;> rw [e]
      · rw [pT]; exact .inr rfl
      · rw [pC]; exact .inl (.inl rfl)
      · rw [pK]; exact .inl (.inr (.inr ⟨i, hi, rfl⟩))
    · rcases sb with e | e | e | ⟨i, hi, e⟩ <;> rw [e]
      · rw [pT]; exact .inr rfl
      · rw [pC]; exact .inl (.inl rfl)
      · rw [pZ]; exact .inl (.inr (.inl rfl))
      · rw [pK]; exact .inl (.inr (.inr ⟨i, hi, rfl⟩))
    · exact absurd hm sm
  let M0 : UInt64 → Ext := fun A => eltAt s.mem.byte A
  have I0 : CInv R As Ws s Kn0 M0 (run [mov r6 r1, mov r7 r2, mov r8 r3] s) := by
    refine ⟨fun q hq => by rw [hR], fun A hA hkA => ?_, by rw [m1], by rw [m1], fun z _ => by rw [m1]⟩
    rw [m1]
    refine ⟨?_, rfl⟩
    rcases hkA with rfl | rfl | ⟨i, hi, rfl⟩
    · exact hc
    · exact hz
    · exact hk i hi
  obtain ⟨Kn', hK, -, I⟩ := calls_fold F R As Ws s (roundOps d) Kn0 M0 lay' kn I0 h2
  have final := round_fold d hd R (s.reg 1) (s.reg 3) (tAt s) (kAt s) M0 pC pZ pT pK hZC hTC hTZ hkC hkT
  obtain ⟨cu, eu⟩ := I.elts (s.reg 1) mC (hK _ (.inl rfl))
  refine ⟨cu, eu.trans final, fun z h1 h2 => ?_, I.rd, I.wr, (I.regs 10 (by decide)).trans R10⟩
  exact I.out z (fun A hA => by
    simp only [Ws, List.mem_cons, List.mem_nil_iff, or_false] at hA
    rcases hA with rfl | rfl
    · exact h1
    · exact h2)

/-! ## The round's polynomial -/

section Horner
variable {R : Type} [LawfulCommRing R]

theorem evalCoeffs_snoc (c : Nat → R) (z x : R) :
    ∀ l : List Nat, UniPoly.evalCoeffs (l.map c ++ [x]) z = l.foldr (fun i acc => CommRingOps.add (c i) (CommRingOps.mul z acc)) x
  | [] => by
    show CommRingOps.add x (CommRingOps.mul z (UniPoly.evalCoeffs [] z)) = x
    show CommRingOps.add x (CommRingOps.mul z CommRingOps.zero) = x
    field_alg
  | i :: l => by
    show CommRingOps.add (c i) (CommRingOps.mul z (UniPoly.evalCoeffs (l.map c ++ [x]) z)) = _
    rw [evalCoeffs_snoc c z x l]; rfl

theorem foldr_horner (c : Nat → R) (z a : R) :
    ∀ l : List Nat, l.foldr (fun i acc => CommRingOps.mul (CommRingOps.add acc (c i)) z) (CommRingOps.mul z a) =
      CommRingOps.mul z (l.foldr (fun i acc => CommRingOps.add (c i) (CommRingOps.mul z acc)) a)
  | [] => rfl
  | i :: l => by
    simp only [List.foldr_cons]
    rw [foldr_horner c z a l]
    field_alg

theorem evalCoeffs_one : ∀ l : List R, UniPoly.evalCoeffs l CommRingOps.one = l.foldr CommRingOps.add CommRingOps.zero
  | [] => rfl
  | c :: l => by
    show CommRingOps.add c (CommRingOps.mul CommRingOps.one (UniPoly.evalCoeffs l CommRingOps.one)) = CommRingOps.add c (l.foldr CommRingOps.add CommRingOps.zero)
    rw [evalCoeffs_one l, LawfulCommRing.one_mul]

theorem foldl_sub_sum (f : Nat → R) :
    ∀ (L : List Nat) (a : R), CommRingOps.add (L.foldl (fun acc i => CommRingOps.sub acc (f i)) a) ((L.map f).foldr CommRingOps.add CommRingOps.zero) = a
  | [], a => by show CommRingOps.add a CommRingOps.zero = a; field_alg
  | i :: L, a => by
    simp only [List.foldl_cons, List.map_cons, List.foldr_cons]
    have ih := foldl_sub_sum f L (CommRingOps.sub a (f i))
    generalize L.foldl (fun acc i => CommRingOps.sub acc (f i)) (CommRingOps.sub a (f i)) = X at ih ⊢
    generalize (L.map f).foldr CommRingOps.add CommRingOps.zero = S at ih ⊢
    have e : X = CommRingOps.sub (CommRingOps.sub a (f i)) S := by rw [← ih]; field_alg
    rw [e]; field_alg

end Horner

/-- **The round's polynomial.** The claim `roundF d` leaves is the value at `z` of the polynomial with coefficients `c0`,
`c1`, `c2`, …, `cd` (the sent `cs 0, cs 1, …, cs (d - 1)` with `c1` put second); its values at `0` and `1` add up to the claim it
started from; it has `d + 1` coefficients. These are what `Dsig.Piop.scRun` checks of a round, with the degree `d`. -/
theorem roundVal_eval (claim : Ext) (cs : Nat → Ext) (z : Ext) (d : Nat) (hd : 2 ≤ d) :
    let c1 := (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs (i + 1)))
      (CommRingOps.sub (CommRingOps.sub claim (cs 0)) (cs 0))
    let p : UniPoly Ext := ⟨cs 0 :: c1 :: (List.range (d - 1)).map fun i => cs (i + 1)⟩
    roundVal claim cs z d = p.eval z ∧ CommRingOps.add (p.eval CommRingOps.zero) (p.eval CommRingOps.one) = claim ∧
      p.coeffs.length = d + 1 := by
  intro c1 p
  have hr : List.range (d - 1) = List.range (d - 2) ++ [d - 2] := by
    rw [show d - 1 = (d - 2) + 1 by omega, List.range_succ]
  refine ⟨?_, ?_, by simp [p]; omega⟩
  · -- the value at `z`
    have hcl : (List.range (d - 2)).reverse.foldl (fun acc i => CommRingOps.mul (CommRingOps.add acc (cs (i + 1))) z)
        (CommRingOps.mul (cs (d - 1)) z) =
        CommRingOps.mul z (UniPoly.evalCoeffs ((List.range (d - 1)).map fun i => cs (i + 1)) z) := by
      rw [List.foldl_reverse, LawfulCommRing.mul_comm (cs (d - 1)) z, foldr_horner (fun i => cs (i + 1)) z (cs (d - 1)),
        hr, List.map_append, List.map_cons, List.map_nil, show d - 2 + 1 = d - 1 by omega,
        evalCoeffs_snoc (fun i => cs (i + 1)) z (cs (d - 1))]
    show CommRingOps.add (CommRingOps.mul (CommRingOps.add _ c1) z) (cs 0) = UniPoly.evalCoeffs (cs 0 :: c1 :: _) z
    rw [hcl]
    show _ = CommRingOps.add (cs 0) (CommRingOps.mul z (CommRingOps.add c1 (CommRingOps.mul z _)))
    generalize UniPoly.evalCoeffs ((List.range (d - 1)).map fun i => cs (i + 1)) z = H
    generalize c1 = t
    field_alg
  · -- the sum over `0` and `1`
    have hs := foldl_sub_sum (fun i => cs (i + 1)) (List.range (d - 1)) (CommRingOps.sub (CommRingOps.sub claim (cs 0)) (cs 0))
    show CommRingOps.add (UniPoly.evalCoeffs (cs 0 :: c1 :: _) CommRingOps.zero)
      (UniPoly.evalCoeffs (cs 0 :: c1 :: _) CommRingOps.one) = claim
    simp only [UniPoly.evalCoeffs, evalCoeffs_one]
    generalize ((List.range (d - 1)).map fun i => cs (i + 1)).foldr CommRingOps.add CommRingOps.zero = S at hs ⊢
    generalize UniPoly.evalCoeffs ((List.range (d - 1)).map fun i => cs (i + 1)) CommRingOps.zero = X
    have e : c1 = CommRingOps.sub (CommRingOps.sub (CommRingOps.sub claim (cs 0)) (cs 0)) S := by
      show (List.range (d - 1)).foldl _ _ = _
      generalize CommRingOps.sub (CommRingOps.sub claim (cs 0)) (cs 0) = A at hs ⊢
      generalize (List.range (d - 1)).foldl (fun acc i => CommRingOps.sub acc (cs (i + 1))) A = F at hs ⊢
      rw [← hs]; field_alg
    rw [e]
    field_alg

#assert_std_axioms roundF_spec roundVal_eval

end SolanaLift.LastProof
