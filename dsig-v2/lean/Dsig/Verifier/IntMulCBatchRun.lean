import Dsig.Verifier.IntMulCTreeRun

/-! # The compiled batch of tree reductions runs `batchTreeRed`

`Dsig.Verifier.IntMulC.batch` pushes a batch's starting state (the point, every tree's claim,
zeroed leaf blocks) and runs `IntMulC.layers`, its layers from `0` to the batch's depth `D`.
`Dsig.Spine.IntMulSound.batchTreeRed` is the same reduction, layer by layer.

* `id_sim`: a phase that changes nothing runs a step that keeps its claim.
* `layers_sim`: the compiled layers from `l` run `batchTreeRed` from `l` for `D - l` layers, from
  the batch state at `l` to the one at `D` (`encBT`), by `Dsig.Verifier.IntMulCTreeRun.layer_sim`
  and `Sim.comp`.
* `Sim.pre`: pushes that draw nothing and check nothing may precede a phase.
* `batch_sim`: the compiled batch runs `batchTreeRed Tr _ _ 0 D` from a start (`encStart`: the point
  at `pb`, tree `k`'s claim at `yb + k / div`) to the batch state at `D`, given that the statement's
  `nOf`, `treesOf` and `dMax` are `n`, `nt` and `D`, the compiled depths are `Tr.d`, and every tree
  has depth at least one.
-/

namespace Dsig.Verifier.IntMulCBatchRun

open Dsig.Spine.IntMulSound Dsig.Piop CommRingOps LawfulCommRing
open Dsig.Verifier.IntMulCSound Dsig.Verifier.IntMulCRun Dsig.Verifier.IntMulCTreeRun
open Dsig.BinField (npow)
open Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulIntegralDomain F] [DecidableEq F] {env : Env F}

/-- A phase that changes nothing runs a step that keeps its claim. -/
theorem id_sim {A : Type} (inA : A → Bool) (enc : Tok env → A → Prop) :
    Sim env (Red.step 0 (fun a (_ : List F) => some a) inA) enc enc id := by
  refine ⟨fun t h => h, ?_⟩
  intro t a ha _
  refine ⟨by simp [Red.step], ?_⟩
  intro b hb
  simp only [Red.step, Option.some.injEq] at hb
  subst hb
  exact ⟨by simp [Red.step], ha⟩

theorem layers_sim (cap : Nat) (hcap : cap ≤ 2 ^ 40) (Tr : Trees F) (second : Bool) (n nt D tagR tagC : Nat) (hTn : Tr.n = n) (hTT : Tr.T = nt)
    (hd : ∀ k, k < nt → (IntMulC.depthOf (Model env) second (UInt64.ofNat k)).toNat = Tr.d k)
    (hnD : n + D < 2 ^ 12) (hnt : nt < 2 ^ 20)
    (htR : ((if second = true then 12 else 10 : UInt64)).toNat = tagR)
    (htC : ((if second = true then 13 else 11 : UInt64)).toNat = tagC) :
    ∀ k l, l + k = D → Sim env (batchTreeRed Tr tagR tagC l k) (encBT cap Tr.d n nt D l) (encBT cap Tr.d n nt D D)
      (fun t => IntMulC.layers (H := Model env) second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D)
        (UInt64.ofNat l) t) := by
  intro k
  induction k with
  | zero =>
    intro l hl
    subst hl
    have h : (fun t => IntMulC.layers (H := Model env) second (UInt64.ofNat n) (UInt64.ofNat nt)
        (UInt64.ofNat (l + 0)) (UInt64.ofNat l) t) = id := by
      funext t
      rw [IntMulC.layers, dif_neg (by simp)]
      rfl
    rw [h]
    exact id_sim _ _
  | succ k ih =>
    intro l hl
    have h : (fun t => IntMulC.layers (H := Model env) second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D)
        (UInt64.ofNat l) t) = (fun t => IntMulC.layers (H := Model env) second (UInt64.ofNat n) (UInt64.ofNat nt)
          (UInt64.ofNat D) (UInt64.ofNat (l + 1)) t) ∘
        (fun t => IntMulC.layer (H := Model env) t second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D)
          (UInt64.ofNat l)) := by
      funext t
      rw [IntMulC.layers, dif_pos (by rw [UInt64.ofNat_lt_iff_lt (by unfold UInt64.size; omega)
        (by unfold UInt64.size; omega)]; omega)]
      rw [show UInt64.ofNat l + 1 = UInt64.ofNat (l + 1) from (UInt64.ofNat_add l 1).symm]
      rfl
    rw [h]
    exact (layer_sim cap hcap Tr second n nt D l tagR tagC hTn hTT hd hnD (by omega) hnt htR htC).comp (ih (l + 1) (by omega))

/-- **A phase after pushes that draw nothing and check nothing** runs the same reduction from
the claims the pushes encode. -/
theorem Sim.pre {A B : Type} {ρ : Red F A B} {eA eA' : Tok env → A → Prop} {eB : Tok env → B → Prop}
    {f g : Tok env → Tok env} (h : Sim env ρ eA' eB f) (hok : ∀ t, (g t).ok = t.ok)
    (hg : ∀ t a, eA t a → (g t).d = t.d ∧ eA' (g t) a) : Sim env ρ eA eB (f ∘ g) where
  mono t h' := by rw [← hok t]; exact h.mono _ h'
  run t a ha hN := by
    obtain ⟨hd, he⟩ := hg t a ha
    obtain ⟨h1, h2⟩ := h.run (g t) a he (by rw [hd]; exact hN)
    rw [hd, hok] at h1
    rw [hd] at h2
    refine ⟨h1, fun b hb => ?_⟩
    obtain ⟨h3, h4⟩ := h2 b hb
    exact ⟨by show (f (g t)).d = _; rw [h3], h4⟩

/-- The start of a batch: the point at `pb` and tree `k`'s claim at `yb + k / div`, with room for
the batch below `cap`. -/
def encStart (cap n nt D pb yb div : Nat) (t : Tok env) (x : BT F) : Prop :=
  pb + n ≤ t.s.length ∧ (∀ k, k < nt → yb + k / div < t.s.length) ∧
  t.s.length + n + nt + nt * (n + D) + D * growth n nt D < cap ∧
  x.1 = vec t.s pb n ∧ ∀ k, k < nt → x.2.1 k = t.s.getD (yb + k / div) zero

theorem batch_sim (cap : Nat) (hcap : cap ≤ 2 ^ 40) (Tr : Trees F) (second : Bool) (n nt D tagR tagC pb yb div : Nat) (hTn : Tr.n = n)
    (hTT : Tr.T = nt) (hd : ∀ k, k < nt → (IntMulC.depthOf (Model env) second (UInt64.ofNat k)).toNat = Tr.d k)
    (hd1 : ∀ k, k < nt → 1 ≤ Tr.d k)
    (hnD : n + D < 2 ^ 12) (hnt : nt < 2 ^ 20) (hdiv : div < 2 ^ 20)
    (hN : IntMulC.nOf (Model env) = UInt64.ofNat n) (hT : IntMulC.treesOf (Model env) second = UInt64.ofNat nt)
    (hD : IntMulC.dMax (Model env) second = UInt64.ofNat D)
    (htR : ((if second = true then 12 else 10 : UInt64)).toNat = tagR)
    (htC : ((if second = true then 13 else 11 : UInt64)).toNat = tagC) :
    Sim env (batchTreeRed Tr tagR tagC 0 D) (encStart cap n nt D pb yb div) (encBT cap Tr.d n nt D D)
      (fun t => IntMulC.batch (H := Model env) t second (UInt64.ofNat pb) (UInt64.ofNat yb) (UInt64.ofNat div)) := by
  have hL := layers_sim cap hcap Tr second n nt D tagR tagC hTn hTT hd hnD hnt htR htC D 0 (by omega)
  have hfun : (fun t => IntMulC.batch (H := Model env) t second (UInt64.ofNat pb) (UInt64.ofNat yb) (UInt64.ofNat div))
      = (fun t => IntMulC.layers (H := Model env) second (UInt64.ofNat n) (UInt64.ofNat nt) (UInt64.ofNat D)
          (UInt64.ofNat 0) t) ∘ (fun t =>
        IntMulC.pushAll (H := Model env) (IntMulC.pushAll (H := Model env)
          (IntMulC.pushAll (H := Model env) t (UInt64.ofNat n) (fun t' j => IntMulC.Ops.get t' (UInt64.ofNat pb + j)))
          (UInt64.ofNat nt) (fun t' k => IntMulC.Ops.get t' (UInt64.ofNat yb + k / UInt64.ofNat div)))
          (UInt64.ofNat nt * (UInt64.ofNat n + UInt64.ofNat D)) (fun _ _ => IntMulC.zero)) := by
    funext t
    delta IntMulC.batch
    simp only [hN, hT, hD]
    rfl
  rw [hfun]
  refine Sim.pre hL (fun t => by simp only [pushAll_ok]) ?_
  intro t x hx
  obtain ⟨hpb, hyb, hfit, hx1, hx2⟩ := hx
  have hp1 : IntMulC.pushAll (H := Model env) t (UInt64.ofNat n) (fun t' j => IntMulC.Ops.get t' (UInt64.ofNat pb + j))
      = ⟨t.s ++ (List.range n).map (fun j => t.s.getD (pb + j) zero), t.d, t.ok⟩ := by
    refine (pushAll_eq _ _ _ (fun j => t.s.getD (pb + j) zero) ?_).trans (by rw [u_ofNat (by omega)])
    intro j hj; rw [u_ofNat (by omega)] at hj
    simp only [get_def]
    rw [← UInt64.ofNat_add, u_ofNat (by omega), getD_left _ _ _ (by omega)]
  generalize hP : (List.range n).map (fun j => t.s.getD (pb + j) zero) = Pt at hp1
  have hPl : Pt.length = n := by rw [← hP]; simp
  have hp2 : IntMulC.pushAll (H := Model env) (⟨t.s ++ Pt, t.d, t.ok⟩ : St F) (UInt64.ofNat nt)
      (fun t' k => IntMulC.Ops.get t' (UInt64.ofNat yb + k / UInt64.ofNat div))
      = ⟨t.s ++ Pt ++ (List.range nt).map (fun k => t.s.getD (yb + k / div) zero), t.d, t.ok⟩ := by
    refine (pushAll_eq _ _ _ (fun k => t.s.getD (yb + k / div) zero) ?_).trans (by rw [u_ofNat (by omega)])
    intro k hk; rw [u_ofNat (by omega)] at hk
    simp only [get_def]
    have hk' := hyb k hk
    rw [← UInt64.ofNat_div (by omega) (by omega), ← UInt64.ofNat_add, u_ofNat (by omega),
      List.append_assoc, getD_left _ _ _ hk']
  generalize hC : (List.range nt).map (fun k => t.s.getD (yb + k / div) zero) = Cl at hp2
  have hCl : Cl.length = nt := by rw [← hC]; simp
  have hp3 : IntMulC.pushAll (H := Model env) (⟨t.s ++ Pt ++ Cl, t.d, t.ok⟩ : St F)
      (UInt64.ofNat nt * (UInt64.ofNat n + UInt64.ofNat D)) (fun _ _ => IntMulC.zero)
      = ⟨t.s ++ Pt ++ Cl ++ (List.range (nt * (n + D))).map (fun _ => zero), t.d, t.ok⟩ := by
    refine (pushAll_eq _ _ _ (fun _ => zero) (fun _ _ => rfl)).trans ?_
    have hntD : nt * (n + D) < 2 ^ 33 := by
      have := Nat.mul_le_mul (Nat.le_of_lt hnt) (Nat.le_of_lt hnD); omega
    rw [← UInt64.ofNat_add, ← UInt64.ofNat_mul, u_ofNat (by omega)]
  rw [hp1, hp2, hp3]
  refine ⟨rfl, ?_⟩
  have hlen : (t.s ++ Pt ++ Cl ++ (List.range (nt * (n + D))).map (fun _ => (zero : F))).length
      = t.s.length + ((n + 0) + nt + nt * (n + D)) := by simp [hPl, hCl]; omega
  have hsb : (t.s ++ Pt ++ Cl ++ (List.range (nt * (n + D))).map (fun _ => (zero : F))).length
      - ((n + 0) + nt + nt * (n + D)) = t.s.length := by rw [hlen]; omega
  unfold encBT
  rw [hsb]
  refine ⟨by rw [hlen]; omega, by rw [hlen, Nat.sub_zero]; omega, ?_, ?_, ?_⟩
  · rw [hx1, Nat.add_zero, List.append_assoc, List.append_assoc, show t.s.length = t.s.length + 0 from rfl, vec_mid,
      vec_left Pt (Cl ++ _) 0 n (by omega), ← hP, vec_range_map]
    rfl
  · intro k hk _
    rw [hx2 k hk, show t.s.length + n + 0 + k = (t.s ++ Pt).length + k by simp [hPl], List.append_assoc,
      getD_mid, getD_left _ _ _ (by omega), ← hC, getD_range_map _ _ _ hk]
  · intro k hk hle
    have := hd1 k hk; omega
end Dsig.Verifier.IntMulCBatchRun
