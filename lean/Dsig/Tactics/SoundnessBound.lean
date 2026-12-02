import Lean
import Dsig.ConcreteSecurity.Frac
import Dsig.ConcreteSecurity.Whir

/-!
# `Dsig.Tactics.SoundnessBound` — Compositional RBR, Schwartz–Zippel & QROM Union-Bound Tactics

Provides kernel-checked `Frac` algebra lemmas and Lean 4 `MetaM` tactics for mechanically
discharging concrete soundness inequalities over deployed parameter structs:

* `rbr_bound`: verifies `a ≤ b`, `Frac.sumList [...] ≤ target`, `∀ t ∈ terms, t ≤ budget`,
  or symbolic `Frac` sums `e₁ + ⋯ + eₖ ≤ target` by synthesizing concrete upper bounds from
  local hypotheses (`eᵢ ≤ bᵢ`) and closing the exact cross-multiplied `Nat` inequality in the
  kernel (`decide +kernel`, zero `native_decide`).
* `qrom_bound`: verifies `[CDHZ25]` QROM and classical ROM envelope inequalities
  (`qromEnvelope logT k eps ≤ Frac.twoNeg target`, `romEnvelope logT eps ≤ Frac.twoNeg target`),
  automatically chaining monotonicity (`qromEnvelope_mono`) over local RBR hypotheses.
* `sz_frac_le`: bridges finite counting Schwartz–Zippel bounds `bad * den ≤ num * total`
  directly into `Frac.ofDiv bad total ≤ ⟨num, den, _⟩` for compositional union bounds.
-/

namespace Dsig.Tactics.SoundnessBound

open Dsig.ConcreteSecurity Dsig.ConcreteSecurity.Whir

set_option autoImplicit false

/-! ## 1. Compositional `Frac` union-bound & monotonicity lemmas -/

/-- Exact sum of a list of nonnegative fractions. -/
def Frac.sumList : List Frac → Frac
  | [] => 0
  | a :: rest => a + Frac.sumList rest

theorem Frac.le_add_left (a b : Frac) : a ≤ a + b := by
  rw [Frac.le_def]
  show a.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * a.den
  have h : a.num * (a.den * b.den) = a.num * b.den * a.den := by ac_rfl
  rw [h, Nat.add_mul]
  exact Nat.le_add_right _ _

theorem Frac.le_add_right (a b : Frac) : b ≤ a + b := by
  rw [Frac.le_def]
  show b.num * (a.den * b.den) ≤ (a.num * b.den + b.num * a.den) * b.den
  have h : b.num * (a.den * b.den) = b.num * a.den * b.den := by ac_rfl
  rw [h, Nat.add_mul]
  exact Nat.le_add_left _ _

theorem Frac.mul_le_mul {a b c d : Frac} (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d := by
  rw [Frac.le_def] at hab hcd ⊢
  show a.num * c.num * (b.den * d.den) ≤ b.num * d.num * (a.den * c.den)
  calc a.num * c.num * (b.den * d.den)
      = (a.num * b.den) * (c.num * d.den) := by ac_rfl
    _ ≤ (b.num * a.den) * (d.num * c.den) := Nat.mul_le_mul hab hcd
    _ = b.num * d.num * (a.den * c.den) := by ac_rfl

theorem Frac.pow_le_pow {a b : Frac} (hab : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k
  | 0 => Frac.le_refl _
  | k + 1 => by
    rw [Frac.le_def] at hab ⊢
    show a.num ^ (k + 1) * b.den ^ (k + 1) ≤ b.num ^ (k + 1) * a.den ^ (k + 1)
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
    have ih := Frac.pow_le_pow hab k
    rw [Frac.le_def] at ih
    calc a.num ^ k * a.num * (b.den ^ k * b.den)
        = (a.num ^ k * b.den ^ k) * (a.num * b.den) := by ac_rfl
      _ ≤ (b.num ^ k * a.den ^ k) * (b.num * a.den) := Nat.mul_le_mul ih hab
      _ = b.num ^ k * b.num * (a.den ^ k * a.den) := by ac_rfl

theorem Frac.max_le_iff {a b c : Frac} : Frac.max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  unfold Frac.max
  split
  · rename_i h
    exact ⟨fun hb => ⟨Frac.le_trans h hb, hb⟩, fun ⟨_, hb⟩ => hb⟩
  · rename_i h
    have hba : b ≤ a := by rw [Frac.le_def] at h ⊢; omega
    exact ⟨fun ha => ⟨ha, Frac.le_trans hba ha⟩, fun ⟨ha, _⟩ => ha⟩

theorem Frac.sumList_cons (a : Frac) (rest : List Frac) :
    Frac.sumList (a :: rest) = a + Frac.sumList rest := rfl

theorem Frac.sumList_le_of_pointwise : ∀ {xs ys : List Frac},
    xs.length = ys.length →
    (∀ i (hx : i < xs.length) (hy : i < ys.length), xs[i] ≤ ys[i]) →
    Frac.sumList xs ≤ Frac.sumList ys
  | [], [], _, _ => Frac.le_refl 0
  | _ :: _, _ :: _, hlen, h =>
    Frac.add_le_add (h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      (Frac.sumList_le_of_pointwise (Nat.succ.inj hlen) fun i hx hy =>
        h (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy))

theorem Frac.sumList_le_mul_bound (b : Frac) : ∀ (xs : List Frac),
    (∀ x ∈ xs, x ≤ b) → Frac.sumList xs ≤ (xs.length : Frac) * b
  | [], _ => by
    rw [Frac.le_def]
    show (0 : Nat) * (1 * b.den) ≤ 0 * b.num * 1
    simp
  | x :: xs, h => by
    have hx : x ≤ b := h x List.mem_cons_self
    have hxs : Frac.sumList xs ≤ (xs.length : Frac) * b :=
      Frac.sumList_le_mul_bound b xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hsum : x + Frac.sumList xs ≤ b + (xs.length : Frac) * b := Frac.add_le_add hx hxs
    refine Frac.le_trans hsum ?_
    rw [Frac.le_def]
    show (b.num * (1 * b.den) + xs.length * b.num * b.den) * (1 * b.den) ≤
      (xs.length + 1) * b.num * (b.den * (1 * b.den))
    have e1 : (b.num * (1 * b.den) + xs.length * b.num * b.den) * (1 * b.den) =
        (xs.length + 1) * b.num * (b.den * (1 * b.den)) := by
      simp only [Nat.one_mul, Nat.add_mul]
      rw [Nat.add_comm (b.num * b.den * b.den)]
      have h1 : xs.length * b.num * b.den * b.den = xs.length * b.num * (b.den * b.den) := by ac_rfl
      have h2 : b.num * b.den * b.den = b.num * (b.den * b.den) := by ac_rfl
      rw [h1, h2]
    rw [e1]
    exact Nat.le_refl _

/-- **Schwartz–Zippel counting-to-`Frac` bridge.** Converts a cross-multiplied finite-domain
    counting inequality `bad * den ≤ num * total` directly into a `Frac` bound. -/
theorem sz_frac_le {bad total num den : Nat} (ht : 0 < total) (hd : 0 < den)
    (h : bad * den ≤ num * total) :
    Frac.ofDiv bad total ≤ ⟨num, den, hd⟩ := by
  unfold Frac.ofDiv
  rw [dite_eq_left ht, Frac.le_def]
  exact h

/-- Converts a decidable `List.all` check on RBR terms into the universal `∀ t ∈ ts, t ≤ b`. -/
theorem all_terms_le_of_decide {ts : List Frac} {b : Frac}
    (h : ts.all (fun t => decide (t ≤ b)) = true) : ∀ t ∈ ts, t ≤ b := by
  intro t ht
  exact of_decide_eq_true (List.all_eq_true.mp h t ht)

/-- Monotonicity of WHIR's `[CDHZ25]` QROM envelope in both challenge-round count `k` and RBR error `eps`. -/
theorem qromEnvelope_mono {logT k₁ k₂ : Nat} {e₁ e₂ : Frac} (hk : k₁ ≤ k₂) (he : e₁ ≤ e₂) :
    Whir.qromEnvelope logT k₁ e₁ ≤ Whir.qromEnvelope logT k₂ e₂ := by
  unfold Whir.qromEnvelope
  apply Frac.mul_le_mul (Frac.le_refl _)
  apply Frac.add_le_add _ (Frac.le_refl _)
  apply Frac.mul_le_mul _ he
  rw [Frac.le_def]
  show 320 * ((2 ^ logT + k₁ + 1) * (2 ^ logT + k₁)) * 1 ≤
    320 * ((2 ^ logT + k₂ + 1) * (2 ^ logT + k₂)) * 1
  refine Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left 320 (Nat.mul_le_mul ?_ ?_))
  · exact Nat.add_le_add_right (Nat.add_le_add_left hk _) 1
  · exact Nat.add_le_add_left hk _

/-- Monotonicity of WHIR's classical ROM envelope in RBR error `eps`. -/
theorem romEnvelope_mono {logT : Nat} {e₁ e₂ : Frac} (he : e₁ ≤ e₂) :
    Whir.romEnvelope logT e₁ ≤ Whir.romEnvelope logT e₂ := by
  unfold Whir.romEnvelope
  exact Frac.add_le_add (Frac.mul_le_mul (Frac.le_refl _) he) (Frac.le_refl _)

/-- Monotonicity of `Frac.twoNeg`: larger bit security means smaller error fraction. -/
theorem twoNeg_le_twoNeg {k₁ k₂ : Nat} (h : k₂ ≤ k₁) : Frac.twoNeg k₁ ≤ Frac.twoNeg k₂ := by
  rw [Frac.le_def]
  show 1 * 2 ^ k₂ ≤ 1 * 2 ^ k₁
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) h

/-! ## 2. `MetaM` Compositional `rbr_bound` & `qrom_bound` Tactics -/

section Meta

open Lean Meta Elab Tactic

private def mkFracLe (a b : Expr) : MetaM Expr :=
  mkAppM ``LE.le #[a, b]

/-- Inspect local context for an upper bound `h : e ≤ upper` in `Frac` (reducible transparency
    only, so big concrete numerals are never unfolded during `isDefEq`). -/
private def findLocalFracUpper (e : Expr) : MetaM (Option (Expr × Expr)) :=
  withTransparency .reducible do
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      let fn := ty.getAppFn
      let args := ty.getAppArgs
      if fn.isConstOf ``LE.le && args.size == 4 then
        if ← isDefEq args[0]! (mkConst ``Frac) then
          if ← isDefEq args[2]! e then
            return some (args[3]!, ldecl.toExpr)
    return none

/-- Recursively synthesize a concrete upper bound `(upper, proof : e ≤ upper)` for a `Frac`
    expression `e` combining local hypotheses via `Frac.add_le_add` and `Frac.mul_le_mul`. -/
private partial def synthFracUpper (e : Expr) : MetaM (Expr × Expr) := do
  let e := e.consumeMData
  if let some res ← findLocalFracUpper e then
    return res
  let fn := e.getAppFn
  let args := e.getAppArgs
  if fn.isConstOf ``HAdd.hAdd && args.size == 6 then
    if ← withTransparency .reducible (isDefEq args[0]! (mkConst ``Frac)) then
      let (u1, p1) ← synthFracUpper args[4]!
      let (u2, p2) ← synthFracUpper args[5]!
      let sumU ← mkAppM ``HAdd.hAdd #[u1, u2]
      let prf ← mkAppM ``Frac.add_le_add #[p1, p2]
      return (sumU, prf)
  if fn.isConstOf ``HMul.hMul && args.size == 6 then
    if ← withTransparency .reducible (isDefEq args[0]! (mkConst ``Frac)) then
      let (u1, p1) ← synthFracUpper args[4]!
      let (u2, p2) ← synthFracUpper args[5]!
      let prodU ← mkAppM ``HMul.hMul #[u1, u2]
      let prf ← mkAppM ``Frac.mul_le_mul #[p1, p2]
      return (prodU, prf)
  if fn.isConstOf ``Whir.qromEnvelope && args.size == 3 then
    let (uEps, pEps) ← synthFracUpper args[2]!
    let uEnv := mkApp3 (mkConst ``Whir.qromEnvelope) args[0]! args[1]! uEps
    let kRefl := mkApp (mkConst ``Nat.le_refl) args[1]!
    let prf := mkAppN (mkConst ``qromEnvelope_mono)
      #[args[0]!, args[1]!, args[1]!, args[2]!, uEps, kRefl, pEps]
    return (uEnv, prf)
  if fn.isConstOf ``Whir.romEnvelope && args.size == 2 then
    let (uEps, pEps) ← synthFracUpper args[1]!
    let uEnv := mkApp2 (mkConst ``Whir.romEnvelope) args[0]! uEps
    let prf := mkAppN (mkConst ``romEnvelope_mono) #[args[0]!, args[1]!, uEps, pEps]
    return (uEnv, prf)
  return (e, mkApp (mkConst ``Frac.le_refl) e)

/-- Discharge a closed decidable proposition using kernel reduction (`decide +kernel`, zero
    `native_decide`). -/
private def closeByKernelDecide : TacticM Unit := do
  evalTactic (← `(tactic| (try dsimp only); decide +kernel))

/-- `rbr_bound`: mechanically verifies RBR / Schwartz–Zippel / `Frac` union bounds directly from
    deployed parameter structs and local component bounds.
    Handles:
    * closed `Frac` inequalities (`a ≤ b`, `a < b`, `¬ a ≤ b`, `Frac.sumList [...] ≤ target`);
    * symbolic sums/products `e₁ + ⋯ + eₖ ≤ target` with local hypotheses `hᵢ : eᵢ ≤ bᵢ`;
    * universal list bounds `∀ t ∈ terms, t ≤ budget`. -/
syntax (name := rbrBoundTac) "rbr_bound" : tactic

elab_rules : tactic
  | `(tactic| rbr_bound) => do
    -- Fast path: direct kernel decision on closed `Frac` / `Bool` / `Nat` bound
    try
      closeByKernelDecide
      return
    catch _ => pure ()
    let g ← getMainGoal
    let target ← g.withContext do instantiateMVars (← g.getType)
    -- Case 1: Universal bound `∀ t ∈ ts, t ≤ b`
    if target.isForall then
      try
        evalTactic (← `(tactic| apply all_terms_le_of_decide; decide +kernel))
        return
      catch _ => pure ()
    -- Case 2: Symbolic `Frac` inequality `lhs ≤ rhs` using local upper bounds
    let fn := target.getAppFn
    let args := target.getAppArgs
    if fn.isConstOf ``LE.le && args.size == 4 then
      let isFrac ← g.withContext do isDefEq args[0]! (mkConst ``Frac)
      if isFrac then
        let lhs := args[2]!
        let rhs := args[3]!
        let (upper, hUpper) ← g.withContext do synthFracUpper lhs
        let remTy ← g.withContext do mkFracLe upper rhs
        let remMVar ← g.withContext do mkFreshExprMVar remTy
        let prf ← g.withContext do mkAppM ``Frac.le_trans #[hUpper, remMVar]
        g.assign prf
        replaceMainGoal [remMVar.mvarId!]
        try
          closeByKernelDecide
          return
        catch _ =>
          throwTacticEx `rbr_bound remMVar.mvarId!
            m!"synthesized upper bound {upper} could not be kernel-decided ≤ {rhs}"
    throwTacticEx `rbr_bound g m!"rbr_bound could not discharge goal: {target}"

/-- `qrom_bound`: mechanically verifies `[CDHZ25]` QROM and classical ROM concrete security
    inequalities (`qromEnvelope logT k eps ≤ Frac.twoNeg 128`, `romEnvelope logT eps ≤ Frac.twoNeg 125`),
    automatically lifting local RBR upper bounds through `qromEnvelope_mono` / `romEnvelope_mono`
    and closing the exact `Nat` cross-multiplication in the kernel (`decide +kernel`). -/
syntax (name := qromBoundTac) "qrom_bound" : tactic

elab_rules : tactic
  | `(tactic| qrom_bound) => do
    evalTactic (← `(tactic| rbr_bound))

end Meta

/-! ## 3. Kernel-checked self-tests -/

section SelfTests

example : Frac.sumList [Frac.twoNeg 266, Frac.twoNeg 266, Frac.twoNeg 266] ≤ Frac.twoNeg 264 := by
  rbr_bound

example (e1 e2 e3 : Frac) (h1 : e1 ≤ Frac.twoNeg 266) (h2 : e2 ≤ Frac.twoNeg 266)
    (h3 : e3 ≤ Frac.twoNeg 266) :
    e1 + e2 + e3 ≤ Frac.twoNeg 264 := by
  rbr_bound

example (eps : Frac) (h : eps ≤ Whir.budget 50) :
    Whir.qromEnvelope Whir.logQueryBudget 48 eps ≤ Frac.twoNeg Whir.targetBits := by
  qrom_bound

example : ∀ t ∈ [Frac.twoNeg 265, Frac.twoNeg 270, Frac.twoNeg 300], t ≤ Frac.twoNeg 264 := by
  rbr_bound

end SelfTests

end Dsig.Tactics.SoundnessBound
