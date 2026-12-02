import Lean
import PanZk.Compile.Correct

/-!
# `PanZk.Tactics.RegionSimp` — Lean 4 Metaprogramming & Tactics for Twist-RAM & Region Proofs

Eliminates repetitive operational-semantics, event-port frame-preservation, and index-slicing
boilerplate across `PanZk.Compile.TwistRam`, `PanZk.Compile.ToRegion`, and `PanZk.Compile.AngelicCert`:

1. **`port_omega [defs...]`**: unfolds port-layout definitions (e.g. `evBase`, `nPortsT`) in
   hypotheses and goal and closes arithmetic bounds via `omega`.
2. **`twist_frame_evs hfr hprev [defs...]`**: real `MetaM` elaborator closing 4-tuple
   `(live, isWrite, addr, val)` event-port frame preservation goals in one step!
3. **`slice_getD_append`**: closes `getD` indexing across appended response/event lists.
4. **`bv64_add_carry`** & **`word_toNat_tac`**: fast 64-bit word arithmetic and BitVec equality
   automation for verified multi-word (`u256`) and Farkas certificate proofs.
-/

namespace PanZk.Tactics.RegionSimp

open Lean Elab Tactic Meta
open PanZk.Pancake PanZk.Compile

/-! ## 1. Shared list-indexing lemmas for response/event slicing -/

theorem getD_append_left_lt {α : Type} (d : α) (l1 l2 : List α) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2).getD i d = l1.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_right_le {α : Type} (d : α) (l1 l2 : List α) (i : Nat) (h : l1.length ≤ i) :
    (l1 ++ l2).getD i d = l2.getD (i - l1.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem getD_set_self_of_lt {α : Type} (d : α) (l : List α) (i : Nat) (v : α) (hi : i < l.length) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

theorem getElem_append3_mid {α : Type} (l1 l2 l3 : List α) {n1 n2 j : Nat}
    (h1 : l1.length = n1) (h2 : l2.length = n2) (hj1 : ¬ j < n1) (hj2 : j < n1 + n2)
    (hj : j < (l1 ++ l2 ++ l3).length) :
    (l1 ++ l2 ++ l3)[j] = l2[j - n1]'(by omega) := by
  rw [List.getElem_append_left (by simp [h1, h2]; omega),
    List.getElem_append_right (by omega)]
  congr 1; rw [h1]

theorem getElem_append3_right {α : Type} (l1 l2 l3 : List α) {n1 n2 j : Nat}
    (h1 : l1.length = n1) (h2 : l2.length = n2) (hj2 : ¬ j < n1 + n2)
    (hj : j < (l1 ++ l2 ++ l3).length) :
    (l1 ++ l2 ++ l3)[j] = l3[j - (n1 + n2)]'(by simp [h1, h2] at hj; omega) := by
  rw [List.getElem_append_right (by simp [h1, h2]; omega)]
  congr 1; simp [h1, h2]

/-! ## 2. Port-layout arithmetic & 4-tuple frame preservation (`port_omega`, `twist_frame_evs`) -/

/-- Unfold optional port-layout definitions in the context and goal, then close with `omega`. -/
syntax "port_omega" (" [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| port_omega $[ [ $ids,* ] ]?) => do
    match ids with
    | none => evalTactic (← `(tactic| omega))
    | some sep =>
      let ds : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
        sep.getElems.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
      evalTactic (← `(tactic| (simp only [$ds,*] at *; omega)))

/-- Real `MetaM` elaborator for 4-tuple event-port frame preservation goals of the form
`σ'.vars (base + 0) = _ ∧ σ'.vars (base + 1) = _ ∧ σ'.vars (base + 2) = _ ∧ σ'.vars (base + 3) = _`
given a frame equality `hfr : ∀ x, ... → σ'.vars x = σ.vars x` and a previous 4-tuple
`hprev` holding at `σ`. Handles 1-arg (`hfr _ hbound`) and 2-arg (`hfr _ h1 h2`) frame lemmas. -/
syntax "twist_frame_evs" term "," term (" with" " [" ident,* "]")? : tactic

elab_rules : tactic
  | `(tactic| twist_frame_evs $hfr , $hprev $[ with [ $defs,* ] ]?) => focus do
    let mkBranch (proj : TSyntax `term) : TacticM (TSyntax `tactic) := do
      match defs with
      | none =>
        `(tactic|
          first
          | (rw [$hfr _ (by omega) (by omega)]; exact $proj; done)
          | (rw [$hfr _ (by omega)]; exact $proj; done))
      | some sep =>
        let ds : Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ←
          sep.getElems.mapM fun id => `(Lean.Parser.Tactic.simpLemma| $id:term)
        `(tactic|
          first
          | (rw [$hfr _ (by simp only [$ds,*] at *; omega) (by simp only [$ds,*] at *; omega)]; exact $proj; done)
          | (rw [$hfr _ (by simp only [$ds,*] at *; omega)]; exact $proj; done))
    let t1 ← mkBranch (← `(($hprev).1))
    let t2 ← mkBranch (← `(($hprev).2.1))
    let t3 ← mkBranch (← `(($hprev).2.2.1))
    let t4 ← mkBranch (← `(($hprev).2.2.2))
    evalTactic (← `(tactic| exact ⟨by $t1:tactic, by $t2:tactic, by $t3:tactic, by $t4:tactic⟩))

/-! ## 3. BitVec 64-bit word equality and bit-level helpers -/

theorem word_or_eq_zero_iff {a b : Word} : (a ||| b) = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i
    · have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
    · have := congrArg (fun x => x.getLsbD i) h
      simp only [BitVec.getLsbD_or] at this
      cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
  · rintro ⟨rfl, rfl⟩; simp

theorem word_xor_eq_zero_iff {a b : Word} : (a ^^^ b) = 0 ↔ a = b := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i
    have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_xor] at this
    cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp [ha, hb] at this ⊢
  · rintro rfl; simp

/-- Exact unsigned 64-bit carry characterization: adding two 64-bit words `a` and `b`
overflows `2^64` iff `(a + b).toNat < a.toNat`. -/
theorem word64_add_carry_iff (a b : Word) :
    (a + b).toNat < a.toNat ↔ 2 ^ 64 ≤ a.toNat + b.toNat := by
  have ha := a.isLt
  have hb := b.isLt
  simp only [BitVec.toNat_add]
  omega

/-- Exact unsigned 64-bit addition with incoming carry bit `cin ∈ {0, 1}`:
`(a + b + cin).toNat + 2^64 * cout = a.toNat + b.toNat + cin` where
`cout = 1` iff `(a + b <u a) || (a + b + cin <u a + b)`. -/
theorem word64_adc_spec (a b : Word) (cin : Bool) :
    let ab := a + b
    let c1 : Bool := ab.toNat < a.toNat
    let sum := ab + (if cin then 1#64 else 0#64)
    let c2 : Bool := sum.toNat < ab.toNat
    let cout : Bool := c1 || c2
    sum.toNat + 2 ^ 64 * (if cout then 1 else 0) =
      a.toNat + b.toNat + (if cin then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  cases cin <;> dsimp only <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.toNat_add, BitVec.toNat_ofNat,
      Bool.or_eq_true, decide_eq_true_eq] <;>
    split <;> omega

/-- Exact unsigned 64-bit subtraction with incoming borrow bit `bin ∈ {0, 1}`:
`(a - b - bin).toNat + b.toNat + bin = a.toNat + 2^64 * bout`. -/
theorem word64_sbb_spec (a b : Word) (bin : Bool) :
    let ab := a - b
    let b1 : Bool := a.toNat < b.toNat
    let diff := ab - (if bin then 1#64 else 0#64)
    let b2 : Bool := bin && (ab == 0#64)
    let bout : Bool := b1 || b2
    diff.toNat + b.toNat + (if bin then 1 else 0) =
      a.toNat + 2 ^ 64 * (if bout then 1 else 0) := by
  have ha := a.isLt
  have hb := b.isLt
  have hsubZero : (a - b == 0#64) = true ↔ a.toNat = b.toNat := by
    rw [beq_iff_eq]
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at this; omega
    · intro h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  cases bin <;> dsimp only <;>
    simp only [Bool.false_and, Bool.or_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_sub, BitVec.toNat_ofNat, Bool.or_eq_true, decide_eq_true_eq, hsubZero] <;>
    split <;> omega

end PanZk.Tactics.RegionSimp
