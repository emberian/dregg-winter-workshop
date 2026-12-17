import Coordination.Advance
import Coordination.Journal

/-!
Glue the row checker to a claimant's executable transition. We compare a
wallet's input openings to a witness extracted for the very same public
statement. If they do not agree, exhibit two distinct bodies satisfying
one of the same input seals. This is a conditional reduction. The caller
must authenticate the public header and digest limbs against the enrolled
terms, signed roster and posted receipt. There is no Rust or filesystem
oracle in the proof.
-/
namespace Coordination.Settlement
open Coordination.Circuit Coordination.Application Coordination.Journal
open Dsig.DarkCoord Dsig.Piop

set_option autoImplicit false

def body (i : Owner) (w : Witness) :=
  (inputBody i).map fun word => (evalR1csLin word w).val

def Equivocation (pins : Pins) :=
  ∃ (i : Owner) (x y : Witness), evalR1csSeal (tag pins i false) x = true ∧
    evalR1csSeal (tag pins i false) y = true ∧ body i x ≠ body i y

theorem agree {x y : Witness} (h : ∀ i, body i x = body i y) : sameAdmissions x y := by
  intro k hk
  let i : Owner := ⟨k/512, by omega⟩
  have inBody : R1csLin.wire k ∈ inputBody i := by
    refine List.mem_map.mpr ⟨k % 512, List.mem_range.mpr (by omega), ?_⟩
    have eq : i.val * 512 + k % 512 = k := by dsimp [i]; omega
    rw [eq]
  have byWire (xs : List R1csLin) (mem : R1csLin.wire k ∈ xs)
      (eq : xs.map (fun w => (evalR1csLin w x).val) =
            xs.map (fun w => (evalR1csLin w y).val)) : x k = y k := by
    have agreement := List.map_inj_left.mp eq _ mem
    simp only [evalR1csLin_wire] at agreement
    exact Fp61.ext agreement
  simp only [wireBit, byWire (inputBody i) inBody (h i)]

/-- The input openings in the model come from the enrolled wallets.
    No individual claimant is required to know another claimant's opening. -/
structure Checked (o : Order) (r : Masked) (pins : Pins) (proof : Witness) : Prop where
  opened : ∀ i, evalR1csSeal (tag pins i false) o.w = true
  accepted : evalR1csTape (Circuit.compile o.terms.legs r pins) proof = true

theorem binding {o : Order} {r : Masked} {pins : Pins} {w : Witness}
    (ok : Checked o r pins w) :
    Equivocation pins ∨ sameAdmissions w o.w := by
  by_cases h : ∀ i, body i w = body i o.w
  · exact Or.inr (agree h)
  obtain ⟨i, diff⟩ := Classical.not_forall.mp h
  exact .inl ⟨i,w,o.w,seals _ _ _ _ o.terms.shape.2 ok.accepted i false,ok.opened i,diff⟩

/-- Every uncollected holder can realize the wallet-decoded value, net of
    other holders' intervening activity. In the same result we get an
    advance bound for any publicly priced schedule and both assets. -/
theorem deliver {o : Order} {r : Masked} {pins : Pins} {w : Witness}
    (ok : Checked o r pins w) {s : State} {paid : Paid}
    (posted : Posted s o paid) (i : Owner) (fresh : paid i = false)
    (f : Accounts) (extra : Asset → Nat)
    (priced : ∀ a, Advance.quote o.terms.legs f a (extra a)) :
    Equivocation pins ∨
      (∀ a, Advance.funded o.terms.legs f (recover r o.w) a (extra a)) ∧
      (∃ u, Step o.terms.domain s u ∧ u.now = max s.now o.terms.maturity ∧
        (∀ a, u.free i a = s.free i a + recover r o.w i a) ∧
        (∀ j, j ≠ i → u.free j = s.free j) ∧
        Posted u o (mark paid i)) := by
  rcases binding ok with collision | same
  · exact .inl collision
  have realized : recover r o.w = payment o :=
    funext fun j => funext (fromAdmissions _ _ _ _ _ o.terms.shape.2 ok.accepted same j)
  obtain ⟨u, step, clock, free, after⟩ := exercise o.terms.domain posted i fresh
  right
  rw [realized]
  refine ⟨fun a => ((Advance.exact ..).mp (priced a)).2 o.w, u, step, clock, ?_, ?_, after⟩
  · intro a
    simp [free,plus,award]
  · intro j ne
    funext a
    simp [free,plus,award,ne]

end Coordination.Settlement
