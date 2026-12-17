-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.P3GatePrivacy
import Dreggference.Evm.P3RankLifts

/-!
S03 at one fixed public tape. Translate the *prover's own* 71 gate masks and
free table bits between two witnesses. No auxiliary simulator table is needed.
The statement is pointwise, so an observer can include deterministic release
and replay predicates on the algebraic view. The theorem needs the three
column checks for this tape. It assumes neither that the screen passes on
all tapes nor that one seed samples independent uniform table bits.
-/
namespace Dreggference.Evm.P3WitnessSwap
set_option autoImplicit false
open P3Privacy P3GateField P3GatePrivacy Dsig.Piop.CommRingOps

abbrev Mask := Fields (192*3) (192*68)
abbrev Randomness (b : Nat) := Mask × BitVec b
variable {b v h q : Nat} {t : F}

structure Source (v : Nat) where
  endpoints : Vec 3
  messages : Vec 3 → Vec 68
  offset : Mask → BitVec v

variable (h₀ : t ≠ zero) (h₁ : t ≠ one)
    (d : Maps b v h q) (a a' : Source v)

def target (a : Source v) := gate h₀ h₁ a.endpoints a.messages

def view (r : Randomness b) : View (192*3) (192*68) h q :=
  let z := a.offset r.1 ^^^ d.embed r.2
  ((target h₀ h₁ a).send r.1, d.H z, d.W z)

def exchange (r : Randomness b) : Randomness b :=
  let g := (target h₀ h₁ a').undo ((target h₀ h₁ a).send r.1)
  let diff := a.offset r.1 ^^^ a'.offset g
  (g, r.2 ^^^ d.liftBoth diff (d.W diff))

theorem inverse (r : Randomness b) :
    exchange h₀ h₁ d a' a (exchange h₀ h₁ d a a' r) = r := by
  unfold exchange
  simp only [Gate.send_undo, Gate.undo_send]
  rw [BitVec.xor_comm (a'.offset _), BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

private theorem translate {n : Nat} (x y z : BitVec n) :
    y ^^^ (z ^^^ (x ^^^ y)) = x ^^^ z := by
  rw [← BitVec.xor_assoc z, BitVec.xor_comm y, BitVec.xor_assoc, BitVec.xor_self,
    BitVec.xor_zero, BitVec.xor_comm]

theorem equal (r : Randomness b) :
    view h₀ h₁ d a' (exchange h₀ h₁ d a a' r) = view h₀ h₁ d a r := by
  simp only [view, exchange, Gate.send_undo, d.embXor, d.hXor, d.wXor, d.hitH, d.hitW,
    translate]

/-- Any two S03 witnesses with this tape share the same algebraic view
distribution. A checked column certificate supplies the concrete inverse.
This is a bijection on masks, not a claim about the seed expander. -/
theorem swap {k : Nat} (r : RankColumns b v q k)
    (embed : BitVec b → BitVec v) (H : BitVec v → BitVec h) (W : BitVec v → BitVec q)
    (linE : ∀ x y, embed (x ^^^ y) = embed x ^^^ embed y)
    (linH : ∀ x y, H (x ^^^ y) = H x ^^^ H y)
    (linW : ∀ x y, W (x ^^^ y) = W x ^^^ W y)
    (ok : r.check embed H W = true) :
    let D := r.toMaps embed H W linE linH linW ok
    ∃ f g : Randomness b → Randomness b,
      (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y) ∧
      ∀ x, view h₀ h₁ D a' (f x) = view h₀ h₁ D a x := by
  intro D
  exact ⟨exchange h₀ h₁ D a a', exchange h₀ h₁ D a' a,
    inverse h₀ h₁ D a a', inverse h₀ h₁ D a' a, equal h₀ h₁ D a a'⟩

end Dreggference.Evm.P3WitnessSwap
#print axioms Dreggference.Evm.P3WitnessSwap.swap
