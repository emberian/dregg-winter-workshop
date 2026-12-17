import PanZk.Bushel.Cap
import PanZk.Authmesh.Decision

/-!
# The capability Join decides Authmesh's attenuation

`PanZk.Authmesh.Decision.attenuates64` is the word decision every Authmesh
verifier makes when one grant is derived from another: it is compiled from
Lean and linked into `dregg-authmesh`. `within_attenuates64`: the grant
clause of the capability class's Join (`Cap.Grant.within`, which the Join
program evaluates on the words of a parent's state and a child's) is that
decision on the same words, for every two grants. So a child capability a
Join vouches for is one an Authmesh verifier would accept as an attenuation
of its parent, and conversely.
-/

namespace PanZk.Bushel.Cap

open PanZk.Bushel.Kit
open PanZk.Authmesh.Decision

set_option autoImplicit false

/-- A word as the `UInt64` the compiled decisions take. -/
abbrev u (w : W) : UInt64 := UInt64.ofBitVec w

private theorem u_beq (a b : W) : (u a == u b) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨fun h => UInt64.ofBitVec.inj h, fun h => h ▸ rfl⟩

private theorem u_le (a b : W) : decide (u a ≤ u b) = leW a b := by
  simp only [u, leW, UInt64.le_iff_toNat_le, UInt64.toNat_ofBitVec, ← Nat.not_lt, decide_not]

private theorem u_and (a b : W) : u a &&& u b = u (a &&& b) := rfl
private theorem u_add (a b : W) : u a + u b = u (a + b) := rfl
private theorem u_sub (a b : W) : u a - u b = u (a - b) := rfl
private theorem u_zero : (0 : UInt64) = u 0 := rfl
private theorem u_one : (1 : UInt64) = u 1 := rfl
private theorem u_two : (2 : UInt64) = u 2 := rfl
private theorem u_max : (18446744073709551615 : UInt64) = u maxW := rfl

/-- **The Join's grant clause is `attenuates64`**, for every two grants. -/
theorem within_attenuates64 (g p : Grant) :
    g.within p =
      attenuates64 (u g.root) (u g.scopeTag) (u g.scopeB) (u g.scope.a) (u g.scope.b) (u g.scope.c)
        (u g.scope.d) (u g.scope.e) (u g.scope.f) (u g.scope.g) (u g.mask) (u g.offset) (u g.cap)
        (u g.expiry) (u p.root) (u p.scopeTag) (u p.scopeB) (u p.scope.a) (u p.scope.b)
        (u p.scope.c) (u p.scope.d) (u p.scope.e) (u p.scope.f) (u p.scope.g) (u p.mask)
        (u p.offset) (u p.cap) (u p.expiry) := by
  simp only [Grant.within, narrows, attenuates64, narrows64, nameEq64, sliceFits64, Name.is,
    u_zero, u_one, u_two, u_max, u_and, u_add, u_sub, u_beq, u_le]
  simp only [u, leW, UInt64.le_iff_toNat_le, UInt64.toNat_ofBitVec, ← Nat.not_lt, decide_not]

#assert_std_axioms within_attenuates64

end PanZk.Bushel.Cap
