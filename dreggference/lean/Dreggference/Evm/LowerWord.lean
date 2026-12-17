-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.SymWord
import PanZk.Zkvm.Word256

/-!
# 256-bit words as four 64-bit limbs

The value relation of the EVM lowering: `Holds w ls x` says the four little-endian limbs `ls`
(linear forms over witness words) hold the word `x` under witness `w`. Literals are constant
limbs (`litLins`), flags are one limb (`flagLins`), and `selectW` picks one of two limb lists by
a flag. Each operation's lowering (`LowerArith`, `LowerBits`) states its result as `Holds` of
Jaune's own word function.
-/

namespace Dreggference.Evm.Sym
open Jaune
open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open PanZk.Zkvm.Word256
set_option autoImplicit false


/-- The four 64-bit limbs of a word, least significant first. -/
def u256Limbs (x : U256) : List (BitVec 64) :=
  [x.2.2.toBitVec, x.2.1.toBitVec, x.1.2.toBitVec, x.1.1.toBitVec]

theorem linsVal_limbs {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256}
    (h : ls.map (·.eval w) = u256Limbs x) : linsVal w ls = x.toNat := by
  have hl : ls.length = 4 := by
    have := congrArg List.length h
    simpa [u256Limbs] using this
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  match ls, hl, h with
  | [l0, l1, l2, l3], _, h =>
    simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq] at h
    obtain ⟨h0, h1, h2, h3, -⟩ := h
    show (l0.eval w).toNat + 2 ^ 64 * ((l1.eval w).toNat + 2 ^ 64 * ((l2.eval w).toNat +
      2 ^ 64 * ((l3.eval w).toNat + 2 ^ 64 * 0))) = U256.toNat ((a, b), (c, d))
    rw [h0, h1, h2, h3, limbs]
    simp only [UInt64.toNat_toBitVec]
    omega

theorem limbs_of_linsVal {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256}
    (hl : ls.length = 4) (h : linsVal w ls = x.toNat) : ls.map (·.eval w) = u256Limbs x := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  match ls, hl with
  | [l0, l1, l2, l3], _ =>
    have e : (l0.eval w).toNat + 2 ^ 64 * ((l1.eval w).toNat + 2 ^ 64 * ((l2.eval w).toNat +
        2 ^ 64 * ((l3.eval w).toNat + 2 ^ 64 * 0))) = U256.toNat ((a, b), (c, d)) := h
    rw [limbs] at e
    have := (l0.eval w).isLt; have := (l1.eval w).isLt
    have := (l2.eval w).isLt; have := (l3.eval w).isLt
    have := UInt64.toNat_lt a; have := UInt64.toNat_lt b
    have := UInt64.toNat_lt c; have := UInt64.toNat_lt d
    simp only [List.map_cons, List.map_nil, u256Limbs, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;> simp only [UInt64.toNat_toBitVec] <;>
      omega

/-- The limbs of a natural read modulo `2 ^ 256`, as constants. -/
def litLins (n : Nat) : List SlabLin :=
  [SlabLin.const (BitVec.ofNat 64 n), SlabLin.const (BitVec.ofNat 64 (n / 2 ^ 64)),
   SlabLin.const (BitVec.ofNat 64 (n / 2 ^ 128)), SlabLin.const (BitVec.ofNat 64 (n / 2 ^ 192))]

theorem linsVal_litLins (w : Nat → BitVec 64) (n : Nat) :
    linsVal w (litLins n) = (Nat.toU256 n).toNat := by
  rw [lit_toNat]
  show (BitVec.ofNat 64 n).toNat + 2 ^ 64 * ((BitVec.ofNat 64 (n / 2 ^ 64)).toNat +
    2 ^ 64 * ((BitVec.ofNat 64 (n / 2 ^ 128)).toNat + 2 ^ 64 * ((BitVec.ofNat 64 (n / 2 ^ 192)).toNat +
    2 ^ 64 * 0))) = n % W
  simp only [BitVec.toNat_ofNat]
  unfold W
  omega

/-- A flag value as limbs. -/
def flagLins (f : SlabLin) : List SlabLin := [f, SlabLin.zero, SlabLin.zero, SlabLin.zero]

theorem linsVal_flagLins (w : Nat → BitVec 64) (f : SlabLin) :
    linsVal w (flagLins f) = (f.eval w).toNat := by
  show (f.eval w).toNat + 2 ^ 64 * ((SlabLin.zero.eval w).toNat + 2 ^ 64 * ((SlabLin.zero.eval w).toNat +
    2 ^ 64 * ((SlabLin.zero.eval w).toNat + 2 ^ 64 * 0))) = _
  rw [eval_zero]; simp

theorem flag_toNat (b : Bool) : (if b then (1 : U256) else 0).toNat = if b then 1 else 0 := by
  cases b <;> rfl


/-- Select `a` when the flag `f` is `1` and `b` when it is `0`, limb by limb. -/
def selectW (f : SlabLin) (as bs : List SlabLin) : SlabM (List SlabLin) := do
  let fw ← materializeW [f]
  let m ← isNonZeroMaskW (fw.headD default)
  let d ← andW (List.replicate as.length m.lin) (List.zipWith SlabLin.xor as bs)
  return List.zipWith SlabLin.xor bs d

theorem u256Limbs_inj {x y : U256} (h : u256Limbs x = u256Limbs y) : x = y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  simp only [u256Limbs, List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [UInt64.toBitVec_inj.mp h1, UInt64.toBitVec_inj.mp h2, UInt64.toBitVec_inj.mp h3,
    UInt64.toBitVec_inj.mp h4]

theorem u256Limbs_and (x y : U256) :
    u256Limbs (U256.and x y) = List.zipWith (· &&& ·) (u256Limbs x) (u256Limbs y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  rfl

theorem u256Limbs_xor (x y : U256) :
    u256Limbs (U256.xor x y) = List.zipWith (· ^^^ ·) (u256Limbs x) (u256Limbs y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  rfl

theorem u256Limbs_or (x y : U256) :
    u256Limbs (U256.or x y) = List.zipWith (· ||| ·) (u256Limbs x) (u256Limbs y) := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  rfl

theorem map_zipWith_xor (w : Nat → BitVec 64) : ∀ (as bs : List SlabLin),
    (List.zipWith SlabLin.xor as bs).map (·.eval w) =
      List.zipWith (· ^^^ ·) (as.map (·.eval w)) (bs.map (·.eval w))
  | a :: as, b :: bs => by
    simp only [List.zipWith_cons_cons, List.map_cons, eval_xor, map_zipWith_xor w as bs]
  | [], _ => rfl
  | _ :: _, [] => rfl

/-- The value relation of a lowered word. -/
def Holds (w : Nat → BitVec 64) (ls : List SlabLin) (x : U256) : Prop :=
  ls.length = 4 ∧ linsVal w ls = x.toNat

theorem Holds.limbs {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256} (h : Holds w ls x) :
    ls.map (·.eval w) = u256Limbs x := limbs_of_linsVal h.1 h.2

theorem Holds.of_limbs {w : Nat → BitVec 64} {ls : List SlabLin} {x : U256}
    (h : ls.map (·.eval w) = u256Limbs x) : Holds w ls x := by
  refine ⟨?_, linsVal_limbs h⟩
  have := congrArg List.length h
  simpa [u256Limbs] using this

theorem holds_flag {w : Nat → BitVec 64} {f : SlabLin} {b : Bool}
    (hf : (f.eval w).toNat = if b then 1 else 0) : Holds w (flagLins f) (if b then 1 else 0) :=
  ⟨rfl, by rw [linsVal_flagLins, hf, flag_toNat]⟩

theorem eq_iff_xor_zero {w : Nat → BitVec 64} {xs ys : List SlabLin} {x y : U256}
    (hx : Holds w xs x) (hy : Holds w ys y) :
    linsVal w (List.zipWith SlabLin.xor xs ys) = 0 ↔ x = y := by
  rw [linsVal_eq_zero]
  constructor
  · intro h
    apply u256Limbs_inj
    rw [← hx.limbs, ← hy.limbs]
    have hz : ∀ v ∈ (List.zipWith SlabLin.xor xs ys).map (·.eval w), v = 0#64 := by
      intro v hv
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hv
      exact h a ha
    rw [map_zipWith_xor] at hz
    have hl : (xs.map (·.eval w)).length = (ys.map (·.eval w)).length := by
      simp [hx.1, hy.1]
    clear h hx hy
    generalize xs.map (·.eval w) = p at *
    generalize ys.map (·.eval w) = q at *
    induction p generalizing q with
    | nil => cases q <;> simp_all
    | cons a p ih =>
      cases q with
      | nil => simp at hl
      | cons b q =>
        simp only [List.zipWith_cons_cons, List.mem_cons, forall_eq_or_imp] at hz
        rw [BitVec.xor_eq_zero_iff.1 hz.1, ih q hz.2 (by simpa using hl)]
  · intro hxy
    subst hxy
    intro a ha
    have hm : a.eval w ∈ (List.zipWith SlabLin.xor xs ys).map (·.eval w) := List.mem_map_of_mem ha
    rw [map_zipWith_xor, hx.limbs, hy.limbs] at hm
    generalize u256Limbs x = p at hm
    induction p with
    | nil => simp at hm
    | cons c p ih =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hm
      rcases hm with h | h
      · rw [h, BitVec.xor_self]
      · exact ih h

theorem select_list (m : BitVec 64) (hm : m = BitVec.allOnes 64 ∨ m = 0#64) :
    ∀ (p q : List (BitVec 64)), p.length = q.length →
      List.zipWith (· ^^^ ·) q (List.zipWith (· &&& ·) (List.replicate p.length m)
        (List.zipWith (· ^^^ ·) p q)) = if m = BitVec.allOnes 64 then p else q
  | [], [], _ => by split <;> rfl
  | a :: p, b :: q, hl => by
    have ih := select_list m hm p q (by simpa using hl)
    simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons, ih]
    rcases hm with rfl | rfl
    · simp only [ite_true, BitVec.allOnes_and]
      rw [← BitVec.xor_assoc, BitVec.xor_comm b a, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · have : (0#64 : BitVec 64) ≠ BitVec.allOnes 64 := by decide
      simp only [this, ite_false, BitVec.zero_and, BitVec.xor_zero]
  | [], _ :: _, hl => by simp at hl
  | _ :: _, [], hl => by simp at hl

/-- Value semantics of `selectW`. -/
theorem selectW_sound (w : Nat → BitVec 64) (f : SlabLin) (as bs : List SlabLin) (x y : U256)
    (hf : CarryBit w f) (ha : Holds w as x) (hb : Holds w bs y) :
    SlabSound w (selectW f as bs) (fun r => Holds w r (if bit0 w f = 1 then x else y)) := by
  unfold selectW
  apply (materializeW_sound w [f]).step; intro fw hfw
  have hfw1 : fw.length = 1 := by
    have := congrArg List.length hfw; simpa using this
  obtain ⟨g, rfl⟩ : ∃ g, fw = [g] := by
    match fw, hfw1 with
    | [g], _ => exact ⟨g, rfl⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hfw
  apply (isNonZeroMaskW_sound w g).step; intro m hm
  apply (andW_sound w _ _).step; intro d hd
  apply SlabSound.pure
  apply Holds.of_limbs
  have hxl := ha.limbs
  have hyl := hb.limbs
  rw [map_zipWith_xor, hd, map_zipWith_xor, hxl, hyl, ha.1]
  rw [show (List.replicate 4 m.lin).map (·.eval w) = List.replicate (u256Limbs x).length (m.val w) by
    simp [u256Limbs]]
  have hmask : m.val w = BitVec.allOnes 64 ∨ m.val w = 0#64 := by
    rw [hm]; split
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [select_list (m.val w) hmask (u256Limbs x) (u256Limbs y) rfl]
  rw [hm, show g.val w = f.eval w from hfw]
  rcases carryBit_cases hf with ⟨he, hbit⟩ | ⟨he, hbit⟩
  · rw [he, hbit, if_pos rfl]
    have : (0#64 : BitVec 64) ≠ BitVec.allOnes 64 := by decide
    rw [if_neg this, if_neg (by decide)]
  · rw [he, hbit]
    have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
    rw [if_neg h10, if_pos rfl, if_pos rfl]

theorem toNat_eq_zero_iff (x : U256) : x.toNat = 0 ↔ x = 0 := by
  constructor
  · intro h; apply U256.toNat_inj; rw [h]; rfl
  · intro h; rw [h]; rfl

end Dreggference.Evm.Sym
