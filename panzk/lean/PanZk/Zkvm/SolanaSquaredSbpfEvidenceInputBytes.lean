-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredSbpfEvidenceRules
import PanZk.Zkvm.SbpfChipletSound.MemCommon

/-! The general evidence book reads a byte stream packed two little-endian words
per heap cell. Address indices are words, including at unaligned reads. -/

namespace PanZk.Zkvm.SolanaSquared.SbpfEvidence

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SolanaSquared.Book

set_option autoImplicit false

def byteShrSpec (x i : Word) := x >>> (i.toNat % 8 * 8)
def byteShlSpec (x i : Word) := x <<< (i.toNat % 8 * 8)

def wordAtSpec (mem : Heap) (p i : Word) : Word :=
  let c := mem (p + (i >>> 1))
  if i.getLsbD 0 then c.2 else c.1

def byteAtSpec (mem : Heap) (p i : Word) : Word :=
  byteShrSpec (wordAtSpec mem p (i >>> 3)) i &&& 255#64

def eightAtSpec (mem : Heap) (p i : Word) : Word :=
  let w := i >>> 3
  byteShrSpec (wordAtSpec mem p w) i ^^^
    byteShlSpec (wordAtSpec mem p (w + 1#64) <<< 8) (~~~i)

/-- The key starts four bytes into the second word of the first cell. -/
def keyAtSpec (mem : Heap) (msg i : Word) : Dg :=
  let p := msg + (i <<< 1)
  let a := mem p
  let b := mem (p + 1#64)
  let c := mem (p + 1#64 + 1#64)
  ⟨a.2 >>> 32 ^^^ b.1 <<< 32, b.1 >>> 32 ^^^ b.2 <<< 32,
   b.2 >>> 32 ^^^ c.1 <<< 32, c.1 >>> 32 ^^^ c.2 <<< 32⟩

/-- Directory order compares the first word first. -/
def KeyLt (x y : Dg) : Prop :=
  x.a.toNat < y.a.toNat ∨ x.a = y.a ∧
  (x.b.toNat < y.b.toNat ∨ x.b = y.b ∧
  (x.c.toNat < y.c.toNat ∨ x.c = y.c ∧ x.d.toNat < y.d.toNat))

instance (x y : Dg) : Decidable (KeyLt x y) := by unfold KeyLt; infer_instance

private theorem byteOffset (i : Word) : i.toNat % 8 * 8 =
    (if i.getLsbD 0 then 8 else 0) + (if i.getLsbD 1 then 16 else 0) +
    (if i.getLsbD 2 then 32 else 0) := by
  rw [← SbpfChipletSound.bitOff_bits, SbpfWordSem.bitOff, SbpfWordSem.and7_toNat, Nat.mul_comm]

private theorem shrIf (x : Word) (b : Bool) (s : Nat) :
    (if b then x >>> s else x) = x >>> (if b then s else 0) := by
  cases b <;> simp

private theorem shlIf (x : Word) (b : Bool) (s : Nat) :
    (if b then x <<< s else x) = x <<< (if b then s else 0) := by
  cases b <;> simp

variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop}
  {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem bwp_byteShr {x i : Wire} (hx : x.id < n) (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (byteShr x i)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = byteShrSpec (V x.id) (V i.id)) := by
  unfold byteShr
  bstep b0 hb0
  bstep r0 hr0
  bstep a ha
  bstep s1 hs1
  bstep b1 hb1
  bstep r1 hr1
  bstep b hb
  bstep s2 hs2
  bstep b2 hb2
  bstep r2 hr2
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hb0, maskOf_getLsbD_zero, hr0, shrIf] at ha
  rw [hb1, maskOf_getLsbD_zero, hs1, BitVec.getLsbD_ushiftRight, hr1, shrIf, ha,
      ← BitVec.shiftRight_add] at hb
  rw [vo, hb2, maskOf_getLsbD_zero, hs2, BitVec.getLsbD_ushiftRight, hr2, shrIf, hb,
      ← BitVec.shiftRight_add, byteShrSpec, byteOffset]
  rfl

theorem bwp_byteShl {x i : Wire} (hx : x.id < n) (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (byteShl x i)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = byteShlSpec (V x.id) (V i.id)) := by
  unfold byteShl
  bstep b0 hb0
  bstep r0 hr0
  bstep a ha
  bstep s1 hs1
  bstep b1 hb1
  bstep r1 hr1
  bstep b hb
  bstep s2 hs2
  bstep b2 hb2
  bstep r2 hr2
  refine (SemBWP.of_semWP (wp_muxW (by omega) (by omega) (by omega))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  rw [hb0, maskOf_getLsbD_zero, hr0, shlIf] at ha
  rw [hb1, maskOf_getLsbD_zero, hs1, BitVec.getLsbD_ushiftRight, hr1, shlIf, ha,
      ← BitVec.shiftLeft_add] at hb
  rw [vo, hb2, maskOf_getLsbD_zero, hs2, BitVec.getLsbD_ushiftRight, hr2, shlIf, hb,
      ← BitVec.shiftLeft_add, byteShlSpec, byteOffset]
  rfl

theorem bwp_wordAt (gT : gVal = true) {p i : Wire} (hp : p.id < n) (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (wordAt p i)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = wordAtSpec mem (V p.id) (V i.id)) := by
  subst gVal
  unfold wordAt
  bstep s hs
  bstep q hq
  bstep c hc
  bstep b hb
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  refine ⟨by omega, ho, ?_⟩
  dsimp only [W.toConsPtr] at hc
  rw [vo, hb, maskOf_getLsbD_zero, hc.1, hc.2, hq, hs]
  rfl

theorem bwp_byteAt (gT : gVal = true) {p i : Wire} (hp : p.id < n) (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (byteAt p i)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = byteAtSpec mem (V p.id) (V i.id)) := by
  unfold byteAt k
  bstep w hw
  bfrag bwp_wordAt gT (by wlt) (by wlt) with lo hlo
  bfrag bwp_byteShr (by wlt) (by wlt) with s hs
  bstep m hm
  refine (SemBWP.of_semWP (wp_andW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  exact ⟨by omega, ho, by rw [vo, hm, hs, hlo, hw]; rfl⟩

theorem bwp_eightAt (gT : gVal = true) {p i : Wire} (hp : p.id < n) (hi : i.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (eightAt p i)
      (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ V o.id = eightAtSpec mem (V p.id) (V i.id)) := by
  unfold eightAt atCell
  bstep w hw
  bfrag bwp_wordAt gT (by wlt) (by wlt) with a ha
  bfrag bwp_byteShr (by wlt) (by wlt) with lo hlo
  bstep w' hw'
  bfrag bwp_wordAt gT (by wlt) (by wlt) with b hb
  bstep s hs
  bstep t ht
  bfrag bwp_byteShl (by wlt) (by wlt) with high hh
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, ho, _, vo⟩
  exact ⟨by omega, ho, by rw [vo, hlo, ha, hh, ht, hs, hb, hw', hw]; rfl⟩

#assert_std_axioms bwp_byteShr bwp_byteShl bwp_wordAt bwp_byteAt bwp_eightAt

end PanZk.Zkvm.SolanaSquared.SbpfEvidence
