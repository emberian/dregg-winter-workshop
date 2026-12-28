-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredAgileAluMul

/-!
# The Agile interpreter's ALU

The opcode comes from a wire. Only the two multiplication cases require a
region 21 result. The remaining cases use local values, including zero for
an opcode above 12. A successful enabled run excludes opcodes 8 through 12.
-/

namespace PanZk.Zkvm.SolanaSquared.Agile

open PanZk.Zkvm.SemVmRegionsEmit PanZk.Zkvm.SemVmRefine PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP PanZk.Zkvm.SemVmState PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book (low high)
open PanZk.ZkLean.AgileVerifier (op64)

set_option autoImplicit false

private theorem select_alu (o a b lo hi : Word)
    (ok : o = 0#64 ∨ o = 1#64 ∨ o = 2#64 ∨ o = 3#64 ∨ o = 4#64 ∨ o = 5#64 ∨
      o = 6#64 ∨ o = 7#64 ∨ 12 < o.toNat)
    (m : o = 2#64 ∨ o = 3#64 → lo = low a b ∧ hi = high a b) :
    (o.toNat < 8 ∨ 12 < o.toNat) ∧
    (if o = 0#64 then a + b else if o = 1#64 then a - b else
     if o = 2#64 then lo else if o = 3#64 then hi else
     if o = 4#64 then (if a.toNat < b.toNat then 1#64 else 0#64) else
     if o = 5#64 then a ^^^ b else if o = 6#64 then a &&& b else
     if o = 7#64 then a ||| b else 0#64) = op64 o.toNat a b := by
  rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | h
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · refine ⟨by decide, ?_⟩
    change lo = a * b
    rw [(m (.inl rfl)).1]
    exact BitVec.eq_of_toNat_eq (by rw [low, BitVec.toNat_ofNat, BitVec.toNat_mul])
  · exact ⟨by decide, (m (.inr rfl)).2⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · exact ⟨by decide, rfl⟩
  · refine ⟨.inr h, ?_⟩
    have z : op64 o.toNat a b = 0#64 := by unfold op64; split <;> first | rfl | omega
    rw [z]
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    repeat first | rfl | omega | split

variable {mem : Heap} {sponge : SpongeRel} {V : Nat → Word} {g : W .mask}
  {gVal : Bool} {n : Nat} {es : ESt} {zero one o a b : W .u64}

private theorem guardedMul_bwp {c : W .mask} (hc : c.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (withGuard c (mul64M a b))
      (fun p n' _ => n ≤ n' ∧ (p.1.id < n' ∧ p.2.id < n') ∧
        (gVal = true → (V c.id).getLsbD 0 = true →
          V p.1.id = low (V a.id) (V b.id) ∧ V p.2.id = high (V a.id) (V b.id))) := by
  refine bwp_withGuard_tail hc fun _ _ _ l _ => ?_
  refine (mul64M_bwp (Nat.lt_trans ha l) (Nat.lt_trans hb l)).weaken ?_
  intro _ _ _ _ ⟨h, bnd, e⟩
  exact ⟨Nat.le_trans (Nat.le_of_lt l) h, bnd, fun t u => e (by rw [t, u]; rfl)⟩

set_option maxHeartbeats 1200000 in
theorem alu64M_checked (hz : zero.id < n) (h0 : V zero.id = 0#64)
    (hl : one.id < n) (h1 : V one.id = 1#64) (ho : o.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (alu64M zero one o a b)
      (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧ (gVal = true →
        ((V o.id).toNat < 8 ∨ 12 < (V o.id).toNat) ∧
        r.v V = ⟨op64 (V o.id).toNat (V a.id) (V b.id), 0#64, 0#64, 0#64⟩)) := by
  unfold alu64M
  bstep lt hlt
  bstep flag hf
  bstep add eadd
  bstep sub esub
  refine (SemBWP.of_semWP (wp_xorW (by wlt) (by wlt))).step ?_
  intro xor _ _ _ ⟨_, _, _, exor⟩
  bstep band eand
  bstep bor eor
  bfrag Contract.isZeroW_bwp (by wlt) with is0 i0
  bstep is1 i1
  bstep k2 c2
  bstep is2 i2
  bstep k3 c3
  bstep is3 i3
  bstep k4 c4
  bstep is4 i4
  bstep k5 c5
  bstep is5 i5
  bstep k6 c6
  bstep is6 i6
  bstep k7 c7
  bstep is7 i7
  bstep k12 c12
  bstep high ihigh
  bfrag aluOr_bwp (by wlt) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt, by wlt⟩) with valid hv
  bstep req hvalid
  bstep mul hm
  refine (guardedMul_bwp (by wlt) (by wlt) (by wlt)).step ?_
  intro prod _ _ _ ⟨_, ⟨_, _⟩, hp⟩
  bstep s7 e7
  bstep s6 e6
  bstep s5 e5
  bstep s4 e4
  bstep s3 e3
  bstep s2 e2
  bstep s1 e1
  bstep out e0
  refine .pure fun _ _ _ => ⟨by omega, by dlt, fun t => ?_⟩
  have ok := hvalid t
  have mul := hp t
  simp only [hv, List.foldl_cons, List.foldl_nil, i0, i1, i2, i3, i4, i5, i6, i7, ihigh,
    h1, c2, c3, c4, c5, c6, c7, c12, maskOf_or_maskOf, maskOf_getLsbD_zero,
    Bool.or_eq_true, decide_eq_true_eq, or_assoc] at ok
  simp only [hm, i2, i3, c2, c3, maskOf_or_maskOf, maskOf_getLsbD_zero,
    Bool.or_eq_true, decide_eq_true_eq] at mul
  obtain ⟨good, result⟩ := select_alu _ _ _ _ _ ok mul
  refine ⟨good, Dg.ext ?_ h0 h0 h0⟩
  change V out.id = _
  simpa only [e0, e1, e2, e3, e4, e5, e6, e7, i0, i1, i2, i3, i4, i5, i6, i7,
    c2, c3, c4, c5, c6, c7, eadd, esub, hf, hlt, h0, h1, exor, eand, eor,
    maskOf_getLsbD_zero, decide_eq_true_eq] using result

theorem alu64M_bwp (hz : zero.id < n) (h0 : V zero.id = 0#64)
    (hl : one.id < n) (h1 : V one.id = 1#64) (ho : o.id < n) (ha : a.id < n) (hb : b.id < n) :
    SemBWP mem sponge (BookSem agileBook mem sponge) V g gVal n es (alu64M zero one o a b)
      (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
        (gVal = true → (r.v V).nat = (op64 (V o.id).toNat (V a.id) (V b.id)).toNat)) :=
  (alu64M_checked hz h0 hl h1 ho ha hb).weaken fun _ _ _ _ ⟨h, bnd, e⟩ =>
    ⟨h, bnd, fun t => by rw [(e t).2, nat_word]⟩

#assert_std_axioms alu64M_checked alu64M_bwp

end PanZk.Zkvm.SolanaSquared.Agile
