-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.RegionsClimb

/-! # The region of a one-time signature meets its contract

A lane walks four chains, one for each two bits of the low byte of the message left (`linkM`), and calls the next with the
message a byte shorter. `link_bwp` is one chain, `sig_region` the lane. -/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## The digits of the words -/

/-- The message without its lowest byte. -/
def shr8 (m : Dg) : Dg := ⟨m.a >>> 8 ||| m.b <<< 56, m.b >>> 8 ||| m.c <<< 56, m.c >>> 8 ||| m.d <<< 56, m.d >>> 8⟩

theorem shr8_eq (m : Dg) :
    (⟨m.a >>> (8 : UInt8).toNat ||| m.b <<< (56 : UInt8).toNat, m.b >>> (8 : UInt8).toNat ||| m.c <<< (56 : UInt8).toNat,
      m.c >>> (8 : UInt8).toNat ||| m.d <<< (56 : UInt8).toNat, m.d >>> (8 : UInt8).toNat⟩ : Dg) = shr8 m := rfl

theorem shr_toNat (w : Word) (k : Nat) : (w >>> k).toNat = w.toNat / 2 ^ k := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem low2 (s : Word) : (s &&& 3#64).toNat = s.toNat % 4 := by
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod s.toNat 2

theorem shr8_or (x y : Word) : (x >>> 8 ||| y <<< 56).toNat = x.toNat / 256 + y.toNat % 256 * 72057594037927936 := by
  have hx := x.isLt
  have e : (y <<< 56).toNat = (y.toNat % 256) <<< 56 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  rw [BitVec.toNat_or, e, shr_toNat, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]
  omega

/-- A byte less is the number over 256. -/
theorem shr8_nat (m : Dg) : (shr8 m).nat = m.nat / 256 := by
  have := m.a.isLt; have := m.b.isLt; have := m.c.isLt; have := m.d.isLt
  simp only [shr8, Dg.nat, shr8_or, shr_toNat]
  omega

/-- The four digits of the low byte, from the low word. -/
theorem digit0 (m : Dg) : (m.a >>> 0 &&& 3#64).toNat = m.nat % 4 := by
  have := m.a.isLt
  rw [low2, shr_toNat]; simp only [Dg.nat]; omega

theorem digit1 (m : Dg) : (m.a >>> 2 &&& 3#64).toNat = m.nat / 4 % 4 := by
  have := m.a.isLt
  rw [low2, shr_toNat]; simp only [Dg.nat]; omega

theorem digit2 (m : Dg) : (m.a >>> 4 &&& 3#64).toNat = m.nat / 16 % 4 := by
  have := m.a.isLt
  rw [low2, shr_toNat]; simp only [Dg.nat]; omega

theorem digit3 (m : Dg) : (m.a >>> 6 &&& 3#64).toNat = m.nat / 64 % 4 := by
  have := m.a.isLt
  rw [low2, shr_toNat]; simp only [Dg.nat]; omega

/-- A word below four is its number. -/
theorem word_of_digit {w : Word} {d : Nat} (h : w.toNat = d % 4) : w = w64 (d % 4) :=
  BitVec.eq_of_toNat_eq (by rw [h, w64_toNat (by omega)])

theorem digitSum_le : ∀ (n m : Nat), digitSum n m ≤ 3 * n
  | 0, _ => Nat.le_refl _
  | n + 1, m => by
    have := digitSum_le n (m / 4)
    simp only [digitSum]
    omega

/-- The digits of a byte, then the rest's. -/
theorem digitSum_byte (n m : Nat) :
    digitSum (4 * (n + 1)) m = m % 4 + (m / 4 % 4 + (m / 16 % 4 + (m / 64 % 4 + digitSum (4 * n) (m / 256)))) := by
  rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by omega]
  simp only [digitSum, Nat.div_div_eq_div_mul]

theorem endsIn_byte (H : Comp) (Q : Asked) (x₀ x₁ x₂ x₃ : Dg) (l : List Dg) (m : Nat) :
    EndsIn H Q (x₀ :: x₁ :: x₂ :: x₃ :: l) m ↔
      WalkIn H Q (3 - m % 4) x₀ ∧ WalkIn H Q (3 - m / 4 % 4) x₁ ∧ WalkIn H Q (3 - m / 16 % 4) x₂ ∧ WalkIn H Q (3 - m / 64 % 4) x₃ ∧
        EndsIn H Q l (m / 256) := by
  simp only [EndsIn, Nat.div_div_eq_div_mul]

theorem ends_byte (H : Comp) (x₀ x₁ x₂ x₃ : Dg) (l : List Dg) (m : Nat) :
    ends H (x₀ :: x₁ :: x₂ :: x₃ :: l) m =
      walk H (3 - m % 4) x₀ :: walk H (3 - m / 4 % 4) x₁ :: walk H (3 - m / 16 % 4) x₂ :: walk H (3 - m / 64 % 4) x₃ :: ends H l (m / 256) := by
  simp only [ends, Nat.div_div_eq_div_mul]

variable {H : Comp} {Q : Asked} {sponge : SpongeRel}

/-! ## One chain -/

section
variable {mem : Heap} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

set_option maxHeartbeats 1000000 in
/-- What `linkM` computes: the value at `p` walked `3 - d` steps, `d` the digit, and hashed into `acc`; and `d` added to the sum. -/
theorem link_bwp (hs : IsComp H Q sponge) {zero w p sum : W .u64} {off : UInt8} {acc : DW} (hz : zero.id < n) (hw : w.id < n)
    (hp : p.id < n) (ha : acc.Lt n) (hsum : sum.id < n) (z0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (linkM zero w off p acc sum) (fun o n' _ => n ≤ n' ∧ o.1.Lt n' ∧ o.2.id < n' ∧
      V o.2.id = V sum.id + (V w.id >>> off.toNat &&& 3#64) ∧
      (gVal = true → WalkIn H Q (3 - (V w.id >>> off.toNat &&& 3#64).toNat) (recAt mem (V p.id)) ∧
        Q (acc.v V) (walk H (3 - (V w.id >>> off.toNat &&& 3#64).toNat) (recAt mem (V p.id))) ∧
        o.1.v V = H (acc.v V) (walk H (3 - (V w.id >>> off.toNat &&& 3#64).toNat) (recAt mem (V p.id))))) := by
  obtain ⟨_, _, _, _⟩ := ha
  unfold linkM
  refine SemBWP.step (readD_bwp (by wlt)) ?_
  intro x _ _ _ ⟨_, hx, h1⟩
  have ⟨_, _, _, _⟩ := hx
  bstep s h2
  bstep three h3
  bstep d h4
  bstep sum' h5
  bstep odd h6
  bstep even h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro h₁ _ _ _ ⟨_, hh₁, h8⟩
  have ⟨_, _, _, _⟩ := hh₁
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro v₁ _ _ _ ⟨_, hv₁, h9⟩
  have ⟨_, _, _, _⟩ := hv₁
  bstep two h10
  bstep low h11
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro h₂ _ _ _ ⟨_, hh₂, h12⟩
  have ⟨_, _, _, _⟩ := hh₂
  refine (hashD_bwp hs (by dlt) (by dlt)).weaken ?_
  intro h₃ _ _ _ ⟨_, hh₃, h13⟩
  have ⟨_, _, _, _⟩ := hh₃
  refine SemBWP.step (muxD_bwp (by wlt) (by dlt) (by dlt)) ?_
  intro v₃ _ _ _ ⟨_, hv₃, h14⟩
  have ⟨_, _, _, _⟩ := hv₃
  refine SemBWP.step (hashD_bwp hs (by dlt) (by dlt)) ?_
  intro a _ _ _ ⟨_, ha', h15⟩
  refine .pure fun _ _ _ => ⟨by omega, ha', by dsimp only; omega, by dsimp only; rw [h5, h4, h3, h2], fun t => ?_⟩
  dsimp only
  have zz : DW.v V ⟨zero, zero, zero, zero⟩ = Dg.zero := by simp only [DW.v, z0]; rfl
  have h1 := h1 t
  obtain ⟨a₁, q₁⟩ := h15 t
  rw [h14, h11, maskOf_getLsbD_zero, h9, h6, maskOf_getLsbD_zero, h1] at a₁ q₁
  rw [h7, h6, maskOf_not_eq, maskOf_getLsbD_zero, h1, zz] at h8
  rw [h11, maskOf_getLsbD_zero, zz, h9, h6, maskOf_getLsbD_zero, h1] at h12
  rw [h11, maskOf_getLsbD_zero, zz] at h13
  rw [h10, h4, h3, h2] at a₁ q₁ h12 h13
  rw [h2] at h8
  rw [odd_bit] at a₁ q₁ h8 h12
  have dig := low2 (V w.id >>> off.toNat)
  have two_ : (2#64 : Word).toNat = 2 := rfl
  rw [dig, two_] at a₁ q₁ h12 h13
  rw [dig]
  generalize recAt mem (V p.id) = x₀ at *
  generalize (V w.id >>> off.toNat).toNat = k at *
  have cases_ : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases cases_ with c | c | c | c
  · have o : ¬ k % 2 = 1 := by omega
    simp only [c, o, decide_false, decide_true, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, t,
      Nat.zero_lt_succ, forall_const] at a₁ q₁ h8 h12 h13
    obtain ⟨e8, q8⟩ := h8
    obtain ⟨e12, q12⟩ := h12
    obtain ⟨e13, q13⟩ := h13
    rw [e12] at e13 q13
    rw [e8] at e13 q12 q13
    rw [e13] at a₁ q₁
    rw [c]
    exact ⟨And.intro q8 (And.intro q12 (And.intro q13 trivial)), q₁, a₁⟩
  · have o : k % 2 = 1 := by omega
    simp only [c, o, decide_true, Bool.and_true, ite_true, t, forall_const, show (1 : Nat) < 2 from by decide] at a₁ q₁ h12 h13
    obtain ⟨e12, q12⟩ := h12
    obtain ⟨e13, q13⟩ := h13
    rw [e12] at e13 q13
    rw [e13] at a₁ q₁
    rw [c]
    exact ⟨And.intro q12 (And.intro q13 trivial), q₁, a₁⟩
  · have o : ¬ k % 2 = 1 := by omega
    simp only [c, o, decide_false, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, t, Nat.lt_irrefl,
      forall_const] at a₁ q₁ h8
    obtain ⟨e8, q8⟩ := h8
    rw [e8] at a₁ q₁
    rw [c]
    exact ⟨And.intro q8 trivial, q₁, a₁⟩
  · have o : k % 2 = 1 := by omega
    simp only [c, o, decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, show ¬ (3 : Nat) < 2 from by decide] at a₁ q₁
    rw [c]
    exact ⟨trivial, q₁, a₁⟩

end

/-! ## The lane -/

theorem sig_carry {a m : DW} {s : W .u64} {n : Nat} (ha : a.Lt n) (hm : m.Lt n) (hs : s.id < n) :
    ∀ w ∈ m.wires ++ a.wires ++ [s], w.id < n := by
  intro w hw
  simp only [DW.wires, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hm.a
  · exact hm.b
  · exact hm.c
  · exact hm.d
  · exact ha.a
  · exact ha.b
  · exact ha.c
  · exact ha.d
  · exact hs

set_option maxHeartbeats 2000000 in
/-- What `sig` proves of the words it is handed. -/
theorem sig_region (hs : IsComp H Q sponge) :
    RegionSatisfiesContract solanaSquaredStepBook sponge (stepContracts H Q) sigSrc := by
  apply regionSatisfiesContract_of_bwp
  intro mem a0 a1 cs hcs V es₁ e0 e1 hvc
  have hm : DW.v V (dwAt 2) = dgAt cs 0 := Dg.ext (hvc 0 (by decide)) (hvc 1 (by decide)) (hvc 2 (by decide)) (hvc 3 (by decide))
  have ha : DW.v V (dwAt 6) = dgAt cs 4 := Dg.ext (hvc 4 (by decide)) (hvc 5 (by decide)) (hvc 6 (by decide)) (hvc 7 (by decide))
  have hsum : V 10 = cs.getD 8 0#64 := hvc 8 (by decide)
  clear hvc hcs
  show SemBWP mem sponge _ V _ true _ es₁ sigProg (fun r _ _ =>
    SigLeft H Q a1.toNat (dgAt cs 0) (dgAt cs 4) (cs.getD 8 0#64) (recAt mem (V r.id)))
  rw [← hm, ← ha, ← hsum]
  unfold sigProg
  bstep p h1
  refine (SemBWP.of_semWP (wp_arg1W _ (by wlt))).step ?_
  intro n _ _ _ ⟨_, _, _, _, h2⟩
  refine (SemBWP.of_semWP (wp_carryInW _ _ (by wlt))).step ?_
  intro sum _ _ _ ⟨_, _, _, _, h3⟩
  (try dsimp only)
  bstep zero h4
  bstep one h5
  bstep two h6
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₀ _ _ _ ⟨_, hl₀, _, s₀, k₀⟩
  have ⟨_, _, _, _⟩ := hl₀
  bstep p₁ h8
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₁ _ _ _ ⟨_, hl₁, _, s₁, k₁⟩
  have ⟨_, _, _, _⟩ := hl₁
  bstep p₂ h9
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₂ _ _ _ ⟨_, hl₂, _, s₂, k₂⟩
  have ⟨_, _, _, _⟩ := hl₂
  bstep p₃ h10
  refine SemBWP.step (link_bwp hs (by wlt) (by wlt) (by wlt) (by dlt) (by wlt) h4) ?_
  intro l₃ _ _ _ ⟨_, hl₃, _, s₃, k₃⟩
  have ⟨_, _, _, _⟩ := hl₃
  bstep b0 h17
  bstep b1 h18
  bstep ma h19
  bstep b2 h20
  bstep b3 h21
  bstep mb h22
  bstep b4 h23
  bstep b5 h24
  bstep mc h25
  bstep md h26
  bstep p' h27
  bstep n' h28
  bstep more h7
  refine bwp_withGuard_bind (by wlt) fun g₁ _ _ _ _ => ?_
  refine (bwp_callNextW (by wlt) (by wlt) (by wlt) (sig_carry (m := ⟨ma, mb, mc, md⟩) (by dlt) ⟨by wlt, by wlt, by wlt, by wlt⟩ (by wlt))).weaken ?_
  intro next _ _ _ ⟨_, _, h29, _⟩
  bstep last h30
  refine bwp_withGuard_bind (by wlt) fun g₂ _ _ _ _ => ?_
  bstep t h31
  refine (SemBWP.of_semWP (wp_requireEqW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, h32⟩
  refine (allocD_bwp (by dlt)).weaken ?_
  intro e _ _ _ ⟨_, _, h33⟩
  refine (SemBWP.of_semWP (wp_muxW (by wlt) (by wlt) (by wlt))).weaken ?_
  intro o _ _ _ ⟨_, _, _, h34⟩
  have h2 : V n.id = a1 := (by assumption : V n.id = V 1).trans e1
  have h3 : V sum.id = V 10 := by assumption
  rw [h2, h5] at h28
  rw [h7, maskOf_getLsbD_zero] at h34
  rw [h34]
  intro nz
  have z : a1 ≠ 0#64 := fun e => nz (by rw [e]; rfl)
  obtain ⟨j, hj, hj'⟩ := step_down z
  rw [← h28] at hj'
  -- What is left after this lane: nothing in the lane of the last byte, and what the next lane found otherwise.
  have rest : ∃ xs : List Dg, xs.length = 4 * j ∧ EndsIn H Q xs ((DW.v V (dwAt 2)).nat / 256) ∧
      ChainIn H Q (l₃.1.v V) (ends H xs ((DW.v V (dwAt 2)).nat / 256)) ∧
      chainFrom H (l₃.1.v V) (ends H xs ((DW.v V (dwAt 2)).nat / 256)) =
        recAt mem (if decide (V n'.id ≠ 0#64) = true then V next.id else V e.id) ∧
      V l₃.2.id + w64 (digitSum (4 * j) ((DW.v V (dwAt 2)).nat / 256)) = w64 sigSum := by
    by_cases z' : V n'.id = 0#64
    · have on : (V last.id).getLsbD 0 = true := by rw [h30, h7, maskOf_not_eq, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V last.id).getLsbD 0) = true := by rw [on]; rfl
      have j0 : j = 0 := by rw [← hj', z']; rfl
      subst j0
      simp only [z', ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]
      refine ⟨[], rfl, trivial, trivial, (h33 tt).symm, ?_⟩
      rw [h32 tt, h31]
      show BitVec.ofNat 64 sigSum + w64 0 = w64 sigSum
      exact BitVec.add_zero _
    · have on : (V more.id).getLsbD 0 = true := by rw [h7, maskOf_getLsbD_zero]; simp [z']
      have tt : (true && (V more.id).getLsbD 0) = true := by rw [on]; rfl
      simp only [ne_eq, z', not_false_eq_true, decide_true, ite_true]
      have c := h29 tt rfl
      dsimp only at c
      rw [h6] at c
      change SigLeft H Q (V n'.id).toNat ⟨V ma.id, V mb.id, V mc.id, V md.id⟩ (l₃.1.v V) (V l₃.2.id) _ at c
      rw [hj', h19, h22, h25, h17, h18, h20, h21, h23, h24, h26] at c
      change SigLeft H Q j (shr8 (DW.v V (dwAt 2))) (l₃.1.v V) (V l₃.2.id) _ at c
      have c := c (fun e => z' (BitVec.eq_of_toNat_eq (by rw [hj', e]; rfl)))
      rw [shr8_nat] at c
      exact c
  obtain ⟨xs, hl, hin, hch, hk, hs'⟩ := rest
  have t₀ : (V (dwAt 2).a.id >>> (0 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat % 4 := digit0 (DW.v V (dwAt 2))
  have t₁ : (V (dwAt 2).a.id >>> (2 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 4 % 4 := digit1 (DW.v V (dwAt 2))
  have t₂ : (V (dwAt 2).a.id >>> (4 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 16 % 4 := digit2 (DW.v V (dwAt 2))
  have t₃ : (V (dwAt 2).a.id >>> (6 : UInt8).toNat &&& 3#64).toNat = (DW.v V (dwAt 2)).nat / 64 % 4 := digit3 (DW.v V (dwAt 2))
  rw [word_of_digit t₀] at s₀
  rw [word_of_digit t₁] at s₁
  rw [word_of_digit t₂] at s₂
  rw [word_of_digit t₃] at s₃
  have k₀ := k₀ rfl
  have k₁ := k₁ rfl
  have k₂ := k₂ rfl
  have k₃ := k₃ rfl
  rw [t₀] at k₀
  rw [t₁] at k₁
  rw [t₂] at k₂
  rw [t₃] at k₃
  obtain ⟨w₀, q₀, e₀⟩ := k₀
  obtain ⟨w₁, q₁, e₁⟩ := k₁
  obtain ⟨w₂, q₂, e₂⟩ := k₂
  obtain ⟨w₃, q₃, e₃⟩ := k₃
  rw [e₀] at q₁ e₁
  rw [e₁] at q₂ e₂
  rw [e₂] at q₃ e₃
  rw [e₃] at hch hk
  refine ⟨recAt mem (V p.id) :: recAt mem (V p₁.id) :: recAt mem (V p₂.id) :: recAt mem (V p₃.id) :: xs, ?_,
    (endsIn_byte ..).2 ⟨w₀, w₁, w₂, w₃, hin⟩, ?_, ?_, ?_⟩
  · rw [List.length_cons, List.length_cons, List.length_cons, List.length_cons, hl, hj]; omega
  · rw [ends_byte]; exact ⟨q₀, q₁, q₂, q₃, hch⟩
  · rw [ends_byte]; exact hk
  · rw [hj, digitSum_byte, ← hs', s₃, s₂, s₁, s₀, h3]
    simp only [w64, BitVec.ofNat_add, BitVec.add_assoc]

/-- The sum a whole signature's lanes checked, as a number. -/
theorem sum_of_word {M : Nat} (h : 0#64 + w64 (digitSum (4 * 32) M) = w64 sigSum) : digitSum sigChains M = sigSum := by
  have b := digitSum_le (4 * 32) M
  rw [BitVec.zero_add] at h
  have e := congrArg BitVec.toNat h
  rw [w64_toNat (by omega), w64_toNat (by unfold sigSum; omega)] at e
  exact e

#assert_std_axioms link_bwp sig_region

end PanZk.Zkvm.SolanaSquared.Book
