-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.ProofFission.ClmmProgram
import PanZk.Zkvm.ProofFission.Clmm

/-! # What `moveM` checks is `Move` -/

namespace PanZk.Zkvm.ProofFission.Clmm

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.ProofFission.Book

set_option autoImplicit false

theorem len2 {α : Type} {l : List α} (h : l.length = 2) : ∃ a b, l = [a, b] := by
  match l, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩
theorem len3 {α : Type} {l : List α} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {n : Nat} {es : ESt}

theorem val_nil : val V [] = 0 := rfl
theorem val_cons (x : W .u64) (l : List (W .u64)) : val V (x :: l) = (V x.id).toNat + 18446744073709551616 * val V l := rfl

theorem toNat0 : (0#64 : Word).toNat = 0 := rfl
theorem toNat1 : (1#64 : Word).toNat = 1 := rfl

theorem mul_lt {a b c d : Nat} (h₁ : a < c) (h₂ : b < d) : a * b < c * d :=
  Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt h₂)) (Nat.mul_lt_mul_of_pos_right h₁ (by omega))

/-- Two words times two words, below `2^96` each. -/
theorem mul2_bwp {zero one x0 x1 : W .u64} (z : V zero.id = 0#64) (o : V one.id = 1#64) {y : List (W .u64)} (hz : zero.id < n)
    (ho : one.id < n) (h0 : x0.id < n) (h1 : x1.id < n) (hy : Below y n) (ly : y.length = 2) (b1 : (V x1.id).toNat < 4294967296)
    (by_ : val V y < 79228162514264337593543950336) :
    SemBWP mem sponge CallOk V g true n es (mul2 zero one x0 x1 y) (fun r n' _ => n ≤ n' ∧ Below r n' ∧ r.length = 3 ∧
      val V r = val V [x0, x1] * val V y) := by
  unfold mul2
  refine (mulL_bwp z o y hz ho h0 hy hz).step ?_
  intro p _ _ _ ⟨_, hp, lp, ep⟩
  refine (mulL_bwp z o y (by omega) (by omega) (by omega) (hy.mono (by omega)) (by omega)).step ?_
  intro q _ _ _ ⟨_, hq, lq, eq⟩
  rw [z, toNat0, Nat.add_zero] at ep eq
  have small : (V x1.id).toNat * val V y < 4294967296 * 79228162514264337593543950336 := mul_lt b1 by_
  have tq : val V (q.take 2) = val V q := val_take (by rw [eq]; exact Nat.lt_of_lt_of_le small (by decide))
  have lt2 : (q.take 2).length = 2 := by rw [List.length_take, lq, ly]; rfl
  refine (addL_bwp z o p (zero :: q.take 2) (by omega) (by omega) (hp.mono (by omega))
    (.cons (by omega) fun w hw => Nat.lt_of_lt_of_le (hq w (List.mem_of_mem_take hw)) (by omega)) (by omega) (by rw [z]; decide)
    (by rw [lp, List.length_cons, lt2, ly])).step ?_
  intro r _ _ _ ⟨_, ⟨hr, _⟩, lr, cr, er⟩
  refine .pure fun _ _ _ => ⟨by omega, hr, by rw [lr, lp, ly], ?_⟩
  rw [lp, ly, val_cons, z, toNat0, tq, ep, eq] at er
  have big : ((V x0.id).toNat + 18446744073709551616 * (V x1.id).toNat) * val V y <
      79228162514264337593543950336 * 79228162514264337593543950336 := mul_lt (by have := (V x0.id).isLt; omega) by_
  rw [val_cons, val_cons, val_nil, Nat.mul_zero, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
  rw [Nat.add_mul, Nat.mul_assoc] at big
  generalize (V x0.id).toNat * val V y = a at *
  generalize (V x1.id).toNat * val V y = b at *
  have e3 : 18446744073709551616 ^ (2 + 1) = 6277101735386680763835789423207666416102355444464034512896 := by decide
  rw [e3] at er
  omega

theorem mask_not (b : Bool) : ~~~(maskOf b) = maskOf (!b) := by cases b <;> decide

theorem eq_mask {x y : Word} {b : Bool} (h : decide (x = y) = b) : (b = true ↔ x = y) := by rw [← h]; simp

theorem word_ne_zero {x : Word} : (x ≠ 0#64) ↔ x.toNat ≠ 0 := by
  rw [ne_eq, ne_eq, ← BitVec.toNat_inj]; exact Iff.rfl

theorem of_mask {x : Word} {b : Bool} (e : x = maskOf b) (h : x.getLsbD 0 = true) : b = true := by rwa [e, maskOf_getLsbD_zero] at h

set_option maxHeartbeats 1000000 in
/-- **`moveM` lets a move pass only when it is one**. -/
theorem moveM_bwp {zero one lim_ c0 c1 n0 n1 liq x rem : W .u64} {sell cross : W .mask} {sb cb : Bool} (z : V zero.id = 0#64)
    (o : V one.id = 1#64) (el : V lim_.id = 0x4000000000000000#64) (es' : V sell.id = maskOf sb) (ec : V cross.id = maskOf cb)
    (hz : zero.id < n) (ho : one.id < n) (hl : lim_.id < n) (h0 : c0.id < n) (h1 : c1.id < n) (h2 : n0.id < n) (h3 : n1.id < n)
    (hq : liq.id < n) (hx : x.id < n) (hr : rem.id < n) (hs : sell.id < n) (hc : cross.id < n)
    (b1 : (V c1.id).toNat < 4294967296) (b2 : (V n1.id).toNat < 4294967296) :
    SemBWP mem sponge CallOk V g true n es (moveM zero one lim_ sell cross [c0, c1] [n0, n1] liq x rem) (fun r n' _ =>
      n ≤ n' ∧ (r.1.id < n' ∧ r.2.id < n') ∧ (V r.2.id).toNat < lim ∧
      ∃ l0 l1 e, Move sb cb (V liq.id).toNat (val V [c0, c1]) (val V [n0, n1]) (V x.id).toNat (V rem.id).toNat (V r.1.id).toNat
        (V r.2.id).toNat l0 l1 e) := by
  have bs : (V sell.id).getLsbD 0 = sb := by rw [es', maskOf_getLsbD_zero]
  have hcur : Below [c0, c1] n := .cons h0 (.cons h1 .nil)
  have hnx : Below [n0, n1] n := .cons h2 (.cons h3 .nil)
  have vc : val V [c0, c1] < 79228162514264337593543950336 := by
    have := (V c0.id).isLt; simp only [val_cons, val_nil]; omega
  have vn : val V [n0, n1] < 79228162514264337593543950336 := by
    have := (V n0.id).isLt; simp only [val_cons, val_nil]; omega
  unfold moveM
  refine (muxL_bwp [c0, c1] [n0, n1] hs hcur hnx rfl).step ?_
  intro hi _ _ _ ⟨_, hhi, lhi, ehi⟩
  have ehi := muxL_val bs ehi
  refine (muxL_bwp [n0, n1] [c0, c1] (by omega) (hnx.mono (by omega)) (hcur.mono (by omega)) rfl).step ?_
  intro lo _ _ _ ⟨_, hlo, llo, elo⟩
  have elo := muxL_val bs elo
  refine (subL_bwp z o hi lo (by omega) (by omega) (hhi.mono (by omega)) (hlo.mono (by omega)) (by omega) (by rw [z]; decide)
    (by rw [lhi, llo]; rfl)).step ?_
  intro d _ _ _ ⟨_, ⟨hd, _⟩, ld_, _, ed⟩
  bstep u no
  rw [no, z, toNat0, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at ed
  rw [lhi] at ld_
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  bstep lo0 m0
  bstep lo1 m1
  rw [bs] at m0 m1
  have elo' : val V [lo0, lo1] = val V lo := by
    rw [elo]; simp only [val_cons, val_nil, m0, m1]; cases sb <;> rfl
  have vhi : val V hi < 79228162514264337593543950336 := by rw [ehi]; split <;> assumption
  have vlo : val V lo < 79228162514264337593543950336 := by rw [elo]; split <;> assumption
  refine (mul2_bwp z o (by omega) (by omega) (by omega) (by omega) (hhi.mono (by omega)) lhi (by rw [m1]; split <;> assumption) vhi).step ?_
  intro m _ _ _ ⟨_, hm, lm, em⟩
  rw [elo'] at em
  refine (mulL_bwp z o m (by omega) (by omega) (by omega) hm (by omega)).step ?_
  intro xm _ _ _ ⟨_, hxm, lxm, exm⟩
  refine (mulL_bwp z o d.1 (by omega) (by omega) (by omega) (hd.mono (by omega)) (by omega)).step ?_
  intro ld _ _ _ ⟨_, hld, lld, eld⟩
  rw [z, toNat0, Nat.add_zero] at exm eld
  obtain ⟨l0, l1, l2, rfl⟩ := len3 (lld.trans (by rw [ld_]; rfl))
  have hl0 := hld.head
  have hl1 := hld.tail.head
  have hl2 := hld.tail.tail.head
  simp only [List.getD_cons_zero, List.getD_cons_succ]
  bstep u top
  bstep u l1lim
  have ey : val V [zero, l0, l1, zero] = 18446744073709551616 * ((V l0.id).toNat + 18446744073709551616 * (V l1.id).toNat) := by
    simp only [val_cons, val_nil, z, toNat0]; omega
  have eld : (V liq.id).toNat * val V d.1 = (V l0.id).toNat + 18446744073709551616 * (V l1.id).toNat := by
    rw [← eld]; simp only [val_cons, val_nil, top, z, toNat0]; omega
  have hy : ∀ {k : Nat}, n ≤ k → l0.id < k → l1.id < k → Below [zero, l0, l1, zero] k := fun a b c =>
    .cons (by omega) (.cons b (.cons c (.cons (by omega) .nil)))
  have ly : xm.length = [zero, l0, l1, zero].length := by rw [lxm, lm]; rfl
  refine (muxL_bwp xm [zero, l0, l1, zero] (by omega) (hxm.mono (by omega)) (hy (by omega) (by omega) (by omega)) ly).step ?_
  intro big _ _ _ ⟨_, hbig, lbig, ebig⟩
  have ebig := muxL_val bs ebig
  refine (muxL_bwp [zero, l0, l1, zero] xm (by omega) (hy (by omega) (by omega) (by omega)) (hxm.mono (by omega)) ly.symm).step ?_
  intro small _ _ _ ⟨_, hsmall, lsmall, esmall⟩
  have esmall := muxL_val bs esmall
  refine (subL_bwp z o big small (by omega) (by omega) (hbig.mono (by omega)) hsmall (by omega) (by rw [z]; decide)
    (by rw [lbig, lsmall, ly])).step ?_
  intro e _ _ _ ⟨_, ⟨he, _⟩, le_, _, ee⟩
  bstep u no₂
  rw [no₂, z, toNat0, Nat.mul_zero, Nat.add_zero, Nat.add_zero] at ee
  simp only [List.take_succ_cons, List.take_zero]
  refine (mulL_bwp z o [c0, c1] (by omega) (by omega) (by omega) (hcur.mono (by omega)) (by omega)).step ?_
  intro rc _ _ _ ⟨_, hrc, lrc, erc⟩
  refine (addL_bwp z o [zero, liq, zero] rc (by omega) (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega) .nil))) hrc (by omega)
    (by rw [z]; decide) (by rw [lrc]; rfl)).step ?_
  intro at_ _ _ _ ⟨_, ⟨hat, _⟩, lat, cat, eat⟩
  rw [z, toNat0, Nat.add_zero] at erc eat
  have eat : val V at_.1 = 18446744073709551616 * (V liq.id).toNat + (V rem.id).toNat * val V [c0, c1] := by
    have b : (V rem.id).toNat * val V [c0, c1] < 18446744073709551616 * 79228162514264337593543950336 := mul_lt (V rem.id).isLt vc
    have := (V liq.id).isLt
    rw [erc] at eat
    have e3 : 18446744073709551616 ^ [zero, liq, zero].length = 6277101735386680763835789423207666416102355444464034512896 := by
      simp only [List.length_cons, List.length_nil]
    rw [e3, val_cons, val_cons, val_cons, val_nil, z, toNat0] at eat
    generalize (V rem.id).toNat * val V [c0, c1] = k at *
    omega
  bstep stay s1
  bstep price s2
  rw [s1, ec, es', mask_not, maskOf_and_val'] at s2
  refine (muxL_bwp at_.1 m (by omega) (hat.mono (by omega)) (hm.mono (by omega)) (by rw [lat, lm]; rfl)).step ?_
  intro bound _ _ _ ⟨_, hb, lb, eb⟩
  have eb := muxL_val (b := sb && !cb) (by rw [s2, maskOf_getLsbD_zero]) eb
  have top0 : val V (bound ++ [zero]) = val V bound := by
    obtain ⟨p, q, r, rfl⟩ := len3 (lb.trans (by rw [lat]; rfl))
    simp only [List.cons_append, List.nil_append, val_cons, val_nil, z, toNat0]
  refine (ltL_bwp z o (by omega) (by omega) (he.mono (by omega))
    (fun w hw => by
      rcases List.mem_append.1 hw with h | h
      · exact hb w h
      · rw [List.mem_singleton.1 h]; omega)
    (by rw [le_, lbig, lxm, lm, List.length_append, lb, lat]; rfl)).step ?_
  intro ok _ _ _ ⟨_, _, eok⟩
  bstep u okk
  rw [eok, maskOf_getLsbD_zero, decide_eq_true_eq, top0, eb] at okk
  bstep some_ s3
  bstep up s4
  bstep above s5
  bstep din s6
  bstep dout s7
  refine (SemBWP.of_semWP (wp_requireLeW (by wlt) (by wlt))).step ?_
  intro _ _ _ _ ⟨_, _, r1⟩
  have r1 := r1 rfl
  bstep u r2
  bstep all s8
  bstep ok₁ s9
  bstep u r3
  bstep neg s10
  bone (wp_ltW (by wlt) (by wlt)) with near s11
  bstep ok₂ s12
  bstep ok₃ s13
  bstep u r4
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, by rw [el] at r2; exact r2, (V l0.id).toNat, (V l1.id).toNat, val V e.1, ?_⟩
  rw [el] at l1lim
  have l1lim : (V l1.id).toNat < 4611686018427387904 := l1lim
  rw [s3, maskOf_getLsbD_zero, o, z] at s4
  have s5 : (V above.id).toNat = (V l1.id).toNat + if (V l0.id).toNat = 0 then 0 else 1 := by
    rw [s5, s4, BitVec.toNat_add]
    by_cases q : (V l0.id).toNat = 0
    · have : ¬ (V l0.id ≠ 0#64) := fun h => word_ne_zero.1 h q
      simp only [this, decide_false, Bool.false_eq_true, ite_false, q, ite_true, toNat0]; omega
    · have : V l0.id ≠ 0#64 := word_ne_zero.2 q
      simp only [this, q, ne_eq, not_false_eq_true, decide_true, ite_true, ite_false, toNat1]; omega
  rw [bs] at s6 s7
  rw [s9, ec, s8, maskOf_or_val, maskOf_getLsbD_zero, Bool.or_eq_true, decide_eq_true_eq] at r3
  rw [s13, s12, s11, s10, es', ec, z, maskOf_or_val, maskOf_or_val, maskOf_getLsbD_zero, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    BitVec.toNat_sub, toNat0, Nat.add_zero] at r4
  rw [em] at okk exm
  rw [exm, ey] at ebig esmall
  rw [eat] at okk
  have w0 := (V l0.id).isLt
  constructor
  · intro h; subst h; simp only [ite_true] at ehi elo; rw [ehi, elo] at ed; omega
  · intro h; subst h; simp only [Bool.false_eq_true, ite_false] at ehi elo; rw [ehi, elo] at ed; omega
  · show _ = (V l0.id).toNat + 18446744073709551616 * (V l1.id).toNat
    rw [← eld]; congr 1
    cases sb <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ehi elo ⊢ <;> rw [ehi, elo] at ed <;> omega
  · exact w0
  · cases sb <;> simp only [Bool.false_eq_true, ite_false, ite_true] at ehi elo ebig esmall ⊢ <;> rw [ebig, esmall] at ee
    · rw [elo, ehi, Nat.mul_comm (val V [c0, c1])] at ee; exact ee
    · rw [elo, ehi, Nat.mul_comm (val V [n0, n1])] at ee; exact ee
  · cases sb <;> simp only [Bool.false_eq_true, ite_false, ite_true, Bool.false_and] at ehi elo okk ⊢
    · rw [elo, ehi, Nat.mul_comm (val V [c0, c1])] at okk; exact okk
    · rw [elo, ehi, Nat.mul_comm (val V [n0, n1])] at okk; exact okk
  · rw [s6]; cases sb
    · simp only [Bool.false_eq_true, ite_false]; exact s5
    · rfl
  · rw [s7]; cases sb <;> rfl
  · exact r1
  · intro h; subst h; rcases r3 with h | h
    · cases h
    · rw [h]
  · intro h h'; subst h h'
    rcases r4 with (h | h) | h
    · cases h
    · cases h
    · exact h
end

#assert_std_axioms mul2_bwp moveM_bwp

end PanZk.Zkvm.ProofFission.Clmm
