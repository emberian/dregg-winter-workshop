-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram

/-!
# Words of the machine as four wires

A word of the verifier machine is a number, and in a lane four words of 64 bits (`Dg.nat`). The fragments here compute on those what the machine computes
on numbers: a number written in a program, a sum that stays a word, equality, the 64-bit unit, and what comes in and goes out by a signed amount.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState
open PanZk.ZkLean.AgileVerifier (bitsVal alu64 op64)
open PanZk.ZkLean.VaultFloor (Bits)

set_option autoImplicit false

/-! ## Numbers -/

theorem cellOf_nat (x : Dg) : cellOf x.nat = x := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  have hc := x.c.isLt
  have hd := x.d.isLt
  apply Dg.ext <;> apply BitVec.eq_of_toNat_eq <;> simp only [cellOf, Dg.nat, BitVec.toNat_ofNat, Nat.reducePow] at * <;> omega

theorem Dg.nat_lt_two_pow (x : Dg) : x.nat < 2 ^ 256 := by
  have ha := x.a.isLt
  have hb := x.b.isLt
  have hc := x.c.isLt
  have hd := x.d.isLt
  simp only [Dg.nat, Nat.reducePow] at *
  omega

theorem nat_inj {x y : Dg} (h : x.nat = y.nat) : x = y := by
  rw [← cellOf_nat x, ← cellOf_nat y, h]

theorem nat_word (w : Word) : (⟨w, 0#64, 0#64, 0#64⟩ : Dg).nat = w.toNat := by
  simp [Dg.nat]

theorem nat_zero : Dg.zero.nat = 0 := nat_word 0#64

/-- The low word of a word of the machine. -/
theorem nat_low (x : Dg) : x.a.toNat = x.nat % 2 ^ 64 := by
  have ha := x.a.isLt
  simp only [Dg.nat, Nat.reducePow] at *
  omega

theorem ofNat_nat (x : Dg) : BitVec.ofNat 64 x.nat = x.a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, ← nat_low]

/-- A word of the machine is below a word of 64 bits when its three high words are zero and its low word is below. -/
theorem below_iff (x : Dg) (n : Word) : (x.b ||| x.c ||| x.d = 0#64 ∧ x.a.toNat < n.toNat) ↔ x.nat < n.toNat := by
  have hn := n.isLt
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, ← BitVec.toNat_inj, ← BitVec.toNat_inj, ← BitVec.toNat_inj]
  simp only [Dg.nat, BitVec.toNat_ofNat, Nat.reducePow, Nat.zero_mod] at *
  omega

/-- The number whose limbs are those of a number of 256 bits. -/
theorem nat_cellOf {m : Nat} (h : m < 2 ^ 256) : (cellOf m).nat = m := by
  simp only [cellOf, Dg.nat, BitVec.toNat_ofNat, Nat.reducePow] at *
  omega

private theorem limb_nat {x y k : Word} (hk : k.toNat ≤ 1) :
    ((if (decide ((x + y).toNat < x.toNat) || decide ((x + y + k).toNat < (x + y).toNat)) = true then 1#64 else 0#64 : Word)).toNat ≤ 1 ∧
    (x + y + k).toNat + 2 ^ 64 * ((if (decide ((x + y).toNat < x.toNat) || decide ((x + y + k).toNat < (x + y).toNat)) = true then 1#64 else 0#64 : Word)).toNat =
      x.toNat + y.toNat + k.toNat := by
  have hx := x.isLt
  have hy := y.isLt
  simp only [Bool.or_eq_true, decide_eq_true_eq, BitVec.toNat_add, Nat.reducePow] at *
  split
  · next h => rw [show (1#64).toNat = 1 from rfl]; omega
  · next h => rw [show (0#64).toNat = 0 from rfl]; omega

private theorem top_bit (d : Word) : (d >>> (63 : UInt8).toNat).getLsbD 0 = d.msb := by
  rw [show (63 : UInt8).toNat = 63 from rfl, BitVec.getLsbD_ushiftRight, BitVec.msb_eq_getLsbD_last]

private theorem sum_nat {a b c d xa xb xc xd ya yb yc yd k0 k1 k2 k3 : Nat} (h0 : a + 2 ^ 64 * k0 = xa + ya + 0) (h1 : b + 2 ^ 64 * k1 = xb + yb + k0)
    (h2 : c + 2 ^ 64 * k2 = xc + yc + k1) (h3 : d + 2 ^ 64 * k3 = xd + yd + k2) (z : k3 = 0) :
    a + 2 ^ 64 * (b + 2 ^ 64 * (c + 2 ^ 64 * d)) =
      xa + 2 ^ 64 * (xb + 2 ^ 64 * (xc + 2 ^ 64 * xd)) + (ya + 2 ^ 64 * (yb + 2 ^ 64 * (yc + 2 ^ 64 * yd))) := by
  simp only [Nat.reducePow] at *
  omega

/-- The book's hash of the numbers of an asked block is the number of its digest. -/
theorem bookH_cell {H : Comp} {Q : Asked} {x y : Dg} (q : Q x y) : bookH H Q x.nat y.nat = (H x y).nat := by
  unfold bookH
  rw [ite_eq_left ⟨Dg.nat_lt_two_pow x, Dg.nat_lt_two_pow y, by rw [cellOf_nat, cellOf_nat]; exact q⟩, cellOf_nat, cellOf_nat]

/-! ## What a lane is given -/

/-- The wires of a program's lane are defined before index `n`, and its constants are zero and one. -/
structure PEnv.Ok (e : PEnv) (V : Nat → Word) (n : Nat) : Prop where
  tb : e.tb.id < n
  hp : e.hp.id < n
  zero : e.zero.id < n
  one : e.one.id < n
  vz : V e.zero.id = 0#64
  vo : V e.one.id = 1#64

theorem PEnv.Ok.mono {e : PEnv} {V : Nat → Word} {n m : Nat} (h : e.Ok V n) (l : n ≤ m) : e.Ok V m :=
  ⟨Nat.lt_of_lt_of_le h.tb l, Nat.lt_of_lt_of_le h.hp l, Nat.lt_of_lt_of_le h.zero l, Nat.lt_of_lt_of_le h.one l, h.vz, h.vo⟩

theorem PEnv.Ok.z {e : PEnv} {V : Nat → Word} {n : Nat} (h : e.Ok V n) : e.z.Lt n ∧ e.z.v V = Dg.zero :=
  ⟨⟨h.zero, h.zero, h.zero, h.zero⟩, by simp only [PEnv.z, DW.v, h.vz]; rfl⟩

/-! ## Fragments -/

section
variable {mem : Heap} {sponge : SpongeRel} {CallOk : SRec → Prop} {V : Nat → Word} {g : W .mask} {gVal : Bool} {n : Nat} {es : ESt}

theorem trapM_bwp : SemBWP mem sponge CallOk V g gVal n es trapM (fun _ n' _ => n ≤ n' ∧ (gVal = true → False)) := by
  unfold trapM
  refine (SemBWP.of_semWP wp_falseW).step ?_
  intro f _ _ _ ⟨_, _, _, hf⟩
  refine (SemBWP.of_semWP (wp_requireW (by omega))).weaken ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine ⟨by omega, fun t => ?_⟩
  have h := h t
  rw [hf, maskOf_getLsbD_zero] at h
  exact Bool.false_ne_true h

theorem litM_bwp (b : Bits) :
    SemBWP mem sponge CallOk V g gVal n es (litM b) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧ (gVal = true → (o.v V).nat = bitsVal b)) := by
  unfold litM
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro a _ _ _ ⟨_, _, _, ha⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro b' _ _ _ ⟨_, _, _, hb⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro c _ _ _ ⟨_, _, _, hc⟩
  refine (SemBWP.of_semWP (wp_constW _)).step ?_
  intro d _ _ _ ⟨_, _, _, hd⟩
  split
  · next h =>
    refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun _ => ?_⟩
    have e : DW.v V ⟨a, b', c, d⟩ = cellOf (bitsVal b) := Dg.ext ha hb hc hd
    rw [e, nat_cellOf h]
  · refine trapM_bwp.step ?_
    intro _ _ _ _ ⟨_, h⟩
    exact .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun t => (h t).elim⟩

/-- A word and a carry of zero or one, added to a word: the sum is the word left and a carry of zero or one. -/
theorem limbM_bwp {x y k zero one : W .u64} (hx : x.id < n) (hy : y.id < n) (hk : k.id < n) (h0 : zero.id < n) (h1 : one.id < n)
    (v0 : V zero.id = 0#64) (v1 : V one.id = 1#64) (vk : (V k.id).toNat ≤ 1) :
    SemBWP mem sponge CallOk V g gVal n es (limbM x y k zero one) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧ (V o.2.id).toNat ≤ 1 ∧
      (V o.1.id).toNat + 2 ^ 64 * (V o.2.id).toNat = (V x.id).toNat + (V y.id).toNat + (V k.id).toNat) := by
  unfold limbM
  bstep s e1
  bstep c e2
  bstep t e3
  bstep c' e4
  bstep o e5
  bstep k' e6
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_⟩
  rw [e5, e4, e3, e2, e1, maskOf_or_maskOf, maskOf_getLsbD_zero, v0, v1] at e6
  rw [e1] at e3
  dsimp only
  rw [e6, e3]
  exact limb_nat vk

theorem add256M_bwp {e : PEnv} (he : e.Ok V n) {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (add256M e x y) (fun o n' _ => n ≤ n' ∧ o.Lt n' ∧
      (gVal = true → (o.v V).nat = (x.v V).nat + (y.v V).nat)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  have hz := he.zero
  have ho := he.one
  unfold add256M
  refine (limbM_bwp (by omega) (by omega) (by omega) (by omega) (by omega) he.vz he.vo (by rw [he.vz]; decide)).step ?_
  intro ⟨a, k₀⟩ _ _ _ ⟨_, ⟨ba, _⟩, c₀, s₀⟩
  dsimp only at *
  refine (limbM_bwp (by omega) (by omega) (by omega) (by omega) (by omega) he.vz he.vo c₀).step ?_
  intro ⟨b, k₁⟩ _ _ _ ⟨_, ⟨bb, _⟩, c₁, s₁⟩
  dsimp only at *
  refine (limbM_bwp (by omega) (by omega) (by omega) (by omega) (by omega) he.vz he.vo c₁).step ?_
  intro ⟨c, k₂⟩ _ _ _ ⟨_, ⟨bc, _⟩, c₂, s₂⟩
  dsimp only at *
  refine (limbM_bwp (by omega) (by omega) (by omega) (by omega) (by omega) he.vz he.vo c₂).step ?_
  intro ⟨d, k₃⟩ _ _ _ ⟨_, ⟨bd, _⟩, c₃, s₃⟩
  dsimp only at *
  refine (SemBWP.of_semWP (wp_requireEqW (by omega) (by omega))).step ?_
  intro _ _ _ _ ⟨_, _, h⟩
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt, by wlt, by wlt⟩, fun t => ?_⟩
  have h := h t
  rw [he.vz] at h s₀
  exact sum_nat s₀ s₁ s₂ s₃ (by rw [h]; rfl)

theorem eqD_bwp {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (eqD x y) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧ (V o.id).getLsbD 0 = decide (x.v V = y.v V)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  unfold eqD
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro a _ _ _ ⟨_, _, _, ha⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro b _ _ _ ⟨_, _, _, hb⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro c _ _ _ ⟨_, _, _, hc⟩
  refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
  intro d _ _ _ ⟨_, _, _, hd⟩
  bstep e he
  bstep f hf
  bstep o ho
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).weaken ?_
  intro r _ _ _ ⟨_, hr, _, h⟩
  refine ⟨by omega, hr, ?_⟩
  rw [h, maskOf_getLsbD_zero, ho, he, hf, ha, hb, hc, hd]
  apply decide_eq_decide.2
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff,
    BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff]
  simp only [DW.v, Dg.mk.injEq, and_assoc]

theorem belowM_bwp {x : DW} {w : W .u64} (hx : x.Lt n) (hw : w.id < n) :
    SemBWP mem sponge CallOk V g gVal n es (belowM x w) (fun o n' _ => n ≤ n' ∧ o.id < n' ∧
      (V o.id).getLsbD 0 = decide ((x.v V).nat < (V w.id).toNat)) := by
  obtain ⟨_, _, _, _⟩ := hx
  unfold belowM
  bstep e he
  bstep f hf
  refine (SemBWP.of_semWP (wp_isZeroW (by omega))).step ?_
  intro h _ _ _ ⟨_, _, _, hh⟩
  bstep l hl
  refine (SemBWP.of_semWP (wp_andW (by omega) (by omega))).weaken ?_
  intro r _ _ _ ⟨_, hr, _, hv⟩
  refine ⟨by omega, hr, ?_⟩
  rw [hv, hh, hl, hf, he, maskOf_and, maskOf_getLsbD_zero, ← Bool.decide_and]
  exact decide_eq_decide.2 (below_iff (x.v V) (V w.id))

private theorem word_nat {e : PEnv} (vz : V e.zero.id = 0#64) (r : W .u64) : ((e.word r).v V).nat = (V r.id).toNat := by
  simp only [PEnv.word, DW.v, vz]
  exact nat_word _

private theorem alu_nat (o : Nat) (x y : Dg) : alu64 o x.nat y.nat = (op64 o x.a y.a).toNat := by
  rw [alu64, ofNat_nat, ofNat_nat]

private theorem op64_high {o : Nat} (h : 12 < o) (a b : Word) : op64 o a b = 0#64 := by
  unfold op64
  split <;> first | rfl | omega

theorem aluM_bwp {e : PEnv} (he : e.Ok V n) (o : Nat) {x y : DW} (hx : x.Lt n) (hy : y.Lt n) :
    SemBWP mem sponge CallOk V g gVal n es (aluM e o x y) (fun r n' _ => n ≤ n' ∧ r.Lt n' ∧
      (gVal = true → (r.v V).nat = alu64 o (x.v V).nat (y.v V).nat)) := by
  obtain ⟨_, _, _, _⟩ := hx
  obtain ⟨_, _, _, _⟩ := hy
  have hz := he.zero
  have ho := he.one
  have low : ∀ {r : W .u64} {m : Nat}, r.id < m → n ≤ m → (e.word r).Lt m := fun h l =>
    ⟨h, Nat.lt_of_lt_of_le hz l, Nat.lt_of_lt_of_le hz l, Nat.lt_of_lt_of_le hz l⟩
  rw [alu_nat]
  unfold aluM
  split
  · next h =>
    subst h
    bstep r hr
    refine .pure fun _ _ _ => ⟨by omega, low (by omega) (by omega), fun _ => ?_⟩
    rw [word_nat he.vz, hr]; rfl
  split
  · next h =>
    subst h
    bstep r hr
    refine .pure fun _ _ _ => ⟨by omega, low (by omega) (by omega), fun _ => ?_⟩
    rw [word_nat he.vz, hr]; rfl
  split
  · next h =>
    subst h
    bstep m hm
    bstep r hr
    refine .pure fun _ _ _ => ⟨by omega, low (by omega) (by omega), fun _ => ?_⟩
    rw [word_nat he.vz, hr, hm, maskOf_getLsbD_zero, he.vz, he.vo]
    simp only [decide_eq_true_eq]
    rfl
  split
  · next h =>
    subst h
    refine (SemBWP.of_semWP (wp_xorW (by omega) (by omega))).step ?_
    intro r _ _ _ ⟨_, _, _, hr⟩
    refine .pure fun _ _ _ => ⟨by omega, low (by omega) (by omega), fun _ => ?_⟩
    rw [word_nat he.vz, hr]; rfl
  split
  · next h =>
    subst h
    bstep r hr
    refine .pure fun _ _ _ => ⟨by omega, low (by omega) (by omega), fun _ => ?_⟩
    rw [word_nat he.vz, hr]; rfl
  split
  · next h =>
    subst h
    bstep r hr
    refine .pure fun _ _ _ => ⟨by omega, low (by omega) (by omega), fun _ => ?_⟩
    rw [word_nat he.vz, hr]; rfl
  split
  · next h =>
    refine .pure fun _ _ _ => ⟨by omega, he.z.1, fun _ => ?_⟩
    rw [op64_high h, he.z.2, nat_zero]; rfl
  · refine trapM_bwp.step ?_
    intro _ _ _ _ ⟨l, h⟩
    exact .pure fun _ _ _ => ⟨l, he.z.1.mono l, fun t => (h t).elim⟩

theorem flowsM_bwp {d zero : W .u64} (hd : d.id < n) (h0 : zero.id < n) (v0 : V zero.id = 0#64) :
    SemBWP mem sponge CallOk V g gVal n es (flowsM d zero) (fun o n' _ => n ≤ n' ∧ (o.1.id < n' ∧ o.2.id < n') ∧
      V o.1.id = flowIn (V d.id) ∧ V o.2.id = flowOut (V d.id)) := by
  unfold flowsM
  bstep s e1
  bstep neg e2
  bstep inn e3
  bstep m e4
  bstep out e5
  refine .pure fun _ _ _ => ⟨by omega, ⟨by wlt, by wlt⟩, ?_, ?_⟩
  · dsimp only
    rw [e3, e2, maskOf_getLsbD_zero, e1, top_bit, v0]; rfl
  · dsimp only
    rw [e5, e2, maskOf_getLsbD_zero, e1, top_bit, e4, v0]; rfl

end

#assert_std_axioms cellOf_nat Dg.nat_lt_two_pow nat_inj nat_word nat_low ofNat_nat below_iff trapM_bwp litM_bwp limbM_bwp add256M_bwp eqD_bwp belowM_bwp
  aluM_bwp flowsM_bwp

end PanZk.Zkvm.SolanaSquared.Book
