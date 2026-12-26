-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.WRegionSlab

/-!
# `Dsig.Compiler.SlabChecked`: arithmetic that can fail, on the builder of `WRegionSlab`

Each operation returns the form of its result, a form that is 0 exactly when the operation is defined (`Tries`), and the
state after its rows. The rows have a witness for all operands, so a caller that compiles a branch asks for the second
form to be 0 only where the branch is taken (`disjoint`).

* `addC`, `subC`: the sum and the difference when they are words. The test is the carry word the result is a form of.
* `mulC`: the product when it is a word; the test is its high half.
* `quotC`: the quotient or the remainder, undefined for a zero divisor.

`Dsig.Compiler.SlabWide` has the quotient of a product, which needs both of its halves.
-/

namespace Dsig.Compiler.WRegion.Slab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl

set_option autoImplicit false

variable {D : List ShoutTableDecl} {s s1 s2 : St}

/-- `r.1` holds what `f` gives, and `r.2.1` is 0 exactly when it gives something. -/
structure Tries (D : List ShoutTableDecl) (s : St) (r : SlabLin × SlabLin × St) (f : Wit → Option (BitVec 64)) : Prop where
  ext : Ext D s r.2.2 (fun _ => True) fun w => (r.2.1.eval w = 0#64 ↔ (f w).isSome = true) ∧ ∀ v, f w = some v → r.1.eval w = v
  value : r.1.Bounded r.2.2.next
  bad : r.2.1.Bounded r.2.2.next

/-- A result with a test, from what a step says of both. -/
theorem Tries.of {r : SlabLin × SlabLin × St} {f : Wit → Option (BitVec 64)} {Q : Wit → Prop} {p : Wit → Prop} {v : Wit → BitVec 64}
    [∀ w, Decidable (p w)] (h : Ext D s r.2.2 (fun _ => True) Q) (hv : r.1.Bounded r.2.2.next) (hb : r.2.1.Bounded r.2.2.next)
    (hf : ∀ w, f w = if p w then some (v w) else none) (h1 : ∀ w, Q w → (r.2.1.eval w = 0#64 ↔ p w))
    (h2 : ∀ w, Q w → p w → r.1.eval w = v w) : Tries D s r f := by
  refine ⟨h.weaken (fun _ _ h => h) fun w _ q => ?_, hv, hb⟩
  rw [hf w]
  by_cases c : p w
  · rw [ite_eq_left c]
    exact ⟨⟨fun _ => rfl, fun _ => (h1 w q).mpr c⟩, fun x e => (h2 w q c).trans (Option.some.inj e)⟩
  · rw [ite_eq_right c]
    exact ⟨⟨fun e => absurd ((h1 w q).mp e) c, fun e => nomatch e⟩, fun x e => nomatch e⟩

/-- Constant operands. -/
def known (v : Option (BitVec 64)) (s : St) : SlabLin × SlabLin × St :=
  match v with
  | some v => (SlabLin.const v, SlabLin.zero, s)
  | none => (SlabLin.zero, SlabLin.const ones, s)

theorem known_tries (hi : s.Inv D) {v : Option (BitVec 64)} {f : Wit → Option (BitVec 64)} (h : ∀ w, f w = v) : Tries D s (known v s) f := by
  cases v with
  | some v =>
    exact ⟨Ext.refl hi fun w _ => by
      rw [h w]; exact ⟨⟨fun _ => rfl, fun _ => eval_zero w⟩, fun x e => (eval_const w v).trans (Option.some.inj e)⟩, bounded_const _ _, bounded_zero _⟩
  | none =>
    exact ⟨Ext.refl hi fun w _ => by
      rw [h w]; exact ⟨⟨fun e => absurd e (by rw [known, eval_const]; decide), fun e => nomatch e⟩, fun x e => nomatch e⟩, bounded_zero _, bounded_const _ _⟩

theorem shr63_zero (x : BitVec 64) : x >>> 63 = 0#64 ↔ x.getLsbD 63 = false := by
  constructor
  · intro h
    have := SlabDiv.top_toNat x
    rw [h] at this
    cases e : x.getLsbD 63
    · rfl
    · rw [e] at this; cases this
  · intro h
    exact BitVec.eq_of_toNat_eq (by rw [SlabDiv.top_toNat, h]; rfl)

theorem srl63_bit (x : BitVec 64) : x >>> 63 = bit (x.getLsbD 63) := by
  apply BitVec.eq_of_toNat_eq
  rw [SlabDiv.top_toNat]
  cases x.getLsbD 63 <;> rfl

theorem bit_eq_one (b : Bool) : bit b = 1#64 ↔ b = true := by cases b <;> decide

/-! ## Sums and differences -/

def addC (x y : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  match const? x, const? y with
  | some a, some b => known (if a.toNat + b.toNat < 2 ^ 64 then some (a + b) else none) s
  | _, _ =>
    if const? x = some 0#64 then (y, SlabLin.zero, s) else if const? y = some 0#64 then (x, SlabLin.zero, s) else
    let c := carry x y false s
    let v := tidy (sumF x y false c.1) c.2
    (v.1, sr63 c.1, v.2)

theorem addC_tries (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Tries D s (addC x y s) fun w => if (x.eval w).toNat + (y.eval w).toNat < 2 ^ 64 then some (x.eval w + y.eval w) else none := by
  unfold addC
  split
  · rename_i a b ha hb
    exact known_tries hi fun w => by rw [const?_eval ha, const?_eval hb]
  dsimp only
  split
  · rename_i h
    refine .of (p := fun w => (x.eval w).toNat + (y.eval w).toNat < 2 ^ 64) (Q := fun _ => True) (Ext.refl hi fun _ _ => trivial) hy (bounded_zero _) (fun _ => rfl) (fun w _ => ?_) fun w _ _ => ?_
    · rw [const?_eval h, eval_zero]; have := (y.eval w).isLt; simp; omega
    · rw [const?_eval h, BitVec.zero_add]
  split
  · rename_i h
    refine .of (p := fun w => (x.eval w).toNat + (y.eval w).toNat < 2 ^ 64) (Q := fun _ => True) (Ext.refl hi fun _ _ => trivial) hx (bounded_zero _) (fun _ => rfl) (fun w _ => ?_) fun w _ _ => ?_
    · rw [const?_eval h, eval_zero]; have := (x.eval w).isLt; simp; omega
    · rw [const?_eval h, BitVec.add_zero]
  obtain ⟨h1, h2⟩ := carry_ext hD hi hx hy false
  obtain ⟨h3, h4⟩ := tidy_yields hD h1.inv (e := sumF x y false (carry x y false s).1)
    (bounded_xorF (bounded_xorF (lin_bounded_mono hx h1.le) (lin_bounded_mono hy h1.le)) (bounded_xor (bounded_shift h2 _) (bounded_const _ _)))
  refine .of (p := fun w => (x.eval w).toNat + (y.eval w).toNat < 2 ^ 64) (h1.andThen h3 fun w a b => And.intro a b) h4
    (bounded_shift (Nat.lt_of_lt_of_le h2 h3.le) _) (fun _ => rfl) (fun w q => ?_) fun w q _ => ?_
  · rw [eval_sr63, shr63_zero, q.1.top, decide_eq_false_iff_not, Bool.toNat_false]; omega
  · exact q.2.trans ((sumF_eval q.1).trans (BitVec.add_zero _))

def subC (x y : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  match const? x, const? y with
  | some a, some b => known (if b.toNat ≤ a.toNat then some (a - b) else none) s
  | _, _ =>
    if const? y = some 0#64 then (x, SlabLin.zero, s) else
    let c := carry x y.not true s
    let v := tidy (sumF x y.not true c.1) c.2
    (v.1, (sr63 c.1).xor (SlabLin.const 1#64), v.2)

theorem subC_tries (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Tries D s (subC x y s) fun w => if (y.eval w).toNat ≤ (x.eval w).toNat then some (x.eval w - y.eval w) else none := by
  unfold subC
  split
  · rename_i a b ha hb
    exact known_tries hi fun w => by rw [const?_eval ha, const?_eval hb]
  dsimp only
  split
  · rename_i h
    refine .of (p := fun w => (y.eval w).toNat ≤ (x.eval w).toNat) (Q := fun _ => True) (Ext.refl hi fun _ _ => trivial) hx (bounded_zero _) (fun _ => rfl) (fun w _ => ?_) fun w _ _ => ?_
    · rw [const?_eval h, eval_zero]; simp
    · rw [const?_eval h, BitVec.sub_zero]
  obtain ⟨h1, h2⟩ := carry_ext hD hi hx (bounded_not hy) true
  obtain ⟨h3, h4⟩ := tidy_yields hD h1.inv (e := sumF x y.not true (carry x y.not true s).1)
    (bounded_xorF (bounded_xorF (lin_bounded_mono hx h1.le) (lin_bounded_mono (bounded_not hy) h1.le)) (bounded_xor (bounded_shift h2 _) (bounded_const _ _)))
  refine .of (p := fun w => (y.eval w).toNat ≤ (x.eval w).toNat) (h1.andThen h3 fun w a b => And.intro a b) h4
    (bounded_xor (bounded_shift (Nat.lt_of_lt_of_le h2 h3.le) _) (bounded_const _ _)) (fun _ => rfl) (fun w q => ?_) fun w q _ => ?_
  · rw [eval_xor, eval_sr63, eval_const, BitVec.xor_eq_zero_iff, srl63_bit, q.1.top, bit_eq_one, decide_eq_true_eq, eval_not,
      BitVec.toNat_not, Bool.toNat_true]
    have := (y.eval w).isLt; have := (x.eval w).isLt
    omega
  · refine q.2.trans ((sumF_eval q.1).trans ?_)
    rw [eval_not, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl

/-! ## Products -/

/-- The words of the low and the high half of the product. -/
def mulWide (x y : SlabLin) (s : St) : Nat × Nat × St :=
  let r := (mulWord x y s).2
  (r.next - 2, r.next - 1, r)

theorem mulWide_ext (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Ext D s (mulWide x y s).2.2 (fun _ => True) (fun w => (x.eval w).toNat * (y.eval w).toNat =
        (w (mulWide x y s).1).toNat + 2 ^ 64 * (w (mulWide x y s).2.1).toNat) ∧
      (mulWide x y s).1 < (mulWide x y s).2.2.next ∧ (mulWide x y s).2.1 < (mulWide x y s).2.2.next := by
  obtain ⟨h, _⟩ := mulWord_yields hD hi hx hy
  obtain ⟨h1, h2⟩ := commit_ext hD hi hx
  obtain ⟨h3, h4⟩ := commit_ext hD h1.inv (lin_bounded_mono hy h1.le)
  have pos : 2 ≤ (mulWord x y s).2.next := by simp only [mulWord]; omega
  refine ⟨{ h with sound := fun w hw => ?_ }, by simp only [mulWide]; omega, by simp only [mulWide]; omega⟩
  have hb : (commit y (commit x s).2).2.Sat D w := ⟨hw.rows, fun r hr => hw.muls r (List.mem_cons_of_mem _ hr), hw.reads⟩
  have e := hw.muls _ List.mem_cons_self
  simp only [SlabMul64Row.Sat, eval_word] at e
  rw [h1.sound w (h3.back hb), h3.sound w hb] at e
  exact e

def mulC (x y : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  let wide := let r := mulWide x y s; (SlabLin.word r.1, SlabLin.word r.2.1, r.2.2)
  let by_ := fun (c : BitVec 64) (y : SlabLin) =>
    if c = 0#64 then (SlabLin.zero, SlabLin.zero, s) else
    match Opt.log2? c with
    | some k =>
      if k = 0 then (y, SlabLin.zero, s) else
      let v := shiftF (.sll (UInt8.ofNat k)) y s
      let b := shiftF (.srl (UInt8.ofNat (64 - k))) y v.2
      (v.1, b.1, b.2)
    | none => wide
  match const? x, const? y with
  | some a, some b => known (if a.toNat * b.toNat < 2 ^ 64 then some (a * b) else none) s
  | some a, none => by_ a y
  | none, some b => by_ b x
  | none, none => wide

theorem mul_high {y : BitVec 64} {k : Nat} (hk : k < 64) : y >>> (64 - k) = 0#64 ↔ y.toNat * 2 ^ k < 2 ^ 64 := by
  have e : 2 ^ (64 - k) * 2 ^ k = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; omega
  have hp := Nat.two_pow_pos k
  rw [← e, Nat.mul_lt_mul_right hp]
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero, Nat.div_eq_zero_iff] at this
    exact this.resolve_left (Nat.ne_of_gt (Nat.two_pow_pos _))
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_zero]
    exact Nat.div_eq_of_lt h

theorem mulC_tries (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Tries D s (mulC x y s) fun w => if (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64 then some (x.eval w * y.eval w) else none := by
  have wide : Tries D s (SlabLin.word (mulWide x y s).1, SlabLin.word (mulWide x y s).2.1, (mulWide x y s).2.2)
      fun w => if (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64 then some (x.eval w * y.eval w) else none := by
    obtain ⟨h1, h2, h3⟩ := mulWide_ext hD hi hx hy
    refine .of (p := fun w => (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64) h1 (bounded_word h2) (bounded_word h3) (fun _ => rfl)
      (fun w q => ?_) fun w q c => ?_
    · have := (w (mulWide x y s).1).isLt
      rw [eval_word, q, ← BitVec.toNat_inj, BitVec.toNat_zero]; omega
    · apply BitVec.eq_of_toNat_eq
      have := (w (mulWide x y s).1).isLt
      rw [eval_word, BitVec.toNat_mul, Nat.mod_eq_of_lt c]
      rw [q] at c ⊢; omega
  -- a constant times `z`
  have by_ : ∀ {c : BitVec 64} {z : SlabLin} (_ : z.Bounded s.next), (∀ w, (z.eval w).toNat * c.toNat = (x.eval w).toNat * (y.eval w).toNat ∧ z.eval w * c = x.eval w * y.eval w) →
      Tries D s (if c = 0#64 then (SlabLin.zero, SlabLin.zero, s) else
        match Opt.log2? c with
        | some k =>
          if k = 0 then (z, SlabLin.zero, s) else
          ((shiftF (.sll (UInt8.ofNat k)) z s).1, (shiftF (.srl (UInt8.ofNat (64 - k))) z (shiftF (.sll (UInt8.ofNat k)) z s).2).1,
            (shiftF (.srl (UInt8.ofNat (64 - k))) z (shiftF (.sll (UInt8.ofNat k)) z s).2).2)
        | none => (SlabLin.word (mulWide x y s).1, SlabLin.word (mulWide x y s).2.1, (mulWide x y s).2.2))
        fun w => if (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64 then some (x.eval w * y.eval w) else none := by
    intro c z hz e
    split
    · rename_i h0
      subst h0
      refine .of (p := fun w => (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64) (Q := fun _ => True) (Ext.refl hi fun _ _ => trivial) (bounded_zero _) (bounded_zero _) (fun _ => rfl) (fun w _ => ?_) fun w _ _ => ?_
      · rw [← (e w).1]; simp [eval_zero]
      · rw [← (e w).2, eval_zero, BitVec.mul_zero]
    split
    · rename_i k hk
      obtain ⟨k1, rfl⟩ := Opt.log2?_spec hk
      split
      · rename_i k0
        subst k0
        refine .of (p := fun w => (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64) (Q := fun _ => True) (Ext.refl hi fun _ _ => trivial) hz (bounded_zero _) (fun _ => rfl) (fun w _ => ?_) fun w _ _ => ?_
        · rw [← (e w).1, Opt.toNat_pow k1, Nat.pow_zero, Nat.mul_one]
          exact ⟨fun _ => (z.eval w).isLt, fun _ => eval_zero w⟩
        · rw [← (e w).2, Opt.mul_pow _ k1, BitVec.shiftLeft_zero]
      · rename_i k0
        obtain ⟨h1, h2⟩ := shiftF_yields hD hi (.sll (UInt8.ofNat k)) hz
        obtain ⟨h3, h4⟩ := shiftF_yields hD h1.inv (.srl (UInt8.ofNat (64 - k))) (lin_bounded_mono hz h1.le)
        have n1 : (UInt8.ofNat k).toNat = k := by simp; omega
        have n2 : (UInt8.ofNat (64 - k)).toNat = 64 - k := by simp; omega
        refine .of (p := fun w => (x.eval w).toNat * (y.eval w).toNat < 2 ^ 64) (h1.andThen h3 fun w a b => And.intro a b)
          (lin_bounded_mono h2 h3.le) h4 (fun _ => rfl) (fun w q => ?_) fun w q _ => ?_
        · have q2 := q.2
          dsimp only at q2 ⊢
          rw [q2, eval_srl _ _ (by omega), n2, mul_high k1, ← (e w).1, Opt.toNat_pow k1]
        · have q1 := q.1
          dsimp only at q1 ⊢
          rw [q1, eval_sll _ _ (by omega), n1, ← (e w).2, Opt.mul_pow _ k1]
    · exact wide
  unfold mulC
  dsimp only
  split
  · rename_i a b ha hb
    exact known_tries hi fun w => by rw [const?_eval ha, const?_eval hb]
  · rename_i a ha _
    exact by_ hy fun w => by rw [const?_eval ha, Nat.mul_comm, BitVec.mul_comm]; exact ⟨rfl, rfl⟩
  · rename_i b _ hb
    exact by_ hx fun w => by rw [const?_eval hb]; exact ⟨rfl, rfl⟩
  · exact wide

/-! ## Quotients -/

/-- A form that is 0 exactly when `y` is not; the words are those of `x / y`. -/
def zeroF (x y : SlabLin) (s : St) : SlabLin × St :=
  match const? y with
  | some c => (SlabLin.const (maskOf (decide (c = 0#64))), s)
  | none => let r := divide x y s; (SlabDiv.topMask (r.2.1 - 2), r.2.2)

theorem zeroF_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (zeroF x y s) fun w => maskOf (decide (y.eval w = 0#64)) := by
  unfold zeroF
  split
  · rename_i c hc
    exact .same hi (bounded_const _ _) fun w => by rw [eval_const, const?_eval hc]
  · obtain ⟨h1, h2, h3, h4⟩ := divide_ext hD hi hx hy
    refine ⟨h1.weaken (fun _ _ h => h) fun w _ h => ?_, bounded_shift (by dsimp only; omega) _⟩
    obtain ⟨_, d, e, _, _, z, _⟩ := h
    exact z.trans (by rw [e])

theorem maskOf_zero (b : Bool) : maskOf b = 0#64 ↔ b = false := by cases b <;> decide

def quotC (rem : Bool) (x y : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  let v := if rem then Slab.rem (Val.of x) (Val.of y) s else div (Val.of x) (Val.of y) s
  let b := zeroF x y v.2
  (v.1.form, b.1, b.2)

theorem Val.of_ok (e : SlabLin) (w : Wit) : (Val.of e).Ok w := fun _ h => nomatch h
theorem Val.of_bounded {e : SlabLin} {n : Nat} (h : e.Bounded n) : (Val.of e).Bounded n := ⟨h, fun _ h => nomatch h⟩

/-- The form of a value given for all witnesses. -/
theorem Gives.yields {r : Val × St} {Ok : Wit → Prop} {f : Wit → BitVec 64} (h : Gives D s r Ok f) (hO : ∀ w, Ok w) :
    Yields D s (r.1.form, r.2) f :=
  ⟨h.ext.weaken (fun _ _ h => h) fun w _ q => (q (hO w)).2, h.bounded.1⟩

theorem quotC_tries (hD : Pub D) (hi : s.Inv D) (rem : Bool) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Tries D s (quotC rem x y s) fun w => if y.eval w = 0#64 then none else some (if rem then x.eval w % y.eval w else x.eval w / y.eval w) := by
  have ok : ∀ w, Ok2 (Val.of x) (Val.of y) w := fun w => ⟨Val.of_ok _ _, Val.of_ok _ _⟩
  have h : Yields D s ((if rem then Slab.rem (Val.of x) (Val.of y) s else div (Val.of x) (Val.of y) s).1.form,
      (if rem then Slab.rem (Val.of x) (Val.of y) s else div (Val.of x) (Val.of y) s).2)
      fun w => (if rem then WBinOp.urem else WBinOp.udiv).eval (x.eval w) (y.eval w) := by
    cases rem
    · exact (div_gives hD hi (Val.of_bounded hx) (Val.of_bounded hy)).yields ok
    · exact (rem_gives hD hi (Val.of_bounded hx) (Val.of_bounded hy)).yields ok
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := zeroF_yields hD h1.inv (lin_bounded_mono hx h1.le) (lin_bounded_mono hy h1.le)
  refine .of (p := fun w => y.eval w ≠ 0#64) (v := fun w => if rem then x.eval w % y.eval w else x.eval w / y.eval w)
    (h1.andThen h3 fun w a b => And.intro a b) (lin_bounded_mono h2 h3.le) h4 (fun w => ?_) (fun w q => ?_) fun w q c => ?_
  · by_cases c : y.eval w = 0#64 <;> simp [c]
  · have := q.2
    dsimp only at this ⊢
    unfold quotC
    dsimp only
    rw [this, maskOf_zero, decide_eq_false_iff_not]
  · refine q.1.trans ?_
    cases rem <;> simp [WBinOp.eval, c]

end Dsig.Compiler.WRegion.Slab
