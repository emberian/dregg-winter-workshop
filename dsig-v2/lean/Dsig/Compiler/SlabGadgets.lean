import Dsig.Compiler.SlabCircuit

/-!
# `Dsig.Compiler.SlabGadgets` — evaluation lemmas and arithmetic gadgets for `SlabCircuit`

* Evaluation of the `SlabLin` combinators (`word`, `shift`, `const`, `xor`, `not`) and of the
  row shapes `SlabAndRow.eqLin` and `(a &&& b) = 0`.
* `SlabCircuit.Sat` restated with the public statement as a list equality (`sat_iff_pubIo`), and
  with every `UniformRowBlock` read through its template (`sat_iff_blocks`,
  `UniformRowBlock.sat_iff_unrolled`).
* Monotonicity of the `Bounded` / `WF` predicates in the number of witness words.
* `addNoOverflowRows a b sum`: two rows that hold exactly when
  `(w a).toNat + (w b).toNat = (w sum).toNat` over the naturals (64-bit addition without
  wraparound).
-/

namespace Dsig.Compiler.SlabGadgets

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Quantifiers over row lists -/

theorem forall_mem_append' {α : Type} {p : α → Prop} {l₁ l₂ : List α} :
    (∀ x ∈ l₁ ++ l₂, p x) ↔ (∀ x ∈ l₁, p x) ∧ (∀ x ∈ l₂, p x) := by
  constructor
  · intro h
    exact ⟨fun x hx => h x (List.mem_append.2 (Or.inl hx)),
      fun x hx => h x (List.mem_append.2 (Or.inr hx))⟩
  · intro h x hx
    rcases List.mem_append.1 hx with h' | h'
    · exact h.1 x h'
    · exact h.2 x h'

theorem forall_mem_cons' {α : Type} {p : α → Prop} {a : α} {l : List α} :
    (∀ x ∈ a :: l, p x) ↔ p a ∧ ∀ x ∈ l, p x := List.forall_mem_cons

theorem forall_mem_singleton' {α : Type} {p : α → Prop} {a : α} :
    (∀ x ∈ [a], p x) ↔ p a := by
  constructor
  · intro h
    exact h a (List.mem_singleton.2 rfl)
  · intro h x hx
    rw [List.mem_singleton.1 hx]
    exact h

theorem forall_mem_map_range {β : Type} {p : β → Prop} (f : Nat → β) (n : Nat) :
    (∀ x ∈ (List.range n).map f, p x) ↔ ∀ i, i < n → p (f i) := by
  constructor
  · intro h i hi
    exact h _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (List.mem_range.1 hi)

/-! ## Evaluation of `SlabLin` -/

/-- XOR of all shifted terms of a linear form, without its constant. -/
def termsXor (w : Nat → BitVec 64) (ts : List (Nat × SlabShiftOp)) : BitVec 64 :=
  ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64

theorem foldl_xor_init (w : Nat → BitVec 64) (ts : List (Nat × SlabShiftOp)) (c : BitVec 64) :
    ts.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) c = c ^^^ termsXor w ts := by
  unfold termsXor
  induction ts generalizing c with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih (c ^^^ _), ih (0#64 ^^^ _)]
    simp [BitVec.xor_assoc]

theorem eval_eq (lin : SlabLin) (w : Nat → BitVec 64) :
    lin.eval w = lin.constWord ^^^ termsXor w lin.terms :=
  foldl_xor_init w lin.terms lin.constWord

theorem termsXor_nil (w : Nat → BitVec 64) : termsXor w [] = 0#64 := rfl

theorem termsXor_cons (w : Nat → BitVec 64) (i : Nat) (op : SlabShiftOp)
    (ts : List (Nat × SlabShiftOp)) :
    termsXor w ((i, op) :: ts) = op.eval (w i) ^^^ termsXor w ts := by
  have h : termsXor w ((i, op) :: ts) = (0#64 ^^^ op.eval (w i)) ^^^ termsXor w ts :=
    foldl_xor_init w ts _
  rw [h, BitVec.zero_xor]

theorem termsXor_append (w : Nat → BitVec 64) (a b : List (Nat × SlabShiftOp)) :
    termsXor w (a ++ b) = termsXor w a ^^^ termsXor w b := by
  show (a ++ b).foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64 = _
  rw [List.foldl_append]
  exact foldl_xor_init w b (termsXor w a)

theorem xor_mid_swap (a b c d : BitVec 64) : (a ^^^ b) ^^^ (c ^^^ d) = (a ^^^ c) ^^^ (b ^^^ d) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> cases d.getLsbD i <;> rfl

theorem xor_right_swap (a b c : BitVec 64) : (a ^^^ b) ^^^ c = (a ^^^ c) ^^^ b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases c.getLsbD i <;> rfl

theorem eval_zero (w : Nat → BitVec 64) : SlabLin.zero.eval w = 0#64 := rfl

theorem eval_const (w : Nat → BitVec 64) (c : BitVec 64) : (SlabLin.const c).eval w = c := rfl

theorem eval_shift (w : Nat → BitVec 64) (i : Nat) (op : SlabShiftOp) :
    (SlabLin.shift i op).eval w = op.eval (w i) := by
  show 0#64 ^^^ op.eval (w i) = _
  exact BitVec.zero_xor

theorem eval_word (w : Nat → BitVec 64) (i : Nat) : (SlabLin.word i).eval w = w i := by
  show 0#64 ^^^ w i = _
  exact BitVec.zero_xor

theorem eval_xor (w : Nat → BitVec 64) (x y : SlabLin) :
    (x.xor y).eval w = x.eval w ^^^ y.eval w := by
  rw [eval_eq (x.xor y), eval_eq x, eval_eq y]
  show (x.constWord ^^^ y.constWord) ^^^ termsXor w (x.terms ++ y.terms) = _
  rw [termsXor_append]
  exact xor_mid_swap _ _ _ _

theorem eval_not (w : Nat → BitVec 64) (x : SlabLin) : (x.not).eval w = ~~~ (x.eval w) := by
  rw [eval_eq x.not, eval_eq x, ← BitVec.xor_allOnes]
  exact xor_right_swap _ _ _

theorem eval_id (x : BitVec 64) : SlabShiftOp.id.eval x = x := rfl

theorem eval_sll (s : UInt8) (x : BitVec 64) (h : s.toNat < 64) :
    (SlabShiftOp.sll s).eval x = x <<< s.toNat := by
  show (if s.toNat ≥ 64 then 0#64 else x <<< s.toNat) = _
  rw [ite_eq_right (by omega)]

theorem eval_srl (s : UInt8) (x : BitVec 64) (h : s.toNat < 64) :
    (SlabShiftOp.srl s).eval x = x >>> s.toNat := by
  show (if s.toNat ≥ 64 then 0#64 else x >>> s.toNat) = _
  rw [ite_eq_right (by omega)]

theorem eval_rotr64 (s : UInt8) (x : BitVec 64) :
    (SlabShiftOp.rotr64 s).eval x = x.rotateRight (s.toNat % 64) := rfl

/-! ## Row shapes -/

theorem eqLin_sat_iff (w : Nat → BitVec 64) (l r : SlabLin) :
    (SlabAndRow.eqLin l r).Sat w ↔ l.eval w = r.eval w := by
  show (0#64 &&& 0#64) ^^^ (l.xor r).eval w = 0#64 ↔ _
  rw [eval_xor, BitVec.and_self, BitVec.zero_xor, BitVec.xor_eq_zero_iff]

theorem andZero_sat_iff (w : Nat → BitVec 64) (a b : SlabLin) :
    (⟨a, b, SlabLin.zero⟩ : SlabAndRow).Sat w ↔ a.eval w &&& b.eval w = 0#64 := by
  show (a.eval w &&& b.eval w) ^^^ 0#64 = 0#64 ↔ _
  rw [BitVec.xor_zero]

/-! ## `Bounded` / `WF` bookkeeping -/

theorem bounded_zero (n : Nat) : SlabLin.zero.Bounded n := by
  intro t ht
  simp [SlabLin.zero] at ht

theorem bounded_const (n : Nat) (c : BitVec 64) : (SlabLin.const c).Bounded n := by
  intro t ht
  simp [SlabLin.const] at ht

theorem bounded_shift {n i : Nat} (h : i < n) (op : SlabShiftOp) :
    (SlabLin.shift i op).Bounded n := by
  intro t ht
  rw [List.mem_singleton.1 ht]
  exact h

theorem bounded_word {n i : Nat} (h : i < n) : (SlabLin.word i).Bounded n := by
  intro t ht
  rw [List.mem_singleton.1 ht]
  exact h

theorem bounded_xor {n : Nat} {x y : SlabLin} (hx : x.Bounded n) (hy : y.Bounded n) :
    (x.xor y).Bounded n := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · exact hx t h
  · exact hy t h

theorem bounded_not {n : Nat} {x : SlabLin} (hx : x.Bounded n) : (x.not).Bounded n :=
  fun t ht => hx t ht

theorem lin_bounded_mono {n m : Nat} {lin : SlabLin} (h : lin.Bounded n) (hnm : n ≤ m) :
    lin.Bounded m :=
  fun t ht => Nat.lt_of_lt_of_le (h t ht) hnm

theorem andRow_bounded_mono {n m : Nat} {row : SlabAndRow} (h : row.Bounded n) (hnm : n ≤ m) :
    row.Bounded m :=
  ⟨lin_bounded_mono h.1 hnm, lin_bounded_mono h.2.1 hnm, lin_bounded_mono h.2.2 hnm⟩

theorem mulRow_bounded_mono {n m : Nat} {row : SlabMul64Row} (h : row.Bounded n) (hnm : n ≤ m) :
    row.Bounded m :=
  ⟨lin_bounded_mono h.1 hnm, lin_bounded_mono h.2.1 hnm, lin_bounded_mono h.2.2.1 hnm,
    lin_bounded_mono h.2.2.2 hnm⟩

theorem table_wf_mono {n m : Nat} {d : ShoutTableDecl} (h : d.WF n) (hnm : n ≤ m) : d.WF m := by
  rcases d with ⟨ab, tw, src⟩
  cases src with
  | publicTable rows => exact h
  | witnessSlice off => exact ⟨h.1, Nat.le_trans h.2 hnm⟩

theorem read_bounded_mono {n m k : Nat} {rd : ShoutReadRow} (h : rd.Bounded n k) (hnm : n ≤ m) :
    rd.Bounded m k :=
  ⟨h.1, lin_bounded_mono h.2.1 hnm, fun v hv => lin_bounded_mono (h.2.2 v hv) hnm⟩

/-! ## The public statement as a list -/

/-- `SlabCircuit.Sat` with the two public-statement clauses folded into one list equality. -/
theorem sat_iff_pubIo (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    c.Sat pubIo w ↔
      pubIo = c.pubIoWords.map w ∧ (∀ r ∈ c.allAndRows, r.Sat w) ∧ (∀ r ∈ c.mulRows, r.Sat w) ∧
        (∀ rd ∈ c.allShoutReads, rd.Sat c.shoutTables w) := by
  constructor
  · intro h
    obtain ⟨hlen, hpub, hrest⟩ := h
    refine ⟨?_, hrest⟩
    apply List.ext_getElem
    · rw [List.length_map]
      exact hlen
    · intro k h1 h2
      rw [List.getElem_map]
      exact (hpub k h1 (by rw [← hlen]; exact h1)).symm
  · intro h
    obtain ⟨hio, hrest⟩ := h
    subst hio
    refine ⟨List.length_map _, ?_, hrest⟩
    intro k hk hkw
    rw [List.getElem_map]

/-! ## Uniform row blocks are their unrolled rows -/

theorem foldl_xor_fn {α : Type} (f : α → BitVec 64) (ts : List α) (c : BitVec 64) :
    ts.foldl (fun a t => a ^^^ f t) c = c ^^^ ts.foldl (fun a t => a ^^^ f t) 0#64 := by
  induction ts generalizing c with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons]
    rw [ih (c ^^^ _), ih (0#64 ^^^ _)]
    simp [BitVec.xor_assoc]

theorem foldl_xor_fn_cons {α : Type} (f : α → BitVec 64) (t : α) (ts : List α) :
    (t :: ts).foldl (fun a t => a ^^^ f t) 0#64 = f t ^^^ ts.foldl (fun a t => a ^^^ f t) 0#64 := by
  rw [List.foldl_cons, foldl_xor_fn, BitVec.zero_xor]

namespace UniformRowBlock

variable (b : UniformRowBlock) (r : Nat) (w : Nat → BitVec 64)

/-- Witness contribution of template term `t` in instance `r`. -/
def termVal (t : Nat × SlabShiftOp) : BitVec 64 :=
  match b.termWord r t with
  | some u => u.2.eval (w u.1)
  | none => 0#64

theorem term_split (t : Nat × SlabShiftOp) :
    t.2.eval (b.view r w t.1) = b.termConst r t ^^^ termVal b r w t := by
  rcases t with ⟨k, op⟩
  simp only [termVal, UniformRowBlock.termWord, UniformRowBlock.termConst, UniformRowBlock.view]
  cases hk : b.refs[k]? with
  | none => simp
  | some ref => cases ref <;> simp [BlockRef.value]

theorem termsXor_filterMap (ts : List (Nat × SlabShiftOp)) :
    termsXor w (ts.filterMap (b.termWord r)) = ts.foldl (fun a t => a ^^^ termVal b r w t) 0#64 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [foldl_xor_fn_cons]
    cases htw : b.termWord r t with
    | none =>
      rw [List.filterMap_cons_none htw, ih]
      simp [termVal, htw]
    | some u =>
      rcases u with ⟨i, op⟩
      rw [List.filterMap_cons_some htw, termsXor_cons, ih]
      simp [termVal, htw]

theorem split_fold (ts : List (Nat × SlabShiftOp)) :
    ts.foldl (fun a t => a ^^^ b.termConst r t) 0#64 ^^^
      ts.foldl (fun a t => a ^^^ termVal b r w t) 0#64 = termsXor (b.view r w) ts := by
  induction ts with
  | nil => simp [termsXor]
  | cons t ts ih =>
    rw [foldl_xor_fn_cons, foldl_xor_fn_cons, xor_mid_swap, ih, ← term_split]
    unfold termsXor
    rw [foldl_xor_fn_cons (fun t : Nat × SlabShiftOp => t.2.eval (b.view r w t.1))]

theorem instLin_eval (lin : SlabLin) : (b.instLin r lin).eval w = lin.eval (b.view r w) := by
  rw [eval_eq, eval_eq lin]
  show lin.terms.foldl (fun c t => c ^^^ b.termConst r t) lin.constWord ^^^
    termsXor w (lin.terms.filterMap (b.termWord r)) = _
  rw [foldl_xor_fn, termsXor_filterMap, BitVec.xor_assoc, split_fold]

theorem instAnd_sat (row : SlabAndRow) : (b.instAnd r row).Sat w ↔ row.Sat (b.view r w) := by
  simp only [SlabAndRow.Sat, UniformRowBlock.instAnd, instLin_eval]

theorem instRead_sat (tables : List ShoutTableDecl) (rd : ShoutReadRow) :
    (b.instRead r rd).Sat tables w ↔ rd.SatIn tables (b.view r w) w := by
  simp only [ShoutReadRow.Sat, ShoutReadRow.SatIn, UniformRowBlock.instRead, instLin_eval,
    List.length_map, List.getElem_map]

/-- **A block means its unrolled rows.** -/
theorem sat_iff_unrolled (tables : List ShoutTableDecl) :
    b.Sat tables w ↔ (∀ row ∈ b.unrollAnd, row.Sat w) ∧ (∀ rd ∈ b.unrollReads, rd.Sat tables w) := by
  constructor
  · intro h
    refine ⟨fun row hrow => ?_, fun rd hrd => ?_⟩
    · obtain ⟨i, hi, hrow⟩ := List.mem_flatMap.1 hrow
      obtain ⟨row0, h0, rfl⟩ := List.mem_map.1 hrow
      exact (instAnd_sat b i w row0).2 ((h i (List.mem_range.1 hi)).1 row0 h0)
    · obtain ⟨i, hi, hrd⟩ := List.mem_flatMap.1 hrd
      obtain ⟨rd0, h0, rfl⟩ := List.mem_map.1 hrd
      exact (instRead_sat b i w tables rd0).2 ((h i (List.mem_range.1 hi)).2 rd0 h0)
  · rintro ⟨ha, hrd⟩ i hi
    exact ⟨fun row hrow => (instAnd_sat b i w row).1
        (ha _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨row, hrow, rfl⟩⟩)),
      fun rd h => (instRead_sat b i w tables rd).1
        (hrd _ (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_map.2 ⟨rd, h, rfl⟩⟩))⟩

end UniformRowBlock

/-- `SlabCircuit.Sat` with each block read through its template (`UniformRowBlock.Sat`). -/
theorem sat_iff_blocks (c : SlabCircuit) (pubIo : List (BitVec 64)) (w : Nat → BitVec 64) :
    c.Sat pubIo w ↔
      pubIo = c.pubIoWords.map w ∧ (∀ b ∈ c.blocks, b.Sat c.shoutTables w) ∧
        (∀ r ∈ c.andRows, r.Sat w) ∧ (∀ r ∈ c.mulRows, r.Sat w) ∧
        (∀ rd ∈ c.shoutReads, rd.Sat c.shoutTables w) := by
  rw [sat_iff_pubIo]
  simp only [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, forall_mem_append', List.mem_flatMap]
  constructor
  · rintro ⟨hio, ⟨hba, ha⟩, hm, ⟨hbr, hr⟩⟩
    refine ⟨hio, fun b hb => (UniformRowBlock.sat_iff_unrolled b w _).2
      ⟨fun row h => hba row ⟨b, hb, h⟩, fun rd h => hbr rd ⟨b, hb, h⟩⟩, ha, hm, hr⟩
  · rintro ⟨hio, hb, ha, hm, hr⟩
    refine ⟨hio, ⟨?_, ha⟩, hm, ⟨?_, hr⟩⟩
    · rintro row ⟨b, hbm, h⟩
      exact ((UniformRowBlock.sat_iff_unrolled b w _).1 (hb b hbm)).1 row h
    · rintro rd ⟨b, hbm, h⟩
      exact ((UniformRowBlock.sat_iff_unrolled b w _).1 (hb b hbm)).2 rd h

/-! ## 64-bit addition without wraparound -/

/-- The carry-chain equation: with `c = x ^ y ^ s` the carry-in word, `c = maj(x, y, c) << 1`. -/
def carryEq (x y s : BitVec 64) : Prop :=
  ((y <<< 1 ^^^ s <<< 1) &&& (x <<< 1 ^^^ s <<< 1)) ^^^
    (((x <<< 1 ^^^ y <<< 1) ^^^ s <<< 1) ^^^ ((x ^^^ y) ^^^ s)) = 0#64

/-- The carry out of bit `63` is zero. -/
def topEq (x y s : BitVec 64) : Prop :=
  ((y >>> 63 ^^^ s >>> 63) &&& (x >>> 63 ^^^ s >>> 63)) ^^^
    ((x >>> 63 ^^^ y >>> 63) ^^^ s >>> 63) = 0#64

theorem shl1_bit_zero (x : BitVec 64) : (x <<< 1).getLsbD 0 = false := by simp

theorem shl1_bit_succ (x : BitVec 64) (i : Nat) (h : i + 1 < 64) :
    (x <<< 1).getLsbD (i + 1) = x.getLsbD i := by
  rw [BitVec.getLsbD_shiftLeft, decide_eq_true h, decide_eq_false (by omega : ¬ i + 1 < 1),
    Nat.add_sub_cancel]
  rfl

theorem shr63_bit_zero (x : BitVec 64) : (x >>> 63).getLsbD 0 = x.getLsbD 63 := by simp

theorem shr63_bit_succ (x : BitVec 64) (i : Nat) : (x >>> 63).getLsbD (i + 1) = false := by
  rw [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem carryEq_bit_zero {x y s : BitVec 64} (h : carryEq x y s) :
    (x.getLsbD 0 ^^ y.getLsbD 0 ^^ s.getLsbD 0) = false := by
  unfold carryEq at h
  have hb := congrArg (fun v => v.getLsbD 0) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero] at hb
  revert hb
  cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> cases s.getLsbD 0 <;> decide

theorem carryEq_bit_succ {x y s : BitVec 64} (h : carryEq x y s) (i : Nat) (hi : i + 1 < 64) :
    (x.getLsbD (i + 1) ^^ y.getLsbD (i + 1) ^^ s.getLsbD (i + 1)) =
      Bool.atLeastTwo (x.getLsbD i) (y.getLsbD i)
        (x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i) := by
  unfold carryEq at h
  have hb := congrArg (fun v => v.getLsbD (i + 1)) h
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi,
    BitVec.getLsbD_zero] at hb
  revert hb
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;>
    cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> cases s.getLsbD (i + 1) <;> decide

theorem carryEq_carry {x y s : BitVec 64} (h : carryEq x y s) :
    ∀ i, i < 64 → (x.getLsbD i ^^ y.getLsbD i ^^ s.getLsbD i) = BitVec.carry i x y false
  | 0, _ => by
    rw [BitVec.carry_zero]
    exact carryEq_bit_zero h
  | i + 1, hi => by
    rw [BitVec.carry_succ, ← carryEq_carry h i (by omega)]
    exact carryEq_bit_succ h i hi

theorem carryEq_sum {x y s : BitVec 64} (h : carryEq x y s) : s = x + y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_add hi, ← carryEq_carry h i hi]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases s.getLsbD i <;> rfl

theorem add_no_overflow_sound {x y s : BitVec 64} (h1 : carryEq x y s) (h2 : topEq x y s) :
    x.toNat + y.toNat = s.toNat := by
  have hs := carryEq_sum h1
  have hc63 := carryEq_carry h1 63 (by decide)
  have hc64 : BitVec.carry (63 + 1) x y false = false := by
    unfold topEq at h2
    have hb := congrArg (fun v => v.getLsbD 0) h2
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero] at hb
    rw [BitVec.carry_succ, ← hc63]
    revert hb
    cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases s.getLsbD 63 <;> decide
  have hlt : x.toNat + y.toNat < 2 ^ 64 := by
    have hn : ¬ (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) :=
      of_decide_eq_false hc64
    have hx := x.isLt
    have hy := y.isLt
    simp only [Bool.toNat_false, Nat.add_zero] at hn
    omega
  rw [hs, BitVec.toNat_add, Nat.mod_eq_of_lt hlt]

theorem add_no_overflow_complete {x y s : BitVec 64} (h : x.toNat + y.toNat = s.toNat) :
    carryEq x y s ∧ topEq x y s := by
  have hlt : x.toNat + y.toNat < 2 ^ 64 := by
    have := s.isLt
    omega
  have hs : s = x + y := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt hlt]
    exact h.symm
  subst hs
  have hc64 : BitVec.carry (63 + 1) x y false = false := by
    show decide (x.toNat % 2 ^ 64 + y.toNat % 2 ^ 64 + false.toNat ≥ 2 ^ 64) = false
    apply decide_eq_false
    have hx := x.isLt
    have hy := y.isLt
    simp only [Bool.toNat_false, Nat.add_zero]
    omega
  constructor
  · unfold carryEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_zero, BitVec.getLsbD_zero]
      rw [BitVec.getLsbD_add (by decide), BitVec.carry_zero]
      cases x.getLsbD 0 <;> cases y.getLsbD 0 <;> rfl
    | succ i =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shl1_bit_succ _ _ hi,
        BitVec.getLsbD_zero]
      rw [BitVec.getLsbD_add hi, BitVec.getLsbD_add (by omega : i < 64), BitVec.carry_succ]
      cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;>
        cases x.getLsbD (i + 1) <;> cases y.getLsbD (i + 1) <;> rfl
  · unfold topEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i with
    | zero =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_zero, BitVec.getLsbD_zero]
      rw [BitVec.carry_succ] at hc64
      rw [BitVec.getLsbD_add (by decide)]
      revert hc64
      cases x.getLsbD 63 <;> cases y.getLsbD 63 <;> cases BitVec.carry 63 x y false <;> decide
    | succ i =>
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, shr63_bit_succ, BitVec.getLsbD_zero]
      rfl

theorem add_no_overflow_iff (x y s : BitVec 64) :
    (carryEq x y s ∧ topEq x y s) ↔ x.toNat + y.toNat = s.toNat :=
  ⟨fun h => add_no_overflow_sound h.1 h.2, add_no_overflow_complete⟩

/-- `w i <<< 1` as a linear form. -/
def sl1 (i : Nat) : SlabLin := SlabLin.shift i (.sll 1)

/-- `w i >>> 63` as a linear form. -/
def sr63 (i : Nat) : SlabLin := SlabLin.shift i (.srl 63)

theorem eval_sl1 (w : Nat → BitVec 64) (i : Nat) : (sl1 i).eval w = w i <<< 1 := by
  rw [sl1, eval_shift, eval_sll _ _ (by decide)]
  rfl

theorem eval_sr63 (w : Nat → BitVec 64) (i : Nat) : (sr63 i).eval w = w i >>> 63 := by
  rw [sr63, eval_shift, eval_srl _ _ (by decide)]
  rfl

/-- Carry-chain row of `a + b = sum`. -/
def addCarryRow (a b sum : Nat) : SlabAndRow :=
  ⟨(sl1 b).xor (sl1 sum), (sl1 a).xor (sl1 sum),
    (((sl1 a).xor (sl1 b)).xor (sl1 sum)).xor
      (((SlabLin.word a).xor (SlabLin.word b)).xor (SlabLin.word sum))⟩

/-- No-carry-out row of `a + b = sum`. -/
def addTopRow (a b sum : Nat) : SlabAndRow :=
  ⟨(sr63 b).xor (sr63 sum), (sr63 a).xor (sr63 sum), ((sr63 a).xor (sr63 b)).xor (sr63 sum)⟩

/-- Two rows enforcing `w a + w b = w sum` over the naturals (no 64-bit wraparound). -/
def addNoOverflowRows (a b sum : Nat) : List SlabAndRow :=
  [addCarryRow a b sum, addTopRow a b sum]

theorem addCarryRow_sat_iff (w : Nat → BitVec 64) (a b sum : Nat) :
    (addCarryRow a b sum).Sat w ↔ carryEq (w a) (w b) (w sum) := by
  simp only [SlabAndRow.Sat, addCarryRow, eval_xor, eval_word, eval_sl1, carryEq]

theorem addTopRow_sat_iff (w : Nat → BitVec 64) (a b sum : Nat) :
    (addTopRow a b sum).Sat w ↔ topEq (w a) (w b) (w sum) := by
  simp only [SlabAndRow.Sat, addTopRow, eval_xor, eval_sr63, topEq]

/-- **Soundness and completeness of the adder rows.** -/
theorem addNoOverflowRows_sat_iff (w : Nat → BitVec 64) (a b sum : Nat) :
    (∀ r ∈ addNoOverflowRows a b sum, r.Sat w) ↔ (w a).toNat + (w b).toNat = (w sum).toNat := by
  unfold addNoOverflowRows
  rw [forall_mem_cons', forall_mem_singleton', addCarryRow_sat_iff, addTopRow_sat_iff,
    add_no_overflow_iff]

theorem addNoOverflowRows_sound {w : Nat → BitVec 64} {a b sum : Nat}
    (h : ∀ r ∈ addNoOverflowRows a b sum, r.Sat w) :
    (w a).toNat + (w b).toNat = (w sum).toNat :=
  (addNoOverflowRows_sat_iff w a b sum).1 h

theorem addNoOverflowRows_complete {w : Nat → BitVec 64} {a b sum : Nat}
    (h : (w a).toNat + (w b).toNat = (w sum).toNat) :
    ∀ r ∈ addNoOverflowRows a b sum, r.Sat w :=
  (addNoOverflowRows_sat_iff w a b sum).2 h

theorem addNoOverflowRows_bounded {a b sum n : Nat} (ha : a < n) (hb : b < n) (hs : sum < n) :
    ∀ r ∈ addNoOverflowRows a b sum, r.Bounded n := by
  have la : (sl1 a).Bounded n := bounded_shift ha _
  have lb : (sl1 b).Bounded n := bounded_shift hb _
  have ls : (sl1 sum).Bounded n := bounded_shift hs _
  have ra : (sr63 a).Bounded n := bounded_shift ha _
  have rb : (sr63 b).Bounded n := bounded_shift hb _
  have rs : (sr63 sum).Bounded n := bounded_shift hs _
  unfold addNoOverflowRows
  rw [forall_mem_cons', forall_mem_singleton']
  exact ⟨⟨bounded_xor lb ls, bounded_xor la ls,
      bounded_xor (bounded_xor (bounded_xor la lb) ls)
        (bounded_xor (bounded_xor (bounded_word ha) (bounded_word hb)) (bounded_word hs))⟩,
    ⟨bounded_xor rb rs, bounded_xor ra rs, bounded_xor (bounded_xor ra rb) rs⟩⟩

end Dsig.Compiler.SlabGadgets
