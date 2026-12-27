-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.WRegionOpt
import Dsig.Compiler.SlabLinElim
import Dsig.Compiler.SlabMask
import Dsig.Compiler.SlabRun
import Dsig.Compiler.Memo

/-! # `Dsig.Compiler.WRegionSlab`: `WRegion` to slab circuits

`compileOpt T pubIn r` is the slab circuit of a region without RAM, tape witnesses or coprocessors, over
the public tables `T`. Its public words are the inputs at the positions `pubIn`, then the outputs of `r`.
`compileOpt_sat_iff`: it has a witness on `pub` exactly when `r` runs on some inputs that agree with `pub`,
no assertion fails, every live lookup is in range, and the outputs are the rest of `pub`.

A value is a GF(2)-linear form of witness words, so an exclusive or, a shift, an AND with a run of
ones, a complement and a sign flip take no row. What does take a row:

* `carry a b k`: the carries of `a + b + k`. A sum, a difference, an order comparison and a zero test
  are each a form over one carry word, and equal calls share it: `x < y` and then `x - y` take one row. A sum
  whose carries nothing has asked for is a word of its own (`sumRow`), also one row, so sums of sums do not grow.
* `andF x y`: a product of two forms, for `and`, `or` and the arms of a conditional.
* `commit e`: a word for a form with more than `maxTerms` terms or a shift that does not compose.

Forms that share no bit are joined by `or` or `+` without a row (`apart`), as packed fields and the halves of
a rotation are.

A comparison keeps the form whose top bit is its result (`Val.truth`), so branching on it, asserting it
and combining it with others need no further test. Constants fold while lowering, loops are unrolled, and
a table read at a constant index is its entry.

An effect in an arm is guarded by a mask form, all ones when the arm runs. -/

namespace Dsig.Compiler.WRegion.Slab

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl
open Dsig.Compiler.SlabCall (upd carryWord carryWord_bit eval_congr row_sat_congr mul_sat_congr
  read_sat_agree linWords rowWords mulWords readWordsOf tableWords bareWord? bareWord?_eq)

set_option autoImplicit false

abbrev Wit := Nat → BitVec 64

deriving instance Hashable for MaskCode
deriving instance Hashable for SlabShiftOp
deriving instance Hashable for SlabLin

/-! ## Forms -/

def ones : BitVec 64 := BitVec.allOnes 64

def bit (b : Bool) : BitVec 64 := if b then 1#64 else 0#64

theorem bit_low (b : Bool) : (bit b).getLsbD 0 = b := by cases b <;> rfl

theorem bit_high (b : Bool) : ∀ i, 0 < i → (bit b).getLsbD i = false := by
  cases b
  · exact zero_bits
  · exact one_bits

/-- The value of a form without terms. -/
def const? (l : SlabLin) : Option (BitVec 64) := if l.terms.isEmpty then some l.constWord else none

theorem const?_eval {l : SlabLin} {c : BitVec 64} (h : const? l = some c) (w : Wit) : l.eval w = c := by
  unfold const? at h
  split at h
  · rename_i ht
    cases h
    rw [eval_eq, List.isEmpty_iff.mp ht, termsXor_nil, BitVec.xor_zero]
  · cases h

theorem mem_toggle {t u : Nat × SlabShiftOp} : ∀ {ts : List (Nat × SlabShiftOp)},
    u ∈ SlabLinElim.toggle t ts → u = t ∨ u ∈ ts
  | [], h => by simpa [SlabLinElim.toggle] using h
  | v :: ts, h => by
    unfold SlabLinElim.toggle at h
    split at h
    · exact .inr (List.mem_cons_of_mem _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr List.mem_cons_self
      · rcases mem_toggle h with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)

theorem mem_foldl_toggle {u : Nat × SlabShiftOp} : ∀ {ts acc : List (Nat × SlabShiftOp)},
    u ∈ ts.foldl (fun acc t => SlabLinElim.toggle t acc) acc → u ∈ ts ∨ u ∈ acc
  | [], _, h => .inr h
  | t :: ts, acc, h => by
    rcases mem_foldl_toggle (ts := ts) h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rcases mem_toggle h with rfl | h
      · exact .inl List.mem_cons_self
      · exact .inr h

theorem bounded_norm {n : Nat} {l : SlabLin} (h : l.Bounded n) : (SlabLinElim.norm l).Bounded n := by
  intro t ht
  rcases mem_foldl_toggle ht with ht | ht
  · exact h t ht
  · cases ht

/-- `f op`, with `op` read off its number, so that the kernel meets the same analysis of the same operation as one term. -/
def onOp {α : Type} (op : SlabShiftOp) (f : SlabShiftOp → α) : α := onNat op.pack fun n => f ((SlabShiftOp.unpack? n).getD .id)

@[simp] theorem onOp_eq {α : Type} (op : SlabShiftOp) (f : SlabShiftOp → α) : onOp op f = f op := by
  rw [onOp, onNat_eq, SlabShiftOp.unpack?_pack]; rfl

/-- The bits below 64 that a selection does not zero, as a number. -/
def maskN (f : Nat → Option Nat) : Nat := (List.range 64).foldr (fun i n => 2 * n + (f i).isSome.toNat) 0

theorem maskN_testBit (f : Nat → Option Nat) (i : Nat) (hi : i < 64) : (maskN f).testBit i = (f i).isSome := by
  have key : ∀ (n s j : Nat), j < n → ((List.range' s n).foldr (fun i n => 2 * n + (f i).isSome.toNat) 0).testBit j = (f (s + j)).isSome := fun n => by
    induction n with
    | zero => intro s j h; omega
    | succ n ih =>
      intro s j h
      rw [List.range'_succ, List.foldr_cons]
      cases j with
      | zero => cases h : (f s).isSome <;> simp [Nat.testBit_zero]
      | succ j =>
        rw [Nat.testBit_succ, show ∀ m, (2 * m + (f s).isSome.toNat) / 2 = m from fun m => by cases (f s).isSome <;> simp <;> omega, ih (s + 1) j (by omega),
          show s + 1 + j = s + (j + 1) by omega]
  rw [maskN, List.range_eq_range', key 64 0 i hi, Nat.zero_add]

/-- `SlabShiftOp.fit?` for the kernel: a run code that is not the mask is left at its first wrong bit. -/
def fits? (f : Nat → Option Nat) : Option SlabShiftOp :=
  onNat (maskN f) fun v =>
  match (List.finRange 7).findSome? (fun k =>
      let p := 2 ^ k.val
      let len := ((List.range p).filter v.testBit).length
      if len = 0 then none else
      let st := ((List.range p).find? fun t => v.testBit t && !v.testBit ((t + p - 1) % p)).getD 0
      let c : MaskCode := ⟨k, ⟨st % 64, Nat.mod_lt _ (by omega)⟩, ⟨(len - 1) % 64, Nat.mod_lt _ (by omega)⟩⟩
      if (List.range 64).all (fun i => c.bit i == v.testBit i) ∧ c.WF then some c else none), (List.range 64).find? v.testBit with
  | some m, some i0 =>
    match f i0 with
    | some s0 =>
      (List.finRange 64).findSome? fun a =>
        let op := SlabShiftOp.rsm ⟨(s0 + 64 - min (i0 + a.val) 63) % 64, Nat.mod_lt _ (by omega)⟩ a m
        if op.agrees f then some op else none
    | none => none
  | _, _ => none

theorem fits?_src {f : Nat → Option Nat} {op : SlabShiftOp} (h : fits? f = some op) (i : Nat) (hi : i < 64) : op.src i = f i := by
  unfold fits? at h
  rw [onNat_eq] at h
  split at h
  · split at h
    · obtain ⟨a, -, ha⟩ := List.exists_of_findSome?_eq_some h
      simp only at ha
      split at ha
      · cases ha; exact SlabShiftOp.agrees_src (by assumption) i hi
      · cases ha
    · cases h
  · cases h

/-- One operation that selects what `a` and `b` do, when they select no bit of the result both: the two halves
of a rotation are one term. -/
def fuseOp? (a b : SlabShiftOp) : Option SlabShiftOp :=
  if (List.range 64).all fun i => (a.src i).isNone || (b.src i).isNone then
    fits? fun i => (a.src i).or (b.src i)
  else none

theorem fuseOp?_eval {a b o : SlabShiftOp} (h : fuseOp? a b = some o) (x : BitVec 64) :
    o.eval x = a.eval x ^^^ b.eval x := by
  unfold fuseOp? at h
  rw [Option.ite_none_right_eq_some, List.all_eq_true] at h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hd := h.1 i (List.mem_range.mpr hi)
  rw [SlabShiftOp.eval_of_src (fits?_src h.2) x i hi, BitVec.getLsbD_xor, a.getLsbD_eval x i hi, b.getLsbD_eval x i hi]
  cases ha : a.src i <;> cases hb : b.src i <;> simp [ha, hb] at hd ⊢

/-- Add a term, fused with one of the same word when they fit one operation. -/
def fuseIn (t : Nat × SlabShiftOp) : List (Nat × SlabShiftOp) → List (Nat × SlabShiftOp)
  | [] => [t]
  | u :: us =>
    match (if u.1 = t.1 then onOp u.2 fun a => onOp t.2 fun b => fuseOp? a b else none) with
    | some o => (u.1, o) :: us
    | none => u :: fuseIn t us

theorem fuseIn_spec (t : Nat × SlabShiftOp) : ∀ us : List (Nat × SlabShiftOp),
    (∀ w : Wit, termsXor w (fuseIn t us) = t.2.eval (w t.1) ^^^ termsXor w us) ∧
      ∀ v ∈ fuseIn t us, v.1 = t.1 ∨ ∃ u ∈ us, u.1 = v.1
  | [] => ⟨fun w => termsXor_cons w t.1 t.2 [], fun v hv => .inl (by rw [List.mem_singleton.mp hv])⟩
  | u :: us => by
    obtain ⟨h1, h2⟩ := fuseIn_spec t us
    unfold fuseIn
    split
    · rename_i o ho
      rw [Option.ite_none_right_eq_some, onOp_eq, onOp_eq] at ho
      refine ⟨fun w => ?_, fun v hv => ?_⟩
      · rw [termsXor_cons, termsXor_cons w u.1 u.2, fuseOp?_eval ho.2, ho.1, BitVec.xor_comm (u.2.eval _), BitVec.xor_assoc]
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .inl ho.1
        · exact .inr ⟨v, List.mem_cons_of_mem _ hv, rfl⟩
    · refine ⟨fun w => ?_, fun v hv => ?_⟩
      · rw [termsXor_cons w u.1 u.2, termsXor_cons w u.1 u.2, h1, ← BitVec.xor_assoc, ← BitVec.xor_assoc,
          BitVec.xor_comm (u.2.eval _)]
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .inr ⟨v, List.mem_cons_self, rfl⟩
        · exact (h2 v hv).imp id fun ⟨x, hx, e⟩ => ⟨x, List.mem_cons_of_mem _ hx, e⟩

def fuse (l : SlabLin) : SlabLin := ⟨l.constWord, l.terms.foldr fuseIn []⟩

theorem fuse_eval (l : SlabLin) (w : Wit) : (fuse l).eval w = l.eval w := by
  have : ∀ ts : List (Nat × SlabShiftOp), termsXor w (ts.foldr fuseIn []) = termsXor w ts := fun ts => by
    induction ts with
    | nil => rfl
    | cons t ts ih => rw [List.foldr_cons, (fuseIn_spec t _).1, ih, termsXor_cons w t.1 t.2]
  rw [eval_eq, eval_eq l, fuse, this]

theorem bounded_fuse {n : Nat} {l : SlabLin} (h : l.Bounded n) : (fuse l).Bounded n := by
  have : ∀ ts : List (Nat × SlabShiftOp), (∀ t ∈ ts, t.1 < n) → ∀ v ∈ ts.foldr fuseIn [], v.1 < n := fun ts => by
    induction ts with
    | nil => intro _ v hv; cases hv
    | cons t ts ih =>
      intro ht v hv
      rcases (fuseIn_spec t _).2 v hv with e | ⟨u, hu, e⟩
      · rw [e]; exact ht t List.mem_cons_self
      · rw [← e]; exact ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) u hu
  exact this l.terms h

/-- The exclusive or of two forms, equal terms cancelled and halves joined. -/
def xorF (x y : SlabLin) : SlabLin := fuse (SlabLinElim.norm (x.xor y))

theorem xorF_eval (x y : SlabLin) (w : Wit) : (xorF x y).eval w = x.eval w ^^^ y.eval w := by
  rw [xorF, fuse_eval, SlabLinElim.eval_norm, eval_xor]

theorem bounded_xorF {n : Nat} {x y : SlabLin} (hx : x.Bounded n) (hy : y.Bounded n) :
    (xorF x y).Bounded n := bounded_fuse (bounded_norm (bounded_xor hx hy))

/-- `op` after `inner`, `op` itself when `inner` is the identity. -/
def comp? (op inner : SlabShiftOp) : Option SlabShiftOp :=
  if inner = .id then some op else onOp op fun a => onOp inner fun b => fits? (a.afterSrc b)

theorem comp?_eval {op inner o : SlabShiftOp} (h : comp? op inner = some o) (x : BitVec 64) :
    o.eval x = op.eval (inner.eval x) := by
  unfold comp? at h
  split at h
  · rename_i hi; cases h; rw [hi]; rfl
  · rw [onOp_eq, onOp_eq] at h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [SlabShiftOp.eval_of_src (fits?_src h) x i hi, op.getLsbD_eval _ i hi]
    unfold SlabShiftOp.afterSrc
    cases hs : op.src i with
    | none => rfl
    | some j =>
      show (inner.src j).elim false x.getLsbD = (inner.eval x).getLsbD j
      rw [inner.getLsbD_eval x j (op.src_lt i hi j hs)]

def shiftTs (op : SlabShiftOp) : List (Nat × SlabShiftOp) → Option (List (Nat × SlabShiftOp))
  | [] => some []
  | t :: ts => (comp? op t.2).bind fun o => (shiftTs op ts).map ((t.1, o) :: ·)

theorem shiftTs_spec {op : SlabShiftOp} : ∀ {ts ts' : List (Nat × SlabShiftOp)}, shiftTs op ts = some ts' →
    (∀ w : Wit, termsXor w ts' = op.eval (termsXor w ts)) ∧ ∀ t ∈ ts', ∃ u ∈ ts, u.1 = t.1
  | [], ts', h => by
    cases h
    exact ⟨fun w => (SlabLinElim.SlabShiftOp.eval_zero op).symm, fun t ht => nomatch ht⟩
  | t :: ts, ts', h => by
    simp only [shiftTs, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨o, ho, rest, hr, rfl⟩ := h
    obtain ⟨h1, h2⟩ := shiftTs_spec hr
    refine ⟨fun w => ?_, fun u hu => ?_⟩
    · rw [termsXor_cons, h1, comp?_eval ho, ← SlabShiftOp.eval_xor, ← termsXor_cons]
    · rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨t, List.mem_cons_self, rfl⟩
      · obtain ⟨v, hv, e⟩ := h2 u hu
        exact ⟨v, List.mem_cons_of_mem _ hv, e⟩

/-- The bits a form can set. -/
def support (l : SlabLin) : BitVec 64 := l.terms.foldl (fun m t => m ||| onOp t.2 fun o => BitVec.ofNat 64 (maskN o.src)) l.constWord

theorem selMask_bit (f : Nat → Option Nat) (i : Nat) (hi : i < 64) : (selMask f).getLsbD i = (f i).isSome := by
  simp [selMask, BitVec.getLsbD_ofBoolListLE, List.getElem?_range hi, List.getD_eq_getElem?_getD]

theorem support_def (l : SlabLin) : support l = l.terms.foldl (fun m t => m ||| selMask t.2.src) l.constWord := by
  have : ∀ f : Nat → Option Nat, BitVec.ofNat 64 (maskN f) = selMask f := fun f => by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_ofNat, maskN_testBit f i hi, selMask_bit f i hi, decide_eq_true hi, Bool.true_and]
  simp only [support, onOp_eq, this]

theorem support_bit (w : Wit) (i : Nat) (hi : i < 64) : ∀ (ts : List (Nat × SlabShiftOp)) (m v : BitVec 64),
    (m.getLsbD i = false → v.getLsbD i = false) →
    (ts.foldl (fun m t => m ||| selMask t.2.src) m).getLsbD i = false → (v ^^^ termsXor w ts).getLsbD i = false
  | [], m, v, h, hs => by rw [termsXor_nil, BitVec.xor_zero]; exact h hs
  | t :: ts, m, v, h, hs => by
    rw [termsXor_cons, ← BitVec.xor_assoc]
    refine support_bit w i hi ts _ _ (fun hm => ?_) hs
    rw [BitVec.getLsbD_or, Bool.or_eq_false_iff, selMask_bit _ i hi] at hm
    rw [BitVec.getLsbD_xor, h hm.1, SlabShiftOp.getLsbD_eval _ _ i hi]
    cases ht : t.2.src i with
    | none => rfl
    | some _ => rw [ht] at hm; exact absurd hm.2 (by simp)

theorem support_eval (l : SlabLin) (w : Wit) (i : Nat) (hi : i < 64) (h : (support l).getLsbD i = false) :
    (l.eval w).getLsbD i = false := by
  rw [support_def] at h
  rw [eval_eq]
  exact support_bit w i hi l.terms _ _ id h

/-- No bit can be set in both. -/
def apart (x y : SlabLin) : Bool := support x &&& support y == 0#64

theorem apart_and {x y : SlabLin} (h : apart x y = true) (w : Wit) : x.eval w &&& y.eval w = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hb := congrArg (·.getLsbD i) (eq_of_beq h)
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, Bool.and_eq_false_iff] at hb ⊢
  exact hb.imp (support_eval x w i hi) (support_eval y w i hi)

theorem apart_add {x y : SlabLin} (h : apart x y = true) (w : Wit) : x.eval w ^^^ y.eval w = x.eval w + y.eval w := by
  have ha := apart_and h w
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ ha]
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  have hb := congrArg (·.getLsbD i) ha
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero, BitVec.getLsbD_xor, BitVec.getLsbD_or] at hb ⊢
  revert hb
  cases (x.eval w).getLsbD i <;> cases (y.eval w).getLsbD i <;> simp

/-! ## The builder -/

/-- The code of a form: its terms' words and operations, mixed below `2 ^ 32`. -/
def codeOf (l : SlabLin) : Nat := l.terms.foldl (fun h t => (h * 131 + t.1 * 521 + t.2.pack) % 4294967291) (l.constWord.toNat % 4294967291)

instance : Coded SlabLin := ⟨codeOf⟩
instance : Coded (SlabLin × SlabLin) := ⟨fun k => (codeOf k.1 * 8191 + codeOf k.2) % 4294967291⟩
instance : Coded (SlabLin × SlabLin × SlabLin) := ⟨fun k => (codeOf k.1 * 8191 + codeOf k.2.1 * 127 + codeOf k.2.2) % 4294967291⟩
instance : Coded (Nat × Nat) := ⟨fun k => k.1 * 61 + k.2⟩

/-- Rows are newest first. `carries`, `ands`, `divs` and `words` name the word of a carry, product, quotient or
form already made. -/
structure St where
  next : Nat
  rows : List SlabAndRow := []
  muls : List SlabMul64Row := []
  reads : List ShoutReadRow := []
  carries : Memo (SlabLin × SlabLin × SlabLin) Nat := {}
  ands : Memo (SlabLin × SlabLin) Nat := {}
  divs : Memo (Nat × Nat) Nat := {}
  words : Memo SlabLin Nat := {}

structure St.Sat (D : List ShoutTableDecl) (s : St) (w : Wit) : Prop where
  rows : ∀ r ∈ s.rows, r.Sat w
  muls : ∀ r ∈ s.muls, r.Sat w
  reads : ∀ r ∈ s.reads, r.Sat D w

/-- The words of the division `n / d` start at `q - 2` (`SlabDiv.divW`). -/
def divRows (n d base : Nat) : List SlabAndRow × List SlabMul64Row :=
  let r := ((SlabDiv.divW n d).run { nextWord := base }).2
  (r.rowsRev, r.mulRowsRev)

structure St.Inv (D : List ShoutTableDecl) (s : St) : Prop where
  rows : ∀ r ∈ s.rows, r.Bounded s.next
  muls : ∀ r ∈ s.muls, r.Bounded s.next
  reads : ∀ r ∈ s.reads, r.Bounded s.next D.length
  carries : ∀ (a b k : SlabLin) (c : Nat), s.carries[(a, b, k)]? = some c →
    c < s.next ∧ carryRow a b k c ∈ s.rows
  ands : ∀ (a b : SlabLin) (z : Nat), s.ands[(a, b)]? = some z →
    z < s.next ∧ (⟨a, b, SlabLin.word z⟩ : SlabAndRow) ∈ s.rows
  divs : ∀ (n d q : Nat), s.divs[(n, d)]? = some q → 2 ≤ q ∧ q + 5 < s.next ∧
    (∀ r ∈ (divRows n d (q - 2)).1, r ∈ s.rows) ∧ ∀ r ∈ (divRows n d (q - 2)).2, r ∈ s.muls
  words : ∀ (e : SlabLin) (i : Nat), s.words[e]? = some i → i < s.next ∧ SlabAndRow.eqLin (SlabLin.word i) e ∈ s.rows

/-- Every table is public, so an entry does not depend on the witness. -/
def Pub (D : List ShoutTableDecl) : Prop := ∀ d ∈ D, tableWords d = []

def Agree (n : Nat) (w w' : Wit) : Prop := ∀ i, i < n → w' i = w i

theorem Agree.refl (n : Nat) (w : Wit) : Agree n w w := fun _ _ => rfl
theorem Agree.trans {m n : Nat} {u v w : Wit} (h : Agree m u v) (hmn : m ≤ n) (k : Agree n v w) :
    Agree m u w := fun i hi => (k i (by omega)).trans (h i hi)

theorem lin_congr {n : Nat} {l : SlabLin} (h : l.Bounded n) {w w' : Wit} (ha : Agree n w w') :
    l.eval w' = l.eval w :=
  eval_congr fun i hi => by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hi
    exact ha _ (h t ht)

theorem St.Sat.congr {D : List ShoutTableDecl} (hD : Pub D) {s : St} (hi : s.Inv D) {w w' : Wit}
    (h : s.Sat D w) (ha : Agree s.next w w') : s.Sat D w' where
  rows r hr := by
    obtain ⟨h1, h2, h3⟩ := hi.rows r hr
    have := h.rows r hr
    unfold SlabAndRow.Sat at this ⊢
    rwa [lin_congr h1 ha, lin_congr h2 ha, lin_congr h3 ha]
  muls r hr := by
    obtain ⟨h1, h2, h3, h4⟩ := hi.muls r hr
    have := h.muls r hr
    unfold SlabMul64Row.Sat at this ⊢
    rwa [lin_congr h1 ha, lin_congr h2 ha, lin_congr h3 ha, lin_congr h4 ha]
  reads r hr := by
    obtain ⟨_, h2, h3⟩ := hi.reads r hr
    obtain ⟨d, e, hl, hlt, hv⟩ := h.reads r hr
    refine ⟨d, e, hl, by rwa [lin_congr h2 ha], fun j hj => ?_⟩
    rw [lin_congr (h3 _ (List.getElem_mem hj)) ha, lin_congr h2 ha, hv j hj]
    have := hD d (List.mem_of_getElem? e)
    unfold tableWords at this
    unfold ShoutTableDecl.entryWord
    cases hs : d.source with
    | publicTable rows => rfl
    | witnessSlice off =>
      rw [hs] at this
      have h0 : 0 < 2 ^ d.addrBits * d.tupleWords :=
        Nat.mul_pos (Nat.two_pow_pos _) (by omega)
      simp at this
      omega

/-- `s'` extends `s` by words and rows. A witness of `s'` satisfies `post`; a witness of `s` that
satisfies `pre` extends to one of `s'`. -/
structure Ext (D : List ShoutTableDecl) (s s' : St) (pre post : Wit → Prop) : Prop where
  le : s.next ≤ s'.next
  rows : ∀ r ∈ s.rows, r ∈ s'.rows
  muls : ∀ r ∈ s.muls, r ∈ s'.muls
  reads : ∀ r ∈ s.reads, r ∈ s'.reads
  inv : s'.Inv D
  sound : ∀ w, s'.Sat D w → post w
  complete : ∀ w, s.Sat D w → pre w → ∃ w', Agree s.next w w' ∧ s'.Sat D w'

variable {D : List ShoutTableDecl} {s s1 s2 : St}

theorem Ext.back {P Q : Wit → Prop} (h : Ext D s s1 P Q) {w : Wit} (hs : s1.Sat D w) : s.Sat D w :=
  ⟨fun r hr => hs.rows r (h.rows r hr), fun r hr => hs.muls r (h.muls r hr),
    fun r hr => hs.reads r (h.reads r hr)⟩

theorem Ext.refl {P Q : Wit → Prop} (hi : s.Inv D) (hQ : ∀ w, s.Sat D w → Q w) : Ext D s s P Q :=
  ⟨Nat.le_refl _, fun _ h => h, fun _ h => h, fun _ h => h, hi, hQ, fun w h _ => ⟨w, Agree.refl _ _, h⟩⟩

theorem Ext.seq {P1 Q1 P2 Q2 P Q : Wit → Prop} (h1 : Ext D s s1 P1 Q1) (h2 : Ext D s1 s2 P2 Q2)
    (hP1 : ∀ w, s.Sat D w → P w → P1 w)
    (hP2 : ∀ w w1, Agree s.next w w1 → P w → s1.Sat D w1 → Q1 w1 → P2 w1)
    (hQ : ∀ w, s2.Sat D w → Q1 w → Q2 w → Q w) : Ext D s s2 P Q where
  le := Nat.le_trans h1.le h2.le
  rows r hr := h2.rows r (h1.rows r hr)
  muls r hr := h2.muls r (h1.muls r hr)
  reads r hr := h2.reads r (h1.reads r hr)
  inv := h2.inv
  sound w hw := hQ w hw (h1.sound w (h2.back hw)) (h2.sound w hw)
  complete w hw hp := by
    obtain ⟨w1, a1, k1⟩ := h1.complete w hw (hP1 w hw hp)
    obtain ⟨w2, a2, k2⟩ := h2.complete w1 k1 (hP2 w w1 a1 hp k1 (h1.sound w1 k1))
    exact ⟨w2, a1.trans h1.le a2, k2⟩

/-- `Ext.seq` for steps that ask nothing of the witness. -/
theorem Ext.andThen {Q1 Q2 Q : Wit → Prop} (h1 : Ext D s s1 (fun _ => True) Q1)
    (h2 : Ext D s1 s2 (fun _ => True) Q2) (hQ : ∀ w, Q1 w → Q2 w → Q w) :
    Ext D s s2 (fun _ => True) Q :=
  h1.seq h2 (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) (fun w _ => hQ w)

theorem Ext.weaken {P Q P' Q' : Wit → Prop} (h : Ext D s s1 P Q) (hP : ∀ w, s.Sat D w → P' w → P w)
    (hQ : ∀ w, s1.Sat D w → Q w → Q' w) : Ext D s s1 P' Q' :=
  { h with sound := fun w hw => hQ w hw (h.sound w hw), complete := fun w hw hp => h.complete w hw (hP w hw hp) }

/-! ## One row -/

/-- The row `r`, which may read the new word `s.next`. -/
def St.define (s : St) (r : SlabAndRow) : St := { s with next := s.next + 1, rows := r :: s.rows }

/-- The row `r` over the words there are. -/
def St.require (s : St) (r : SlabAndRow) : St := { s with rows := r :: s.rows }

theorem upd_agree (n : Nat) (w : Wit) (v : BitVec 64) : Agree n w (upd w n v) := fun i hi => by
  simp [upd, Nat.ne_of_lt hi]

theorem upd_self (n : Nat) (w : Wit) (v : BitVec 64) : upd w n v n = v := by simp [upd]

theorem St.Inv.mono (hi : s.Inv D) {n : Nat} (hn : s.next ≤ n) {rows : List SlabAndRow}
    (hr : ∀ r ∈ s.rows, r ∈ rows) (hb : ∀ r ∈ rows, r.Bounded n) : ({ s with next := n, rows } : St).Inv D where
  rows := hb
  muls r h := mulRow_bounded_mono (hi.muls r h) hn
  reads r h := read_bounded_mono (hi.reads r h) hn
  carries a b k c h := ⟨Nat.lt_of_lt_of_le (hi.carries a b k c h).1 hn, hr _ (hi.carries a b k c h).2⟩
  ands a b z h := ⟨Nat.lt_of_lt_of_le (hi.ands a b z h).1 hn, hr _ (hi.ands a b z h).2⟩
  divs a b q h := by
    obtain ⟨h1, h2, h3, h4⟩ := hi.divs a b q h
    exact ⟨h1, Nat.lt_of_lt_of_le h2 hn, fun r hx => hr _ (h3 r hx), h4⟩
  words e i h := ⟨Nat.lt_of_lt_of_le (hi.words e i h).1 hn, hr _ (hi.words e i h).2⟩

theorem define_ext (hD : Pub D) (hi : s.Inv D) {r : SlabAndRow} (hb : r.Bounded (s.next + 1))
    (hv : ∀ w : Wit, ∃ v, r.Sat (upd w s.next v)) :
    Ext D s (s.define r) (fun _ => True) (fun w => r.Sat w) where
  le := Nat.le_succ _
  rows _ h := List.mem_cons_of_mem _ h
  muls _ h := h
  reads _ h := h
  inv := hi.mono (Nat.le_succ _) (fun _ h => List.mem_cons_of_mem _ h) fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact andRow_bounded_mono (hi.rows x hx) (Nat.le_succ _)
  sound _ h := h.rows _ List.mem_cons_self
  complete w hw _ := by
    obtain ⟨v, hv⟩ := hv w
    have hs := hw.congr hD hi (upd_agree s.next w v)
    exact ⟨_, upd_agree s.next w v, ⟨List.forall_mem_cons.mpr ⟨hv, hs.rows⟩, hs.muls, hs.reads⟩⟩

theorem require_ext (hi : s.Inv D) {r : SlabAndRow} (hb : r.Bounded s.next) :
    Ext D s (s.require r) (fun w => r.Sat w) (fun w => r.Sat w) where
  le := Nat.le_refl _
  rows _ h := List.mem_cons_of_mem _ h
  muls _ h := h
  reads _ h := h
  inv := hi.mono (Nat.le_refl _) (fun _ h => List.mem_cons_of_mem _ h) fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hb
    · exact hi.rows x hx
  sound _ h := h.rows _ List.mem_cons_self
  complete w hw hp := ⟨w, Agree.refl _ _, ⟨List.forall_mem_cons.mpr ⟨hp, hw.rows⟩, hw.muls, hw.reads⟩⟩

/-! ## A word for a form -/

/-- A word that holds `e`: `e` itself when it is one. -/
def commit (e : SlabLin) (s : St) : Nat × St :=
  match bareWord? e with
  | some i => (i, s)
  | none =>
    match s.words[e]? with
    | some i => (i, s)
    | none =>
      (s.next, { s.define (SlabAndRow.eqLin (SlabLin.word s.next) e) with words := s.words.insert e s.next })

theorem commit_ext (hD : Pub D) (hi : s.Inv D) {e : SlabLin} (he : e.Bounded s.next) :
    Ext D s (commit e s).2 (fun _ => True) (fun w => w (commit e s).1 = e.eval w) ∧
      (commit e s).1 < (commit e s).2.next := by
  unfold commit
  cases hw : bareWord? e with
  | some i =>
    have := bareWord?_eq hw
    subst this
    exact ⟨Ext.refl hi fun w _ => (eval_word w i).symm, he (i, .id) List.mem_cons_self⟩
  | none =>
    dsimp only
    cases hm : s.words[e]? with
    | some i =>
      obtain ⟨h1, h2⟩ := hi.words _ _ hm
      exact ⟨Ext.refl hi fun w hw => by
        have := (eqLin_sat_iff w _ _).mp (hw.rows _ h2)
        rwa [eval_word] at this, h1⟩
    | none =>
      have hself : s.next < s.next + 1 := Nat.lt_succ_self _
      have h := define_ext hD hi (r := SlabAndRow.eqLin (SlabLin.word s.next) e)
        ⟨bounded_zero _, bounded_zero _, bounded_xor (bounded_word hself) (lin_bounded_mono he (Nat.le_succ _))⟩
        fun w => ⟨e.eval w, by rw [eqLin_sat_iff, eval_word, upd_self, lin_congr he (upd_agree _ _ _)]⟩
      refine ⟨?_, hself⟩
      exact {
        le := h.le, rows := h.rows, muls := h.muls, reads := h.reads
        inv := { h.inv with
          words := fun e' i hc => by
            rcases Memo.getElem?_insert hc with ⟨rfl, rfl⟩ | hc
            · exact ⟨hself, List.mem_cons_self⟩
            · exact h.inv.words e' i hc }
        sound := fun w hw => by
          have := (eqLin_sat_iff w _ _).mp (hw.rows _ List.mem_cons_self)
          rwa [eval_word] at this
        complete := fun w hw hp => by
          obtain ⟨w', h1, h2⟩ := h.complete w hw hp
          exact ⟨w', h1, ⟨h2.rows, h2.muls, h2.reads⟩⟩ }

/-- The terms a form may have before it becomes a word. -/
def maxTerms : Nat := 8

def tidy (e : SlabLin) (s : St) : SlabLin × St :=
  if e.terms.length ≤ maxTerms then (e, s) else
    let r := commit e s
    (SlabLin.word r.1, r.2)

/-- The form `r.1` is bounded and holds `f`. -/
abbrev Yields (D : List ShoutTableDecl) (s : St) (r : SlabLin × St) (f : Wit → BitVec 64) : Prop :=
  Ext D s r.2 (fun _ => True) (fun w => r.1.eval w = f w) ∧ r.1.Bounded r.2.next

theorem Yields.same (hi : s.Inv D) {e : SlabLin} (he : e.Bounded s.next) {f : Wit → BitVec 64}
    (h : ∀ w, e.eval w = f w) : Yields D s (e, s) f := ⟨Ext.refl hi fun w _ => h w, he⟩

theorem tidy_yields (hD : Pub D) (hi : s.Inv D) {e : SlabLin} (he : e.Bounded s.next) :
    Yields D s (tidy e s) fun w => e.eval w := by
  unfold tidy
  split
  · exact .same hi he fun _ => rfl
  · obtain ⟨h1, h2⟩ := commit_ext hD hi he
    exact ⟨h1.weaken (fun _ _ h => h) fun w _ h => by rw [eval_word]; exact h, bounded_word h2⟩

/-- `op` of the value of `e`. -/
def shiftF (op : SlabShiftOp) (e : SlabLin) (s : St) : SlabLin × St :=
  match shiftTs op e.terms with
  | some ts => (SlabLinElim.norm ⟨op.eval e.constWord, ts⟩, s)
  | none =>
    let r := commit e s
    (SlabLin.shift r.1 op, r.2)

theorem shiftF_yields (hD : Pub D) (hi : s.Inv D) (op : SlabShiftOp) {e : SlabLin} (he : e.Bounded s.next) :
    Yields D s (shiftF op e s) fun w => op.eval (e.eval w) := by
  unfold shiftF
  cases hs : shiftTs op e.terms with
  | some ts =>
    obtain ⟨h1, h2⟩ := shiftTs_spec hs
    refine .same hi (bounded_norm fun t ht => ?_) fun w => ?_
    · obtain ⟨u, hu, e1⟩ := h2 t ht
      rw [← e1]; exact he u hu
    · rw [SlabLinElim.eval_norm, eval_eq, eval_eq e, h1, SlabShiftOp.eval_xor]
  | none =>
    obtain ⟨h1, h2⟩ := commit_ext hD hi he
    exact ⟨h1.weaken (fun _ _ h => h) fun w _ h => by rw [eval_shift, h], bounded_shift h2 op⟩

/-! ## Carries -/

/-- The carries of `A + B + k` satisfy the row of `carryRow`. -/
theorem carryWord_sat (A B : BitVec 64) (k : Bool) :
    ((A ^^^ ((carryWord A B k <<< 1) ^^^ bit k)) &&& (B ^^^ ((carryWord A B k <<< 1) ^^^ bit k))) ^^^
      (carryWord A B k ^^^ ((carryWord A B k <<< 1) ^^^ bit k)) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hL : ((carryWord A B k <<< 1) ^^^ bit k).getLsbD i = BitVec.carry i A B k := by
    cases i with
    | zero => rw [BitVec.getLsbD_xor, shl1_bit_zero, bit_low, BitVec.carry_zero, Bool.false_xor]
    | succ n =>
      rw [BitVec.getLsbD_xor, bit_high k (n + 1) (by omega), shl1_bit_succ _ _ hi, Bool.xor_false]
      exact carryWord_bit A B _ n (by omega)
  have hC := carryWord_bit A B k i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] at hL ⊢
  rw [hL, hC, BitVec.carry_succ]
  cases A.getLsbD i <;> cases B.getLsbD i <;> cases BitVec.carry i A B k <;> rfl

/-- The word of the carries of `a + b + k`, `k` being 0 or 1. -/
def carry (a b : SlabLin) (k : Bool) (s : St) : Nat × St :=
  let kl := SlabLin.const (bit k)
  match s.carries[(a, b, kl)]? with
  | some c => (c, s)
  | none => (s.next, { s.define (carryRow a b kl s.next) with carries := s.carries.insert (a, b, kl) s.next })

/-- `C` holds the carries of `A + B + k`: its top bit is the carry out, and the sum is a form of it. -/
structure Carries (A B : BitVec 64) (k : Bool) (C : BitVec 64) : Prop where
  top : C.getLsbD 63 = decide (2 ^ 64 ≤ A.toNat + B.toNat + k.toNat)
  sum : A ^^^ B ^^^ ((C <<< 1) ^^^ (bit k)) = A + B + (bit k)

theorem carries_of_row {a b : SlabLin} {k : Bool} {c : Nat} {w : Wit}
    (h : (carryRow a b (SlabLin.const (bit k)) c).Sat w) :
    Carries (a.eval w) (b.eval w) k (w c) := by
  obtain ⟨h1, h2⟩ := carryRow_spec (by rw [eval_const]; exact bit_high k) h
  rw [eval_const, bit_low] at h1 h2
  constructor
  · rw [SlabDiv.top_toNat] at h1
    by_cases hc : 2 ^ 64 ≤ (a.eval w).toNat + (b.eval w).toNat + k.toNat
    · simp only [hc, ↓reduceIte, decide_true] at h1 ⊢
      cases ht : (w c).getLsbD 63 <;> simp_all
    · simp only [hc, ↓reduceIte, decide_false] at h1 ⊢
      cases ht : (w c).getLsbD 63 <;> simp_all
  · apply BitVec.eq_of_toNat_eq
    rw [h2, BitVec.toNat_add, BitVec.toNat_add]
    cases k <;> simp [bit]

theorem carry_ext (hD : Pub D) (hi : s.Inv D) {a b : SlabLin} (ha : a.Bounded s.next) (hb : b.Bounded s.next)
    (k : Bool) :
    Ext D s (carry a b k s).2 (fun _ => True)
        (fun w => Carries (a.eval w) (b.eval w) k (w (carry a b k s).1)) ∧
      (carry a b k s).1 < (carry a b k s).2.next := by
  unfold carry
  simp only
  cases hm : s.carries[(a, b, SlabLin.const (bit k))]? with
  | some c =>
    obtain ⟨h1, h2⟩ := hi.carries _ _ _ _ hm
    exact ⟨Ext.refl hi fun w hw => carries_of_row (hw.rows _ h2), h1⟩
  | none =>
    have hself : s.next < s.next + 1 := Nat.lt_succ_self _
    have hL : ((sl1 s.next).xor (SlabLin.const (bit k))).Bounded (s.next + 1) :=
      bounded_xor (bounded_shift hself _) (bounded_const _ _)
    have h := define_ext hD hi (r := carryRow a b (SlabLin.const (bit k)) s.next)
      ⟨bounded_xor (lin_bounded_mono ha (Nat.le_succ _)) hL, bounded_xor (lin_bounded_mono hb (Nat.le_succ _)) hL,
        bounded_xor (bounded_word hself) hL⟩
      (fun w => ⟨carryWord (a.eval w) (b.eval w) k, by
        simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const, upd_self,
          lin_congr ha (upd_agree _ _ _), lin_congr hb (upd_agree _ _ _)]
        exact carryWord_sat _ _ _⟩)
    refine ⟨?_, hself⟩
    exact {
      le := h.le, rows := h.rows, muls := h.muls, reads := h.reads
      inv := { h.inv with
        carries := fun a' b' k' c hc => by
          rcases Memo.getElem?_insert hc with ⟨e, rfl⟩ | hc
          · cases e
            exact ⟨hself, List.mem_cons_self⟩
          · exact h.inv.carries a' b' k' c hc }
      sound := fun w hw => carries_of_row (hw.rows _ List.mem_cons_self)
      complete := fun w hw hp => by
        obtain ⟨w', h1, h2⟩ := h.complete w hw hp
        exact ⟨w', h1, ⟨h2.rows, h2.muls, h2.reads⟩⟩ }

/-- `A + B + k` as a form of its carry word. -/
def sumF (a b : SlabLin) (k : Bool) (c : Nat) : SlabLin :=
  xorF (xorF a b) ((sl1 c).xor (SlabLin.const (bit k)))

theorem sumF_eval {a b : SlabLin} {k : Bool} {c : Nat} {w : Wit} (h : Carries (a.eval w) (b.eval w) k (w c)) :
    (sumF a b k c).eval w = a.eval w + b.eval w + (bit k) := by
  rw [sumF, xorF_eval, xorF_eval, eval_xor, eval_sl1, eval_const, h.sum]

/-! ## Products -/

/-- `x ∧ y`. -/
def andF (x y : SlabLin) (s : St) : SlabLin × St :=
  if const? x = some ones then (y, s) else
  if const? y = some ones then (x, s) else
  match (const? x).bind y.andConst? with
  | some l => (SlabLinElim.norm l, s)
  | none =>
  match (const? y).bind x.andConst? with
  | some l => (SlabLinElim.norm l, s)
  | none =>
  if x = y then (x, s) else
  if apart x y then (SlabLin.zero, s) else
  match s.ands[(x, y)]? with
  | some z => (SlabLin.word z, s)
  | none =>
    (SlabLin.word s.next, { s.define ⟨x, y, SlabLin.word s.next⟩ with ands := s.ands.insert (x, y) s.next })

theorem andConst_bounded {n : Nat} {l l' : SlabLin} {c : BitVec 64} (h : l.andConst? c = some l')
    (hl : l.Bounded n) : l'.Bounded n := fun t ht => by
  obtain ⟨u, hu, e⟩ := SlabLin.andConst?_terms h t ht
  rw [← e]; exact hl u hu

theorem andF_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (andF x y s) fun w => x.eval w &&& y.eval w := by
  unfold andF
  split
  · rename_i h
    exact .same hi hy fun w => by rw [const?_eval h]; exact BitVec.allOnes_and.symm
  split
  · rename_i h
    exact .same hi hx fun w => by rw [const?_eval h]; exact BitVec.and_allOnes.symm
  split
  · rename_i l h
    obtain ⟨c, hc, hl⟩ := Option.bind_eq_some_iff.mp h
    exact .same hi (bounded_norm (andConst_bounded hl hy)) fun w => by
      rw [SlabLinElim.eval_norm, SlabLin.andConst?_eval hl, const?_eval hc, BitVec.and_comm]
  split
  · rename_i l h
    obtain ⟨c, hc, hl⟩ := Option.bind_eq_some_iff.mp h
    exact .same hi (bounded_norm (andConst_bounded hl hx)) fun w => by
      rw [SlabLinElim.eval_norm, SlabLin.andConst?_eval hl, const?_eval hc]
  split
  · rename_i h
    subst h
    exact .same hi hx fun w => BitVec.and_self.symm
  split
  · rename_i h
    exact .same hi (bounded_zero _) fun w => (eval_zero w).trans (apart_and h w).symm
  have hrow : ∀ (z : Nat) (w : Wit), (⟨x, y, SlabLin.word z⟩ : SlabAndRow).Sat w ↔
      (SlabLin.word z).eval w = x.eval w &&& y.eval w := fun z w => by
    unfold SlabAndRow.Sat
    rw [BitVec.xor_eq_zero_iff, eq_comm]
  split
  · rename_i z hm
    obtain ⟨h1, h2⟩ := hi.ands _ _ _ hm
    exact ⟨Ext.refl hi fun w hw => (hrow z w).mp (hw.rows _ h2), bounded_word h1⟩
  · have hself : s.next < s.next + 1 := Nat.lt_succ_self _
    have h := define_ext hD hi (r := ⟨x, y, SlabLin.word s.next⟩)
      ⟨lin_bounded_mono hx (Nat.le_succ _), lin_bounded_mono hy (Nat.le_succ _), bounded_word hself⟩
      (fun w => ⟨x.eval w &&& y.eval w, by
        rw [hrow, eval_word, upd_self, lin_congr hx (upd_agree _ _ _), lin_congr hy (upd_agree _ _ _)]⟩)
    refine ⟨?_, bounded_word hself⟩
    exact {
      le := h.le, rows := h.rows, muls := h.muls, reads := h.reads
      inv := { h.inv with
        ands := fun a' b' c hc => by
          rcases Memo.getElem?_insert hc with ⟨e, rfl⟩ | hc
          · cases e
            exact ⟨hself, List.mem_cons_self⟩
          · exact h.inv.ands a' b' c hc }
      sound := fun w hw => (hrow _ w).mp (hw.rows _ List.mem_cons_self)
      complete := fun w hw hp => by
        obtain ⟨w', h1, h2⟩ := h.complete w hw hp
        exact ⟨w', h1, ⟨h2.rows, h2.muls, h2.reads⟩⟩ }

/-! ## Values -/

/-- `x` when `b`, else nothing. -/
def maskOf (b : Bool) : BitVec 64 := if b then ones else 0#64

/-- The top bit. -/
def top (t : BitVec 64) : Bool := t.getLsbD 63

theorem top_xor (a b : BitVec 64) : top (a ^^^ b) = (top a ^^ top b) := BitVec.getLsbD_xor
theorem top_and (a b : BitVec 64) : top (a &&& b) = (top a && top b) := BitVec.getLsbD_and
theorem top_ones : top ones = true := by decide
theorem top_zero : top 0#64 = false := by decide

theorem sar63_top (t : BitVec 64) : (SlabShiftOp.sar 63).eval t = maskOf (top t) := SlabDiv.sar63 t

theorem srl63_top (t : BitVec 64) : (SlabShiftOp.srl 63).eval t = bit (top t) := by
  rw [eval_srl _ _ (by decide)]
  apply BitVec.eq_of_toNat_eq
  rw [show ((63 : UInt8).toNat) = 63 from rfl, SlabDiv.top_toNat]
  unfold top bit
  cases t.getLsbD 63 <;> rfl

/-- A word: its form, and for a comparison the form whose top bit it is. -/
structure Val where
  form : SlabLin
  truth : Option SlabLin := none

def Val.sem (w : Wit) (v : Val) : BitVec 64 := v.form.eval w

/-- The value is the top bit of its truth form. -/
def Val.Ok (w : Wit) (v : Val) : Prop := ∀ t, v.truth = some t → v.sem w = bit (top (t.eval w))

def Val.Bounded (n : Nat) (v : Val) : Prop := v.form.Bounded n ∧ ∀ t, v.truth = some t → t.Bounded n

theorem Val.Bounded.mono {m n : Nat} {v : Val} (h : v.Bounded m) (hn : m ≤ n) : v.Bounded n :=
  ⟨lin_bounded_mono h.1 hn, fun t ht => lin_bounded_mono (h.2 t ht) hn⟩

theorem Val.sem_congr {n : Nat} {v : Val} (h : v.Bounded n) {w w' : Wit} (ha : Agree n w w') :
    v.sem w' = v.sem w := lin_congr h.1 ha

theorem Val.Ok.congr {n : Nat} {v : Val} (h : v.Bounded n) {w w' : Wit} (ha : Agree n w w') (ho : v.Ok w) :
    v.Ok w' := fun t ht => by rw [Val.sem_congr h ha, lin_congr (h.2 t ht) ha]; exact ho t ht

def Val.const (c : BitVec 64) : Val := ⟨SlabLin.const c, none⟩

theorem Val.const_ok (c : BitVec 64) (w : Wit) : (Val.const c).Ok w := fun _ h => nomatch h
theorem Val.const_bounded (c : BitVec 64) (n : Nat) : (Val.const c).Bounded n :=
  ⟨bounded_const _ _, fun _ h => nomatch h⟩

def Val.of (e : SlabLin) : Val := ⟨e, none⟩

/-- The truth form of a value known to be 0 or 1. -/
def Val.bool? (v : Val) : Option SlabLin :=
  match v.truth with
  | some t => some t
  | none =>
    match const? v.form with
    | some c => if c = 0#64 then some (SlabLin.const 0#64) else if c = 1#64 then some (SlabLin.const ones) else none
    | none => none

theorem Val.bool?_spec {v : Val} {t : SlabLin} (h : v.bool? = some t) :
    (∀ w, v.Ok w → v.sem w = bit (top (t.eval w))) ∧ ∀ n, v.Bounded n → t.Bounded n := by
  unfold Val.bool? at h
  split at h
  · rename_i t' ht
    cases h
    exact ⟨fun w ho => ho t ht, fun n hb => hb.2 t ht⟩
  · split at h
    · rename_i c hc
      split at h
      · rename_i h0
        cases h
        exact ⟨fun w _ => (const?_eval hc w).trans (by rw [h0, eval_const]; rfl), fun n _ => bounded_const _ _⟩
      · split at h
        · rename_i h1
          cases h
          exact ⟨fun w _ => (const?_eval hc w).trans (by rw [h1, eval_const]; rfl), fun n _ => bounded_const _ _⟩
        · cases h
    · cases h

/-- What an operation gives: a bounded value holding `f`. -/
structure Gives (D : List ShoutTableDecl) (s : St) (r : Val × St) (Ok : Wit → Prop) (f : Wit → BitVec 64) : Prop where
  ext : Ext D s r.2 (fun _ => True) (fun w => Ok w → r.1.Ok w ∧ r.1.sem w = f w)
  bounded : r.1.Bounded r.2.next

theorem Gives.same (hi : s.Inv D) {v : Val} (hv : v.Bounded s.next) {Ok : Wit → Prop} {f : Wit → BitVec 64}
    (h : ∀ w, Ok w → v.Ok w ∧ v.sem w = f w) : Gives D s (v, s) Ok f := ⟨Ext.refl hi fun w _ => h w, hv⟩

theorem Gives.const (hi : s.Inv D) {c : BitVec 64} {Ok : Wit → Prop} {f : Wit → BitVec 64}
    (h : ∀ w, Ok w → c = f w) : Gives D s (Val.const c, s) Ok f :=
  .same hi (Val.const_bounded _ _) fun w ho => ⟨Val.const_ok c w, h w ho⟩

theorem Yields.gives {r : SlabLin × St} {f g : Wit → BitVec 64} (h : Yields D s r f) {Ok : Wit → Prop}
    (hg : ∀ w, Ok w → f w = g w) : Gives D s (Val.of r.1, r.2) Ok g :=
  ⟨h.1.weaken (fun _ _ h => h) fun w _ hw ho => ⟨(fun _ h => nomatch h), hw.trans (hg w ho)⟩,
    h.2, fun _ h => nomatch h⟩

/-- `h1`, then a step whose value is read under what `h1` gave. -/
theorem Ext.givesAfter {Q : Wit → Prop} (h1 : Ext D s s1 (fun _ => True) Q) {r : Val × St} {Ok Ok' : Wit → Prop}
    {f g : Wit → BitVec 64} (h2 : Gives D s1 r Ok' f) (hO : ∀ w, Q w → Ok w → Ok' w)
    (hg : ∀ w, Q w → Ok w → f w = g w) : Gives D s r Ok g :=
  ⟨h1.andThen h2.ext fun w q h ho => ⟨(h (hO w q ho)).1, (h (hO w q ho)).2.trans (hg w q ho)⟩, h2.bounded⟩

/-- The 0/1 word whose truth form is `t`. -/
def ofTruth (t : SlabLin) (s : St) : Val × St :=
  let r := shiftF (.srl 63) t s
  (⟨r.1, some t⟩, r.2)

theorem ofTruth_gives (hD : Pub D) (hi : s.Inv D) {t : SlabLin} (ht : t.Bounded s.next) {Ok : Wit → Prop}
    {b : Wit → Bool} (hb : ∀ w, Ok w → top (t.eval w) = b w) :
    Gives D s (ofTruth t s) Ok fun w => bit (b w) := by
  obtain ⟨h1, h2⟩ := shiftF_yields hD hi (.srl 63) ht
  refine ⟨h1.weaken (fun _ _ h => h) fun w _ h ho => ?_, h2, fun t' e => ?_⟩
  · have : (ofTruth t s).1.sem w = bit (top (t.eval w)) := h.trans (srl63_top _)
    refine ⟨fun t' e => ?_, by rw [this, hb w ho]⟩
    cases e
    exact this
  · cases e
    exact lin_bounded_mono ht h1.le

/-- A form whose top bit says that `v` is not 0. -/
def truthOf (v : Val) (s : St) : SlabLin × St :=
  match v.truth with
  | some t => (t, s)
  | none =>
    match const? v.form with
    | some c => (SlabLin.const (maskOf (c != 0#64)), s)
    | none =>
      let r := carry v.form (SlabLin.const ones) false s
      (SlabLin.word r.1, r.2)

theorem top_bit (b : Bool) : top (maskOf b) = b := by cases b <;> decide
theorem bit_ne (b : Bool) : (bit b != 0#64) = b := by cases b <;> decide

theorem truthOf_ext (hD : Pub D) (hi : s.Inv D) {v : Val} (hv : v.Bounded s.next) :
    Ext D s (truthOf v s).2 (fun _ => True)
        (fun w => v.Ok w → top ((truthOf v s).1.eval w) = (v.sem w != 0#64)) ∧
      (truthOf v s).1.Bounded (truthOf v s).2.next := by
  unfold truthOf
  split
  · rename_i t ht
    exact ⟨Ext.refl hi fun w _ ho => by rw [ho t ht, bit_ne], hv.2 t ht⟩
  · split
    · rename_i c hc
      exact ⟨Ext.refl hi fun w _ _ => by rw [eval_const, top_bit, Val.sem, const?_eval hc], bounded_const _ _⟩
    · obtain ⟨h1, h2⟩ := carry_ext hD hi hv.1 (bounded_const s.next ones) false
      refine ⟨h1.weaken (fun _ _ h => h) fun w _ h _ => ?_, bounded_word h2⟩
      rw [eval_word, top, h.top, eval_const]
      have e : ones.toNat = 2 ^ 64 - 1 := by decide
      rw [e]
      by_cases h0 : v.sem w = 0#64
      · have : (v.form.eval w).toNat = 0 := by rw [show v.form.eval w = 0#64 from h0]; rfl
        rw [h0, this]; rfl
      · have : (v.form.eval w).toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa [Val.sem] using e))
        rw [bne_iff_ne.mpr h0, decide_eq_true_eq]
        simp only [Bool.toNat_false]
        omega

/-- All ones when the top bit of `t` is set, else 0. -/
theorem mask_yields (hD : Pub D) (hi : s.Inv D) {t : SlabLin} (ht : t.Bounded s.next) :
    Yields D s (shiftF (.sar 63) t s) fun w => maskOf (top (t.eval w)) := by
  have h := shiftF_yields hD hi (.sar 63) ht
  exact ⟨h.1.weaken (fun _ _ h => h) fun w _ h => h.trans (sar63_top _), h.2⟩

/-! ## Division -/

theorem divRows_eq (n d b : Nat) : divRows n d b =
    ([⟨sr63 (b + 7), (SlabDiv.topMask b).not, SlabLin.zero⟩,
      carryRow (SlabLin.word (b + 3)) (SlabLin.word d).not (SlabLin.const 1#64) (b + 7),
      topBitRow .always (b + 6) 0#64,
      SlabAndRow.eqLin (((SlabLin.word (b + 4)).xor (SlabLin.word (b + 3))).xor (sl1 (b + 6))) (SlabLin.word (b + 1)),
      carryRow (SlabLin.word (b + 4)) (SlabLin.word (b + 3)) SlabLin.zero (b + 6),
      SlabAndRow.eqLin (SlabLin.word (b + 5)) SlabLin.zero,
      ⟨SlabLin.word (b + 2), SlabDiv.topMask b, SlabLin.zero⟩,
      ⟨SlabLin.word n, (SlabDiv.topMask b).not, SlabLin.word (b + 1)⟩,
      carryRow (SlabLin.word d).not SlabLin.zero (SlabLin.const 1#64) b],
     [⟨SlabLin.word (b + 2), SlabLin.word d, SlabLin.word (b + 4), SlabLin.word (b + 5)⟩]) := rfl

theorem carries_carryWord (A B : BitVec 64) (k : Bool) : Carries A B k (carryWord A B k) := by
  exact carries_of_row (a := SlabLin.const A) (b := SlabLin.const B) (c := 0) (w := fun _ => carryWord A B k) (by
    simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const]
    exact carryWord_sat A B k)

/-- The rows of `SlabDiv.divW` have a witness for every dividend and divisor. -/
theorem divW_complete (n d base : Nat) (hn : n < base) (hd : d < base) (w : Wit) :
    ∃ w', Agree base w w' ∧ (∀ r ∈ (divRows n d base).1, r.Sat w') ∧ ∀ r ∈ (divRows n d base).2, r.Sat w' := by
  generalize hN : w n = N
  generalize hE : w d = E
  have hz := (carries_carryWord (~~~E) 0#64 true).top
  have hz' : (carryWord (~~~E) 0#64 true).getLsbD 63 = decide (E = 0#64) := by
    rw [hz, BitVec.toNat_not]
    have := E.isLt
    by_cases h0 : E = 0#64
    · subst h0; rfl
    · have h1 : E.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
      simp only [h0, decide_false, decide_eq_false_iff_not, BitVec.toNat_zero, Bool.toNat_true]
      omega
  let vals : List (BitVec 64) := [carryWord (~~~E) 0#64 true, if E = 0#64 then 0#64 else N,
    (SlabDiv.divVal N E).1, (SlabDiv.divVal N E).2, (SlabDiv.divVal N E).1 * E, 0#64,
    carryWord ((SlabDiv.divVal N E).1 * E) (SlabDiv.divVal N E).2 false,
    carryWord (SlabDiv.divVal N E).2 (~~~E) true]
  let w' : Wit := fun i => if i < base then w i else vals.getD (i - base) 0#64
  have hw : ∀ j, w' (base + j) = vals.getD j 0#64 := fun j => by
    simp only [w', show ¬ base + j < base by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  have wn : w' n = N := by simp only [w', hn, ↓reduceIte, hN]
  have wd : w' d = E := by simp only [w', hd, ↓reduceIte, hE]
  have w0 : w' base = _ := hw 0
  have w1 : w' (base + 1) = _ := hw 1
  have w2 : w' (base + 2) = _ := hw 2
  have w3 : w' (base + 3) = _ := hw 3
  have w4 : w' (base + 4) = _ := hw 4
  have w5 : w' (base + 5) = _ := hw 5
  have w6 : w' (base + 6) = _ := hw 6
  have w7 : w' (base + 7) = _ := hw 7
  simp only [vals, List.getD_cons_zero, List.getD_cons_succ] at w0 w1 w2 w3 w4 w5 w6 w7
  have hm : (SlabDiv.topMask base).eval w' = if E = 0#64 then BitVec.allOnes 64 else 0#64 := by
    rw [SlabDiv.topMask_eval, w0, hz']
    by_cases h0 : E = 0#64 <;> simp [h0]
  have hmul : ((SlabDiv.divVal N E).1).toNat * E.toNat + (SlabDiv.divVal N E).2.toNat =
      (if E = 0#64 then 0#64 else N).toNat := by
    unfold SlabDiv.divVal
    by_cases h0 : E = 0#64
    · subst h0; simp
    · simp only [h0, ↓reduceIte, BitVec.toNat_udiv, BitVec.toNat_umod]
      rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hNlt := (if E = 0#64 then 0#64 else N : BitVec 64).isLt
  have hlo : ((SlabDiv.divVal N E).1 * E).toNat = ((SlabDiv.divVal N E).1).toNat * E.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
  have hs := carries_carryWord ((SlabDiv.divVal N E).1 * E) (SlabDiv.divVal N E).2 false
  refine ⟨w', fun i hi => by simp only [w', hi, ↓reduceIte], ?_, ?_⟩
  · rw [divRows_eq]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [SlabAndRow.Sat, eval_sr63, eval_not, eval_zero, hm, w7, BitVec.xor_zero]
      by_cases h0 : E = 0#64
      · simp [h0]
      · have ht := (carries_carryWord (SlabDiv.divVal N E).2 (~~~E) true).top
        have hlt : (SlabDiv.divVal N E).2.toNat < E.toNat := by
          simp only [SlabDiv.divVal, h0, ↓reduceIte, BitVec.toNat_umod]
          exact Nat.mod_lt _ (Nat.pos_of_ne_zero fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e)))
        have hE' := E.isLt
        have h63 : (carryWord (SlabDiv.divVal N E).2 (~~~E) true).getLsbD 63 = false := by
          rw [ht, BitVec.toNat_not, decide_eq_false_iff_not, Bool.toNat_true]
          omega
        have : carryWord (SlabDiv.divVal N E).2 (~~~E) true >>> 63 = 0#64 :=
          BitVec.eq_of_toNat_eq (by rw [SlabDiv.top_toNat, h63]; rfl)
        rw [this, BitVec.zero_and]
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const, eval_not, w3, w7, wd]
      exact carryWord_sat _ _ true
    · have h63 : (carryWord ((SlabDiv.divVal N E).1 * E) (SlabDiv.divVal N E).2 false).getLsbD 63 = false := by
        rw [hs.top, decide_eq_false_iff_not, hlo, Bool.toNat_false]
        omega
      have : carryWord ((SlabDiv.divVal N E).1 * E) (SlabDiv.divVal N E).2 false >>> 63 = 0#64 :=
        BitVec.eq_of_toNat_eq (by rw [SlabDiv.top_toNat, h63]; rfl)
      simp only [topBitRow, gatedRow, SlabAndRow.Sat, eval_xor, eval_sr63, eval_const, eval_zero, w6, this]
      decide
    · rw [eqLin_sat_iff]
      simp only [eval_xor, eval_word, eval_sl1, w1, w3, w4, w6]
      have h := hs.sum
      simp only [bit, Bool.false_eq_true, ↓reduceIte, BitVec.xor_zero, BitVec.add_zero] at h
      rw [h]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, hlo, hmul, Nat.mod_eq_of_lt hNlt]
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_zero, w3, w4, w6]
      exact carryWord_sat _ _ false
    · rw [eqLin_sat_iff, eval_word, eval_zero, w5]
    · simp only [SlabAndRow.Sat, eval_word, eval_zero, hm, w2, SlabDiv.divVal]
      by_cases h0 : E = 0#64 <;> simp [h0]
    · simp only [SlabAndRow.Sat, eval_word, eval_not, hm, wn, w1]
      by_cases h0 : E = 0#64
      · simp [h0]
      · simp only [h0, ↓reduceIte, BitVec.not_zero, BitVec.and_allOnes, BitVec.xor_self]
    · simp only [carryRow, SlabAndRow.Sat, eval_xor, eval_word, eval_sl1, eval_const, eval_zero, eval_not, w0, wd]
      exact carryWord_sat _ _ true
  · rw [divRows_eq]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
      SlabMul64Row.Sat, eval_word, w2, w4, w5, wd, hlo]
    simp

theorem divRows_sound {n d b : Nat} {w : Wit} (h1 : ∀ r ∈ (divRows n d b).1, r.Sat w)
    (h2 : ∀ r ∈ (divRows n d b).2, r.Sat w) :
    w (b + 2) = (SlabDiv.divVal (w n) (w d)).1 ∧ w (b + 3) = (SlabDiv.divVal (w n) (w d)).2 ∧
      (SlabDiv.topMask b).eval w = maskOf (decide (w d = 0#64)) ∧
      w (b + 1) = if w d = 0#64 then 0#64 else w n := by
  obtain ⟨hq, hr⟩ := (SlabDiv.divW_sound w n d).hold { nextWord := b } ⟨h1, h2⟩
  have hz : (SlabDiv.topMask b).eval w = maskOf (decide (w d = 0#64)) := by
    rw [SlabDiv.topMask_eval, SlabDiv.zeroTest (d := d) (h1 _ (by simp [divRows_eq]))]; rfl
  refine ⟨hq, hr, hz, ?_⟩
  have hx := h1 ⟨SlabLin.word n, (SlabDiv.topMask b).not, SlabLin.word (b + 1)⟩ (by simp [divRows_eq])
  simp only [SlabAndRow.Sat, eval_word, eval_not, hz, BitVec.xor_eq_zero_iff] at hx
  rw [← hx]
  by_cases h0 : w d = 0#64
  · simp only [h0, decide_true, maskOf, ones, ↓reduceIte, BitVec.not_allOnes, BitVec.and_zero]
  · simp only [h0, decide_false, maskOf, Bool.false_eq_true, ↓reduceIte, BitVec.not_zero, BitVec.and_allOnes]

theorem divRows_bounded {n d b : Nat} (hn : n < b) (hd : d < b) :
    (∀ r ∈ (divRows n d b).1, r.Bounded (b + 8)) ∧ ∀ r ∈ (divRows n d b).2, r.Bounded (b + 8) := by
  have wb : ∀ i, i < b + 8 → (SlabLin.word i).Bounded (b + 8) := fun i h => bounded_word h
  have sb : ∀ i op, i < b + 8 → (SlabLin.shift i op).Bounded (b + 8) := fun i op h => bounded_shift h op
  have cr : ∀ (x y k : SlabLin) (c : Nat), x.Bounded (b + 8) → y.Bounded (b + 8) → k.Bounded (b + 8) →
      c < b + 8 → (carryRow x y k c).Bounded (b + 8) := fun x y k c hx hy hk hc =>
    have hL := bounded_xor (sb c (.sll 1) hc) hk
    ⟨bounded_xor hx hL, bounded_xor hy hL, bounded_xor (wb c hc) hL⟩
  have z := bounded_zero (b + 8)
  have o := bounded_const (b + 8) 1#64
  constructor
  · rw [divRows_eq]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨sb _ _ (by omega), bounded_not (sb _ _ (by omega)), z⟩,
      cr _ _ _ _ (wb _ (by omega)) (bounded_not (wb _ (by omega))) o (by omega),
      ⟨z, z, bounded_xor (sb _ _ (by omega)) (bounded_const _ _)⟩,
      ⟨z, z, bounded_xor (bounded_xor (bounded_xor (wb _ (by omega)) (wb _ (by omega))) (sb _ _ (by omega))) (wb _ (by omega))⟩,
      cr _ _ _ _ (wb _ (by omega)) (wb _ (by omega)) z (by omega),
      ⟨z, z, bounded_xor (wb _ (by omega)) z⟩,
      ⟨wb _ (by omega), sb _ _ (by omega), z⟩,
      ⟨wb _ (by omega), bounded_not (sb _ _ (by omega)), wb _ (by omega)⟩,
      cr _ _ _ _ (bounded_not (wb _ (by omega))) z o (by omega)⟩
  · rw [divRows_eq]
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨wb _ (by omega), wb _ (by omega), wb _ (by omega), wb _ (by omega)⟩

/-- The rows of `SlabDiv.divW n d`, made once per pair; the quotient's word. -/
def divWords (n d : Nat) (s : St) : Nat × St :=
  match s.divs[(n, d)]? with
  | some q => (q, s)
  | none =>
    let rs := divRows n d s.next
    (s.next + 2, { s with next := s.next + 8, rows := rs.1 ++ s.rows, muls := rs.2 ++ s.muls
                          divs := s.divs.insert (n, d) (s.next + 2) })

/-- Quotient, remainder, zero-divisor mask and masked dividend of `n / d`. -/
def DivAt (n d q : Nat) (w : Wit) : Prop :=
  w q = (SlabDiv.divVal (w n) (w d)).1 ∧ w (q + 1) = (SlabDiv.divVal (w n) (w d)).2 ∧
    (SlabDiv.topMask (q - 2)).eval w = maskOf (decide (w d = 0#64)) ∧
    w (q - 1) = if w d = 0#64 then 0#64 else w n

theorem divWords_ext (hD : Pub D) (hi : s.Inv D) {n d : Nat} (hn : n < s.next) (hd : d < s.next) :
    Ext D s (divWords n d s).2 (fun _ => True) (DivAt n d (divWords n d s).1) ∧
      2 ≤ (divWords n d s).1 ∧ (divWords n d s).1 + 5 < (divWords n d s).2.next := by
  unfold divWords
  cases hm : s.divs[(n, d)]? with
  | some q =>
    obtain ⟨h1, h2, h3, h4⟩ := hi.divs _ _ _ hm
    refine ⟨Ext.refl hi fun w hw => ?_, h1, h2⟩
    have := divRows_sound (fun r hr => hw.rows r (h3 r hr)) (fun r hr => hw.muls r (h4 r hr))
    rw [show q - 2 + 2 = q by omega, show q - 2 + 3 = q + 1 by omega, show q - 2 + 1 = q - 1 by omega] at this
    exact this
  | none =>
    obtain ⟨b1, b2⟩ := divRows_bounded hn hd
    refine ⟨?_, by simp only; omega, by simp only; omega⟩
    exact {
      le := by simp only; omega
      rows := fun r hr => List.mem_append_right _ hr
      muls := fun r hr => List.mem_append_right _ hr
      reads := fun r hr => hr
      inv := {
        rows := fun r hr => (List.mem_append.mp hr).elim (b1 r) fun h => andRow_bounded_mono (hi.rows r h) (by simp only; omega)
        muls := fun r hr => (List.mem_append.mp hr).elim (b2 r) fun h => mulRow_bounded_mono (hi.muls r h) (by simp only; omega)
        reads := fun r hr => read_bounded_mono (hi.reads r hr) (by simp only; omega)
        carries := fun a b k c h => ⟨by have := (hi.carries a b k c h).1; simp only; omega,
          List.mem_append_right _ (hi.carries a b k c h).2⟩
        ands := fun a b z h => ⟨by have := (hi.ands a b z h).1; simp only; omega, List.mem_append_right _ (hi.ands a b z h).2⟩
        divs := fun a b q h => by
          rcases Memo.getElem?_insert h with ⟨e, rfl⟩ | h
          · cases e
            exact ⟨by omega, by simp only; omega, fun r hr => List.mem_append_left _ hr, fun r hr => List.mem_append_left _ hr⟩
          · obtain ⟨h1, h2, h3, h4⟩ := hi.divs a b q h
            exact ⟨h1, by simp only; omega, fun r hr => List.mem_append_right _ (h3 r hr),
              fun r hr => List.mem_append_right _ (h4 r hr)⟩
        words := fun e i h => ⟨by have := (hi.words e i h).1; simp only; omega, List.mem_append_right _ (hi.words e i h).2⟩ }
      sound := fun w hw => divRows_sound (fun r hr => hw.rows r (List.mem_append_left _ hr))
        fun r hr => hw.muls r (List.mem_append_left _ hr)
      complete := fun w hw _ => by
        obtain ⟨w', ha, k1, k2⟩ := divW_complete n d s.next hn hd w
        have hs := hw.congr hD hi ha
        exact ⟨w', ha, ⟨fun r hr => (List.mem_append.mp hr).elim (k1 r) (hs.rows r),
          fun r hr => (List.mem_append.mp hr).elim (k2 r) (hs.muls r), hs.reads⟩⟩ }

/-! ## Operations -/

def shiftOp : WShiftOp → Nat → SlabShiftOp
  | .lsl, k => .sll (UInt8.ofNat k)
  | .lsr, k => .srl (UInt8.ofNat k)
  | .asr, k => .sar (UInt8.ofNat k)

theorem shiftOp_eval (op : WShiftOp) {k : Nat} (hk : k < 64) (x : BitVec 64) :
    (shiftOp op k).eval x = op.eval x k := by
  have h : (UInt8.ofNat k).toNat = k := by simp; omega
  cases op
  · exact (eval_sll _ _ (by omega)).trans (by rw [h]; rfl)
  · exact (eval_srl _ _ (by omega)).trans (by rw [h]; rfl)
  · show x.sshiftRight (min (UInt8.ofNat k).toNat 63) = x.sshiftRight k
    rw [h, Nat.min_eq_left (by omega)]

/-- Two operands and what is known of them. -/
abbrev Ok2 (x y : Val) (w : Wit) : Prop := x.Ok w ∧ y.Ok w

def shift (op : WShiftOp) (k : Nat) (x : Val) (s : St) : Val × St :=
  if k = 0 then (x, s) else
    let r := shiftF (shiftOp op k) x.form s
    (Val.of r.1, r.2)

theorem shift_gives (hD : Pub D) (hi : s.Inv D) (op : WShiftOp) {k : Nat} (hk : k < 64) {x : Val}
    (hx : x.Bounded s.next) : Gives D s (shift op k x s) x.Ok fun w => op.eval (x.sem w) k := by
  unfold shift
  split
  · rename_i h
    subst h
    exact .same hi hx fun w ho => ⟨ho, by cases op <;> simp [WShiftOp.eval]⟩
  · exact (shiftF_yields hD hi _ hx.1).gives fun w _ => shiftOp_eval op hk _

/-- `x ≪ 1`, when that is one form. -/
def double? (x : SlabLin) : Option SlabLin := (shiftTs (.sll 1) x.terms).map fun ts => fuse ⟨x.constWord <<< 1, ts⟩

theorem double?_spec {x l : SlabLin} (h : double? x = some l) :
    (∀ w : Wit, l.eval w = x.eval w <<< 1) ∧ ∀ n, x.Bounded n → l.Bounded n := by
  obtain ⟨ts, hs, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h1, h2⟩ := shiftTs_spec hs
  have e : ∀ v : BitVec 64, SlabShiftOp.eval (.sll 1) v = v <<< 1 := fun v => eval_sll 1 v (by decide)
  refine ⟨fun w => ?_, fun n hb => bounded_fuse fun t ht => ?_⟩
  · rw [fuse_eval, eval_eq, h1, e, eval_eq x, BitVec.shiftLeft_xor_distrib]
  · obtain ⟨u, hu, e1⟩ := h2 t ht
    rw [← e1]; exact hb u hu

/-- The row `x + y + k = w z`, given the doubles of `x` and `y` (`SlabCall.sumRow_iff`). -/
def sumRow (x y x1 y1 : SlabLin) (k : Bool) (z : Nat) : SlabAndRow :=
  ⟨y1.xor (sl1 z), x1.xor (sl1 z),
    (((xorF (xorF x1 y1) (xorF x y)).xor (SlabLin.const (bit k))).xor (sl1 z)).xor (SlabLin.word z)⟩

theorem sumRow_sat {x y x1 y1 : SlabLin} {k : Bool} {z : Nat} {w : Wit} (hx : x1.eval w = x.eval w <<< 1)
    (hy : y1.eval w = y.eval w <<< 1) :
    (sumRow x y x1 y1 k z).Sat w ↔ w z = x.eval w + y.eval w + bit k := by
  unfold SlabAndRow.Sat sumRow
  dsimp only
  rw [eval_xor, eval_xor, eval_xor, eval_xor, eval_xor, xorF_eval, xorF_eval, xorF_eval, eval_sl1, eval_word, eval_const, hx, hy]
  refine Iff.trans ?_ (SlabCall.sumRow_iff (x.eval w) (y.eval w) (w z) k)
  have : ∀ a b c d e f g : BitVec 64, (a ^^^ b ^^^ (c ^^^ d) ^^^ g ^^^ e) ^^^ f = ((a ^^^ b) ^^^ e) ^^^ (((c ^^^ d) ^^^ f) ^^^ g) := by
    intro a b c d e f g; ac_rfl
  rw [this]; rfl

/-- `x + y + k`. Without a common bit nothing carries. The sum is a form of its carries when a
comparison has made them already; otherwise it is a word. -/
def addF (x y : SlabLin) (k : Bool) (s : St) : SlabLin × St :=
  if k = false ∧ apart x y then tidy (xorF x y) s else
  match (if s.carries.contains (x, y, SlabLin.const (bit k)) then none else double? x), double? y with
  | some x1, some y1 => (SlabLin.word s.next, s.define (sumRow x y x1 y1 k s.next))
  | _, _ =>
    let r := carry x y k s
    tidy (sumF x y k r.1) r.2

theorem addF_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next)
    (k : Bool) : Yields D s (addF x y k s) fun w => x.eval w + y.eval w + bit k := by
  unfold addF
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := tidy_yields hD hi (bounded_xorF hx hy)
    refine ⟨h1.weaken (fun _ _ h => h) fun w _ e => e.trans ?_, h2⟩
    dsimp only
    rw [xorF_eval, apart_add h.2, h.1]
    exact (BitVec.add_zero _).symm
  dsimp only
  split
  · rename_i x1 y1 h1 h2
    have h1 : double? x = some x1 := by
      split at h1
      · cases h1
      · exact h1
    obtain ⟨ex, bx⟩ := double?_spec h1
    obtain ⟨ey, by'⟩ := double?_spec h2
    have hself : s.next < s.next + 1 := Nat.lt_succ_self _
    have up : ∀ {l : SlabLin}, l.Bounded s.next → l.Bounded (s.next + 1) := fun h => lin_bounded_mono h (Nat.le_succ _)
    have hz := bounded_shift hself (.sll 1)
    have h := define_ext hD hi (r := sumRow x y x1 y1 k s.next)
      ⟨bounded_xor (up (by' _ hy)) hz, bounded_xor (up (bx _ hx)) hz,
        bounded_xor (bounded_xor (bounded_xor (up (bounded_xorF (bounded_xorF (bx _ hx) (by' _ hy)) (bounded_xorF hx hy)))
          (bounded_const _ _)) hz) (bounded_word hself)⟩
      (fun w => ⟨x.eval w + y.eval w + bit k, by
        rw [sumRow_sat (ex _) (ey _), upd_self, lin_congr hx (upd_agree _ _ _), lin_congr hy (upd_agree _ _ _)]⟩)
    exact ⟨h.weaken (fun _ _ h => h) fun w _ e => (eval_word w _).trans ((sumRow_sat (ex w) (ey w)).mp e), bounded_word hself⟩
  obtain ⟨h1, h2⟩ := carry_ext hD hi hx hy k
  have hb : (sumF x y k (carry x y k s).1).Bounded (carry x y k s).2.next :=
    bounded_xorF (bounded_xorF (lin_bounded_mono hx h1.le) (lin_bounded_mono hy h1.le))
      (bounded_xor (bounded_shift h2 _) (bounded_const _ _))
  obtain ⟨h3, h4⟩ := tidy_yields hD h1.inv hb
  exact ⟨h1.andThen h3 fun w c e => e.trans (sumF_eval c), h4⟩

def add (x y : Val) (s : St) : Val × St :=
  match const? x.form, const? y.form with
  | some a, some b => (Val.const (a + b), s)
  | some a, none => if a = 0#64 then (y, s) else let r := addF x.form y.form false s; (Val.of r.1, r.2)
  | none, some b => if b = 0#64 then (x, s) else let r := addF x.form y.form false s; (Val.of r.1, r.2)
  | none, none => let r := addF x.form y.form false s; (Val.of r.1, r.2)

theorem add_gives (hD : Pub D) (hi : s.Inv D) {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Gives D s (add x y s) (Ok2 x y) fun w => x.sem w + y.sem w := by
  have h := (addF_yields hD hi hx.1 hy.1 false).gives (Ok := Ok2 x y) (g := fun w => x.sem w + y.sem w)
    fun w _ => BitVec.add_zero _
  unfold add
  split
  · rename_i a b ha hb
    exact .const hi fun w _ => by rw [Val.sem, Val.sem, const?_eval ha, const?_eval hb]
  · rename_i a ha _
    split
    · rename_i h0
      exact .same hi hy fun w ho => ⟨ho.2, by rw [Val.sem, Val.sem, const?_eval ha, h0, BitVec.zero_add]⟩
    · exact h
  · rename_i b _ hb
    split
    · rename_i h0
      exact .same hi hx fun w ho => ⟨ho.1, by rw [Val.sem, Val.sem, const?_eval hb, h0, BitVec.add_zero]⟩
    · exact h
  · exact h

def sub (x y : Val) (s : St) : Val × St :=
  match const? x.form, const? y.form with
  | some a, some b => (Val.const (a - b), s)
  | none, some b => if b = 0#64 then (x, s) else let r := addF x.form y.form.not true s; (Val.of r.1, r.2)
  | _, none => let r := addF x.form y.form.not true s; (Val.of r.1, r.2)

theorem sub_gives (hD : Pub D) (hi : s.Inv D) {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Gives D s (sub x y s) (Ok2 x y) fun w => x.sem w - y.sem w := by
  have h := (addF_yields hD hi hx.1 (bounded_not hy.1) true).gives (Ok := Ok2 x y) (g := fun w => x.sem w - y.sem w)
    fun w _ => by
      rw [eval_not, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]; rfl
  unfold sub
  split
  · rename_i a b ha hb
    exact .const hi fun w _ => by rw [Val.sem, Val.sem, const?_eval ha, const?_eval hb]
  · rename_i b _ hb
    split
    · rename_i h0
      exact .same hi hx fun w ho => ⟨ho.1, by rw [Val.sem, Val.sem, const?_eval hb, h0, BitVec.sub_zero]⟩
    · exact h
  · exact h

theorem bit_and (a b : Bool) : bit (a && b) = bit a &&& bit b := by cases a <;> cases b <;> rfl
theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a ^^^ bit b := by cases a <;> cases b <;> rfl
theorem or_eq_xor (x y : BitVec 64) : x ||| y = x ^^^ y ^^^ (x &&& y) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases x.getLsbD i <;> cases y.getLsbD i <;> rfl

/-- `x ∨ y`. -/
def orF (x y : SlabLin) (s : St) : SlabLin × St :=
  let r := andF x y s
  tidy (xorF (xorF x y) r.1) r.2

theorem orF_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (orF x y s) fun w => x.eval w ||| y.eval w := by
  obtain ⟨h1, h2⟩ := andF_yields hD hi hx hy
  obtain ⟨h3, h4⟩ := tidy_yields hD h1.inv
    (bounded_xorF (bounded_xorF (lin_bounded_mono hx h1.le) (lin_bounded_mono hy h1.le)) h2)
  exact ⟨h1.andThen h3 fun w a e => e.trans (by dsimp only at a ⊢; rw [xorF_eval, xorF_eval, a, or_eq_xor]), h4⟩

/-- A step on the forms, or on the truth forms when both values are 0 or 1. -/
def logic (f : SlabLin → SlabLin → St → SlabLin × St) (x y : Val) (s : St) : Val × St :=
  match x.bool?, y.bool? with
  | some t, some u => let r := f t u s; ofTruth r.1 r.2
  | _, _ => let r := f x.form y.form s; (Val.of r.1, r.2)

theorem logic_gives (hD : Pub D) {f : SlabLin → SlabLin → St → SlabLin × St}
    {g : BitVec 64 → BitVec 64 → BitVec 64} {b : Bool → Bool → Bool} (hg : ∀ p q, top (g p q) = b (top p) (top q))
    (hb : ∀ p q, bit (b p q) = g (bit p) (bit q))
    (hf : ∀ x y : SlabLin, x.Bounded s.next → y.Bounded s.next → Yields D s (f x y s) fun w => g (x.eval w) (y.eval w))
    {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Gives D s (logic f x y s) (Ok2 x y) fun w => g (x.sem w) (y.sem w) := by
  unfold logic
  split
  · rename_i t u ht hu
    obtain ⟨t1, t2⟩ := Val.bool?_spec ht
    obtain ⟨u1, u2⟩ := Val.bool?_spec hu
    obtain ⟨h1, h2⟩ := hf t u (t2 _ hx) (u2 _ hy)
    exact h1.givesAfter (ofTruth_gives hD h1.inv h2 (Ok := fun w => (f t u s).1.eval w = g (t.eval w) (u.eval w))
        (b := fun w => b (top (t.eval w)) (top (u.eval w))) fun w e => by rw [e, hg])
      (fun w e _ => e) fun w _ ho => by rw [hb, t1 w ho.1, u1 w ho.2]
  · exact (hf _ _ hx.1 hy.1).gives fun w _ => rfl

def mulWord (x y : SlabLin) (s : St) : SlabLin × St :=
  let a := commit x s
  let b := commit y a.2
  (SlabLin.word b.2.next, { b.2 with next := b.2.next + 2, muls := ⟨SlabLin.word a.1, SlabLin.word b.1,
      SlabLin.word b.2.next, SlabLin.word (b.2.next + 1)⟩ :: b.2.muls })

theorem mulWord_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (mulWord x y s) fun w => x.eval w * y.eval w := by
  obtain ⟨h1, h2⟩ := commit_ext hD hi hx
  obtain ⟨h3, h4⟩ := commit_ext hD h1.inv (lin_bounded_mono hy h1.le)
  unfold mulWord
  dsimp only
  generalize commit x s = a at h1 h2 h3 h4 ⊢
  generalize commit y a.2 = b at h3 h4 ⊢
  have ha : a.1 < b.2.next := Nat.lt_of_lt_of_le h2 h3.le
  refine ⟨(h1.andThen h3 (Q := fun w => w a.1 = x.eval w ∧ w b.1 = y.eval w) fun _ p q => ⟨p, q⟩).andThen
    (Q2 := fun w => w b.2.next = w a.1 * w b.1) ?_ fun w p q => by rw [eval_word, q, p.1, p.2],
    bounded_word (by simp only; omega)⟩
  exact {
    le := by simp only; omega
    rows := fun _ h => h
    muls := fun _ h => List.mem_cons_of_mem _ h
    reads := fun _ h => h
    inv := { h3.inv.mono (n := b.2.next + 2) (by omega) (rows := b.2.rows) (fun _ h => h)
        fun r h => andRow_bounded_mono (h3.inv.rows r h) (by omega) with
      muls := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · exact ⟨bounded_word (by simp only; omega), bounded_word (by simp only; omega),
            bounded_word (by simp only; omega), bounded_word (by simp only; omega)⟩
        · exact mulRow_bounded_mono (h3.inv.muls r hr) (by simp only; omega)
      divs := fun n d q h => by
        obtain ⟨k1, k2, k3, k4⟩ := h3.inv.divs n d q h
        exact ⟨k1, by simp only; omega, k3, fun r hr => List.mem_cons_of_mem _ (k4 r hr)⟩ }
    sound := fun w hw => by
      have := (SlabCall.mul_unique rfl rfl (hw.muls _ List.mem_cons_self)).1
      rw [this]
      apply BitVec.eq_of_toNat_eq
      simp only [SlabCall.mulLo, eval_word, BitVec.toNat_ofNat, BitVec.toNat_mul]
    complete := fun w hw _ => by
      let p := (w a.1).toNat * (w b.1).toNat
      let w' : Wit := fun i => if i < b.2.next then w i else if i = b.2.next then BitVec.ofNat 64 p else BitVec.ofNat 64 (p / 2 ^ 64)
      have hag : Agree b.2.next w w' := fun i hi => by simp only [w', hi, ↓reduceIte]
      have hs := hw.congr hD h3.inv hag
      refine ⟨w', hag, ⟨hs.rows, List.forall_mem_cons.mpr ⟨?_, hs.muls⟩, hs.reads⟩⟩
      have e1 : w' b.2.next = BitVec.ofNat 64 p := by simp [w']
      have e2 : w' (b.2.next + 1) = BitVec.ofNat 64 (p / 2 ^ 64) := by
        simp only [w', show ¬ b.2.next + 1 < b.2.next by omega, show ¬ b.2.next + 1 = b.2.next by omega, ↓reduceIte]
      simp only [SlabMul64Row.Sat, eval_word, hag _ ha, hag _ h4, e1, e2, BitVec.toNat_ofNat]
      have hp : p < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' (w a.1).isLt (w b.1).isLt
      have : p / 2 ^ 64 < 2 ^ 64 := Nat.div_lt_of_lt_mul hp
      rw [Nat.mod_eq_of_lt this]
      show p = _
      omega }

def mul (x y : Val) (s : St) : Val × St :=
  match const? x.form, const? y.form with
  | some a, some b => (Val.const (a * b), s)
  | some a, none =>
    if a = 0#64 then (Val.const 0#64, s) else
    match Opt.log2? a with
    | some k => shift .lsl k y s
    | none => let r := mulWord x.form y.form s; (Val.of r.1, r.2)
  | none, some b =>
    if b = 0#64 then (Val.const 0#64, s) else
    match Opt.log2? b with
    | some k => shift .lsl k x s
    | none => let r := mulWord x.form y.form s; (Val.of r.1, r.2)
  | none, none => let r := mulWord x.form y.form s; (Val.of r.1, r.2)

theorem mul_gives (hD : Pub D) (hi : s.Inv D) {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Gives D s (mul x y s) (Ok2 x y) fun w => x.sem w * y.sem w := by
  have h := (mulWord_yields hD hi hx.1 hy.1).gives (Ok := Ok2 x y) (g := fun w => x.sem w * y.sem w) fun w _ => rfl
  have sh : ∀ {z : Val} {k : Nat} (hk : k < 64) (hz : z.Bounded s.next) (_ : ∀ w, Ok2 x y w → z.Ok w)
      (_ : ∀ w, z.sem w <<< k = x.sem w * y.sem w), Gives D s (shift .lsl k z s) (Ok2 x y) fun w => x.sem w * y.sem w :=
    fun hk hz ho he => ⟨(shift_gives hD hi .lsl hk hz).ext.weaken (fun _ _ h => h) fun w _ g o =>
      ⟨(g (ho w o)).1, (g (ho w o)).2.trans (he w)⟩, (shift_gives hD hi .lsl hk hz).bounded⟩
  unfold mul
  split
  · rename_i a b ha hb
    exact .const hi fun w _ => by rw [Val.sem, Val.sem, const?_eval ha, const?_eval hb]
  · rename_i a ha _
    split
    · rename_i h0
      exact .const hi fun w _ => by rw [Val.sem, const?_eval ha, h0, BitVec.zero_mul]
    split
    · rename_i k hk
      obtain ⟨k1, k2⟩ := Opt.log2?_spec hk
      exact sh k1 hy (fun w o => o.2) fun w => by
        rw [show x.sem w = a from const?_eval ha w, k2, BitVec.mul_comm, Opt.mul_pow _ k1]
    · exact h
  · rename_i b _ hb
    split
    · rename_i h0
      exact .const hi fun w _ => by rw [show y.sem w = b from const?_eval hb w, h0, BitVec.mul_zero]
    split
    · rename_i k hk
      obtain ⟨k1, k2⟩ := Opt.log2?_spec hk
      exact sh k1 hx (fun w o => o.1) fun w => by
        rw [show y.sem w = b from const?_eval hb w, k2, Opt.mul_pow _ k1]
    · exact h
  · exact h

/-- The words of `x` and `y`, and of their division. -/
def divide (x y : SlabLin) (s : St) : Nat × Nat × St :=
  let a := commit x s
  let b := commit y a.2
  let q := divWords a.1 b.1 b.2
  (a.1, q.1, q.2)

theorem divide_ext (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Ext D s (divide x y s).2.2 (fun _ => True) (fun w => w (divide x y s).1 = x.eval w ∧
        ∃ d, w d = y.eval w ∧ DivAt (divide x y s).1 d (divide x y s).2.1 w) ∧
      (divide x y s).1 < (divide x y s).2.2.next ∧ 2 ≤ (divide x y s).2.1 ∧
      (divide x y s).2.1 + 5 < (divide x y s).2.2.next := by
  obtain ⟨h1, h2⟩ := commit_ext hD hi hx
  obtain ⟨h3, h4⟩ := commit_ext hD h1.inv (lin_bounded_mono hy h1.le)
  unfold divide
  dsimp only
  generalize commit x s = a at h1 h2 h3 h4 ⊢
  generalize commit y a.2 = b at h3 h4 ⊢
  obtain ⟨h5, h6, h7⟩ := divWords_ext hD h3.inv (Nat.lt_of_lt_of_le h2 h3.le) h4
  exact ⟨(h1.andThen h3 (Q := fun w => w a.1 = x.eval w ∧ w b.1 = y.eval w) fun _ p q => ⟨p, q⟩).andThen h5
    fun w p q => ⟨p.1, b.1, p.2, q⟩, Nat.lt_of_lt_of_le h2 (Nat.le_trans h3.le h5.le), h6, h7⟩

/-- `SlabDiv` divides by 0 to 0 with remainder 0; the masks of its rows turn that into all ones and `x`. -/
def quot (x y : SlabLin) (s : St) : SlabLin × St :=
  let r := divide x y s
  (xorF (SlabLin.word r.2.1) (SlabDiv.topMask (r.2.1 - 2)), r.2.2)

def remn (x y : SlabLin) (s : St) : SlabLin × St :=
  let r := divide x y s
  (xorF (xorF (SlabLin.word (r.2.1 + 1)) (SlabLin.word r.1)) (SlabLin.word (r.2.1 - 1)), r.2.2)

theorem quot_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (quot x y s) fun w => WBinOp.eval .udiv (x.eval w) (y.eval w) := by
  obtain ⟨h1, h2, h3, h4⟩ := divide_ext hD hi hx hy
  refine ⟨h1.weaken (fun _ _ h => h) fun w _ h => ?_,
    bounded_xorF (bounded_word (by simp only [quot]; omega)) (bounded_shift (by simp only [quot]; omega) _)⟩
  obtain ⟨e1, d, e2, q1, q2, q3, q4⟩ := h
  dsimp only [quot]
  rw [xorF_eval, eval_word, q1, q3, e1, e2]
  by_cases h0 : y.eval w = 0#64
  · simp [h0, SlabDiv.divVal, WBinOp.eval, maskOf, ones]
  · simp [h0, SlabDiv.divVal, WBinOp.eval, maskOf]

theorem remn_yields (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Yields D s (remn x y s) fun w => WBinOp.eval .urem (x.eval w) (y.eval w) := by
  obtain ⟨h1, h2, h3, h4⟩ := divide_ext hD hi hx hy
  refine ⟨h1.weaken (fun _ _ h => h) fun w _ h => ?_,
    bounded_xorF (bounded_xorF (bounded_word (by simp only [remn]; omega)) (bounded_word h2))
      (bounded_word (by simp only [remn]; omega))⟩
  obtain ⟨e1, d, e2, q1, q2, q3, q4⟩ := h
  dsimp only [remn]
  rw [xorF_eval, xorF_eval, eval_word, eval_word, eval_word, q2, q4, e1, e2]
  by_cases h0 : y.eval w = 0#64
  · simp [h0, SlabDiv.divVal, WBinOp.eval]
  · simp [h0, SlabDiv.divVal, WBinOp.eval, BitVec.xor_assoc]

def div (x y : Val) (s : St) : Val × St :=
  match const? y.form with
  | none => let r := quot x.form y.form s; (Val.of r.1, r.2)
  | some b =>
    match const? x.form with
    | some a => (Val.const (WBinOp.eval .udiv a b), s)
    | none =>
      match Opt.log2? b with
      | some k => shift .lsr k x s
      | none => let r := quot x.form y.form s; (Val.of r.1, r.2)

theorem div_gives (hD : Pub D) (hi : s.Inv D) {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Gives D s (div x y s) (Ok2 x y) fun w => WBinOp.eval .udiv (x.sem w) (y.sem w) := by
  have hq := (quot_yields hD hi hx.1 hy.1).gives (Ok := Ok2 x y) (g := fun w => WBinOp.eval .udiv (x.sem w) (y.sem w))
    fun w _ => rfl
  unfold div
  split
  · exact hq
  rename_i b hb
  split
  · rename_i a ha
    exact .const hi fun w _ => by rw [Val.sem, Val.sem, const?_eval ha, const?_eval hb]
  split
  · rename_i k hk
    obtain ⟨k1, k2⟩ := Opt.log2?_spec hk
    have h := shift_gives hD hi .lsr k1 hx
    exact ⟨h.ext.weaken (fun _ _ h => h) fun w _ g o => ⟨(g o.1).1, (g o.1).2.trans (by
      rw [show y.sem w = b from const?_eval hb w, k2, WBinOp.eval, Opt.pow_ne_zero k1, Opt.div_pow _ k1]; rfl)⟩, h.bounded⟩
  · exact hq

def rem (x y : Val) (s : St) : Val × St :=
  match const? y.form with
  | none => let r := remn x.form y.form s; (Val.of r.1, r.2)
  | some b =>
    match const? x.form with
    | some a => (Val.const (WBinOp.eval .urem a b), s)
    | none =>
      match Opt.log2? b with
      | some k => let r := andF x.form (SlabLin.const (1#64 <<< k - 1#64)) s; (Val.of r.1, r.2)
      | none => let r := remn x.form y.form s; (Val.of r.1, r.2)

theorem rem_gives (hD : Pub D) (hi : s.Inv D) {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Gives D s (rem x y s) (Ok2 x y) fun w => WBinOp.eval .urem (x.sem w) (y.sem w) := by
  have hq := (remn_yields hD hi hx.1 hy.1).gives (Ok := Ok2 x y) (g := fun w => WBinOp.eval .urem (x.sem w) (y.sem w))
    fun w _ => rfl
  unfold rem
  split
  · exact hq
  rename_i b hb
  split
  · rename_i a ha
    exact .const hi fun w _ => by rw [Val.sem, Val.sem, const?_eval ha, const?_eval hb]
  split
  · rename_i k hk
    obtain ⟨k1, k2⟩ := Opt.log2?_spec hk
    exact (andF_yields hD hi hx.1 (bounded_const _ _)).gives fun w _ => by
      rw [show y.sem w = b from const?_eval hb w, k2, WBinOp.eval, Opt.pow_ne_zero k1, Opt.mod_pow _ k1, eval_const]; rfl
  · exact hq

def bin (op : WBinOp) (x y : Val) (s : St) : Val × St :=
  match op with
  | .add => add x y s
  | .sub => sub x y s
  | .mul => mul x y s
  | .udiv => div x y s
  | .urem => rem x y s
  | .and => logic andF x y s
  | .or => logic orF x y s
  | .xor => logic (fun a b s => tidy (xorF a b) s) x y s

theorem bin_gives (hD : Pub D) (hi : s.Inv D) (op : WBinOp) {x y : Val} (hx : x.Bounded s.next)
    (hy : y.Bounded s.next) : Gives D s (bin op x y s) (Ok2 x y) fun w => op.eval (x.sem w) (y.sem w) := by
  cases op
  · exact add_gives hD hi hx hy
  · exact sub_gives hD hi hx hy
  · exact mul_gives hD hi hx hy
  · exact div_gives hD hi hx hy
  · exact rem_gives hD hi hx hy
  · exact logic_gives hD (g := (· &&& ·)) top_and bit_and (fun x y => andF_yields hD hi) hx hy
  · exact logic_gives hD (g := (· ||| ·)) (b := (· || ·)) (fun p q => BitVec.getLsbD_or)
      (fun p q => by cases p <;> cases q <;> rfl) (fun x y => orF_yields hD hi) hx hy
  · exact logic_gives hD (g := (· ^^^ ·)) top_xor bit_xor (fun x y a b => by
      obtain ⟨h1, h2⟩ := tidy_yields hD hi (bounded_xorF a b)
      exact ⟨h1.weaken (fun _ _ h => h) fun w _ e => e.trans (xorF_eval _ _ _), h2⟩) hx hy

/-! ## Comparisons -/

/-- A form whose top bit is `x < y`: no carry out of `x + ¬y + 1`. -/
def lessF (x y : SlabLin) (s : St) : SlabLin × St :=
  match const? x, const? y with
  | some a, some b => (SlabLin.const (maskOf (a.ult b)), s)
  | _, _ => let r := carry x y.not true s; ((SlabLin.word r.1).not, r.2)

theorem top_not (a : BitVec 64) : top (~~~a) = !top a := by
  unfold top; rw [BitVec.getLsbD_not]; simp

theorem lessF_ext (hD : Pub D) (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Ext D s (lessF x y s).2 (fun _ => True)
        (fun w => top ((lessF x y s).1.eval w) = (x.eval w).ult (y.eval w)) ∧
      (lessF x y s).1.Bounded (lessF x y s).2.next := by
  unfold lessF
  split
  · rename_i a b ha hb
    exact ⟨Ext.refl hi fun w _ => by rw [eval_const, top_bit, const?_eval ha, const?_eval hb], bounded_const _ _⟩
  · obtain ⟨h1, h2⟩ := carry_ext hD hi hx (bounded_not hy) true
    refine ⟨h1.weaken (fun _ _ h => h) fun w _ h => ?_, bounded_not (bounded_word h2)⟩
    rw [eval_not, eval_word, top_not, top, h.top, eval_not, BitVec.toNat_not, BitVec.ult, Bool.toNat_true]
    have := (x.eval w).isLt
    have := (y.eval w).isLt
    rw [Bool.eq_iff_iff]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
    omega

/-- A form whose top bit is `x ≠ y`. -/
def unequal (x y : Val) (s : St) : SlabLin × St :=
  match x.bool?, y.bool? with
  | some t, some u => (xorF t u, s)
  | _, _ => truthOf (Val.of (xorF x.form y.form)) s

theorem unequal_ext (hD : Pub D) (hi : s.Inv D) {x y : Val} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Ext D s (unequal x y s).2 (fun _ => True)
        (fun w => Ok2 x y w → top ((unequal x y s).1.eval w) = (x.sem w != y.sem w)) ∧
      (unequal x y s).1.Bounded (unequal x y s).2.next := by
  unfold unequal
  split
  · rename_i t u ht hu
    obtain ⟨t1, t2⟩ := Val.bool?_spec ht
    obtain ⟨u1, u2⟩ := Val.bool?_spec hu
    refine ⟨Ext.refl hi fun w _ o => ?_, bounded_xorF (t2 _ hx) (u2 _ hy)⟩
    rw [xorF_eval, top_xor, t1 w o.1, u1 w o.2]
    cases top (t.eval w) <;> cases top (u.eval w) <;> decide
  · obtain ⟨h1, h2⟩ := truthOf_ext hD hi (v := Val.of (xorF x.form y.form)) ⟨bounded_xorF hx.1 hy.1, fun _ h => nomatch h⟩
    refine ⟨h1.weaken (fun _ _ h => h) fun w _ h _ => (h fun _ h => nomatch h).trans ?_, h2⟩
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    show ((xorF x.form y.form).eval w ≠ 0#64) ↔ _
    rw [xorF_eval, Ne, BitVec.xor_eq_zero_iff]; rfl

def signBit : BitVec 64 := 1#64 <<< 63

/-- `x` with its sign bit flipped: signed order becomes unsigned. -/
def flip (x : SlabLin) : SlabLin := x.xor (SlabLin.const signBit)

theorem flip_toNat (x : BitVec 64) :
    (x ^^^ signBit).toNat = if x.toNat < 2 ^ 63 then x.toNat + 2 ^ 63 else x.toNat - 2 ^ 63 := by
  have h : x ^^^ signBit = x + signBit := by
    have hs : ∀ i, i < 64 → BitVec.carry i x signBit false = false := fun i hi => by
      unfold BitVec.carry
      have e : signBit.toNat % 2 ^ i = 0 := by
        have : signBit.toNat = 2 ^ i * 2 ^ (63 - i) := by
          rw [← Nat.pow_add, show i + (63 - i) = 63 by omega]; decide
        rw [this, Nat.mul_mod_right]
      rw [e, decide_eq_false_iff_not]
      have := Nat.mod_lt x.toNat (Nat.two_pow_pos i)
      simp only [Bool.toNat_false]
      omega
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_add hi, hs i hi, BitVec.getLsbD_xor, Bool.xor_false]
  have e : signBit.toNat = 2 ^ 63 := by decide
  have := x.isLt
  rw [h, BitVec.toNat_add, e]
  split <;> omega

theorem flip_ult (x y : BitVec 64) : (x ^^^ signBit).ult (y ^^^ signBit) = x.slt y := by
  have := x.isLt
  have := y.isLt
  rw [Bool.eq_iff_iff, BitVec.ult, decide_eq_true_eq, flip_toNat, flip_toNat, BitVec.slt, decide_eq_true_eq]
  rw [← toI64_eq_toInt, ← toI64_eq_toInt]
  unfold Dsig.Hypergraph.Weld.toI64 Dsig.Hypergraph.Weld.w64
  split <;> split <;> omega

theorem ule_eq (x y : BitVec 64) : x.ule y = !(y.ult x) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.ule, BitVec.ult, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem sle_eq (x y : BitVec 64) : x.sle y = !(y.slt x) := by
  rw [Bool.eq_iff_iff]
  simp only [BitVec.sle, BitVec.slt, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

/-- A form whose top bit is the comparison. -/
def cmpF (op : WCmpOp) (x y : Val) (s : St) : SlabLin × St :=
  let neg := fun (r : SlabLin × St) => (r.1.not, r.2)
  match op with
  | .ne => unequal x y s
  | .eq => neg (unequal x y s)
  | .ult => lessF x.form y.form s
  | .ugt => lessF y.form x.form s
  | .uge => neg (lessF x.form y.form s)
  | .ule => neg (lessF y.form x.form s)
  | .slt => lessF (flip x.form) (flip y.form) s
  | .sgt => lessF (flip y.form) (flip x.form) s
  | .sge => neg (lessF (flip x.form) (flip y.form) s)
  | .sle => neg (lessF (flip y.form) (flip x.form) s)

theorem cmpF_ext (hD : Pub D) (hi : s.Inv D) (op : WCmpOp) {x y : Val} (hx : x.Bounded s.next)
    (hy : y.Bounded s.next) :
    Ext D s (cmpF op x y s).2 (fun _ => True)
        (fun w => Ok2 x y w → top ((cmpF op x y s).1.eval w) = op.eval (x.sem w) (y.sem w)) ∧
      (cmpF op x y s).1.Bounded (cmpF op x y s).2.next := by
  have fb : ∀ {l : SlabLin}, l.Bounded s.next → (flip l).Bounded s.next := fun h => bounded_xor h (bounded_const _ _)
  have fe : ∀ (l : SlabLin) (w : Wit), (flip l).eval w = l.eval w ^^^ signBit := fun l w => by
    rw [flip, eval_xor, eval_const]
  have pos : ∀ {r : SlabLin × St} {p q : Wit → Prop} (_ : Ext D s r.2 (fun _ => True) p ∧ r.1.Bounded r.2.next)
      (_ : ∀ w, p w → q w), Ext D s r.2 (fun _ => True) q ∧ r.1.Bounded r.2.next :=
    fun h k => ⟨h.1.weaken (fun _ _ h => h) fun w _ => k w, h.2⟩
  have neg : ∀ {r : SlabLin × St} {p q : Wit → Prop} (_ : Ext D s r.2 (fun _ => True) p ∧ r.1.Bounded r.2.next)
      (_ : ∀ w, p w → q w), Ext D s r.2 (fun _ => True) q ∧ r.1.not.Bounded r.2.next :=
    fun h k => ⟨h.1.weaken (fun _ _ h => h) fun w _ => k w, bounded_not h.2⟩
  cases op <;> dsimp only [cmpF, WCmpOp.eval]
  · refine neg (unequal_ext hD hi hx hy) fun w h o => ?_
    rw [eval_not, top_not, h o]
    simp [bne]
  · exact pos (unequal_ext hD hi hx hy) fun w h o => h o
  · exact pos (lessF_ext hD hi hx.1 hy.1) fun w h _ => h
  · exact neg (lessF_ext hD hi hy.1 hx.1) fun w h _ => by rw [eval_not, top_not, h, ule_eq]; rfl
  · exact pos (lessF_ext hD hi hy.1 hx.1) fun w h _ => h
  · exact neg (lessF_ext hD hi hx.1 hy.1) fun w h _ => by rw [eval_not, top_not, h, ule_eq]; rfl
  · exact pos (lessF_ext hD hi (fb hx.1) (fb hy.1)) fun w h _ => by rw [h, fe, fe, flip_ult]; rfl
  · exact neg (lessF_ext hD hi (fb hy.1) (fb hx.1)) fun w h _ => by rw [eval_not, top_not, h, fe, fe, flip_ult, sle_eq]; rfl
  · exact pos (lessF_ext hD hi (fb hy.1) (fb hx.1)) fun w h _ => by rw [h, fe, fe, flip_ult]; rfl
  · exact neg (lessF_ext hD hi (fb hx.1) (fb hy.1)) fun w h _ => by rw [eval_not, top_not, h, fe, fe, flip_ult, sle_eq]; rfl

def cmp (op : WCmpOp) (x y : Val) (s : St) : Val × St :=
  let r := cmpF op x y s
  ofTruth r.1 r.2

theorem cmp_gives (hD : Pub D) (hi : s.Inv D) (op : WCmpOp) {x y : Val} (hx : x.Bounded s.next)
    (hy : y.Bounded s.next) : Gives D s (cmp op x y s) (Ok2 x y) fun w => bit (op.eval (x.sem w) (y.sem w)) := by
  obtain ⟨h1, h2⟩ := cmpF_ext hD hi op hx hy
  exact h1.givesAfter (ofTruth_gives hD h1.inv h2 (Ok := fun w => top ((cmpF op x y s).1.eval w) = op.eval (x.sem w) (y.sem w))
    (b := fun w => op.eval (x.sem w) (y.sem w)) fun w e => e) (fun w h o => h o) fun w _ _ => rfl

/-! ## Conditionals -/

/-- `x` where the mask `g` is all ones, `y` where it is 0. -/
def mux (g : SlabLin) (x y : Val) (s : St) : Val × St :=
  if x.form = y.form then (x, s) else
  match x.bool?, y.bool? with
  | some t, some u =>
    let r := andF g (xorF t u) s
    ofTruth (xorF u r.1) r.2
  | _, _ =>
    let r := andF g (xorF x.form y.form) s
    let t := tidy (xorF y.form r.1) r.2
    (Val.of t.1, t.2)

theorem mux_word (b : Bool) (x y : BitVec 64) : y ^^^ (maskOf b &&& (x ^^^ y)) = if b then x else y := by
  cases b
  · simp [maskOf]
  · have : ones &&& (x ^^^ y) = x ^^^ y := BitVec.allOnes_and
    simp only [maskOf, ↓reduceIte, this]
    rw [BitVec.xor_comm x y, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem mux_gives (hD : Pub D) (hi : s.Inv D) {g : SlabLin} (hg : g.Bounded s.next) {x y : Val}
    (hx : x.Bounded s.next) (hy : y.Bounded s.next) (b : Wit → Bool) :
    Gives D s (mux g x y s) (fun w => g.eval w = maskOf (b w) ∧ Ok2 x y w)
      fun w => if b w then x.sem w else y.sem w := by
  unfold mux
  split
  · rename_i h
    exact .same hi hx fun w o => ⟨o.2.1, by rw [Val.sem, Val.sem, h]; cases b w <;> rfl⟩
  split
  · rename_i t u ht hu
    obtain ⟨t1, t2⟩ := Val.bool?_spec ht
    obtain ⟨u1, u2⟩ := Val.bool?_spec hu
    obtain ⟨h1, h2⟩ := andF_yields hD hi hg (bounded_xorF (t2 _ hx) (u2 _ hy))
    refine h1.givesAfter (ofTruth_gives hD h1.inv (bounded_xorF (lin_bounded_mono (u2 _ hy) h1.le) h2)
      (Ok := fun w => g.eval w = maskOf (b w) ∧ (andF g (xorF t u) s).1.eval w = g.eval w &&& (xorF t u).eval w)
      (b := fun w => if b w then top (t.eval w) else top (u.eval w)) fun w e => ?_)
      (fun w h o => ⟨o.1, h⟩) fun w _ o => ?_
    · rw [xorF_eval, e.2, e.1, xorF_eval, mux_word]
      cases b w <;> rfl
    · rw [t1 w o.2.1, u1 w o.2.2]
      cases b w <;> rfl
  · obtain ⟨h1, h2⟩ := andF_yields hD hi hg (bounded_xorF hx.1 hy.1)
    obtain ⟨h3, h4⟩ := tidy_yields hD h1.inv (bounded_xorF (lin_bounded_mono hy.1 h1.le) h2)
    have h5 : Yields D s (tidy (xorF y.form (andF g (xorF x.form y.form) s).1) (andF g (xorF x.form y.form) s).2)
        fun w => y.form.eval w ^^^ (g.eval w &&& (x.form.eval w ^^^ y.form.eval w)) :=
      ⟨h1.andThen h3 fun w a e => e.trans (by dsimp only at a ⊢; rw [xorF_eval, a, xorF_eval]), h4⟩
    exact h5.gives fun w o => by rw [o.1, mux_word]; rfl

def muxAll (g : SlabLin) : List Val → List Val → St → List Val × St
  | x :: xs, y :: ys, s =>
    let r := mux g x y s
    let q := muxAll g xs ys r.2
    (r.1 :: q.1, q.2)
  | _, _, s => ([], s)

theorem muxAll_ext (hD : Pub D) (b : Wit → Bool) : ∀ {s : St} (_ : s.Inv D) {g : SlabLin}
    (_ : g.Bounded s.next) (xs ys : List Val), xs.length = ys.length → (∀ v ∈ xs, v.Bounded s.next) →
    (∀ v ∈ ys, v.Bounded s.next) →
    Ext D s (muxAll g xs ys s).2 (fun _ => True) (fun w => g.eval w = maskOf (b w) → (∀ v ∈ xs, v.Ok w) →
        (∀ v ∈ ys, v.Ok w) → (∀ v ∈ (muxAll g xs ys s).1, v.Ok w) ∧
        (muxAll g xs ys s).1.map (Val.sem w) = if b w then xs.map (Val.sem w) else ys.map (Val.sem w)) ∧
      ∀ v ∈ (muxAll g xs ys s).1, v.Bounded (muxAll g xs ys s).2.next
  | s, hi, g, _, [], [], _, _, _ => ⟨Ext.refl hi fun w _ _ _ _ => ⟨(fun _ h => nomatch h), by cases b w <;> rfl⟩, fun _ h => nomatch h⟩
  | s, hi, g, hg, x :: xs, y :: ys, hl, hx, hy => by
    obtain ⟨h1, h2⟩ := mux_gives hD hi hg (hx x List.mem_cons_self) (hy y List.mem_cons_self) b
    obtain ⟨h3, h4⟩ := muxAll_ext hD b h1.inv (lin_bounded_mono hg h1.le) xs ys (by simpa using hl)
      (fun v hv => (hx v (List.mem_cons_of_mem _ hv)).mono h1.le) (fun v hv => (hy v (List.mem_cons_of_mem _ hv)).mono h1.le)
    refine ⟨h1.andThen h3 fun w a c e ox oy => ?_, List.forall_mem_cons.mpr ⟨h2.mono h3.le, h4⟩⟩
    obtain ⟨ox1, ox2⟩ := List.forall_mem_cons.mp ox
    obtain ⟨oy1, oy2⟩ := List.forall_mem_cons.mp oy
    obtain ⟨a1, a2⟩ := a ⟨e, ox1, oy1⟩
    obtain ⟨c1, c2⟩ := c e ox2 oy2
    refine ⟨List.forall_mem_cons.mpr ⟨a1, c1⟩, ?_⟩
    simp only [muxAll, List.map_cons, a2, c2]
    cases b w <;> rfl

/-! ## Tables -/

/-- The least even `k ≥ 2` with `n ≤ 2 ^ k` among the first `fuel`: addresses are read in base 4. -/
def addrBits (n : Nat) (k : Nat := 2) : Nat → Nat
  | 0 => k
  | fuel + 1 => if n ≤ 2 ^ k then k else addrBits n (k + 2) fuel

/-- A table as pairs `(entry, 1)`, padded with `(0, 0)`: the second word says the index is in range. -/
def tableDecl (tbl : List Word64) : ShoutTableDecl :=
  let k := addrBits tbl.length 2 tbl.length
  ⟨k, 2, .publicTable (tbl.map (fun v => [v, 1#64]) ++ List.replicate (2 ^ k - tbl.length) [0#64, 0#64])⟩

def decls (T : List (List Word64)) : List ShoutTableDecl := T.map tableDecl

theorem decls_pub (T : List (List Word64)) : Pub (decls T) := fun d hd => by
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hd
  rfl

theorem addrBits_ge (n : Nat) : ∀ (fuel k : Nat), n ≤ 2 ^ (k + fuel) → n ≤ 2 ^ addrBits n k fuel
  | 0, _, h => h
  | fuel + 1, k, h => by
    unfold addrBits
    split
    · assumption
    · refine addrBits_ge n fuel (k + 2) (Nat.le_trans h (Nat.pow_le_pow_right (by decide) (by omega)))

theorem length_le_addrBits (tbl : List Word64) : tbl.length ≤ 2 ^ (tableDecl tbl).addrBits :=
  addrBits_ge _ _ _ (Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide) (by omega)))

theorem tableDecl_entry (tbl : List Word64) (w : Wit) (i : Nat) :
    (tableDecl tbl).entryWord w i 0 = tbl.getD i 0#64 ∧
      (tableDecl tbl).entryWord w i 1 = bit (decide (i < tbl.length)) := by
  unfold tableDecl ShoutTableDecl.entryWord
  dsimp only
  by_cases h : i < tbl.length
  · have : (tbl.map (fun v => [v, 1#64]) ++ List.replicate (2 ^ addrBits tbl.length 2 tbl.length - tbl.length) [0#64, 0#64]).getD i [] =
        [tbl[i], 1#64] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using h)]
      simp [h]
    rw [this]
    simp [h, bit]
  · have : ∀ j, ((tbl.map (fun v => [v, 1#64]) ++ List.replicate (2 ^ addrBits tbl.length 2 tbl.length - tbl.length) [0#64, 0#64]).getD i []).getD j 0#64 = 0#64 := by
      intro j
      rw [List.getD_eq_getElem?_getD (l := _ ++ _), List.getElem?_append_right (by simpa using Nat.le_of_not_lt h),
        List.getElem?_replicate]
      split
      · rcases j with _ | _ | j <;> rfl
      · rfl
    rw [this, this]
    simp [h, bit]

/-- The new word `s.next` is entry `a` of table `tid`, and `a` is in range. -/
def St.look (s : St) (tid : Nat) (a : SlabLin) : St :=
  { s with next := s.next + 1, reads := ⟨tid, a, [SlabLin.word s.next, SlabLin.const 1#64]⟩ :: s.reads }

theorem look_ext {T : List (List Word64)} (hi : s.Inv (decls T)) {tid : Nat} {tbl : List Word64} (ht : T[tid]? = some tbl)
    {a : SlabLin} (ha : a.Bounded s.next) :
    Ext (decls T) s (s.look tid a) (fun w => (a.eval w).toNat < tbl.length)
      (fun w => tbl[(a.eval w).toNat]? = some (w s.next)) := by
  have hd : (decls T)[tid]? = some (tableDecl tbl) := by simp [decls, ht]
  have hself : s.next < s.next + 1 := Nat.lt_succ_self _
  exact {
    le := Nat.le_succ _
    rows := fun _ h => h
    muls := fun _ h => h
    reads := fun _ h => List.mem_cons_of_mem _ h
    inv := { hi.mono (Nat.le_succ _) (rows := s.rows) (fun _ h => h)
        fun r h => andRow_bounded_mono (hi.rows r h) (Nat.le_succ _) with
      reads := fun r hr => by
        rcases List.mem_cons.mp hr with rfl | hr
        · refine ⟨(List.getElem?_eq_some_iff.mp hd).1, lin_bounded_mono ha (Nat.le_succ _), ?_⟩
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          exact ⟨bounded_word hself, bounded_const _ _⟩
        · exact read_bounded_mono (hi.reads r hr) (Nat.le_succ _) }
    sound := fun w hw => by
      obtain ⟨d, e, _, _, hv⟩ := hw.reads _ List.mem_cons_self
      rw [hd] at e
      cases e
      have h0 := hv 0 (by simp)
      have h1 := hv 1 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ, eval_word, eval_const,
        (tableDecl_entry tbl w _).1, (tableDecl_entry tbl w _).2] at h0 h1
      have hlt : (a.eval w).toNat < tbl.length := by
        by_cases h : (a.eval w).toNat < tbl.length
        · exact h
        · rw [decide_eq_false h] at h1; exact absurd h1 (by decide)
      rw [h0, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
    complete := fun w hw hp => by
      have hag := upd_agree s.next w (tbl.getD (a.eval w).toNat 0#64)
      have hs := hw.congr (decls_pub T) hi hag
      refine ⟨_, hag, ⟨hs.rows, hs.muls, List.forall_mem_cons.mpr ⟨⟨_, hd, rfl, ?_, fun j hj => ?_⟩, hs.reads⟩⟩⟩
      · rw [lin_congr ha hag]
        exact Nat.lt_of_lt_of_le hp (length_le_addrBits tbl)
      · rw [lin_congr ha hag]
        rcases j with _ | _ | j
        · exact ((eval_word _ _).trans (upd_self _ _ _)).trans (tableDecl_entry tbl _ _).1.symm
        · refine ((eval_const _ _).trans ?_).trans (tableDecl_entry tbl _ _).2.symm
          rw [decide_eq_true hp]; rfl
        · exact absurd (show j + 2 < 2 from hj) (by omega) }

/-! ## Effects under a mask -/

/-- The mask `m` is all ones or 0, and all ones only when `P`. -/
def Under (m : SlabLin) (P : Wit → Prop) (w : Wit) : Prop := m.eval w = 0#64 ∨ (m.eval w = ones ∧ P w)

/-- The mask of `v ≠ 0`. -/
def liveF (v : Val) (s : St) : SlabLin × St :=
  let t := truthOf v s
  shiftF (.sar 63) t.1 t.2

theorem liveF_ext (hD : Pub D) (hi : s.Inv D) {v : Val} (hv : v.Bounded s.next) :
    Ext D s (liveF v s).2 (fun _ => True) (fun w => v.Ok w → (liveF v s).1.eval w = maskOf (v.sem w != 0#64)) ∧
      (liveF v s).1.Bounded (liveF v s).2.next := by
  obtain ⟨h1, h2⟩ := truthOf_ext hD hi hv
  obtain ⟨h3, h4⟩ := mask_yields hD h1.inv h2
  exact ⟨h1.andThen h3 fun w a b o => b.trans (by dsimp only; rw [a o]), h4⟩

/-- `x ∧ y = 0`. -/
def disjoint (x y : SlabLin) (s : St) : St :=
  if const? x = some 0#64 then s else s.require ⟨x, y, SlabLin.zero⟩

theorem disjoint_ext (hi : s.Inv D) {x y : SlabLin} (hx : x.Bounded s.next) (hy : y.Bounded s.next) :
    Ext D s (disjoint x y s) (fun w => x.eval w &&& y.eval w = 0#64) (fun w => x.eval w &&& y.eval w = 0#64) := by
  unfold disjoint
  split
  · rename_i h
    exact Ext.refl hi fun w _ => by rw [const?_eval h, BitVec.zero_and]
  · exact (require_ext hi (r := ⟨x, y, SlabLin.zero⟩) ⟨hx, hy, bounded_zero _⟩).weaken
      (fun w _ h => (andZero_sat_iff w x y).mpr h) fun w _ h => (andZero_sat_iff w x y).mp h

/-- `v ≠ 0` where the mask `m` is all ones. -/
def assertF (m : SlabLin) (v : Val) (s : St) : St :=
  let g := liveF v s
  disjoint g.1.not m g.2

theorem assertF_ext (hD : Pub D) (hi : s.Inv D) {m : SlabLin} (hm : m.Bounded s.next) {v : Val} (hv : v.Bounded s.next) :
    Ext D s (assertF m v s) (fun w => v.Ok w ∧ Under m (fun w => v.sem w ≠ 0#64) w)
      (fun w => v.Ok w → m.eval w = ones → v.sem w ≠ 0#64) := by
  obtain ⟨h1, h2⟩ := liveF_ext hD hi hv
  refine h1.seq (disjoint_ext h1.inv (bounded_not h2) (lin_bounded_mono hm h1.le)) (fun _ _ _ => trivial) ?_ ?_
  · intro w w1 ha hp _ hg
    rw [eval_not, hg (hp.1.congr hv ha), Val.sem_congr hv ha, lin_congr hm ha]
    rcases hp.2 with h | ⟨h, h0⟩
    · rw [h, BitVec.and_zero]
    · rw [h, bne_iff_ne.mpr h0]; decide
  · intro w _ hg h o hm1 h0
    rw [eval_not, hg o, hm1, h0] at h
    exact absurd h (by decide)

/-- Entry `idx` of table `tid` where `m` is all ones and `live` is not 0, else 0. -/
def readF (tid : Nat) (tbl : List Word64) (m : SlabLin) (live idx : Val) (s : St) : Val × St :=
  let g := liveF live s
  match const? idx.form with
  | some i =>
    match tbl[i.toNat]? with
    | some v => let r := andF g.1 (SlabLin.const v) g.2; (Val.of r.1, r.2)
    | none => (Val.const 0#64, disjoint g.1 m g.2)
  | none =>
    match tbl with
    | [] => (Val.const 0#64, disjoint g.1 m g.2)
    | _ :: _ =>
      let u := andF m g.1 g.2
      let a := andF u.1 idx.form u.2
      let r := andF g.1 (SlabLin.word a.2.next) (a.2.look tid a.1)
      (Val.of r.1, r.2)

/-- What the lookup gives when it runs. -/
def entry (tbl : List Word64) (live idx : BitVec 64) : Option Word64 :=
  if live = 0#64 then some 0#64 else tbl[idx.toNat]?

theorem maskOf_and (a b : Bool) : maskOf a &&& maskOf b = maskOf (a && b) := by cases a <;> cases b <;> decide

theorem readF_ext {T : List (List Word64)} (hi : s.Inv (decls T)) {tid : Nat} {tbl : List Word64}
    (ht : T[tid]? = some tbl) {m : SlabLin} (hm : m.Bounded s.next) {live idx : Val}
    (hl : live.Bounded s.next) (hx : idx.Bounded s.next) :
    Ext (decls T) s (readF tid tbl m live idx s).2
        (fun w => Ok2 live idx w ∧ Under m (fun w => (entry tbl (live.sem w) (idx.sem w)).isSome = true) w)
        (fun w => Ok2 live idx w → (readF tid tbl m live idx s).1.Ok w ∧
          (m.eval w = ones → entry tbl (live.sem w) (idx.sem w) = some ((readF tid tbl m live idx s).1.sem w))) ∧
      (readF tid tbl m live idx s).1.Bounded (readF tid tbl m live idx s).2.next := by
  have hD := decls_pub T
  obtain ⟨h1, h2⟩ := liveF_ext hD hi hl
  -- a lookup that must not run
  have dead : (∀ w, tbl[(idx.sem w).toNat]? = none) →
      Ext (decls T) s (disjoint (liveF live s).1 m (liveF live s).2)
        (fun w => Ok2 live idx w ∧ Under m (fun w => (entry tbl (live.sem w) (idx.sem w)).isSome = true) w)
        (fun w => Ok2 live idx w → (Val.const 0#64).Ok w ∧
          (m.eval w = ones → entry tbl (live.sem w) (idx.sem w) = some ((Val.const 0#64).sem w))) := fun hn => by
    refine h1.seq (disjoint_ext h1.inv h2 (lin_bounded_mono hm h1.le)) (fun _ _ _ => trivial) ?_ ?_
    · intro w w1 ha hp _ hg
      rw [hg (hp.1.1.congr hl ha), Val.sem_congr hl ha, lin_congr hm ha]
      rcases hp.2 with h | ⟨h, h0⟩
      · rw [h, BitVec.and_zero]
      · unfold entry at h0
        split at h0
        · rename_i e; rw [e]; exact BitVec.zero_and
        · rw [hn w] at h0; cases h0
    · intro w _ hg h o
      refine ⟨Val.const_ok _ _, fun hm1 => ?_⟩
      rw [hg o.1, hm1] at h
      have : live.sem w = 0#64 := by
        by_cases h0 : live.sem w = 0#64
        · exact h0
        · rw [bne_iff_ne.mpr h0] at h; exact absurd h (by decide)
      rw [this]; rfl
  unfold readF
  dsimp only
  split
  · rename_i i hc
    have hi' : ∀ w, idx.sem w = i := fun w => const?_eval hc w
    split
    · rename_i v hv
      obtain ⟨h3, h4⟩ := andF_yields hD h1.inv h2 (bounded_const _ v)
      refine ⟨h1.seq h3 (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) fun w _ hg e o => ⟨(fun _ h => nomatch h), fun _ => ?_⟩,
        h4, fun _ h => nomatch h⟩
      show _ = some ((andF _ _ _).1.eval w)
      rw [e]; dsimp only
      rw [hg o.1, eval_const, hi' w, entry, hv]
      by_cases h0 : live.sem w = 0#64
      · rw [h0]; simp [maskOf]
      · rw [bne_iff_ne.mpr h0, ite_eq_right h0]
        exact congrArg some (BitVec.allOnes_and (x := v)).symm
    · rename_i hv
      exact ⟨dead fun w => by rw [hi' w]; exact hv, Val.const_bounded _ _⟩
  · split
    · exact ⟨dead fun w => by simp, Val.const_bounded _ _⟩
    · rename_i e0 es
      obtain ⟨h3, h4⟩ := andF_yields hD h1.inv (lin_bounded_mono hm h1.le) h2
      obtain ⟨h5, h6⟩ := andF_yields hD h3.inv h4 (lin_bounded_mono hx.1 (Nat.le_trans h1.le h3.le))
      have h13 := h1.andThen h3 (Q := fun w => (live.Ok w → (liveF live s).1.eval w = maskOf (live.sem w != 0#64)) ∧
        (andF m (liveF live s).1 (liveF live s).2).1.eval w = m.eval w &&& (liveF live s).1.eval w) fun w a b => ⟨a, b⟩
      have h15 := h13.andThen h5 (Q := fun w => live.Ok w → (liveF live s).1.eval w = maskOf (live.sem w != 0#64) ∧
        (andF (andF m (liveF live s).1 (liveF live s).2).1 idx.form (andF m (liveF live s).1 (liveF live s).2).2).1.eval w =
          m.eval w &&& maskOf (live.sem w != 0#64) &&& idx.sem w) fun w a b o => ⟨a.1 o, b.trans (by dsimp only; rw [a.2, a.1 o]; rfl)⟩
      have h7 := look_ext h5.inv ht h6
      have h17 := h15.seq h7
        (P := fun w => Ok2 live idx w ∧ Under m (fun w => (entry (e0 :: es) (live.sem w) (idx.sem w)).isSome = true) w)
        (Q := fun w => live.Ok w → (liveF live s).1.eval w = maskOf (live.sem w != 0#64) ∧
          (e0 :: es)[(m.eval w &&& maskOf (live.sem w != 0#64) &&& idx.sem w).toNat]? =
            some (w (andF (andF m (liveF live s).1 (liveF live s).2).1 idx.form (andF m (liveF live s).1 (liveF live s).2).2).2.next))
        (fun _ _ _ => trivial) (fun w w1 ha hp _ hq => ?_) (fun w _ hq hr o => ⟨(hq o).1, by rw [← (hq o).2]; exact hr⟩)
      · obtain ⟨h8, h9⟩ := andF_yields hD h17.inv
          (lin_bounded_mono h2 (Nat.le_trans (Nat.le_trans h3.le h5.le) h7.le)) (bounded_word (Nat.lt_succ_self _))
        refine ⟨h17.seq h8 (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) fun w _ hq e o => ⟨(fun _ h => nomatch h), fun hm1 => ?_⟩,
          h9, fun _ h => nomatch h⟩
        obtain ⟨q1, q2⟩ := hq o.1
        show _ = some ((andF _ _ _).1.eval w)
        rw [e]; dsimp only
        rw [eval_word, q1]
        unfold entry
        by_cases h0 : live.sem w = 0#64
        · rw [h0]; simp [maskOf]
        · rw [hm1, bne_iff_ne.mpr h0] at q2
          rw [bne_iff_ne.mpr h0, ite_eq_right h0]
          have e1 : ones &&& maskOf true &&& idx.sem w = idx.sem w := by
            show ones &&& ones &&& idx.sem w = _
            rw [BitVec.and_self]; exact BitVec.allOnes_and
          rw [e1] at q2
          rw [q2]
          exact congrArg some (BitVec.allOnes_and (x := w _)).symm
      · rw [(hq (hp.1.1.congr hl ha)).2, lin_congr hm ha, Val.sem_congr hl ha, Val.sem_congr hx ha]
        rcases hp.2 with h | ⟨h, h0⟩
        · rw [h, BitVec.zero_and, BitVec.zero_and]; simp
        · unfold entry at h0
          split at h0
          · rename_i e
            rw [e, show maskOf ((0#64 : BitVec 64) != 0#64) = 0#64 from rfl, BitVec.and_zero, BitVec.zero_and]; simp
          · rename_i e
            have e1 : m.eval w &&& maskOf (live.sem w != 0#64) &&& idx.sem w = idx.sem w := by
              rw [h, bne_iff_ne.mpr e]
              show ones &&& ones &&& idx.sem w = _
              rw [BitVec.and_self]; exact BitVec.allOnes_and
            rw [e1]
            simpa using h0

/-! ## Regions -/

/-- The inputs of a region and the results of its nodes so far. -/
structure Env where
  ins : Array Val
  vals : Array (List Val) := #[]

def Env.get (e : Env) : WPort → Option Val
  | .inp i => e.ins[i]?
  | .out n k => e.vals[n]?.bind (·[k]?)

def sems (w : Wit) (vs : List Val) : List WVal := vs.map fun v => .w64 (v.sem w)

def Env.All (e : Env) (P : Val → Prop) : Prop := (∀ v ∈ e.ins.toList, P v) ∧ ∀ l ∈ e.vals.toList, ∀ v ∈ l, P v

theorem Env.All.mono {e : Env} {P Q : Val → Prop} (h : e.All P) (hq : ∀ v, P v → Q v) : e.All Q :=
  ⟨fun v hv => hq v (h.1 v hv), fun l hl v hv => hq v (h.2 l hl v hv)⟩

theorem Env.get_mem {e : Env} {p : WPort} {v : Val} (h : e.get p = some v) {P : Val → Prop} (ha : e.All P) : P v := by
  cases p with
  | inp i => exact ha.1 v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))
  | out n k =>
    obtain ⟨l, hl, hk⟩ := Option.bind_eq_some_iff.mp h
    exact ha.2 l (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hl)) v (List.mem_of_getElem? hk)

/-- The values the evaluator holds where the builder holds `e`. -/
def Env.insAt (e : Env) (w : Wit) : List WVal := sems w e.ins.toList
def Env.valsAt (e : Env) (w : Wit) : List (List WVal) := e.vals.toList.map (sems w)

theorem Env.get_eval {e : Env} {p : WPort} {v : Val} (h : e.get p = some v) (w : Wit) :
    getWVal (e.insAt w) (e.valsAt w) p = some (.w64 (v.sem w)) := by
  cases p with
  | inp i =>
    have h : e.ins[i]? = some v := h
    simp [getWVal, Env.insAt, sems, h]
  | out n k =>
    obtain ⟨l, hl, hk⟩ := Option.bind_eq_some_iff.mp h
    simp [getWVal, Env.valsAt, sems, hl, hk]

theorem Env.getAll {e : Env} : ∀ {ps : List WPort} {vs : List Val}, ps.mapM e.get = some vs →
    (∀ w, ps.mapM (getWVal (e.insAt w) (e.valsAt w)) = some (sems w vs)) ∧
      ∀ P : Val → Prop, e.All P → ∀ v ∈ vs, P v
  | [], vs, h => by
    cases h
    exact ⟨fun w => rfl, fun _ _ _ h => nomatch h⟩
  | p :: ps, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨v, hv, vs', hvs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := Env.getAll hvs
    refine ⟨fun w => ?_, fun P ha => List.forall_mem_cons.mpr ⟨Env.get_mem hv ha, h2 P ha⟩⟩
    simp only [List.mapM_cons, Env.get_eval hv, h1 w, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl

theorem sems_congr {n : Nat} {vs : List Val} (h : ∀ v ∈ vs, v.Bounded n) {w w' : Wit} (ha : Agree n w w') :
    sems w' vs = sems w vs := List.map_congr_left fun v hv => by rw [Val.sem_congr (h v hv) ha]

theorem Env.insAt_congr {n : Nat} {e : Env} (h : e.All (Val.Bounded n)) {w w' : Wit} (ha : Agree n w w') :
    e.insAt w' = e.insAt w := sems_congr h.1 ha

theorem Env.valsAt_congr {n : Nat} {e : Env} (h : e.All (Val.Bounded n)) {w w' : Wit} (ha : Agree n w w') :
    e.valsAt w' = e.valsAt w := List.map_congr_left fun l hl => sems_congr (h.2 l hl) ha

theorem Env.Ok_congr {n : Nat} {e : Env} (h : e.All (Val.Bounded n)) {w w' : Wit} (ha : Agree n w w')
    (ho : e.All (Val.Ok w)) : e.All (Val.Ok w') :=
  ⟨fun v hv => (ho.1 v hv).congr (h.1 v hv) ha, fun l hl v hv => (ho.2 l hl v hv).congr (h.2 l hl v hv) ha⟩

mutual
/-- No assertion and no lookup, so nothing to guard. -/
def pureR : WRegion → Bool
  | .mk _ ns _ => pureNs ns

def pureNs : List WNode → Bool
  | [] => true
  | n :: ns => pureN n && pureNs ns

def pureN : WNode → Bool
  | .gamma _ _ t e => pureR t && pureR e
  | .theta _ _ b => pureR b
  | .const64 _ | .binOp .. | .cmpOp .. | .shiftConst .. => true
  | _ => false
end

/-- `f` applied `n` times. -/
def loop (f : List Val → St → Option (List Val × St)) : Nat → List Val → St → Option (List Val × St)
  | 0, vs, s => some (vs, s)
  | n + 1, vs, s => (f vs s).bind fun r => loop f n r.1 r.2

/-- The masks of the two arms of a conditional whose mask is `g`, all ones for arms without effects. -/
def armMasks (pure : Bool) (m g : SlabLin) (s : St) : SlabLin × SlabLin × St :=
  if pure then (SlabLin.const ones, SlabLin.const ones, s) else
    let a := andF m g s
    (a.1, xorF m a.1, a.2)

mutual
/-- Lower a region on the values `ins`; its effects happen where the mask `m` is all ones. `none` for a port
out of range, a shift of 64 or more, and nodes with RAM, tape or coprocessor effects. -/
def lowerR (T : List (List Word64)) : WRegion → List Val → SlabLin → St → Option (List Val × St)
  | .mk tys nodes outs, ins, m, s =>
    if ins.length = tys.length then
      (lowerNs T nodes ⟨ins.toArray, #[]⟩ m s).bind fun r => (outs.mapM r.1.get).map (·, r.2)
    else none

def lowerNs (T : List (List Word64)) : List WNode → Env → SlabLin → St → Option (Env × St)
  | [], e, _, s => some (e, s)
  | n :: ns, e, m, s => (lowerN T n e m s).bind fun r => lowerNs T ns { e with vals := e.vals.push r.1 } m r.2

def lowerN (T : List (List Word64)) : WNode → Env → SlabLin → St → Option (List Val × St)
  | .const64 c, _, _, s => some ([Val.const c], s)
  | .binOp op a b, e, _, s =>
    (e.get a).bind fun x => (e.get b).map fun y => let r := bin op x y s; ([r.1], r.2)
  | .cmpOp op a b, e, _, s =>
    (e.get a).bind fun x => (e.get b).map fun y => let r := cmp op x y s; ([r.1], r.2)
  | .shiftConst op a k, e, _, s =>
    if k < 64 then (e.get a).map fun x => let r := shift op k x s; ([r.1], r.2) else none
  | .assertNz c, e, m, s => (e.get c).map fun v => ([], assertF m v s)
  | .shoutRead tid live idx, e, m, s =>
    (T[tid]?).bind fun tbl => (e.get live).bind fun l => (e.get idx).map fun x =>
      let r := readF tid tbl m l x s; ([r.1], r.2)
  | .gamma p args t f, e, m, s =>
    (e.get p).bind fun p => (args.mapM e.get).bind fun as =>
      match const? p.form with
      | some c => if c = 0#64 then lowerR T f as m s else lowerR T t as m s
      | none =>
        let g := liveF p s
        let k := armMasks (pureR t && pureR f) m g.1 g.2
        (lowerR T t as k.1 k.2.2).bind fun r => (lowerR T f as k.2.1 r.2).bind fun q =>
          if r.1.length = q.1.length then some (muxAll g.1 r.1 q.1 q.2) else none
  | .theta n args body, e, m, s =>
    (args.mapM e.get).bind fun as => loop (fun vs s => lowerR T body vs m s) n as s
  | _, _, _, _ => none
end

/-- What the evaluator does, as the builder's values see it. -/
abbrev Run (α : Type) := Wit → WExecState → Option (α × WExecState)

/-- The run `ev` is needed only where `m` is all ones; it always succeeds when `pure`. -/
def Needs {α : Type} (T : List (List Word64)) (pure : Bool) (m : SlabLin) (ev : Run α) (w : Wit) : Prop :=
  pure = true ∨ Under m (fun w => ∃ st, st.tables = T ∧ (ev w st).isSome = true) w

theorem Needs.imp {α β : Type} {T : List (List Word64)} {pure pure' : Bool} {m m' : SlabLin} {ev : Run α} {ev' : Run β}
    {w w' : Wit} (h : Needs T pure m ev w) (hp : pure = true → pure' = true) (hm : m'.eval w' = m.eval w)
    (hr : m.eval w = ones → ∀ st, st.tables = T → (ev w st).isSome = true → ∃ st', st'.tables = T ∧ (ev' w' st').isSome = true) :
    Needs T pure' m' ev' w' := by
  rcases h with h | h | ⟨h, st, hs, he⟩
  · exact .inl (hp h)
  · exact .inr (.inl (hm.trans h))
  · exact .inr (.inr ⟨hm.trans h, hr h st hs he⟩)

/-- A witness of `s'` on values `Ok` gives the results `out` of `ev` where `m` is all ones, and every witness
of `s` for which `ev` succeeds there extends. -/
structure Lowers {α : Type} (T : List (List Word64)) (s s' : St) (m : SlabLin) (pure : Bool) (Ok : Wit → Prop)
    (ev : Run α) (out : Wit → α) (Ok' : Wit → Prop) : Prop where
  ext : Ext (decls T) s s' (fun w => Ok w ∧ Needs T pure m ev w) (fun w => Ok w → Ok' w ∧
    (m.eval w = ones → ∀ st, st.tables = T → ∃ st', st'.tables = T ∧ ev w st = some (out w, st')))

def allOk (vs : List Val) (w : Wit) : Prop := ∀ v ∈ vs, v.Ok w
def allBounded (vs : List Val) (n : Nat) : Prop := ∀ v ∈ vs, v.Bounded n

theorem allOk.congr {n : Nat} {vs : List Val} (h : allBounded vs n) {w w' : Wit} (ha : Agree n w w') (ho : allOk vs w) :
    allOk vs w' := fun v hv => (ho v hv).congr (h v hv) ha

/-- A node without effects: `Gives` for each result. -/
theorem Lowers.leaf {T : List (List Word64)} {r : Val × St} {m : SlabLin} {pure : Bool} {Ok Ok1 : Wit → Prop}
    {f : Wit → BitVec 64} {ev : Run (List WVal)} (h : Gives (decls T) s r Ok1 f) (hO : ∀ w, Ok w → Ok1 w)
    (he : ∀ w st, ev w st = some ([.w64 (f w)], st)) :
    Lowers T s r.2 m pure Ok ev (fun w => sems w [r.1]) (allOk [r.1]) ∧ allBounded [r.1] r.2.next :=
  ⟨⟨h.ext.weaken (fun _ _ _ => trivial) fun w _ g o =>
      ⟨List.forall_mem_cons.mpr ⟨(g (hO w o)).1, fun _ h => nomatch h⟩, fun _ st hs => ⟨st, hs, by
        rw [he, ← (g (hO w o)).2]; rfl⟩⟩⟩,
    List.forall_mem_cons.mpr ⟨h.bounded, fun _ h => nomatch h⟩⟩

theorem ones_ne : ones ≠ 0#64 := by decide

theorem loop_lowers {T : List (List Word64)} {m : SlabLin} {pure : Bool}
    {f : List Val → St → Option (List Val × St)} {F : List WVal → WExecState → Option (List WVal × WExecState)}
    (hf : ∀ (vs : List Val) (s : St) (r : List Val × St), f vs s = some r → s.Inv (decls T) → m.Bounded s.next →
      allBounded vs s.next → Lowers T s r.2 m pure (allOk vs) (fun w st => F (sems w vs) st) (fun w => sems w r.1) (allOk r.1) ∧
        allBounded r.1 r.2.next) :
    ∀ (n : Nat) (vs : List Val) (s : St) (r : List Val × St), loop f n vs s = some r → s.Inv (decls T) → m.Bounded s.next →
      allBounded vs s.next → Lowers T s r.2 m pure (allOk vs) (fun w st => iterateW F n (sems w vs) st)
        (fun w => sems w r.1) (allOk r.1) ∧ allBounded r.1 r.2.next
  | 0, vs, s, r, h, hi, _, hb => by
    cases h
    exact ⟨⟨Ext.refl hi fun w _ o => ⟨o, fun _ st hs => ⟨st, hs, rfl⟩⟩⟩, hb⟩
  | n + 1, vs, s, r, h, hi, hm, hb => by
    obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a⟩, a2⟩ := hf vs s r1 h1 hi hm hb
    obtain ⟨⟨b⟩, b2⟩ := loop_lowers hf n r1.1 r1.2 r h2 a.inv (lin_bounded_mono hm a.le) a2
    refine ⟨⟨a.seq b (fun w _ hp => ⟨hp.1, hp.2.imp id rfl ?_⟩) ?_ ?_⟩, b2⟩
    · intro _ st hs hr
      refine ⟨st, hs, ?_⟩
      simp only [iterateW] at hr ⊢
      cases hF : F (sems w vs) st with
      | none => rw [hF] at hr; cases hr
      | some _ => rfl
    · intro w w1 ha hp _ hq
      have ok1 := hp.1.congr hb ha
      refine ⟨(hq ok1).1, hp.2.imp id (lin_congr hm ha) ?_⟩
      intro e st hs hr
      obtain ⟨st1, hs1, hF⟩ := (hq ok1).2 ((lin_congr hm ha).trans e) st hs
      rw [sems_congr hb ha] at hF
      simp only [iterateW, hF] at hr
      exact ⟨st1, hs1, hr⟩
    · intro w _ p q o
      obtain ⟨o1, p⟩ := p o
      obtain ⟨o2, q⟩ := q o1
      refine ⟨o2, fun e st hs => ?_⟩
      obtain ⟨st1, hs1, e1⟩ := p e st hs
      obtain ⟨st2, hs2, e2⟩ := q e st1 hs1
      exact ⟨st2, hs2, by simp only [iterateW, e1]; exact e2⟩

theorem sems_length (w : Wit) (vs : List Val) : (sems w vs).length = vs.length := List.length_map _

/-- What `armMasks` gives: all ones for pure arms, else `m ∧ g` and `m` without it. -/
theorem armMasks_ext (hD : Pub D) (hi : s.Inv D) (pure : Bool) {m g : SlabLin} (hm : m.Bounded s.next)
    (hg : g.Bounded s.next) :
    Ext D s (armMasks pure m g s).2.2 (fun _ => True) (fun w =>
        if pure then (armMasks pure m g s).1.eval w = ones ∧ (armMasks pure m g s).2.1.eval w = ones else
          (armMasks pure m g s).1.eval w = m.eval w &&& g.eval w ∧
            (armMasks pure m g s).2.1.eval w = m.eval w ^^^ (m.eval w &&& g.eval w)) ∧
      (armMasks pure m g s).1.Bounded (armMasks pure m g s).2.2.next ∧
      (armMasks pure m g s).2.1.Bounded (armMasks pure m g s).2.2.next := by
  unfold armMasks
  cases pure
  · obtain ⟨h1, h2⟩ := andF_yields hD hi hm hg
    exact ⟨h1.weaken (fun _ _ h => h) fun w _ e => ⟨e, (xorF_eval _ _ _).trans (by rw [e])⟩, h2,
      bounded_xorF (lin_bounded_mono hm h1.le) h2⟩
  · exact ⟨Ext.refl hi fun w _ => ⟨rfl, rfl⟩, bounded_const _ _, bounded_const _ _⟩

theorem maskT (b : Bool) : ones &&& maskOf b = maskOf b := BitVec.allOnes_and
theorem maskE (b : Bool) : ones ^^^ (ones &&& maskOf b) = maskOf !b := by cases b <;> decide

theorem sems_eq (w : Wit) (vs : List Val) : sems w vs = (vs.map (Val.sem w)).map .w64 := by
  simp [sems]

mutual
theorem lowerR_lowers {T : List (List Word64)} : ∀ (r : WRegion) (ins : List Val) (m : SlabLin) (s : St)
    (o : List Val × St), lowerR T r ins m s = some o → s.Inv (decls T) → m.Bounded s.next → allBounded ins s.next →
    Lowers T s o.2 m (pureR r) (allOk ins) (fun w st => r.eval (sems w ins) st true) (fun w => sems w o.1) (allOk o.1) ∧
      allBounded o.1 o.2.next
  | .mk tys nodes outs, ins, m, s, o, h, hi, hm, hb => by
    unfold lowerR at h
    split at h
    · rename_i hl
      obtain ⟨⟨e', s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨vs, hvs, rfl⟩ := Option.map_eq_some_iff.mp h2
      have hvs : outs.mapM e'.get = some vs := hvs
      obtain ⟨⟨a⟩, a2, a3⟩ := lowerNs_lowers nodes ⟨ins.toArray, #[]⟩ m s (e', s') h1 hi hm ⟨hb, fun _ h => nomatch h⟩
      obtain ⟨g1, g2⟩ := Env.getAll hvs
      have hrun : ∀ w st, (WRegion.mk tys nodes outs).eval (sems w ins) st true =
          (evalWNodes nodes (sems w ins) [] st true).bind fun q => (outs.mapM (getWVal (sems w ins) q.1)).map (·, q.2) := by
        intro w st
        unfold WRegion.eval
        rw [ite_eq_left (by rw [sems_length]; exact hl)]
        cases evalWNodes nodes (sems w ins) [] st true with
        | none => rfl
        | some q => cases hq : outs.mapM (getWVal (sems w ins) q.1) <;> simp [hq]
      refine ⟨⟨a.weaken (fun w _ hp => ⟨⟨hp.1, fun _ h => nomatch h⟩, hp.2.imp id rfl ?_⟩) fun w _ hq o => ?_⟩, g2 _ a2⟩
      · intro _ st hs hr
        refine ⟨st, hs, ?_⟩
        rw [hrun] at hr
        show (evalWNodes nodes (sems w ins) [] st true).isSome = true
        cases hF : evalWNodes nodes (sems w ins) [] st true with
        | none => rw [hF] at hr; cases hr
        | some _ => rfl
      · obtain ⟨q1, q2⟩ := hq ⟨o, fun _ h => nomatch h⟩
        refine ⟨g2 _ q1, fun e st hs => ?_⟩
        obtain ⟨st', hs', q3⟩ := q2 e st hs
        refine ⟨st', hs', ?_⟩
        dsimp only at q3 ⊢
        rw [hrun]
        have q3 : evalWNodes nodes (sems w ins) [] st true = some (e'.valsAt w, st') := q3
        have g : outs.mapM (getWVal (sems w ins) (e'.valsAt w)) = some (sems w vs) := by
          have := g1 w
          rwa [show e'.insAt w = sems w ins from by rw [Env.insAt, a3]] at this
        rw [q3, Option.bind_some, g]; rfl
    · cases h

theorem lowerNs_lowers {T : List (List Word64)} : ∀ (ns : List WNode) (e : Env) (m : SlabLin) (s : St)
    (o : Env × St), lowerNs T ns e m s = some o → s.Inv (decls T) → m.Bounded s.next → e.All (Val.Bounded s.next) →
    Lowers T s o.2 m (pureNs ns) (fun w => e.All (Val.Ok w)) (fun w st => evalWNodes ns (e.insAt w) (e.valsAt w) st true)
        (fun w => o.1.valsAt w) (fun w => o.1.All (Val.Ok w)) ∧
      o.1.All (Val.Bounded o.2.next) ∧ o.1.ins = e.ins
  | [], e, m, s, o, h, hi, _, hb => by
    cases h
    exact ⟨⟨Ext.refl hi fun w _ o => ⟨o, fun _ st hs => ⟨st, hs, rfl⟩⟩⟩, hb, rfl⟩
  | n :: ns, e, m, s, o, h, hi, hm, hb => by
    unfold lowerNs at h
    obtain ⟨r, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨a⟩, a2⟩ := lowerN_lowers n e m s r h1 hi hm hb
    have hpush : ∀ {P : Val → Prop}, e.All P → (∀ v ∈ r.1, P v) → ({ e with vals := e.vals.push r.1 } : Env).All P :=
      fun h1 h2 => ⟨h1.1, fun l hl => by
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hl
        rcases hl with hl | rfl
        · exact h1.2 l hl
        · exact h2⟩
    have hval : ∀ w, ({ e with vals := e.vals.push r.1 } : Env).valsAt w = e.valsAt w ++ [sems w r.1] := fun w => by
      simp [Env.valsAt]
    obtain ⟨⟨b⟩, b2, b3⟩ := lowerNs_lowers ns { e with vals := e.vals.push r.1 } m r.2 o h2 a.inv
      (lin_bounded_mono hm a.le) (hpush (hb.mono fun v h => h.mono a.le) a2)
    refine ⟨⟨a.seq b (fun w _ hp => ⟨hp.1, ?_⟩) ?_ ?_⟩, b2, b3⟩
    · refine hp.2.imp (fun h => (Bool.and_eq_true_iff.mp h).1) rfl fun _ st hs hr => ⟨st, hs, ?_⟩
      simp only [evalWNodes] at hr ⊢
      cases hF : evalWNode n (e.insAt w) (e.valsAt w) st true with
      | none => rw [hF] at hr; cases hr
      | some _ => rfl
    · intro w w1 ha hp _ hq
      have ok1 := Env.Ok_congr hb ha hp.1
      obtain ⟨q1, q2⟩ := hq ok1
      refine ⟨hpush ok1 q1, ?_⟩
      refine hp.2.imp (fun h => (Bool.and_eq_true_iff.mp h).2) (lin_congr hm ha) fun k st hs hr => ?_
      obtain ⟨st1, hs1, hF⟩ := q2 ((lin_congr hm ha).trans k) st hs
      rw [Env.insAt_congr hb ha, Env.valsAt_congr hb ha] at hF
      simp only [evalWNodes, hF] at hr
      refine ⟨st1, hs1, ?_⟩
      rw [hval, Env.valsAt_congr hb ha]
      exact (Env.insAt_congr hb ha).symm ▸ hr
    · intro w _ p q o
      obtain ⟨o1, p⟩ := p o
      obtain ⟨o2, q⟩ := q (hpush o o1)
      refine ⟨o2, fun k st hs => ?_⟩
      obtain ⟨st1, hs1, e1⟩ := p k st hs
      obtain ⟨st2, hs2, e2⟩ := q k st1 hs1
      rw [hval] at e2
      exact ⟨st2, hs2, by simp only [evalWNodes, e1]; exact e2⟩

theorem lowerN_lowers {T : List (List Word64)} : ∀ (n : WNode) (e : Env) (m : SlabLin) (s : St)
    (o : List Val × St), lowerN T n e m s = some o → s.Inv (decls T) → m.Bounded s.next → e.All (Val.Bounded s.next) →
    Lowers T s o.2 m (pureN n) (fun w => e.All (Val.Ok w)) (fun w st => evalWNode n (e.insAt w) (e.valsAt w) st true)
        (fun w => sems w o.1) (allOk o.1) ∧ allBounded o.1 o.2.next
  | .const64 c, e, m, s, o, h, hi, _, _ => by
    cases h
    exact Lowers.leaf (Gives.const hi (Ok := fun _ => True) (f := fun _ => c) fun _ _ => rfl) (fun _ _ => trivial) fun w st => by
      simp only [evalWNode]
  | .binOp op a b, e, m, s, o, h, hi, _, hb => by
    simp only [lowerN, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact Lowers.leaf (bin_gives (decls_pub T) hi op (Env.get_mem hx hb) (Env.get_mem hy hb))
      (fun w o => ⟨Env.get_mem hx o, Env.get_mem hy o⟩) fun w st => by
        simp only [evalWNode, Env.get_eval hx, Env.get_eval hy, WVal.asWord64]
  | .cmpOp op a b, e, m, s, o, h, hi, _, hb => by
    simp only [lowerN, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    exact Lowers.leaf (cmp_gives (decls_pub T) hi op (Env.get_mem hx hb) (Env.get_mem hy hb))
      (fun w o => ⟨Env.get_mem hx o, Env.get_mem hy o⟩) fun w st => by
        simp only [evalWNode, Env.get_eval hx, Env.get_eval hy, WVal.asWord64]; rfl
  | .shiftConst op a k, e, m, s, o, h, hi, _, hb => by
    simp only [lowerN, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨hk, x, hx, rfl⟩ := h
    exact Lowers.leaf (shift_gives (decls_pub T) hi op hk (Env.get_mem hx hb)) (fun w o => Env.get_mem hx o) fun w st => by
      simp only [evalWNode, Env.get_eval hx, WVal.asWord64, hk, ↓reduceIte]
  | .assertNz c, e, m, s, o, h, hi, hm, hb => by
    simp only [lowerN, Option.map_eq_some_iff] at h
    obtain ⟨v, hv, rfl⟩ := h
    have hrun : ∀ w st, evalWNode (.assertNz c) (e.insAt w) (e.valsAt w) st true =
        if v.sem w = 0#64 then none else some ([], st) := fun w st => by
      simp only [evalWNode, Env.get_eval hv, WVal.asWord64, Bool.true_and, beq_iff_eq]
    refine ⟨⟨(assertF_ext (decls_pub T) hi hm (Env.get_mem hv hb)).weaken (fun w _ hp => ⟨Env.get_mem hv hp.1, ?_⟩)
      fun w _ hq o => ⟨(fun _ h => nomatch h), fun k st hs => ⟨st, hs, ?_⟩⟩⟩, fun _ h => nomatch h⟩
    · rcases hp.2 with h | h | ⟨k, st, _, hr⟩
      · cases h
      · exact .inl h
      · refine .inr ⟨k, fun h0 => ?_⟩
        dsimp only at hr
        rw [hrun, ite_eq_left h0] at hr
        cases hr
    · dsimp only
      rw [hrun, ite_eq_right (hq (Env.get_mem hv o) k)]; rfl
  | .shoutRead tid live idx, e, m, s, o, h, hi, hm, hb => by
    simp only [lowerN, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨tbl, ht, l, hl, x, hx, rfl⟩ := h
    have hrun : ∀ w st, st.tables = T → ∃ st', st'.tables = T ∧
        evalWNode (.shoutRead tid live idx) (e.insAt w) (e.valsAt w) st true =
          (entry tbl (l.sem w) (x.sem w)).map fun v => ([.w64 v], st') := fun w st hs => by
      subst hs
      simp only [evalWNode, Env.get_eval hl, Env.get_eval hx, WVal.asWord64, WVal.asBool, Bool.true_and, ht, entry]
      by_cases h0 : l.sem w = 0#64
      · exact ⟨{ st with shoutTrace := st.shoutTrace ++ [⟨tid, false, x.sem w, 0#64⟩] }, rfl, by simp [h0]⟩
      · refine ⟨{ st with shoutTrace := st.shoutTrace ++ [⟨tid, true, x.sem w, (tbl[(x.sem w).toNat]?).getD 0#64⟩] }, rfl, ?_⟩
        cases hv : tbl[(x.sem w).toNat]? <;> simp [h0]
    obtain ⟨a, a2⟩ := readF_ext hi ht hm (Env.get_mem hl hb) (Env.get_mem hx hb)
    refine ⟨⟨a.weaken (fun w _ hp => ⟨⟨Env.get_mem hl hp.1, Env.get_mem hx hp.1⟩, ?_⟩) fun w _ hq o => ?_⟩,
      List.forall_mem_cons.mpr ⟨a2, fun _ h => nomatch h⟩⟩
    · rcases hp.2 with h | h | ⟨k, st, hs, hr⟩
      · cases h
      · exact .inl h
      · obtain ⟨st', _, he⟩ := hrun w st hs
        dsimp only at hr
        rw [he, Option.isSome_map] at hr
        exact .inr ⟨k, hr⟩
    · obtain ⟨q1, q2⟩ := hq ⟨Env.get_mem hl o, Env.get_mem hx o⟩
      refine ⟨List.forall_mem_cons.mpr ⟨q1, fun _ h => nomatch h⟩, fun k st hs => ?_⟩
      obtain ⟨st', hs', he⟩ := hrun w st hs
      exact ⟨st', hs', by dsimp only; rw [he, q2 k]; rfl⟩
  | .gamma p args t f, e, m, s, o, h, hi, hm, hb => by
    simp only [lowerN, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, as, ha, h⟩ := h
    obtain ⟨g1, g2⟩ := Env.getAll ha
    have hD := decls_pub T
    have hrun : ∀ w st, evalWNode (.gamma p args t f) (e.insAt w) (e.valsAt w) st true =
        if x.sem w != 0#64 then t.eval (sems w as) st true else f.eval (sems w as) st true := fun w st => by
      simp only [evalWNode, Env.get_eval hx, g1 w, WVal.asWord64]; rfl
    split at h
    · rename_i c hc
      have hc : ∀ w, x.sem w = c := const?_eval hc
      split at h
      · rename_i h0
        obtain ⟨⟨a⟩, a2⟩ := lowerR_lowers f as m s o h hi hm (g2 _ hb)
        have hrun : ∀ w st, evalWNode (.gamma p args t f) (e.insAt w) (e.valsAt w) st true = f.eval (sems w as) st true :=
          fun w st => by rw [hrun, hc, h0]; rfl
        refine ⟨⟨a.weaken (fun w _ hp => ⟨g2 _ hp.1, ?_⟩) fun w _ hq o => ?_⟩, a2⟩
        · exact hp.2.imp (fun h => (Bool.and_eq_true_iff.mp (by simpa only [pureN] using h)).2) rfl
            fun _ st hs hr => ⟨st, hs, by rw [hrun] at hr; exact hr⟩
        · obtain ⟨q1, q2⟩ := hq (g2 _ o)
          refine ⟨q1, fun k st hs => ?_⟩
          obtain ⟨st', hs', q3⟩ := q2 k st hs
          exact ⟨st', hs', (hrun w st).trans q3⟩
      · rename_i h0
        obtain ⟨⟨a⟩, a2⟩ := lowerR_lowers t as m s o h hi hm (g2 _ hb)
        have hrun : ∀ w st, evalWNode (.gamma p args t f) (e.insAt w) (e.valsAt w) st true = t.eval (sems w as) st true :=
          fun w st => by rw [hrun, hc, bne_iff_ne.mpr h0]; rfl
        refine ⟨⟨a.weaken (fun w _ hp => ⟨g2 _ hp.1, ?_⟩) fun w _ hq o => ?_⟩, a2⟩
        · exact hp.2.imp (fun h => (Bool.and_eq_true_iff.mp (by simpa only [pureN] using h)).1) rfl
            fun _ st hs hr => ⟨st, hs, by rw [hrun] at hr; exact hr⟩
        · obtain ⟨q1, q2⟩ := hq (g2 _ o)
          refine ⟨q1, fun k st hs => ?_⟩
          obtain ⟨st', hs', q3⟩ := q2 k st hs
          exact ⟨st', hs', (hrun w st).trans q3⟩
    · simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
      obtain ⟨r, hr, q, hq, hl, rfl⟩ := h
      have bx : x.Bounded s.next := Env.get_mem hx hb
      have ba : allBounded as s.next := g2 _ hb
      obtain ⟨l1, l2⟩ := liveF_ext hD hi bx
      obtain ⟨k1, k2, k3⟩ := armMasks_ext hD l1.inv (pureR t && pureR f) (lin_bounded_mono hm l1.le) l2
      generalize liveF x s = g at l1 l2 k1 k2 k3 hr hq ⊢
      generalize armMasks (pureR t && pureR f) m g.1 g.2 = k at k1 k2 k3 hr hq ⊢
      have l12 := l1.andThen k1 (Q := fun w => (x.Ok w → g.1.eval w = maskOf (x.sem w != 0#64)) ∧
        if pureR t && pureR f then k.1.eval w = ones ∧ k.2.1.eval w = ones else
          k.1.eval w = m.eval w &&& g.1.eval w ∧ k.2.1.eval w = m.eval w ^^^ (m.eval w &&& g.1.eval w)) fun w a b => ⟨a, b⟩
      have ba2 : allBounded as k.2.2.next := fun v hv => (ba v hv).mono l12.le
      obtain ⟨⟨a⟩, a2⟩ := lowerR_lowers t as k.1 k.2.2 r hr l12.inv k2 ba2
      obtain ⟨⟨c⟩, c2⟩ := lowerR_lowers f as k.2.1 r.2 q hq a.inv (lin_bounded_mono k3 a.le) fun v hv => (ba2 v hv).mono a.le
      have hle : g.2.next ≤ q.2.next := Nat.le_trans (Nat.le_trans k1.le a.le) c.le
      obtain ⟨d, d2⟩ := muxAll_ext hD (fun w => x.sem w != 0#64) c.inv (g := g.1) (lin_bounded_mono l2 hle) r.1 q.1 hl
        (fun v hv => (a2 v hv).mono c.le) c2
      -- the masks where `m` is 0 or the conditional runs
      have hT : ∀ w, (pureR t && pureR f) = false → x.Ok w → m.eval w = 0#64 ∨ m.eval w = ones →
          (g.1.eval w = maskOf (x.sem w != 0#64)) →
          (k.1.eval w = m.eval w &&& g.1.eval w ∧ k.2.1.eval w = m.eval w ^^^ (m.eval w &&& g.1.eval w)) →
          (k.1.eval w = 0#64 ∨ (k.1.eval w = ones ∧ m.eval w = ones ∧ (x.sem w != 0#64) = true)) ∧
          (k.2.1.eval w = 0#64 ∨ (k.2.1.eval w = ones ∧ m.eval w = ones ∧ (x.sem w != 0#64) = false)) := by
        intro w _ _ h01 hg hk
        rw [hk.1, hk.2, hg]
        rcases h01 with h | h
        · rw [h]; exact ⟨.inl BitVec.zero_and, .inl (by rw [BitVec.zero_and, BitVec.xor_zero])⟩
        · rw [h, maskE, maskT]
          cases x.sem w != 0#64 <;> decide
      have hN : ∀ w w1, Agree s.next w w1 → e.All (Val.Ok w) →
          Needs T (pureN (.gamma p args t f)) m (fun w st => evalWNode (.gamma p args t f) (e.insAt w) (e.valsAt w) st true) w →
          ((x.Ok w1 → g.1.eval w1 = maskOf (x.sem w1 != 0#64)) ∧
            if pureR t && pureR f then k.1.eval w1 = ones ∧ k.2.1.eval w1 = ones else
              k.1.eval w1 = m.eval w1 &&& g.1.eval w1 ∧ k.2.1.eval w1 = m.eval w1 ^^^ (m.eval w1 &&& g.1.eval w1)) →
          Needs T (pureR t) k.1 (fun w st => t.eval (sems w as) st true) w1 ∧
            Needs T (pureR f) k.2.1 (fun w st => f.eval (sems w as) st true) w1 := by
        intro w w1 hag ho hn ⟨h1, h2⟩
        have ox := (Env.get_mem hx ho).congr bx hag
        by_cases hpure : (pureR t && pureR f) = true
        · have := Bool.and_eq_true_iff.mp hpure
          exact ⟨.inl this.1, .inl this.2⟩
        · have hpf : (pureR t && pureR f) = false := by simpa using hpure
          rw [hpf] at h2
          rcases hn with hn | u
          · simp only [pureN] at hn; exact absurd hn hpure
          · have h01 : m.eval w1 = 0#64 ∨ m.eval w1 = ones := by
              rw [lin_congr hm hag]; exact u.imp id And.left
            obtain ⟨t1, t2⟩ := hT w1 hpf ox h01 (h1 ox) h2
            have hr : ∀ (b : Bool), m.eval w1 = ones → (x.sem w1 != 0#64) = b → ∃ st, st.tables = T ∧
                (if b then t.eval (sems w1 as) st true else f.eval (sems w1 as) st true).isSome = true := by
              intro b hm1 hb1
              rcases u with u | ⟨_, st, hs, hr⟩
              · rw [← lin_congr hm hag, hm1] at u; exact absurd u ones_ne
              · refine ⟨st, hs, ?_⟩
                dsimp only at hr
                rw [hrun, ← Val.sem_congr bx hag, hb1, ← sems_congr ba hag] at hr
                exact hr
            exact ⟨.inr (t1.imp id fun ⟨y1, y2, y3⟩ => ⟨y1, hr true y2 y3⟩),
              .inr (t2.imp id fun ⟨y1, y2, y3⟩ => ⟨y1, hr false y2 y3⟩)⟩
      have s1 := l12.seq a (P := fun w => e.All (Val.Ok w) ∧
          Needs T (pureN (.gamma p args t f)) m (fun w st => evalWNode (.gamma p args t f) (e.insAt w) (e.valsAt w) st true) w)
        (fun _ _ _ => trivial)
        (fun w w1 hag hp _ hq => ⟨allOk.congr ba hag (g2 _ hp.1), (hN w w1 hag hp.1 hp.2 hq).1⟩) (fun w _ p q => And.intro p q)
      have s2 := s1.seq c (P := fun w => e.All (Val.Ok w) ∧
          Needs T (pureN (.gamma p args t f)) m (fun w st => evalWNode (.gamma p args t f) (e.insAt w) (e.valsAt w) st true) w)
        (fun _ _ h => h)
        (fun w w1 hag hp _ hq => ⟨allOk.congr ba hag (g2 _ hp.1), (hN w w1 hag hp.1 hp.2 hq.1).2⟩) (fun w _ p q => And.intro p q)
      refine ⟨⟨s2.seq d (fun _ _ h => h) (fun _ _ _ _ _ _ => trivial) fun w _ hq hd o => ?_⟩, d2⟩
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hq
      have ox := Env.get_mem hx o
      have oa : allOk as w := g2 _ o
      obtain ⟨r1, r2⟩ := h3 oa
      obtain ⟨q1, q2⟩ := h4 oa
      obtain ⟨d1, d3⟩ := hd (h1 ox) r1 q1
      refine ⟨d1, fun hm1 st hs => ?_⟩
      have key : k.1.eval w = ones ∧ (x.sem w != 0#64) = true ∨ k.2.1.eval w = ones ∧ (x.sem w != 0#64) = false := by
        by_cases hpure : (pureR t && pureR f) = true
        · rw [hpure] at h2
          cases hb1 : x.sem w != 0#64
          · exact .inr ⟨h2.2, rfl⟩
          · exact .inl ⟨h2.1, rfl⟩
        · have hpf : (pureR t && pureR f) = false := by simpa using hpure
          rw [hpf] at h2
          have h2 : k.1.eval w = m.eval w &&& g.1.eval w ∧ k.2.1.eval w = m.eval w ^^^ (m.eval w &&& g.1.eval w) := h2
          rw [h2.1, h2.2, h1 ox, hm1, maskE, maskT]
          cases x.sem w != 0#64 <;> decide
      rcases key with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · obtain ⟨st', hs', r3⟩ := r2 e1 st hs
        refine ⟨st', hs', ?_⟩
        rw [hrun, e2, sems_eq w (muxAll _ _ _ _).1, d3, e2]
        exact r3.trans (by rw [sems_eq]; rfl)
      · obtain ⟨st', hs', r3⟩ := q2 e1 st hs
        refine ⟨st', hs', ?_⟩
        rw [hrun, e2, sems_eq w (muxAll _ _ _ _).1, d3, e2]
        exact r3.trans (by rw [sems_eq]; rfl)
  | .theta n args body, e, m, s, o, h, hi, hm, hb => by
    simp only [lowerN, Option.bind_eq_some_iff] at h
    obtain ⟨as, ha, h⟩ := h
    obtain ⟨g1, g2⟩ := Env.getAll ha
    obtain ⟨⟨a⟩, a2⟩ := loop_lowers (T := T) (m := m) (pure := pureR body)
      (F := fun xs st => body.eval xs st true) (fun vs s r h hi hm hb => lowerR_lowers body vs m s r h hi hm hb)
      n as s o h hi hm (g2 _ hb)
    have hrun : ∀ w st, evalWNode (.theta n args body) (e.insAt w) (e.valsAt w) st true =
        iterateW (fun xs st => body.eval xs st true) n (sems w as) st := fun w st => by
      simp only [evalWNode, g1 w]
    refine ⟨⟨a.weaken (fun w _ hp => ⟨g2 _ hp.1, ?_⟩) fun w _ hq o => ?_⟩, a2⟩
    · exact hp.2.imp id rfl fun _ st hs hr => ⟨st, hs, by rw [hrun] at hr; exact hr⟩
    · obtain ⟨q1, q2⟩ := hq (g2 _ o)
      refine ⟨q1, fun k st hs => ?_⟩
      obtain ⟨st', hs', q3⟩ := q2 k st hs
      exact ⟨st', hs', (hrun w st).trans q3⟩
  | .angelicWitness .., _, _, _, _, h, _, _, _ => by simp [lowerN] at h
  | .ramLoad .., _, _, _, _, h, _, _, _ => by simp [lowerN] at h
  | .ramStore .., _, _, _, _, h, _, _, _ => by simp [lowerN] at h
  | .coprocCall .., _, _, _, _, h, _, _, _ => by simp [lowerN] at h
end

/-! ## The circuit -/

def commitAll : List Val → St → List Nat × St
  | [], s => ([], s)
  | v :: vs, s =>
    let a := commit v.form s
    let b := commitAll vs a.2
    (a.1 :: b.1, b.2)

theorem commitAll_ext (hD : Pub D) : ∀ (vs : List Val) {s : St}, s.Inv D → allBounded vs s.next →
    Ext D s (commitAll vs s).2 (fun _ => True) (fun w => (commitAll vs s).1.map w = vs.map (Val.sem w)) ∧
      ∀ i ∈ (commitAll vs s).1, i < (commitAll vs s).2.next
  | [], _, hi, _ => ⟨Ext.refl hi fun _ _ => rfl, fun _ h => nomatch h⟩
  | v :: vs, s, hi, hb => by
    obtain ⟨h1, h2⟩ := commit_ext hD hi (hb v List.mem_cons_self).1
    obtain ⟨h3, h4⟩ := commitAll_ext hD vs h1.inv fun u hu => (hb u (List.mem_cons_of_mem _ hu)).mono h1.le
    exact ⟨h1.andThen h3 fun w a b => by simp only [commitAll, List.map_cons, a, b]; rfl,
      List.forall_mem_cons.mpr ⟨Nat.lt_of_lt_of_le h2 h3.le, h4⟩⟩

/-- Words `0 ..< n` hold the inputs. -/
def inputs (n : Nat) : List Val := (List.range n).map fun i => Val.of (SlabLin.word i)

theorem inputs_sems (n : Nat) (w : Wit) : sems w (inputs n) = ((List.range n).map w).map .w64 := by
  simp only [sems, inputs, List.map_map]
  exact List.map_congr_left fun i _ => congrArg WVal.w64 (eval_word w i)

/-- The initial state and input words used by both ordinary and loop compilation. -/
theorem inputs_inv (T : List (List Word64)) (n : Nat) : (({ next := n } : St)).Inv (decls T) := {
    rows := fun _ h => nomatch h
    muls := fun _ h => nomatch h
    reads := fun _ h => nomatch h
    carries := fun _ _ _ _ h => by simp at h
    ands := fun _ _ _ h => by simp at h
    divs := fun _ _ _ h => by simp at h
    words := fun _ _ h => by simp at h }

theorem inputs_bounded (n : Nat) : allBounded (inputs n) n := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact ⟨bounded_word (List.mem_range.mp hi), fun _ h => nomatch h⟩

theorem inputs_ok (n : Nat) (w : Wit) : allOk (inputs n) w := fun v hv => by
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact fun _ h => nomatch h

/-- A successful execution at the outer (unconditionally active) mask
supplies the precondition for extending its witness. -/
theorem needs_of_run {α : Type} {T : List (List Word64)} {ev : Run α} {w : Wit}
    {st : WExecState} (hs : st.tables = T) (h : (ev w st).isSome = true) (pure : Bool) :
    Needs T pure (SlabLin.const ones) ev w :=
  .inr (.inr ⟨rfl, st, hs, h⟩)

/-- Bounds for every intermediate port of a region lowered from the input words. -/
theorem lowerNs_bounds {T : List (List Word64)} {ns : List WNode} {n : Nat} {e : Env} {s : St}
    (h : lowerNs T ns ⟨(inputs n).toArray, #[]⟩ (SlabLin.const ones) { next := n } = some (e, s)) :
    e.All (Val.Bounded s.next) :=
  (lowerNs_lowers ns _ _ _ _ h (inputs_inv T n) (bounded_const _ _)
    ⟨inputs_bounded n, fun _ h => nomatch h⟩).2.1

theorem lowerNs_port_bounded {T : List (List Word64)} {ns : List WNode} {n : Nat} {e : Env} {s : St}
    (h : lowerNs T ns ⟨(inputs n).toArray, #[]⟩ (SlabLin.const ones) { next := n } = some (e, s))
    {p : WPort} {v : Val} (hp : e.get p = some v) : v.Bounded s.next :=
  Env.get_mem hp (lowerNs_bounds h)

def St.circuit (T : List (List Word64)) (s : St) (pub : List Nat) : SlabCircuit where
  numWords := s.next
  pubIoWords := pub
  andRows := s.rows.reverse
  mulRows := s.muls.reverse
  shoutTables := if s.reads.isEmpty then [] else decls T
  shoutReads := s.reads.reverse

/-- The circuit of `r` over the tables `T`: its public words are the inputs at `pubIn`, then the outputs. -/
def compile (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) : Option SlabCircuit :=
  let n := r.inputs.length
  if pubIn.all (· < n) then
    (lowerR T r (inputs n) (SlabLin.const ones) { next := n }).map fun o =>
      let c := commitAll o.1 o.2
      c.2.circuit T (pubIn ++ c.1)
  else none

/-- `r` on `ins` succeeds, and `pub` is the inputs at `pubIn` followed by its outputs. -/
def Statement (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) (ins pub : List Word64) : Prop :=
  ins.length = r.inputs.length ∧ ∃ outs st, r.eval (ins.map .w64) (WExecState.empty T) true = some (outs.map .w64, st) ∧
    pub = pubIn.map (fun i => ins.getD i 0#64) ++ outs

theorem circuit_sat {T : List (List Word64)} {s : St} {pub : List Nat} (v : List Word64) (w : Wit) :
    (s.circuit T pub).Sat v w ↔ v = pub.map w ∧ s.Sat (decls T) w := by
  rw [sat_iff_pubIo]
  simp only [St.circuit, SlabCircuit.allAndRows, SlabCircuit.allShoutReads, List.flatMap_nil, List.nil_append, List.mem_reverse]
  refine and_congr_right fun _ => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun r hr => ?_⟩, fun h => ⟨h.rows, h.muls, fun r hr => ?_⟩⟩
  · have := h3 r hr
    rwa [ite_eq_right (by intro h; rw [List.isEmpty_iff.mp h] at hr; cases hr)] at this
  · rw [ite_eq_right (by intro h; rw [List.isEmpty_iff.mp h] at hr; cases hr)]
    exact h.reads r hr

theorem compile_spec {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compile T pubIn r = some c) :
    (∀ pub w, c.Sat pub w → Statement T pubIn r ((List.range r.inputs.length).map w) pub) ∧
      (∀ ins pub, Statement T pubIn r ins pub → ∃ w, (List.range r.inputs.length).map w = ins ∧ c.Sat pub w) ∧
      c.WF := by
  unfold compile at h
  simp only [Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
  obtain ⟨hp, o, ho, rfl⟩ := h
  generalize hn : r.inputs.length = n at *
  have hp : ∀ i ∈ pubIn, i < n := fun i hi => by simpa using List.all_eq_true.mp hp i hi
  have hinv := inputs_inv T n
  have hb := inputs_bounded n
  have hok := inputs_ok n
  obtain ⟨⟨a⟩, a2⟩ := lowerR_lowers r (inputs n) (SlabLin.const ones) { next := n } o ho hinv (bounded_const _ _) hb
  obtain ⟨b, b2⟩ := commitAll_ext (decls_pub T) o.1 a.inv a2
  generalize commitAll o.1 o.2 = q at b b2 ⊢
  have hget : ∀ (w : Wit) i, i ∈ pubIn → ((List.range n).map w).getD i 0#64 = w i := fun w i hi => by
    simp [List.getD_eq_getElem?_getD, hp i hi]
  refine ⟨fun pub w hs => ?_, fun ins pub hs => ?_, ?_⟩
  · obtain ⟨rfl, hq⟩ := (circuit_sat pub w).mp hs
    obtain ⟨_, k⟩ := a.sound w (b.back hq) (hok w)
    obtain ⟨st, _, k⟩ := k rfl (WExecState.empty T) rfl
    refine ⟨by simp [hn], q.1.map w, st, ?_, ?_⟩
    · rw [← inputs_sems, k, b.sound w hq, sems_eq]
    · rw [List.map_append]
      exact congrArg (· ++ _) (List.map_congr_left fun i hi => (hget w i hi).symm)
  · obtain ⟨hl, outs, st, he, rfl⟩ := hs
    rw [hn] at hl
    let w0 : Wit := fun i => ins.getD i 0#64
    have hw0 : (List.range n).map w0 = ins := by
      apply List.ext_getElem (by simp [hl])
      intro i h1 h2
      simp [w0, h2]
    obtain ⟨w1, h1, k1⟩ := a.complete w0 ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), fun _ h => nomatch h⟩
      ⟨hok w0, needs_of_run (st := WExecState.empty T) rfl (by
        change (r.eval (sems w0 (inputs n)) (WExecState.empty T) true).isSome = true
        rw [inputs_sems, hw0, he]
        rfl) _⟩
    obtain ⟨w2, h2, k2⟩ := b.complete w1 k1 trivial
    have h12 : Agree n w0 w2 := h1.trans a.le h2
    have hw2 : (List.range n).map w2 = ins := by
      rw [← hw0]; exact List.map_congr_left fun i hi => h12 i (List.mem_range.mp hi)
    refine ⟨w2, hw2, (circuit_sat _ w2).mpr ⟨?_, k2⟩⟩
    obtain ⟨_, k⟩ := a.sound w2 (b.back k2) (hok w2)
    obtain ⟨st', _, k⟩ := k rfl (WExecState.empty T) rfl
    rw [inputs_sems, hw2, he, sems_eq] at k
    have : outs = q.1.map w2 := by
      rw [b.sound w2 k2]
      have := congrArg Prod.fst (Option.some.inj k)
      have hw := congrArg (List.map WVal.asWord64) this
      simpa [List.map_map, Function.comp_def, WVal.asWord64] using hw
    rw [List.map_append, this]
    exact congrArg (· ++ _) (List.map_congr_left fun i hi => (h12 i (hp i hi)).symm)
  · refine ⟨fun i hi => ?_, fun r hr => ?_, fun r hr => ?_, fun t ht => ?_, fun r hr => ?_⟩
    · rcases List.mem_append.mp hi with hi | hi
      · exact Nat.lt_of_lt_of_le (hp i hi) (Nat.le_trans a.le b.le)
      · exact b2 i hi
    · exact b.inv.rows r (by simpa [SlabCircuit.allAndRows, St.circuit] using hr)
    · exact b.inv.muls r (by simpa [St.circuit] using hr)
    · unfold St.circuit at ht
      dsimp only at ht
      split at ht
      · cases ht
      · obtain ⟨tbl, _, rfl⟩ := List.mem_map.mp ht
        refine ⟨Nat.zero_lt_two, ?_, fun x hx => ?_⟩
        · have := length_le_addrBits tbl
          simp only [tableDecl] at this ⊢
          simp only [List.length_append, List.length_map, List.length_replicate]
          omega
        · rcases List.mem_append.mp hx with hx | hx
          · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx; rfl
          · rw [List.eq_of_mem_replicate hx]; rfl
    · have hr : r ∈ q.2.reads := by simpa [SlabCircuit.allShoutReads, St.circuit] using hr
      unfold St.circuit
      dsimp only
      rw [ite_eq_right (by intro h; rw [List.isEmpty_iff.mp h] at hr; cases hr)]
      exact b.inv.reads r hr

/-- `compile` after `Opt.optimize`. -/
def compileOpt (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) : Option SlabCircuit :=
  compile T pubIn (Opt.optimize r)

theorem optimize_inputs (r : WRegion) : (Opt.optimize r).inputs = r.inputs := by
  have h : ∀ (d : Bool) (r : WRegion), (Opt.region d r).inputs = r.inputs := fun d r => by
    cases r
    unfold Opt.region
    dsimp only
    repeat' split
    all_goals rfl
  rw [Opt.optimize, h, h]

theorem optimize_statement (T : List (List Word64)) (pubIn : List Nat) (r : WRegion) (ins pub : List Word64) :
    Statement T pubIn (Opt.optimize r) ins pub ↔ Statement T pubIn r ins pub := by
  unfold Statement
  rw [optimize_inputs, Opt.optimize_eval]

/-- A witness on `pub` gives a run of `r`: its first words are the inputs. -/
theorem compileOpt_sound {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileOpt T pubIn r = some c) {pub : List Word64} {w : Wit} (hs : c.Sat pub w) :
    Statement T pubIn r ((List.range r.inputs.length).map w) pub := by
  have := (compile_spec h).1 pub w hs
  rwa [optimize_statement, optimize_inputs] at this

/-- Every run of `r` has a witness that starts with its inputs. -/
theorem compileOpt_complete {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileOpt T pubIn r = some c) {ins pub : List Word64} (hs : Statement T pubIn r ins pub) :
    ∃ w, (List.range r.inputs.length).map w = ins ∧ c.Sat pub w := by
  have := (compile_spec h).2.1 ins pub ((optimize_statement T pubIn r ins pub).mpr hs)
  rwa [optimize_inputs] at this

/-- The circuit has a witness on `pub` exactly when `pub` is a statement of `r`. -/
theorem compileOpt_sat_iff {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileOpt T pubIn r = some c) (pub : List Word64) :
    (∃ w, c.Sat pub w) ↔ ∃ ins, Statement T pubIn r ins pub :=
  ⟨fun ⟨_, hs⟩ => ⟨_, compileOpt_sound h hs⟩, fun ⟨_, hs⟩ =>
    let ⟨w, _, hw⟩ := compileOpt_complete h hs
    ⟨w, hw⟩⟩

theorem compileOpt_wf {T : List (List Word64)} {pubIn : List Nat} {r : WRegion} {c : SlabCircuit}
    (h : compileOpt T pubIn r = some c) : c.WF := (compile_spec h).2.2

#assert_std_axioms compileOpt_sound compileOpt_complete compileOpt_sat_iff compileOpt_wf

end Dsig.Compiler.WRegion.Slab
