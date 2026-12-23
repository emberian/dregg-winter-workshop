import RvLift.Arx.Mem

/-!
# The lifter's operations compute the machine's values

`Sym.val s0 vs y` is the value a `Sym` stands for, given the machine state `s0` at the region's
entry and the program registers `vs`; `Sym.Ok vs y` says a register symbol names a register of
`vs` whose bits outside its mask are zero. For each operation of `RvLift.Arx.Lift` on symbols
(`B.add`, `B.or`, `B.shlSar`, …) the theorem `*_res` says: whatever ops it appends, the program
registers after them extend those before (`Ext`), and the result symbol is `Ok` and stands for
the machine operation applied to the operands' values (`Res`).
-/

namespace RvLift.Arx

open RvLift.Isa
open Dsig.Compiler.Arx

variable (s0 : State)

/-- The value a symbol stands for. -/
def Sym.val (vs : List Word) : Sym → Word
  | .const c => c
  | .reg r _ => vs.getD r 0
  | .init r => s0.reg r
  | .off r _ c w => offVal (vs.getD r 0) c w

/-- A register symbol names a register of `vs`, zero outside its mask. -/
def Sym.Ok (vs : List Word) : Sym → Prop
  | .reg r nz => r < vs.length ∧ vs.getD r 0 &&& ~~~nz = 0
  | .off r nz _ _ => r < vs.length ∧ vs.getD r 0 &&& ~~~nz = 0
  | .const _ | .init _ => True

variable {s0}

theorem Sym.ok_append {vs : List Word} (t : List Word) {y : Sym} (h : y.Ok vs) :
    y.Ok (vs ++ t) ∧ y.val s0 (vs ++ t) = y.val s0 vs := by
  cases y with
  | reg r nz =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.length_append]; omega
    · rw [getD_append_lt h1]; exact h2
    · exact getD_append_lt h1
  | off r nz c w =>
    obtain ⟨h1, h2⟩ := h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [List.length_append]; omega
    · rw [getD_append_lt h1]; exact h2
    · simp only [Sym.val]; rw [getD_append_lt h1]
  | _ => exact ⟨trivial, rfl⟩

/-- The program registers after the builder's ops. -/
def B.vals (inp : List Word) (b : B) : List Word := evalOps inp b.ops.toList

/-- `b'` appends ops to `b`. -/
def B.Ext (b b' : B) : Prop := b'.nin = b.nin ∧ ∃ new, b'.ops.toList = b.ops.toList ++ new

theorem B.Ext.refl (b : B) : b.Ext b := ⟨rfl, [], by simp⟩

theorem B.Ext.trans {a b c : B} (h1 : a.Ext b) (h2 : b.Ext c) : a.Ext c := by
  obtain ⟨n1, t1, e1⟩ := h1
  obtain ⟨n2, t2, e2⟩ := h2
  exact ⟨by rw [n2, n1], t1 ++ t2, by rw [e2, e1, List.append_assoc]⟩

theorem B.Ext.vals {inp : List Word} {b b' : B} (h : b.Ext b') : ∃ t, b'.vals inp = b.vals inp ++ t := by
  obtain ⟨_, new, e⟩ := h
  obtain ⟨t, ht, _⟩ := evalOps_prefix new (b.vals inp)
  exact ⟨t, by rw [B.vals, e, evalOps_append]; exact ht⟩

theorem B.vals_length {inp : List Word} {b : B} (hl : inp.length = b.nin) :
    (b.vals inp).length = b.nin + b.ops.size := by
  rw [B.vals, evalOps_length, hl, Array.length_toList]

theorem B.push_vals (inp : List Word) (b : B) (op : AOp) :
    (b.push op).1.vals inp = b.vals inp ++ [evalOp (b.vals inp) op] := by
  simp [B.push, B.vals, Array.toList_push, evalOps_append, evalOps]

theorem B.push_ext (b : B) (op : AOp) : b.Ext (b.push op).1 := ⟨rfl, [op], by simp [B.push]⟩

theorem B.push_idx {inp : List Word} {b : B} (hl : inp.length = b.nin) (op : AOp) :
    (b.push op).2 = (b.vals inp).length := by
  rw [B.vals_length hl]; rfl

theorem B.push_nin (b : B) (op : AOp) : (b.push op).1.nin = b.nin := rfl

/-- An operation's result: the ops it appended, and a symbol for the value `v`. -/
def Res (inp : List Word) (b : B) (p : B × Sym) (v : Word) : Prop :=
  b.Ext p.1 ∧ p.2.Ok (p.1.vals inp) ∧ p.2.val s0 (p.1.vals inp) = v

theorem Res.self {inp : List Word} {b : B} {y : Sym} {v : Word} (h1 : y.Ok (b.vals inp))
    (h2 : y.val s0 (b.vals inp) = v) : Res (s0 := s0) inp b (b, y) v := ⟨B.Ext.refl b, h1, h2⟩

/-- Appending one op whose value is `v`, zero outside `nz`. -/
theorem Res.emit {inp : List Word} {b : B} (hl : inp.length = b.nin) (op : AOp) (nz v : Word)
    (hv : evalOp (b.vals inp) op = v) (hm : v &&& ~~~nz = 0) :
    Res (s0 := s0) inp b (b.emit op nz) v := by
  refine ⟨B.push_ext b op, ?_, ?_⟩
  · simp only [B.emit, B.push_vals, Sym.Ok, List.length_append, List.length_singleton]
    rw [B.push_idx hl, getD_append_len' ]
    exact ⟨by omega, by rw [hv]; exact hm⟩
  · simp only [B.emit, B.push_vals, Sym.val]
    rw [B.push_idx hl, getD_append_len']
    exact hv
where
  getD_append_len' {vs : List Word} {x : Word} : (vs ++ [x]).getD vs.length 0 = x := by simp

/-- A result reached in two stages. -/
theorem Res.trans {inp : List Word} {b b1 : B} {p : B × Sym} {v : Word} (h1 : b.Ext b1)
    (h2 : Res (s0 := s0) inp b1 p v) : Res (s0 := s0) inp b p v := ⟨h1.trans h2.1, h2.2⟩

/-- A symbol keeps its meaning across appended ops. -/
theorem Sym.ok_ext {inp : List Word} {b b' : B} (h : b.Ext b') {y : Sym} (hy : y.Ok (b.vals inp)) :
    y.Ok (b'.vals inp) ∧ y.val s0 (b'.vals inp) = y.val s0 (b.vals inp) := by
  obtain ⟨t, ht⟩ := h.vals (inp := inp)
  rw [ht]; exact Sym.ok_append t hy

/-! ## Bits -/

theorem zero_bit (k : Nat) : (0 : Word).getLsbD k = false := by simp

theorem bit_and_false {x y : Word} (h : x &&& y = 0) (k : Nat) : (x.getLsbD k && y.getLsbD k) = false := by
  have := congrArg (fun v => BitVec.getLsbD v k) h
  simpa only [BitVec.getLsbD_and, zero_bit] using this

theorem mask_iff (x m : Word) : x &&& ~~~m = 0 ↔ ∀ k, x.getLsbD k = true → m.getLsbD k = true := by
  constructor
  · intro h k hk
    have := bit_and_false h k
    rw [BitVec.getLsbD_not, hk, Bool.true_and] at this
    by_cases hk' : k < 64
    · simpa [hk'] using this
    · exact absurd hk (by simp [BitVec.getLsbD_of_ge x k (by omega)])
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not, zero_bit]
    cases hx : x.getLsbD k
    · rfl
    · rw [h k hx]; simp

theorem and_zero_of_masks {x y m n : Word} (hx : x &&& ~~~m = 0) (hy : y &&& ~~~n = 0) (h : m &&& n = 0) :
    x &&& y = 0 := by
  rw [mask_iff] at hx hy
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have hmn := bit_and_false h k
  rw [BitVec.getLsbD_and, zero_bit]
  cases h1 : x.getLsbD k
  · rfl
  · cases h2 : y.getLsbD k
    · rfl
    · rw [hx k h1, hy k h2] at hmn; exact absurd hmn (by decide)

theorem add_of_and_zero {x y : Word} (h : x &&& y = 0) : x + y = x ^^^ y := by
  rw [BitVec.add_eq_or_of_and_eq_zero _ _ h]
  apply BitVec.eq_of_getLsbD_eq
  intro k _
  have := bit_and_false h k
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor]
  revert this
  cases x.getLsbD k <;> cases y.getLsbD k <;> decide

theorem mask_xor {x y m n : Word} (hx : x &&& ~~~m = 0) (hy : y &&& ~~~n = 0) :
    (x ^^^ y) &&& ~~~(m ||| n) = 0 := by
  rw [mask_iff] at *
  intro k hk
  rw [BitVec.getLsbD_xor] at hk
  rw [BitVec.getLsbD_or]
  cases h1 : x.getLsbD k
  · rw [h1, Bool.false_xor] at hk; rw [hy k hk, Bool.or_true]
  · rw [hx k h1, Bool.true_or]

theorem mask_ones (x : Word) : x &&& ~~~ones = 0 := by
  simp [ones]

@[simp] theorem zxor (x : Word) : (0 : Word) ^^^ x = x := by simp

theorem mask_self (c : Word) : c &&& ~~~c = 0 := by simp

theorem mask_shl {x m : Word} (k : Nat) (h : x &&& ~~~m = 0) : (x <<< k) &&& ~~~(m <<< k) = 0 := by
  rw [mask_iff] at *
  intro i hi
  simp only [BitVec.getLsbD_shiftLeft, Bool.and_eq_true] at hi ⊢
  exact ⟨hi.1, h _ hi.2⟩

theorem mask_shr {x m : Word} (k : Nat) (h : x &&& ~~~m = 0) : (x >>> k) &&& ~~~(m >>> k) = 0 := by
  rw [mask_iff] at *
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight] at hi ⊢
  exact h _ hi

theorem mask_sar {x m : Word} (k : Nat) (h : x &&& ~~~m = 0) :
    x.sshiftRight k &&& ~~~(m.sshiftRight k) = 0 := by
  rw [mask_iff] at *
  intro i hi
  simp only [BitVec.getLsbD_sshiftRight, Bool.and_eq_true, BitVec.msb_eq_getLsbD_last] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have h2 := hi.2
  by_cases hki : k + i < 64
  · simp only [hki, if_true] at h2 ⊢; exact h _ h2
  · simp only [hki, if_false] at h2 ⊢; exact h _ h2

theorem mask_and {x y m n : Word} (hx : x &&& ~~~m = 0) (hy : y &&& ~~~n = 0) :
    (x &&& y) &&& ~~~(m &&& n) = 0 := by
  rw [mask_iff] at *
  intro i hi
  simp only [BitVec.getLsbD_and, Bool.and_eq_true] at hi ⊢
  exact ⟨hx _ hi.1, hy _ hi.2⟩

theorem mask_or {x y m n : Word} (hx : x &&& ~~~m = 0) (hy : y &&& ~~~n = 0) :
    (x ||| y) &&& ~~~(m ||| n) = 0 := by
  rw [mask_iff] at *
  intro i hi
  simp only [BitVec.getLsbD_or, Bool.or_eq_true] at hi ⊢
  rcases hi with hi | hi
  · exact Or.inl (hx _ hi)
  · exact Or.inr (hy _ hi)

theorem or_of_and_zero {x y : Word} (h : x &&& y = 0) : x ||| y = x ^^^ y := by
  rw [← add_of_and_zero h, BitVec.add_eq_or_of_and_eq_zero _ _ h]

theorem orc_eq (x c : Word) : (x &&& ~~~c) ^^^ c = x ||| c := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_or]
  cases x.getLsbD k <;> cases c.getLsbD k <;> simp [hk]

theorem or_eq_andx (x y : Word) : ((x &&& y) ^^^ x) ^^^ y = x ||| y := by
  apply BitVec.eq_of_getLsbD_eq; intro k _
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases x.getLsbD k <;> cases y.getLsbD k <;> simp

theorem and_of_inside {x m c : Word} (hx : x &&& ~~~m = 0) (h : m &&& ~~~c = 0) : x &&& c = x := by
  rw [mask_iff] at hx h
  apply BitVec.eq_of_getLsbD_eq; intro k _
  rw [BitVec.getLsbD_and]
  cases h1 : x.getLsbD k
  · rfl
  · rw [h _ (hx _ h1)]; rfl

theorem ltWord_eq (x y : Word) : ltWord x y = bit (x.ult y) := rfl

theorem mask_bit (c : Bool) : bit c &&& ~~~1 = 0 := by cases c <;> decide

theorem bit_xor_one (c : Bool) : bit c ^^^ 1 = bit (!c) := by cases c <;> decide

theorem zero_ult (z : Word) : (0 : Word).ult z = (z != 0) := by
  by_cases h : z = 0
  · subst h; decide
  · have hp : 0 < z.toNat := Nat.pos_of_ne_zero (fun h' => h (BitVec.eq_of_toNat_eq (by simp [h'])))
    have h1 : (0 : Word).ult z = true := by simp [BitVec.ult, hp]
    have h2 : (z != 0) = true := by simpa using h
    rw [h1, h2]

theorem xor_ne_zero (x y : Word) : (x ^^^ y != 0) = (x != y) := by
  by_cases h : x = y
  · subst h; simp
  · have : x ^^^ y ≠ 0 := by
      intro h'
      apply h
      have := congrArg (· ^^^ y) h'
      simpa [BitVec.xor_assoc] using this
    have h1 : (x ^^^ y != 0) = true := by simpa using this
    have h2 : (x != y) = true := by simpa using h
    rw [h1, h2]

/-! ## The operations -/

section ops
variable {inp : List Word} {b : B} (hl : inp.length = b.nin)
include hl

theorem addc_res {i : Nat} {m : Word} (c : Word) (hx : (Sym.reg i m).Ok (b.vals inp)) :
    Res (s0 := s0) inp b (b.addc i m c) ((b.vals inp).getD i 0 + c) := by
  unfold B.addc
  split
  · rename_i h1; subst h1; exact Res.self hx (by simp [Sym.val])
  split
  · rename_i h2
    rw [add_of_and_zero (and_zero_of_masks hx.2 (mask_self c) h2)]
    refine Res.emit hl _ _ _ ?_ (mask_xor hx.2 (mask_self c))
    simp only [evalOp, linVal, List.foldl, Sh.eval]
    rw [BitVec.xor_comm]
  · exact Res.emit hl _ _ _ (by simp [evalOp]) (mask_ones _)

theorem add_res {x y : Sym} {p : B × Sym} (h : b.add x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) + y.val s0 (b.vals inp)) := by
  cases x <;> cases y <;> simp only [B.add, Option.some.injEq, reduceCtorEq] at h <;> try subst h
  · exact Res.self trivial rfl
  · simp only [Sym.val]; rw [BitVec.add_comm]; exact addc_res hl _ hy
  · exact addc_res hl _ hx
  · rename_i i m j n
    split at h
    · rename_i hmn
      simp only [Option.some.injEq] at h; subst h
      simp only [Sym.val]
      rw [add_of_and_zero (and_zero_of_masks hx.2 hy.2 hmn)]
      refine Res.emit hl _ _ _ ?_ (mask_xor hx.2 hy.2)
      simp only [evalOp, linVal, List.foldl, Sh.eval, zxor]
    · simp only [Option.some.injEq] at h; subst h
      exact Res.emit hl _ _ _ (by simp [evalOp, Sym.val]) (mask_ones _)

theorem getD_push (op : AOp) :
    (B.vals inp { b with ops := b.ops.push op }).getD (b.nin + b.ops.size) 0 = evalOp (b.vals inp) op := by
  have := B.push_vals inp b op
  simp only [B.push] at this
  rw [this, ← B.vals_length hl]; simp

omit hl in
theorem getD_push_lt (op : AOp) {j : Nat} (h : j < (b.vals inp).length) :
    (B.vals inp { b with ops := b.ops.push op }).getD j 0 = (b.vals inp).getD j 0 := by
  have := B.push_vals inp b op
  simp only [B.push] at this
  rw [this]; exact getD_append_lt h

theorem push_get (op : AOp) :
    ((b.push op).1.vals inp).getD (b.push op).2 0 = evalOp (b.vals inp) op := by
  rw [B.push_vals, B.push_idx hl]; simp

omit hl in
theorem push_get_lt (op : AOp) {j : Nat} (h : j < (b.vals inp).length) :
    ((b.push op).1.vals inp).getD j 0 = (b.vals inp).getD j 0 := by
  rw [B.push_vals]; exact getD_append_lt h

omit hl in
theorem push_len (op : AOp) : ((b.push op).1.vals inp).length = (b.vals inp).length + 1 := by
  rw [B.push_vals]; simp

/-! ### An op already written -/

omit hl in
/-- The register of the `k`-th op holds that op's value over all the registers, when the op reads
only registers before its own. -/
theorem evalOps_getD_of_get {vs : List Word} {ops : List AOp} {k : Nat} {op : AOp}
    (hk : ops[k]? = some op) (hw : op.WF (vs.length + k)) :
    vs.length + k < (evalOps vs ops).length ∧
      (evalOps vs ops).getD (vs.length + k) 0 = evalOp (evalOps vs ops) op := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hk
  have hs : ops = ops.take k ++ op :: ops.drop (k + 1) := by
    conv => lhs; rw [← List.take_append_drop k ops, List.drop_eq_getElem_cons hlt, he]
  have hP : (evalOps vs (ops.take k)).length = vs.length + k := by
    rw [evalOps_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
  obtain ⟨t, ht, -⟩ := evalOps_prefix (ops.drop (k + 1))
    (evalOps vs (ops.take k) ++ [evalOp (evalOps vs (ops.take k)) op])
  have hv : evalOps vs ops = evalOps vs (ops.take k) ++ (evalOp (evalOps vs (ops.take k)) op :: t) := by
    rw [congrArg (evalOps vs) hs, evalOps_append]; simp only [evalOps]; rw [ht]; simp
  rw [hv]
  refine ⟨by simp only [List.length_append, List.length_cons]; omega, ?_⟩
  rw [← hP, evalOp_append (hP ▸ hw)]
  simp

/-- `B.holds`: the register holds the op's value. -/
theorem B.holds_get {r : Nat} {op : AOp} (h : b.holds r op = true) :
    r < (b.vals inp).length ∧ (b.vals inp).getD r 0 = evalOp (b.vals inp) op := by
  simp only [B.holds, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hk⟩, hw⟩ := h
  have hk' : b.ops.toList[r - b.nin]? = some op := by rw [Array.getElem?_toList]; exact hk
  have e : inp.length + (r - b.nin) = r := by omega
  have := evalOps_getD_of_get (vs := inp) hk' (by rw [e]; exact hw)
  rw [e] at this
  exact this

omit hl in
theorem B.find_holds {op : AOp} {r : Nat} (h : b.find op = some r) : b.holds r op = true := by
  unfold B.find at h
  cases hm : b.memo[op]? with
  | none => rw [hm] at h; simp at h
  | some r' =>
    rw [hm] at h
    simp only [Option.filter] at h
    split at h
    · rename_i hh; cases h; exact hh
    · simp at h

omit hl in
theorem B.note_vals (op : AOp) (r : Nat) : (b.note op r).vals inp = b.vals inp := rfl

omit hl in
theorem B.note_ext (op : AOp) (r : Nat) : b.Ext (b.note op r) := ⟨rfl, [], by simp [B.note]⟩

omit hl in
theorem B.note_nin (op : AOp) (r : Nat) : (b.note op r).nin = b.nin := rfl

/-- `B.share`: the register holds `op`'s value over the registers before it. -/
theorem share_res (op : AOp) :
    b.Ext (b.share op).1 ∧ (b.share op).2 < ((b.share op).1.vals inp).length ∧
      ((b.share op).1.vals inp).getD (b.share op).2 0 = evalOp (b.vals inp) op := by
  unfold B.share
  split
  · rename_i r hr
    obtain ⟨l, v⟩ := B.holds_get hl (B.find_holds hr)
    exact ⟨B.Ext.refl _, l, v⟩
  · refine ⟨(B.push_ext _ _).trans (B.note_ext _ _), ?_, ?_⟩
    · rw [B.note_vals, push_len, B.push_idx hl]; omega
    · rw [B.note_vals, push_get hl]

theorem asReg_res {x : Sym} {b' : B} {i : Nat} (h : b.asReg x = some (b', i)) (hx : x.Ok (b.vals inp)) :
    b.Ext b' ∧ i < (b'.vals inp).length ∧ (b'.vals inp).getD i 0 = x.val s0 (b.vals inp) := by
  cases x <;> simp only [B.asReg, reduceCtorEq] at h
  · rename_i c
    have h' := Option.some.inj h
    rw [show b' = (b.push (.lin c [])).1 from (congrArg Prod.fst h').symm,
      show i = (b.push (.lin c [])).2 from (congrArg Prod.snd h').symm]
    refine ⟨B.push_ext _ _, ?_, ?_⟩
    · rw [push_len, B.push_idx hl]; omega
    · rw [push_get hl]; simp [evalOp, linVal, Sym.val]
  · rename_i r nz
    have h' := Option.some.inj h
    rw [show b' = b from (congrArg Prod.fst h').symm, show i = r from (congrArg Prod.snd h').symm]
    exact ⟨B.Ext.refl _, hx.1, rfl⟩

omit hl in
theorem op2_res {x y : Sym} {mk : Nat → Nat → AOp} {nz : Word} {p : B × Sym} (g : Word → Word → Word)
    (hl : inp.length = b.nin) (h : b.op2 x y mk nz = some p) (hx : x.Ok (b.vals inp)) (hy : y.Ok (b.vals inp))
    (hev : ∀ (V : List Word) i j, evalOp V (mk i j) = g (V.getD i 0) (V.getD j 0))
    (hm : ∀ a c, g a c &&& ~~~nz = 0) :
    Res (s0 := s0) inp b p (g (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp))) := by
  unfold B.op2 at h
  cases h1 : b.asReg x with
  | none => simp [h1] at h
  | some r1 =>
    obtain ⟨b1, i⟩ := r1
    obtain ⟨e1, li, vi⟩ := asReg_res hl h1 hx
    have hl1 : inp.length = b1.nin := by rw [e1.1]; exact hl
    have hy1 := Sym.ok_ext (s0 := s0) e1 hy
    cases h2 : b1.asReg y with
    | none => simp [h1, h2] at h
    | some r2 =>
      obtain ⟨b2, j⟩ := r2
      obtain ⟨e2, lj, vj⟩ := asReg_res hl1 h2 hy1.1
      have hl2 : inp.length = b2.nin := by rw [e2.1]; exact hl1
      obtain rfl : b2.emit (mk i j) nz = p := by simpa [h1, h2] using h
      obtain ⟨t, ht⟩ := e2.vals (inp := inp)
      have vi2 : (b2.vals inp).getD i 0 = x.val s0 (b.vals inp) := by
        rw [ht, getD_append_lt li]; exact vi
      refine Res.trans (e1.trans e2) (Res.emit hl2 _ _ _ ?_ (hm _ _))
      rw [hev, vi2, vj, hy1.2]

theorem sub_res {x y : Sym} {p : B × Sym} (h : b.sub x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) - y.val s0 (b.vals inp)) := by
  have gen : b.op2 x y .sub ones = some p → Res (s0 := s0) inp b p (x.val s0 (b.vals inp) - y.val s0 (b.vals inp)) :=
    fun h => op2_res (fun a c => a - c) hl h hx hy (fun _ _ _ => rfl) (fun _ _ => mask_ones _)
  cases x <;> cases y <;> simp only [B.sub, Option.some.injEq] at h
  all_goals first
    | exact gen h
    | (subst h; exact Res.self trivial (by first | rfl | (simp only [Sym.val]; bv_omega)))
    | (subst h; simp only [Sym.val]; rw [BitVec.sub_eq_add_neg]; exact addc_res hl _ hx)

theorem xor_res {x y : Sym} {p : B × Sym} (h : b.xor x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) ^^^ y.val s0 (b.vals inp)) := by
  cases x <;> cases y <;> simp only [B.xor, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · rename_i c i m
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hc; subst hc; exact Res.self hy (by simp [Sym.val])
    · refine Res.emit hl _ _ _ ?_ ?_
      · simp [evalOp, linVal, Sh.eval, Sym.val]
      · simp only [Sym.val]; rw [BitVec.xor_comm]; exact mask_xor hy.2 (mask_self c)
  · rename_i i m c
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hc; subst hc; exact Res.self hx (by simp [Sym.val])
    · refine Res.emit hl _ _ _ ?_ (mask_xor hx.2 (mask_self c))
      simp [evalOp, linVal, Sh.eval, Sym.val, BitVec.xor_comm]
  · subst h
    refine Res.emit hl _ _ _ ?_ (mask_xor hx.2 hy.2)
    simp [evalOp, linVal, Sh.eval, Sym.val]

theorem orc_res {i : Nat} {m : Word} (c : Word) (hx : (Sym.reg i m).Ok (b.vals inp)) :
    Res (s0 := s0) inp b (b.orc i m c) ((b.vals inp).getD i 0 ||| c) := by
  unfold B.orc
  split
  · rename_i h1; subst h1; exact Res.self hx (by simp [Sym.val])
  split
  · rename_i h2
    rw [or_of_and_zero (and_zero_of_masks hx.2 (mask_self c) h2)]
    refine Res.emit hl _ _ _ ?_ (mask_xor hx.2 (mask_self c))
    simp [evalOp, linVal, Sh.eval, BitVec.xor_comm]
  · refine Res.trans (B.push_ext _ _) (Res.emit (by rw [B.push_nin]; exact hl) _ _ _ ?_ (mask_or hx.2 (mask_self c)))
    simp only [B.push, evalOp, linVal, List.foldl, Sh.eval]
    rw [getD_push hl]
    simp only [evalOp]
    rw [BitVec.xor_comm, orc_eq]

theorem or_res {x y : Sym} {p : B × Sym} (h : b.or x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) ||| y.val s0 (b.vals inp)) := by
  cases x <;> cases y <;> simp only [B.or, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · subst h; simp only [Sym.val]; rw [BitVec.or_comm]; exact orc_res hl _ hy
  · subst h; exact orc_res hl _ hx
  · rename_i i m j n
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hmn
      simp only [Sym.val]
      rw [or_of_and_zero (and_zero_of_masks hx.2 hy.2 hmn)]
      refine Res.emit hl _ _ _ ?_ (mask_xor hx.2 hy.2)
      simp [evalOp, linVal, Sh.eval]
    · refine Res.trans (B.push_ext _ _) (Res.emit (by rw [B.push_nin]; exact hl) _ _ _ ?_ (mask_or hx.2 hy.2))
      simp only [B.push, evalOp, linVal, List.foldl, Sh.eval, zxor]
      rw [getD_push hl, getD_push_lt _ hy.1]
      simp only [evalOp, Sym.val]
      exact or_eq_andx _ _

theorem andc_res {i : Nat} {m : Word} (c : Word) (hx : (Sym.reg i m).Ok (b.vals inp)) :
    Res (s0 := s0) inp b (b.andc i m c) ((b.vals inp).getD i 0 &&& c) := by
  unfold B.andc
  split
  · rename_i h1
    exact Res.self trivial (by simp only [Sym.val]; rw [and_zero_of_masks hx.2 (mask_self c) h1])
  split
  · rename_i h2
    exact Res.self hx (by simp only [Sym.val]; rw [and_of_inside hx.2 h2])
  · exact Res.emit hl _ _ _ (by simp [evalOp]) (mask_and hx.2 (mask_self c))

theorem and_res {x y : Sym} {p : B × Sym} (h : b.and x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (x.val s0 (b.vals inp) &&& y.val s0 (b.vals inp)) := by
  cases x <;> cases y <;> simp only [B.and, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · subst h; simp only [Sym.val]; rw [BitVec.and_comm]; exact andc_res hl _ hy
  · subst h; exact andc_res hl _ hx
  · rename_i i m j n
    split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hmn
      exact Res.self trivial (by simp only [Sym.val]; rw [and_zero_of_masks hx.2 hy.2 hmn])
    · refine Res.trans (B.push_ext _ _) (Res.emit (by rw [B.push_nin]; exact hl) _ _ _ ?_ (mask_and hx.2 hy.2))
      simp only [B.push, evalOp]
      rw [getD_push hl, getD_push_lt _ hx.1, getD_push_lt _ hy.1]
      simp [evalOp, linVal, Sym.val]

theorem shl_res {x : Sym} {k : Nat} {p : B × Sym} (h : b.shl k x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (x.val s0 (b.vals inp) <<< k) := by
  cases x <;> simp only [B.shl, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hk; subst hk; exact Res.self hx (by simp [Sym.val])
    · exact Res.emit hl _ _ _ (by simp [evalOp, linVal, Sh.eval, Sym.val]) (mask_shl k hx.2)

theorem shr_res {x : Sym} {k : Nat} {p : B × Sym} (h : b.shr k x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (x.val s0 (b.vals inp) >>> k) := by
  cases x <;> simp only [B.shr, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hk; subst hk; exact Res.self hx (by simp [Sym.val])
    · exact Res.emit hl _ _ _ (by simp [evalOp, linVal, Sh.eval, Sym.val]) (mask_shr k hx.2)

theorem sar_res {x : Sym} {k : Nat} {p : B × Sym} (h : b.sar k x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p ((x.val s0 (b.vals inp)).sshiftRight k) := by
  cases x <;> simp only [B.sar, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · split at h <;> simp only [Option.some.injEq] at h <;> subst h
    · rename_i hk; subst hk; exact Res.self hx (by simp [Sym.val])
    · exact Res.emit hl _ _ _ (by simp [evalOp, Sym.val]) (mask_sar k hx.2)

theorem shlSar_res {x : Sym} {k j : Nat} {p : B × Sym} (h : b.shlSar k j x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p ((x.val s0 (b.vals inp) <<< (32 + k)).sshiftRight (32 + j)) := by
  cases x <;> simp only [B.shlSar, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · subst h
    refine Res.trans (B.push_ext _ _) (Res.emit (by rw [B.push_nin]; exact hl) _ _ _ ?_
      (mask_sar _ (mask_shl _ hx.2)))
    simp only [B.push, evalOp]
    rw [getD_push hl]
    simp [evalOp, linVal, Sh.eval, Sym.val]

theorem shlShr_res {x : Sym} {k : Nat} {p : B × Sym} (h : b.shlShr k x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p ((x.val s0 (b.vals inp) <<< 32) >>> (32 + k)) := by
  cases x <;> simp only [B.shlShr, Option.some.injEq, reduceCtorEq] at h
  · subst h; exact Res.self trivial rfl
  · subst h
    refine Res.trans (B.push_ext _ _) (Res.emit (by rw [B.push_nin]; exact hl) _ _ _ ?_
      (mask_shr _ (mask_shl _ hx.2)))
    simp only [B.push, evalOp, linVal, List.foldl, Sh.eval, zxor]
    rw [getD_push hl]
    simp [evalOp, linVal, Sh.eval, Sym.val]

theorem ltu_res {x y : Sym} {p : B × Sym} (h : b.ltu x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (bit ((x.val s0 (b.vals inp)).ult (y.val s0 (b.vals inp)))) := by
  have gen : b.op2 x y .ltu 1 = some p → Res (s0 := s0) inp b p (bit ((x.val s0 (b.vals inp)).ult (y.val s0 (b.vals inp)))) :=
    fun h => op2_res (fun a c => bit (a.ult c)) hl h hx hy (fun _ _ _ => rfl) (fun _ _ => mask_bit _)
  cases x <;> cases y <;> simp only [B.ltu, Option.some.injEq] at h <;> first
    | exact gen h
    | (subst h; exact Res.self trivial rfl)

end ops

/-- The ops a result appended keep every earlier symbol's meaning. -/
theorem Res.keep {inp : List Word} {b : B} {p : B × Sym} {v : Word} (h : Res (s0 := s0) inp b p v) {y : Sym}
    (hy : y.Ok (b.vals inp)) : y.Ok (p.1.vals inp) ∧ y.val s0 (p.1.vals inp) = y.val s0 (b.vals inp) :=
  Sym.ok_ext h.1 hy

theorem Res.nin {inp : List Word} {b : B} {p : B × Sym} {v : Word} (h : Res (s0 := s0) inp b p v)
    (hl : inp.length = b.nin) : inp.length = p.1.nin := by rw [h.1.1]; exact hl

/-- Two results in a row: the second's operand is the first's result. -/
theorem Res.seq {inp : List Word} {b : B} {p q : B × Sym} {v w : Word} (h1 : Res (s0 := s0) inp b p v)
    (h2 : Res (s0 := s0) inp p.1 q w) : Res (s0 := s0) inp b q w := Res.trans h1.1 h2

section cond
variable {inp : List Word} {b : B} (hl : inp.length = b.nin)
include hl

theorem ne_res {x y : Sym} {p : B × Sym} (h : b.ne x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (bit (x.val s0 (b.vals inp) != y.val s0 (b.vals inp))) := by
  unfold B.ne at h
  cases h1 : b.xor x y with
  | none => simp [h1] at h
  | some r =>
    have r1 := xor_res (s0 := s0) hl h1 hx hy
    have r2 := ltu_res (s0 := s0) (r1.nin hl) (show r.1.ltu (.const 0) r.2 = some p by rw [h1] at h; exact h) trivial r1.2.1
    rw [r1.2.2] at r2
    rw [show Sym.val s0 (B.vals inp r.1) (Sym.const 0) = 0 from rfl, zero_ult, xor_ne_zero] at r2
    exact Res.seq r1 r2

theorem slt_res {x y : Sym} {p : B × Sym} (h : b.slt x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (bit ((x.val s0 (b.vals inp)).slt (y.val s0 (b.vals inp)))) := by
  obtain ⟨p1, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨p2, h2, h3⟩ := Option.bind_eq_some_iff.1 h
  have r1 := xor_res (s0 := s0) hl h1 hx trivial
  have ky := r1.keep (s0 := s0) hy
  have r2 := xor_res (s0 := s0) (r1.nin hl) h2 ky.1 trivial
  have k1 := r2.keep (s0 := s0) r1.2.1
  have r3 := ltu_res (s0 := s0) (r2.nin (r1.nin hl)) h3 k1.1 r2.2.1
  rw [k1.2, r1.2.2, r2.2.2, ky.2] at r3
  simp only [Sym.val] at r3
  rw [← slt_eq_flip] at r3
  exact Res.seq r1 (Res.seq r2 r3)

theorem not1_res {x : Sym} {p : B × Sym} (h : b.not1 x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (x.val s0 (b.vals inp) ^^^ 1) := xor_res hl h hx trivial

theorem cond_res {op : BOp} {x y : Sym} {p : B × Sym} (h : b.cond op x y = some p) (hx : x.Ok (b.vals inp))
    (hy : y.Ok (b.vals inp)) : Res (s0 := s0) inp b p (bit (op.cond (x.val s0 (b.vals inp)) (y.val s0 (b.vals inp)))) := by
  cases op <;> simp only [B.cond] at h
  · cases h1 : b.ne x y with
    | none => simp [h1] at h
    | some r =>
      have r1 := ne_res (s0 := s0) hl h1 hx hy
      have r2 := not1_res (s0 := s0) (r1.nin hl) (show r.1.not1 r.2 = some p by rw [h1] at h; exact h) r1.2.1
      rw [r1.2.2, bit_xor_one] at r2
      have := Res.seq r1 r2
      simpa [BOp.cond, bne] using this
  · simpa [BOp.cond] using ne_res hl h hx hy
  · simpa [BOp.cond] using slt_res (s0 := s0) hl h hx hy
  · cases h1 : b.slt x y with
    | none => simp [h1] at h
    | some r =>
      have r1 := slt_res (s0 := s0) hl h1 hx hy
      have r2 := not1_res (s0 := s0) (r1.nin hl) (show r.1.not1 r.2 = some p by rw [h1] at h; exact h) r1.2.1
      rw [r1.2.2, bit_xor_one] at r2
      simpa [BOp.cond] using Res.seq r1 r2
  · simpa [BOp.cond] using ltu_res (s0 := s0) hl h hx hy
  · cases h1 : b.ltu x y with
    | none => simp [h1] at h
    | some r =>
      have r1 := ltu_res (s0 := s0) hl h1 hx hy
      have r2 := not1_res (s0 := s0) (r1.nin hl) (show r.1.not1 r.2 = some p by rw [h1] at h; exact h) r1.2.1
      rw [r1.2.2, bit_xor_one] at r2
      simpa [BOp.cond] using Res.seq r1 r2

theorem force_res {y : Sym} {p : B × Sym} (h : b.force y = some p) (hy : y.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (y.val s0 (b.vals inp)) := by
  cases y
  case off r m c w =>
    have r1 := addc_res (s0 := s0) hl c (show (Sym.reg r m).Ok (b.vals inp) from hy)
    cases w
    · simp only [B.force, Bool.false_eq_true, ite_false, Option.some.injEq] at h
      subst h; simpa [Sym.val, offVal] using r1
    · simp only [B.force, ite_true] at h
      have r2 := shlSar_res (s0 := s0) (r1.nin hl) h r1.2.1
      rw [r1.2.2, Nat.add_zero, ← sext_lo] at r2
      exact Res.seq r1 r2
  all_goals (simp only [B.force, Option.some.injEq] at h; subst h; exact Res.self hy rfl)

end cond

/-! ## Lazy sums and the checks of pending conditions -/

theorem lo32_sext32 (x : BitVec 32) : lo32 (sext32 x) = x := by
  ext i hi
  simp [lo32, sext32, BitVec.getElem_signExtend, show i < 64 by omega, hi]

theorem lo32_add (a b : Word) : lo32 (a + b) = lo32 a + lo32 b := BitVec.setWidth_add _ _ (by decide)

theorem lo32_offVal (v c : Word) (w : Bool) : lo32 (offVal v c w) = lo32 (v + c) := by
  cases w <;> simp [offVal, lo32_sext32]

theorem addiw_offVal (v c : Word) (w : Bool) (imm : BitVec 12) :
    addiwEval (offVal v c w) imm = offVal v (c + imm.signExtend 64) true := by
  have hs : lo32 (imm.signExtend 64) = imm.signExtend 32 := by
    ext k hk
    simp [lo32, BitVec.getElem_signExtend, show k < 64 by omega]
  rw [addiwEval, lo32_offVal]
  simp only [offVal, ite_true]
  rw [← BitVec.add_assoc, lo32_add (v + c), hs]

theorem shl_sub (x y : Word) (s : Nat) : (x <<< s) - (y <<< s) = (x - y) <<< s := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul]

theorem offVal_shl (v c : Word) (w : Bool) (h : offVal v c w = 0) : (v + c) <<< shW w = 0 := by
  cases w
  · simpa [offVal, shW] using h
  · simp only [offVal, ite_true] at h
    have h2 : lo32 (v + c) = 0 := by rw [← lo32_sext32 (lo32 (v + c)), h]; rfl
    have h3 : (v + c).toNat % 2 ^ 32 = 0 := by
      have := congrArg BitVec.toNat h2
      simpa [lo32, BitVec.toNat_setWidth] using this
    simp only [shW, ite_true]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have hd := Nat.div_add_mod (v + c).toNat (2 ^ 32)
    rw [h3, Nat.add_zero] at hd
    rw [← hd]
    generalize (v + c).toNat / 2 ^ 32 = q
    rw [show 2 ^ 32 * q * 2 ^ 32 = 2 ^ 64 * q by
      rw [Nat.mul_comm (2 ^ 32) q, Nat.mul_assoc, Nat.mul_comm, show (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 from rfl]]
    simp

theorem chk_sound (v a K c : Word) (w : Bool) (hK : K ≠ 0) (h1 : (K - 1).ult ((v - a) <<< shW w) = true)
    (h2 : ((-c - a) <<< shW w).ult K = true) : offVal v c w ≠ 0 := by
  intro h0
  have h3 := offVal_shl v c w h0
  have e : (v - a) <<< shW w - (-c - a) <<< shW w = (v + c) <<< shW w := by
    rw [shl_sub]; congr 1; bv_omega
  rw [h3] at e
  generalize (v - a) <<< shW w = X at e h1
  generalize (-c - a) <<< shW w = Y at e h2
  have e2 : X = Y := by bv_omega
  subst e2
  simp only [BitVec.ult, decide_eq_true_eq] at h1 h2
  have hK' : 0 < K.toNat := by
    rcases Nat.eq_zero_or_pos K.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hK
    · exact h
  rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)] at h1
  simp at h1
  omega

/-- What appending one op gives: its register holds the op's value, earlier registers keep theirs. -/
theorem push_spec {inp : List Word} {b : B} (hl : inp.length = b.nin) (op : AOp) :
    b.Ext (b.push op).1 ∧ inp.length = (b.push op).1.nin ∧ (b.push op).2 < ((b.push op).1.vals inp).length ∧
    ((b.push op).1.vals inp).getD (b.push op).2 0 = evalOp (b.vals inp) op ∧
    ∀ j < (b.vals inp).length, ((b.push op).1.vals inp).getD j 0 = (b.vals inp).getD j 0 := by
  refine ⟨B.push_ext _ _, hl, ?_, push_get hl op, fun j hj => push_get_lt op hj⟩
  rw [push_len, B.push_idx hl]; omega

theorem chk_res {inp : List Word} {b : B} (hl : inp.length = b.nin) (k : Chk) (hr : k.r < (b.vals inp).length) :
    b.Ext (b.chk k).1 ∧ inp.length = (b.chk k).1.nin ∧ (b.chk k).2 < ((b.chk k).1.vals inp).length ∧
    ((b.chk k).1.vals inp).getD (b.chk k).2 0 =
      bit ((k.K - 1).ult (((b.vals inp).getD k.r 0 - k.a) <<< shW k.w)) ∧
    ∀ j < (b.vals inp).length, ((b.chk k).1.vals inp).getD j 0 = (b.vals inp).getD j 0 := by
  simp only [B.chk]
  generalize hp1 : (if k.a = 0 then (b, k.r) else b.push (.addc k.r (-k.a))) = p1
  have s1 : b.Ext p1.1 ∧ inp.length = p1.1.nin ∧ p1.2 < (p1.1.vals inp).length ∧
      (p1.1.vals inp).getD p1.2 0 = (b.vals inp).getD k.r 0 - k.a ∧
      ∀ j < (b.vals inp).length, (p1.1.vals inp).getD j 0 = (b.vals inp).getD j 0 := by
    subst hp1
    split
    · rename_i ha
      exact ⟨B.Ext.refl _, hl, hr, by simp [ha], fun _ _ => rfl⟩
    · obtain ⟨a1, a2, a3, a4, a5⟩ := push_spec hl (.addc k.r (-k.a))
      exact ⟨a1, a2, a3, by rw [a4]; simp [evalOp, BitVec.sub_eq_add_neg], a5⟩
  generalize hp2 : (if k.w = true then p1.1.push (.lin 0 [(p1.2, .shl 32)]) else p1) = p2
  have s2 : b.Ext p2.1 ∧ inp.length = p2.1.nin ∧ p2.2 < (p2.1.vals inp).length ∧
      (p2.1.vals inp).getD p2.2 0 = ((b.vals inp).getD k.r 0 - k.a) <<< shW k.w ∧
      ∀ j < (b.vals inp).length, (p2.1.vals inp).getD j 0 = (b.vals inp).getD j 0 := by
    obtain ⟨c1, c2, c3, c4, c5⟩ := s1
    subst hp2
    split
    · rename_i hw
      obtain ⟨a1, a2, a3, a4, a5⟩ := push_spec c2 (.lin 0 [(p1.2, .shl 32)])
      refine ⟨c1.trans a1, a2, a3, ?_, fun j hj => by rw [a5 j (by obtain ⟨t, ht⟩ := c1.vals (inp := inp); rw [ht]; simp; omega), c5 j hj]⟩
      rw [a4]; simp only [evalOp, linVal, List.foldl, Sh.eval, shW, hw, ite_true]; rw [c4]; simp
    · rename_i hw
      exact ⟨c1, c2, c3, by rw [c4]; simp [shW, hw], c5⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := s2
  obtain ⟨e1, e2, e3, e4, e5⟩ := push_spec d2 (.lin (k.K - 1) [])
  obtain ⟨f1, f2, f3, f4, f5⟩ := push_spec e2 (.ltu (p2.1.push (.lin (k.K - 1) [])).2 p2.2)
  have hlt : ∀ j < (b.vals inp).length, j < (p2.1.vals inp).length := by
    intro j hj; obtain ⟨t, ht⟩ := d1.vals (inp := inp); rw [ht]; simp; omega
  refine ⟨d1.trans (e1.trans f1), f2, f3, ?_, fun j hj => ?_⟩
  · rw [f4]
    simp only [evalOp, ltWord_eq]
    rw [e4, e5 _ d3, d4]
    simp [evalOp, linVal]
  · rw [f5 j (by rw [push_len]; have := hlt j hj; omega), e5 j (hlt j hj), d5 j hj]

theorem chks_res {inp : List Word} : ∀ (ks : List Chk) (b : B), inp.length = b.nin →
    (∀ k ∈ ks, k.r < (b.vals inp).length) →
    b.Ext (b.chks ks).1 ∧ inp.length = (b.chks ks).1.nin ∧
    (∀ q ∈ (b.chks ks).2, q < ((b.chks ks).1.vals inp).length) ∧
    ∀ k ∈ ks, ∃ q ∈ (b.chks ks).2, ((b.chks ks).1.vals inp).getD q 0 =
      bit ((k.K - 1).ult (((b.vals inp).getD k.r 0 - k.a) <<< shW k.w))
  | [], b, hl, _ => ⟨B.Ext.refl _, hl, by simp [B.chks], by simp⟩
  | k :: ks, b, hl, hr => by
    obtain ⟨c1, c2, c3, c4, c5⟩ := chk_res hl k (hr k (List.mem_cons_self ..))
    have hlen : (b.vals inp).length ≤ ((b.chk k).1.vals inp).length := by
      obtain ⟨t, ht⟩ := c1.vals (inp := inp); rw [ht]; simp
    obtain ⟨i1, i2, i3, i4⟩ := chks_res ks (b.chk k).1 c2
      (fun k' hk' => Nat.lt_of_lt_of_le (hr k' (List.mem_cons_of_mem _ hk')) hlen)
    obtain ⟨t, ht⟩ := i1.vals (inp := inp)
    refine ⟨c1.trans i1, i2, fun q hq => ?_, fun k' hk' => ?_⟩
    · simp only [B.chks, List.mem_cons] at hq
      rcases hq with rfl | hq
      · simp only [B.chks]; rw [ht]; simp; omega
      · exact i3 q hq
    · simp only [List.mem_cons] at hk'
      rcases hk' with rfl | hk'
      · exact ⟨(b.chk k').2, by simp [B.chks], by simp only [B.chks]; rw [ht, getD_append_lt c3, c4]⟩
      · obtain ⟨q, hq, hv⟩ := i4 k' hk'
        refine ⟨q, by simp only [B.chks]; exact List.mem_cons_of_mem _ hq, ?_⟩
        simp only [B.chks]; rw [hv, c5 _ (hr k' (List.mem_cons_of_mem _ hk'))]

theorem sext_gen (x : Word) (k : Nat) (hk : 0 < k) (hk' : k ≤ 64) :
    (x.setWidth k).signExtend 64 = (x <<< (64 - k)).sshiftRight (64 - k) := by
  ext i hi
  simp [BitVec.getElem_signExtend, BitVec.getElem_sshiftRight, BitVec.getElem_shiftLeft,
    BitVec.msb_eq_getLsbD_last]
  by_cases h : i < k
  · simp [h, show 64 - k + i < 64 by omega, BitVec.getLsbD_eq_getElem, show i < 64 by omega]
  · simp [h, show ¬ (64 - k + i < 64) by omega, BitVec.getLsbD_eq_getElem, show k - 1 < 64 by omega,
      show k - 1 < k by omega, show ¬ (63 < 64 - k) by omega, show 63 - (64 - k) = k - 1 by omega]

theorem zext_and (x : Word) (k : Nat) :
    (x.setWidth k).setWidth 64 = x &&& BitVec.ofNat 64 (2 ^ k - 1) := by
  ext i hi
  rw [← BitVec.getLsbD_eq_getElem, ← BitVec.getLsbD_eq_getElem]
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases h : i < k <;> simp [h, hi]

theorem ext_res {op : LOp} {inp : List Word} {b : B} (hl : inp.length = b.nin) {x : Sym} {p : B × Sym}
    (h : b.ext op x = some p) (hx : x.Ok (b.vals inp)) :
    Res (s0 := s0) inp b p (op.ext (x.val s0 (b.vals inp))) := by
  cases op <;> simp only [B.ext] at h
  · obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := shl_res (s0 := s0) hl h1 hx
    have r2 := sar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2] at r2
    simp only [LOp.ext]; rw [sext_gen _ 8 (by decide) (by decide)]; exact Res.seq r1 r2
  · obtain ⟨p1, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    have r1 := shl_res (s0 := s0) hl h1 hx
    have r2 := sar_res (s0 := s0) (r1.nin hl) h2 r1.2.1
    rw [r1.2.2] at r2
    simp only [LOp.ext]; rw [sext_gen _ 16 (by decide) (by decide)]; exact Res.seq r1 r2
  · have r := shlSar_res (s0 := s0) hl h hx
    simp only [LOp.ext]; rw [sext_gen _ 32 (by decide) (by decide)]; exact r
  · simp only [Option.some.injEq] at h; subst h; exact Res.self hx rfl
  · have r := and_res (s0 := s0) hl h hx trivial
    simp only [LOp.ext]; rw [zext_and]; exact r
  · have r := and_res (s0 := s0) hl h hx trivial
    simp only [LOp.ext]; rw [zext_and]; exact r
  · have r := and_res (s0 := s0) hl h hx trivial
    simp only [LOp.ext]; rw [zext_and]; exact r

/-! ## Table lookups -/

theorem mem_bitList : ∀ (l : List Word), (∀ x ∈ l, x = 0 ∨ x = 1) → l ∈ bitList l.length
  | [], _ => by simp [bitList]
  | x :: l, h => by
    simp only [bitList, List.length_cons, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false]
    refine ⟨l, mem_bitList l (fun y hy => h y (List.mem_cons_of_mem _ hy)), ?_⟩
    rcases h x (List.mem_cons_self ..) with rfl | rfl <;> simp

def bitsOf (v : Word) (ps : List Nat) : List Word := ps.map fun p => (v >>> p) &&& 1

theorem getLsbD_foldl_or {β : Type} (f : β → Word) (t : Nat) :
    ∀ (l : List β) (a : Word), (l.foldl (fun acc x => acc ||| f x) a).getLsbD t = (a.getLsbD t || l.any fun x => (f x).getLsbD t)
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.any_cons]
    rw [getLsbD_foldl_or f t l, BitVec.getLsbD_or, Bool.or_assoc]

theorem any_zip_self {β : Type} (f : Nat → β) (g : Nat × β → Bool) :
    ∀ (ps : List Nat), (ps.zip (ps.map f)).any g = ps.any fun p => g (p, f p)
  | [] => rfl
  | p :: ps => by simp only [List.map_cons, List.zip_cons_cons, List.any_cons, any_zip_self f g ps]

theorem bit_shift_one (v : Word) (p t : Nat) (ht : t < 64) :
    (((v >>> p) &&& 1) <<< p).getLsbD t = (decide (t = p) && v.getLsbD t) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases h : t = p
  · subst h; simp [ht]
  · simp only [h, decide_false, Bool.false_and]
    by_cases h2 : t < p
    · simp [h2]
    · have : t - p ≠ 0 := by omega
      simp [BitVec.getLsbD_one, this]

theorem assemble_bits (v m : Word) (hv : v &&& ~~~m = 0) : assemble (posOf m) (bitsOf v (posOf m)) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro t ht
  have hz := (mask_iff v m).1 hv
  simp only [assemble, bitsOf]
  rw [getLsbD_foldl_or (fun pb : Nat × Word => pb.2 <<< pb.1) t, any_zip_self]
  simp only [bit_shift_one v _ t ht, show (0 : Word).getLsbD t = false from by simp, Bool.false_or]
  cases hvt : v.getLsbD t
  · simp
  · rw [List.any_eq_true]
    exact ⟨t, by simp [posOf, ht, hz t hvt], by simp⟩

section block
variable {inp : List Word}

theorem bits_res {b : B} (hl : inp.length = b.nin) {r : Nat} (hr : r < (b.vals inp).length) :
    ∀ ps : List Nat, b.Ext (b.bits r ps).1 ∧ (∀ q ∈ (b.bits r ps).2, q < ((b.bits r ps).1.vals inp).length) ∧
      (b.bits r ps).2.map (fun q => ((b.bits r ps).1.vals inp).getD q 0) = bitsOf ((b.vals inp).getD r 0) ps ∧
      ∀ j < (b.vals inp).length, ((b.bits r ps).1.vals inp).getD j 0 = (b.vals inp).getD j 0
  | [] => ⟨B.Ext.refl _, by simp [B.bits], by simp [B.bits, bitsOf], fun _ _ => rfl⟩
  | p :: ps => by
    simp only [B.bits]
    generalize hP1 : b.push (.lin 0 [(r, .shr p)]) = P1
    obtain ⟨a1, a2, a3, a4, a5⟩ := hP1 ▸ push_spec hl (.lin 0 [(r, .shr p)])
    generalize hP2 : P1.1.push (.andc P1.2 1) = P2
    obtain ⟨c1, c2, c3, c4, c5⟩ := hP2 ▸ push_spec a2 (.andc P1.2 1)
    have l1 : (P1.1.vals inp).length = (b.vals inp).length + 1 := by rw [← hP1]; exact push_len _
    have l2 : (P2.1.vals inp).length = (P1.1.vals inp).length + 1 := by rw [← hP2]; exact push_len _
    have vq : (P2.1.vals inp).getD P2.2 0 = ((b.vals inp).getD r 0 >>> p) &&& 1 := by
      rw [c4]; simp only [evalOp]; rw [a4]; simp [evalOp, linVal, Sh.eval]
    have vr : (P2.1.vals inp).getD r 0 = (b.vals inp).getD r 0 := by rw [c5 r (by omega), a5 r hr]
    obtain ⟨i1, i2, i3, i4⟩ := bits_res (b := P2.1) (r := r) c2 (by omega) ps
    refine ⟨a1.trans (c1.trans i1), fun q hq => ?_, ?_, fun j hj => ?_⟩
    · simp only [List.mem_cons] at hq
      rcases hq with rfl | hq
      · obtain ⟨t, ht⟩ := i1.vals (inp := inp); rw [ht]; simp; omega
      · exact i2 q hq
    · simp only [List.map_cons, bitsOf] at i3 ⊢
      rw [i4 _ c3, vq, i3, vr]
    · rw [i4 j (by omega), c5 j (by omega), a5 j hj]

theorem block_res {b : B} (hl : inp.length = b.nin) {ins : List Nat} {ops : List AOp}
    (hins : ∀ i ∈ ins, i < (b.vals inp).length) (hwf : OpsWF ins.length ops) (hne : ops ≠ []) :
    b.Ext (b.block ins ops).1 ∧ (b.block ins ops).2 < ((b.block ins ops).1.vals inp).length ∧
      ((b.block ins ops).1.vals inp).getD (b.block ins ops).2 0 =
        (evalOps (ins.map fun i => (b.vals inp).getD i 0) ops).getD (ins.length + ops.length - 1) 0 := by
  have hv : (b.block ins ops).1.vals inp =
      b.vals inp ++ (evalOps (ins.map fun i => (b.vals inp).getD i 0) ops).drop ins.length := by
    simp only [B.block, B.vals, Array.toList_append, List.toList_toArray, evalOps_append]
    have := evalOps_relocate (vs := evalOps inp b.ops.toList) hins ops [] (by simpa using hwf)
    simp only [List.append_nil] at this
    rw [show b.nin + b.ops.size = (evalOps inp b.ops.toList).length by
      rw [evalOps_length, hl, Array.length_toList]]
    exact this
  have hlen : ops.length ≥ 1 := by cases ops <;> simp_all
  have hL : (b.vals inp).length = b.nin + b.ops.size := B.vals_length hl
  refine ⟨⟨rfl, relocate ins (b.nin + b.ops.size) ops, by simp [B.block]⟩, ?_, ?_⟩
  · rw [hv]; simp only [List.length_append, List.length_drop, evalOps_length, List.length_map, B.block]; omega
  · rw [hv]; simp only [B.block]
    rw [getD_append_len' (by omega), getD_drop]
    congr 1; omega
where
  getD_append_len' {vs t : List Word} {i : Nat} (h : vs.length ≤ i) : (vs ++ t).getD i 0 = t.getD (i - vs.length) 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right h, ← List.getD_eq_getElem?_getD]

end block

end RvLift.Arx
