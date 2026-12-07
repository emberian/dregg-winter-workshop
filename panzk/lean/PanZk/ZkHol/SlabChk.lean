import Dsig.Compiler.SlabCircuit

/-!
# Semantic checks over a `SlabCircuit` word trace

A small check language between the zkHOL proof-DAG checker and `SlabCircuit` rows. A check
talks about *values* (`HV`): a bit field `[s, s+k)` of a witness word, or a constant. Each check
compiles to a few `SlabAndRow`s and `ShoutReadRow`s using exactly `Chk.auxN` private auxiliary
words (at most three: a mask word per bit-field operand that needs one, and a carry word), and
`Chk.compile_sound` proves that satisfying the rows makes the check's meaning (`Chk.Sem`) true.
`compileAll_sound` lifts this to a list of checks laid out one after another, each check taking
only the auxiliary words it uses.

Every comparison goes through one gadget, the carry word of a 64-bit addition
(`carryRow`, `carry_spec`): `x < y` is the absence of a carry out of `x + ¬y + 1`, `x ≠ y` the
carry out of `(x ⊕ y) + (2⁶⁴ - 1)`, and `z = x + c` the sum word. `lt128` chains two carry
words for a lexicographic comparison of 128-bit keys.
-/

namespace PanZk.ZkHol.Slab

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Linear forms -/

theorem foldl_xor_init (g : Nat × SlabShiftOp → BitVec 64) :
    ∀ (l : List (Nat × SlabShiftOp)) (a : BitVec 64),
      l.foldl (fun acc t => acc ^^^ g t) a = a ^^^ l.foldl (fun acc t => acc ^^^ g t) 0#64
  | [], a => by simp
  | t :: l, a => by
    simp only [List.foldl_cons]
    rw [foldl_xor_init g l (a ^^^ g t), foldl_xor_init g l (0#64 ^^^ g t)]
    simp [BitVec.xor_assoc]

theorem SlabLin.eval_split (x : SlabLin) (w : Nat → BitVec 64) :
    x.eval w = x.constWord ^^^ x.terms.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64 := by
  unfold SlabLin.eval
  exact foldl_xor_init _ _ _

theorem SlabLin.eval_xor (x y : SlabLin) (w : Nat → BitVec 64) :
    (x.xor y).eval w = x.eval w ^^^ y.eval w := by
  rw [SlabLin.eval_split, SlabLin.eval_split x, SlabLin.eval_split y]
  simp only [SlabLin.xor, List.foldl_append]
  rw [foldl_xor_init _ y.terms]
  ac_rfl

@[simp] theorem SlabLin.eval_word (i : Nat) (w : Nat → BitVec 64) :
    (SlabLin.word i).eval w = w i := by
  simp [SlabLin.eval, SlabLin.word, SlabShiftOp.eval]

@[simp] theorem SlabLin.eval_shift (i : Nat) (op : SlabShiftOp) (w : Nat → BitVec 64) :
    (SlabLin.shift i op).eval w = op.eval (w i) := by
  simp [SlabLin.eval, SlabLin.shift]

@[simp] theorem SlabLin.eval_const (c : BitVec 64) (w : Nat → BitVec 64) :
    (SlabLin.const c).eval w = c := by
  simp [SlabLin.eval, SlabLin.const]

@[simp] theorem SlabLin.eval_zero (w : Nat → BitVec 64) : SlabLin.zero.eval w = 0#64 := by
  simp [SlabLin.eval, SlabLin.zero]

@[simp] theorem SlabLin.eval_not (x : SlabLin) (w : Nat → BitVec 64) :
    x.not.eval w = ~~~ x.eval w := by
  rw [SlabLin.eval_split, SlabLin.eval_split x]
  simp only [SlabLin.not]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not, hi, decide_true]
  cases x.constWord.getLsbD i <;> simp

@[simp] theorem SlabLin.eval_xor' (x y : SlabLin) (w : Nat → BitVec 64) :
    (x.xor y).eval w = x.eval w ^^^ y.eval w := SlabLin.eval_xor x y w

theorem srl_eval (s : Nat) (hs : s < 64) (x : BitVec 64) :
    (SlabShiftOp.srl (UInt8.ofNat s)).eval x = x >>> s := by
  have : (UInt8.ofNat s).toNat = s := by
    simp; omega
  simp [SlabShiftOp.eval, this]; omega

@[simp] theorem srl63_eval (x : BitVec 64) : (SlabShiftOp.srl 63).eval x = x >>> 63 := by
  simp [SlabShiftOp.eval]

theorem sll1_eval (x : BitVec 64) : (SlabShiftOp.sll 1).eval x = x <<< 1 := by
  simp [SlabShiftOp.eval]

/-! ## Values -/

/-- A value: bits `[s, s + k)` of witness word `i`, or a constant. -/
inductive HV where
  | f (i s k : Nat)
  | cst (v : Nat)
  deriving DecidableEq, Repr, Inhabited

def HV.val (w : Nat → BitVec 64) : HV → Nat
  | .f i s k => (w i).toNat / 2 ^ s % 2 ^ k
  | .cst v => v

@[simp] theorem HV.val_f (w : Nat → BitVec 64) (i s k : Nat) :
    (HV.f i s k).val w = (w i).toNat / 2 ^ s % 2 ^ k := rfl

@[simp] theorem HV.val_cst (w : Nat → BitVec 64) (v : Nat) : (HV.cst v).val w = v := rfl

theorem HV.val_f_lt (w : Nat → BitVec 64) (i s k : Nat) : (HV.f i s k).val w < 2 ^ k :=
  Nat.mod_lt _ (Nat.two_pow_pos k)

def maskW (k : Nat) : BitVec 64 := BitVec.ofNat 64 (2 ^ k - 1)

/-- The unsatisfiable row `0 = 1`. -/
def failRow : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, SlabLin.const 1#64⟩

/-- `x = y` on 64 bits. -/
def eqRow (x y : SlabLin) : SlabAndRow := ⟨SlabLin.zero, SlabLin.zero, x.xor y⟩

/-- Rows and a linear form whose value is exactly `x` (an extra word `e` when a mask is needed). -/
def HV.exact (x : HV) (e : Nat) : List SlabAndRow × SlabLin :=
  match x with
  | .f i s k =>
    if 64 ≤ s then ([], SlabLin.zero)
    else if 64 ≤ s + k then ([], SlabLin.shift i (.srl (UInt8.ofNat s)))
    else ([⟨SlabLin.shift i (.srl (UInt8.ofNat s)), SlabLin.const (maskW k), SlabLin.word e⟩],
      SlabLin.word e)
  | .cst v => if v < 2 ^ 64 then ([], SlabLin.const (BitVec.ofNat 64 v)) else ([failRow], SlabLin.zero)

/-- Auxiliary words `HV.exact` uses: one for a masked bit field, none otherwise. -/
def HV.auxW : HV → Nat
  | .f _ s k => if 64 ≤ s then 0 else if 64 ≤ s + k then 0 else 1
  | .cst _ => 0

theorem failRow_unsat (w : Nat → BitVec 64) : ¬ failRow.Sat w := by
  simp [failRow, SlabAndRow.Sat]

theorem eqRow_sat {x y : SlabLin} {w : Nat → BitVec 64} (h : (eqRow x y).Sat w) :
    x.eval w = y.eval w := by
  simp only [eqRow, SlabAndRow.Sat, SlabLin.eval_zero, BitVec.and_self, BitVec.zero_xor,
    SlabLin.eval_xor] at h
  have := congrArg (· ^^^ y.eval w) h
  simpa [BitVec.xor_assoc] using this

theorem toNat_and_mask (x : BitVec 64) (k : Nat) (hk : k < 64) :
    (x &&& maskW k).toNat = x.toNat % 2 ^ k := by
  have h1 : 2 ^ k - 1 < 2 ^ 64 := by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  simp only [maskW, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1]
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem HV.exact_sound (x : HV) (e : Nat) (w : Nat → BitVec 64)
    (h : ∀ r ∈ (x.exact e).1, r.Sat w) : ((x.exact e).2.eval w).toNat = x.val w := by
  cases x with
  | f i s k =>
    have hlt := (w i).isLt
    by_cases h1 : 64 ≤ s
    · simp only [HV.exact, h1, ite_true, SlabLin.eval_zero, BitVec.toNat_zero, HV.val_f]
      have : (w i).toNat / 2 ^ s = 0 := by
        apply Nat.div_eq_of_lt
        exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h1)
      simp [this]
    · by_cases h2 : 64 ≤ s + k
      · simp only [HV.exact, h1, h2, ite_true, ite_false, SlabLin.eval_shift, srl_eval s (by omega),
          BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, HV.val_f]
        symm
        apply Nat.mod_eq_of_lt
        have : (w i).toNat < 2 ^ s * 2 ^ k := by
          rw [← Nat.pow_add]
          exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h2)
        exact Nat.div_lt_of_lt_mul this
      · simp only [HV.exact, h1, h2, ite_false] at h ⊢
        have hr := h _ (List.mem_singleton_self _)
        simp only [SlabAndRow.Sat, SlabLin.eval_shift, SlabLin.eval_const, SlabLin.eval_word,
          srl_eval s (by omega)] at hr
        have he : w e = (w i >>> s) &&& maskW k := by
          have := congrArg (· ^^^ w e) hr
          simpa [BitVec.xor_assoc] using this.symm
        simp only [SlabLin.eval_word, he, toNat_and_mask _ k (by omega), BitVec.toNat_ushiftRight,
          Nat.shiftRight_eq_div_pow, HV.val_f]
  | cst v =>
    by_cases hv : v < 2 ^ 64
    · simp only [HV.exact, hv, ite_true, SlabLin.eval_const, BitVec.toNat_ofNat, HV.val_cst]
      exact Nat.mod_eq_of_lt hv
    · simp only [HV.exact, hv, ite_false, List.mem_singleton, forall_eq] at h
      exact absurd h (failRow_unsat w)

theorem HV.exact_rows_len (x : HV) (e : Nat) : (x.exact e).1.length ≤ 1 := by
  cases x <;> simp only [HV.exact] <;> split <;> (try split) <;> simp

/-! ## The carry gadget -/

/-- `c` holds the carries of `a + b + cin` (`cin` a word that is `0` or `1`):
`(a ⊕ L) ∧ (b ⊕ L) = c ⊕ L` with `L = (c ≪ 1) ⊕ cin`. -/
def carryRow (a b cin : SlabLin) (c : Nat) : SlabAndRow :=
  let L := (SlabLin.shift c (.sll 1)).xor cin
  ⟨a.xor L, b.xor L, (SlabLin.word c).xor L⟩

/-- `L = (c ≪ 1) ⊕ cin`, the carry into each bit. -/
def carryIn (c cin : SlabLin) : SlabLin := c.xor cin

theorem bool_maj (a b c l : Bool) (h : (((a ^^ l) && (b ^^ l)) ^^ (c ^^ l)) = false) :
    c = Bool.atLeastTwo a b l := by
  revert h; cases a <;> cases b <;> cases c <;> cases l <;> decide

theorem carry_bits {A B C ci : BitVec 64} (hci : ∀ i, 0 < i → ci.getLsbD i = false)
    (h : ((A ^^^ ((C <<< 1) ^^^ ci)) &&& (B ^^^ ((C <<< 1) ^^^ ci))) ^^^
      (C ^^^ ((C <<< 1) ^^^ ci)) = 0#64) :
    ∀ i, i < 64 → C.getLsbD i = BitVec.carry (i + 1) A B (ci.getLsbD 0) := by
  have key : ∀ i, i < 64 →
      (((A.getLsbD i ^^ ((C <<< 1) ^^^ ci).getLsbD i) && (B.getLsbD i ^^ ((C <<< 1) ^^^ ci).getLsbD i)) ^^
        (C.getLsbD i ^^ ((C <<< 1) ^^^ ci).getLsbD i)) = false := by
    intro i hi
    have := congrArg (fun x => BitVec.getLsbD x i) h
    simpa only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
  have hL0 : ((C <<< 1) ^^^ ci).getLsbD 0 = ci.getLsbD 0 := by
    simp
  have hLs : ∀ n, n + 1 < 64 → ((C <<< 1) ^^^ ci).getLsbD (n + 1) = C.getLsbD n := by
    intro n hn
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, hci (n + 1) (by omega),
      decide_eq_true hn, decide_eq_false (show ¬ n + 1 < 1 by omega)]
    simp
  intro i
  induction i with
  | zero =>
    intro _
    have hb := key 0 (by decide)
    rw [hL0] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ, BitVec.carry_zero]
  | succ n ih =>
    intro hn
    have hb := key (n + 1) hn
    rw [hLs n hn, ih (by omega)] at hb
    rw [bool_maj _ _ _ _ hb, BitVec.carry_succ (n + 1)]

theorem carry_spec {A B C ci : BitVec 64} (hci : ∀ i, 0 < i → ci.getLsbD i = false)
    (h : ((A ^^^ ((C <<< 1) ^^^ ci)) &&& (B ^^^ ((C <<< 1) ^^^ ci))) ^^^
      (C ^^^ ((C <<< 1) ^^^ ci)) = 0#64) :
    (C >>> 63).toNat = (if 2 ^ 64 ≤ A.toNat + B.toNat + (ci.getLsbD 0).toNat then 1 else 0) ∧
    (A ^^^ B ^^^ ((C <<< 1) ^^^ ci)).toNat =
      (A.toNat + B.toNat + (ci.getLsbD 0).toNat) % 2 ^ 64 := by
  have hb := carry_bits hci h
  constructor
  · have h63 := hb 63 (by decide)
    rw [BitVec.carry, Nat.mod_eq_of_lt A.isLt, Nat.mod_eq_of_lt B.isLt] at h63
    have hc : (C >>> 63).toNat = (C.getLsbD 63).toNat := by
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.getLsbD,
        Nat.testBit_eq_decide_div_mod_eq]
      have := C.isLt
      have : C.toNat / 2 ^ 63 < 2 := by omega
      by_cases hh : C.toNat / 2 ^ 63 % 2 = 1 <;> simp [hh] <;> omega
    rw [hc, h63, show (2 : Nat) ^ (63 + 1) = 2 ^ 64 from rfl]
    by_cases hh : 2 ^ 64 ≤ A.toNat + B.toNat + (ci.getLsbD 0).toNat
    · have hd : (A.toNat + B.toNat + (ci.getLsbD 0).toNat ≥ 2 ^ 64) := hh
      simp only [hd, decide_true, Bool.toNat_true, ite_true]
    · have hd : ¬ (A.toNat + B.toNat + (ci.getLsbD 0).toNat ≥ 2 ^ 64) := hh
      simp only [hd, decide_false, Bool.toNat_false, ite_false]
  · have hsum : A ^^^ B ^^^ ((C <<< 1) ^^^ ci) =
        A + B + BitVec.setWidth 64 (BitVec.ofBool (ci.getLsbD 0)) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_add_add_bool hi]
      simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
      cases i with
      | zero =>
        simp [BitVec.carry_zero]
      | succ n =>
        simp only [hci (n + 1) (by omega), Bool.xor_false]
        have h1 : decide (n + 1 < 64) = true := by simp; omega
        simp only [h1, Bool.true_and, Nat.add_sub_cancel,
          show (!decide (n + 1 < 1)) = true from by simp]
        rw [hb n (by omega), Bool.xor_assoc]
    rw [hsum, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool]
    have : (ci.getLsbD 0).toNat % 2 ^ 64 = (ci.getLsbD 0).toNat := by
      cases ci.getLsbD 0 <;> simp
    rw [this]
    omega

theorem carryRow_spec {a b cin : SlabLin} {c : Nat} {w : Nat → BitVec 64}
    (hci : ∀ i, 0 < i → (cin.eval w).getLsbD i = false) (h : (carryRow a b cin c).Sat w) :
    (w c >>> 63).toNat =
        (if 2 ^ 64 ≤ (a.eval w).toNat + (b.eval w).toNat + ((cin.eval w).getLsbD 0).toNat
          then 1 else 0) ∧
    (a.eval w ^^^ b.eval w ^^^ ((w c <<< 1) ^^^ cin.eval w)).toNat =
      ((a.eval w).toNat + (b.eval w).toNat + ((cin.eval w).getLsbD 0).toNat) % 2 ^ 64 := by
  simp only [carryRow, SlabAndRow.Sat, SlabLin.eval_xor, SlabLin.eval_shift, SlabLin.eval_word,
    sll1_eval] at h
  exact carry_spec hci h

theorem const_bits (v : Nat) (hv : v < 2) :
    ∀ i, 0 < i → (BitVec.ofNat 64 v).getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD_ofNat]
  have : v.testBit i = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have : v / 2 ^ i = 0 := Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hv (by
        have := Nat.pow_le_pow_right (show 0 < 2 by decide) hi
        simpa using this))
    simp [this]
  simp [this]

theorem const_bit0 (v : Nat) (hv : v < 2) : ((BitVec.ofNat 64 v).getLsbD 0).toNat = v := by
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

theorem srl63_bits (x : BitVec 64) : ∀ i, 0 < i → (x >>> 63).getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  exact BitVec.getLsbD_of_ge x (63 + i) (by omega)

theorem bit0_of_lt2 (y : BitVec 64) (hy : y.toNat < 2) : (y.getLsbD 0).toNat = y.toNat := by
  rw [BitVec.getLsbD, Nat.testBit_zero]
  rcases (show y.toNat = 0 ∨ y.toNat = 1 by omega) with h | h <;> simp [h]

theorem srl63_bit0 (x : BitVec 64) : ((x >>> 63).getLsbD 0).toNat = (x >>> 63).toNat := by
  apply bit0_of_lt2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have := x.isLt
  omega

theorem hci_const (v : Nat) (hv : v < 2) (w : Nat → BitVec 64) :
    ∀ i, 0 < i → ((SlabLin.const (BitVec.ofNat 64 v)).eval w).getLsbD i = false := by
  intro i hi
  rw [SlabLin.eval_const]
  exact const_bits v hv i hi

/-- Check row: bit 63 of word `c` is `v`. -/
def bitRow (c : Nat) (v : Nat) : SlabAndRow :=
  ⟨SlabLin.shift c (.srl 63), SlabLin.const (BitVec.allOnes 64), SlabLin.const (BitVec.ofNat 64 v)⟩

theorem bitRow_sat {c v : Nat} {w : Nat → BitVec 64} (hv : v < 2) (h : (bitRow c v).Sat w) :
    (w c >>> 63).toNat = v := by
  simp only [bitRow, SlabAndRow.Sat, SlabLin.eval_shift, SlabLin.eval_const,
    BitVec.and_allOnes] at h
  have h63 : (SlabShiftOp.srl 63).eval (w c) = w c >>> 63 := srl_eval 63 (by decide) (w c)
  rw [h63] at h
  have := congrArg (· ^^^ BitVec.ofNat 64 v) h
  simp only [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.zero_xor] at this
  rw [this, BitVec.toNat_ofNat]
  omega

/-! ## Checks -/

/-- One check. Values compared by `eq`, `ne`, `lt`, `le` are exact naturals. -/
inductive Chk where
  | eq (x y : HV)
  | ne (x y : HV)
  | lt (x y : HV)
  | le (x y : HV)
  /-- `z = (x + c) mod 2⁶⁴`. -/
  | add (x : HV) (c : Nat) (z : HV)
  /-- Word `d` is `a ∧ b`. -/
  | andc (d : Nat) (a b : SlabLin)
  /-- Words `vals` are the entry of table `tab` at address `addr`. -/
  | read (tab : Nat) (addr : HV) (vals : List Nat)
  /-- The 128-bit key `(a0, a1)` is below `(b0, b1)`. -/
  | lt128 (a0 a1 b0 b1 : Nat)
  | fail
  deriving Repr, Inhabited

def Chk.Sem (tables : List ShoutTableDecl) (w : Nat → BitVec 64) : Chk → Prop
  | .eq x y => x.val w = y.val w
  | .ne x y => x.val w ≠ y.val w
  | .lt x y => x.val w < y.val w
  | .le x y => x.val w ≤ y.val w
  | .add x c z => z.val w = (x.val w + c) % 2 ^ 64
  | .andc d a b => w d = a.eval w &&& b.eval w
  | .read t addr vals => ∃ decl, tables[t]? = some decl ∧ vals.length = decl.tupleWords ∧
      addr.val w < 2 ^ decl.addrBits ∧
      ∀ (j : Nat) (hj : j < vals.length), w (vals[j]'hj) = decl.entryWord w (addr.val w) j
  | .lt128 a0 a1 b0 b1 =>
      (w a0).toNat * 2 ^ 64 + (w a1).toNat < (w b0).toNat * 2 ^ 64 + (w b1).toNat
  | .fail => False

/-- Auxiliary words a check uses: the mask words of its operands, then a carry word. -/
def Chk.auxN : Chk → Nat
  | .eq x y => x.auxW + y.auxW
  | .ne x y | .lt x y | .le x y => x.auxW + y.auxW + 1
  | .add x _ z => x.auxW + z.auxW + 1
  | .andc _ _ _ => 0
  | .read _ addr _ => addr.auxW
  | .lt128 _ _ _ _ => 2
  | .fail => 0

/-- The rows of a check, with auxiliary words `e … e + auxN - 1`: the first operand's mask word
(if any) at `e`, the second's after it, the carry word last. -/
def Chk.compile (c : Chk) (e : Nat) : List SlabAndRow × List ShoutReadRow :=
  match c with
  | .eq x y =>
    let (r1, X) := x.exact e
    let (r2, Y) := y.exact (e + x.auxW)
    (r1 ++ r2 ++ [eqRow X Y], [])
  | .ne x y =>
    let (r1, X) := x.exact e
    let (r2, Y) := y.exact (e + x.auxW)
    let cw := e + x.auxW + y.auxW
    (r1 ++ r2 ++ [carryRow (X.xor Y) (SlabLin.const (BitVec.allOnes 64)) (SlabLin.const 0#64) cw,
      bitRow cw 1], [])
  | .lt x y =>
    let (r1, X) := x.exact e
    let (r2, Y) := y.exact (e + x.auxW)
    let cw := e + x.auxW + y.auxW
    (r1 ++ r2 ++ [carryRow X Y.not (SlabLin.const 1#64) cw, bitRow cw 0], [])
  | .le x y =>
    let (r1, X) := x.exact e
    let (r2, Y) := y.exact (e + x.auxW)
    let cw := e + x.auxW + y.auxW
    (r1 ++ r2 ++ [carryRow Y X.not (SlabLin.const 1#64) cw, bitRow cw 1], [])
  | .add x c z =>
    let (r1, X) := x.exact e
    let (r2, Z) := z.exact (e + x.auxW)
    let cw := e + x.auxW + z.auxW
    let K := SlabLin.const (BitVec.ofNat 64 c)
    let L := (SlabLin.shift cw (.sll 1)).xor (SlabLin.const 0#64)
    (r1 ++ r2 ++ [carryRow X K (SlabLin.const 0#64) cw, eqRow ((X.xor K).xor L) Z], [])
  | .andc d a b => ([⟨a, b, SlabLin.word d⟩], [])
  | .read t addr vals =>
    let (r1, A) := addr.exact e
    (r1, [⟨t, A, vals.map SlabLin.word⟩])
  | .lt128 a0 a1 b0 b1 =>
    ([carryRow (SlabLin.word a1) (SlabLin.word b1).not (SlabLin.const 1#64) e,
      carryRow (SlabLin.word a0) (SlabLin.word b0).not (SlabLin.shift e (.srl 63)) (e + 1),
      bitRow (e + 1) 0], [])
  | .fail => ([failRow], [])

/-- Two exact values compared through the carry gadget. -/
theorem lt_of_carry {X Y : BitVec 64} {c : BitVec 64}
    (hc : (c >>> 63).toNat =
      (if 2 ^ 64 ≤ X.toNat + (~~~Y).toNat + 1 then 1 else 0)) :
    (c >>> 63).toNat = 0 ↔ X.toNat < Y.toNat := by
  rw [hc, BitVec.toNat_not]
  have := X.isLt; have := Y.isLt
  by_cases h : 2 ^ 64 ≤ X.toNat + (2 ^ 64 - 1 - Y.toNat) + 1 <;> simp [h] <;> omega

theorem Chk.compile_sound (c : Chk) (e : Nat) (tables : List ShoutTableDecl)
    (w : Nat → BitVec 64) (hr : ∀ r ∈ (c.compile e).1, r.Sat w)
    (hs : ∀ rd ∈ (c.compile e).2, rd.Sat tables w) : c.Sem tables w := by
  cases c with
  | eq x y =>
    simp only [Chk.compile, List.mem_append, List.mem_singleton] at hr
    have hx := HV.exact_sound x e w (fun r h => hr r (Or.inl (Or.inl h)))
    have hy := HV.exact_sound y (e + x.auxW) w (fun r h => hr r (Or.inl (Or.inr h)))
    have he := eqRow_sat (hr _ (Or.inr rfl))
    simp only [Chk.Sem]
    rw [← hx, ← hy, he]
  | ne x y =>
    simp only [Chk.compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    have hx := HV.exact_sound x e w (fun r h => hr r (Or.inl (Or.inl h)))
    have hy := HV.exact_sound y (e + x.auxW) w (fun r h => hr r (Or.inl (Or.inr h)))
    have hc := carryRow_spec (hci_const 0 (by decide) w) (hr _ (Or.inr (Or.inl rfl)))
    have hb := bitRow_sat (by decide) (hr _ (Or.inr (Or.inr rfl)))
    simp only [Chk.Sem]
    rw [← hx, ← hy]
    intro heq
    have hX : (x.exact e).2.eval w = (y.exact (e + x.auxW)).2.eval w := BitVec.eq_of_toNat_eq heq
    rw [hb] at hc
    simp only [SlabLin.eval_xor, SlabLin.eval_const, hX, BitVec.xor_self, BitVec.toNat_zero,
      BitVec.toNat_allOnes, const_bit0 0 (by decide)] at hc
    simp at hc
  | lt x y =>
    simp only [Chk.compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    have hx := HV.exact_sound x e w (fun r h => hr r (Or.inl (Or.inl h)))
    have hy := HV.exact_sound y (e + x.auxW) w (fun r h => hr r (Or.inl (Or.inr h)))
    have hc := carryRow_spec (hci_const 1 (by decide) w) (hr _ (Or.inr (Or.inl rfl)))
    have hb := bitRow_sat (by decide) (hr _ (Or.inr (Or.inr rfl)))
    simp only [SlabLin.eval_const, SlabLin.eval_not, const_bit0 1 (by decide)] at hc
    simp only [Chk.Sem]
    rw [← hx, ← hy]
    exact (lt_of_carry hc.1).mp hb
  | le x y =>
    simp only [Chk.compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    have hx := HV.exact_sound x e w (fun r h => hr r (Or.inl (Or.inl h)))
    have hy := HV.exact_sound y (e + x.auxW) w (fun r h => hr r (Or.inl (Or.inr h)))
    have hc := carryRow_spec (hci_const 1 (by decide) w) (hr _ (Or.inr (Or.inl rfl)))
    have hb := bitRow_sat (by decide) (hr _ (Or.inr (Or.inr rfl)))
    simp only [SlabLin.eval_const, SlabLin.eval_not, const_bit0 1 (by decide)] at hc
    simp only [Chk.Sem]
    rw [← hx, ← hy]
    have := lt_of_carry hc.1
    rw [hb] at this
    simp at this
    omega
  | add x c z =>
    simp only [Chk.compile, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hr
    have hx := HV.exact_sound x e w (fun r h => hr r (Or.inl (Or.inl h)))
    have hz := HV.exact_sound z (e + x.auxW) w (fun r h => hr r (Or.inl (Or.inr h)))
    have hc := carryRow_spec (hci_const 0 (by decide) w) (hr _ (Or.inr (Or.inl rfl)))
    have he := eqRow_sat (hr _ (Or.inr (Or.inr rfl)))
    simp only [SlabLin.eval_xor, SlabLin.eval_const, SlabLin.eval_shift, sll1_eval,
      const_bit0 0 (by decide), Nat.add_zero, BitVec.toNat_ofNat] at hc he
    simp only [Chk.Sem]
    rw [← hx, ← hz, ← he, hc.2]
    omega
  | andc d a b =>
    simp only [Chk.compile, List.mem_singleton, forall_eq, SlabAndRow.Sat,
      SlabLin.eval_word] at hr
    simp only [Chk.Sem]
    have := congrArg (· ^^^ w d) hr
    simpa [BitVec.xor_assoc] using this.symm
  | read t addr vals =>
    simp only [Chk.compile] at hr hs
    have ha := HV.exact_sound addr e w hr
    have hrd := hs _ (List.mem_singleton_self _)
    obtain ⟨decl, hd, hl, hb, hv⟩ := hrd
    simp only [List.length_map] at hl hv
    refine ⟨decl, hd, hl, ha ▸ hb, fun j hj => ?_⟩
    have := hv j hj
    simp only [List.getElem_map, SlabLin.eval_word] at this
    rw [this, ha]
  | lt128 a0 a1 b0 b1 =>
    simp only [Chk.compile, List.mem_cons, List.mem_nil_iff, or_false] at hr
    have hc1 := carryRow_spec (hci_const 1 (by decide) w) (hr _ (Or.inl rfl))
    have hc0 := carryRow_spec (w := w) (cin := SlabLin.shift e (.srl 63))
      (by simp only [SlabLin.eval_shift, srl63_eval]; exact srl63_bits (w e))
      (hr _ (Or.inr (Or.inl rfl)))
    have hb := bitRow_sat (by decide) (hr _ (Or.inr (Or.inr rfl)))
    simp only [SlabLin.eval_const, SlabLin.eval_not, SlabLin.eval_word,
      const_bit0 1 (by decide), SlabLin.eval_shift, srl63_eval, srl63_bit0,
      BitVec.toNat_not] at hc1 hc0
    rw [hc1.1, hb] at hc0
    obtain ⟨h0, _⟩ := hc0
    simp only [Chk.Sem]
    have := (w a0).isLt; have := (w a1).isLt; have := (w b0).isLt; have := (w b1).isLt
    split at h0 <;> split at h0 <;> omega
  | fail =>
    simp only [Chk.compile, List.mem_singleton, forall_eq] at hr
    exact absurd hr (failRow_unsat w)

/-! ## A list of checks -/

/-- Compile checks one after another; each check's auxiliary words follow the previous one's. -/
def compileAll : List Chk → Nat → List SlabAndRow × List ShoutReadRow
  | [], _ => ([], [])
  | c :: cs, e =>
    let p := c.compile e
    let q := compileAll cs (e + c.auxN)
    (p.1 ++ q.1, p.2 ++ q.2)

theorem compileAll_sound (tables : List ShoutTableDecl) (w : Nat → BitVec 64) :
    ∀ (cs : List Chk) (e : Nat), (∀ r ∈ (compileAll cs e).1, r.Sat w) →
      (∀ rd ∈ (compileAll cs e).2, rd.Sat tables w) → ∀ c ∈ cs, c.Sem tables w
  | [], _, _, _ => by simp
  | c :: cs, e, hr, hs => by
    simp only [compileAll, List.mem_append] at hr hs
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hc'
    · exact Chk.compile_sound c' e tables w (fun r h => hr r (Or.inl h)) (fun r h => hs r (Or.inl h))
    · exact compileAll_sound tables w cs (e + c.auxN) (fun r h => hr r (Or.inr h))
        (fun r h => hs r (Or.inr h)) c' hc'

/-- The circuit of a list of checks over `base` primary words and the given tables. -/
def chkCircuit (base : Nat) (tables : List ShoutTableDecl) (cs : List Chk) : SlabCircuit :=
  let p := compileAll cs base
  { numWords := base + (cs.map Chk.auxN).sum
    pubIoWords := []
    andRows := p.1
    shoutTables := tables
    shoutReads := p.2 }

theorem chkCircuit_sound {base : Nat} {tables : List ShoutTableDecl} {cs : List Chk}
    {pubIo : List (BitVec 64)} {w : Nat → BitVec 64}
    (h : (chkCircuit base tables cs).Sat pubIo w) : ∀ c ∈ cs, c.Sem tables w := by
  obtain ⟨_, _, hand, _, hrd⟩ := h
  exact compileAll_sound tables w cs base hand hrd

end PanZk.ZkHol.Slab
