/-
# PanZk.ZkLean.SlabDsl — a verified row-program compiler onto `SlabCircuit`

A *row program* describes the local check of one entry of a witness-slice table: a list of reads
(table, address) and a list of alternative *kinds*, each a list of arithmetic atoms
(`=`, `≤`, `<`, `+`) over the entry's fields, the words returned by the reads and constants.
`compileProg` turns one program instance into `SlabAndRow`s, `SlabMul64Row`s and
`ShoutReadRow`s; `compileProg_sound` proves that if those rows are satisfied then every read
returned the addressed table entry and some kind has all of its atoms true over the naturals.

Gadgets:
* kind selectors `s_i` are forced into `{0, 2^64-1}` by `s = s >>>ₛ 63`, and their XOR to
  `2^64-1`, so at least one selector is all-ones;
* an atom of kind `i` is gated by `s_i`: equality is `s_i &&& (a ^^^ b) = 0`;
* `a + b = c` (`a b c < 2^32`) is one 64×64 multiplication
  `((a <<< 32) ^^^ b) · (2^32 + 1) = ((c <<< 32) ^^^ b) + 2^64 · a` plus range checks
  `x · 2^32 = (x <<< 32) + 2^64 · 0`; `≤` and `<` add one or two witness differences and gate
  only the final equality, so unselected kinds remain satisfiable.
-/
import Dsig.Compiler.SlabCircuit

namespace PanZk.ZkLean.Slab

open Dsig.Compiler.SlabCircuit

set_option autoImplicit false

/-! ## Linear forms -/

theorem foldl_xor_eq (w : Nat → BitVec 64) : ∀ (l : List (Nat × SlabShiftOp)) (c : BitVec 64),
    l.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) c =
      c ^^^ l.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64
  | [], c => by simp
  | t :: l, c => by
      simp only [List.foldl_cons]
      rw [foldl_xor_eq w l (c ^^^ _), foldl_xor_eq w l (0#64 ^^^ _)]
      simp [BitVec.xor_assoc]

theorem eval_xor (x y : SlabLin) (w : Nat → BitVec 64) :
    (x.xor y).eval w = x.eval w ^^^ y.eval w := by
  unfold SlabLin.xor SlabLin.eval
  simp only [List.foldl_append]
  rw [foldl_xor_eq w y.terms, foldl_xor_eq w x.terms (x.constWord ^^^ y.constWord),
    foldl_xor_eq w x.terms x.constWord, foldl_xor_eq w y.terms y.constWord]
  generalize x.constWord = a
  generalize y.constWord = b
  generalize List.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64 x.terms = X
  generalize List.foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64 y.terms = Y
  rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_assoc, ← BitVec.xor_assoc b X Y,
    BitVec.xor_comm b X, BitVec.xor_assoc X b Y]

@[simp] theorem eval_const (c : BitVec 64) (w : Nat → BitVec 64) : (SlabLin.const c).eval w = c := by
  simp [SlabLin.const, SlabLin.eval]

@[simp] theorem eval_zero (w : Nat → BitVec 64) : SlabLin.zero.eval w = 0#64 := by
  simp [SlabLin.zero, SlabLin.eval]

@[simp] theorem eval_word (i : Nat) (w : Nat → BitVec 64) : (SlabLin.word i).eval w = w i := by
  simp [SlabLin.word, SlabLin.eval, SlabShiftOp.eval]

@[simp] theorem eval_shift (i : Nat) (op : SlabShiftOp) (w : Nat → BitVec 64) :
    (SlabLin.shift i op).eval w = op.eval (w i) := by
  simp [SlabLin.shift, SlabLin.eval]

/-! ## Operands -/

/-- A resolved operand: a witness word or a constant. -/
inductive Op where
  | word (i : Nat)
  | const (n : Nat)
  deriving DecidableEq, Repr, Inhabited

def Op.lin : Op → SlabLin
  | .word i => SlabLin.word i
  | .const n => SlabLin.const (BitVec.ofNat 64 n)

/-- The operand shifted left by 32 bits. -/
def Op.shl : Op → SlabLin
  | .word i => SlabLin.shift i (.sll 32)
  | .const n => SlabLin.const (BitVec.ofNat 64 n <<< 32)

def Op.val (w : Nat → BitVec 64) (o : Op) : Nat := (o.lin.eval w).toNat

theorem Op.eval_shl (o : Op) (w : Nat → BitVec 64) : o.shl.eval w = o.lin.eval w <<< 32 := by
  cases o <;> simp [Op.shl, Op.lin, SlabShiftOp.eval]

@[simp] theorem Op.val_const (n : Nat) (w : Nat → BitVec 64) : (Op.const n).val w = n % 2 ^ 64 := by
  simp [Op.val, Op.lin]

@[simp] theorem Op.val_word (i : Nat) (w : Nat → BitVec 64) : (Op.word i).val w = (w i).toNat := by
  simp [Op.val, Op.lin]

/-! ## Gadgets -/

def kLin (n : Nat) : SlabLin := SlabLin.const (BitVec.ofNat 64 n)

/-- Bits `32 … 63`. -/
def hiMask : BitVec 64 := BitVec.allOnes 64 <<< 32

/-- `x < 2^32`: `x &&& hiMask = 0`. -/
def rcRow (o : Op) : SlabAndRow := ⟨o.lin, SlabLin.const hiMask, SlabLin.zero⟩

/-- `(a <<< 32) ^^^ b`. -/
def pack (a b : Op) : SlabLin := a.shl.xor b.lin

/-- `a + b = c` for `a b c < 2^32`: three range checks and one multiplication. -/
def addRows (a b c : Op) : List SlabAndRow × List SlabMul64Row :=
  ([rcRow a, rcRow b, rcRow c], [⟨pack a b, kLin (2 ^ 32 + 1), pack c b, a.lin⟩])

/-- `g = 2^64-1 → a = b`. -/
def eqRow (g : SlabLin) (a b : Op) : SlabAndRow := ⟨g, a.lin.xor b.lin, SlabLin.zero⟩

theorem two32p1_mod : (2 ^ 32 + 1 : Nat) % 2 ^ 64 = 2 ^ 32 + 1 := Nat.mod_eq_of_lt (by decide)

theorem rcRow_sound (o : Op) (w : Nat → BitVec 64) (h : (rcRow o).Sat w) : o.val w < 2 ^ 32 := by
  simp only [rcRow, SlabAndRow.Sat, eval_const, eval_zero, BitVec.xor_zero] at h
  unfold Op.val
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [BitVec.testBit_toNat]
  by_cases h64 : i < 64
  · have := congrArg (fun x => x.getLsbD i) h
    simp only [BitVec.getLsbD_and, hiMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_zero] at this
    simpa [h64, show ¬ i < 32 by omega, show i - 32 < 64 by omega] using this
  · exact BitVec.getLsbD_of_ge _ _ (by omega)

theorem pack_xor (a b : Nat) (hb : b < 2 ^ 32) : (2 ^ 32 * a) ^^^ b = 2 ^ 32 * a + b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.two_pow_add_eq_or_of_lt hb, Nat.testBit_or, Nat.testBit_two_pow_mul]
  by_cases hi : 32 ≤ i
  · have : b.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    simp [this]
  · simp [hi]

theorem pack_val (a b : Op) (w : Nat → BitVec 64) (ha : a.val w < 2 ^ 32) (hb : b.val w < 2 ^ 32) :
    ((pack a b).eval w).toNat = 2 ^ 32 * a.val w + b.val w := by
  unfold pack
  rw [eval_xor, Op.eval_shl, BitVec.toNat_xor, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  unfold Op.val at ha hb ⊢
  generalize (a.lin.eval w).toNat = x at ha ⊢
  generalize (b.lin.eval w).toNat = y at hb ⊢
  have : x * 2 ^ 32 % 2 ^ 64 = 2 ^ 32 * x := by
    rw [Nat.mod_eq_of_lt (by
      rw [show (64 : Nat) = 32 + 32 from rfl, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos 32))]
    exact Nat.mul_comm _ _
  rw [this]; exact pack_xor x y hb

theorem addRows_sound (a b c : Op) (w : Nat → BitVec 64) (hand : ∀ r ∈ (addRows a b c).1, r.Sat w)
    (hmul : ∀ r ∈ (addRows a b c).2, r.Sat w) :
    a.val w + b.val w = c.val w ∧ a.val w < 2 ^ 32 ∧ b.val w < 2 ^ 32 ∧ c.val w < 2 ^ 32 := by
  simp only [addRows, List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at hand hmul
  obtain ⟨hra, hrb, hrc⟩ := hand
  have ha := rcRow_sound a w hra
  have hb := rcRow_sound b w hrb
  have hc := rcRow_sound c w hrc
  refine ⟨?_, ha, hb, hc⟩
  simp only [SlabMul64Row.Sat] at hmul
  rw [pack_val a b w ha hb, pack_val c b w hc hb] at hmul
  have hk : (kLin (2 ^ 32 + 1)).eval w = BitVec.ofNat 64 (2 ^ 32 + 1) := by simp [kLin]
  rw [hk, BitVec.toNat_ofNat, two32p1_mod] at hmul
  change _ = _ + 2 ^ 64 * a.val w at hmul
  generalize a.val w = A at hmul ⊢
  generalize b.val w = B at hmul ⊢
  generalize c.val w = C at hmul ⊢
  simp only [Nat.add_mul, Nat.mul_add] at hmul
  omega

theorem eqRow_sound (g : SlabLin) (a b : Op) (w : Nat → BitVec 64) (h : (eqRow g a b).Sat w)
    (hg : g.eval w = BitVec.allOnes 64) : a.val w = b.val w := by
  simp only [eqRow, SlabAndRow.Sat, eval_xor, eval_zero, hg, BitVec.allOnes_and,
    BitVec.xor_zero] at h
  unfold Op.val
  rw [BitVec.xor_eq_zero_iff] at h
  rw [h]

/-! ## Selectors -/

/-- `s = s >>>ₛ 63`, i.e. `s ∈ {0, 2^64-1}`. -/
def boolRow (i : Nat) : SlabAndRow :=
  SlabAndRow.eqLin (SlabLin.word i) (SlabLin.shift i (.sar 63))

theorem boolRow_sound (i : Nat) (w : Nat → BitVec 64) (h : (boolRow i).Sat w) :
    w i = 0#64 ∨ w i = BitVec.allOnes 64 := by
  simp only [boolRow, SlabAndRow.eqLin, SlabAndRow.Sat, eval_zero, eval_xor, eval_word,
    eval_shift, SlabShiftOp.eval, BitVec.zero_and, BitVec.zero_xor] at h
  rw [BitVec.xor_eq_zero_iff] at h
  have hs : (min (UInt8.toNat 63) 63) = 63 := by decide
  rw [hs] at h
  generalize w i = s at h ⊢
  have hbit : ∀ j, j < 64 → s.getLsbD j = s.msb := by
    intro j hj
    have := congrArg (fun x => x.getLsbD j) h
    simp only [BitVec.getLsbD_sshiftRight] at this
    rw [this]
    by_cases hj0 : j = 0
    · subst hj0; simp [BitVec.msb_eq_getLsbD_last]
    · have : ¬ (63 + j < 64) := by omega
      simp [this, show ¬ (64 ≤ j) by omega]
  cases hm : s.msb
  · left
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [hbit j hj, hm]; simp
  · right
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [hbit j hj, hm, BitVec.getLsbD_allOnes]; simp [hj]

/-- XOR of the selector words. -/
def selSum (sels : List Nat) : SlabLin := ⟨0#64, sels.map (fun i => (i, SlabShiftOp.id))⟩

def oneRow (sels : List Nat) : SlabAndRow :=
  SlabAndRow.eqLin (selSum sels) (SlabLin.const (BitVec.allOnes 64))

theorem foldl_xor_zero (w : Nat → BitVec 64) : ∀ (sels : List Nat),
    (∀ i ∈ sels, w i = 0#64) →
    (sels.map (fun i => (i, SlabShiftOp.id))).foldl (fun acc t => acc ^^^ t.2.eval (w t.1)) 0#64 = 0#64
  | [], _ => rfl
  | i :: sels, h => by
      simp only [List.map_cons, List.foldl_cons]
      have hi := h i (by simp)
      simp only [SlabShiftOp.eval, hi, BitVec.xor_zero]
      exact foldl_xor_zero w sels (fun j hj => h j (by simp [hj]))

theorem oneRow_sound (sels : List Nat) (w : Nat → BitVec 64) (h : (oneRow sels).Sat w)
    (hb : ∀ i ∈ sels, w i = 0#64 ∨ w i = BitVec.allOnes 64) :
    ∃ i ∈ sels, w i = BitVec.allOnes 64 := by
  apply Classical.byContradiction
  intro hne
  have hz : ∀ i ∈ sels, w i = 0#64 := by
    intro i hi
    rcases hb i hi with h0 | h1
    · exact h0
    · exact absurd ⟨i, hi, h1⟩ hne
  simp only [oneRow, SlabAndRow.eqLin, SlabAndRow.Sat, eval_zero, eval_xor, eval_const,
    BitVec.zero_and, BitVec.zero_xor] at h
  simp only [selSum, SlabLin.eval] at h
  rw [foldl_xor_zero w sels hz] at h
  exact absurd h (by decide)

/-! ## Row programs -/

/-- A symbolic operand of a row program. -/
inductive Sym where
  /-- Field `j` of the entry being checked. -/
  | f (j : Nat)
  /-- Component `j` of the word tuple returned by read slot `k`. -/
  | rd (k j : Nat)
  /-- Free address word `k` (pinned by the atoms of the selected kind). -/
  | ra (k : Nat)
  | c (n : Nat)
  deriving DecidableEq, Repr, Inhabited

inductive Atom where
  | eq (a b : Sym)
  | le (a b : Sym)
  | lt (a b : Sym)
  | add (a b c : Sym)
  deriving DecidableEq, Repr, Inhabited

def Atom.holds (ρ : Sym → Nat) : Atom → Prop
  | .eq a b => ρ a = ρ b
  | .le a b => ρ a ≤ ρ b
  | .lt a b => ρ a < ρ b
  | .add a b c => ρ a + ρ b = ρ c

structure ReadSlot where
  table : Nat
  addr : Sym
  deriving DecidableEq, Repr, Inhabited

/-- The local check of one table entry. -/
structure Prog where
  reads : List ReadSlot
  nra : Nat
  /-- Atoms every instance satisfies, whichever kind is selected. -/
  common : List Atom
  kinds : List (List Atom)
  deriving Repr, Inhabited

/-- Tuple width of table `t`. -/
def twOf (tables : List ShoutTableDecl) (t : Nat) : Nat :=
  ((tables[t]?).map (·.tupleWords)).getD 0

/-- Temporary words an atom's gadget uses when compiled on its own (the common atoms). -/
def Atom.need : Atom → Nat
  | .eq _ _ => 0
  | .add _ _ _ => 1
  | .le _ _ => 2
  | .lt _ _ => 3

def atomsNeed (as : List Atom) : Nat := (as.map Atom.need).sum

/-- Gadget class: `0` lt, `1` le, `2` add, `3` none. -/
def Atom.cls : Atom → Nat
  | .lt _ _ => 0
  | .le _ _ => 1
  | .add _ _ _ => 2
  | .eq _ _ => 3

def cnt (τ : Nat) : List Atom → Nat
  | [] => 0
  | a :: as => (if a.cls = τ then 1 else 0) + cnt τ as

def maxOf (l : List Nat) : Nat := l.foldl max 0

theorem le_foldl_max : ∀ (l : List Nat) (x init : Nat), x ∈ l ∨ x ≤ init → x ≤ l.foldl max init
  | [], x, init, h => by simpa using h
  | y :: l, x, init, h => by
      simp only [List.foldl_cons]
      apply le_foldl_max l x (max init y)
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (Nat.le_max_right _ _)
        · exact .inl h
      · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

theorem le_maxOf {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ maxOf l := le_foldl_max l x 0 (.inl h)

/-- Shared gadget slots of class `τ`: as many as the most demanding kind. -/
def Prog.nslot (P : Prog) (τ : Nat) : Nat := maxOf (P.kinds.map (cnt τ))

def Prog.rdOff (tables : List ShoutTableDecl) (P : Prog) (k : Nat) : Nat :=
  ((P.reads.take k).map (fun s => twOf tables s.table)).sum

def Prog.rdTotal (tables : List ShoutTableDecl) (P : Prog) : Nat := P.rdOff tables P.reads.length

/-- Auxiliary words of one instance: selectors, the kind word, free addresses, read values,
temporaries of the common atoms, and the shared gadget slots (`lt`: 4 words, `le`, `add`: 3). -/
def Prog.auxWidth (tables : List ShoutTableDecl) (P : Prog) : Nat :=
  P.kinds.length + 1 + P.nra + P.rdTotal tables + atomsNeed P.common +
    P.nslot 0 * 4 + P.nslot 1 * 3 + P.nslot 2 * 3

/-- Where one instance lives: its entry's field words and its auxiliary words. -/
structure Place where
  field : Nat
  aux : Nat
  deriving DecidableEq, Repr, Inhabited

def Place.sel (pl : Place) (i : Nat) : Nat := pl.aux + i

def Place.base (P : Prog) (pl : Place) : Nat := pl.aux + P.kinds.length + 1

def Place.resolve (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : Sym → Op
  | .f j => .word (pl.field + j)
  | .rd k j => .word (pl.base P + P.nra + P.rdOff tables k + j)
  | .ra k => .word (pl.base P + k)
  | .c n => .const n

def Place.cbase (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : Nat :=
  pl.base P + P.nra + P.rdTotal tables

/-- Temporaries of common atom `m`. -/
def Place.temp (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (m t : Nat) : Op :=
  .word (pl.cbase tables P + atomsNeed (P.common.take m) + t)

/-- An operand location: a symbol, the kind word, or word `t` of gadget slot `m` of class `τ`. -/
inductive Loc where
  | s (x : Sym)
  | kap
  | slot (τ m t : Nat)
  deriving DecidableEq, Repr, Inhabited

def Place.loc (tables : List ShoutTableDecl) (P : Prog) (pl : Place) : Loc → Op
  | .s x => pl.resolve tables P x
  | .kap => .word (pl.aux + P.kinds.length)
  | .slot τ m t =>
    let b := pl.cbase tables P + atomsNeed P.common
    if τ = 0 then .word (b + m * 4 + t)
    else if τ = 1 then .word (b + P.nslot 0 * 4 + m * 3 + t)
    else .word (b + P.nslot 0 * 4 + P.nslot 1 * 3 + m * 3 + t)

/-- Rows of one atom compiled on its own (with private temporaries `T`), gated by `g`. -/
def atomRows (R : Sym → Op) (T : Nat → Op) (g : SlabLin) : Atom → List SlabAndRow × List SlabMul64Row
  | .eq a b => ([eqRow g (R a) (R b)], [])
  | .add a b c => (eqRow g (T 0) (R c) :: (addRows (R a) (R b) (T 0)).1, (addRows (R a) (R b) (T 0)).2)
  | .le a b => (eqRow g (T 1) (R b) :: (addRows (R a) (T 0) (T 1)).1, (addRows (R a) (T 0) (T 1)).2)
  | .lt a b => (eqRow g (T 2) (R b) :: (addRows (R a) (T 0) (T 1)).1 ++ (addRows (T 1) (.const 1) (T 2)).1,
      (addRows (R a) (T 0) (T 1)).2 ++ (addRows (T 1) (.const 1) (T 2)).2)

theorem atomRows_sound (R : Sym → Op) (T : Nat → Op) (g : SlabLin) (a : Atom) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (atomRows R T g a).1, r.Sat w) (hmul : ∀ r ∈ (atomRows R T g a).2, r.Sat w)
    (hg : g.eval w = BitVec.allOnes 64) : a.holds (fun s => (R s).val w) := by
  cases a with
  | eq x y =>
    simp only [atomRows, List.mem_singleton, forall_eq] at hand
    exact eqRow_sound g _ _ w hand hg
  | add x y z =>
    simp only [atomRows, List.mem_cons, forall_eq_or_imp] at hand
    have h1 := (addRows_sound _ _ _ w hand.2 hmul).1
    have h2 := eqRow_sound g _ _ w hand.1 hg
    simp only [Atom.holds]; omega
  | le x y =>
    simp only [atomRows, List.mem_cons, forall_eq_or_imp] at hand
    have h1 := (addRows_sound _ _ _ w hand.2 hmul).1
    have h2 := eqRow_sound g _ _ w hand.1 hg
    simp only [Atom.holds]; omega
  | lt x y =>
    simp only [atomRows, List.mem_cons, List.mem_append] at hand
    simp only [atomRows, List.mem_append] at hmul
    have h1 := (addRows_sound _ _ _ w (fun r hr => hand r (.inl (.inr hr))) (fun r hr => hmul r (.inl hr))).1
    have h2 := (addRows_sound _ _ _ w (fun r hr => hand r (.inr hr)) (fun r hr => hmul r (.inr hr))).1
    have h3 := eqRow_sound g _ _ w (hand _ (.inl (.inl rfl))) hg
    simp only [Op.val_const] at h2
    simp only [Atom.holds]; omega

/-! ### Kinds: equalities gated by selectors, comparisons through shared slots -/

/-- The equalities of a kind's atoms: an equation is itself; the `m`-th comparison or sum of a
class routes its operands into slot `m` of that class. -/
def pairsOf : List Atom → Nat → Nat → Nat → List (Loc × Loc)
  | [], _, _, _ => []
  | .eq a b :: as, l, e, d => (.s a, .s b) :: pairsOf as l e d
  | .lt a b :: as, l, e, d => (.slot 0 l 0, .s a) :: (.slot 0 l 1, .s b) :: pairsOf as (l + 1) e d
  | .le a b :: as, l, e, d => (.slot 1 e 0, .s a) :: (.slot 1 e 1, .s b) :: pairsOf as l (e + 1) d
  | .add a b c :: as, l, e, d =>
    (.slot 2 d 0, .s a) :: (.slot 2 d 1, .s b) :: (.slot 2 d 2, .s c) :: pairsOf as l e (d + 1)

/-- Kind `i` also pins the kind word to `i`. -/
def kindPairs (i : Nat) (as : List Atom) : List (Loc × Loc) := (.kap, .s (.c i)) :: pairsOf as 0 0 0

def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem mem_dedup {α : Type} [DecidableEq α] {x : α} : ∀ {l : List α}, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | y :: l => by
      unfold dedup
      have ih := @mem_dedup α _ x l
      split
      · rename_i h
        constructor
        · intro hx; exact List.mem_cons_of_mem _ (ih.1 hx)
        · intro hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact h
          · exact ih.2 hx
      · simp [ih]

def allPairs (kinds : List (List Atom)) : List (Loc × Loc) :=
  ((List.range kinds.length).map (fun j => kindPairs j (kinds.getD j []))).flatten

/-- Each distinct equality with the kinds that need it. -/
def gated (kinds : List (List Atom)) : List ((Loc × Loc) × List Nat) :=
  (dedup (allPairs kinds)).map (fun p =>
    (p, (List.range kinds.length).filter (fun j => decide (p ∈ kindPairs j (kinds.getD j [])))))

def ltPart (L : Loc → Op) (m : Nat) : List SlabAndRow × List SlabMul64Row :=
  let r1 := addRows (L (.slot 0 m 0)) (L (.slot 0 m 2)) (L (.slot 0 m 3))
  let r2 := addRows (L (.slot 0 m 3)) (.const 1) (L (.slot 0 m 1))
  (r1.1 ++ r2.1, r1.2 ++ r2.2)
def lePart (L : Loc → Op) (m : Nat) : List SlabAndRow × List SlabMul64Row :=
  addRows (L (.slot 1 m 0)) (L (.slot 1 m 2)) (L (.slot 1 m 1))
def adPart (L : Loc → Op) (m : Nat) : List SlabAndRow × List SlabMul64Row :=
  addRows (L (.slot 2 m 0)) (L (.slot 2 m 1)) (L (.slot 2 m 2))

def slotParts (L : Loc → Op) (P : Prog) : List (List SlabAndRow × List SlabMul64Row) :=
  (List.range (P.nslot 0)).map (ltPart L) ++ (List.range (P.nslot 1)).map (lePart L) ++
    (List.range (P.nslot 2)).map (adPart L)

/-- Rows of the slots: `lt`: `x + d = t`, `t + 1 = y`; `le`: `x + d = y`; `add`: `x + y = z`. -/
def slotRows (L : Loc → Op) (P : Prog) : List SlabAndRow × List SlabMul64Row :=
  ((slotParts L P).flatMap Prod.fst, (slotParts L P).flatMap Prod.snd)

theorem slotRows_sound (L : Loc → Op) (P : Prog) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (slotRows L P).1, r.Sat w) (hmul : ∀ r ∈ (slotRows L P).2, r.Sat w) :
    (∀ m < P.nslot 0, (L (.slot 0 m 0)).val w < (L (.slot 0 m 1)).val w) ∧
    (∀ m < P.nslot 1, (L (.slot 1 m 0)).val w ≤ (L (.slot 1 m 1)).val w) ∧
    (∀ m < P.nslot 2, (L (.slot 2 m 0)).val w + (L (.slot 2 m 1)).val w = (L (.slot 2 m 2)).val w) := by
  have H : ∀ x ∈ slotParts L P, (∀ r ∈ x.1, r.Sat w) ∧ (∀ r ∈ x.2, r.Sat w) := fun x hx =>
    ⟨fun r hr => hand r (List.mem_flatMap.2 ⟨x, hx, hr⟩), fun r hr => hmul r (List.mem_flatMap.2 ⟨x, hx, hr⟩)⟩
  refine ⟨fun m hm => ?_, fun m hm => ?_, fun m hm => ?_⟩
  · have hx : ltPart L m ∈ slotParts L P :=
      List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))))
    obtain ⟨ha, hb⟩ := H _ hx
    simp only [ltPart, List.mem_append] at ha hb
    have h1 := (addRows_sound _ _ _ w (fun r hr => ha r (.inl hr)) (fun r hr => hb r (.inl hr))).1
    have h2 := (addRows_sound _ _ _ w (fun r hr => ha r (.inr hr)) (fun r hr => hb r (.inr hr))).1
    simp only [Op.val_const] at h2
    omega
  · have hx : lePart L m ∈ slotParts L P :=
      List.mem_append.2 (.inl (List.mem_append.2 (.inr (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))))
    obtain ⟨ha, hb⟩ := H _ hx
    have h1 := (addRows_sound _ _ _ w ha hb).1
    omega
  · have hx : adPart L m ∈ slotParts L P :=
      List.mem_append.2 (.inr (List.mem_map.2 ⟨m, List.mem_range.2 hm, rfl⟩))
    obtain ⟨ha, hb⟩ := H _ hx
    exact (addRows_sound _ _ _ w ha hb).1

theorem pairsOf_sound (L : Loc → Op) (w : Nat → BitVec 64) : ∀ (as : List Atom) (l e d : Nat),
    (∀ p ∈ pairsOf as l e d, (L p.1).val w = (L p.2).val w) →
    (∀ m, m < l + cnt 0 as → (L (.slot 0 m 0)).val w < (L (.slot 0 m 1)).val w) →
    (∀ m, m < e + cnt 1 as → (L (.slot 1 m 0)).val w ≤ (L (.slot 1 m 1)).val w) →
    (∀ m, m < d + cnt 2 as →
      (L (.slot 2 m 0)).val w + (L (.slot 2 m 1)).val w = (L (.slot 2 m 2)).val w) →
    ∀ a ∈ as, a.holds (fun s => (L (.s s)).val w)
  | [], _, _, _, _, _, _, _ => by simp
  | a :: as, l, e, d, hp, hlt, hle, had => by
    intro x hx
    cases a with
    | eq u v =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hp.1
      · exact pairsOf_sound L w as l e d hp.2 (fun m hm => hlt m (by simpa using hm))
          (fun m hm => hle m (by simpa using hm)) (fun m hm => had m (by simpa using hm)) x hx
    | lt u v =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hlt l (by simp; omega)
        simp only [Atom.holds]; rw [← hp.1, ← hp.2.1]; exact this
      · exact pairsOf_sound L w as (l + 1) e d hp.2.2 (fun m hm => hlt m (by simp; omega))
          (fun m hm => hle m (by simpa using hm)) (fun m hm => had m (by simpa using hm)) x hx
    | le u v =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · have := hle e (by simp; omega)
        simp only [Atom.holds]; rw [← hp.1, ← hp.2.1]; exact this
      · exact pairsOf_sound L w as l (e + 1) d hp.2.2 (fun m hm => hlt m (by simpa using hm))
          (fun m hm => hle m (by simp; omega)) (fun m hm => had m (by simpa using hm)) x hx
    | add u v z =>
      simp only [pairsOf, List.mem_cons, forall_eq_or_imp] at hp
      simp only [cnt, Atom.cls] at hlt hle had
      rcases List.mem_cons.1 hx with rfl | hx
      · have := had d (by simp; omega)
        simp only [Atom.holds]; rw [← hp.1, ← hp.2.1, ← hp.2.2.1]; exact this
      · exact pairsOf_sound L w as l e (d + 1) hp.2.2.2 (fun m hm => hlt m (by simpa using hm))
          (fun m hm => hle m (by simpa using hm)) (fun m hm => had m (by simp; omega)) x hx

theorem kap_not_mem_pairsOf : ∀ (as : List Atom) (l e d : Nat) (y : Loc), (Loc.kap, y) ∉ pairsOf as l e d
  | [], _, _, _, _ => by simp [pairsOf]
  | .eq _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as l e d y]
  | .lt _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as (l + 1) e d y]
  | .le _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as l (e + 1) d y]
  | .add _ _ _ :: as, l, e, d, y => by simp [pairsOf, kap_not_mem_pairsOf as l e (d + 1) y]

theorem kap_mem_kindPairs {i j : Nat} {as : List Atom} (h : (Loc.kap, Loc.s (.c i)) ∈ kindPairs j as) :
    i = j := by
  simp only [kindPairs, List.mem_cons, Prod.mk.injEq, Loc.s.injEq, Sym.c.injEq, true_and] at h
  rcases h with h | h
  · exact h
  · exact absurd h (kap_not_mem_pairsOf as 0 0 0 _)

/-- XOR of selectors is all-ones when exactly the selected one is. -/
theorem selSum_one (w : Nat → BitVec 64) (sel : Nat → Nat) (i : Nat) : ∀ (S : List Nat), S.Nodup → i ∈ S →
    (∀ j ∈ S, j ≠ i → w (sel j) = 0#64) → w (sel i) = BitVec.allOnes 64 →
    (selSum (S.map sel)).eval w = BitVec.allOnes 64
  | [], _, hi, _, _ => by simp at hi
  | j :: S, hnd, hi, hz, h1 => by
      simp only [selSum, SlabLin.eval, List.map_cons, List.foldl_cons, List.map_map] at *
      rw [foldl_xor_eq]
      obtain ⟨hjS, hnd⟩ := List.nodup_cons.1 hnd
      by_cases hji : j = i
      · subst hji
        have hz' : ∀ k ∈ S, w (sel k) = 0#64 := fun k hk => hz k (.tail _ hk) (fun h => hjS (h ▸ hk))
        have := foldl_xor_zero w (S.map sel) (by simpa using hz')
        simp only [List.map_map] at this
        simp only [Function.comp_def] at this ⊢
        rw [this]; simp [SlabShiftOp.eval, h1]
      · have hiS : i ∈ S := by rcases List.mem_cons.1 hi with h | h; exact absurd h.symm hji; exact h
        have := selSum_one w sel i S hnd hiS (fun k hk => hz k (.tail _ hk)) h1
        simp only [selSum, SlabLin.eval, List.map_map] at this
        rw [foldl_xor_eq] at this
        simp only [Function.comp_def] at this ⊢
        rw [hz j (.head _) hji]
        simpa [SlabShiftOp.eval] using this

/-- The value of a symbol under a witness. -/
def Place.val (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (s : Sym) :
    Nat :=
  (pl.resolve tables P s).val w

/-- Rows of the common atoms (gate: the all-ones constant). -/
def commonRows (tables : List ShoutTableDecl) (P : Prog) (pl : Place) :
    List SlabAndRow × List SlabMul64Row :=
  let R := pl.resolve tables P
  let g := SlabLin.const (BitVec.allOnes 64)
  let rs := P.common.zipIdx.map (fun am => atomRows R (pl.temp tables P am.2) g am.1)
  (rs.flatMap Prod.fst, rs.flatMap Prod.snd)

theorem commonRows_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64)
    (hand : ∀ r ∈ (commonRows tables P pl).1, r.Sat w)
    (hmul : ∀ r ∈ (commonRows tables P pl).2, r.Sat w) :
    ∀ a ∈ P.common, Atom.holds (pl.val tables P w) a := by
  intro a ha
  obtain ⟨m, hm⟩ : ∃ m, (a, m) ∈ P.common.zipIdx := by
    obtain ⟨m, hm, he⟩ := List.getElem_of_mem ha
    exact ⟨m, List.mem_iff_getElem.2 ⟨m, by simpa using hm, by simp [he]⟩⟩
  have hmem : atomRows (pl.resolve tables P) (pl.temp tables P m)
      (SlabLin.const (BitVec.allOnes 64)) a ∈
      P.common.zipIdx.map (fun am => atomRows (pl.resolve tables P)
        (pl.temp tables P am.2) (SlabLin.const (BitVec.allOnes 64)) am.1) :=
    List.mem_map.2 ⟨(a, m), hm, rfl⟩
  exact atomRows_sound _ _ _ a w
    (fun r hr => hand r (List.mem_flatMap.2 ⟨_, hmem, hr⟩))
    (fun r hr => hmul r (List.mem_flatMap.2 ⟨_, hmem, hr⟩))
    (by simp)

def readRow (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (k : Nat) (s : ReadSlot) :
    ShoutReadRow :=
  ⟨s.table, (pl.resolve tables P s.addr).lin,
    (List.range (twOf tables s.table)).map (fun j => (pl.resolve tables P (.rd k j)).lin)⟩

/-- All rows of one program instance, given the gated equalities `G = gated P.kinds`. -/
def compileProg (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (G : List ((Loc × Loc) × List Nat)) :
    List SlabAndRow × List SlabMul64Row × List ShoutReadRow :=
  let L := pl.loc tables P
  let sels := (List.range P.kinds.length).map pl.sel
  let eqs := G.map (fun g => eqRow (selSum (g.2.map pl.sel)) (L g.1.1) (L g.1.2))
  let sl := slotRows L P
  let cm := commonRows tables P pl
  (sels.map boolRow ++ [oneRow sels] ++ eqs ++ sl.1 ++ cm.1,
   sl.2 ++ cm.2,
   P.reads.zipIdx.map (fun sk => readRow tables P pl sk.2 sk.1))

/-- What a satisfied read slot says. -/
def ReadOk (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (k : Nat)
    (s : ReadSlot) : Prop :=
  ∃ decl, tables[s.table]? = some decl ∧
    pl.val tables P w s.addr < 2 ^ decl.addrBits ∧
    ∀ j < decl.tupleWords,
      pl.val tables P w (.rd k j) = (decl.entryWord w (pl.val tables P w s.addr) j).toNat

theorem readRow_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (k : Nat) (s : ReadSlot)
    (w : Nat → BitVec 64) (h : (readRow tables P pl k s).Sat tables w) : ReadOk tables P pl w k s := by
  obtain ⟨decl, hd, hlen, haddr, hvals⟩ := h
  refine ⟨decl, hd, haddr, ?_⟩
  intro j hj
  have hj' : j < ((List.range (twOf tables s.table)).map
      (fun j => (pl.resolve tables P (.rd k j)).lin)).length := by
    simp only [readRow] at hlen; rw [hlen]; exact hj
  have := hvals j hj'
  simp only [readRow, List.getElem_map, List.getElem_range] at this
  unfold Place.val Op.val
  rw [this]

theorem gated_mem (kinds : List (List Atom)) {i : Nat} (hi : i < kinds.length) {p : Loc × Loc}
    (hp : p ∈ kindPairs i (kinds.getD i [])) :
    (p, (List.range kinds.length).filter (fun j => decide (p ∈ kindPairs j (kinds.getD j [])))) ∈ gated kinds :=
  List.mem_map.2 ⟨p, mem_dedup.2 (List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩, hp⟩), rfl⟩

/-- **Soundness of one compiled program instance**: every read returned the addressed entry, the
common atoms hold, and some kind has all of its atoms true. -/
theorem compileProg_sound (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64)
    (G : List ((Loc × Loc) × List Nat)) (hG : G = gated P.kinds) (hn : P.kinds.length < 2 ^ 64)
    (hand : ∀ r ∈ (compileProg tables P pl G).1, r.Sat w)
    (hmul : ∀ r ∈ (compileProg tables P pl G).2.1, r.Sat w)
    (hrd : ∀ r ∈ (compileProg tables P pl G).2.2, r.Sat tables w) :
    (∀ k (s : ReadSlot), P.reads[k]? = some s → ReadOk tables P pl w k s) ∧
    (∀ a ∈ P.common, Atom.holds (pl.val tables P w) a) ∧
    ∃ i : Nat, ∃ atoms : List Atom, P.kinds[i]? = some atoms ∧ ∀ a ∈ atoms, a.holds (pl.val tables P w) := by
  subst hG
  simp only [compileProg, List.mem_append, List.mem_singleton] at hand hmul
  refine ⟨?_, ?_, ?_⟩
  · intro k s hk
    apply readRow_sound
    apply hrd
    simp only [compileProg]
    exact List.mem_map.2 ⟨(s, k), List.mem_iff_getElem?.2 ⟨k, by simp [List.getElem?_zipIdx, hk]⟩, rfl⟩
  · exact commonRows_sound tables P pl w (fun r hr => hand r (.inr hr)) (fun r hr => hmul r (.inr hr))
  · have hbool : ∀ i ∈ (List.range P.kinds.length).map pl.sel, w i = 0#64 ∨ w i = BitVec.allOnes 64 :=
      fun i hi => boolRow_sound i w (hand _ (.inl (.inl (.inl (.inl (List.mem_map.2 ⟨i, hi, rfl⟩))))))
    obtain ⟨si, hsi, hsel⟩ := oneRow_sound _ w (hand _ (.inl (.inl (.inl (.inr rfl))))) hbool
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hsi
    have hi' : i < P.kinds.length := List.mem_range.1 hi
    have heq : ∀ g ∈ gated P.kinds, (selSum (g.2.map pl.sel)).eval w = BitVec.allOnes 64 →
        (pl.loc tables P g.1.1).val w = (pl.loc tables P g.1.2).val w := fun g hg hgate =>
      eqRow_sound _ _ _ w (hand _ (.inl (.inl (.inr (List.mem_map.2 ⟨g, hg, rfl⟩))))) hgate
    -- the kind word is the index of every selected kind
    have hkap : ∀ j < P.kinds.length, w (pl.sel j) = BitVec.allOnes 64 →
        (pl.loc tables P .kap).val w = j % 2 ^ 64 := by
      intro j hj hs
      have hm := gated_mem P.kinds hj (p := (.kap, .s (.c j))) (by simp [kindPairs])
      have := heq _ hm (selSum_one w pl.sel j _ (List.nodup_range.filter _)
        (List.mem_filter.2 ⟨List.mem_range.2 hj, by simp [kindPairs]⟩)
        (fun k hk hne => absurd (kap_mem_kindPairs (by simpa using (List.mem_filter.1 hk).2)).symm hne) hs)
      simpa [Place.loc, Place.resolve] using this
    have huniq : ∀ j < P.kinds.length, j ≠ i → w (pl.sel j) = 0#64 := by
      intro j hj hne
      rcases hbool _ (List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩) with h | h
      · exact h
      · have e1 := hkap j hj h; have e2 := hkap i hi' hsel
        rw [e1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e2
        exact absurd e2 hne
    have hpairs : ∀ p ∈ kindPairs i (P.kinds.getD i []), (pl.loc tables P p.1).val w = (pl.loc tables P p.2).val w := by
      intro p hp
      exact heq _ (gated_mem P.kinds hi' hp) (selSum_one w pl.sel i _ (List.nodup_range.filter _)
        (List.mem_filter.2 ⟨List.mem_range.2 hi', by simpa using hp⟩)
        (fun k hk hne => huniq k (List.mem_range.1 (List.mem_filter.1 hk).1) hne) hsel)
    have hsl := slotRows_sound (pl.loc tables P) P w (fun r hr => hand r (.inl (.inr hr))) (fun r hr => hmul r (.inl hr))
    have hcnt : ∀ τ, cnt τ P.kinds[i] ≤ P.nslot τ := fun τ =>
      le_maxOf (List.mem_map.2 ⟨_, List.getElem_mem hi', rfl⟩)
    have hgd : P.kinds.getD i [] = P.kinds[i] := by simp [hi']
    rw [hgd] at hpairs
    refine ⟨i, P.kinds[i], List.getElem?_eq_getElem hi', ?_⟩
    have := pairsOf_sound (pl.loc tables P) w P.kinds[i] 0 0 0
      (fun p hp => hpairs p (List.mem_cons_of_mem _ hp))
      (fun m hm => hsl.1 m (by have := hcnt 0; omega))
      (fun m hm => hsl.2.1 m (by have := hcnt 1; omega))
      (fun m hm => hsl.2.2 m (by have := hcnt 2; omega))
    exact this

theorem Place.val_c (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (n : Nat) :
    pl.val tables P w (.c n) = n % 2 ^ 64 := by
  simp [Place.val, Place.resolve]

theorem Place.val_f (tables : List ShoutTableDecl) (P : Prog) (pl : Place) (w : Nat → BitVec 64) (j : Nat) :
    pl.val tables P w (.f j) = (w (pl.field + j)).toNat := by
  simp [Place.val, Place.resolve]

end PanZk.ZkLean.Slab
