-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.ZkLean.SkewRatchetBounty
import PanZk.ZkLean.SlbcRowFloor
import PanZk.ZkLean.WordRatchet

/-!
# What a certificate of `RowAdmits` says of a circuit

`offerOf` writes the rows and products of a circuit as `PanZk.ZkLean.SlbcRowFloor` has them. It is defined for every circuit, and is about all of one that has no blocks and no table reads
(`Plain`). `sat_iff`: the statement's satisfaction is the circuit's. So of a kernel with a certificate:

* `keeps`: the public words of every accepted statement are within the floor;
* `serves`: every request has a witness. For a kernel that a receiver has seen to run from its given words (`Kernel.direct`) the run is that witness, and nothing else is needed for it;
* `cheaper`: it has fewer rows than the budget.
-/

namespace PanZk.ZkLean.SlbcRows

set_option autoImplicit false

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabGadgets
open PanZk.ZkLean.VaultFloor (Bits num bitsOf num_bitsOf add_eq mul_eq)
open PanZk.ZkLean.ParetoRatchetFloor (Lt lt_iff)
open PanZk.ZkLean.SkewRatchetBounty (Kernel owner_runs)
open PanZk.ZkLean.WordRatchet (modulus_eq)
open SlbcRowFloor
open SlbcUpgradeFloor (Pins)

/-! ## The offer -/

def srcs : List (Option Nat) → Srcs
  | [] => .nil
  | none :: l => .none (srcs l)
  | some i :: l => .some i (srcs l)

def opOf : SlabShiftOp → Op
  | .id => .id
  | .sll s => .up s.toNat
  | .srl s => .down s.toNat
  | op => .table (srcs ((List.range 64).map op.src))

def termsOf : List (Nat × SlabShiftOp) → Terms
  | [] => .nil
  | (x, op) :: l => .cons x (opOf op) (termsOf l)

def linOf (l : SlabLin) : Lin := .mk (bitsOf l.constWord.toNat) (termsOf l.terms)

def rowsOf : List SlabAndRow → Rows
  | [] => .nil
  | r :: l => .cons (linOf r.a) (linOf r.b) (linOf r.c) (rowsOf l)

def mulsOf : List SlabMul64Row → Muls
  | [] => .nil
  | r :: l => .cons (linOf r.lhs) (linOf r.rhs) (linOf r.lo) (linOf r.hi) (mulsOf l)

def pinsOf : List Nat → Pins
  | [] => .nil
  | i :: l => .cons i (pinsOf l)

/-- A circuit whose first `n` public words are given. -/
def offerOf (n : Nat) (c : SlabCircuit) : Offer :=
  .mk (pinsOf (c.pubIoWords.take n)) (pinsOf (c.pubIoWords.drop n)) (rowsOf c.andRows) (mulsOf c.mulRows)

/-- Rows and products are all there is. -/
structure Plain (c : SlabCircuit) : Prop where
  blocks : c.blocks = []
  reads : c.shoutReads = []

/-! ## Bits -/

def toBit : Bool → Bit
  | false => .off
  | true => .on

theorem toBit_inj {a b : Bool} : toBit a = toBit b ↔ a = b := by cases a <;> cases b <;> simp [toBit]
theorem xor_bit (a b : Bool) : xor (toBit a) (toBit b) = toBit (a ^^ b) := by cases a <;> cases b <;> rfl
theorem both_bit (a b : Bool) : both (toBit a) (toBit b) = toBit (a && b) := by cases a <;> cases b <;> rfl

theorem width_eq : width = 64 := rfl

theorem lt_width {i : Nat} : Lt i width ↔ i < 64 := lt_iff

/-- The bits of a word. -/
def bits (x : BitVec 64) : Nat → Bit := fun i => toBit (x.getLsbD i)

theorem double_testBit (m i : Nat) : (2 * m).testBit i = if i = 0 then false else m.testBit (i - 1) := by
  cases i with
  | zero => simp
  | succ i => simp [Nat.testBit_succ]

theorem bitOf_eq : ∀ (n : Bits) (i : Nat), bitOf n i = toBit ((num n).testBit i)
  | .nil, i => by rw [show num .nil = 0 from rfl, Nat.zero_testBit]; rfl
  | .b0 b, 0 => by rw [show num (.b0 b) = VkRefinement.add (num b) (num b) from rfl, add_eq, ← Nat.two_mul, double_testBit]; rfl
  | .b0 b, i + 1 => by
    rw [show num (.b0 b) = VkRefinement.add (num b) (num b) from rfl, add_eq, ← Nat.two_mul, double_testBit]
    exact bitOf_eq b i
  | .b1 b, 0 => by
    rw [show num (.b1 b) = Nat.succ (VkRefinement.add (num b) (num b)) from rfl, add_eq, ← Nat.two_mul, Nat.testBit_zero, show Nat.succ (2 * num b) % 2 = 1 by omega]; rfl
  | .b1 b, i + 1 => by
    rw [show num (.b1 b) = Nat.succ (VkRefinement.add (num b) (num b)) from rfl, add_eq, ← Nat.two_mul, Nat.testBit_succ, show Nat.succ (2 * num b) / 2 = num b by omega]
    exact bitOf_eq b i

theorem up_eq (f : Nat → Bit) : ∀ (k i : Nat), shifted f (.up k) i = if k ≤ i then f (i - k) else .off
  | 0, _ => by simp; rfl
  | k + 1, 0 => rfl
  | k + 1, i + 1 => by
    rw [show shifted f (.up (k + 1)) (i + 1) = shifted f (.up k) i from rfl, up_eq f k i]
    simp only [Nat.succ_le_succ_iff, Nat.add_sub_add_right]

theorem sub_eq (a : Nat) : ∀ b, VkRefinement.sub a b = a - b
  | 0 => rfl
  | b + 1 => by
    rw [show VkRefinement.sub a (b + 1) = VkRefinement.pred (VkRefinement.sub a b) from rfl, sub_eq a b, Nat.sub_succ]
    cases a - b <;> rfl

theorem clip_eq (f : Nat → Bit) (i : Nat) : clip f i = if i < 64 then f i else .off := by
  unfold clip
  rw [sub_eq, width_eq]
  split
  · rename_i h
    obtain ⟨d, e⟩ : ∃ d, 64 - i = d + 1 := ⟨63 - i, by omega⟩
    rw [e]
  · rename_i h
    rw [show 64 - i = 0 by omega]; rfl

theorem lookup_eq (f : Nat → Bit) : ∀ (l : List (Option Nat)) (i : Nat), lookup f (srcs l) i = (l[i]?.join).elim .off f
  | [], _ => rfl
  | none :: _, 0 => rfl
  | some _ :: _, 0 => rfl
  | none :: l, i + 1 => lookup_eq f l i
  | some _ :: l, i + 1 => lookup_eq f l i

/-- `f` has the bits of `x`. Past the last it may have any. -/
def Has (f : Nat → Bit) (x : BitVec 64) : Prop := ∀ i, i < 64 → f i = toBit (x.getLsbD i)

theorem shifted_has {f : Nat → Bit} {x : BitVec 64} (h : Has f x) (op : SlabShiftOp) : Has (shifted f (opOf op)) (op.eval x) := by
  intro i hi
  rw [SlabShiftOp.getLsbD_eval op x i hi]
  have table : ∀ o : SlabShiftOp, shifted f (.table (srcs ((List.range 64).map o.src))) i = toBit ((o.src i).elim false x.getLsbD) := by
    intro o
    rw [show shifted f (.table (srcs ((List.range 64).map o.src))) i = lookup f (srcs ((List.range 64).map o.src)) i from rfl, lookup_eq]
    rw [List.getElem?_map, List.getElem?_range hi]
    show (o.src i).elim .off f = _
    cases e : o.src i with
    | none => rfl
    | some s => exact h s (o.src_lt i hi s e)
  cases op with
  | id => exact h i hi
  | sll s =>
    rw [show opOf (.sll s) = .up s.toNat from rfl, up_eq]
    simp only [SlabShiftOp.src]
    split
    · exact h _ (by omega)
    · rfl
  | srl s =>
    rw [show opOf (.srl s) = .down s.toNat from rfl, show shifted f (.down s.toNat) i = clip f (VkRefinement.add i s.toNat) from rfl, clip_eq, add_eq]
    simp only [SlabShiftOp.src, Nat.add_comm i]
    split
    · rename_i hs; exact h _ hs
    · rfl
  | sar s => exact table _
  | rotr32 s => exact table _
  | rotr64 s => exact table _
  | sll32 s => exact table _
  | srl32 s => exact table _
  | rsm r a m => exact table _

/-! ## Forms, rows and products -/

/-- `v` has the bits of `w`, word by word. -/
def Same (v : Nat → Nat → Bit) (w : Nat → BitVec 64) : Prop := ∀ x, Has (v x) (w x)

theorem lin_has {v : Nat → Nat → Bit} {w : Nat → BitVec 64} (h : Same v w) (l : SlabLin) : Has (lin v (linOf l)) (l.eval w) := by
  intro i hi
  rw [eval_eq]
  have : ∀ ts : List (Nat × SlabShiftOp), lin v (.mk (bitsOf l.constWord.toNat) (termsOf ts)) i = toBit ((l.constWord ^^^ termsXor w ts).getLsbD i) := by
    intro ts
    induction ts with
    | nil =>
      rw [show lin v (.mk (bitsOf l.constWord.toNat) (termsOf [])) i = bitOf (bitsOf l.constWord.toNat) i from rfl, bitOf_eq, num_bitsOf, termsXor_nil, BitVec.xor_zero]
      rfl
    | cons t ts ih =>
      obtain ⟨x, op⟩ := t
      rw [show lin v (.mk (bitsOf l.constWord.toNat) (termsOf ((x, op) :: ts))) i = xor (lin v (.mk (bitsOf l.constWord.toNat) (termsOf ts)) i) (shifted (v x) (opOf op) i) from rfl,
        ih, shifted_has (h x) op i hi, xor_bit, termsXor_cons]
      simp only [BitVec.getLsbD_xor]
      congr 1
      cases l.constWord.getLsbD i <;> cases (termsXor w ts).getLsbD i <;> cases (op.eval (w x)).getLsbD i <;> rfl
  exact this l.terms

theorem value_mod : ∀ (n m : Nat) (f : Nat → Bit), (∀ i, i < n → f i = toBit (m.testBit i)) → value f n = m % 2 ^ n
  | 0, m, _, _ => (Nat.mod_one m).symm
  | n + 1, m, f, h => by
    have ih := value_mod n (m / 2) (fun i => f (i + 1)) fun i hi => by rw [h (i + 1) (by omega), Nat.testBit_succ]
    have e : value f (n + 1) = Bit.rec (motive := fun _ => Nat) (VkRefinement.add (value (fun i => f (i + 1)) n) (value (fun i => f (i + 1)) n))
      (Nat.succ (VkRefinement.add (value (fun i => f (i + 1)) n) (value (fun i => f (i + 1)) n))) (f 0) := rfl
    have hp : m % 2 ^ (n + 1) = 2 * (m / 2 % 2 ^ n) + m % 2 := by rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul]; omega
    rw [e, h 0 (by omega), ih, hp, add_eq, Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> rw [e] <;> simp [toBit] <;> omega

theorem value_has {f : Nat → Bit} {x : BitVec 64} (h : Has f x) : value f width = x.toNat := by
  rw [width_eq, value_mod 64 x.toNat f h, Nat.mod_eq_of_lt x.isLt]

theorem row_iff {v : Nat → Nat → Bit} {w : Nat → BitVec 64} (h : Same v w) (r : SlabAndRow) :
    (∀ i, Lt i width → xor (both (lin v (linOf r.a) i) (lin v (linOf r.b) i)) (lin v (linOf r.c) i) = .off) ↔ r.Sat w := by
  have e : ∀ i, i < 64 → (xor (both (lin v (linOf r.a) i) (lin v (linOf r.b) i)) (lin v (linOf r.c) i) = .off ↔ ((r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w).getLsbD i = false) := by
    intro i hi
    rw [lin_has h r.a i hi, lin_has h r.b i hi, lin_has h r.c i hi, both_bit, xor_bit, show Bit.off = toBit false from rfl, toBit_inj, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  constructor
  · intro all
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [(e i hi).1 (all i (lt_width.2 hi)), BitVec.getLsbD_zero]
  · intro s i hi
    have hi := lt_width.1 hi
    rw [e i hi, show (r.a.eval w &&& r.b.eval w) ^^^ r.c.eval w = 0#64 from s, BitVec.getLsbD_zero]

theorem rows_iff {v : Nat → Nat → Bit} {w : Nat → BitVec 64} (h : Same v w) : ∀ l, rowsSat v (rowsOf l) ↔ ∀ r ∈ l, r.Sat w
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | r :: l => by
    rw [List.forall_mem_cons, ← row_iff h r, ← rows_iff h l]
    exact Iff.rfl

theorem muls_iff {v : Nat → Nat → Bit} {w : Nat → BitVec 64} (h : Same v w) : ∀ l, mulsSat v (mulsOf l) ↔ ∀ r ∈ l, r.Sat w
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => trivial⟩
  | r :: l => by
    rw [List.forall_mem_cons, ← muls_iff h l]
    refine and_congr ?_ Iff.rfl
    show VkRefinement.mul (value (lin v (linOf r.lhs)) width) (value (lin v (linOf r.rhs)) width) =
      VkRefinement.add (value (lin v (linOf r.lo)) width) (VkRefinement.mul WordRatchetFloor.modulus (value (lin v (linOf r.hi)) width)) ↔ _
    rw [value_has (lin_has h _), value_has (lin_has h _), value_has (lin_has h _), value_has (lin_has h _), mul_eq, add_eq, mul_eq, modulus_eq]
    exact Iff.rfl

/-- **The statement's satisfaction is the circuit's.** -/
theorem sat_iff {c : SlabCircuit} (p : Plain c) {v : Nat → Nat → Bit} {w : Nat → BitVec 64} (h : Same v w) {pub : List (BitVec 64)} :
    c.Sat pub w ↔ pub = c.pubIoWords.map w ∧ rowsSat v (rowsOf c.andRows) ∧ mulsSat v (mulsOf c.mulRows) := by
  rw [sat_iff_pubIo, rows_iff h, muls_iff h]
  simp [SlabCircuit.allAndRows, SlabCircuit.allShoutReads, p.blocks, p.reads]

/-! ## Public words -/

def pubBits : List (BitVec 64) → Nat → Nat → Bit
  | [] => none'
  | x :: l => before (bits x) (pubBits l)

theorem look_bits (w : Nat → BitVec 64) (rest : List (BitVec 64)) : ∀ l, look (fun x => bits (w x)) (pinsOf l) (pubBits rest) = pubBits (l.map w ++ rest)
  | [] => rfl
  | i :: l => by
    rw [show look (fun x => bits (w x)) (pinsOf (i :: l)) (pubBits rest) = before (bits (w i)) (look (fun x => bits (w x)) (pinsOf l) (pubBits rest)) from rfl, look_bits w rest l]
    rfl

def isOn : Bit → Bool
  | .off => false
  | .on => true

theorem toBit_isOn (b : Bit) : toBit (isOn b) = b := by cases b <;> rfl

/-- The word with the bits of `f`. -/
def wordOf (f : Nat → Bit) : BitVec 64 := (BitVec.ofBoolListLE ((List.range 64).map fun i => isOn (f i))).setWidth 64

theorem wordOf_has (f : Nat → Bit) : Has f (wordOf f) := by
  intro i hi
  rw [wordOf, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE]
  simp [hi, List.getD_eq_getElem?_getD, toBit_isOn]

theorem has_unique {f : Nat → Bit} {x y : BitVec 64} (hx : Has f x) (hy : Has f y) : x = y :=
  BitVec.eq_of_getLsbD_eq fun i hi => toBit_inj.1 ((hx i hi).symm.trans (hy i hi))

/-- Words matching `pubBits xs` at `pinsOf l` satisfy `SlbcRowFloor.reads`. -/
theorem reads_of_eq {v : Nat → Nat → Bit} : ∀ {l : List Nat} {xs : List (BitVec 64)},
    (∀ (k : Nat) (i : Nat) (x : BitVec 64), l[k]? = some i → xs[k]? = some x → ∀ j, v i j = bits x j) →
    l.length = xs.length → reads v (pinsOf l) (pubBits xs)
  | [], [], _, _ => trivial
  | i :: l, x :: xs, h, hl => by
    refine ⟨h 0 i x rfl rfl, ?_⟩
    exact reads_of_eq (fun k i' x' hi hx => h (k + 1) i' x' hi hx) (Nat.succ.inj hl)

theorem reads_bits {v : Nat → Nat → Bit} : ∀ {l : List Nat} {xs : List (BitVec 64)}, xs.length = l.length → reads v (pinsOf l) (pubBits xs) → l.map (fun i => wordOf (v i)) = xs
  | [], [], _, _ => rfl
  | i :: l, x :: xs, len, h => by
    obtain ⟨e, h⟩ : (∀ j, v i j = bits x j) ∧ reads v (pinsOf l) (pubBits xs) := h
    rw [List.map_cons, reads_bits (Nat.succ.inj len) h, has_unique (wordOf_has (v i)) (fun j _ => e j)]

/-! ## What the statement means -/

variable {request floor : Rel} {budget n : Nat} {c : SlabCircuit}

/-- **The floor.** -/
theorem keeps (p : Plain c) (h : RowAdmits (.mk (.mk request floor) budget (offerOf n c))) {pub : List (BitVec 64)} (took : ∃ w, c.Sat pub w) : relOf (pubBits pub) floor := by
  obtain ⟨w, hw⟩ := took
  obtain ⟨rfl, r, m⟩ := (sat_iff p (v := fun x => bits (w x)) fun _ _ _ => rfl).1 hw
  have := h.1 _ r m
  rwa [show none' = pubBits [] from rfl, look_bits, look_bits, List.append_nil, ← List.map_append, List.take_append_drop] at this

/-- **Every request has a witness**, and what comes out is within the floor. -/
theorem serves (p : Plain c) (h : RowAdmits (.mk (.mk request floor) budget (offerOf n c))) {xs : List (BitVec 64)} (len : xs.length = (c.pubIoWords.take n).length)
    (asked : relOf (pubBits xs) request) : ∃ (ys : List (BitVec 64)) (w : Nat → BitVec 64), c.Sat (xs ++ ys) w ∧ relOf (pubBits (xs ++ ys)) floor := by
  obtain ⟨v, ⟨r, m⟩, e⟩ := h.2.1 (pubBits xs) asked
  have hs : c.Sat (xs ++ (c.pubIoWords.drop n).map fun i => wordOf (v i)) fun i => wordOf (v i) :=
    (sat_iff p (v := v) fun x => wordOf_has (v x)).2 ⟨by rw [← reads_bits len e, ← List.map_append, List.take_append_drop], r, m⟩
  exact ⟨_, _, hs, keeps p h ⟨_, hs⟩⟩

/-- **The way out.** Whoever makes a request of a kernel that runs from its given words computes the witness, and there is one answer. -/
theorem way_out {k : Kernel} {fns : Fns} (p : Plain k.circuit.base) (calls : k.circuit.calls = []) (hd : k.direct fns = true)
    (h : RowAdmits (.mk (.mk request floor) budget (offerOf k.given k.circuit.base))) {xs : List (BitVec 64)} (len : xs.length = (k.circuit.base.pubIoWords.take k.given).length)
    (asked : relOf (pubBits xs) request) :
    ∃ (ys : List (BitVec 64)) (w : Nat → BitVec 64), k.circuit.Sat (xs ++ ys) w ∧ relOf (pubBits (xs ++ ys)) floor ∧
      ∀ w0, k.Given (xs ++ ys) w0 → ∀ i, i < k.circuit.base.numWords → k.circuit.run fns k.order w0 i = w i := by
  obtain ⟨ys, w, s, f⟩ := serves p h len asked
  have s' : k.circuit.Sat (xs ++ ys) w := ⟨s, by simp [calls]⟩
  exact ⟨ys, w, s', f, fun w0 h0 => owner_runs (fun i b _ hb => by simp [calls] at hb) hd s' h0⟩

theorem count_eq : ∀ (rs : List SlabAndRow) (ms : List SlabMul64Row), count (rowsOf rs) (mulsOf ms) = rs.length + ms.length
  | [], [] => rfl
  | [], _ :: ms => by rw [show count (rowsOf []) (mulsOf (_ :: ms)) = Nat.succ (count (rowsOf []) (mulsOf ms)) from rfl, count_eq [] ms]; simp
  | _ :: rs, ms => by rw [show count (rowsOf (_ :: rs)) (mulsOf ms) = Nat.succ (count (rowsOf rs) (mulsOf ms)) from rfl, count_eq rs ms]; simp; omega

theorem cheaper {ident : Ident} (h : RowAdmits (.mk ident budget (offerOf n c))) : c.andRows.length + c.mulRows.length < budget := by
  cases ident
  rw [← count_eq]
  exact lt_iff.1 h.2.2

#assert_std_axioms shifted_has lin_has value_has rows_iff muls_iff sat_iff keeps serves way_out cheaper

/-! ## Rights -/

/-- Nothing is granted that is not held and asked for. -/
def rights : Ident := .mk (.num .tt) (.and (.within 2 0) (.within 2 1))

/-- `held & asked`, without bit 63, by way of a word of its own. -/
def withheld : Kernel :=
  ⟨{ base := { numWords := 4, pubIoWords := [0, 1, 2], andRows := [⟨.word 0, .word 1, .word 3⟩, ⟨.word 3, .const 0x7fffffffffffffff#64, .word 2⟩] } }, 2, [0, 1], [.row 3 0, .row 2 1]⟩

/-- `held & asked`. -/
def whole : Kernel := ⟨{ base := { numWords := 3, pubIoWords := [0, 1, 2], andRows := [⟨.word 0, .word 1, .word 2⟩] } }, 2, [0, 1], [.row 2 0]⟩

theorem linOf_word (i : Nat) : linOf (.word i) = .mk .nil (.cons i .id .nil) := by
  have e : bitsOf 0 = .nil := by rw [bitsOf]; simp
  show Lin.mk (bitsOf 0) _ = _
  rw [e]; rfl

/-- What a certificate of `Proofs.granted` says. -/
theorem whole_admitted {budget : Nat} (h : 1 < budget) : RowAdmits (.mk rights budget (offerOf 2 whole.circuit.base)) := by
  show RowAdmits (.mk rights budget (.mk (.cons 0 (.cons 1 .nil)) (.cons 2 .nil) (.cons (linOf (.word 0)) (linOf (.word 1)) (linOf (.word 2)) .nil) .nil))
  rw [linOf_word, linOf_word, linOf_word]
  exact Proofs.granted budget (lt_iff.2 h)

theorem whole_for_withheld : RowAdmits (.mk rights (withheld.circuit.base.andRows.length + withheld.circuit.base.mulRows.length) (offerOf 2 whole.circuit.base)) :=
  whole_admitted (by decide)

/-- **The two do not do the same**: bit 63 of a right that is held and asked for is granted by the one alone. So no list of passes and no `WordRatchets` leads from one to the other. -/
theorem not_same : ¬ Dsig.Compiler.SlabSupercompile.Same withheld.circuit whole.circuit := by
  intro h
  let top := 0x8000000000000000#64
  obtain ⟨w, s, _⟩ := (h [top, top, top]).2 ⟨fun _ => top, SkewRatchetBounty.sat_rows_of whole.circuit rfl rfl rfl rfl (by decide) (by decide) (by decide)⟩
  have w2 : w 2 = top := s.2.1 2 (by decide) (by decide)
  have r := s.2.2.1 ⟨.word 3, .const 0x7fffffffffffffff#64, .word 2⟩ (by simp [SlabCircuit.allAndRows, withheld])
  simp only [SlabAndRow.Sat, eval_word, eval_const, w2] at r
  have b := congrArg (fun x : BitVec 64 => x.getLsbD 63) r
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, show (0x7fffffffffffffff#64).getLsbD 63 = false by decide, show top.getLsbD 63 = true by decide, BitVec.getLsbD_zero] at b
  simp at b

/-- A circuit that grants whatever is asked for is refused, however cheap. -/
theorem generous_refused (budget : Nat) :
    ¬ RowAdmits (.mk rights budget (offerOf 2 { numWords := 3, pubIoWords := [0, 1, 2], andRows := [.eqLin (.word 2) (.word 1)] })) := by
  intro h
  let c : SlabCircuit := { numWords := 3, pubIoWords := [0, 1, 2], andRows := [.eqLin (.word 2) (.word 1)] }
  have s : c.Sat [0#64, 1#64, 1#64] fun i => if i = 0 then 0#64 else 1#64 := (sat_iff_pubIo c _ _).2 ⟨by decide, by
    simp [c, SlabCircuit.allAndRows, SlabCircuit.allShoutReads, eqLin_sat_iff, eval_word]⟩
  have f := (keeps ⟨rfl, rfl⟩ h ⟨_, s⟩).1 0 (lt_width.2 (by decide)) rfl
  exact nomatch (show Bit.off = Bit.on from f)

#guard whole.direct SkewRatchetBounty.noFns && withheld.direct SkewRatchetBounty.noFns

#assert_std_axioms reads_of_eq whole_admitted whole_for_withheld not_same generous_refused

end PanZk.ZkLean.SlbcRows
