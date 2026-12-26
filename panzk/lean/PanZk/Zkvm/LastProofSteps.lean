-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredL1
import Dsig.LastProof.Gate

/-!
# The steps of a proof's verifier as rows that read their operands by address

A transparent proof over `GF(2^192)` is checked by straight-line programs over streams of words (`TransparentRun.accepts`). Here a
list of such programs becomes a list of rows of the last proof's table (`Dsig.LastProof.Gate`): each row says one equation of a memory of
words, and a memory on which every row holds makes every program accept the streams it holds (`Circuit.check_sound`).

**The memory.** Row 0 is the value zero. Rows 16 to 31 are public: `1`, `Z`, `Z^2`, then the statement, word `j` in block `j % 3` of row
`19 + j / 3`. The programs' rows start at 32; after them come the rows that tie the statement's words to stream 0. A word of a stream is a
word of the memory at an address the circuit names (`Circuit.words`): the words a transcript absorbs and draws and those of the trees are
words of the rows that hash them, which come after the programs' rows, and a word that nothing hashes is in a row after those, 25 words a
row. No row of a program states them: they are what the streams are. An `input` whose three words are next to one another in a row
is the value at their address; any other is a row that copies three words into a value.

**The check.** A register is a sum of a constant word, values at addresses and products of two of them (`Expr`). A row that neither copies nor
compares says that such a sum is zero. For each operation the circuit names rows (`Hint`), and the check is that their sums and the
operation's come to nothing when equal terms cancel (`Circuit.isZero`). So a sum spread over several rows, a sum shared by several others and
a product inside a sum need no case of their own, and nothing is assumed of the compiler that found the rows.
-/

namespace PanZk.Zkvm.LastProofSteps

open PanZk.Zkvm.TransparentRun
open Dsig.BinField Dsig.LastProof
open Dsig.Piop (CommRingOps LawfulCommRing)
open Dsig.Piop.CommRingOps (zero one)

set_option autoImplicit false

/-! ## `K192` with `+`, `*` and `grind`

The instances are those of every challenge field at `bin192`, whose carrier is `K192`. -/

instance : Add K192 := ChallengeField.instAddE bin192
instance : Mul K192 := ChallengeField.instMulE bin192
instance : Neg K192 := ChallengeField.instNegE bin192
instance : Sub K192 := ChallengeField.instSubE bin192
instance : NatCast K192 := ChallengeField.instNatCastE bin192
instance : IntCast K192 := ChallengeField.instIntCastE bin192
instance (n : Nat) : OfNat K192 n := ChallengeField.instOfNatE bin192 n
instance : SMul Nat K192 := ChallengeField.instNSMulE bin192
instance : SMul Int K192 := ChallengeField.instZSMulE bin192
instance : HPow K192 Nat K192 := ChallengeField.instNPowE bin192
instance : Lean.Grind.Semiring K192 := ChallengeField.instGrindSemiringE bin192
instance : Lean.Grind.CommSemiring K192 := ChallengeField.instGrindCommSemiringE bin192
instance : Lean.Grind.Ring K192 := ChallengeField.instGrindRingE bin192
instance : Lean.Grind.CommRing K192 := ChallengeField.instGrindCommRingE bin192

/-! ## Sums of values of a memory -/

/-- The value at an address of a memory of words. -/
def mv (W : Nat → GF2_64) (a : Nat) : bin192.E := memValue W a

/-- The value whose first word is `n` and whose others are zero. -/
def wordE (n : Nat) : bin192.E := K192.mk3 (GF2_64.ofNat n) zero zero

/-- A sum over a list. -/
def sumL {α : Type} (f : α → bin192.E) (l : List α) : bin192.E := l.foldr (fun a s => f a + s) 0

/-- A sum of a constant word, values of a memory by address, and products of two such values: what a register holds. -/
structure Expr where
  c : Nat := 0
  atoms : List Nat := []
  prods : List (Nat × Nat) := []
  deriving DecidableEq, Repr, Inhabited

def Expr.val (W : Nat → GF2_64) (e : Expr) : bin192.E :=
  wordE e.c + (sumL (mv W) e.atoms + sumL (fun p => mv W p.1 * mv W p.2) e.prods)

theorem add_self (a : bin192.E) : a + a = 0 := bin192.add_self a

theorem eq_of_add {a b : bin192.E} (h : a + b = 0) : a = b := by
  have := add_self b; grind

theorem wordE_zero : wordE 0 = 0 := rfl

theorem wordE_one : wordE 1 = 1 := by decide +kernel

theorem mk3_add (a b c a' b' c' : GF2_64) :
    (K192.mk3 a b c : bin192.E) + (K192.mk3 a' b' c' : bin192.E) =
      K192.mk3 (CommRingOps.add a a') (CommRingOps.add b b') (CommRingOps.add c c') := rfl

theorem ofNat_xor (a b : Nat) : GF2_64.ofNat (a ^^^ b) = CommRingOps.add (GF2_64.ofNat a) (GF2_64.ofNat b) :=
  GF2_64.ext Nat.xor_mod_two_pow

theorem wordE_xor (a b : Nat) : wordE (a ^^^ b) = wordE a + wordE b := by
  unfold wordE
  rw [mk3_add, ofNat_xor]
  rfl

section Sums

variable {α : Type} (f : α → bin192.E)

theorem sumL_cons (a : α) (l : List α) : sumL f (a :: l) = f a + sumL f l := rfl

theorem sumL_nil : sumL f [] = 0 := rfl

theorem sumL_append (l m : List α) : sumL f (l ++ m) = sumL f l + sumL f m := by
  induction l with
  | nil => rw [List.nil_append, sumL_nil]; grind
  | cons a l ih => rw [List.cons_append, sumL_cons, sumL_cons, ih]; grind

theorem sumL_perm {l m : List α} (h : l.Perm m) : sumL f l = sumL f m := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [sumL_cons, sumL_cons, ih]
  | swap a b l => simp only [sumL_cons]; grind
  | trans _ _ h1 h2 => exact h1.trans h2

theorem sumL_congr {g : α → bin192.E} (h : ∀ a, f a = g a) (l : List α) : sumL f l = sumL g l := by
  rw [funext h]

theorem sumL_map {β : Type} (g : β → α) (l : List β) : sumL f (l.map g) = sumL (fun b => f (g b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, sumL_cons, sumL_cons, ih]

theorem mul_sumL (x : bin192.E) (l : List α) : sumL (fun a => x * f a) l = x * sumL f l := by
  induction l with
  | nil => rw [sumL_nil, sumL_nil]; grind
  | cons a l ih => rw [sumL_cons, sumL_cons, ih]; grind

theorem sumL_filter (p : α → Bool) (hp : ∀ a, p a = false → f a = 0) (l : List α) :
    sumL f (l.filter p) = sumL f l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.filter_cons]
    split
    · rw [sumL_cons, sumL_cons, ih]
    · rename_i h
      rw [sumL_cons, ih, hp a (by simpa using h)]; grind

variable [DecidableEq α]

/-- `a` in front of a list, or gone with an equal head: a value twice is zero. -/
def push (a : α) : List α → List α
  | [] => [a]
  | b :: l => if a = b then l else a :: b :: l

theorem sumL_push (a : α) (l : List α) : sumL f (push a l) = f a + sumL f l := by
  cases l with
  | nil => rfl
  | cons b l =>
    show sumL f (if a = b then l else a :: b :: l) = _
    split
    · rename_i h; subst h; rw [sumL_cons]; have := add_self (f a); grind
    · rfl

/-- A sorted list without its pairs of equal entries. -/
def cancel (l : List α) : List α := l.foldr push []

theorem sumL_cancel (l : List α) : sumL f (cancel l) = sumL f l := by
  induction l with
  | nil => rfl
  | cons a l ih => show sumL f (push a (cancel l)) = _; rw [sumL_push, ih, sumL_cons]

end Sums

namespace Expr

variable (W : Nat → GF2_64)

def add (a b : Expr) : Expr := ⟨a.c ^^^ b.c, a.atoms ++ b.atoms, a.prods ++ b.prods⟩

theorem val_add (a b : Expr) : (a.add b).val W = a.val W + b.val W := by
  unfold val add
  simp only [wordE_xor, sumL_append]
  grind

def atom (a : Nat) : Expr := { atoms := [a] }

theorem val_atom (a : Nat) : (atom a).val W = mv W a := by
  show wordE 0 + ((mv W a + 0) + 0) = _
  rw [wordE_zero]; grind

theorem val_empty : ({} : Expr).val W = 0 := by
  show wordE 0 + ((0 : bin192.E) + 0) = _
  rw [wordE_zero]; grind

theorem val_c (n : Nat) : ({ c := n } : Expr).val W = wordE n := by
  show wordE n + ((0 : bin192.E) + 0) = _
  grind

def ordered (p : Nat × Nat) : Nat × Nat := if p.1 ≤ p.2 then p else (p.2, p.1)

/-- The same sum with its terms in order, none twice, and none that address 0 makes zero. -/
def norm (e : Expr) : Expr :=
  ⟨e.c, cancel ((e.atoms.filter (· != 0)).mergeSort (fun a b => decide (a ≤ b))),
    cancel (((e.prods.map ordered).filter (fun p => p.1 != 0 && p.2 != 0)).mergeSort
      (fun p q => decide (p.1 < q.1) || (p.1 == q.1 && decide (p.2 ≤ q.2))))⟩

theorem val_norm (h0 : mv W 0 = 0) (e : Expr) : e.norm.val W = e.val W := by
  unfold val norm
  simp only [sumL_cancel]
  rw [sumL_perm _ (List.mergeSort_perm ..), sumL_perm _ (List.mergeSort_perm ..), sumL_filter _ _ _ e.atoms,
    sumL_filter, sumL_map]
  · congr 2
    refine sumL_congr _ (fun p => ?_) _
    unfold ordered
    split
    · rfl
    · exact Lean.Grind.CommSemiring.mul_comm _ _
  · intro p hp
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hp
    rcases hp with hp | hp <;> rw [hp, h0] <;> grind
  · intro a ha
    simp only [bne_eq_false_iff_eq] at ha
    rw [ha, h0]

/-- The product of two sums, as a sum: of two without products and with a constant of zero or one. -/
def mul (a b : Expr) : Option Expr :=
  if a = {} ∨ b = {} then some {}
  else if a = { c := 1 } then some b
  else if b = { c := 1 } then some a
  else if a.prods = [] ∧ b.prods = [] ∧ a.c ≤ 1 ∧ b.c ≤ 1 then
    some ⟨a.c * b.c, (if b.c = 1 then a.atoms else []) ++ (if a.c = 1 then b.atoms else []),
      a.atoms.flatMap fun x => b.atoms.map fun y => (x, y)⟩
  else none

theorem sumL_flatMap (l m : List Nat) :
    sumL (fun p : Nat × Nat => mv W p.1 * mv W p.2) (l.flatMap fun x => m.map fun y => (x, y)) =
      sumL (mv W) l * sumL (mv W) m := by
  induction l with
  | nil => rw [List.flatMap_nil, sumL_nil, sumL_nil]; grind
  | cons a l ih =>
    rw [List.flatMap_cons, sumL_append, ih, sumL_map, sumL_cons]
    show sumL (fun y => mv W a * mv W y) m + _ = _
    rw [mul_sumL]; grind

theorem le_one {n : Nat} (h : n ≤ 1) : n = 0 ∨ n = 1 := by omega

theorem val_mul (a b e : Expr) (h : a.mul b = some e) : e.val W = a.val W * b.val W := by
  unfold mul at h
  split at h
  · rename_i h1
    cases h
    rcases h1 with h1 | h1 <;> rw [h1, val_empty] <;> grind
  split at h
  · rename_i h1; cases h; rw [h1, val_c, wordE_one]; grind
  split at h
  · rename_i h1; cases h; rw [h1, val_c, wordE_one]; grind
  split at h
  · rename_i h1
    obtain ⟨ha, hb, hac, hbc⟩ := h1
    cases h
    unfold val
    simp only [ha, hb, sumL_append, sumL_flatMap, sumL_nil]
    rcases le_one hac with hac | hac <;> rcases le_one hbc with hbc | hbc <;>
      simp only [hac, hbc, wordE_zero, wordE_one, sumL_nil, Nat.mul_one, Nat.mul_zero, ite_true, Nat.zero_ne_one,
        ite_false] <;>
      grind
  · cases h

end Expr

/-! ## The circuit and what is checked of it -/

/-- A row that is a constant word. -/
def rowWord (n : Nat) : Gate := ⟨n, 0, 0, 0, 0, true, false, false⟩
/-- A row that is the value of three words: `n` plus the word at `a`, the word at `b` and the word at `c`. -/
def rowCopy (n a b c : Nat) : Gate := ⟨n, 0, a, b, c, true, true, false⟩
/-- A row that says the words at `a` and `b` and the word `n` sum to zero. -/
def rowCompare (n a b : Nat) : Gate := ⟨n, 0, 0, a, b, false, false, true⟩
/-- Row 0, whose value is zero: `1 * 1 + 1 + 1 + 1`. -/
def rowZero : Gate := ⟨1, 32 * 16, 32 * 16, 32 * 16, 32 * 16, true, false, false⟩

/-- How the rows account for one operation. -/
structure Hint where
  /-- The register is read by a later operation that is checked. A register that is not has no account. -/
  live : Bool := true
  /-- The address of the register's value; without one, later operations read the register as the sum it is. -/
  at_ : Option Nat := none
  /-- The rows whose equations add up to what the operation says. -/
  rows : List Nat := []
  deriving Inhabited

structure Circuit where
  /-- The rows from 0 on. Every later row has the all-zero gate. -/
  rows : Array Gate
  /-- The table has `2^k` rows. -/
  k : Nat
  /-- The address of each word of each stream. -/
  words : Array (Array Nat)
  /-- The first of the rows after the programs', which hash. -/
  base : Nat
  /-- The constants the operations use, and the address of each one's value. -/
  consts : List (bin192.E × Nat)
  /-- Of each program's operations. -/
  hints : List (List Hint)
  /-- The offset in stream 0 of each statement word. -/
  stmt : List Nat
  /-- The first of the rows that compare the statement's words with stream 0's. -/
  stmtRow : Nat
  /-- The offset in stream 0 of statement word 0 in the header. -/
  header : Nat
  /-- The statement words the wiring run has again: which one, and its offset in stream 0 there. -/
  wiring : List (Nat × Nat)
  /-- The first of the rows that compare the header's word with the wiring run's. -/
  wiringRow : Nat
  /-- The opening's 64 lanes, where it has them: the offset in stream 0 of the first, and the first of the 64 rows that copy them, a
  multiple of 64. Stream 4 is then their words by columns, in the 64 rows from `base` on. -/
  lanes : Option (Nat × Nat) := none

namespace Circuit

variable (C : Circuit)

/-- The pairs of bits of an address. -/
def nch : Nat := (C.k + 5 + 1) / 2

def gate (r : Nat) : Gate := C.rows.getD r default

/-- The address of word `off` of stream `s`. -/
def wordAddr (s off : Nat) : Nat := (C.words.getD s #[]).getD off 0

/-- The address of statement word `j`, in the public rows. -/
def stmtAddr (j : Nat) : Nat := 32 * (19 + j / 3) + j % 3

/-- The streams a memory holds. -/
def streams (W : Nat → GF2_64) : Streams := fun s off => BitVec.ofNat 64 (W (C.wordAddr s off)).val

/-- The sum that row `r` with gate `g`, neither copying nor comparing, says is zero. -/
def rowExpr (r : Nat) (g : Gate) : Expr :=
  ⟨g.kappa, if g.sv then [32 * r, g.a2, g.a3] else [g.a2, g.a3], [(g.a0, g.a1)]⟩

/-- `e` and what each of the rows says is zero. -/
def addRows : List Nat → Expr → Option Expr
  | [], e => some e
  | r :: rs, e =>
    match C.rows[r]? with
    | some g => if g.cp || g.cm then none else addRows rs ((rowExpr r g).add e)
    | none => none

/-- `e` is the sum of what the rows say is zero. -/
def isZero (e : Expr) (rs : List Nat) : Bool :=
  match C.addRows rs e with
  | some e => e.norm == {}
  | none => false

/-- The constant word at an address, if it is address 0 or a row says so. -/
def constWord (a : Nat) : Option Nat :=
  if a = 0 then some 0
  else match C.rows[a / 32]? with
    | some g => if a % 32 = 0 ∧ g = rowWord g.kappa then some g.kappa else none
    | none => none

/-- The value at the constant's address is the constant. -/
def constOk (p : bin192.E × Nat) : Bool :=
  (p.2 == 32 * 17 && decide (p.1 = K192.Z)) || (p.2 == 32 * 18 && decide (p.1 = K192.Z * K192.Z)) ||
    (p.2 % 32 == 0 &&
      match C.rows[p.2 / 32]? with
      | some g =>
        (decide (g = rowWord g.kappa) && decide (p.1 = wordE g.kappa)) ||
          (decide (g = rowCopy g.kappa 0 g.a2 g.a3) &&
            match C.constWord g.a2, C.constWord g.a3 with
            | some x, some y => decide (p.1 = K192.mk3 (GF2_64.ofNat g.kappa) (GF2_64.ofNat x) (GF2_64.ofNat y))
            | _, _ => false)
      | none => false)

/-- A constant that others are multiplied by. -/
def factor (x : bin192.E) : Option Expr :=
  if x = 0 then some {}
  else if x = 1 then some { c := 1 }
  else match C.consts.find? (fun p => decide (p.1 = x)) with
    | some p => some (.atom p.2)
    | none => none

/-- A constant that is added. -/
def summand (x : bin192.E) : Option Expr :=
  let n := (x.val.headD zero).val
  if x = wordE n then some { c := n } else C.factor x

/-- A register as a sum. -/
def reg (regs : Array (Option Expr)) (i : Nat) : Option Expr := regs[i]?.join

def sumTerms (regs : Array (Option Expr)) : List (Nat × bin192.E) → Expr → Option Expr
  | [], e => some e
  | t :: ts, e =>
    match reg regs t.1, C.factor t.2 with
    | some x, some y =>
      match y.mul x with
      | some m => sumTerms regs ts (m.add e)
      | none => none
    | _, _ => none

/-- The registers and a new one that is `e`, as the hint has it. -/
def settle (regs : Array (Option Expr)) (h : Hint) (e : Option Expr) : Option (Array (Option Expr)) :=
  if h.live then
    match e with
    | some e =>
      match h.at_ with
      | none => some (regs.push (some e.norm))
      | some a => if C.isZero (e.add (.atom a)) h.rows then some (regs.push (some (.atom a))) else none
    | none => none
  else some (regs.push none)

/-- The rows account for an operation: the registers after it. -/
def step (regs : Array (Option Expr)) (h : Hint) : VOp bin192 → Option (Array (Option Expr))
  | .input s off =>
    match h.rows with
    | [r] =>
      if C.rows[r]? = some (rowCopy 0 (C.wordAddr s off) (C.wordAddr s (off + 1)) (C.wordAddr s (off + 2))) then
        some (regs.push (some (.atom (32 * r))))
      else none
    | _ =>
      if h.live then
        match h.at_ with
        | some a =>
          if a = C.wordAddr s off ∧ C.wordAddr s (off + 1) = a + 1 ∧ C.wordAddr s (off + 2) = a + 2 then some (regs.push (some (.atom a)))
          else none
        | none => none
      else some (regs.push none)
  | .const c => C.settle regs h (C.factor c)
  | .lin c ts =>
    C.settle regs h (if h.live then (C.summand c).bind (C.sumTerms regs ts) else none)
  | .mul a b =>
    C.settle regs h (if h.live then (reg regs a).bind fun x => (reg regs b).bind x.mul else none)
  | .zero a =>
    match reg regs a with
    | some e => if C.isZero e h.rows then some regs else none
    | none => none
  | .word s off w =>
    match h.rows with
    | [r] => if C.rows[r]? = some (rowCompare w.toNat (C.wordAddr s off) 0) then some regs else none
    | _ => none

/-- The rows account for a program's operations, from registers on. -/
def runs (regs : Array (Option Expr)) : List (VOp bin192) → List Hint → Bool
  | [], _ => true
  | _ :: _, [] => false
  | op :: ops, h :: hs =>
    match C.step regs h op with
    | some regs => runs regs ops hs
    | none => false

def programs : List (List (VOp bin192)) → List (List Hint) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, h :: hs => C.runs #[] p h && programs ps hs

/-- The lanes' rows copy the lanes, and stream 4 is the words of the 64 rows from `base` on, each alone in a value. -/
def lanesOk : Bool :=
  match C.lanes with
  | none => true
  | some (off, R) =>
    R % 64 == 0 && C.base % 64 == 0 &&
      (List.range 64).all (fun u => C.rows[R + u]? ==
        some (rowCopy 0 (C.wordAddr 0 (off + 3 * u)) (C.wordAddr 0 (off + 3 * u + 1)) (C.wordAddr 0 (off + 3 * u + 2)))) &&
      (List.range 192).all fun j => C.wordAddr 4 (3 * j) == 32 * (C.base + j % 64) + j / 64 && C.wordAddr 4 (3 * j + 1) == 0 &&
        C.wordAddr 4 (3 * j + 2) == 0

/-- The rows say what the programs check, and what the statement's words are; and the table and its public rows hold them. -/
def check (progs : List (List (VOp bin192))) : Bool :=
  C.rows[0]? == some rowZero && C.consts.all C.constOk && C.programs progs C.hints &&
    (List.range C.stmt.length).all (fun j =>
      C.rows[C.stmtRow + j]? == some (rowCompare 0 (C.wordAddr 0 (C.stmt.getD j 0)) (stmtAddr j))) &&
    (List.range C.wiring.length).all (fun j =>
      let p := C.wiring.getD j (0, 0)
      C.rows[C.wiringRow + j]? == some (rowCompare 0 (C.wordAddr 0 (C.header + p.1)) (C.wordAddr 0 p.2))) &&
    C.rows.all (Gate.ok C.k C.nch) && decide (C.rows.size ≤ 2 ^ C.k) && decide (C.stmt.length ≤ 39) && C.lanesOk

/-! ## What the check says -/

theorem gate_ok (g : Gate) (k nch : Nat) (h : g = default) : g.ok k nch = true := by
  subst h
  have h1 : 0 < 32 * 2 ^ k := Nat.mul_pos (by decide) (Nat.two_pow_pos k)
  have h2 : 0 < 4 ^ nch := Nat.pow_pos (by decide)
  simp only [Gate.ok, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨by decide, fun t _ => ?_⟩, rfl⟩
  have : (default : Gate).addr t = 0 := by unfold Gate.addr; split <;> rfl
  rw [this]
  exact ⟨⟨h1, by decide⟩, h2⟩

/-- The table holds the rows. -/
theorem check_size (progs : List (List (VOp bin192))) (h : C.check progs = true) : C.rows.size ≤ 2 ^ C.k := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- The public rows hold the statement. -/
theorem check_stmt (progs : List (List (VOp bin192))) (h : C.check progs = true) : C.stmt.length ≤ 39 := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem check_ok (progs : List (List (VOp bin192))) (h : C.check progs = true) :
    ∀ r, r < 2 ^ C.k → (C.gate r).ok C.k C.nch = true := by
  intro r _
  simp only [check, Bool.and_eq_true] at h
  unfold gate
  by_cases hr : r < C.rows.size
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hr]
    exact (Array.all_eq_true.mp h.1.1.1.2) r hr
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]
    exact gate_ok _ _ _ rfl

section Sound

variable (W : Nat → GF2_64)

/-- What the rows of a circuit give of a memory they hold on. -/
structure Holds : Prop where
  zero_ : mv W 0 = 0
  row : ∀ r g, C.rows[r]? = some g → RowHolds W g r
  const : ∀ p, p ∈ C.consts → mv W p.2 = p.1

theorem rowExpr_val (g : Gate) (r : Nat) (hcp : g.cp = false) (hcm : g.cm = false) (h : RowHolds W g r) :
    (rowExpr r g).val W = 0 := by
  unfold RowHolds at h
  rw [hcp, hcm] at h
  have h' : (if g.sv then mv W (32 * r) else 0) =
      mv W g.a0 * mv W g.a1 + (wordE g.kappa + (mv W g.a2 + mv W g.a3)) := h
  unfold rowExpr Expr.val
  cases hs : g.sv
  · rw [hs] at h'
    simp only [Bool.false_eq_true, ite_false, sumL_cons, sumL_nil] at h' ⊢
    grind
  · rw [hs] at h'
    simp only [ite_true, sumL_cons, sumL_nil] at h' ⊢
    have := add_self (mv W (32 * r))
    grind

variable {C W}

theorem addRows_val (H : C.Holds W) : ∀ (rs : List Nat) (e e' : Expr), C.addRows rs e = some e' → e'.val W = e.val W
  | [], e, e', h => by cases h; rfl
  | r :: rs, e, e', h => by
    unfold addRows at h
    split at h
    · rename_i g hg
      split at h
      · cases h
      · rename_i hc
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
        rw [addRows_val H rs _ e' h, Expr.val_add, rowExpr_val W g r hc.1 hc.2 (H.row r g hg)]
        grind
    · cases h

theorem isZero_val (H : C.Holds W) (e : Expr) (rs : List Nat) (h : C.isZero e rs = true) : e.val W = 0 := by
  unfold isZero at h
  split at h
  · rename_i e' he
    rw [← addRows_val H rs e e' he, ← Expr.val_norm W H.zero_ e', eq_of_beq h, Expr.val_empty]
  · cases h

theorem factor_val (H : C.Holds W) (x : bin192.E) (e : Expr) (h : C.factor x = some e) : e.val W = x := by
  unfold factor at h
  split at h
  · rename_i hx; cases h; rw [Expr.val_empty, hx]
  split at h
  · rename_i hx; cases h; rw [Expr.val_c, wordE_one, hx]
  split at h
  · rename_i p hp
    cases h
    rw [Expr.val_atom, H.const p (List.mem_of_find?_eq_some hp)]
    simpa using List.find?_some hp
  · cases h

theorem summand_val (H : C.Holds W) (x : bin192.E) (e : Expr) (h : C.summand x = some e) : e.val W = x := by
  unfold summand at h
  simp only at h
  split at h
  · rename_i hx; cases h; rw [Expr.val_c]; exact hx.symm
  · exact factor_val H x e h

/-- The registers as sums are the registers. -/
def Inv (W : Nat → GF2_64) (regs : Array (Option Expr)) (vs : List bin192.E) : Prop :=
  regs.size = vs.length ∧ ∀ (i : Nat) (e : Expr), regs[i]? = some (some e) → vs[i]? = some (e.val W)

theorem Inv.push {regs : Array (Option Expr)} {vs : List bin192.E} (I : Inv W regs vs) (o : Option Expr) (v : bin192.E)
    (h : ∀ e, o = some e → e.val W = v) : Inv W (regs.push o) (vs ++ [v]) := by
  refine ⟨by rw [Array.size_push, List.length_append, I.1]; rfl, fun i e hi => ?_⟩
  rw [Array.getElem?_push] at hi
  split at hi
  · rename_i hs
    rw [hs, I.1, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    have := h e (Option.some.inj hi)
    rw [this]; rfl
  · have h1 := I.2 i e hi
    have : i < vs.length := (List.getElem?_eq_some_iff.mp h1).1
    rw [List.getElem?_append_left this, h1]

theorem Inv.reg {regs : Array (Option Expr)} {st : VSt bin192} (I : Inv W regs st.regs) (i : Nat) (e : Expr)
    (h : reg regs i = some e) : st.x i = e.val W := by
  unfold Circuit.reg at h
  have h1 : regs[i]? = some (some e) := by
    cases hr : regs[i]? with
    | none => rw [hr] at h; cases h
    | some o => rw [hr] at h; exact congrArg some h
  unfold VSt.x
  rw [List.getD_eq_getElem?_getD, I.2 i e h1]; rfl

theorem sumTerms_val (H : C.Holds W) {regs : Array (Option Expr)} {st : VSt bin192} (I : Inv W regs st.regs) :
    ∀ (ts : List (Nat × bin192.E)) (e e' : Expr) (v : bin192.E), C.sumTerms regs ts e = some e' → e.val W = v →
      e'.val W = ts.foldl (fun acc t => acc + t.2 * st.x t.1) v
  | [], e, e', v, h, hv => by cases h; exact hv
  | t :: ts, e, e', v, h, hv => by
    unfold sumTerms at h
    split at h
    · rename_i x y hx hy
      split at h
      · rename_i m hm
        refine sumTerms_val H I ts _ e' _ h ?_
        rw [Expr.val_add, Expr.val_mul W y x m hm, factor_val H _ y hy, hv]
        show _ = v + t.2 * st.x t.1
        rw [I.reg _ x hx]
        exact Lean.Grind.Semiring.add_comm _ _
      · cases h
    · cases h

theorem settle_val (H : C.Holds W) {regs regs' : Array (Option Expr)} {vs : List bin192.E} (I : Inv W regs vs)
    (h : Hint) (o : Option Expr) (v : bin192.E) (hs : C.settle regs h o = some regs')
    (hv : ∀ e, o = some e → e.val W = v) : Inv W regs' (vs ++ [v]) := by
  unfold settle at hs
  split at hs
  · split at hs
    · rename_i e
      split at hs
      · cases hs
        exact I.push _ _ fun e' he => by cases he; rw [Expr.val_norm W H.zero_, hv e rfl]
      · rename_i a _
        split at hs
        · rename_i hz
          cases hs
          refine I.push _ _ fun e' he => ?_
          cases he
          have := isZero_val H _ _ hz
          rw [Expr.val_add, hv e rfl] at this
          exact (eq_of_add this).symm
        · cases hs
    · cases hs
  · cases hs
    exact I.push _ _ fun e he => by cases he

theorem word_back (x : GF2_64) : GF2_64.ofNat (BitVec.ofNat 64 x.val).toNat = x := by
  apply GF2_64.ext
  show (x.val % 2 ^ 64) % 2 ^ 64 = x.val
  rw [Nat.mod_mod, Nat.mod_eq_of_lt x.isLt]

theorem extAt_streams (s off : Nat) : extAt (F := bin192) (C.streams W) s off =
    K192.mk3 (W (C.wordAddr s off)) (W (C.wordAddr s (off + 1))) (W (C.wordAddr s (off + 2))) := by
  rw [extAt_bin192]
  unfold K192.ofWords streams
  rw [word_back, word_back, word_back]

theorem mk3_inj {a b c a' b' c' : GF2_64} (h : K192.mk3 a b c = K192.mk3 a' b' c') : a = a' ∧ b = b' ∧ c = c' := by
  have h1 : [a, b, c] = [a', b', c'] := congrArg Subtype.val h
  simpa using h1

/-- Address 0 holds the zero word. -/
theorem Holds.word (H : C.Holds W) : W 0 = zero :=
  (mk3_inj (show K192.mk3 (W 0) (W 1) (W 2) = K192.mk3 zero zero zero from H.zero_)).1

theorem xor_zero_eq {a b : Nat} (h : a ^^^ b = 0) : a = b := by
  rw [← Nat.xor_zero a, ← Nat.xor_self b, ← Nat.xor_assoc, h, Nat.zero_xor]

theorem rowCopy_val (H : C.Holds W) (r n a b c : Nat) (h : C.rows[r]? = some (rowCopy n a b c)) :
    mv W (32 * r) = K192.mk3 (CommRingOps.add (GF2_64.ofNat n) (W a)) (W b) (W c) := by
  have h1 : mv W (32 * r) = mv W 0 * mv W a + (K192.mk3 (CommRingOps.add (GF2_64.ofNat n) (W a)) (W b) (W c) : bin192.E) :=
    H.row r _ h
  rw [h1, H.zero_]; grind

theorem rowCompare_val (H : C.Holds W) (r n a b : Nat) (h : C.rows[r]? = some (rowCompare n a b)) :
    GF2_64.ofNat n = CommRingOps.add (W a) (W b) := by
  have h1 : (0 : bin192.E) = mv W 0 * mv W 0 +
      (K192.mk3 (CommRingOps.add (GF2_64.ofNat n) (CommRingOps.add (W a) (W b))) zero zero : bin192.E) := H.row r _ h
  rw [H.zero_] at h1
  have h2 : (K192.mk3 zero zero zero : bin192.E) =
      K192.mk3 (CommRingOps.add (GF2_64.ofNat n) (CommRingOps.add (W a) (W b))) zero zero := by
    refine Eq.trans (show _ = (0 : bin192.E) from rfl) (h1.trans ?_); grind
  have h3 := congrArg GF2_64.val (mk3_inj h2).1
  exact GF2_64.ext (xor_zero_eq h3.symm)

theorem step_val (H : C.Holds W) {regs regs' : Array (Option Expr)} {st : VSt bin192} (I : Inv W regs st.regs)
    (h : Hint) (op : VOp bin192) (hs : C.step regs h op = some regs') :
    Inv W regs' (vstep (C.streams W) st op).regs ∧ (st.ok = true → (vstep (C.streams W) st op).ok = true) := by
  cases op with
  | input s off =>
    refine ⟨?_, id⟩
    show Inv W regs' (st.regs ++ [extAt (F := bin192) (C.streams W) s off])
    simp only [step] at hs
    split at hs
    · rename_i r _
      split at hs
      · rename_i hr
        cases hs
        refine I.push _ _ fun e he => ?_
        cases he
        rw [Expr.val_atom, extAt_streams, rowCopy_val H r _ _ _ _ hr]
        congr 1
        exact GF2_64.ext (Nat.zero_xor _)
      · cases hs
    · split at hs
      · split at hs
        · rename_i a _
          split at hs
          · rename_i ha
            cases hs
            refine I.push _ _ fun e he => ?_
            cases he
            rw [Expr.val_atom, extAt_streams, ← ha.1, ha.2.1, ha.2.2]
            rfl
          · cases hs
        · cases hs
      · cases hs
        exact I.push _ _ fun e he => by cases he
  | const c => exact ⟨settle_val H I h _ _ hs fun e he => factor_val H c e he, id⟩
  | lin c ts =>
    refine ⟨settle_val H I h _ _ hs fun e he => ?_, id⟩
    split at he
    · obtain ⟨e0, h0, h1⟩ := Option.bind_eq_some_iff.mp he
      exact sumTerms_val H I ts e0 e c h1 (summand_val H c e0 h0)
    · cases he
  | mul a b =>
    refine ⟨settle_val H I h _ _ hs fun e he => ?_, id⟩
    split at he
    · obtain ⟨x, hx, h1⟩ := Option.bind_eq_some_iff.mp he
      obtain ⟨y, hy, h2⟩ := Option.bind_eq_some_iff.mp h1
      rw [Expr.val_mul W x y e h2, I.reg a x hx, I.reg b y hy]
    · cases he
  | zero a =>
    simp only [step] at hs
    split at hs
    · rename_i e he
      split at hs
      · rename_i hz
        cases hs
        refine ⟨I, fun hk => ?_⟩
        show (st.ok && decide (st.x a = 0)) = true
        rw [hk, I.reg a e he, isZero_val H e _ hz]; rfl
      · cases hs
    · cases hs
  | word s off w =>
    simp only [step] at hs
    split at hs
    · rename_i r _
      split at hs
      · rename_i hr
        cases hs
        refine ⟨I, fun hk => ?_⟩
        show (st.ok && decide (C.streams W s off = w)) = true
        rw [hk, Bool.true_and, decide_eq_true_eq]
        have h1 := congrArg GF2_64.val (rowCompare_val H r _ _ _ hr)
        rw [H.word] at h1
        have h2 : w.toNat % 2 ^ 64 = (W (C.wordAddr s off)).val := h1.trans (Nat.xor_zero _)
        unfold streams
        rw [← h2, Nat.mod_eq_of_lt w.isLt]
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · cases hs
    · cases hs

theorem runs_val (H : C.Holds W) : ∀ (ops : List (VOp bin192)) (hs : List Hint) (regs : Array (Option Expr))
    (st : VSt bin192), Inv W regs st.regs → st.ok = true → C.runs regs ops hs = true →
      (ops.foldl (vstep (C.streams W)) st).ok = true
  | [], _, _, _, _, hk, _ => hk
  | _ :: _, [], _, _, _, _, h => by cases h
  | op :: ops, h :: hs, regs, st, I, hk, hr => by
    unfold runs at hr
    split at hr
    · rename_i regs' hs'
      have h1 := step_val H I h op hs'
      exact runs_val H ops hs regs' _ h1.1 (h1.2 hk) hr
    · cases hr

theorem programs_val (H : C.Holds W) : ∀ (ps : List (List (VOp bin192))) (hs : List (List Hint)),
    C.programs ps hs = true → ∀ p, p ∈ ps → accepts p (C.streams W)
  | [], _, _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, [], h, _, _ => by cases h
  | q :: ps, h :: hs, hc, p, hp => by
    unfold programs at hc
    rw [Bool.and_eq_true] at hc
    rcases List.mem_cons.mp hp with rfl | hp
    · exact runs_val H p h #[] ⟨[], true⟩ ⟨rfl, fun i e hi => by simp at hi⟩ rfl hc.1
    · exact programs_val H ps hs hc.2 p hp

theorem constWord_val (h0 : mv W 0 = 0) (row : ∀ r g, C.rows[r]? = some g → RowHolds W g r) (a n : Nat)
    (h : C.constWord a = some n) : W a = GF2_64.ofNat n := by
  have hz : mv W a = wordE n := by
    unfold constWord at h
    split at h
    · rename_i ha; cases h; rw [ha, h0, wordE_zero]
    split at h
    · rename_i g hg
      split at h
      · rename_i hc
        cases h
        have h1 : (rowExpr (a / 32) g).val W = 0 :=
          rowExpr_val W g _ (by rw [hc.2]; rfl) (by rw [hc.2]; rfl) (row _ g hg)
        rw [hc.2] at h1
        have h2 : wordE g.kappa + ((mv W (32 * (a / 32)) + (mv W 0 + (mv W 0 + 0))) + (mv W 0 * mv W 0 + 0)) = 0 := h1
        rw [h0, show 32 * (a / 32) = a by omega] at h2
        exact (eq_of_add (a := wordE g.kappa) (by grind)).symm
      · cases h
    · cases h
  exact (mk3_inj hz).1

theorem constOk_val (h0 : mv W 0 = 0) (row : ∀ r g, C.rows[r]? = some g → RowHolds W g r)
    (hZ : mv W (32 * 17) = K192.Z) (hZ2 : mv W (32 * 18) = K192.Z * K192.Z) (p : bin192.E × Nat)
    (h : C.constOk p = true) : mv W p.2 = p.1 := by
  have H : ({ C with consts := [] } : Circuit).Holds W := ⟨h0, row, fun _ h => absurd h List.not_mem_nil⟩
  unfold constOk at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨ha, h⟩
  · rw [h.1, h.2]; exact hZ
  · rw [h.1, h.2]; exact hZ2
  · have ha' : 32 * (p.2 / 32) = p.2 := by omega
    split at h
    · rename_i g hg
      rcases (by simpa only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] using h :
        (g = rowWord g.kappa ∧ p.1 = wordE g.kappa) ∨ _) with h | ⟨h1, h2⟩
      · have h1 : (rowExpr (p.2 / 32) g).val W = 0 :=
          rowExpr_val W g _ (by rw [h.1]; rfl) (by rw [h.1]; rfl) (row _ g hg)
        rw [h.1] at h1
        have h2 : wordE g.kappa + ((mv W (32 * (p.2 / 32)) + (mv W 0 + (mv W 0 + 0))) + (mv W 0 * mv W 0 + 0)) = 0 := h1
        rw [h0, ha'] at h2
        rw [h.2]
        exact (eq_of_add (a := wordE g.kappa) (by grind)).symm
      · split at h2
        · rename_i x y hx hy
          have h3 := rowCopy_val H (p.2 / 32) g.kappa 0 g.a2 g.a3 (h1 ▸ hg)
          rw [ha', H.word, constWord_val h0 row _ _ hx, constWord_val h0 row _ _ hy] at h3
          rw [h3, of_decide_eq_true h2]
          congr 1
          exact GF2_64.ext (Nat.xor_zero _)
        · cases h2
    · cases h

end Sound

/-- **What a memory on which every row holds says**: every program accepts the streams it holds, and the statement's words in stream 0 are
the public ones, and those of the wiring run the header's. -/
theorem check_sound (progs : List (List (VOp bin192))) (C : Circuit) (h : C.check progs = true)
    (W : Nat → GF2_64) (hrows : ∀ r, r < C.rows.size → RowHolds W (C.rows.getD r default) r)
    (h1 : memValue W (32 * 16) = one) (hZ : memValue W (32 * 17) = K192.Z)
    (hZ2 : memValue W (32 * 18) = CommRingOps.mul K192.Z K192.Z) :
    (∀ prog, prog ∈ progs → accepts prog (C.streams W)) ∧
      (∀ j, j < C.stmt.length →
        C.streams W 0 (C.stmt.getD j 0) = BitVec.ofNat 64 (W (32 * (19 + j / 3) + j % 3)).val) ∧
      ∀ i w, (i, w) ∈ C.wiring → C.streams W 0 (C.header + i) = C.streams W 0 w := by
  have row : ∀ r g, C.rows[r]? = some g → RowHolds W g r := fun r g hg => by
    obtain ⟨hr, he⟩ := Array.getElem?_eq_some_iff.mp hg
    have := hrows r hr
    rwa [Array.getD_eq_getD_getElem?, hg] at this
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, hc⟩, hp⟩, hs⟩, hw⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h0 : mv W 0 = 0 := by
    have h2 : mv W 0 = mv W (32 * 16) * mv W (32 * 16) + (wordE 1 + (mv W (32 * 16) + mv W (32 * 16))) := row 0 _ hz
    rw [show mv W (32 * 16) = 1 from h1, wordE_one] at h2
    rw [h2]; have := add_self 1; grind
  have H : C.Holds W := ⟨h0, row, fun p hp => constOk_val h0 row hZ hZ2 p (hc p hp)⟩
  have same : ∀ r a b, C.rows[r]? = some (rowCompare 0 a b) → (W a).val = (W b).val := fun r a b hr =>
    xor_zero_eq (congrArg GF2_64.val (rowCompare_val H r 0 a b hr)).symm
  refine ⟨programs_val H progs C.hints hp, fun j hj => ?_, fun i w hi => ?_⟩
  · unfold streams
    rw [same _ _ _ (hs j hj)]; rfl
  · obtain ⟨j, hj, he⟩ := List.getElem_of_mem hi
    have h2 := hw j hj
    rw [show C.wiring.getD j (0, 0) = (i, w) by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, he]; rfl] at h2
    unfold streams
    rw [same _ _ _ h2]

/-- Address 0 holds the zero word. -/
theorem check_zero (progs : List (List (VOp bin192))) (C : Circuit) (h : C.check progs = true)
    (W : Nat → GF2_64) (hrows : ∀ r, r < C.rows.size → RowHolds W (C.rows.getD r default) r)
    (h1 : memValue W (32 * 16) = one) : W 0 = zero := by
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  have h2 : mv W 0 = mv W (32 * 16) * mv W (32 * 16) + (wordE 1 + (mv W (32 * 16) + mv W (32 * 16))) := by
    obtain ⟨hr, _⟩ := Array.getElem?_eq_some_iff.mp hz
    have := hrows 0 hr
    rwa [Array.getD_eq_getD_getElem?, hz] at this
  rw [show mv W (32 * 16) = 1 from h1, wordE_one] at h2
  have h0 : mv W 0 = 0 := by rw [h2]; have := add_self 1; grind
  exact (mk3_inj (show K192.mk3 (W 0) (W 1) (W 2) = K192.mk3 zero zero zero from h0)).1

/-- **The lanes' rows hold the lanes**, and a value of stream 4 is one word of the 64 rows from `base` on. -/
theorem check_lanes (progs : List (List (VOp bin192))) (C : Circuit) (h : C.check progs = true)
    (W : Nat → GF2_64) (hrows : ∀ r, r < C.rows.size → RowHolds W (C.rows.getD r default) r)
    (h1 : memValue W (32 * 16) = one) (off R : Nat) (hl : C.lanes = some (off, R)) :
    R % 64 = 0 ∧ C.base % 64 = 0 ∧
      (∀ u, u < 64 → memValue W (32 * (R + u)) = extAt (F := bin192) (C.streams W) 0 (off + 3 * u)) ∧
      ∀ j, j < 192 → extAt (F := bin192) (C.streams W) 4 (3 * j) = K192.mk3 (W (32 * (C.base + j % 64) + j / 64)) zero zero := by
  have row : ∀ r g, C.rows[r]? = some g → RowHolds W g r := fun r g hg => by
    obtain ⟨hr, he⟩ := Array.getElem?_eq_some_iff.mp hg
    have := hrows r hr
    rwa [Array.getD_eq_getD_getElem?, hg] at this
  simp only [check, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hz, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hlan⟩ := h
  have h0 : mv W 0 = 0 := by
    have h2 : mv W 0 = mv W (32 * 16) * mv W (32 * 16) + (wordE 1 + (mv W (32 * 16) + mv W (32 * 16))) := row 0 _ hz
    rw [show mv W (32 * 16) = 1 from h1, wordE_one] at h2
    rw [h2]; have := add_self 1; grind
  have hw0 : W 0 = zero := (mk3_inj (show K192.mk3 (W 0) (W 1) (W 2) = K192.mk3 zero zero zero from h0)).1
  unfold lanesOk at hlan
  rw [hl] at hlan
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hlan
  obtain ⟨⟨⟨hR, hB⟩, hcopy⟩, hcol⟩ := hlan
  refine ⟨hR, hB, fun u hu => ?_, fun j hj => ?_⟩
  · have h2 : mv W (32 * (R + u)) = mv W 0 * mv W (C.wordAddr 0 (off + 3 * u)) +
        (K192.mk3 (CommRingOps.add (GF2_64.ofNat 0) (W (C.wordAddr 0 (off + 3 * u)))) (W (C.wordAddr 0 (off + 3 * u + 1)))
          (W (C.wordAddr 0 (off + 3 * u + 2))) : bin192.E) := row _ _ (hcopy u hu)
    rw [extAt_streams]
    show mv W (32 * (R + u)) = _
    rw [h2, h0, show GF2_64.ofNat 0 = zero from rfl, show CommRingOps.add zero (W (C.wordAddr 0 (off + 3 * u))) = W (C.wordAddr 0 (off + 3 * u)) from
      GF2_64.ext (Nat.zero_xor _)]
    grind
  · obtain ⟨⟨ha, hb⟩, hc⟩ := hcol j hj
    rw [extAt_streams, ha, hb, hc, hw0]

end Circuit

/-! ## The compiler

Nothing is proved of it: what it returns is checked (`Circuit.check`). Equal values of all programs are one **value** (`Key`), numbered in the
order they first occur, and the values that a check depends on get rows. A sum used once is written out where it is used, and so is a product
that is only added to other things, where the rows of those sums have room for it: a row holds one product and two more terms beside its
constant, so a sum of `u` values and `p` products takes `max p (u - 1)` rows. Pairs of values that several long sums share are summed once.

Rows are written with a stream's word at an address from `streamBase` on, and the words get their rows when each stream's are counted. -/

deriving instance Hashable for Gate

/-- The three words of a constant. -/
abbrev Words := Nat × Nat × Nat

def wordsOf (x : bin192.E) : Words :=
  match x.val with
  | [a, b, c] => (a.val, b.val, c.val)
  | _ => (0, 0, 0)

def wOne : Words := (1, 0, 0)

inductive Key where
  | input (s off : Nat)
  | mul (a b : Nat)
  | lin (c : Words) (ts : List (Nat × Words))
  deriving BEq, Hashable, Inhabited

/-- The values of the programs. Value 0 is zero and value 1 is one. -/
structure Values where
  ids : Std.HashMap Key Nat := {}
  keys : Array Key := #[]

def Values.id (v : Values) (k : Key) : Nat × Values :=
  match v.ids[k]? with
  | some i => (i, v)
  | none => let i := v.keys.size; (i, ⟨v.ids.insert k i, v.keys.push k⟩)

/-- What an operation is of the values: the value it makes or checks, and whether it makes it as the value's key says, not as a copy. -/
structure OpAt where
  value : Nat := 0
  own : Bool := false
  live : Bool := false
  deriving Inhabited

def termLe (a b : Nat × Words) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && (a.2.2.1 < b.2.2.1 ||
    (a.2.2.1 == b.2.2.1 && a.2.2.2 ≤ b.2.2.2)))))

/-- The values of one program's operations. -/
def valuesOf (v : Values) (prog : List (VOp bin192)) : Values × Array OpAt := Id.run do
  let mut v := v
  let mut regs : Array Nat := #[]
  let mut args : Array (Option Nat × List Nat) := #[]
  let mut out : Array OpAt := #[]
  for op in prog do
    match op with
    | .input s off =>
      let (i, v') := v.id (.input s off); v := v'
      args := args.push (some regs.size, []); regs := regs.push i; out := out.push ⟨i, true, false⟩
    | .const c =>
      let (i, v') := v.id (.lin (wordsOf c) []); v := v'
      args := args.push (some regs.size, []); regs := regs.push i; out := out.push ⟨i, false, false⟩
    | .lin c ts =>
      let mut c := wordsOf c
      let mut l : List (Nat × Words) := []
      for (x, k) in ts do
        let (x, k) := (regs.getD x 0, wordsOf k)
        if x == 0 || k == (0, 0, 0) then continue
        if x == 1 && k == wOne && c.2 == (0, 0) then c := (c.1 ^^^ 1, 0, 0) else l := (x, k) :: l
      let l' := cancel (l.mergeSort termLe)
      args := args.push (some regs.size, ts.map (·.1))
      match c, l' with
      | (0, 0, 0), [(x, (1, 0, 0))] => regs := regs.push x; out := out.push ⟨x, false, false⟩
      | _, _ =>
        let (i, v') := v.id (.lin c l'); v := v'
        regs := regs.push i; out := out.push ⟨i, true, false⟩
    | .mul x y =>
      args := args.push (some regs.size, [x, y])
      let (x, y) := (regs.getD x 0, regs.getD y 0)
      let (x, y) := (min x y, max x y)
      if x ≤ 1 then
        let i := if x == 0 then 0 else y
        regs := regs.push i; out := out.push ⟨i, false, false⟩
      else
        let (i, v') := v.id (.mul x y); v := v'
        regs := regs.push i; out := out.push ⟨i, true, false⟩
    | .zero a => args := args.push (none, [a]); out := out.push ⟨regs.getD a 0, false, true⟩
    | .word .. => args := args.push (none, []); out := out.push ⟨0, false, true⟩
  -- The registers a check depends on.
  let mut live := Array.replicate regs.size false
  for j in [0:args.size] do
    let i := args.size - 1 - j
    let (r, as) := args[i]!
    if (match r with | some r => live[r]! | none => true) then
      out := out.modify i ({ · with live := true })
      for a in as do live := live.setIfInBounds a true
  return (v, out)

/-- `1 + y`: the value `y`. -/
def near : Key → Option Nat
  | .lin (1, 0, 0) [(y, (1, 0, 0))] => some y
  | _ => none

/-- The values as sums of each other: value `i` is number `i + 1`, and the constants are numbered from `base` on. -/
structure Sums where
  base : Nat
  constIds : Std.HashMap Words Nat := {}
  constants : Array Words := #[]
  /-- The sum of a value's own key. -/
  body : Array Expr := #[]
  /-- What stands for the value where it is used. -/
  use : Array Expr := #[]
  deriving Inhabited

def Sums.const (s : Sums) (c : Words) : Nat × Sums :=
  match s.constIds[c]? with
  | some i => (i, s)
  | none =>
    let i := s.base + s.constants.size
    (i, { s with constIds := s.constIds.insert c i, constants := s.constants.push c })

def Expr.isSimple (e : Expr) : Bool :=
  match e with
  | ⟨0, [_], []⟩ => true
  | ⟨c, [], []⟩ => c ≤ 1
  | _ => false

/-- The sums, where the values of `rows` have rows of their own and the others are written out. -/
def sums (keys : Array Key) (live rows : Array Bool) : Sums := Id.run do
  let mut s : Sums := { base := keys.size + 1 }
  for i in [0:keys.size] do
    let mut e : Expr := {}
    if live[i]! then
      match keys[i]! with
      | .input .. => e := .atom (i + 1)
      | .mul a b => e := ((s.use[a]!.mul s.use[b]!).getD {}).norm
      | .lin c ts =>
        if c.2 == (0, 0) && (c.1 ≤ 1 || !ts.isEmpty) then e := { c := c.1 }
        else
          let (j, s') := s.const c; s := s'
          e := .atom j
        for (x, k) in ts do
          let mut f : Expr := { c := 1 }
          if k != wOne then
            let (j, s') := s.const k; s := s'
            f := .atom j
          e := ((f.mul s.use[x]!).getD {}).add e
        e := e.norm
    let u := if live[i]! && rows[i]! && !e.isSimple then .atom (i + 1) else e
    s := { s with body := s.body.push e, use := s.use.push u }
  return s

/-- The rows a sum of `p` products and `u` values takes. -/
def rowsFor (p u : Nat) : Nat := max (max p (u - 1)) 1

/-- Which values have rows of their own. -/
def ownRows (keys : Array Key) (live : Array Bool) (zeros : Array Nat) : Array Bool := Id.run do
  let n := keys.size
  let mut factor := Array.replicate n false
  let mut uses := Array.replicate n 0
  for i in [0:n] do
    if live[i]! then
      let single := fun (f : Array Bool) x => match near keys[x]! with
        | some y => f.set! y true
        | none => f.set! x true
      match keys[i]! with
      | .input .. => pure ()
      | .mul a b => factor := single (single factor a) b
      | .lin _ ts => for (x, k) in ts do
          if k == wOne then uses := uses.modify x (· + 1) else factor := single factor x
  for z in zeros do uses := uses.modify z (· + 1)
  for i in [0:n] do
    if live[i]! && uses[i]! ≥ 2 then
      if let some y := near keys[i]! then factor := factor.set! y true
  let mut rows := Array.replicate n false
  let mut size := Array.replicate n 1
  for i in [0:n] do
    match keys[i]! with
    | .input .. => pure ()
    | .mul .. => rows := rows.set! i true
    | .lin _ ts =>
      let t := ts.foldl (fun t (x, _) => t + if rows[x]! then 1 else size[x]!) 1
      size := size.set! i t
      rows := rows.set! i (factor[i]! || (uses[i]! ≥ 2 && (near keys[i]!).isNone) || t > 512)
  -- A product that is only added: in the sums that use it, if that takes fewer rows.
  let s := sums keys live rows
  let mut roots : Array Expr := #[]
  for i in [0:n] do
    if live[i]! && rows[i]! then
      if let .lin .. := keys[i]! then
        if !s.body[i]!.isSimple then roots := roots.push s.body[i]!
  for z in zeros do roots := roots.push s.use[z]!
  let mut inSums : Array (List Nat) := Array.replicate n []
  let mut count : Array (Nat × Nat) := #[]
  for r in [0:roots.size] do
    let e := roots[r]!
    count := count.push (e.prods.length, e.atoms.length)
    for a in e.atoms do
      if a ≤ n then
        if let .mul .. := keys[a - 1]! then inSums := inSums.modify (a - 1) (r :: ·)
  for i in [0:n] do
    if live[i]! && !factor[i]! then
      if let .mul .. := keys[i]! then
        let more := s.body[i]!.atoms.length
        let before := inSums[i]!.foldl (fun t r => let (p, u) := count[r]!; t + rowsFor p u) 1
        let after := inSums[i]!.foldl (fun t r => let (p, u) := count[r]!; t + rowsFor (p + 1) (u - 1 + more)) 0
        if after < before then
          rows := rows.set! i false
          for r in inSums[i]! do count := count.modify r fun (p, u) => (p + 1, u - 1 + more)
  return rows

/-- Pairs of numbers that several of the lists have, replaced by numbers of their own from `base` on, the most shared pair first:
the pairs, and the lists after. -/
def sharePairs (base : Nat) (lists : Array (List Nat)) : Array (Nat × Nat) × Array (List Nat) := Id.run do
  let pair := fun (a b : Nat) => if a < b then (a, b) else (b, a)
  let mut sets : Array (Std.HashSet Nat) := lists.map fun l => Std.HashSet.ofList l
  let mut occ : Std.HashMap Nat (List Nat) := {}
  let mut count : Std.HashMap (Nat × Nat) Nat := {}
  for i in [0:lists.size] do
    let a := lists[i]!.toArray
    for x in [0:a.size] do
      occ := occ.alter a[x]! fun l => some (i :: l.getD [])
      for y in [x + 1:a.size] do
        count := count.alter (pair a[x]! a[y]!) fun c => some (c.getD 0 + 1)
  let top := count.fold (fun m _ c => max m c) 0
  let mut buckets : Array (List (Nat × Nat)) := Array.replicate (top + 1) []
  for (p, c) in (count.toArray.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)) do
    if c ≥ 2 then buckets := buckets.modify c (p :: ·)
  let mut pairs : Array (Nat × Nat) := #[]
  for d in [0:top - 1] do
    let c := top - d
    while !buckets[c]!.isEmpty do
      let p := buckets[c]!.head!
      buckets := buckets.modify c List.tail
      let now := count.getD p 0
      if now < c then
        if now ≥ 2 then buckets := buckets.modify now (p :: ·)
        continue
      let new := base + pairs.size
      pairs := pairs.push p
      let mut touched : List Nat := []
      let mut seen : List Nat := []
      for i in occ.getD p.1 [] do
        if sets[i]!.contains p.1 && sets[i]!.contains p.2 then
          sets := sets.modify i fun s => (s.erase p.1).erase p.2
          for z in sets[i]!.toList do
            count := count.modify (pair p.1 z) (· - 1)
            count := count.modify (pair p.2 z) (· - 1)
            let q := pair new z
            unless count.contains q do seen := z :: seen
            count := count.alter q fun c => some (c.getD 0 + 1)
          sets := sets.modify i (·.insert new)
          touched := i :: touched
      count := count.insert p 0
      occ := occ.insert new touched
      for z in seen do
        let q := pair new z
        let m := count.getD q 0
        if m ≥ 2 then buckets := buckets.modify (min m c) (q :: ·)
  return (pairs, sets.map fun s => s.toList.mergeSort)

/-- The rows so far, and which row has a gate. -/
structure Rows where
  rows : Array Gate
  at_ : Std.HashMap Gate Nat := {}

def Rows.add (b : Rows) (g : Gate) : Nat × Rows :=
  match b.at_[g]? with
  | some r => (r, b)
  | none => let r := b.rows.size; (r, ⟨b.rows.push g, b.at_.insert g r⟩)

/-- Rows that sum `c`, the values at `atoms` and the products, the last with the sum as its value (`sv`) or with zero: all of them, the last
first. -/
def Rows.sum (b : Rows) (sv : Bool) (c : Nat) (atoms : List Nat) (prods : List (Nat × Nat)) : List Nat × Rows := Id.run do
  let n := rowsFor prods.length atoms.length
  let mut b := b
  let mut atoms := atoms
  let mut prods := prods
  let mut prev := 0
  let mut out := []
  for j in [0:n] do
    let (x, y) := prods.headD (0, 0)
    prods := prods.tail
    let a := atoms.headD 0
    atoms := atoms.tail
    if j == 0 then
      prev := atoms.headD 0
      atoms := atoms.tail
    let (r, b') := b.add ⟨if j == 0 then c else 0, x, y, a, prev, sv || j + 1 < n, false, false⟩
    b := b'
    prev := 32 * r
    out := r :: out
  return (out, b)

def streamBase : Nat := 2 ^ 48

/-- Word `off` of stream `s`, before the rows are counted. -/
def streamAddr (s off : Nat) : Nat := streamBase * (s + 1) + off

/-- Where a word of a stream is, before the programs' rows are counted: word `b` of row `r` of the rows that come after the programs', as
`32 r + b`, or a fixed address (address 0 is the zero word). -/
inductive Place where
  | after (a : Nat)
  | fixed (a : Nat)
  deriving Repr, Inhabited, BEq

/-- Of each word of each stream, where it is. -/
abbrev Layout := Array (Array Place)

/-- The address of each word of each stream, the rows after the programs' starting at row `base`. -/
def Layout.words (L : Layout) (base : Nat) : Array (Array Nat) :=
  L.map fun s => s.map fun
    | .after a => 32 * base + a
    | .fixed a => a

/-- The three words of a value from `off` of stream `s` are next to one another in a row after the programs'. -/
def Layout.together (L : Layout) (s off : Nat) : Bool :=
  match (L.getD s #[])[off]?, (L.getD s #[])[off + 1]?, (L.getD s #[])[off + 2]? with
  | some (.after a), some (.after b), some (.after c) => b == a + 1 && c == a + 2 && a % 32 + 2 < 27
  | _, _, _ => false

/-! ### The rows that hash

After the programs' rows come the rows of the calls that the proof's transcript and trees make (`Dsig.LastProof.KeccakSponge`): a call's first
state is a row, its twelve rounds the 25 rows after, and the words it absorbs are the first words of the row before its first state, or of
the first state itself when the call is the first of its chain. So a chain of `n` calls is `27 n - 1` rows. -/

/-- The first state of call `i` of a chain whose first call's first state is row `s0`. -/
def callRow (s0 i : Nat) : Nat := s0 + 27 * i

/-- The row that has the words call `i` absorbs. -/
def msgRow (s0 i : Nat) : Nat := if i = 0 then s0 else s0 + 27 * i - 1

/-- The last state of call `i`, whose first 17 words are what is drawn from it. -/
def outRow (s0 i : Nat) : Nat := callRow s0 i + 25

/-- The rows of a chain of `n` calls. -/
def chainRows (n : Nat) : Nat := if n = 0 then 0 else 27 * n - 1

/-- What a proof hashes. -/
structure Hashing where
  /-- Rows before the transcript's: 64 when the opening's claim is read by columns (stream 4), else none. -/
  lead : Nat := 0
  /-- The transcript's calls, in order: the words each absorbs, and whether it is drawn from. -/
  calls : List (Nat × Bool) := []
  /-- The trees' sponges, in order: the words of each block, all of 17 but the last, and the domain byte. -/
  sponges : List (List Nat × Nat) := []
  /-- The words of stream 5, each a word of stream 3 or the zero word: values made of words that are not next to one another in stream 3,
  a word alone or the last words of several digests. -/
  aliases : List (Option Nat) := []
  deriving Repr, Inhabited

namespace Hashing

variable (H : Hashing)

/-- The first row of each sponge, and the row after the last. -/
def spongeRows : List Nat × Nat :=
  H.sponges.foldl (fun (rs, next) (lens, _) => (rs ++ [next], next + chainRows lens.length)) ([], H.lead + chainRows H.calls.length)

/-- The rows that hash, the leading ones with them. -/
def rows : Nat := H.spongeRows.2

/-- Where the streams' words are. Stream 0 is what the transcript absorbs and stream 1 what it draws, 17 words a call that is drawn from.
Stream 2 has no word in these rows (`compile` gives it rows after them). Stream 3 is the trees': of each sponge the words of its blocks, then the 17 words of its last state.
Stream 4 is the 192 words of the leading rows, word `j` in block `j / 64` of row `j % 64`, each followed by two zero words, so that a value
read at `3 j` is that word alone. Stream 5 is the words `aliases` names: its word `i` is word `a` of stream 3, at that word's address, where
`aliases[i]` is `some a`, and else the zero word. -/
def layout : Layout := Id.run do
  let mut absorbed : Array Place := #[]
  let mut drawn : Array Place := #[]
  for ((len, sq), i) in H.calls.zipIdx do
    for j in [0:len] do absorbed := absorbed.push (.after (32 * msgRow H.lead i + j))
    if sq then
      for j in [0:17] do drawn := drawn.push (.after (32 * outRow H.lead i + j))
  let mut trees : Array Place := #[]
  for ((lens, _), s0) in H.sponges.zip H.spongeRows.1 do
    for (len, i) in lens.zipIdx do
      for j in [0:len] do trees := trees.push (.after (32 * msgRow s0 i + j))
    for j in [0:17] do trees := trees.push (.after (32 * outRow s0 (lens.length - 1) + j))
  let mut cols : Array Place := #[]
  if H.lead ≥ 64 then
    for j in [0:192] do cols := cols ++ #[.after (32 * (j % 64) + j / 64), .fixed 0, .fixed 0]
  let mut alone : Array Place := #[]
  for a in H.aliases do
    alone := alone.push (match a with
      | some a => trees.getD a (.fixed 0)
      | none => .fixed 0)
  return #[absorbed, drawn, #[], trees, cols, alone]

end Hashing

/-- The address, the streams' words where `words` has them. -/
def placed (words : Array (Array Nat)) (a : Nat) : Nat :=
  if a < streamBase then a else (words.getD (a / streamBase - 1) #[]).getD (a % streamBase) 0

/-- The words of each stream that are read, by the programs and by the statement's rows: one past the last. -/
def streamWords (progs : List (List (VOp bin192))) (absorbed : List Nat) : Array Nat :=
  progs.foldl (fun t p => p.foldl (fun t op => match op with
    | .input s off => t.modify s (max · (off + 3))
    | .word s off _ => t.modify s (max · (off + 1))
    | _ => t) t) #[absorbed.foldl (fun m a => max m (a + 1)) 0, 0, 0, 0, 0, 0]

/-! ## Which words are public -/

/-- What a last proof shows of a binary proof's statement. Its public words are what a receiver on L1 reads, in that receiver's order, and a
binary proof's statement has its own. -/
structure Shown where
  /-- Public word `j` is statement word `order[j]`. -/
  order : List Nat
  /-- Statement words that are not shown and are held to a constant. -/
  fixed : List (Nat × Nat) := []
  /-- Statement words that nobody is told: they are neither shown nor held, and whoever makes the proof has them as they come. -/
  own : List Nat := []

/-- All of a statement of `words` words, as it is. -/
def Shown.all (words : Nat) : Shown := { order := List.range words }

/-- The words that it says anything of. -/
def Shown.names (s : Shown) : List Nat := s.order ++ s.fixed.map (·.1) ++ s.own

/-- It is of statements of `words` words: every one of them is shown, held or named as the proof's own, and there are no others. -/
def Shown.covers (s : Shown) (words : Nat) : Bool := (List.range words).all (s.names.contains ·) && s.names.all (· < words)

/-- **No word of a statement is left out in silence.** -/
theorem Shown.covers_says {s : Shown} {words : Nat} (h : s.covers words = true) {i : Nat} (hi : i < words) :
    i ∈ s.order ∨ i ∈ s.fixed.map (·.1) ∨ i ∈ s.own := by
  simp only [Shown.covers, Shown.names, Bool.and_eq_true, List.all_eq_true, List.mem_range, List.contains_iff_mem, List.mem_append] at h
  exact or_assoc.mp (h.1 i hi)

theorem Shown.all_covers (words : Nat) : (Shown.all words).covers words = true := by
  simp [Shown.covers, Shown.names, Shown.all]

/-- The program that holds the fixed words of a statement at `header` in stream 0 to their constants. -/
def Shown.prog (s : Shown) (header : Nat) : List (VOp bin192) :=
  s.fixed.map fun p => .word 0 (header + p.1) (BitVec.ofNat 64 p.2)

/-- **What a custody vault reads** (`SettleStatementV3`: `SolanaLift.Vault.Clean.settle`, words 17 to 48 of a receipt) of the statement of a run
whose argument is the vault's address and whose outputs are the other twenty words: the vault's address, the root before, the root after, and the
outputs. The entry, the two arguments, the fuel that the run is given and its outcome are held to what they are of every batch, and the
two words of the run that are left, its result and its fuel at the end, are the proof's own. -/
def Shown.custody : Shown where
  order := [15, 16, 17, 18, 4, 5, 6, 7, 11, 12, 13, 14] ++ (List.range 20).map (19 + ·)
  fixed := [(0, 0), (1, 0), (2, 0), (3, 2 ^ 32), (10, 0)]
  own := [8, 9]

/-- The custody vault's 32 words are of 32 places, and with the constants they are all of the statement but the run's two. -/
theorem Shown.custody_covers : Shown.custody.order.length = 32 ∧ Shown.custody.order.Nodup ∧
    (∀ i, i < 39 → i ∈ Shown.custody.order ∨ i ∈ Shown.custody.fixed.map (·.1) ∨ i = 8 ∨ i = 9) ∧
    ∀ i ∈ Shown.custody.order, i < 39 ∧ i ∉ Shown.custody.fixed.map (·.1) ∧ i ≠ 8 ∧ i ≠ 9 := by
  decide

/-- **They are of statements of 39 words and of no others**: a book that says a word more is not emitted with that word left to its prover. -/
theorem Shown.custody_words (words : Nat) : Shown.custody.covers words = true ↔ words = 39 := by
  refine ⟨fun h => ?_, fun h => h ▸ by decide⟩
  have few : ¬ 39 < words := fun hw => absurd (Shown.covers_says h hw) (by decide)
  simp only [Shown.covers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 38 (by decide)
  omega

/-- The rows of the programs, of a statement of `words` words at `header` in stream 0 whose words `shown` are the public ones, and of the words the wiring run has again, for streams
laid out as `L` says with `after` rows after the programs'; and how many words of each stream are read. The words that are read and that `L`
does not have get rows after those, 25 words a row. `lanes` is the offset in stream 0 of the first of the opening's 64 lanes: each gets a row
that copies it, the 64 in a row from a multiple of 64. -/
def compile (progs : List (List (VOp bin192))) (header words : Nat) (shown : List Nat) (wiring : List (Nat × Nat)) (L : Layout) (after : Nat)
    (lanes : Option Nat := none) : Circuit × Array Nat := Id.run do
  -- Every word that is read has a place.
  let need := streamWords progs ((List.range words).map (header + ·) ++ wiring.map (·.2) ++ wiring.map (header + ·.1))
  let mut after := after
  let mut all : Layout := #[]
  for s in [0:need.size] do
    let have_ := L.getD s #[]
    let more := need[s]! - have_.size
    all := all.push (have_ ++ (Array.range more).map fun i => .after (32 * (after + i / 25) + i % 25))
    after := after + (more + 24) / 25
  let L := all
  -- The values.
  let mut v : Values := {}
  v := (v.id (.lin (0, 0, 0) [])).2
  v := (v.id (.lin wOne [])).2
  let mut ops : Array (Array OpAt) := #[]
  for p in progs do
    let (v', o) := valuesOf v p
    v := v'
    ops := ops.push o
  let keys := v.keys
  let n := keys.size
  let mut live := Array.replicate n false
  let mut isZero := Array.replicate n false
  for (p, o) in progs.zip ops.toList do
    let mut j := 0
    for op in p do
      let a := o[j]!
      if a.live then live := live.set! a.value true
      if let .zero _ := op then isZero := isZero.set! a.value true
      j := j + 1
  let zeros := (Array.range n).filter fun i => isZero[i]!
  let own := ownRows keys live zeros
  let s := sums keys live own
  -- The sums that get rows, and the pairs that long ones share.
  let hasRows := fun i => live[i]! && own[i]! && !s.body[i]!.isSimple
  let roots := ((Array.range n).filter hasRows).map (fun i => s.body[i]!) ++ zeros.map fun z => s.use[z]!
  let long := (Array.range roots.size).filter fun r => roots[r]!.atoms.length ≥ 3 && roots[r]!.prods.length + 1 < roots[r]!.atoms.length
  let firstPair := s.base + s.constants.size
  let (pairs, lists) := sharePairs firstPair (long.map fun r => roots[r]!.atoms)
  let mut atoms := roots.map (·.atoms)
  for (r, l) in long.zip lists do atoms := atoms.set! r l
  -- The rows.
  let mut b : Rows := { rows := (Array.replicate 32 default).set! 0 rowZero }
  let laneCopy := fun (off : Nat) => rowCopy 0 (streamAddr 0 off) (streamAddr 0 (off + 1)) (streamAddr 0 (off + 2))
  let isLane := fun (s off : Nat) => lanes.any fun o => s == 0 && o ≤ off && off < o + 192 && (off - o) % 3 == 0
  let mut laneRow := 0
  if let some o := lanes then
    b := { b with rows := b.rows ++ Array.replicate ((64 - b.rows.size % 64) % 64) default }
    laneRow := b.rows.size
    for u in [0:64] do
      let (_, b') := b.add (laneCopy (o + 3 * u)); b := b'
  let mut addr : Array Nat := Array.replicate (firstPair + pairs.size) 0
  let mut constRow : Std.HashMap Nat Nat := {}
  let mut consts : List (bin192.E × Nat) := []
  for (c, i) in s.constants.zipIdx do
    let mut a := 0
    if c == (0, 1, 0) then a := 32 * 17
    else if c == (0, 0, 1) then a := 32 * 18
    else if c.2 == (0, 0) then
      let (r, b') := b.add (rowWord c.1); b := b'
      a := 32 * r
      constRow := constRow.insert c.1 r
    else
      let mut ws : List Nat := []
      for w in [c.2.2, c.2.1] do
        if w == 0 then ws := 0 :: ws
        else
          let (r, b') := b.add (rowWord w); b := b'
          ws := 32 * r :: ws
      let (r, b') := b.add (rowCopy c.1 0 (ws.getD 0 0) (ws.getD 1 0)); b := b'
      a := 32 * r
    addr := addr.set! (s.base + i) a
    consts := (K192.ofWords c.1 c.2.1 c.2.2, a) :: consts
  let mut hints : Array Hint := Array.replicate n {}
  let mut pairRows : Array (List Nat) := Array.replicate pairs.size []
  let mut zeroRows : Std.HashMap Nat (List Nat) := {}
  let mut root := 0
  -- The values in order, then the checks.
  for t in [0:n + zeros.size] do
    let i := if t < n then t else zeros[t - n]!
    let input := match keys[i]! with
      | .input s off => some (s, off)
      | _ => none
    if t < n && live[i]! && input.isSome then
      let (s, off) := input.getD (0, 0)
      if L.together s off && !isLane s off then
        addr := addr.set! (i + 1) (streamAddr s off)
        hints := hints.set! i { at_ := some (streamAddr s off) }
      else
        let (r, b') := b.add (rowCopy 0 (streamAddr s off) (streamAddr s (off + 1)) (streamAddr s (off + 2))); b := b'
        addr := addr.set! (i + 1) (32 * r)
        hints := hints.set! i { rows := [r] }
    else if t ≥ n || hasRows i then
      let e := roots[root]!
      let as := atoms[root]!
      root := root + 1
      -- The pairs this sum is the first to use. A pair is made of earlier numbers.
      let mut need : List Nat := as.filter (· ≥ firstPair)
      let mut todo : List Nat := []
      while !need.isEmpty do
        let p := need.head!
        need := need.tail
        if pairRows[p - firstPair]!.isEmpty then
          todo := p :: todo
          let (x, y) := pairs[p - firstPair]!
          need := [x, y].filter (· ≥ firstPair) ++ need
      for p in todo.mergeSort do
        if pairRows[p - firstPair]!.isEmpty then
          let (x, y) := pairs[p - firstPair]!
          let (r, b') := b.sum true 0 [addr[x]!, addr[y]!] []; b := b'
          addr := addr.set! p (32 * r.headD 0)
          let under := fun q => if q ≥ firstPair then pairRows[q - firstPair]! else []
          pairRows := pairRows.set! (p - firstPair) (r ++ under x ++ under y)
      if e != {} then
        let (r, b') := b.sum (t < n) e.c (as.map (addr[·]!)) (e.prods.map fun (x, y) => (addr[x]!, addr[y]!)); b := b'
        let rows := r ++ (as.filter (· ≥ firstPair)).flatMap fun p => pairRows[p - firstPair]!
        if t < n then
          addr := addr.set! (i + 1) (32 * r.headD 0)
          hints := hints.set! i { at_ := some (32 * r.headD 0), rows }
        else zeroRows := zeroRows.insert i rows
  -- How the rows account for each operation.
  let mut out : List (List Hint) := []
  for (p, o) in progs.zip ops.toList do
    let mut j := 0
    let mut hs : Array Hint := #[]
    for op in p do
      let a := o[j]!
      j := j + 1
      match op with
      | .zero _ => hs := hs.push { rows := zeroRows.getD a.value [] }
      | .word s off w =>
        let (r, b') := b.add (rowCompare w.toNat (streamAddr s off) 0); b := b'
        hs := hs.push { rows := [r] }
      | .lin .. =>
        if !a.live then hs := hs.push { live := false }
        else if !a.own then hs := hs.push {}
        else match keys[a.value]! with
          | .lin c [] => hs := hs.push (if c.2 == (0, 0) then
              (match constRow[c.1]? with | some r => { at_ := some (32 * r), rows := [r] } | none => {}) else {})
          | _ => hs := hs.push hints[a.value]!
      | _ => hs := hs.push (if !a.live then { live := false } else if a.own then hints[a.value]! else {})
    out := hs.toList :: out
  let stmt := shown.map (header + ·)
  let stmtRow := b.rows.size
  let mut rows := b.rows
  for (a, j) in stmt.zipIdx do rows := rows.push (rowCompare 0 (streamAddr 0 a) (Circuit.stmtAddr j))
  let wiringRow := rows.size
  for (i, w) in wiring do rows := rows.push (rowCompare 0 (streamAddr 0 (header + i)) (streamAddr 0 w))
  -- The rows that hash start at a multiple of 64.
  let base := (rows.size + 63) / 64 * 64
  let table := L.words base
  let at_ := placed table
  let gates := rows.map fun g => { g with a0 := at_ g.a0, a1 := at_ g.a1, a2 := at_ g.a2, a3 := at_ g.a3 }
  let accounts := out.reverse.map fun hs => hs.map fun h => { h with at_ := h.at_.map at_ }
  let k := Nat.log2 (base + after - 1) + 1
  let C : Circuit :=
    { rows := gates, k := k, words := table, base := base, consts := consts, hints := accounts, stmt := stmt, stmtRow := stmtRow,
      header := header, wiring := wiring, wiringRow := wiringRow, lanes := lanes.map fun o => (o, laneRow) }
  return (C, need)

/-- Every row reads values of rows before it, public rows or streams' words: a prover fills the streams' words and then the programs' rows
in one pass. -/
def Circuit.inOrder (C : Circuit) : Bool :=
  (List.range C.rows.size).all fun r =>
    let g := C.gate r
    r == 0 || [g.a0, g.a1, g.a2, g.a3].all fun a => let q := a / 32; q < r || (16 ≤ q && q < 32) || C.base ≤ q

#assert_std_axioms Circuit.check_ok Circuit.check_size Circuit.check_stmt Circuit.check_sound Circuit.check_zero Circuit.check_lanes Shown.covers_says Shown.all_covers Shown.custody_covers Shown.custody_words compile

end PanZk.Zkvm.LastProofSteps
