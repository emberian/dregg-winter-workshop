-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Compiler.SlabSupercompile
import Dsig.Tactics.StdAxioms
import Dsig.Tooth

/-!
# `Dsig.Compiler.SlabSlim`: fewer rows for the same statement, and the order of its words

Four passes over a circuit of AND rows and products (`Rows`) whose rows come in the order in which they were made, each in
one sweep, and each a function that the kernel can compute, so that a theorem about a compiled circuit can have the
circuit in it.

* `trim` drops what defines a word that nothing needs, from the last row to the first (`trim_same`).
* `share` puts tests into shared rows. A test is a row `a ∧ b = 0` whose sides have one bit in common: it says something
  of that bit alone. Moved to different bits, sixty-four tests are one row, whatever their masks; tests in a line that
  have a mask in common read it in one term (`share_same`).
* `renumber` gives the words that are left the numbers from 0 on, in the same order (`renumber_same`).
* `order` says which row or product defines each word, one after another. It is searched, and `ordered` checks it: then a run of the
  definitions computes every word from the first `n` (`runOk_of_ordered`).

`slim` is the first three: `slim_same`, `slim_wf`.
-/

namespace Dsig.Compiler.SlabSlim

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabGadgets Dsig.Compiler.SlabDsl Dsig.Compiler.SlabCall Dsig.Compiler.SlabSupercompile
open Dsig.Compiler.WRegion.Slab (support)

set_option autoImplicit false

/-- A circuit without blocks, tables and calls. -/
structure Rows where
  words : Nat
  pub : List Nat
  ands : List SlabAndRow
  muls : List SlabMul64Row
  deriving Repr, Inhabited

def Rows.circuit (c : Rows) : Circuit := ⟨{ numWords := c.words, pubIoWords := c.pub, andRows := c.ands, mulRows := c.muls }, []⟩

/-! ## Rows and products in one list -/

inductive Item where
  | row (r : SlabAndRow)
  | mul (m : SlabMul64Row)

def Item.words : Item → List Nat
  | .row r => rowWords r
  | .mul m => mulWords m

/-- The last word that it reads or defines. -/
def Item.top (x : Item) : Nat := x.words.foldl max 0

def lowWord (m : SlabMul64Row) : Nat :=
  match m.lo.terms with
  | (i, _) :: _ => i
  | [] => 0

/-- The products up to the first whose low half is after word `t`, and the rest. -/
def splitMuls (t : Nat) : List SlabMul64Row → List SlabMul64Row × List SlabMul64Row
  | [] => ([], [])
  | m :: ms => if lowWord m ≤ t then let q := splitMuls t ms; (m :: q.1, q.2) else ([], m :: ms)

/-- Each product before the first row that can read it. -/
def weave : List SlabAndRow → List SlabMul64Row → List Item
  | [], ms => ms.map .mul
  | r :: rs, ms => let q := splitMuls (Item.row r).top ms; q.1.map .mul ++ .row r :: weave rs q.2

def rowsOf (xs : List Item) : List SlabAndRow := xs.filterMap fun
  | .row r => some r
  | _ => none

def mulsOf (xs : List Item) : List SlabMul64Row := xs.filterMap fun
  | .mul m => some m
  | _ => none

/-! ## What nothing needs -/

/-- The list turned around, each item with a word after all words of the items before it. -/
def annotate : List Item → Nat → List (Item × Nat) → List (Item × Nat)
  | [], _, acc => acc
  | x :: xs, n, acc => onNat (max n (x.top + 1)) fun n' => annotate xs n' ((x, n) :: acc)

def definesAny (z : Nat) (r : SlabAndRow) : Bool := Kind.row.defines z r || Kind.carry.defines z r || Kind.sum.defines z r

/-- The item defines words that no item before it has, and that are not among the words `live`, given as bits. -/
def idle (live bound : Nat) : Item → Bool
  | .row r => let z := (Item.row r).top; decide (bound ≤ z) && !live.testBit z && definesAny z r
  | .mul m =>
    match mulOut m with
    | some (lo, hi) => decide (bound ≤ lo) && decide (bound ≤ hi) && !live.testBit lo && !live.testBit hi && mulDefines lo hi m
    | none => false

def setBits (live : Nat) (is : List Nat) : Nat := is.foldl (fun n i => n ||| 1 <<< i) live

/-- The items that are needed for the words `live`, the last item first. -/
def needed : List (Item × Nat) → Nat → List Item
  | [], _ => []
  | (x, n) :: xs, live => if idle live n x then needed xs live else onNat (setBits live x.words) fun l => x :: needed xs l

def trim (c : Rows) : Rows :=
  let xs := (needed (annotate (weave c.ands c.muls) 0 []) (setBits 0 c.pub)).reverse
  { c with ands := rowsOf xs, muls := mulsOf xs }

/-! ## Tests in one row -/

/-- `bit` of `a` and of `b` are not both set. -/
structure Test where
  a : SlabLin
  b : SlabLin
  bit : Nat

/-- The test that a row is, when its sides have one bit in common. -/
def test? (r : SlabAndRow) : Option Test :=
  if r.c = SlabLin.zero then
    let p := (support r.a &&& support r.b).toNat
    if p = 1 <<< p.log2 ∧ p.log2 < 64 then some ⟨r.a, r.b, p.log2⟩ else none
  else none

/-- The test of a remainder, which has to stay as it is for the division to be found by its rows (`SlabCall.divOk`). -/
def ofDivision (r : SlabAndRow) : Bool :=
  match r.a.terms with
  | [(x, _)] => r.b == (SlabDiv.topMask (x - 7)).not
  | _ => false

/-- Bit `s` at each of the bits `k .. k + n - 1`. -/
def spread (s k n : Nat) : SlabShiftOp :=
  .rsm ⟨(s + 1) % 64, Nat.mod_lt _ (by decide)⟩ 63 ⟨6, ⟨k % 64, Nat.mod_lt _ (by decide)⟩, ⟨(n - 1) % 64, Nat.mod_lt _ (by decide)⟩⟩

/-- Bit `j` of `l` at each of the bits `k .. k + n - 1`. -/
def spreadF (l : SlabLin) (j k n : Nat) : SlabLin :=
  ⟨if l.constWord.getLsbD j then BitVec.ofNat 64 ((2 ^ n - 1) <<< k) else 0#64,
    l.terms.filterMap fun t => (t.2.src j).map fun s => (t.1, spread s k n)⟩

/-- A form's bit `j` for the bits `k .. k + n - 1`. -/
structure Seg where
  l : SlabLin
  j : Nat
  k : Nat
  n : Nat

/-- One bit after another, the first at bit `k`; the same bit of the same form again is one piece. -/
def segs : List (SlabLin × Nat) → Nat → List Seg
  | [], _ => []
  | (l, j) :: ts, k =>
    match segs ts (k + 1) with
    | [] => [⟨l, j, k, 1⟩]
    | s :: ss => if l = s.l ∧ j = s.j then ⟨l, j, k, s.n + 1⟩ :: ss else ⟨l, j, k, 1⟩ :: s :: ss

def spreadAll (ts : List (SlabLin × Nat)) : SlabLin := (segs ts 0).foldr (fun s l => (spreadF s.l s.j s.k s.n).xor l) SlabLin.zero

/-- The list in pieces of sixty-four, of which the first has `k` already. -/
def chunk : List Test → Nat → List Test × List (List Test)
  | [], _ => ([], [])
  | t :: ts, k => if k = 63 then let q := chunk ts 0; ([t], q.1 :: q.2) else let q := chunk ts (k + 1); (t :: q.1, q.2)

def sharedRow (ts : List Test) : SlabAndRow :=
  ⟨spreadAll (ts.map fun t => (t.a, t.bit)), spreadAll (ts.map fun t => (t.b, t.bit)), SlabLin.zero⟩

def moves (r : SlabAndRow) : Option Test := if ofDivision r then none else test? r

def share (c : Rows) : Rows :=
  let q := chunk (c.ands.filterMap moves) 0
  { c with ands := (c.ands.filter fun r => (moves r).isNone) ++ ((q.1 :: q.2).filter fun ts => !ts.isEmpty).map sharedRow }

/-! ## New numbers -/

/-- For each of `n` words from `i` on, how many of the words `live` are before it, `k` of them before `i`. -/
def ranks (live : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n + 1, i, k => k :: (if live.testBit i then onNat (k + 1) (ranks live n (i + 1)) else ranks live n (i + 1) k)

def Rows.reads (c : Rows) : List Nat := c.pub ++ c.ands.flatMap rowWords ++ c.muls.flatMap mulWords

/-- The words that the circuit reads, as bits. -/
def Rows.live (c : Rows) : Nat :=
  c.muls.foldl (fun l m => onNat (setBits l (mulWords m)) id) (c.ands.foldl (fun l r => onNat (setBits l (rowWords r)) id) (setBits 0 c.pub))

def renumber (c : Rows) : Rows :=
  let t := Table.of (ranks c.live (c.words + 1) 0 0)
  let ρ := fun i => onNat i fun i => (t.at i).getD 0
  { words := ρ c.words, pub := c.pub.map ρ, ands := c.ands.map (renRow ρ), muls := c.muls.map (renMul ρ) }

def slim (c : Rows) : Rows := renumber (share (trim c))

/-! ## The order -/

/-- A definition, with the places of a division's first row and of its product. -/
abbrev Placed := Def × Nat × Nat

def firstWord (l : SlabLin) : Nat :=
  match l.terms with
  | (i, _) :: _ => i
  | [] => 0

/-- The definitions of the words from `f` on: `i` and `j` are the places of the next row and product, `p` the row before. -/
def order : List Item → Nat → Nat → Nat → Nat → List Placed
  | [], _, _, _, _ => []
  | .mul m :: xs, i, j, f, p =>
    if lowWord m = f then (.mul j, 0, 0) :: onNat (f + 2) fun f => order xs i (j + 1) f p else order xs i (j + 1) f p
  | .row r :: xs, i, j, f, p =>
    let z := (Item.row r).top
    let next := fun f => order xs (i + 1) j f (firstWord r.a)
    if z < f then next f else
    if rowDefines z r then (.row z i, 0, 0) :: onNat (f + 1) next else
    if (carryStep z r).wf then (.carry z i, 0, 0) :: onNat (f + 1) next else
    if sumDefines z r then (.sum z i, 0, 0) :: onNat (f + 1) next else
    -- the quotient of a division, which its rows ask to be 0 for some divisors before they say what it is
    match xs with
    | .mul m :: .row _ :: .row r3 :: _ =>
      (if firstWord r.b + 2 = f then (.div f (f + 1) p (firstWord m.rhs), i - 2, j) else (.wdiv f (f + 1) p (firstWord r3.a) (firstWord m.rhs), i - 1, j)) ::
        onNat (f + 2) next
    | _ => []

/-- The rows from place `h` on. -/
def rowsAt (R : Table SlabAndRow) : Nat → List SlabAndRow → Bool
  | _, [] => true
  | h, r :: rs => R.at h == some r && rowsAt R (h + 1) rs

/-- The step of a definition (`SlabCall.Circuit.step`), read off tables. -/
def stepAt (R : Table SlabAndRow) (M : Table SlabMul64Row) : Placed → Option Step
  | (.row z i, _) => (R.at i).map (Step.row z)
  | (.carry z i, _) => (R.at i).map (carryStep z)
  | (.sum z i, _) => (R.at i).map (Step.sum z)
  | (.mul j, _) =>
    match M.at j with
    | some m => (mulOut m).map fun p => .mul p.1 p.2 m
    | none => none
  | (.div q r n d, h, j) =>
    let st := (SlabDiv.divW n d).run { nextWord := q - 2 }
    if decide (2 ≤ q) && r == q + 1 && rowsAt R h st.2.rowsRev.reverse && st.2.mulRowsRev.all (fun m => M.at j == some m) then some (.call divRun [n, d] [q, r]) else none
  | (.wdiv q r hi lo d, h, j) =>
    if decide (1 ≤ q) && r == q + 1 && rowsAt R h (SlabDivWide.rows hi lo d (q - 1)) && M.at j == some (SlabDivWide.mulRow d (q - 1)) then
      some (.call SlabDivWide.wdivRun [hi, lo, d] [q, r]) else none
  | _ => none

/-- Each step reads words before word `f` and defines those from `f` on, up to word `n`. -/
def ordered (R : Table SlabAndRow) (M : Table SlabMul64Row) (n : Nat) : List Placed → Nat → Bool
  | [], f => f == n
  | x :: xs, f =>
    match stepAt R M x with
    | some s => s.wf && s.reads.all (fun i => decide (i < f)) && s.dsts == List.range' f s.dsts.length && onNat (f + s.dsts.length) (ordered R M n xs)
    | none => false

def Rows.order (c : Rows) (n : Nat) : List Placed := SlabSlim.order (weave c.ands c.muls) 0 0 n 0
def Rows.ordered (c : Rows) (ds : List Placed) (n : Nat) : Bool := SlabSlim.ordered (.of c.ands) (.of c.muls) c.words ds n

/-! ## What a circuit says -/

def Rows.Sat (c : Rows) (v : List (BitVec 64)) (w : Nat → BitVec 64) : Prop :=
  v = c.pub.map w ∧ (∀ r ∈ c.ands, r.Sat w) ∧ ∀ m ∈ c.muls, m.Sat w

theorem circuit_sat (c : Rows) (v : List (BitVec 64)) (w : Nat → BitVec 64) : c.circuit.Sat v w ↔ c.Sat v w := by
  rw [Rows.circuit, Circuit.sat_base, sat_iff_pubIo]
  simp [Rows.Sat, SlabCircuit.allAndRows, SlabCircuit.allShoutReads]

/-- The two have a witness on the same public words. -/
def Rows.Same (a b : Rows) : Prop := ∀ v, (∃ w, a.Sat v w) ↔ ∃ w, b.Sat v w

theorem Rows.Same.trans {a b c : Rows} (h : a.Same b) (k : b.Same c) : a.Same c := fun v => (h v).trans (k v)

/-- It reads words that it has. -/
structure Rows.WF (c : Rows) : Prop where
  pub : ∀ i ∈ c.pub, i < c.words
  ands : ∀ r ∈ c.ands, ∀ i ∈ rowWords r, i < c.words
  muls : ∀ m ∈ c.muls, ∀ i ∈ mulWords m, i < c.words

theorem Rows.WF.circuit {c : Rows} (h : c.WF) : c.circuit.base.WF := by
  have lin : ∀ l : SlabLin, (∀ i ∈ linWords l, i < c.words) → l.Bounded c.words := fun l h t ht => h _ (List.mem_map.2 ⟨t, ht, rfl⟩)
  refine ⟨h.pub, fun r hr => ?_, fun m hm => ?_, fun _ ht => (nomatch ht), fun r hr => by simp [SlabCircuit.allShoutReads, Rows.circuit] at hr⟩
  · have k := h.ands r (by simpa [SlabCircuit.allAndRows, Rows.circuit] using hr)
    exact ⟨lin _ fun i hi => k i (memL (memL hi)), lin _ fun i hi => k i (memL (memR hi)), lin _ fun i hi => k i (memR hi)⟩
  · have k := h.muls m hm
    exact ⟨lin _ fun i hi => k i (memL (memL (memL hi))), lin _ fun i hi => k i (memL (memL (memR hi))), lin _ fun i hi => k i (memL (memR hi)),
      lin _ fun i hi => k i (memR hi)⟩

/-! ## `trim` -/

def Item.Sat (w : Nat → BitVec 64) : Item → Prop
  | .row r => r.Sat w
  | .mul m => m.Sat w

theorem Item.sat_congr {x : Item} {w w' : Nat → BitVec 64} (h : ∀ i ∈ x.words, w i = w' i) : x.Sat w ↔ x.Sat w' := by
  cases x
  · exact row_sat_congr h
  · exact mul_sat_congr h

theorem le_foldl_max : ∀ (l : List Nat) (n : Nat), n ≤ l.foldl max n ∧ ∀ i ∈ l, i ≤ l.foldl max n
  | [], n => ⟨Nat.le_refl _, fun _ h => (nomatch h)⟩
  | a :: l, n => by
    obtain ⟨h1, h2⟩ := le_foldl_max l (max n a)
    rw [List.foldl_cons]
    exact ⟨by omega, List.forall_mem_cons.2 ⟨by omega, h2⟩⟩

theorem Item.le_top {x : Item} {i : Nat} (h : i ∈ x.words) : i ≤ x.top := (le_foldl_max x.words 0).2 i h

theorem splitMuls_append (t : Nat) : ∀ ms, (splitMuls t ms).1 ++ (splitMuls t ms).2 = ms
  | [] => rfl
  | m :: ms => by
    unfold splitMuls
    split
    · exact congrArg (m :: ·) (splitMuls_append t ms)
    · rfl

theorem mem_weave {x : Item} : ∀ {rs : List SlabAndRow} {ms : List SlabMul64Row}, x ∈ weave rs ms ↔ (∃ r ∈ rs, x = .row r) ∨ ∃ m ∈ ms, x = .mul m
  | [], ms => by simp [weave, eq_comm]
  | r :: rs, ms => by
    unfold weave
    dsimp only
    rw [List.mem_append, List.mem_cons, mem_weave]
    generalize hq : splitMuls (Item.row r).top ms = q
    have e := splitMuls_append (Item.row r).top ms
    rw [hq] at e
    rw [← e]
    simp only [List.mem_map, List.mem_cons, List.mem_append, or_and_right, exists_or, exists_eq_left]
    simp only [eq_comm (a := x)]
    constructor
    · rintro (h | h | h | h)
      · exact .inr (.inl h)
      · exact .inl (.inl h)
      · exact .inl (.inr h)
      · exact .inr (.inr h)
    · rintro ((h | h) | h | h)
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inl h
      · exact .inr (.inr (.inr h))

/-- What `annotate` says of its list. -/
def Bounds : List (Item × Nat) → Prop
  | [] => True
  | (_, n) :: l => (∀ y ∈ l, ∀ i ∈ y.1.words, i < n) ∧ Bounds l

theorem annotate_spec : ∀ (xs : List Item) (n : Nat) (acc : List (Item × Nat)), Bounds acc → (∀ y ∈ acc, ∀ i ∈ y.1.words, i < n) →
    Bounds (annotate xs n acc) ∧ (annotate xs n acc).map (·.1) = xs.reverse ++ acc.map (·.1)
  | [], _, _, h, _ => ⟨h, rfl⟩
  | x :: xs, n, acc, h, hn => by
    unfold annotate
    rw [onNat_eq]
    obtain ⟨h1, h2⟩ := annotate_spec xs (max n (x.top + 1)) ((x, n) :: acc) ⟨hn, h⟩ (List.forall_mem_cons.2
      ⟨fun i (hi : i ∈ x.words) => by have : i ≤ x.top := Item.le_top hi; omega, fun y hy i hi => by have := hn y hy i hi; omega⟩)
    exact ⟨h1, by rw [h2, List.reverse_cons, List.append_assoc]; rfl⟩

/-- Starting with no rows, the pass establishes every strict bound itself and
preserves the exact reverse order, including repeated rows. -/
theorem annotate_trim (xs : List Item) :
    Bounds (annotate xs 0 []) ∧ (annotate xs 0 []).map (·.1) = xs.reverse := by
  simpa only [List.map_nil, List.append_nil] using
    annotate_spec xs 0 [] trivial fun _ h => (nomatch h)

/-- A second assignment to word 7 cannot be dropped. Using the old maximum
instead of its successor would let the backward scan discard both assignments. -/
#tooth repeated_write_needs_strict_bound :
    let x := Item.row ⟨.zero, .zero, .word 7⟩
    let y := Item.row ⟨.const 1#64, .const 1#64, .word 7⟩
    needed (annotate [x, y] 0 []) 0 = [y, x] ∧
    ¬ Bounds [(y, 7), (x, 0)] ∧ needed [(y, 7), (x, 0)] 0 = [] ∧
    ¬ ∃ w, x.Sat w ∧ y.Sat w := by
  refine ⟨rfl, fun h => ?_, rfl, ?_⟩
  · exact Nat.lt_irrefl 7 (h.1 _ List.mem_cons_self 7 List.mem_cons_self)
  · rintro ⟨w, hx, hy⟩
    simp [Item.Sat, SlabAndRow.Sat, eval_zero, eval_const, eval_word] at hx hy
    simp [hx] at hy

theorem setBits_testBit (i : Nat) : ∀ (is : List Nat) (live : Nat), (setBits live is).testBit i = true ↔ live.testBit i = true ∨ i ∈ is
  | [], live => by simp [setBits]
  | j :: is, live => by
    have ih := setBits_testBit i is (live ||| 1 <<< j)
    unfold setBits at ih ⊢
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, or_assoc,
      eq_comm (a := j)]

/-- An idle item can be satisfied without a change to a word before the bound or to one that is needed. -/
theorem idle_exists {live n : Nat} {x : Item} (h : idle live n x = true) (w : Nat → BitVec 64) :
    ∃ w', x.Sat w' ∧ (∀ i, i < n → w' i = w i) ∧ ∀ i, live.testBit i = true → w' i = w i := by
  cases x with
  | row r =>
    simp only [idle, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', definesAny, Bool.or_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    generalize (Item.row r).top = z at h1 h2 h3
    obtain ⟨v, hv⟩ : ∃ v, r.Sat (upd w z v) := by
      rcases h3 with (h | h) | h <;> exact Kind.exists_ h w
    refine ⟨upd w z v, hv, fun i hi => ?_, fun i hi => ?_⟩
    · simp [upd, show i ≠ z by omega]
    · have : i ≠ z := fun e => by rw [e, h2] at hi; cases hi
      simp [upd, this]
  | mul m =>
    simp only [idle] at h
    split at h
    · rename_i lo hi _
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hd⟩ := h
      simp only [mulDefines, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hd
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hlo, hhi⟩, hne⟩, -⟩, -⟩, a1⟩, a2⟩, b1⟩, b2⟩ := hd
      have agree : ∀ i, i ≠ lo → i ≠ hi → upd (upd w lo (mulLo m w)) hi (mulHi m w) i = w i := fun i k1 k2 => by simp [upd, k1, k2]
      refine ⟨upd (upd w lo (mulLo m w)) hi (mulHi m w), ?_, fun i hi' => agree i (by omega) (by omega), fun i hi' =>
        agree i (fun e => by rw [e, h3] at hi'; cases hi') fun e => by rw [e, h4] at hi'; cases hi'⟩
      have la : m.lhs.eval (upd (upd w lo (mulLo m w)) hi (mulHi m w)) = m.lhs.eval w := eval_congr fun i hi' => agree i (fun e => a1 (e ▸ hi')) fun e => a2 (e ▸ hi')
      have lb : m.rhs.eval (upd (upd w lo (mulLo m w)) hi (mulHi m w)) = m.rhs.eval w := eval_congr fun i hi' => agree i (fun e => b1 (e ▸ hi')) fun e => b2 (e ▸ hi')
      have v1 : upd (upd w lo (mulLo m w)) hi (mulHi m w) lo = mulLo m w := by simp [upd, hne]
      have v2 : upd (upd w lo (mulLo m w)) hi (mulHi m w) hi = mulHi m w := by simp [upd]
      show SlabMul64Row.Sat _ _
      unfold SlabMul64Row.Sat
      rw [la, lb, bareWord?_eq hlo, bareWord?_eq hhi, eval_word, eval_word, v1, v2]
      exact mul_halves _ _
    · cases h

theorem needed_mem : ∀ (xs : List (Item × Nat)) (live : Nat) (x : Item), x ∈ needed xs live → x ∈ xs.map (·.1)
  | [], _, _, h => (nomatch h)
  | (y, n) :: xs, live, x, h => by
    unfold needed at h
    split at h
    · exact List.mem_cons_of_mem _ (needed_mem xs live x h)
    · rw [onNat_eq] at h
      rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (needed_mem xs _ x h)

/-- From a witness of what is needed, one of everything, with the same live words. -/
theorem needed_exists : ∀ (xs : List (Item × Nat)) (live : Nat) (w : Nat → BitVec 64), Bounds xs → (∀ x ∈ needed xs live, x.Sat w) →
    ∃ w', (∀ i, live.testBit i = true → w' i = w i) ∧ ∀ x ∈ xs.map (·.1), x.Sat w'
  | [], _, w, _, _ => ⟨w, fun _ _ => rfl, fun _ h => (nomatch h)⟩
  | (x, n) :: xs, live, w, hb, h => by
    unfold needed at h
    split at h
    · rename_i hx
      obtain ⟨w1, a1, k1⟩ := needed_exists xs live w hb.2 h
      obtain ⟨w2, k2, a2, a3⟩ := idle_exists hx w1
      refine ⟨w2, fun i hi => (a3 i hi).trans (a1 i hi), List.forall_mem_cons.2 ⟨k2, fun y hy => ?_⟩⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
      exact (Item.sat_congr fun i hi => a2 i (hb.1 p hp i hi)).2 (k1 _ hy)
    · rw [onNat_eq] at h
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      obtain ⟨w1, a1, k1⟩ := needed_exists xs _ w hb.2 h2
      refine ⟨w1, fun i hi => a1 i ((setBits_testBit i _ _).2 (.inl hi)), List.forall_mem_cons.2 ⟨?_, k1⟩⟩
      exact (Item.sat_congr fun i hi => a1 i ((setBits_testBit i _ _).2 (.inr hi))).2 h1

theorem mem_rowsOf {xs : List Item} {r : SlabAndRow} : r ∈ rowsOf xs ↔ Item.row r ∈ xs := by
  unfold rowsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> cases h
    exact hx
  · exact fun h => ⟨_, h, rfl⟩

theorem mem_mulsOf {xs : List Item} {m : SlabMul64Row} : m ∈ mulsOf xs ↔ Item.mul m ∈ xs := by
  unfold mulsOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x <;> cases h
    exact hx
  · exact fun h => ⟨_, h, rfl⟩

theorem trim_mem (c : Rows) : (∀ r ∈ (trim c).ands, r ∈ c.ands) ∧ ∀ m ∈ (trim c).muls, m ∈ c.muls := by
  have key : ∀ x, x ∈ needed (annotate (weave c.ands c.muls) 0 []) (setBits 0 c.pub) → (∃ r ∈ c.ands, x = .row r) ∨ ∃ m ∈ c.muls, x = .mul m := fun x h => by
    have hx := needed_mem _ _ _ h
    rw [(annotate_trim _).2, List.mem_reverse] at hx
    exact mem_weave.1 hx
  constructor
  · intro r hr
    rcases key _ (List.mem_reverse.1 (mem_rowsOf.1 hr)) with ⟨r', h, e⟩ | ⟨m, _, e⟩ <;> cases e
    exact h
  · intro m hm
    rcases key _ (List.mem_reverse.1 (mem_mulsOf.1 hm)) with ⟨r', _, e⟩ | ⟨m, h, e⟩ <;> cases e
    exact h

/-- **Dropping what nothing needs keeps the statement.** -/
theorem trim_same (c : Rows) : c.Same (trim c) := fun v => by
  obtain ⟨m1, m2⟩ := trim_mem c
  refine ⟨fun ⟨w, h1, h2, h3⟩ => ⟨w, h1, fun r hr => h2 r (m1 r hr), fun m hm => h3 m (m2 m hm)⟩, fun ⟨w, h1, h2, h3⟩ => ?_⟩
  obtain ⟨b, e⟩ := annotate_trim (weave c.ands c.muls)
  obtain ⟨w', a, k⟩ := needed_exists _ (setBits 0 c.pub) w b fun x hx => by
    cases x with
    | row r => exact h2 r (mem_rowsOf.2 (List.mem_reverse.2 hx))
    | mul m => exact h3 m (mem_mulsOf.2 (List.mem_reverse.2 hx))
  rw [e] at k
  have all : ∀ x ∈ weave c.ands c.muls, x.Sat w' := fun x hx => k x (List.mem_reverse.2 hx)
  refine ⟨w', ?_, fun r hr => all _ (mem_weave.2 (.inl ⟨r, hr, rfl⟩)), fun m hm => all _ (mem_weave.2 (.inr ⟨m, hm, rfl⟩))⟩
  rw [h1]
  exact List.map_congr_left fun i hi => (a i ((setBits_testBit i _ _).2 (.inr hi))).symm

theorem trim_wf {c : Rows} (h : c.WF) : (trim c).WF :=
  ⟨h.pub, fun r hr => h.ands r ((trim_mem c).1 r hr), fun m hm => h.muls m ((trim_mem c).2 m hm)⟩

/-! ## `share` -/

def Test.Holds (w : Nat → BitVec 64) (t : Test) : Prop := ((t.a.eval w).getLsbD t.bit && (t.b.eval w).getLsbD t.bit) = false

theorem one_bit {p : BitVec 64} {j : Nat} (h : p.toNat = 1 <<< j) (i : Nat) (hi : i ≠ j) : p.getLsbD i = false := by
  rw [BitVec.getLsbD, h, Nat.one_shiftLeft, Nat.testBit_two_pow]
  exact decide_eq_false (Ne.symm hi)

theorem and_bits {a b : BitVec 64} : a &&& b = 0#64 ↔ ∀ i, i < 64 → (a.getLsbD i && b.getLsbD i) = false := by
  constructor
  · intro h i _
    have := congrArg (·.getLsbD i) h
    simpa only [BitVec.getLsbD_and, BitVec.getLsbD_zero] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, h i hi, BitVec.getLsbD_zero]

/-- A test is its row. -/
theorem test?_sat {r : SlabAndRow} {t : Test} (h : test? r = some t) (w : Nat → BitVec 64) :
    t.bit < 64 ∧ t.a = r.a ∧ t.b = r.b ∧ (r.Sat w ↔ t.Holds w) := by
  unfold test? at h
  split at h
  · rename_i hc
    dsimp only at h
    split at h
    · rename_i hp
      cases h
      refine ⟨hp.2, rfl, rfl, ?_⟩
      unfold SlabAndRow.Sat Test.Holds
      rw [hc, eval_zero, BitVec.xor_zero, and_bits]
      refine ⟨fun h => h _ hp.2, fun h i hi => ?_⟩
      by_cases e : i = (support r.a &&& support r.b).toNat.log2
      · rw [e]; exact h
      · have := one_bit hp.1 i e
        rw [BitVec.getLsbD_and, Bool.and_eq_false_iff] at this
        rcases this with h | h
        · rw [WRegion.Slab.support_eval _ w i hi h, Bool.false_and]
        · rw [WRegion.Slab.support_eval _ w i hi h, Bool.and_false]
    · cases h
  · cases h

theorem spread_bit {s k n : Nat} (hs : s < 64) (h0 : 0 < n) (hn : k + n ≤ 64) (x : BitVec 64) (i : Nat) (hi : i < 64) :
    ((spread s k n).eval x).getLsbD i = (decide (k ≤ i ∧ i < k + n) && x.getLsbD s) := by
  rw [SlabShiftOp.getLsbD_eval _ _ _ hi]
  unfold spread
  simp only [SlabShiftOp.src, MaskCode.bit, MaskCode.period, Nat.mod_eq_of_lt (show k < 64 by omega), Nat.mod_eq_of_lt (show n - 1 < 64 by omega),
    show ((63 : Fin 64) : Nat) = 63 from rfl, show ((6 : Fin 7) : Nat) = 6 from rfl, Nat.reducePow, Nat.min_eq_right (show 63 ≤ i + 63 by omega)]
  by_cases c : k ≤ i ∧ i < k + n
  · rw [decide_eq_true (show (i + 64 - k) % 64 ≤ n - 1 by omega), decide_eq_true c, show (63 + (s + 1) % 64) % 64 = s by omega]
    rfl
  · rw [decide_eq_false (show ¬ (i + 64 - k) % 64 ≤ n - 1 by omega), decide_eq_false c]
    rfl

theorem termsXor_bit (w : Nat → BitVec 64) (j k n : Nat) (hj : j < 64) (h0 : 0 < n) (hn : k + n ≤ 64) (i : Nat) (hi : i < 64) : ∀ ts : List (Nat × SlabShiftOp),
    (termsXor w (ts.filterMap fun t => (t.2.src j).map fun s => (t.1, spread s k n))).getLsbD i = (decide (k ≤ i ∧ i < k + n) && (termsXor w ts).getLsbD j)
  | [] => by simp [termsXor_nil]
  | (a, op) :: ts => by
    have ih := termsXor_bit w j k n hj h0 hn i hi ts
    rw [termsXor_cons, BitVec.getLsbD_xor, SlabShiftOp.getLsbD_eval op _ j hj]
    cases hs : op.src j with
    | none =>
      rw [List.filterMap_cons_none (by simp [hs]), ih]
      simp
    | some s =>
      rw [List.filterMap_cons_some (b := (a, spread s k n)) (by simp [hs]), termsXor_cons, BitVec.getLsbD_xor, ih, spread_bit (op.src_lt j hj s hs) h0 hn _ i hi]
      show (_ && (w a).getLsbD s ^^ _) = (_ && ((w a).getLsbD s ^^ _))
      cases decide (k ≤ i ∧ i < k + n) <;> simp

theorem spreadF_bit {l : SlabLin} {j k n : Nat} (hj : j < 64) (h0 : 0 < n) (hn : k + n ≤ 64) (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) :
    ((spreadF l j k n).eval w).getLsbD i = (decide (k ≤ i ∧ i < k + n) && (l.eval w).getLsbD j) := by
  rw [eval_eq, eval_eq l, BitVec.getLsbD_xor, BitVec.getLsbD_xor]
  have t := termsXor_bit w j k n hj h0 hn i hi l.terms
  have c : (if l.constWord.getLsbD j then BitVec.ofNat 64 ((2 ^ n - 1) <<< k) else 0#64).getLsbD i = (decide (k ≤ i ∧ i < k + n) && l.constWord.getLsbD j) := by
    cases l.constWord.getLsbD j
    · simp
    · rw [ite_eq_left rfl, BitVec.getLsbD_ofNat, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, decide_eq_true hi, Bool.true_and, Bool.and_true, ← Bool.decide_and]
      exact decide_eq_decide.2 (by omega)
  show ((if l.constWord.getLsbD j then BitVec.ofNat 64 ((2 ^ n - 1) <<< k) else 0#64).getLsbD i ^^ (termsXor w (l.terms.filterMap _)).getLsbD i) = _
  rw [c, t]
  cases decide (k ≤ i ∧ i < k + n) <;> simp

def joined (ss : List Seg) : SlabLin := ss.foldr (fun s l => (spreadF s.l s.j s.k s.n).xor l) SlabLin.zero

theorem joined_bit (w : Nat → BitVec 64) {i : Nat} (hi : i < 64) (l : SlabLin) (j k n : Nat) (ss : List Seg) (hj : j < 64) (h0 : 0 < n) (hn : k + n ≤ 64) :
    ((joined (⟨l, j, k, n⟩ :: ss)).eval w).getLsbD i = ((decide (k ≤ i ∧ i < k + n) && (l.eval w).getLsbD j) ^^ ((joined ss).eval w).getLsbD i) := by
  rw [joined, List.foldr_cons, eval_xor, BitVec.getLsbD_xor, spreadF_bit hj h0 hn w i hi]; rfl

/-- Bit `k + m` of the pieces is what the list's element `m` says. -/
theorem segs_bit (w : Nat → BitVec 64) (i : Nat) (hi : i < 64) : ∀ (ts : List (SlabLin × Nat)) (k : Nat), (∀ t ∈ ts, t.2 < 64) → k + ts.length ≤ 64 →
    ((joined (segs ts k)).eval w).getLsbD i = (if k ≤ i then ((ts[i - k]?).elim false fun t => (t.1.eval w).getLsbD t.2) else false) ∧
      ∀ s ss, segs ts k = s :: ss → s.k = k ∧ 0 < s.n ∧ k + s.n ≤ k + ts.length ∧ s.j < 64
  | [], k, _, _ => ⟨by simp [segs, joined, eval_zero], fun _ _ h => (nomatch h)⟩
  | (l, j) :: ts, k, hj, hn => by
    obtain ⟨j0, hj⟩ := List.forall_mem_cons.1 hj
    simp only [List.length_cons] at hn
    obtain ⟨ih, inv⟩ := segs_bit w i hi ts (k + 1) hj (by omega)
    -- the head's bit, and those of the rest
    have split_ : (decide (k ≤ i ∧ i < k + 1) && (l.eval w).getLsbD j ^^ (if k + 1 ≤ i then ((ts[i - (k + 1)]?).elim false fun t => (t.1.eval w).getLsbD t.2) else false)) =
        if k ≤ i then ((((l, j) :: ts)[i - k]?).elim false fun t => (t.1.eval w).getLsbD t.2) else false := by
      by_cases c : k ≤ i
      · by_cases e : i = k
        · subst e; rw [ite_eq_right (show ¬ i + 1 ≤ i by omega), decide_eq_true (by omega), ite_eq_left c, Nat.sub_self, Bool.true_and, Bool.xor_false]; rfl
        · rw [decide_eq_false (by omega), ite_eq_left (by omega), ite_eq_left c, show i - k = i - (k + 1) + 1 by omega, List.getElem?_cons_succ]; simp
      · rw [decide_eq_false (by omega), ite_eq_right (by omega), ite_eq_right c]; rfl
    unfold segs
    split
    · rename_i e
      rw [e] at ih
      refine ⟨?_, fun s ss h => ?_⟩
      · rw [← split_, ← ih, joined_bit w hi l j k 1 _ j0 Nat.one_pos (by omega)]
      · cases h; exact ⟨rfl, Nat.one_pos, by simp only [List.length_cons]; omega, j0⟩
    · rename_i s ss e
      obtain ⟨i1, i2, i3, i4⟩ := inv s ss e
      rw [e] at ih
      split
      · rename_i c
        obtain ⟨l', j', k', n'⟩ := s
        dsimp only at c i1 i2 i3 i4 ⊢
        obtain ⟨rfl, rfl⟩ := c
        subst i1
        refine ⟨?_, fun s' ss' h => ?_⟩
        · rw [← split_, ← ih, joined_bit w hi l j k (n' + 1) _ j0 (Nat.succ_pos _) (by omega), joined_bit w hi l j (k + 1) n' _ j0 i2 (by omega), ← Bool.xor_assoc]
          congr 1
          cases (l.eval w).getLsbD j
          · simp
          · rw [Bool.and_true, Bool.and_true, Bool.and_true]
            by_cases c1 : i = k
            · subst c1; rw [decide_eq_true (by omega), decide_eq_true (by omega), decide_eq_false (by omega)]; rfl
            · rw [decide_eq_false (show ¬ (k ≤ i ∧ i < k + 1) by omega), Bool.false_xor]; exact decide_eq_decide.2 (by omega)
        · cases h; exact ⟨rfl, Nat.succ_pos _, by simp only [List.length_cons]; omega, j0⟩
      · refine ⟨?_, fun s' ss' h => ?_⟩
        · rw [← split_, ← ih, joined_bit w hi l j k 1 _ j0 Nat.one_pos (by omega)]
        · cases h; exact ⟨rfl, Nat.one_pos, by simp only [List.length_cons]; omega, j0⟩

theorem sharedRow_sat {ts : List Test} (hj : ∀ t ∈ ts, t.bit < 64) (hn : ts.length ≤ 64) (w : Nat → BitVec 64) : (sharedRow ts).Sat w ↔ ∀ t ∈ ts, t.Holds w := by
  have side : ∀ (f : Test → SlabLin) (i : Nat), i < 64 → ((spreadAll (ts.map fun t => (f t, t.bit))).eval w).getLsbD i = ((ts[i]?).elim false fun t => ((f t).eval w).getLsbD t.bit) := fun f i hi => by
    have := (segs_bit w i hi (ts.map fun t => (f t, t.bit)) 0 (fun t ht => by obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact hj u hu) (by simpa using hn)).1
    rw [ite_eq_left (Nat.zero_le _), Nat.sub_zero, List.getElem?_map] at this
    refine this.trans ?_
    cases ts[i]? <;> rfl
  unfold SlabAndRow.Sat sharedRow
  dsimp only
  rw [eval_zero, BitVec.xor_zero, and_bits]
  constructor
  · intro h t ht
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have := h i (by omega)
    rw [side _ i (by omega), side _ i (by omega), List.getElem?_eq_getElem hi] at this
    exact this
  · intro h i hi
    rw [side _ i hi, side _ i hi]
    cases e : ts[i]? with
    | none => rfl
    | some t => exact h t (List.mem_of_getElem? e)

theorem chunk_spec : ∀ (ts : List Test) (k : Nat), k ≤ 63 → (chunk ts k).1 ++ (chunk ts k).2.flatten = ts ∧ (chunk ts k).1.length ≤ 64 - k ∧ ∀ l ∈ (chunk ts k).2, l.length ≤ 64
  | [], _, _ => ⟨rfl, Nat.zero_le _, fun _ h => (nomatch h)⟩
  | t :: ts, k, hk => by
    unfold chunk
    split
    · obtain ⟨h1, h2, h3⟩ := chunk_spec ts 0 (by decide)
      exact ⟨congrArg (t :: ·) h1, by simp only [List.length_singleton]; omega, List.forall_mem_cons.2 ⟨h2, h3⟩⟩
    · obtain ⟨h1, h2, h3⟩ := chunk_spec ts (k + 1) (by omega)
      exact ⟨congrArg (t :: ·) h1, by simp only [List.length_cons]; omega, h3⟩

theorem moves_test {r : SlabAndRow} {t : Test} (h : moves r = some t) : test? r = some t := by
  unfold moves at h
  split at h
  · cases h
  · exact h

/-- **Tests in shared rows ask what they asked**, of the same witness. -/
theorem share_sat (c : Rows) (v : List (BitVec 64)) (w : Nat → BitVec 64) : c.Sat v w ↔ (share c).Sat v w := by
  have tests : ∀ t, t ∈ c.ands.filterMap moves ↔ ∃ r ∈ c.ands, moves r = some t := fun t => List.mem_filterMap
  obtain ⟨h1, h2, h3⟩ := chunk_spec (c.ands.filterMap moves) 0 (by decide)
  have shared_ : ((∀ r ∈ (((chunk (c.ands.filterMap moves) 0).1 :: (chunk (c.ands.filterMap moves) 0).2).filter fun ts => !ts.isEmpty).map sharedRow, r.Sat w)) ↔
      ∀ t ∈ c.ands.filterMap moves, t.Holds w := by
    generalize chunk (c.ands.filterMap moves) 0 = q at h1 h2 h3
    have all : ∀ l ∈ q.1 :: q.2, l.length ≤ 64 := List.forall_mem_cons.2 ⟨h2, h3⟩
    have bit : ∀ l ∈ q.1 :: q.2, ∀ t ∈ l, t.bit < 64 := fun l hl t ht => by
      have : t ∈ c.ands.filterMap moves := by rw [← h1, ← List.flatten_cons]; exact List.mem_flatten.2 ⟨l, hl, ht⟩
      obtain ⟨r, _, h⟩ := (tests t).1 this
      exact (test?_sat (moves_test h) w).1
    have mem : ∀ t, t ∈ c.ands.filterMap moves ↔ ∃ l ∈ q.1 :: q.2, t ∈ l := fun t => by rw [← h1, ← List.flatten_cons, List.mem_flatten]
    constructor
    · intro h t ht
      obtain ⟨l, hl, htl⟩ := (mem t).1 ht
      exact (sharedRow_sat (bit l hl) (all l hl) w).1 (h _ (List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, by cases l with | nil => cases htl | cons => rfl⟩, rfl⟩)) t htl
    · intro h r hr
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
      have hl := (List.mem_filter.1 hl).1
      exact (sharedRow_sat (bit l hl) (all l hl) w).2 fun t ht => h t ((mem t).2 ⟨l, hl, ht⟩)
  unfold Rows.Sat share
  dsimp only
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  rw [List.forall_mem_append, shared_]
  constructor
  · intro h
    refine ⟨fun r hr => h r (List.mem_filter.1 hr).1, fun t ht => ?_⟩
    obtain ⟨r, hr, e⟩ := (tests t).1 ht
    exact (test?_sat (moves_test e) w).2.2.2.1 (h r hr)
  · rintro ⟨k1, k2⟩ r hr
    cases e : moves r with
    | none => exact k1 r (List.mem_filter.2 ⟨hr, by rw [e]; rfl⟩)
    | some t => exact (test?_sat (moves_test e) w).2.2.2.2 (k2 t ((tests t).2 ⟨r, hr, e⟩))

theorem share_same (c : Rows) : c.Same (share c) := fun v => exists_congr fun w => share_sat c v w

theorem spreadF_words {l : SlabLin} {j k n i : Nat} (h : i ∈ linWords (spreadF l j k n)) : i ∈ linWords l := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
  obtain ⟨u, hu, e⟩ := List.mem_filterMap.1 ht
  obtain ⟨s, _, rfl⟩ := Option.map_eq_some_iff.1 e
  exact List.mem_map.2 ⟨u, hu, rfl⟩

theorem segs_forms : ∀ (ts : List (SlabLin × Nat)) (k : Nat), ∀ s ∈ segs ts k, ∃ t ∈ ts, t.1 = s.l
  | [], _, _, h => (nomatch h)
  | (l, j) :: ts, k, s, h => by
    have ih := segs_forms ts (k + 1)
    unfold segs at h
    split at h
    · cases List.mem_singleton.1 h; exact ⟨_, List.mem_cons_self, rfl⟩
    · rename_i s' ss e
      rw [e] at ih
      split at h
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨t, ht, e⟩ := ih s (List.mem_cons_of_mem _ h); exact ⟨t, List.mem_cons_of_mem _ ht, e⟩
      · rcases List.mem_cons.1 h with rfl | h
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · obtain ⟨t, ht, e⟩ := ih s h; exact ⟨t, List.mem_cons_of_mem _ ht, e⟩

theorem spreadAll_words {ts : List (SlabLin × Nat)} {i : Nat} (h : i ∈ linWords (spreadAll ts)) : ∃ t ∈ ts, i ∈ linWords t.1 := by
  have key : ∀ ss : List Seg, i ∈ linWords (joined ss) → ∃ s ∈ ss, i ∈ linWords s.l := fun ss => by
    induction ss with
    | nil => intro h; cases h
    | cons s ss ih =>
      intro h
      have h : i ∈ linWords ((spreadF s.l s.j s.k s.n).xor (joined ss)) := h
      rw [linWords, SlabLin.xor, List.map_append, List.mem_append] at h
      rcases h with h | h
      · exact ⟨s, List.mem_cons_self, spreadF_words h⟩
      · obtain ⟨u, hu, k⟩ := ih h; exact ⟨u, List.mem_cons_of_mem _ hu, k⟩
  obtain ⟨s, hs, k⟩ := key _ h
  obtain ⟨t, ht, e⟩ := segs_forms ts 0 s hs
  exact ⟨t, ht, e ▸ k⟩

theorem share_wf {c : Rows} (h : c.WF) : (share c).WF := by
  refine ⟨h.pub, fun r hr i hi => ?_, h.muls⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact h.ands r (List.mem_filter.1 hr).1 i hi
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hr
    have hl := (List.mem_filter.1 hl).1
    have from_ : ∀ t ∈ l, ∀ i, i ∈ linWords t.a ∨ i ∈ linWords t.b → i < c.words := fun t ht i hi => by
      have : t ∈ c.ands.filterMap moves := by
        rw [← (chunk_spec (c.ands.filterMap moves) 0 (by decide)).1, ← List.flatten_cons]; exact List.mem_flatten.2 ⟨l, hl, ht⟩
      obtain ⟨r, hr, e⟩ := List.mem_filterMap.1 this
      obtain ⟨_, e1, e2, _⟩ := test?_sat (moves_test e) fun _ => 0#64
      rw [e1, e2] at hi
      exact h.ands r hr i (hi.elim (fun h => memL (memL h)) fun h => memL (memR h))
    rw [rowWords, List.mem_append, List.mem_append] at hi
    rcases hi with (hi | hi) | hi
    · obtain ⟨t, ht, k⟩ := spreadAll_words hi
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact from_ u hu i (.inl k)
    · obtain ⟨t, ht, k⟩ := spreadAll_words hi
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht; exact from_ u hu i (.inr k)
    · cases hi

/-! ## `renumber` -/

/-- How many of the words `live` are before word `i`. -/
def rank (live i : Nat) : Nat := ((List.range i).filter live.testBit).length

theorem rank_succ (live i : Nat) : rank live (i + 1) = rank live i + if live.testBit i then 1 else 0 := by
  unfold rank
  rw [List.range_succ, List.filter_append, List.length_append]
  cases h : live.testBit i <;> simp [h]

theorem rank_mono (live : Nat) {i j : Nat} (h : i ≤ j) : rank live i ≤ rank live j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [rank_succ]; omega

theorem rank_lt {live i j : Nat} (hl : live.testBit i = true) (h : i < j) : rank live i < rank live j := by
  have := rank_mono live (show i + 1 ≤ j from h)
  rw [rank_succ, hl] at this
  simp only [↓reduceIte] at this
  omega

theorem ranks_eq (live : Nat) : ∀ (n i : Nat), ranks live n i (rank live i) = (List.range' i n).map (rank live)
  | 0, _ => rfl
  | n + 1, i => by
    rw [List.range'_succ, List.map_cons, ← ranks_eq live n (i + 1), ranks, rank_succ]
    cases live.testBit i <;> simp

theorem ranks_get (live n i : Nat) (h : i < n) : (ranks live n 0 0)[i]? = some (rank live i) := by
  have := ranks_eq live n 0
  rw [show rank live 0 = 0 from rfl] at this
  rw [this, List.getElem?_map, List.getElem?_range' h]
  simp

theorem live_testBit (c : Rows) (i : Nat) : c.live.testBit i = true ↔ i ∈ c.reads := by
  unfold Rows.live
  have fold : ∀ {α : Type} (f : α → List Nat) (xs : List α) (l : Nat), (xs.foldl (fun l m => onNat (setBits l (f m)) id) l).testBit i = true ↔ l.testBit i = true ∨ i ∈ xs.flatMap f := fun f xs => by
    induction xs with
    | nil => intro l; simp
    | cons x xs ih => intro l; rw [List.foldl_cons, ih, onNat_eq, id, setBits_testBit, List.flatMap_cons, List.mem_append, or_assoc]
  rw [fold, fold, setBits_testBit, Rows.reads, List.mem_append, List.mem_append]
  simp

theorem renumber_eq (c : Rows) : ∃ (live : Nat) (ρ : Nat → Nat), (∀ i, live.testBit i = true ↔ i ∈ c.reads) ∧ (∀ i, i ≤ c.words → ρ i = rank live i) ∧
    renumber c = { words := ρ c.words, pub := c.pub.map ρ, ands := c.ands.map (renRow ρ), muls := c.muls.map (renMul ρ) } := by
  refine ⟨c.live, fun i => onNat i fun i => ((Table.of (ranks c.live (c.words + 1) 0 0)).at i).getD 0, live_testBit c, fun i hi => ?_, rfl⟩
  dsimp only
  rw [onNat_eq, Table.at_of, ranks_get _ _ _ (by omega)]
  rfl

theorem Rows.WF.reads {c : Rows} (h : c.WF) {i : Nat} (hi : i ∈ c.reads) : i < c.words := by
  rw [Rows.reads, List.mem_append, List.mem_append] at hi
  rcases hi with (hi | hi) | hi
  · exact h.pub i hi
  · obtain ⟨r, hr, k⟩ := List.mem_flatMap.1 hi; exact h.ands r hr i k
  · obtain ⟨m, hm, k⟩ := List.mem_flatMap.1 hi; exact h.muls m hm i k

/-- **New numbers keep the statement.** -/
theorem renumber_same {c : Rows} (h : c.WF) : c.Same (renumber c) := fun v => by
  obtain ⟨live, ρ, hl, hρ, e⟩ := renumber_eq c
  rw [e]
  constructor
  · rintro ⟨w, h1, h2, h3⟩
    -- the word with a new number is the one that was read under it
    let w' : Nat → BitVec 64 := fun k => if h : ∃ i, i ∈ c.reads ∧ ρ i = k then w h.choose else 0#64
    have back : ∀ i, i ∈ c.reads → w' (ρ i) = w i := fun i hi => by
      have ex : ∃ j, j ∈ c.reads ∧ ρ j = ρ i := ⟨i, hi, rfl⟩
      have : ex.choose = i := by
        obtain ⟨k1, k2⟩ := ex.choose_spec
        generalize ex.choose = j at k1 k2
        rw [hρ _ (Nat.le_of_lt (h.reads k1)), hρ _ (Nat.le_of_lt (h.reads hi))] at k2
        rcases Nat.lt_trichotomy j i with l | l | l
        · have := rank_lt ((hl j).2 k1) l; omega
        · exact l
        · have := rank_lt ((hl i).2 hi) l; omega
      simp only [w']
      rw [dite_eq_left ex, this]
    refine ⟨w', ?_, fun r hr => ?_, fun m hm => ?_⟩
    · rw [h1, List.map_map]
      exact List.map_congr_left fun i hi => (back i (memL (memL hi))).symm
    · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
      rw [renRow_sat]
      exact (row_sat_congr fun i hi => back i (memL (memR (List.mem_flatMap.2 ⟨r, hr', hi⟩)))).2 (h2 r hr')
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hm
      rw [renMul_sat]
      exact (mul_sat_congr fun i hi => back i (memR (List.mem_flatMap.2 ⟨m, hm', hi⟩))).2 (h3 m hm')
  · rintro ⟨w, h1, h2, h3⟩
    refine ⟨fun i => w (ρ i), by rw [h1, List.map_map]; rfl, fun r hr => (renRow_sat ρ r w).1 (h2 _ (List.mem_map.2 ⟨r, hr, rfl⟩)),
      fun m hm => (renMul_sat ρ m w).1 (h3 _ (List.mem_map.2 ⟨m, hm, rfl⟩))⟩

theorem linWords_ren (ρ : Nat → Nat) (l : SlabLin) : linWords (renLin ρ l) = (linWords l).map ρ := by simp [linWords, renLin, List.map_map, Function.comp_def]

theorem renumber_wf {c : Rows} (h : c.WF) : (renumber c).WF := by
  obtain ⟨live, ρ, hl, hρ, e⟩ := renumber_eq c
  have lt : ∀ i, i ∈ c.reads → ρ i < ρ c.words := fun i hi => by
    have := h.reads hi
    rw [hρ i (by omega), hρ _ (Nat.le_refl _)]
    exact rank_lt ((hl i).2 hi) this
  rw [e]
  refine ⟨fun i hi => ?_, fun r hr i hi => ?_, fun m hm i hi => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; exact lt j (memL (memL hj))
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.1 hr
    have : rowWords (renRow ρ r) = (rowWords r).map ρ := by simp only [rowWords, renRow, linWords_ren, List.map_append]
    rw [this] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; exact lt j (memL (memR (List.mem_flatMap.2 ⟨r, hr', hj⟩)))
  · obtain ⟨m, hm', rfl⟩ := List.mem_map.1 hm
    have : mulWords (renMul ρ m) = (mulWords m).map ρ := by simp only [mulWords, renMul, linWords_ren, List.map_append]
    rw [this] at hi
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; exact lt j (memR (List.mem_flatMap.2 ⟨m, hm', hj⟩))

/-- **The three passes keep the statement.** -/
theorem slim_same {c : Rows} (h : c.WF) : c.Same (slim c) := ((trim_same c).trans (share_same _)).trans (renumber_same (share_wf (trim_wf h)))

theorem slim_wf {c : Rows} (h : c.WF) : (slim c).WF := renumber_wf (share_wf (trim_wf h))

/-! ## The order -/

theorem rowsAt_mem {A : List SlabAndRow} : ∀ {rs : List SlabAndRow} {h : Nat}, rowsAt (.of A) h rs = true → ∀ r ∈ rs, r ∈ A
  | [], _, _ => fun _ h => (nomatch h)
  | r :: rs, h, k => by
    unfold rowsAt at k
    rw [Bool.and_eq_true, beq_iff_eq, Table.at_of] at k
    exact List.forall_mem_cons.2 ⟨List.mem_of_getElem? k.1, rowsAt_mem k.2⟩

theorem stepAt_step {c : Rows} {x : Placed} {s : Step} (h : stepAt (.of c.ands) (.of c.muls) x = some s) : c.circuit.step (fun _ => none) x.1 = some s := by
  unfold stepAt at h
  split at h
  · rw [Table.at_of] at h; exact h
  · rw [Table.at_of] at h; exact h
  · rw [Table.at_of] at h; exact h
  · rw [Table.at_of] at h
    exact h
  · rename_i q r n d i j
    dsimp only at h
    split at h
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at k
      obtain ⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩ := k
      have ok : divOk c.circuit.base q (q + 1) n d = true := by
        unfold divOk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
        refine ⟨⟨⟨h1, ?_⟩, fun x hx => rowsAt_mem h3 x (List.mem_reverse.2 hx)⟩, fun x hx => ?_⟩
        · rw [SlabDiv.divW_run]
          exact Prod.ext (show q - 2 + 2 = q by omega) (show q - 2 + 3 = q + 1 by omega)
        · have := h4 x hx
          rw [Table.at_of] at this
          exact List.mem_of_getElem? this
      show (if divOk c.circuit.base q (q + 1) n d then _ else _) = _
      rw [ite_eq_left ok]; exact h
    · cases h
  · rename_i q r hi lo d i j
    split at h
    · rename_i k
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at k
      obtain ⟨⟨⟨h1, rfl⟩, h3⟩, h4⟩ := k
      rw [Table.at_of] at h4
      have ok : SlabDivWide.wdivOk c.circuit.base q (q + 1) hi lo d = true := by
        unfold SlabDivWide.wdivOk
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
        exact ⟨⟨⟨h1, trivial⟩, rowsAt_mem h3⟩, List.mem_of_getElem? h4⟩
      show (if SlabDivWide.wdivOk c.circuit.base q (q + 1) hi lo d then _ else _) = _
      rw [ite_eq_left ok]; exact h
    · cases h
  · cases h

theorem ordered_steps {c : Rows} {n : Nat} : ∀ {ds : List Placed} {f : Nat}, ordered (.of c.ands) (.of c.muls) n ds f = true →
    ∃ ss, c.circuit.steps (fun _ => none) (ds.map (·.1)) = some ss ∧ ∀ known : Std.HashSet Nat, (∀ i, i < f → known.contains i = true) →
      stepsOk known ss = true ∧ ∀ i, i < n → (knownAfter known ss).contains i = true
  | [], f, h => ⟨[], rfl, fun known hk => ⟨rfl, fun i hi => hk i (by have := beq_iff_eq.1 h; omega)⟩⟩
  | x :: ds, f, h => by
    unfold ordered at h
    split at h
    · rename_i s hs
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq, onNat_eq] at h
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨ss, k1, k2⟩ := ordered_steps h4
      refine ⟨s :: ss, by rw [List.map_cons, Circuit.steps, stepAt_step hs, k1], fun known hk => ?_⟩
      obtain ⟨k3, k4⟩ := k2 (insAll known s.dsts) fun i hi => insAll_mem _ _ i (by
        by_cases l : i < f
        · exact .inr (hk i l)
        · exact .inl (by rw [h3, List.mem_range'_1]; omega))
      refine ⟨?_, k4⟩
      simp only [stepsOk, Bool.and_eq_true, List.all_eq_true]
      exact ⟨⟨h1, fun i hi => hk i (h2 i hi)⟩, k3⟩
    · cases h

/-- **An order that passes the check runs the circuit** from its first `n` words. -/
theorem runOk_of_ordered {c : Rows} {ds : List Placed} {n : Nat} (h : c.ordered ds n = true) :
    c.circuit.runOk (fun _ => none) (List.range n) (ds.map (·.1)) = true := by
  obtain ⟨ss, h1, h2⟩ := ordered_steps h
  obtain ⟨h3, h4⟩ := h2 (insAll {} (List.range n)) fun i hi => insAll_mem _ _ i (.inl (List.mem_range.2 hi))
  unfold Circuit.runOk
  rw [h1]
  simp only [h3, Bool.true_and, List.all_eq_true]
  exact fun i hi => h4 i (List.mem_range.1 hi)

#assert_std_axioms annotate_spec annotate_trim repeated_write_needs_strict_bound trim_same
#assert_std_axioms slim_same slim_wf runOk_of_ordered

end Dsig.Compiler.SlabSlim
