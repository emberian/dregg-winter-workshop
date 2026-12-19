import Dsig.Verifier.WordRowsCRunSound

/-! # The linear rows of a word system, split out

`WordSystem::split_linear` (`dsig-slab`) splits a word system into the rows the word
coprocessors' zerocheck checks and the rows it leaves out: a flat row whose `A` or `B` side is
zero (no terms, constant zero) says `C = 0`, a linear condition, and goes to a second system as
its `C` side alone; the other flat rows and the blocks stay. `WordRowsC.receive` checks the first
system by its zerocheck and the second, from statement word `8`, as a linear claim at a point of
its own; `WordRowsCRunSound.receive_sound_lanes` counts its acceptances of a table one of whose
lanes has a false product row or a linear row with a nonzero side.

Here, `WordSys.splitLin` is that split, and `split_false` says it loses no false row: a false
active row of the system is a false active row of the product part or a nonzero side of a row of
the linear part, so `receive_sound_lanes`' hypothesis holds of a table that breaks the system.
`split_false_lanes` is the same per lane.

The positions of the rows change (each part is laid out on its own), so the argument goes
through the rows' values: `cells` lists each active row with its position and entries,
`sideVal_cell` reads a side at a row's bit from that row's entries alone (positions are
distinct), and `flat_side` / `block_side` say the value does not depend on where the row is
placed. -/

namespace Dsig.Verifier.WordRowsSplit

open Dsig.Verifier.WordRowsSpec
open Dsig.Verifier.WordRowsCRunSound (sideVal gateAt sideComb unitSides rows_sorted rows_nodup rows_lt lane)
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dsig.Verifier.WiringSpec (sumList sumList_map_congr ceilLog2)
open Dsig.Sheetpan (srcBit)

set_option autoImplicit false

/-! ## The split -/

/-- A side with no terms and constant zero. -/
def _root_.Dsig.Verifier.WordRowsSpec.Side.isZero (s : Side) : Bool := s.const == 0 && s.terms.isEmpty

/-- A row a product does not constrain: its `A` or `B` side is zero, so it says `C = 0`. -/
def _root_.Dsig.Verifier.WordRowsSpec.Row.linear (R : Row) : Bool := Side.isZero R.a || Side.isZero R.b

/-- `WordSystem::split_linear`: the product rows (the flat rows that are not linear, and every
block) and the linear rows, each kept as its `C` side, both over the system's words and in its
order. -/
def _root_.Dsig.Verifier.WordRowsSpec.WordSys.splitLin (S : WordSys) : WordSys × WordSys :=
  ({ S with flat := S.flat.filter fun R => !R.linear },
    ⟨S.wordCount, (S.flat.filter Row.linear).map fun R => ⟨{}, {}, R.c⟩, []⟩)

/-! ## The active rows with their entries -/

/-- Each active row with its position, its term entries and its constant entries, sub-cube by
sub-cube in placement order (`WordSys.rows` with the entries beside each position). -/
def _root_.Dsig.Verifier.WordRowsSpec.WordSys.cells (S : WordSys) : List (Nat × List Entry × List ConstEntry) :=
  S.placed.flatMap (S.itemRows (fun p R => [(p, R.entries p, R.consts p)])
    (fun B k p R => [(p, B.rowEntries k p R, B.rowConsts k p R)]))

theorem getD_lt {α : Type} (l : List α) (d : α) {i : Nat} (h : i < l.length) : l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem itemRows_flatMap {α β : Type} (S : WordSys) (f : Nat → Row → List α)
    (g : Block → Nat → Nat → Row → List α) (φ : α → List β) (P : Placed) :
    (S.itemRows f g P).flatMap φ =
      S.itemRows (fun p R => (f p R).flatMap φ) (fun B k p R => (g B k p R).flatMap φ) P := by
  unfold WordSys.itemRows
  cases P.kind <;> simp [List.flatMap_assoc]

theorem cells_flatMap {β : Type} (S : WordSys) (φ : Nat × List Entry × List ConstEntry → List β) :
    S.cells.flatMap φ = S.placed.flatMap (S.itemRows (fun p R => φ (p, R.entries p, R.consts p))
      (fun B k p R => φ (p, B.rowEntries k p R, B.rowConsts k p R))) := by
  unfold WordSys.cells
  rw [List.flatMap_assoc]
  congr 1
  funext P
  rw [itemRows_flatMap]
  simp

theorem cells_entries (S : WordSys) : S.cells.flatMap (fun c => c.2.1) = S.entries := by
  rw [cells_flatMap]; rfl

theorem cells_consts (S : WordSys) : S.cells.flatMap (fun c => c.2.2) = S.consts := by
  rw [cells_flatMap]; rfl

theorem cells_rows (S : WordSys) : S.cells.map (fun c => c.1) = S.rows := by
  rw [List.map_eq_flatMap, cells_flatMap]; rfl

/-- Every entry of a cell is at the cell's position. -/
theorem cells_row (S : WordSys) (c : Nat × List Entry × List ConstEntry) (hc : c ∈ S.cells) :
    (∀ e ∈ c.2.1, e.row = c.1) ∧ ∀ k ∈ c.2.2, k.row = c.1 := by
  obtain ⟨P, -, hcP⟩ := List.mem_flatMap.1 hc
  unfold WordSys.itemRows at hcP
  cases hk : P.kind with
  | flat =>
    rw [hk] at hcP
    obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 hcP
    rw [List.mem_singleton] at hi
    subst hi
    exact ⟨row_entries_row _ _, row_consts_row _ _⟩
  | block b =>
    rw [hk] at hcP
    obtain ⟨k, -, hk'⟩ := List.mem_flatMap.1 hcP
    obtain ⟨t, -, ht⟩ := List.mem_flatMap.1 hk'
    rw [List.mem_singleton] at ht
    subst ht
    exact ⟨block_entries_row _ _ _ _, block_consts_row _ _ _ _⟩

/-- Where a cell comes from: a flat row of the system at its position, or a template row of an
instance of a block. -/
theorem cells_cases (S : WordSys) (c : Nat × List Entry × List ConstEntry) (hc : c ∈ S.cells) :
    (∃ R ∈ S.flat, c = (c.1, R.entries c.1, R.consts c.1)) ∨
      ∃ (b : Nat) (B : Block) (k t : Nat), S.blocks[b]? = some B ∧ k < B.count ∧ t < B.rows.length ∧
        c = (c.1, B.rowEntries k c.1 (B.rows.getD t {}), B.rowConsts k c.1 (B.rows.getD t {})) := by
  obtain ⟨P, hP, hcP⟩ := List.mem_flatMap.1 hc
  obtain ⟨it, hit, hkind, -, -, -, -⟩ := layoutFrom_mem S.plan 0 P hP
  have hit' : it ∈ S.items := (List.mergeSort_perm _ _).mem_iff.mp hit
  unfold WordSys.itemRows at hcP
  cases hk : P.kind with
  | flat =>
    rw [hk] at hcP
    obtain ⟨i, hi, hci⟩ := List.mem_flatMap.1 hcP
    rw [List.mem_singleton] at hci
    subst hci
    refine Or.inl ⟨S.flat.getD i {}, ?_, rfl⟩
    rw [getD_lt _ _ (List.mem_range.1 hi)]
    exact List.getElem_mem _
  | block b =>
    rw [hk] at hcP
    obtain ⟨k, hk', hkc⟩ := List.mem_flatMap.1 hcP
    obtain ⟨t, ht, hct⟩ := List.mem_flatMap.1 hkc
    rw [List.mem_singleton] at hct
    subst hct
    rcases items_facts S it hit' with ⟨hf, -, -⟩ | ⟨b', B, hb', hB, -, -⟩
    · rw [← hkind, hk] at hf; cases hf
    · rw [← hkind, hk] at hb'
      cases hb'
      have hg : S.blocks.getD b default = B := by rw [List.getD_eq_getElem?_getD, hB]; rfl
      rw [hg] at hk' ht ⊢
      exact Or.inr ⟨b, B, k, t, hB, List.mem_range.1 hk', List.mem_range.1 ht, rfl⟩

theorem mem_layoutFrom (it : Item) : ∀ (its : List Item) (c : Nat), it ∈ its →
    ∃ c', (⟨it.kind, it.tv, it.iv, c'⟩ : Placed) ∈ layoutFrom c its
  | [], _, h => by cases h
  | it' :: rest, c, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨c, by simp [layoutFrom]⟩
    · obtain ⟨c', hc'⟩ := mem_layoutFrom it rest (c + 2 ^ it'.vars) h
      exact ⟨c', by simp [layoutFrom, hc']⟩

theorem mem_placed (S : WordSys) (it : Item) (h : it ∈ S.items) :
    ∃ c', (⟨it.kind, it.tv, it.iv, c'⟩ : Placed) ∈ S.placed :=
  mem_layoutFrom it S.plan 0 ((List.mergeSort_perm _ _).mem_iff.mpr h)

/-- **Every flat row of a system is a cell of it**, at some position. -/
theorem flat_cell (S : WordSys) (R : Row) (hR : R ∈ S.flat) :
    ∃ q, (q, R.entries q, R.consts q) ∈ S.cells := by
  have hne : S.flat.isEmpty = false := by
    cases h : S.flat with
    | nil => rw [h] at hR; cases hR
    | cons _ _ => rfl
  have hit : (⟨.flat, ceilLog2 S.flat.length, 0⟩ : Item) ∈ S.items := by
    unfold WordSys.items; rw [hne]; simp
  obtain ⟨c', hP⟩ := mem_placed S _ hit
  obtain ⟨i, hi, hiR⟩ := List.getElem_of_mem hR
  refine ⟨c' + i, List.mem_flatMap.2 ⟨_, hP, ?_⟩⟩
  unfold WordSys.itemRows
  refine List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, ?_⟩
  rw [getD_lt _ _ hi, hiR]
  exact List.mem_singleton.2 rfl

/-- **Every template row of every instance of a block is a cell**, at some position. -/
theorem block_cell (S : WordSys) (b : Nat) (B : Block) (hB : S.blocks[b]? = some B) (k t : Nat)
    (hk : k < B.count) (ht : t < B.rows.length) :
    ∃ q, (q, B.rowEntries k q (B.rows.getD t {}), B.rowConsts k q (B.rows.getD t {})) ∈ S.cells := by
  have hit : (⟨.block b, ceilLog2 B.rows.length, ceilLog2 B.count⟩ : Item) ∈ S.items := by
    unfold WordSys.items
    refine List.mem_append.2 (Or.inr (List.mem_filterMap.2 ⟨b, ?_, ?_⟩))
    · exact List.mem_range.2 (List.getElem?_eq_some_iff.1 hB).1
    · have h0 : ¬(B.count = 0 ∨ B.rows = []) := by
        intro h; rcases h with h | h
        · omega
        · rw [h] at ht; cases ht
      simp [hB, h0]
  obtain ⟨c', hP⟩ := mem_placed S _ hit
  have hg : S.blocks.getD b default = B := by rw [List.getD_eq_getElem?_getD, hB]; rfl
  refine ⟨c' + (t + 2 ^ ceilLog2 B.rows.length * k), List.mem_flatMap.2 ⟨_, hP, ?_⟩⟩
  unfold WordSys.itemRows
  simp only [hg]
  exact List.mem_flatMap.2 ⟨k, List.mem_range.2 hk,
    List.mem_flatMap.2 ⟨t, List.mem_range.2 ht, List.mem_singleton.2 rfl⟩⟩

/-! ## A side at a row's bit is read from that row's entries -/

section values

variable {F : Type} [LawfulField F]

/-- Side `s` at bit-row `y` from the entries `es` and constants `cs` alone, over `2^(6 + wv)`
columns. -/
def sideOf (wv : Nat) (m : Nat → F) (es : List Entry) (cs : List ConstEntry) (s y : Nat) : F :=
  add (sumTo (fun x => mul (matrix es (unitSides s) y x) (m x)) (2 ^ (6 + wv))) (column cs (unitSides s) y)

theorem sumList_zero {α : Type} (l : List α) (f : α → F) (h : ∀ a ∈ l, f a = zero) :
    sumList (l.map f) = zero := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, sumList]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), add_zero]

/-- Cells at other positions read nothing at a bit of position `q`. -/
theorem flatMap_at (L : List (Nat × List Entry × List ConstEntry))
    (hnd : (L.map fun c => c.1).Nodup)
    (hrow : ∀ c ∈ L, (∀ e ∈ c.2.1, e.row = c.1) ∧ ∀ k ∈ c.2.2, k.row = c.1)
    (c : Nat × List Entry × List ConstEntry) (hc : c ∈ L) (b : Nat) (hb : b < 64) (sides : List F) :
    (∀ x, matrix (L.flatMap fun d => d.2.1) sides (64 * c.1 + b) x = matrix c.2.1 sides (64 * c.1 + b) x) ∧
      column (L.flatMap fun d => d.2.2) sides (64 * c.1 + b) = column c.2.2 sides (64 * c.1 + b) := by
  have hq : (64 * c.1 + b) / 64 = c.1 := by omega
  -- a cell at another position reads zero at `64 c.1 + b`
  have hzero : ∀ d ∈ L, d.1 ≠ c.1 →
      (∀ x, matrix d.2.1 sides (64 * c.1 + b) x = zero) ∧ column d.2.2 sides (64 * c.1 + b) = zero := by
    intro d hd hne
    refine ⟨fun x => sumList_zero _ _ (fun e he => ?_), sumList_zero _ _ (fun k hk => ?_)⟩
    · unfold Entry.cell
      rw [ite_eq_right]
      rw [hq, (hrow d hd).1 e he]
      exact fun h => hne h.1.symm
    · unfold ConstEntry.cell
      rw [ite_eq_right]
      rw [hq, (hrow d hd).2 k hk]
      exact fun h => hne h.1.symm
  induction L with
  | nil => cases hc
  | cons d rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    simp only [List.flatMap_cons, matrix, column, List.map_append]
    rcases List.mem_cons.1 hc with rfl | hc'
    · -- the rest has no cell at `c.1`
      have hrest : ∀ d' ∈ rest, d'.1 ≠ c.1 := fun d' hd' h => hnd.1 ⟨d', hd', h⟩
      refine ⟨fun x => ?_, ?_⟩
      · rw [sumList_append, sumList_zero (rest.flatMap fun d => d.2.1), add_zero]
        intro e he
        obtain ⟨d', hd', he'⟩ := List.mem_flatMap.1 he
        have := (hzero d' (List.mem_cons_of_mem _ hd') (hrest d' hd')).1 x
        unfold Entry.cell; rw [ite_eq_right]
        rw [hq, (hrow d' (List.mem_cons_of_mem _ hd')).1 e he']
        exact fun h => hrest d' hd' h.1.symm
      · rw [sumList_append, sumList_zero (rest.flatMap fun d => d.2.2), add_zero]
        intro k hk
        obtain ⟨d', hd', hk'⟩ := List.mem_flatMap.1 hk
        unfold ConstEntry.cell; rw [ite_eq_right]
        rw [hq, (hrow d' (List.mem_cons_of_mem _ hd')).2 k hk']
        exact fun h => hrest d' hd' h.1.symm
    · have hne : d.1 ≠ c.1 := fun h => hnd.1 ⟨c, hc', h.symm⟩
      have hz := hzero d (List.mem_cons_self ..) hne
      have ih' := ih hnd.2 (fun c' hc'' => hrow c' (List.mem_cons_of_mem _ hc'')) hc'
        (fun d' hd' => hzero d' (List.mem_cons_of_mem _ hd'))
      refine ⟨fun x => ?_, ?_⟩
      · rw [sumList_append]
        have h1 := hz.1 x
        unfold matrix at h1
        rw [h1, zero_add]
        exact ih'.1 x
      · rw [sumList_append]
        have h1 := hz.2
        unfold column at h1
        rw [h1, zero_add]
        exact ih'.2

/-- **A side at a bit of an active row is read from that row's entries alone.** -/
theorem sideVal_cell (W : WordSys) (m : Nat → F) (c : Nat × List Entry × List ConstEntry)
    (hc : c ∈ W.cells) (b : Nat) (hb : b < 64) (s : Nat) :
    sideVal W m s (64 * c.1 + b) = sideOf W.wordVars m c.2.1 c.2.2 s (64 * c.1 + b) := by
  have hnd : (W.cells.map fun c => c.1).Nodup := by rw [cells_rows]; exact rows_nodup W
  have h := flatMap_at W.cells hnd (cells_row W) c hc b hb (unitSides (F := F) s)
  unfold sideVal sideComb sideOf
  rw [← cells_entries, ← cells_consts, h.2]
  congr 1
  exact sumTo_congr _ fun x _ => by rw [h.1 x]

/-- An entry's cell at bit `b` of its own row, which does not read the row. -/
def ecell (sides : List F) (b x : Nat) (e : Entry) : F :=
  if x / 64 = e.word ∧ srcBit e.op b = some (x % 64) then sideW sides e.side else zero

/-- A constant entry's cell at bit `b` of its own row. -/
def kcell (sides : List F) (b : Nat) (k : ConstEntry) : F := k.cell sides (64 * k.row + b)

/-- A constant entry's cell at its own row's bit does not depend on the row. -/
theorem kcell_row (sides : List F) (b : Nat) (hb : b < 64) (k : ConstEntry) (q' : Nat) :
    kcell sides b { k with row := q' } = kcell sides b k := by
  unfold kcell ConstEntry.cell
  have h1 : ∀ r, (64 * r + b) / 64 = r := fun r => by omega
  have h2 : ∀ r, (64 * r + b) % 64 = b := fun r => by omega
  simp only [h1, h2, true_and]

theorem matrix_at (es : List Entry) (q b x : Nat) (hb : b < 64) (sides : List F)
    (h : ∀ e ∈ es, e.row = q) : matrix es sides (64 * q + b) x = sumList (es.map (ecell sides b x)) := by
  unfold matrix
  refine sumList_map_congr _ _ _ fun e he => ?_
  have hq : (64 * q + b) / 64 = q := by omega
  have hm : (64 * q + b) % 64 = b := by omega
  unfold Entry.cell ecell
  rw [hq, hm, h e he]
  simp

theorem column_at (cs : List ConstEntry) (q b : Nat) (_hb : b < 64) (sides : List F)
    (h : ∀ k ∈ cs, k.row = q) : column cs sides (64 * q + b) = sumList (cs.map (kcell sides b)) := by
  unfold column
  refine sumList_map_congr _ _ _ fun k hk => ?_
  unfold kcell
  rw [h k hk]

/-- Side `s` of a row's entries at its bit `b`, wherever the row is placed. -/
def rowSide (wv : Nat) (m : Nat → F) (es : List Entry) (cs : List ConstEntry) (s b : Nat) : F :=
  add (sumTo (fun x => mul (sumList (es.map (ecell (unitSides s) b x))) (m x)) (2 ^ (6 + wv)))
    (sumList (cs.map (kcell (unitSides s) b)))

theorem sideOf_at (wv : Nat) (m : Nat → F) (es : List Entry) (cs : List ConstEntry) (q b : Nat)
    (hb : b < 64) (s : Nat) (he : ∀ e ∈ es, e.row = q) (hk : ∀ k ∈ cs, k.row = q) :
    sideOf wv m es cs s (64 * q + b) = rowSide wv m es cs s b := by
  unfold sideOf rowSide
  rw [column_at cs q b hb _ hk]
  congr 1
  exact sumTo_congr _ fun x _ => by rw [matrix_at es q b x hb _ he]

theorem entries_map (q q' : Nat) (R : Row) :
    R.entries q' = (R.entries q).map fun e => { e with row := q' } := by
  simp [Row.entries, List.map_flatMap, List.map_map, Function.comp_def]

theorem consts_map (q q' : Nat) (R : Row) :
    R.consts q' = (R.consts q).map fun k => { k with row := q' } := by
  simp only [Row.consts, List.map_flatMap]
  congr 1; funext s
  unfold Side.consts
  split <;> rfl

theorem blockEntries_map (B : Block) (k q q' : Nat) (R : Row) :
    B.rowEntries k q' R = (B.rowEntries k q R).map fun e => { e with row := q' } := by
  simp only [Block.rowEntries, List.map_flatMap]
  congr 1; funext s
  congr 1; funext t
  unfold Block.termEntries
  split <;> rfl

theorem blockConsts_map (B : Block) (k q q' : Nat) (R : Row) :
    B.rowConsts k q' R = (B.rowConsts k q R).map fun c => { c with row := q' } := by
  simp only [Block.rowConsts, List.map_flatMap, List.map_append]
  congr 1; funext s
  congr 1
  · unfold Side.consts; split <;> rfl
  · congr 1; funext t
    unfold Block.termConsts
    split <;> rfl

theorem rowSide_map (wv : Nat) (m : Nat → F) (es : List Entry) (cs : List ConstEntry) (q' s b : Nat)
    (hb : b < 64) :
    rowSide wv m (es.map fun e => { e with row := q' }) (cs.map fun k => { k with row := q' }) s b =
      rowSide wv m es cs s b := by
  unfold rowSide
  simp only [List.map_map]
  have hk : (kcell (unitSides s) b ∘ fun k : ConstEntry => { k with row := q' }) = kcell (unitSides (F := F) s) b :=
    funext fun k => kcell_row _ b hb k q'
  rw [hk]
  rfl

/-- **A flat row's side at its bit is the row's, wherever it is placed.** -/
theorem flat_side (wv : Nat) (m : Nat → F) (R : Row) (q b : Nat) (hb : b < 64) (s : Nat) :
    sideOf wv m (R.entries q) (R.consts q) s (64 * q + b) = rowSide wv m (R.entries 0) (R.consts 0) s b := by
  rw [sideOf_at wv m _ _ q b hb s (row_entries_row q R) (row_consts_row q R), entries_map 0 q,
    consts_map 0 q, rowSide_map _ _ _ _ _ _ _ hb]

/-- **A block row's side at its bit is the row's, wherever it is placed.** -/
theorem block_side (wv : Nat) (m : Nat → F) (B : Block) (k : Nat) (R : Row) (q b : Nat) (hb : b < 64)
    (s : Nat) :
    sideOf wv m (B.rowEntries k q R) (B.rowConsts k q R) s (64 * q + b) =
      rowSide wv m (B.rowEntries k 0 R) (B.rowConsts k 0 R) s b := by
  rw [sideOf_at wv m _ _ q b hb s (block_entries_row B k q R) (block_consts_row B k q R),
    blockEntries_map B k 0 q, blockConsts_map B k 0 q, rowSide_map _ _ _ _ _ _ _ hb]

/-- **A zero side reads zero.** -/
theorem rowSide_zero (wv : Nat) (m : Nat → F) (R : Row) (s : Nat) (hs : s < 2)
    (hz : Side.isZero (R.side s) = true) (b : Nat) :
    rowSide wv m (R.entries 0) (R.consts 0) s b = zero := by
  simp only [Side.isZero, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hz
  have hw : ∀ s', s' < 3 → s' ≠ s → sideW (unitSides s) s' = (zero : F) := by
    intro s' hs' hne
    unfold sideW unitSides
    rw [List.getD_eq_getElem?_getD]
    simp [List.getElem?_map, List.getElem?_range hs', hne]
  unfold rowSide
  have he : ∀ x, sumList ((R.entries 0).map (ecell (unitSides s) b x)) = (zero : F) := by
    intro x
    refine sumList_zero _ _ fun e he => ?_
    simp only [Row.entries, List.mem_flatMap, List.mem_map, List.mem_range] at he
    obtain ⟨s', hs', t, ht, rfl⟩ := he
    by_cases hss : s' = s
    · subst hss; rw [hz.2] at ht; cases ht
    · unfold ecell; dsimp only; rw [hw s' hs' hss, ite_self]
  have hk : sumList ((R.consts 0).map (kcell (unitSides s) b)) = (zero : F) := by
    refine sumList_zero _ _ fun c hc => ?_
    simp only [Row.consts, List.mem_flatMap, List.mem_range] at hc
    obtain ⟨s', hs', hc⟩ := hc
    by_cases hss : s' = s
    · subst hss; unfold Side.consts at hc; rw [ite_eq_left hz.1] at hc; cases hc
    · unfold Side.consts at hc
      split at hc
      · cases hc
      · rw [List.mem_singleton] at hc; subst hc
        unfold kcell ConstEntry.cell; dsimp only; rw [hw s' hs' hss, ite_self]
  rw [hk, add_zero]
  exact sumTo_eq_zero _ fun x _ => by rw [he x, zero_mul]

/-- **A side other than the one kept reads zero in the linear row; the kept side `C` reads as in
the row.** -/
theorem rowSide_linC (wv : Nat) (m : Nat → F) (R : Row) (b : Nat) :
    rowSide wv m ((⟨{}, {}, R.c⟩ : Row).entries 0) ((⟨{}, {}, R.c⟩ : Row).consts 0) 2 b =
      rowSide wv m (R.entries 0) (R.consts 0) 2 b := by
  have hw : ∀ s', s' < 2 → sideW (unitSides 2) s' = (zero : F) := by
    intro s' hs'
    unfold sideW unitSides
    rw [List.getD_eq_getElem?_getD]
    have : s' ≠ 2 := by omega
    simp [List.getElem?_map, List.getElem?_range (by omega : s' < 3), this]
  -- side `2` alone carries weight: both rows' side-`2` entries are `R.c`'s
  have hsplit : ∀ (R' : Row) (x : Nat), sumList ((R'.entries 0).map (ecell (unitSides (F := F) 2) b x)) =
      sumList ((R'.c.terms.map fun t => (⟨0, 2, t.1, t.2⟩ : Entry)).map (ecell (unitSides (F := F) 2) b x)) := by
    intro R' x
    simp only [Row.entries, Row.side, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, sumList_append]
    rw [sumList_zero (R'.a.terms.map _) _ (fun e he => ?_), sumList_zero (R'.b.terms.map _) _ (fun e he => ?_),
      zero_add, zero_add]
    · simp only [List.mem_map] at he; obtain ⟨t, -, rfl⟩ := he
      unfold ecell; dsimp only; simp only [hw 1 (by decide), ite_self]
    · simp only [List.mem_map] at he; obtain ⟨t, -, rfl⟩ := he
      unfold ecell; dsimp only; simp only [hw 0 (by decide), ite_self]
  have hsplitK : ∀ (R' : Row), sumList ((R'.consts 0).map (kcell (unitSides (F := F) 2) b)) =
      sumList ((R'.c.consts 0 2).map (kcell (unitSides (F := F) 2) b)) := by
    intro R'
    simp only [Row.consts, Row.side, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_append, sumList_append]
    rw [sumList_zero (R'.a.consts 0 0) _ (fun c hc => ?_),
      sumList_zero (R'.b.consts 0 1) _ (fun c hc => ?_), zero_add, zero_add]
    · unfold Side.consts at hc; split at hc
      · cases hc
      · rw [List.mem_singleton] at hc; subst hc; unfold kcell ConstEntry.cell; dsimp only; simp only [hw 1 (by decide), ite_self]
    · unfold Side.consts at hc; split at hc
      · cases hc
      · rw [List.mem_singleton] at hc; subst hc; unfold kcell ConstEntry.cell; dsimp only; simp only [hw 0 (by decide), ite_self]
  unfold rowSide
  rw [hsplitK, hsplitK]
  congr 1
  exact sumTo_congr _ fun x _ => by rw [hsplit, hsplit R]

end values

/-! ## The split loses no false row -/

section split

variable {F : Type} [LawfulField F]

theorem gate_cell (W : WordSys) (m : Nat → F) (c : Nat × List Entry × List ConstEntry) (hc : c ∈ W.cells)
    (b : Nat) (hb : b < 64) :
    gateAt W m (64 * c.1 + b) = add (mul (sideOf W.wordVars m c.2.1 c.2.2 0 (64 * c.1 + b))
      (sideOf W.wordVars m c.2.1 c.2.2 1 (64 * c.1 + b))) (sideOf W.wordVars m c.2.1 c.2.2 2 (64 * c.1 + b)) := by
  unfold gateAt
  rw [sideVal_cell W m c hc b hb 0, sideVal_cell W m c hc b hb 1, sideVal_cell W m c hc b hb 2]

/-- **The split loses no false row**: a false active row of `S` is a false active row of its
product part or a row of its linear part with a nonzero side (`C`). The hypothesis is the one
`WordRowsCRunSound.receive_sound` takes of the whole system; the conclusion is its hypothesis for
the two parts `WordRowsC.receive` reads. -/
theorem split_false (S : WordSys) (m : Nat → F)
    (hfalse : ∃ p ∈ S.rows, ∃ b, b < 64 ∧ gateAt S m (64 * p + b) ≠ zero) :
    (∃ p ∈ S.splitLin.1.rows, ∃ b, b < 64 ∧ gateAt S.splitLin.1 m (64 * p + b) ≠ zero) ∨
      ∃ p ∈ S.splitLin.2.rows, ∃ b, b < 64 ∧ sideVal S.splitLin.2 m 2 (64 * p + b) ≠ zero := by
  obtain ⟨p, hp, b, hb, hg⟩ := hfalse
  rw [← cells_rows] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  rw [gate_cell S m c hc b hb] at hg
  have hwvP : S.splitLin.1.wordVars = S.wordVars := rfl
  have hwvL : S.splitLin.2.wordVars = S.wordVars := rfl
  rcases cells_cases S c hc with ⟨R, hR, hcR⟩ | ⟨bi, B, k, t, hB, hk, ht, hcB⟩
  · rw [hcR] at hg
    simp only at hg
    rw [flat_side _ _ _ _ _ hb, flat_side _ _ _ _ _ hb, flat_side _ _ _ _ _ hb] at hg
    by_cases hlin : R.linear = true
    · -- a linear row: its gate is its `C` side
      right
      have hRL : (⟨{}, {}, R.c⟩ : Row) ∈ S.splitLin.2.flat :=
        List.mem_map.2 ⟨R, List.mem_filter.2 ⟨hR, hlin⟩, rfl⟩
      obtain ⟨q, hq⟩ := flat_cell _ _ hRL
      refine ⟨q, ?_, b, hb, ?_⟩
      · rw [← cells_rows]; exact List.mem_map.2 ⟨_, hq, rfl⟩
      · rw [sideVal_cell _ m _ hq b hb 2]
        simp only
        rw [flat_side _ _ _ _ _ hb, hwvL, rowSide_linC]
        intro h0
        apply hg
        have hz : rowSide S.wordVars m (R.entries 0) (R.consts 0) 0 b = zero ∨
            rowSide S.wordVars m (R.entries 0) (R.consts 0) 1 b = zero := by
          simp only [Row.linear, Bool.or_eq_true] at hlin
          rcases hlin with h | h
          · exact Or.inl (rowSide_zero _ m R 0 (by decide) h b)
          · exact Or.inr (rowSide_zero _ m R 1 (by decide) h b)
        rcases hz with h | h
        · rw [h, zero_mul, zero_add, h0]
        · rw [h, mul_zero, zero_add, h0]
    · -- a product row stays a flat row of the product part
      left
      have hRP : R ∈ S.splitLin.1.flat := List.mem_filter.2 ⟨hR, by simpa using hlin⟩
      obtain ⟨q, hq⟩ := flat_cell _ _ hRP
      refine ⟨q, ?_, b, hb, ?_⟩
      · rw [← cells_rows]; exact List.mem_map.2 ⟨_, hq, rfl⟩
      · rw [gate_cell _ m _ hq b hb]
        simp only
        rw [flat_side _ _ _ _ _ hb, flat_side _ _ _ _ _ hb, flat_side _ _ _ _ _ hb, hwvP]
        exact hg
  · -- a block row: the product part has the same blocks
    left
    rw [hcB] at hg
    simp only at hg
    rw [block_side _ _ _ _ _ _ _ hb, block_side _ _ _ _ _ _ _ hb, block_side _ _ _ _ _ _ _ hb] at hg
    obtain ⟨q, hq⟩ := block_cell S.splitLin.1 bi B hB k t hk ht
    refine ⟨q, ?_, b, hb, ?_⟩
    · rw [← cells_rows]; exact List.mem_map.2 ⟨_, hq, rfl⟩
    · rw [gate_cell _ m _ hq b hb]
      simp only
      rw [block_side _ _ _ _ _ _ _ hb, block_side _ _ _ _ _ _ _ hb, block_side _ _ _ _ _ _ _ hb, hwvP]
      exact hg

/-- `split_false` in the form `receive_sound_lanes` takes: a lane with a false active row of `S`
has a false active product row or a linear row with a nonzero side, at a bit-row of the linear
part's row space. -/
theorem split_false_lanes (S : WordSys) (m : Nat → F) (K lv : Nat)
    (hfalse : ∃ l, l < 2 ^ lv ∧ ∃ p ∈ S.rows, ∃ b, b < 64 ∧ gateAt S (lane m K l) (64 * p + b) ≠ zero) :
    (∃ l, l < 2 ^ lv ∧ ∃ p ∈ S.splitLin.1.rows, ∃ b, b < 64 ∧
        gateAt S.splitLin.1 (lane m K l) (64 * p + b) ≠ zero) ∨
      ∃ l, l < 2 ^ lv ∧ ∃ y, y < 2 ^ (6 + S.splitLin.2.rowVars) ∧ ∃ s, s < 3 ∧
        sideVal S.splitLin.2 (lane m K l) s y ≠ zero := by
  obtain ⟨l, hl, hf⟩ := hfalse
  rcases split_false S (lane m K l) hf with h | ⟨p, hp, b, hb, h⟩
  · exact Or.inl ⟨l, hl, h⟩
  · have hpl := rows_lt _ p hp
    refine Or.inr ⟨l, hl, 64 * p + b, ?_, 2, by decide, h⟩
    rw [Nat.pow_add]
    omega

end split

#assert_std_axioms getD_lt itemRows_flatMap cells_flatMap cells_entries cells_consts cells_rows cells_row cells_cases
  mem_layoutFrom mem_placed flat_cell block_cell sumList_zero flatMap_at sideVal_cell matrix_at column_at
  kcell_row sideOf_at entries_map consts_map blockEntries_map blockConsts_map rowSide_map flat_side block_side
  rowSide_zero rowSide_linC gate_cell split_false split_false_lanes

end Dsig.Verifier.WordRowsSplit
