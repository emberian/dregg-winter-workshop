-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.OnSolana
import PanZk.Zkvm.SolanaSquaredBook.StepWindOut

/-!
# A batch that is shown, and a table that has the ledger after it

A ledger of two accounts, seven lamports. A batch takes in three more: the second account goes from four lamports to two and has other data, and a third account is made with five. The settler shows
two records, the changed one and the new one, each put into the accounts' tree by its 32 siblings (`shown`).

The first table is loaded from the empty tree by its two records (`before_has`). `after_has` is `Table.Shown.has` of that batch: the table that had the first ledger has the second. Under the second account's key it then has two records, and `last_of_bob` says which one counts. `carols_page` is
the page of the account that the batch made, from the table alone. With the new record missing or changed the same batch is not shown (`carol_is_not_left_out`, `carol_is_not_changed`). The compression function is a finite table, as in `StepWindOut.Example`, so that no asked blocks collide is a check of the table.
-/

namespace PanZk.Zkvm.OnSolana.Example

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Book.StepWindOut.Example (tag bare row junk)

set_option autoImplicit false

def aliceKey : Dg := ⟨0#64, 7#64, 0#64, 0#64⟩
def bobKey : Dg := ⟨1#64, 7#64, 0#64, 0#64⟩
def carolKey : Dg := ⟨2#64, 7#64, 0#64, 0#64⟩

def alice : Key × Account := (wide aliceKey, .svm 3 none (wide (tag 70)))
def bob : Key × Account := (wide bobKey, .svm 4 none (wide (tag 71)))
def bob' : Key × Account := (wide bobKey, .svm 2 none (wide (tag 72)))
def carol : Key × Account := (wide carolKey, .svm 5 none (wide (tag 73)))

def before : L2State := ⟨[alice, bob], [], [(native, 7)], 0, 1, [], 0, 5⟩
def after : L2State := ⟨[alice, bob', carol], [], [(native, 10)], 0, 2, [], 0, 6⟩

/-- The blocks of the leftmost leaf's path from the level `lo` on, over bare siblings. -/
def rise (base lo : Nat) : List ((Dg × Dg) × Dg) := (List.range (32 - lo)).map fun j => ((tag (base + (lo + j)), bare (lo + j)), tag (base + (lo + j) + 1))

/-- The place of the key number `n`: its first digit is `n`. -/
def loc (n : Nat) : Dg := ⟨w64 n, 0#64, 0#64, 3#64⟩

/-- Every block that the two ledgers take, and those between them and before the first, when one record is in and the next is not. -/
def blocks : List ((Dg × Dg) × Dg) :=
  ((Dg.zero, Dg.zero), tag 101) :: rise 100 1 ++
  [((tag 1006, tag 1016), tag 201)] ++ rise 200 1 ++ [((tag 1006, tag 1026), tag 301)] ++ rise 300 1 ++
  [((tag 1006, Dg.zero), tag 601)] ++ rise 600 1 ++ [((tag 1036, Dg.zero), tag 711), ((tag 301, tag 711), tag 402)] ++ rise 400 2 ++
  [((Dg.zero, aliceKey), loc 0), ((Dg.zero, bobKey), loc 1), ((Dg.zero, carolKey), loc 2)] ++
  row 1001 (loc 0) (enc alice.1 alice.2).tail ++ row 1011 (loc 1) (enc bob.1 bob.2).tail ++ row 1021 (loc 1) (enc bob'.1 bob'.2).tail ++ row 1031 (loc 2) (enc carol.1 carol.2).tail ++
  row 500 Dg.zero [tag 232, tag 132, ⟨0#64, 1#64, 0#64, 0#64⟩] ++ row 503 Dg.zero [tag 503, tag 132, ⟨7#64, 5#64, 0#64, 0#64⟩] ++
  row 510 Dg.zero [tag 432, tag 132, ⟨0#64, 2#64, 0#64, 0#64⟩] ++ row 513 Dg.zero [tag 513, tag 132, ⟨10#64, 6#64, 0#64, 0#64⟩]

def comp (x y : Dg) : Dg := match blocks.find? fun e => decide (e.1 = (x, y)) with
  | some e => e.2
  | none => junk
def asked (x y : Dg) : Prop := (blocks.any fun e => decide (e.1 = (x, y))) = true
instance (x y : Dg) : Decidable (asked x y) := inferInstanceAs (Decidable (_ = true))

theorem blocks_once : ∀ e ∈ blocks, ∀ e' ∈ blocks, e.2 = e'.2 → e.1 = e'.1 := by kernel_decide
theorem blocks_ne : ∀ e ∈ blocks, e.2 ≠ Dg.zero := by kernel_decide

theorem comp_mem {x y : Dg} (h : asked x y) : ((x, y), comp x y) ∈ blocks := by
  unfold comp
  cases f : blocks.find? fun e => decide (e.1 = (x, y)) with
  | none =>
    obtain ⟨e, m, k⟩ := List.any_eq_true.mp h
    exact absurd k (List.find?_eq_none.mp f e m)
  | some e =>
    have k : e.1 = (x, y) := by simpa using List.find?_some f
    show ((x, y), e.2) ∈ blocks
    rw [← k]; exact List.mem_of_find?_eq_some f

theorem sound : ¬ Broken comp asked := by
  rintro (⟨a, b, c, d, ha, hc, ne, e⟩ | ⟨a, b, ha, e⟩)
  · exact ne (blocks_once _ (comp_mem ha) _ (comp_mem hc) e)
  · exact blocks_ne _ (comp_mem ha) e

/-! ## The trees -/

/-- The level `i` of a tree of which only the leftmost node is not bare. -/
def left (base i : Nat) : Nat → Dg
  | 0 => tag (base + i)
  | _ + 1 => bare i

theorem levels : ∀ b ∈ [(100, 1), (200, 1), (300, 1), (400, 2), (600, 1)], ∀ i ∈ List.range 32, b.2 ≤ i →
    (comp (tag (b.1 + i)) (bare i) = tag (b.1 + i + 1) ∧ asked (tag (b.1 + i)) (bare i)) ∧ comp (bare i) (bare i) = bare (i + 1) ∧ asked (bare i) (bare i) := by kernel_decide

theorem tower {b : Nat × Nat} (hb : b ∈ [(100, 1), (200, 1), (300, 1), (400, 2), (600, 1)]) : ∀ n i, b.2 ≤ i → i + n = 32 →
    TreeIn comp asked n (left b.1 i) ∧ treeRoot comp n (left b.1 i) = tag (b.1 + 32)
  | 0, i, _, e => ⟨trivial, by obtain rfl : i = 32 := e; rfl⟩
  | n + 1, i, lo, e => by
    have l := levels b hb i (List.mem_range.2 (by omega)) lo
    have eq : up comp (left b.1 i) = left b.1 (i + 1) := by
      funext j
      cases j with
      | zero => exact l.1.1
      | succ j => exact l.2.1
    obtain ⟨t, r⟩ := tower hb n (i + 1) (by omega) (by omega)
    rw [TreeIn, treeRoot, eq]
    refine ⟨⟨fun j _ => ?_, t⟩, r⟩
    cases j with
    | zero => exact l.1.2
    | succ j => exact l.2.2

/-- One level of a tree. -/
theorem lift {n : Nat} {f g : Nat → Dg} (all : ∀ j, comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1))) {r : Dg}
    (t : TreeIn comp asked n g ∧ treeRoot comp n g = r) : TreeIn comp asked (n + 1) f ∧ treeRoot comp (n + 1) f = r := by
  have eq : up comp f = g := funext fun j => (all j).1
  rw [TreeIn, treeRoot, eq]
  exact ⟨⟨fun j _ => (all j).2, t.1⟩, t.2⟩

theorem bare₀ : comp Dg.zero Dg.zero = tag 101 ∧ asked Dg.zero Dg.zero := by kernel_decide
theorem bare₁ : comp (tag 101) (tag 101) = tag 102 ∧ asked (tag 101) (tag 101) := by kernel_decide

/-- The leaves of a tree: the first three, and nothing beyond. -/
def three (a b c : Dg) : Nat → Dg
  | 0 => a
  | 1 => b
  | 2 => c
  | _ + 3 => Dg.zero

theorem tree_none : TreeIn comp asked 32 (three Dg.zero Dg.zero Dg.zero) ∧ treeRoot comp 32 (three Dg.zero Dg.zero Dg.zero) = tag 132 := by
  refine lift (n := 31) (g := left 100 1) (fun j => ?_) (tower (b := (100, 1)) (by decide) 31 1 (by decide) (by decide))
  match j with
  | 0 => exact bare₀
  | 1 => exact bare₀
  | _ + 2 => exact bare₀

theorem tree_first : TreeIn comp asked 32 (three (tag 1006) Dg.zero Dg.zero) ∧ treeRoot comp 32 (three (tag 1006) Dg.zero Dg.zero) = tag 632 := by
  refine lift (n := 31) (g := left 600 1) (fun j => ?_) (tower (b := (600, 1)) (by decide) 31 1 (by decide) (by decide))
  match j with
  | 0 => show comp (tag 1006) Dg.zero = tag 601 ∧ asked (tag 1006) Dg.zero; kernel_decide
  | 1 => exact bare₀
  | _ + 2 => exact bare₀

theorem tree_before : TreeIn comp asked 32 (three (tag 1006) (tag 1016) Dg.zero) ∧ treeRoot comp 32 (three (tag 1006) (tag 1016) Dg.zero) = tag 232 := by
  refine lift (n := 31) (g := left 200 1) (fun j => ?_) (tower (b := (200, 1)) (by decide) 31 1 (by decide) (by decide))
  match j with
  | 0 => show comp (tag 1006) (tag 1016) = tag 201 ∧ asked (tag 1006) (tag 1016); kernel_decide
  | 1 => exact bare₀
  | _ + 2 => exact bare₀

theorem tree_between : TreeIn comp asked 32 (three (tag 1006) (tag 1026) Dg.zero) ∧ treeRoot comp 32 (three (tag 1006) (tag 1026) Dg.zero) = tag 332 := by
  refine lift (n := 31) (g := left 300 1) (fun j => ?_) (tower (b := (300, 1)) (by decide) 31 1 (by decide) (by decide))
  match j with
  | 0 => show comp (tag 1006) (tag 1026) = tag 301 ∧ asked (tag 1006) (tag 1026); kernel_decide
  | 1 => exact bare₀
  | _ + 2 => exact bare₀

theorem tree_after : TreeIn comp asked 32 (three (tag 1006) (tag 1026) (tag 1036)) ∧ treeRoot comp 32 (three (tag 1006) (tag 1026) (tag 1036)) = tag 432 := by
  refine lift (n := 31) (g := fun | 0 => tag 301 | 1 => tag 711 | _ + 2 => tag 101) (fun j => ?_) (lift (n := 30) (g := left 400 2) (fun j => ?_)
    (tower (b := (400, 2)) (by decide) 30 2 (by decide) (by decide)))
  · match j with
    | 0 => show comp (tag 1006) (tag 1026) = tag 301 ∧ asked (tag 1006) (tag 1026); kernel_decide
    | 1 => show comp (tag 1036) Dg.zero = tag 711 ∧ asked (tag 1036) Dg.zero; kernel_decide
    | _ + 2 => exact bare₀
  · match j with
    | 0 => show comp (tag 301) (tag 711) = tag 402 ∧ asked (tag 301) (tag 711); kernel_decide
    | _ + 1 => exact bare₁

/-- Where every key has a first digit of its own, the leaves are the digests of the records. -/
theorem packed {f : Nat → Dg} {k : Nat → Nat} {g : Nat → Dg} {n : Nat} {r : Dg}
    (live : ∀ i, f i ≠ Dg.zero → Val comp asked i (f i) ∧ digit 0 (placeOf comp i) < n ∧ k (digit 0 (placeOf comp i)) = i)
    (low : ∀ j ∈ List.range n, only comp 0 j f (k j) = g j) (high : ∀ j, n ≤ j → g j = Dg.zero) (tree : TreeIn comp asked 32 g ∧ treeRoot comp 32 g = r) :
    WholeIn comp asked f ∧ mapRoot comp f = r ∧ (fun d => cell comp 7 1 (only comp 0 d f)) = g := by
  have atKey {j i} (h : only comp 0 j f i ≠ Dg.zero) : i = k j ∧ j < n := by
    obtain ⟨e, a⟩ := only_ne h
    obtain ⟨_, l, p⟩ := live i a
    rw [e] at l p
    exact ⟨p.symm, l⟩
  have flat : (fun j => cell comp 7 1 (only comp 0 j f)) = g := by
    funext j
    by_cases l : j < n
    · rw [← low j (List.mem_range.2 l)]
      by_cases z : only comp 0 j f (k j) = Dg.zero
      · rw [cell_none (fun i => Classical.byContradiction fun h => h (by rw [(atKey h).1, z])), z]
      · exact cell_sole ⟨z, fun i h => (atKey h).1⟩
    · rw [cell_none (fun i => Classical.byContradiction fun h => l (atKey h).2), high j (by omega)]
  refine ⟨⟨fun i h => (live i h).1, by rw [flat]; exact tree.1, ?_⟩, ?_, flat⟩
  · intro j
    rw [CellIn]
    rintro ⟨i, z, ne, hi, hz⟩
    exact absurd ((atKey hi).1.trans (atKey hz).1.symm) ne
  · unfold mapRoot level; rw [flat]; exact tree.2

theorem no_leaf : WholeIn comp asked (setLeaf comp []) ∧ mapRoot comp (setLeaf comp []) = tag 132 := by
  have p := packed (f := setLeaf comp []) (k := id) (n := 0) (g := three Dg.zero Dg.zero Dg.zero) (fun i h => absurd rfl h) (by simp) (fun j _ => ?_) tree_none
  · exact ⟨p.1, p.2.1⟩
  · match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl

/-- The key whose first digit is `j`. -/
def keyAt (j : Nat) : Nat := slotOf (([aliceKey, bobKey, carolKey][j]?).getD Dg.zero)

theorem records : ∀ e ∈ [alice, bob, bob', carol], ChainIn comp asked Dg.zero (enc e.1 e.2) := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp only [alice, bob, bob', carol, enc, ChainIn] <;> kernel_decide

/-- The accounts' tree of `l` has the leaves `g` and the root `r`. -/
def IsTree (l : Ledger) (g : Nat → Dg) (r : Dg) : Prop :=
  WholeIn comp asked (accLeaf comp l) ∧ mapRoot comp (accLeaf comp l) = r ∧ (fun d => cell comp 7 1 (only comp 0 d (accLeaf comp l))) = g

theorem accounts_tree {l : Ledger} {a b c r : Dg} (mine : ∀ e ∈ l, e ∈ [alice, bob, bob', carol]) (low : ∀ j ∈ List.range 3, only comp 0 j (accLeaf comp l) (keyAt j) = three a b c j)
    (tree : TreeIn comp asked 32 (three a b c) ∧ treeRoot comp 32 (three a b c) = r) :
    IsTree l (three a b c) r := by
  refine packed (k := keyAt) (n := 3) ?_ low (fun j h => ?_) tree
  · have where_ : ∀ e ∈ [alice, bob, bob', carol], digit 0 (placeOf comp (slot e.1)) < 3 ∧ keyAt (digit 0 (placeOf comp (slot e.1))) = slot e.1 := by kernel_decide
    intro i hi
    obtain ⟨e, m, rfl, v⟩ := account_at hi
    rw [v]
    exact ⟨enc_val (records e (mine e m)), where_ e (mine e m)⟩
  · match j, h with
    | _ + 3, _ => rfl

theorem tree₀ : IsTree before.accounts (three (tag 1006) (tag 1016) Dg.zero) (tag 232) := accounts_tree (l := before.accounts) (by simp [before]) (by kernel_decide) tree_before
/-- The ledger's tree when the first record is in it and the second is not. -/
theorem tree₁ : IsTree [alice, bob'] (three (tag 1006) (tag 1026) Dg.zero) (tag 332) := accounts_tree (l := [alice, bob']) (by simp) (by kernel_decide) tree_between
theorem tree₂ : IsTree after.accounts (three (tag 1006) (tag 1026) (tag 1036)) (tag 432) := accounts_tree (l := after.accounts) (by simp [after]) (by kernel_decide) tree_after

/-! ## The two ledgers -/

theorem rooted : rootOf comp before = tag 506 ∧ rootOf comp after = tag 516 := by
  have d : mapRoot comp (setLeaf comp []) = tag 132 := no_leaf.2
  constructor
  · simp only [rootOf, headerRoot, header, commit, nar_wide, tree₀.2.1, show before.done = [] from rfl, show before.registry = [] from rfl, d]
    kernel_decide
  · simp only [rootOf, headerRoot, header, commit, nar_wide, tree₂.2.1, show after.done = [] from rfl, show after.registry = [] from rfl, d]
    kernel_decide

theorem rooted_asked : RootIn comp asked before ∧ RootIn comp asked after := by
  have d : mapRoot comp (setLeaf comp []) = tag 132 := no_leaf.2
  constructor
  · simp only [RootIn, header, commit, nar_wide, tree₀.2.1, show before.done = [] from rfl, show before.registry = [] from rfl, d, ChainIn]
    kernel_decide
  · simp only [RootIn, header, commit, nar_wide, tree₂.2.1, show after.done = [] from rfl, show after.registry = [] from rfl, d, ChainIn]
    kernel_decide

theorem good_of {l : Ledger} (mine : ∀ e ∈ l, e ∈ [alice, bob, bob', carol]) (slots : l.Pairwise fun a b => slot a.1 ≠ slot b.1) : GoodLedger l := by
  refine ⟨fun e m => ?_, fun e m => ?_, slots⟩ <;> have h := mine e m <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl | rfl <;> exact narrow_wide _
  · rcases h with rfl | rfl | rfl | rfl <;> exact .svm _ _ (by decide) (narrow_wide _)

theorem good : Good before ∧ Good after :=
  ⟨⟨good_of (by simp [before]) (by kernel_decide), ⟨nofun, List.Pairwise.nil⟩, ⟨nofun, List.Pairwise.nil⟩, ⟨7, by decide, rfl⟩, by decide, by decide, by decide, by decide⟩,
    ⟨good_of (by simp [after]) (by kernel_decide), ⟨nofun, List.Pairwise.nil⟩, ⟨nofun, List.Pairwise.nil⟩, ⟨10, by decide, rfl⟩, by decide, by decide, by decide, by decide⟩⟩

theorem no_mint {l : Ledger} (mine : ∀ e ∈ l, e ∈ [alice, bob, bob', carol]) : MintsIn comp asked [] l := fun e m n b k d eq => by
  have h := mine e m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> cases eq

theorem within : StateIn comp asked before ∧ StateIn comp asked after :=
  ⟨⟨⟨tree₀.1, fun e m => records e ((by simp [before] : ∀ e ∈ before.accounts, e ∈ [alice, bob, bob', carol]) e m)⟩, ⟨no_leaf.1, nofun⟩, ⟨no_leaf.1, nofun⟩, no_mint (by simp [before])⟩,
    ⟨⟨tree₂.1, fun e m => records e ((by simp [after] : ∀ e ∈ after.accounts, e ∈ [alice, bob, bob', carol]) e m)⟩, ⟨no_leaf.1, nofun⟩, ⟨no_leaf.1, nofun⟩, no_mint (by simp [after])⟩⟩

/-! ## What is shown -/

/-- Two trees that differ at one leaf have one path to it. -/
theorem one_path : ∀ (n : Nat) (f : Nat → Dg) (i : Nat) (w : Dg), i < 2 ^ n → TreeIn comp asked n f → TreeIn comp asked n (set f i w) →
    ∃ sibs : List Dg, sibs.length = n ∧ Path comp asked sibs i (f i) (treeRoot comp n f) ∧ Path comp asked sibs i w (treeRoot comp n (set f i w))
  | 0, f, i, w, hi, _, _ => by
    obtain rfl : i = 0 := by simpa using hi
    exact ⟨[], rfl, ⟨rfl, rfl⟩, rfl, by simp [treeRoot, Book.set]⟩
  | n + 1, f, i, w, hi, ⟨a, t⟩, ⟨a', t'⟩ => by
    have hj : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
    have q := a (i / 2) hj
    have q' := a' (i / 2) hj
    rw [up_set] at t'
    obtain ⟨sibs, len, p, p'⟩ := one_path n (up comp f) (i / 2) _ hj t t'
    by_cases m : i % 2 = 1
    · have e₁ : 2 * (i / 2) = i - 1 := by omega
      have e₂ : i - 1 + 1 = i := by omega
      rw [e₁, e₂] at q q'
      rw [set_self, set_else (show i - 1 ≠ i by omega)] at q'
      refine ⟨f (i - 1) :: sibs, by rw [List.length_cons, len], ?_, ?_⟩ <;> unfold Path <;> rw [ite_eq_left m]
      · refine ⟨q, ?_⟩
        have e : up comp f (i / 2) = comp (f (i - 1)) (f i) := by unfold up; rw [e₁, e₂]
        rw [← e]; exact p
      · refine ⟨q', ?_⟩
        rw [ite_eq_left m] at p'
        rw [treeRoot, up_set, ite_eq_left m]; exact p'
    · have e₁ : 2 * (i / 2) = i := by omega
      rw [e₁] at q q'
      rw [set_self, set_else (show i + 1 ≠ i by omega)] at q'
      refine ⟨f (i + 1) :: sibs, by rw [List.length_cons, len], ?_, ?_⟩ <;> unfold Path <;> rw [ite_eq_right m]
      · refine ⟨q, ?_⟩
        have e : up comp f (i / 2) = comp (f i) (f (i + 1)) := by unfold up; rw [e₁]
        rw [← e]; exact p
      · refine ⟨q', ?_⟩
        rw [ite_eq_right m] at p'
        rw [treeRoot, up_set, ite_eq_right m]; exact p'

/-- A record put at a leaf that no other key shares. -/
theorem put_leaf {i d : Nat} {f : Nat → Dg} {w r r' : Dg} (at_ : digit 0 (placeOf comp i) = d) (hd : d < 2 ^ 32) (t : TreeIn comp asked 32 f ∧ treeRoot comp 32 f = r)
    (t' : TreeIn comp asked 32 (set f d w) ∧ treeRoot comp 32 (set f d w) = r') : Put comp asked i (f d) w r r' := by
  obtain ⟨sibs, len, p, p'⟩ := one_path 32 f d w hd t.1 t'.1
  rw [t.2] at p; rw [t'.2] at p'
  exact ⟨f d, w, sibs, len, by rw [at_]; exact p, by rw [at_]; exact p', .here 1⟩

def written : List (List Dg) := [enc bob'.1 bob'.2, enc carol.1 carol.2]

theorem digests : chain comp (enc bob.1 bob.2) = tag 1016 ∧ chain comp (enc bob'.1 bob'.2) = tag 1026 ∧ chain comp (enc carol.1 carol.2) = tag 1036 := by kernel_decide

theorem puts : Puts comp asked (tag 232) written (tag 432) := by
  have where_ : digit 0 (placeOf comp (slotOf bobKey)) = 1 ∧ digit 0 (placeOf comp (slotOf carolKey)) = 2 := by kernel_decide
  have second : set (three (tag 1006) (tag 1016) Dg.zero) 1 (tag 1026) = three (tag 1006) (tag 1026) Dg.zero := by
    funext j; match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  have third : set (three (tag 1006) (tag 1026) Dg.zero) 2 (tag 1036) = three (tag 1006) (tag 1026) (tag 1036) := by
    funext j; match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  refine .cons bobKey (tag 1016) (by rw [first_of_enc]; exact congrArg some (nar_wide _)) (enc_six _ _) (records _ (by simp)) (.inr ?_) ?_
    (.cons (b := tag 432) carolKey Dg.zero (by rw [first_of_enc]; exact congrArg some (nar_wide _)) (enc_six _ _) (records _ (by simp)) (.inl rfl) ?_ (.nil _)) (b := tag 332)
  · have v := enc_val (records bob (by simp))
    rwa [digests.1, show slot bob.1 = slotOf bobKey from slot_wide _] at v
  · rw [digests.2.1]
    exact put_leaf (f := three (tag 1006) (tag 1016) Dg.zero) where_.1 (by decide) tree_before (by rw [second]; exact tree_between)
  · rw [digests.2.2]
    exact put_leaf (f := three (tag 1006) (tag 1026) Dg.zero) where_.2 (by decide) tree_between (by rw [third]; exact tree_after)

/-- **The batch is shown**: from the root of the one ledger to the root of the other, by the two records. -/
theorem shown : Table.Shown comp asked (tag 506) (tag 516) written (tag 132) (tag 132) ⟨0#64, 2#64, 0#64, 0#64⟩ ⟨10#64, 6#64, 0#64, 0#64⟩ := by
  refine ⟨tag 232, tag 132, tag 132, ⟨0#64, 1#64, 0#64, 0#64⟩, ⟨7#64, 5#64, 0#64, 0#64⟩, tag 432, ?_, ?_, ?_, puts, ?_, ?_, ?_⟩
  all_goals first | (simp only [ChainIn]; kernel_decide) | kernel_decide

/-! ## What the table has -/

/-- The table when the first ledger was settled. -/
def table : Table := ⟨[enc alice.1 alice.2, enc bob.1 bob.2], tag 132, tag 132, ⟨0#64, 1#64, 0#64, 0#64⟩, ⟨7#64, 5#64, 0#64, 0#64⟩⟩

/-- The first table's records, put one after another into the empty tree. -/
theorem loading : Puts comp asked (tag 132) table.records (tag 232) := by
  have where_ : digit 0 (placeOf comp (slotOf aliceKey)) = 0 ∧ digit 0 (placeOf comp (slotOf bobKey)) = 1 := by kernel_decide
  have digest : chain comp (enc alice.1 alice.2) = tag 1006 := by kernel_decide
  have first : set (three Dg.zero Dg.zero Dg.zero) 0 (tag 1006) = three (tag 1006) Dg.zero Dg.zero := by
    funext j; match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  have second : set (three (tag 1006) Dg.zero Dg.zero) 1 (tag 1016) = three (tag 1006) (tag 1016) Dg.zero := by
    funext j; match j with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => rfl
  refine .cons aliceKey Dg.zero (by rw [first_of_enc]; exact congrArg some (nar_wide _)) (enc_six _ _) (records _ (by simp)) (.inl rfl) ?_
    (.cons (b := tag 232) bobKey Dg.zero (by rw [first_of_enc]; exact congrArg some (nar_wide _)) (enc_six _ _) (records _ (by simp)) (.inl rfl) ?_ (.nil _)) (b := tag 632)
  · rw [digest]
    exact put_leaf (f := three Dg.zero Dg.zero Dg.zero) where_.1 (by decide) tree_none (by rw [first]; exact tree_first)
  · rw [digests.1]
    exact put_leaf (f := three (tag 1006) Dg.zero Dg.zero) where_.2 (by decide) tree_first (by rw [second]; exact tree_before)

theorem bare_asked : ∀ i < 32, asked (treeRoot comp i fun _ => Dg.zero) (treeRoot comp i fun _ => Dg.zero) := by
  have at_ : ∀ i ≤ 32, treeRoot comp i (fun _ => Dg.zero) = bare i := by
    have go : ∀ n i, i + n ≤ 32 → treeRoot comp n (fun _ => bare i) = bare (i + n) := by
      intro n
      induction n with
      | zero => intro i _; rfl
      | succ n ih =>
        intro i h
        have one : ∀ i ∈ List.range 32, comp (bare i) (bare i) = bare (i + 1) := by kernel_decide
        have e : up comp (fun _ => bare i) = fun _ => bare (i + 1) := funext fun _ => one i (List.mem_range.2 (by omega))
        rw [treeRoot, e, ih (i + 1) (by omega), show i + 1 + n = i + (n + 1) by omega]
    intro i hi
    have := go i 0 (by omega)
    rwa [Nat.zero_add] at this
  have all : ∀ i ∈ List.range 32, asked (bare i) (bare i) := by kernel_decide
  intro i hi
  rw [at_ i (by omega)]; exact all i (List.mem_range.2 hi)

/-- **The first table is loaded**, by its records alone. -/
theorem before_has : table.Has comp asked before := by
  have puts : Puts comp asked (mapRoot comp fun _ => Dg.zero) table.records (tag 232) := by
    rw [show mapRoot comp (fun _ => Dg.zero) = tag 132 from no_leaf.2]; exact loading
  refine loaded_has sound bare_asked puts ?_ ?_ within.1 rooted_asked.1 ?_
  · simp only [ChainIn]; kernel_decide
  · simp only [ChainIn]; kernel_decide
  · rw [rooted.1]; kernel_decide

def table' : Table := table.wrote written (tag 132) (tag 132) ⟨0#64, 2#64, 0#64, 0#64⟩ ⟨10#64, 6#64, 0#64, 0#64⟩

/-- **The table has the ledger after the batch.** -/
theorem after_has : table'.Has comp asked after :=
  shown.has sound within.1 rooted_asked.1 rooted.1 within.2 rooted_asked.2 rooted.2 before_has

/-- Bob's old record is still among the records, and it is not the one that counts. -/
theorem last_of_bob : enc bob.1 bob.2 ∈ table'.records ∧ lastAt table'.records (slot bob.1) = some (enc bob'.1 bob'.2) ∧ enc bob.1 bob.2 ≠ enc bob'.1 bob'.2 :=
  ⟨by simp [table', Table.wrote, table], after_has.record sound good.2 within.2 (e := bob') (by simp [after]), by kernel_decide⟩

/-- **Without Carol's record the batch is not shown**, whatever is said of the four blocks: a table with Bob's alone would not have her. -/
theorem carol_is_not_left_out (d r c m : Dg) : ¬ Table.Shown comp asked (tag 506) (tag 516) [enc bob'.1 bob'.2] d r c m := fun sh => by
  have h := (sh.has sound within.1 rooted_asked.1 rooted.1 within.2 rooted_asked.2 rooted.2 before_has).record sound good.2 within.2 (e := carol) (by simp [after])
  have none_ : lastAt ([enc alice.1 alice.2, enc bob.1 bob.2] ++ [enc bob'.1 bob'.2]) (slot carol.1) = none := by kernel_decide
  exact absurd (none_.symm.trans h) nofun

/-- **Nor with another record in the place of hers**: here one of six lamports. -/
theorem carol_is_not_changed (d r c m : Dg) : ¬ Table.Shown comp asked (tag 506) (tag 516) [enc bob'.1 bob'.2, enc carol.1 (.svm 6 none (wide (tag 73)))] d r c m := fun sh => by
  have h := (sh.has sound within.1 rooted_asked.1 rooted.1 within.2 rooted_asked.2 rooted.2 before_has).record sound good.2 within.2 (e := carol) (by simp [after])
  have other : lastAt ([enc alice.1 alice.2, enc bob.1 bob.2] ++ [enc bob'.1 bob'.2, enc carol.1 (.svm 6 none (wide (tag 73)))]) (slot carol.1) ≠ some (enc carol.1 carol.2) := by kernel_decide
  exact other h

/-- The vault after the batch: ten lamports came in, in two deposits, and batches took both. -/
def vault : Vault := ⟨[(aliceKey, 7), (aliceKey, 3)], 2, [], tag 516, 9, 20, 7, false, [], [], [], [], 10, []⟩

theorem under : Under comp asked vault after :=
  ⟨good.2, within.2, rooted_asked.2, rooted.2.symm, by unfold Backed; kernel_decide, by kernel_decide⟩

/-- **The account that the batch made has its page from the table**, good under the vault's root. -/
theorem carols_page : ∃ p : Page, p.record = enc carol.1 carol.2 ∧ p.done = table'.done ∧ p.registry = table'.registry ∧ p.counts = table'.counts ∧ p.sums = table'.sums ∧
    p.Shows comp asked vault.root := by
  obtain ⟨p, _, a, b, c, d, e, f⟩ := after_has.page sound under (e := carol) (by simp [after])
  exact ⟨p, a, b, c, d, e, f⟩

#assert_std_axioms sound tree₀ tree₁ tree₂ rooted rooted_asked good within puts shown loading bare_asked before_has after_has last_of_bob carol_is_not_left_out carol_is_not_changed under carols_page

end PanZk.Zkvm.OnSolana.Example
