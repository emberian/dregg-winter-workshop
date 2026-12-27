-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.FrozenVaultItems
import PanZk.Zkvm.SolanaSquaredBook.Sound

/-!
# A frozen vault of which every premise of `FrozenVaultItems` holds

Eighteen lamports came in and one batch settled. Of them a Solana key has three; four wait at the address of an account that nobody made; an account under a book's key has five; and an account of private notes has six, for a cleared order that
nobody settled. Nine more came that no batch took. Then nothing settled any more.

`everybody_leaves`: the Solana key, the key whose account was not made and the book's key are paid one after another, all that each has; the reserve is then the nine that go back and the six of the order. So none of the statements of that
file holds for want of a vault, a ledger, a holder or a pot. The compression function is a finite table, as in `StepWindOut.Example`, so that no asked blocks collide is a check of the table.
-/

namespace PanZk.Zkvm.FrozenVaultItems.Example

open PanZk.Zkvm.SolanaSquared PanZk.Zkvm.SolanaSquared.Book
open PanZk.Zkvm.SolanaSquared.Book.StepWindOut.Example (tag bare row climbs junk level)
open PanZk.Zkvm.ShieldedFrozenExit (lamports)
open PanZk.Zkvm.ShieldedFlowFrozenExit (Waits)

set_option autoImplicit false

def annKey : Dg := ⟨0#64, 7#64, 0#64, 0#64⟩
/-- The address of the account number 0 of the key `tag 70`. -/
def waitsKey : Dg := tag 604
def bookKey : Dg := ⟨2#64, 7#64, 0#64, 0#64⟩
def notesKey : Dg := ⟨3#64, 7#64, 0#64, 0#64⟩
def signerVk : Dg := tag 70
def bookVk : Dg := tag 71
def notesVk : Dg := tag 72

def bookAcc : VkAccount := ⟨wide bookVk, none, wide Dg.zero, [(native, 5)], 1⟩
def notesAcc : VkAccount := ⟨wide notesVk, none, wide (tag 73), [(native, 6)], 1⟩

def ledger : L2State :=
  ⟨[(wide annKey, .svm 3 none (wide emptyData)), (wide waitsKey, .svm 4 none (wide emptyData)), (wide bookKey, .vk bookAcc), (wide notesKey, .vk notesAcc)], [], [(native, 18)], 0, 1, [], 0, 5⟩

def table : List ((Dg × Dg) × Dg) :=
  ((Dg.zero, Dg.zero), tag 101) :: climbs 100 1 ++ [((tag 1006, tag 1016), tag 401), ((tag 1026, tag 1036), tag 402), ((tag 401, tag 402), tag 202)] ++ climbs 200 2 ++
  (List.zip (List.range 4) ledger.accounts).flatMap (fun e =>
    let loc : Dg := ⟨w64 e.1, 0#64, 0#64, 3#64⟩
    ((Dg.zero, nar e.2.1), loc) :: row (1001 + 10 * e.1) loc (enc e.2.1 e.2.2).tail) ++
  row 500 Dg.zero [tag 232, tag 132, ⟨0#64, 1#64, 0#64, 0#64⟩] ++ row 503 Dg.zero [tag 503, tag 132, ⟨18#64, 5#64, 0#64, 0#64⟩] ++
  row 600 Dg.zero [signerVk, Dg.zero, Dg.zero, ⟨tagPlain, 0#64, 0#64, 0#64⟩]

def comp (x y : Dg) : Dg := match table.find? fun e => decide (e.1 = (x, y)) with
  | some e => e.2
  | none => junk
def asked (x y : Dg) : Prop := (table.any fun e => decide (e.1 = (x, y))) = true
instance (x y : Dg) : Decidable (asked x y) := inferInstanceAs (Decidable (_ = true))

theorem table_once : ∀ e ∈ table, ∀ e' ∈ table, e.2 = e'.2 → e.1 = e'.1 := by kernel_decide
theorem table_ne : ∀ e ∈ table, e.2 ≠ Dg.zero ∧ e.2 ≠ junk ∧ e.2 ≠ notesVk ∧ e.2 ≠ tag 74 := by kernel_decide

theorem comp_mem {x y : Dg} (h : asked x y) : ((x, y), comp x y) ∈ table := by
  unfold comp
  cases f : table.find? fun e => decide (e.1 = (x, y)) with
  | none =>
    obtain ⟨e, m, k⟩ := List.any_eq_true.mp h
    exact absurd k (List.find?_eq_none.mp f e m)
  | some e =>
    have k : e.1 = (x, y) := by simpa using List.find?_some f
    show ((x, y), e.2) ∈ table
    rw [← k]; exact List.mem_of_find?_eq_some f

theorem sound : ¬ Broken comp asked := by
  rintro (⟨a, b, c, d, ha, hc, ne, e⟩ | ⟨a, b, ha, e⟩)
  · exact ne (table_once _ (comp_mem ha) _ (comp_mem hc) e)
  · exact (table_ne _ (comp_mem ha)).1 e

/-! The two trees: of the accounts, and one without a leaf. -/

theorem levels : ∀ b ∈ [(100, 1), (200, 2)], ∀ i ∈ List.range 32, b.2 ≤ i →
    (comp (tag (b.1 + i)) (bare i) = tag (b.1 + i + 1) ∧ asked (tag (b.1 + i)) (bare i)) ∧ comp (bare i) (bare i) = bare (i + 1) ∧ asked (bare i) (bare i) := by kernel_decide

theorem tower {b : Nat × Nat} (hb : b ∈ [(100, 1), (200, 2)]) : ∀ n i, b.2 ≤ i → i + n = 32 →
    TreeIn comp asked n (level b.1 i) ∧ treeRoot comp n (level b.1 i) = tag (b.1 + 32)
  | 0, i, _, e => ⟨trivial, by obtain rfl : i = 32 := e; rfl⟩
  | n + 1, i, lo, e => by
    have l := levels b hb i (List.mem_range.2 (by omega)) lo
    have eq : up comp (level b.1 i) = level b.1 (i + 1) := by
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

theorem lift {n k : Nat} {f g : Nat → Dg} (low : ∀ j < k, comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1)))
    (high : ∀ j, k ≤ j → comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1))) {r : Dg}
    (t : TreeIn comp asked n g ∧ treeRoot comp n g = r) : TreeIn comp asked (n + 1) f ∧ treeRoot comp (n + 1) f = r := by
  have all (j : Nat) : comp (f (2 * j)) (f (2 * j + 1)) = g j ∧ asked (f (2 * j)) (f (2 * j + 1)) := if h : j < k then low j h else high j (Nat.le_of_not_lt h)
  have eq : up comp f = g := funext fun j => (all j).1
  rw [TreeIn, treeRoot, eq]
  exact ⟨⟨fun j _ => (all j).2, t.1⟩, t.2⟩

theorem bare₀ : comp Dg.zero Dg.zero = tag 101 ∧ asked Dg.zero Dg.zero := by kernel_decide
theorem bare₁ : comp (tag 101) (tag 101) = tag 102 ∧ asked (tag 101) (tag 101) := by kernel_decide

theorem packed {f : Nat → Dg} {k : Nat → Nat} {g : Nat → Dg} {n : Nat} {r : Dg}
    (live : ∀ i, f i ≠ Dg.zero → Val comp asked i (f i) ∧ digit 0 (placeOf comp i) < n ∧ k (digit 0 (placeOf comp i)) = i)
    (low : ∀ j ∈ List.range n, Book.only comp 0 j f (k j) = g j) (high : ∀ j, n ≤ j → g j = Dg.zero) (tree : TreeIn comp asked 32 g ∧ treeRoot comp 32 g = r) :
    WholeIn comp asked f ∧ mapRoot comp f = r := by
  have atKey {j i} (h : Book.only comp 0 j f i ≠ Dg.zero) : i = k j ∧ j < n := by
    obtain ⟨e, a⟩ := only_ne h
    obtain ⟨_, l, p⟩ := live i a
    rw [e] at l p
    exact ⟨p.symm, l⟩
  have flat : (fun j => cell comp 7 1 (Book.only comp 0 j f)) = g := by
    funext j
    by_cases l : j < n
    · rw [← low j (List.mem_range.2 l)]
      by_cases z : Book.only comp 0 j f (k j) = Dg.zero
      · rw [cell_none (fun i => Classical.byContradiction fun h => h (by rw [(atKey h).1, z])), z]
      · exact cell_sole ⟨z, fun i h => (atKey h).1⟩
    · rw [cell_none (fun i => Classical.byContradiction fun h => l (atKey h).2), high j (by omega)]
  refine ⟨⟨fun i h => (live i h).1, by rw [flat]; exact tree.1, ?_⟩, ?_⟩
  · intro j
    rw [CellIn]
    rintro ⟨i, z, ne, hi, hz⟩
    exact absurd ((atKey hi).1.trans (atKey hz).1.symm) ne
  · unfold mapRoot Book.level; rw [flat]; exact tree.2

theorem no_leaf : WholeIn comp asked (setLeaf comp []) ∧ mapRoot comp (setLeaf comp []) = tag 132 := by
  refine packed (k := id) (n := 0) (g := fun _ => Dg.zero) (fun i h => absurd rfl h) (by simp) (fun _ _ => rfl) ?_
  refine lift (n := 31) (k := 0) (g := level 100 1) (fun j h => absurd h (Nat.not_lt_zero _)) (fun j _ => ?_) (tower (b := (100, 1)) (by decide) 31 1 (by decide) (by decide))
  cases j <;> exact bare₀

def leaves : List Dg := [tag 1006, tag 1016, tag 1026, tag 1036]

theorem records : ∀ e ∈ ledger.accounts, ChainIn comp asked Dg.zero (enc e.1 e.2) := by
  intro e he
  simp only [ledger, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl <;> simp only [enc, ChainIn] <;> kernel_decide

def accountNumber (j : Nat) : Nat := slotOf (([annKey, waitsKey, bookKey, notesKey][j]?).getD Dg.zero)

theorem account_tree : WholeIn comp asked (accLeaf comp ledger.accounts) ∧ mapRoot comp (accLeaf comp ledger.accounts) = tag 232 := by
  refine packed (k := accountNumber) (n := 4) (g := fun j => (leaves[j]?).getD Dg.zero) ?_ (by kernel_decide) ?_ ?_
  · have where_ : ∀ e ∈ ledger.accounts, digit 0 (placeOf comp (slot e.1)) < 4 ∧ accountNumber (digit 0 (placeOf comp (slot e.1))) = slot e.1 := by kernel_decide
    intro i hi
    unfold accLeaf at hi ⊢
    split at hi
    · rename_i x hx
      have m := List.mem_of_find?_eq_some hx
      have e : slot x.1 = i := by simpa using List.find?_some hx
      subst i
      exact ⟨enc_val (records x m), where_ x m⟩
    · exact absurd rfl hi
  · intro j hj; rw [List.getElem?_eq_none (by simpa [leaves] using hj)]; rfl
  have h₀ : ∀ j < 2, comp ((leaves[2 * j]?).getD Dg.zero) ((leaves[2 * j + 1]?).getD Dg.zero) = ([tag 401, tag 402][j]?).getD (tag 101) ∧
      asked ((leaves[2 * j]?).getD Dg.zero) ((leaves[2 * j + 1]?).getD Dg.zero) := by kernel_decide
  have h₁ : comp (tag 401) (tag 402) = tag 202 ∧ asked (tag 401) (tag 402) := by kernel_decide
  have past {l : List Dg} {i : Nat} {z : Dg} (h : l.length ≤ i) : (l[i]?).getD z = z := by rw [List.getElem?_eq_none h]; rfl
  refine lift (n := 31) (k := 2) (g := fun j => ([tag 401, tag 402][j]?).getD (tag 101)) h₀ (fun j h => ?_) ?_
  · rw [past (by simp only [leaves, List.length_cons, List.length_nil]; omega), past (by simp only [leaves, List.length_cons, List.length_nil]; omega), past (by simpa using h)]
    exact bare₀
  refine lift (n := 30) (k := 1) (g := level 200 2) (fun j h => ?_) (fun j h => ?_) (tower (b := (200, 2)) (by decide) 30 2 (by decide) (by decide))
  · obtain rfl : j = 0 := by omega
    exact h₁
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [past (by simp only [List.length_cons, List.length_nil]; omega), past (by simp only [List.length_cons, List.length_nil]; omega)]
    exact bare₁

/-! The ledger. -/

def root : Dg := tag 506

theorem rooted : rootOf comp ledger = root := by
  have d : mapRoot comp (setLeaf comp ledger.done) = tag 132 := no_leaf.2
  have r : mapRoot comp (setLeaf comp ledger.registry) = tag 132 := no_leaf.2
  unfold rootOf headerRoot
  simp only [header, commit, nar_wide, account_tree.2, d, r]
  kernel_decide

theorem rooted_asked : RootIn comp asked ledger := by
  have d : mapRoot comp (setLeaf comp ledger.done) = tag 132 := no_leaf.2
  have r : mapRoot comp (setLeaf comp ledger.registry) = tag 132 := no_leaf.2
  simp only [RootIn, header, commit, nar_wide, account_tree.2, d, r, ChainIn]
  kernel_decide

theorem good : Good ledger := by
  have vk (x cm : Dg) (n : Nat) (h : n < lim) : GoodAcc (.vk ⟨wide x, none, wide cm, [(native, (n : Int))], 1⟩) := .vk _ ⟨narrow_wide x, nofun, narrow_wide cm, by show 1 < 2 ^ 64; decide, .one n h⟩
  refine ⟨⟨?_, ?_, by kernel_decide⟩, ⟨nofun, List.Pairwise.nil⟩, ⟨nofun, List.Pairwise.nil⟩, ⟨18, by decide, rfl⟩, by decide, by decide, by decide, by decide⟩
  · intro e he
    simp only [ledger, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> exact narrow_wide _
  · intro e he
    simp only [ledger, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact .svm 3 _ (by decide) (narrow_wide _)
    · exact .svm 4 _ (by decide) (narrow_wide _)
    · exact vk _ _ 5 (by decide)
    · exact vk _ _ 6 (by decide)

theorem within : StateIn comp asked ledger :=
  ⟨⟨account_tree.1, records⟩, ⟨no_leaf.1, nofun⟩, ⟨no_leaf.1, nofun⟩, fun e he n b m d eq => by
    simp only [ledger, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> cases eq⟩

/-! Who comes. -/

/-- One Ed25519 key, which signs all it is shown, and one book, of whose key every statement has a proof. -/
def reader : Native Nat :=
  { signs := fun _ _ => true, vk := fun | .signer _ => signerVk | _ => tag 88, made := fun | .signer pk => pk == 0#400 | _ => false, runs := fun _ _ => none, satisfied := fun _ _ _ _ => false
    admitted := fun _ _ => false, cell := fun _ => Dg.zero, consentTo := fun _ => 0#400, carries := fun _ => none, ordered := fun _ => none
    stuck := fun _ _ _ _ _ _ => false, proves := fun x _ => decide (x = bookVk) }

def order : PanZk.Pool.FlowKeeperSettle.Order := ⟨false, 6#64, 0#64, 0#64, 0#64, List.replicate 4 1#64, List.replicate 3 1#64, List.replicate 4 2#64, List.replicate 4 3#64, List.replicate 3 4#64⟩
/-- The order was cleared at a tick above its own, so it has back the six that it gave. -/
def waiting : Waits := ⟨order, ⟨1#64, 1#64, 1#64, 0#64, 0#64⟩⟩

def pot : Pot := ⟨notesKey, 6, List.replicate 4 0#64, ShieldedFlowFrozenExit.marketOf (List.replicate 4 9#64) 7#64, ⟨[], [], [], []⟩, [waiting]⟩

theorem last_step {H : Comp} {Q : Asked} : ∀ {l : List Dg} {i : Nat} {v r : Dg}, l ≠ [] → Path H Q l i v r → ∃ a b, Q a b ∧ H a b = r
  | [], _, _, _, ne, _ => absurd rfl ne
  | [s], i, v, r, _, h => by
    unfold Path at h
    split at h
    · exact ⟨s, v, h.1, h.2.2⟩
    · exact ⟨v, s, h.1, h.2.2⟩
  | s :: t :: l, i, v, r, _, h => by
    unfold Path at h
    split at h
    · exact last_step (List.cons_ne_nil _ _) h.2
    · exact last_step (List.cons_ne_nil _ _) h.2

/-! The keys of accounts that hold for others are `tag 74` alone. It is one that nobody opens (`apart`), and no account here is under it, so no share is paid: `crossing-counter-sbf`'s `escape_accounts` pays some, on the programs. -/
local notation "HOLDER" => (fun x : Dg => x = tag 74)

theorem apart : ∀ x, HOLDER x → Unread comp asked reader x := by
  intro x h
  obtain rfl : x = tag 74 := h
  refine ⟨fun q m => ?_, ?_, fun m => by simp only [reader]; decide⟩
  · cases q with
    | signer pk => simp only [reader]; decide
    | _ => exact absurd m (by simp [reader])
  · rintro i m ps path ⟨-, len, -, -, -, -, p⟩
    obtain ⟨a, b, q, e⟩ := last_step (by rintro rfl; exact absurd len (by decide)) p
    exact (table_ne _ (comp_mem q)).2.2.2 e

theorem pot_in (Q' : NotesAsked) (d : Nat) : pot.In comp asked reader HOLDER Q' d ledger where
  there := by
    refine ⟨(wide notesKey, .vk notesAcc), .tail _ (.tail _ (.tail _ (.head _))), nar_wide _, notesAcc, rfl, by kernel_decide, ⟨?_, ?_, ?_⟩, by simp only [notesAcc, nar_wide]; decide⟩
    · intro q m
      cases q with
      | signer pk => simp only [notesAcc, nar_wide, reader]; decide
      | _ => exact absurd m (by simp [reader])
    · rintro i m ps path ⟨-, len, -, -, -, -, p⟩
      obtain ⟨a, b, q, e⟩ := last_step (by rintro rfl; exact absurd len (by decide)) p
      exact (table_ne _ (comp_mem q)).2.2.1 (e.trans (nar_wide _))
    · intro m; simp only [notesAcc, nar_wide, reader]; decide
  good := ⟨nofun, nofun, nofun⟩
  covered := by decide
  market := ShieldedFlowFrozenExit.marketOf_shaped rfl (by decide)
  shaped := by
    intro x m
    obtain rfl := List.mem_singleton.1 m
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  once := by simp [pot]

/-! The vault. -/

/-- Eighteen came in and a batch took them, nine more came, and nothing settled any more. -/
def frozen : Vault7 := ⟨[(annKey, 18), (annKey, 9)], 1, [], root, 27, true, [], [], []⟩

def vaultKey : Dg := tag 90
/-- The Solana key signs, and nobody else. -/
def signs (k : Dg) : Prop := k = annKey
def times (slot : Word) : Prop := slot = 5#64

variable {Q' : NotesAsked} {d : Nat}

theorem reached : Reached7 comp asked reader vaultKey signs times HOLDER (fun _ _ => False) Q' d [pot] id frozen :=
  .then_ (.then_ (.then_ (.then_ (.opened Dg.zero) (.enqueue _ annKey 18 rfl)) (.enqueue _ annKey 9 rfl)) (.settle _ 1 [] root rfl (Nat.zero_le _) (by decide) (Nat.zero_le _))) (.freeze _ rfl)

theorem under {v : Vault7} (h : v.book = { frozen.book with reclaimed := v.reclaimed }) : Under comp asked v.book ledger := by
  rw [h]; exact ⟨good, within, rooted_asked, rooted.symm, by unfold Backed; kernel_decide, by show net ledger.vault native = ((18 : Nat) : Int) - ((0 : Nat) : Int); kernel_decide⟩

noncomputable abbrev cfg := bookCfg comp asked []
theorem bc : BookCfg comp asked cfg := bookCfg_ok sound []

theorem home_asked : ChainIn comp asked Dg.zero (homeOf false signerVk Dg.zero Dg.zero 0#64) := by
  simp only [homeOf, ChainIn]; kernel_decide
theorem home_is : homeAt cfg false signerVk Dg.zero Dg.zero 0#64 = wide waitsKey := by
  unfold homeAt
  rw [bc.home false _ _ _ _ (fun _ => rfl) home_asked]
  exact congrArg wide (by kernel_decide)

def to : Dg := tag 91

/-- **Three owners are paid all that they have, in turn**, and then the reserve is what no batch took and what the order in the pot is owed. -/
theorem everybody_leaves : ∃ v, Reached7 comp asked reader vaultKey signs times HOLDER (fun _ _ => False) Q' d [pot] id v ∧ v.paid.map (·.n) = [5, 4, 3] ∧ v.reserve = 9 + 6 ∧ Under comp asked v.book ledger := by
  have at_ : frozen.root = root := rfl
  have ann : Pays comp asked reader vaultKey signs times HOLDER (fun _ _ => False) Q' d [pot] root (.account annKey) (slotOf annKey) to 3 := by
    have p := a_solana_key_leaves (N := reader) (vault := vaultKey) (onTime := times) (signed := signs) (holds := fun x => x = tag 74) (Says := fun _ _ => False) (Q' := Q') (d := d) (pots := [pot]) sound bc (under (v := frozen) rfl) (k := wide annKey) (l := 3)
      (by rw [bc.empty]; exact .head _) (by decide) (nar_wide _) to
    simpa only [nar_wide, at_] using p
  have waits : Pays comp asked reader vaultKey signs times HOLDER (fun _ _ => False) Q' d [pot] root (.account waitsKey) (slotOf waitsKey) to 4 := by
    have p := all_that_waits_leaves (N := reader) (vault := vaultKey) (onTime := times) (signed := signs) (holds := fun x => x = tag 74) (Says := fun _ _ => False) (Q' := Q') (d := d) (pots := [pot]) (to := to) sound bc (under (v := frozen) rfl) (floored := false) (fun _ => rfl) home_asked (l := 4)
      (by rw [home_is, bc.empty]; exact .tail _ (.head _)) (by decide) (.inl ⟨0#400, rfl, by simp [reader], rfl⟩)
    simpa only [home_is, nar_wide, at_] using p
  have book : Pays comp asked reader vaultKey signs times HOLDER (fun _ _ => False) Q' d [pot] root (.account bookKey) (slotOf bookKey) to 5 := by
    have p := an_account_leaves_by_its_proofs (N := reader) (vault := vaultKey) (onTime := times) (signed := signs) (holds := fun x => x = tag 74) (Says := fun _ _ => False) (Q' := Q') (d := d) (pots := [pot]) (to := to) sound (under (v := frozen) rfl) (k := wide bookKey) (w := bookAcc)
      (.tail _ (.tail _ (.head _))) (n := 5) (by decide) (by decide) (.last _ Dg.zero (-5#64) _ 5#64 5 rfl (by decide) (by simp only [bookAcc, nar_wide, reader]; decide))
    simpa only [nar_wide, at_] using p
  have keys : annKey ≠ waitsKey ∧ annKey ≠ bookKey ∧ waitsKey ≠ bookKey := by decide
  refine ⟨_, .then_ (.then_ (.then_ reached (.escape _ ⟨_, _, _, _⟩ rfl (by simp [frozen]) ann nofun (by decide))) (.escape _ ⟨_, _, _, _⟩ rfl ?_ waits nofun (by decide))) (.escape _ ⟨_, _, _, _⟩ rfl ?_ book nofun (by decide)), rfl, rfl, under rfl⟩
  · simp [frozen, keys.1.symm]
  · simp [frozen, keys.2.1.symm, keys.2.2.symm]

/-- What `frozen_vault_covers_every_item` says of that vault is not empty: six lamports of the notes' account are still there for the order. -/
theorem the_order_is_covered (br : ¬ pot.Broken Q' d) : ∃ v, Reached7 comp asked reader vaultKey signs times HOLDER (fun _ _ => False) Q' d [pot] id v ∧ stays ledger.accounts (places v.paid) + 9 ≤ v.reserve ∧ 6 ≤ stays ledger.accounts (places v.paid) := by
  have hp : ∀ P ∈ [pot], P.In comp asked reader HOLDER Q' d ledger := fun P m => by obtain rfl := List.mem_singleton.1 m; exact pot_in Q' d
  have keys : ([pot].map (·.key)).Nodup := by simp
  rcases frozen_vault_covers_every_item sound reached (under (v := frozen) rfl) hp keys apart with ⟨-, c⟩ | ⟨P, m, b⟩
  · exact ⟨frozen, reached, by have : still (frozen.deposits.drop frozen.inbox) frozen.inbox frozen.reclaimed = 9 := by decide
                               omega, by
      have h : (wide notesKey, Account.vk notesAcc) ∈ ledger.accounts := .tail _ (.tail _ (.tail _ (.head _)))
      have := stays_ge (m := places frozen.paid) h
      have e : lam (Account.vk notesAcc) = 6 := by kernel_decide
      simp only [frozen, places, List.map_nil, out, e] at this ⊢; omega⟩
  · obtain rfl := List.mem_singleton.1 m; exact absurd b br

#assert_std_axioms sound account_tree rooted rooted_asked good within pot_in reached under everybody_leaves the_order_is_covered

end PanZk.Zkvm.FrozenVaultItems.Example
