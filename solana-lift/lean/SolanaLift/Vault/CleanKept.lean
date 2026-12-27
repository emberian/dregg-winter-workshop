-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.AccountScanCalls
import SolanaLift.Vault.CleanLife
import SolanaLift.Vault.CleanRoots

/-!
# Which instruction moves a vault's cursor

`clean_vault_state_root_changes_only_on_settle`: take any account that an instruction of `vault_node.so` was given, in whatever place and however often, and suppose that it is a vault of the
program. Its state root, the number of its batches and the number of inbox entries that were taken are the same after the instruction, unless that is `OP_SETTLE` and the vault is its second account.
`clean_vault_settle_advances`: and that instruction sets all three from the receipt.
-/

namespace SolanaLift.Vault.Clean
open Trjitt Trjitt.Sbpf SolanaLift.Asm Kit AccountScan

set_option autoImplicit false
set_option maxRecDepth 8000

/-- The account whose header is at `a` is a vault of the program whose address is at `pid`: it has that owner, and the length and the name of a vault. -/
structure IsVault (g : GuestMem) (pid a : Nat) : Prop where
  owner : ∀ j, j < 4 → ∃ x, wd g (a + (aOwner + 8 * j)) = some x ∧ wd g (pid + 8 * j) = some x
  len : wd g (a + aLen) = some (.ofNat vaultV3Len)
  name : wd g (a + aData) = some (word "SSQVAULT")

/-- What lies before a word of the input that can be read can be read too. -/
theorem there_before {g : GuestMem} (F : Flat g) {p q : Nat} {y : UInt64} (hy : wd g q = some y) (hq : q < 2 ^ 63) (h1 : input ≤ p) (h2 : p ≤ q) : ∃ x, wd g p = some x := by
  have ci := input_eq
  have := F.stackSize; have := F.inputSize; have := F.heapSize; have := F.roSize
  have r := (load_some F hy).1 7 (by decide)
  rw [ofNat_add] at r
  refine ⟨_, load_word F fun k hk => ?_⟩
  simp only [size] at hk
  rw [ofNat_add]
  simp only [memOf, inStack, inInput, inHeap, inRo] at r ⊢
  rw [lit_toNat (by omega)] at r ⊢
  omega

/-- Places in a vault's account: the four words of the state root, how many batches were settled, how many inbox entries were taken. -/
def cursorAt : List Nat := (List.range 4).map (fun j => aData + v3StateRoot + 8 * j) ++ [aData + v3BatchSeq, aData + v3ConsumedSeq]

namespace Watch

/-- The vault is one of `c` accounts, and the text names it by its place `self`, or not at all. -/
def vault (c : Nat) (self : Option Nat) (no : List Nat) (amt : HV) (held : List (Test × Bool) := []) (fresh : List (Nat × Nat) := []) (cursor : Bool := true) : Asked where
  c := c
  self := self
  ours := true
  known := [(aLen, .ofNat vaultV3Len), (aData, word "SSQVAULT")]
  fixed := (aOwner, some 32) :: (aLen, some 16) :: if cursor then [(aData + v3StateRoot, some 32), (aData + v3BatchSeq, some 8), (aData + v3ConsumedSeq, some 8)] else []
  amt := amt
  no := no
  held := held
  fresh := fresh

/-- A word that no amount is read from. -/
def none_ : HV := .ix 1

variable {S : Runtime} {g₀ g m : GuestMem} {c D l i : Nat} {A L : Nat → Nat}

/-- The run and the vault as the scan has them. -/
def ctx (S : Runtime) (g : GuestMem) (c : Nat) (A L : Nat → Nat) (D l i : Nat) (n : UInt64) : Ctx := ⟨S, g, c, A, L, D, l, i, n, g, True⟩

theorem fits (B : Began g₀ g c A L D l) (hi : i < c) (v : IsVault g (D + l) (A i)) {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {cur : Bool} {n : UInt64}
    (hs : ∀ k, self = some k → k < c ∧ A k = A i) (hn : ∀ j ∈ no, j < c → A j ≠ A i) (hh : ∀ x ∈ held, x.1.val g = some x.2) (ha : ∀ x, amt.ok (ctx S g c A L D l i n) g x → x = n)
    (sd : (vault c self no amt held fresh cur).sound = true) : Fits (vault c self no amt held fresh cur) (ctx S g c A L D l i n) where
  flat := B.flat
  walk := B.walked
  count := rfl
  here := hi
  self := fun k q => ⟨trivial, hs k q⟩
  no := fun _ => hn
  ours := fun _ j hj => by obtain ⟨x, h1, h2⟩ := v.owner j hj; exact h1.trans h2.symm
  alien := fun h => by cases h
  known := fun x hx => by
    simp only [vault, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact v.len
    · exact v.name
  held := hh
  amt := ha
  sound := sd

/-- An amount that is whatever the word at a place of the instruction is. -/
theorem ix_amt {o : Nat} : ∀ x, (HV.ix o).ok (ctx S g c A L D l i ((wd g (D + o)).getD 0)) g x → x = (wd g (D + o)).getD 0 := fun x h => by
  rw [show wd g (D + o) = some x from h]; rfl
theorem old_amt {j o : Nat} : ∀ x, (HV.old j o).ok (ctx S g c A L D l i ((wd g (A j + o)).getD 0)) g x → x = (wd g (A j + o)).getD 0 := fun x h => by
  rw [show wd g (A j + o) = some x from h]; rfl

/-- **A handler, from the scan of its text**, for a vault among its accounts. -/
theorem ran (H : Calls S) (B : Began g₀ g c A L D l) (hi : i < c) (v : IsVault g (D + l) (A i)) {body : Stm} {n d : Nat} (r : body.eval S statements (n + 1) d g = .ok m) {self : Option Nat} {no : List Nat} {amt : HV}
    {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {cur : Bool} {ok : AccountScan.St → Bool} (h : ends (vault c self no amt held fresh cur) statements body ok = true) {N : UInt64}
    (hs : ∀ k, self = some k → k < c ∧ A k = A i) (hn : ∀ j ∈ no, j < c → A j ≠ A i) (hh : ∀ x ∈ held, x.1.val g = some x.2) (ha : ∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) :
    ∃ s, ok s = true ∧ Inv (vault c self no amt held fresh cur) (ctx S g c A L D l i N) s m :=
  ends_ok (Γ := ctx S g c A L D l i N) H (fun h => by cases h) h (fits B hi v hs hn hh ha) r

/-- What the scan watches of the cursor is what it was. -/
theorem cursor_kept {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)} {fresh : List (Nat × Nat)} {N : UInt64} {s : AccountScan.St}
    (F : Fits (vault c self no amt held fresh true) (ctx S g c A L D l i N)) (I : Inv (vault c self no amt held fresh true) (ctx S g c A L D l i N) s m) : ∀ o ∈ cursorAt, wd m (A i + o) = wd g (A i + o) := fun o ho => by
  have k : ∀ {a : Nat}, (((vault c self no amt held fresh true).fixed.any fun (o', n') => Nat.ble o' a && match n' with | some k => Nat.ble (a + 8) (o' + k) | none => true) = true) → a + 8 ≤ least_ → wd m (A i + a) = wd g (A i + a) := fun h1 h2 =>
    has_ok F I.core trivial h1 (Nat.le_refl _) (Nat.le_refl _) h2
  simp only [cursorAt, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl <;> exact k (by rfl) (by decide)

/-- Every surviving eight-byte write must miss all cursor words or refer
to an account proved distinct from the watched vault. The fixed byte ranges
are checked throughout the scan, including for writes absent at the end. -/
def cursorClear (s : AccountScan.St) : Bool :=
  s.puts.all fun (j, o, _) => s.no.contains j ||
    cursorAt.all fun a => decide (o + 8 ≤ a ∨ a + 8 ≤ o)

#tooth cursor_alias_refused : ∀ {s : AccountScan.St} {j o a : Nat} {x : HV},
    (j, o, x) ∈ s.puts → a ∈ cursorAt → o < a + 8 → a < o + 8 →
    j ∉ s.no → cursorClear s = false := by
  intro s j o a x put watched left right alias
  apply Bool.eq_false_iff.mpr
  intro ok
  have test : (s.no.contains j || cursorAt.all fun a => decide (o + 8 ≤ a ∨ a + 8 ≤ o)) = true :=
    List.all_eq_true.mp ok _ put
  rw [Bool.or_eq_true] at test
  rcases test with apart | miss
  · exact alias (List.contains_iff_mem.mp apart)
  · have sep : decide (o + 8 ≤ a ∨ a + 8 ≤ o) = true := List.all_eq_true.mp miss a watched
    rw [decide_eq_true_eq] at sep
    omega

/-- Concrete readback and separation of every retained write, including
unaligned writes and duplicate account positions. -/
theorem cursor_result {self : Option Nat} {no : List Nat} {amt : HV} {held : List (Test × Bool)}
    {fresh : List (Nat × Nat)} {N : UInt64} {s : AccountScan.St}
    (F : Fits (vault c self no amt held fresh true) (ctx S g c A L D l i N))
    (I : Inv (vault c self no amt held fresh true) (ctx S g c A L D l i N) s m)
    (ok : cursorClear s = true) :
    ∀ a ∈ cursorAt, wd m (A i + a) = wd g (A i + a) ∧
      ∀ j o x, (j, o, x) ∈ s.puts → o < a + 8 → a < o + 8 → A j ≠ A i := by
  intro a watched
  refine ⟨cursor_kept F I a watched, ?_⟩
  intro j o x put left right
  by_cases apart : j ∈ s.no
  · exact I.core.no trivial j apart (I.core.puts j o x put).1
  · rw [cursor_alias_refused put watched left right apart] at ok
    contradiction

/-- Exercise a real store through the scan. An unaligned write reaching
only the last byte of the batch number must also fail. The adjacent
word and the same offset on a distinct account are positive controls.
Removing the fixed cursor ranges lets the store through the scanner but
the final write check still refuses it. -/
#tooth cursor_store_refused :
    let writeAt := fun o => Stm.st .b8 (acct 1) (aData + o) (.lit 0)
    let watched := vault 3 (some 1) [] none_
    let relaxed := vault 3 (some 1) [] none_ [] [] false
    ends watched statements (writeAt v3BatchSeq) cursorClear = false ∧
    ends watched statements (writeAt (v3BatchSeq + 7)) cursorClear = false ∧
    ends watched statements (writeAt v3InboxSeq) cursorClear = true ∧
    ends (vault 3 none [1] none_) statements (writeAt v3BatchSeq) cursorClear = true ∧
    (AccountScan.scan relaxed (writeAt v3BatchSeq) (AccountScan.begins relaxed)).isSome = true ∧
    ends relaxed statements (writeAt v3BatchSeq) cursorClear = false := by decide +kernel

theorem init_scan : ends (vault 3 none [] none_) statements Clean.initVault cursorClear = true := by decide +kernel
theorem enqueue_scan : ([4, 8].all fun c => ends (vault c none [1] none_) statements Clean.enqueue cursorClear && ends (vault c (some 1) [] (.ix 33)) statements Clean.enqueue cursorClear) = true := by decide +kernel
theorem settle_scan : ends (vault 7 none [1] none_) statements Clean.settle cursorClear = true := by decide +kernel
theorem claim_scan : ([4, 5, 8].all fun c => ends (vault c none [0] none_) statements Clean.claimExit cursorClear && ends (vault c (some 0) [] (.ix cxAmount)) statements Clean.claimExit cursorClear) = true := by decide +kernel
theorem close_scan : ends (vault 4 none [] none_) statements Clean.closeConsumedInbox cursorClear = true := by decide +kernel
theorem reclaim_scan : ([3, 7].all fun c => ends (vault c none [0] none_) statements Clean.reclaimUnconsumedInbox cursorClear &&
    ends (vault c (some 0) [] (.old 1 (aData + inAmount)) [] [(1, aData + inAmount)]) statements Clean.reclaimUnconsumedInbox cursorClear) = true := by decide +kernel
theorem escape_scan : ([6, 10].all fun c => ends (vault c none [1] none_) statements Clean.escapeFrozen cursorClear &&
    ends (vault c (some 1) [] (.old 2 (aData + 304)) [] [(2, aData + 304)]) statements Clean.escapeFrozen cursorClear) = true := by decide +kernel

end Watch

open Watch in
/-- **Only a settlement changes the cursor of a vault, and only of the vault that it names.** For every place `i` in the accounts of an instruction, repeated accounts included: when a vault of the program is there,
its state root, its batch number and its consumed cursor are what they were, or the instruction is `OP_SETTLE` and the vault is its second account. -/
theorem clean_vault_state_root_changes_only_on_settle {S : Runtime} {g₀ g m : GuestMem} {op c D l i : Nat} {A L : Nat → Nat} (H : Calls S) (B : Began g₀ g c A L D l) (r : Dispatched S g m op) (hi : i < c)
    (v : IsVault g (D + l) (A i)) : (op = opSettle ∧ A i = A 1) ∨ ∀ o ∈ cursorAt, wd m (A i + o) = wd g (A i + o) := by
  have hc := r.counts B
  -- The place that the text names is another account, or is this one.
  have go : ∀ {body : Stm} {n : Nat}, body.eval S statements (n + 1) 1 g = .ok m → ∀ {self : Option Nat} {no : List Nat} {amt : HV} {fresh : List (Nat × Nat)} {N : UInt64},
      ends (vault c self no amt [] fresh) statements body cursorClear = true → (∀ k, self = some k → k < c ∧ A k = A i) → (∀ j ∈ no, j < c → A j ≠ A i) → (∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) →
      ∀ o ∈ cursorAt, wd m (A i + o) = wd g (A i + o) := fun r _ _ _ _ _ h hs hn ha => by
    obtain ⟨s, ok, I⟩ := ran H B hi v r h hs hn (fun _ h => by cases h) ha
    intro o ho
    refine (cursor_result ?_ I ok o ho).1
    exact fits B hi v hs hn (fun _ h => by cases h) ha (by unfold ends at h; exact (Bool.and_eq_true_iff.1 h).1)
  have two : ∀ {body : Stm} {n k : Nat}, body.eval S statements (n + 1) 1 g = .ok m → k < c → ∀ {amt : HV} {fresh : List (Nat × Nat)} {N : UInt64},
      (ends (vault c none [k] none_) statements body cursorClear && ends (vault c (some k) [] amt [] fresh) statements body cursorClear) = true → (∀ x, amt.ok (ctx S g c A L D l i N) g x → x = N) →
      ∀ o ∈ cursorAt, wd m (A i + o) = wd g (A i + o) := fun {body n k} r hk amt fresh N h ha => by
    rw [Bool.and_eq_true] at h
    by_cases e : A k = A i
    · exact go r h.2 (fun _ q => by cases q; exact ⟨hk, e⟩) (fun _ h => by cases h) ha
    · exact go r h.1 (fun _ q => by cases q) (fun j hj _ => by cases List.mem_singleton.1 hj; exact e) ix_amt
  cases r with
  | initVault r =>
    cases List.mem_singleton.1 hc
    exact .inr (go r init_scan (fun _ q => by cases q) (fun _ h => by cases h) ix_amt)
  | enqueue r =>
    refine .inr (two r (by simp only [accountCounts, opEnqueue, List.mem_cons, List.not_mem_nil, or_false] at hc; omega) (List.all_eq_true.mp enqueue_scan c hc) ix_amt)
  | settle r =>
    cases List.mem_singleton.1 hc
    by_cases e : A 1 = A i
    · exact .inl ⟨rfl, e.symm⟩
    · exact .inr (go r settle_scan (fun _ q => by cases q) (fun j hj _ => by cases List.mem_singleton.1 hj; exact e) ix_amt)
  | claimExit r => exact .inr (two r (by omega) (List.all_eq_true.mp claim_scan c hc) ix_amt)
  | closeConsumedInbox r =>
    cases List.mem_singleton.1 hc
    exact .inr (go r close_scan (fun _ q => by cases q) (fun _ h => by cases h) ix_amt)
  | reclaimUnconsumedInbox r => exact .inr (two r (by omega) (List.all_eq_true.mp reclaim_scan c hc) old_amt)
  | escapeFrozen r => exact .inr (two r (by simp only [accountCounts, opEscapeFrozen, List.mem_cons, List.not_mem_nil, or_false] at hc; omega) (List.all_eq_true.mp escape_scan c hc) old_amt)

/-! ## What a settlement sets them to -/

/-- The words of the receipt and of the vault that a settlement's cursor comes from. -/
def Watch.read : List (Nat × Nat) :=
  [(1, aData + v3BatchSeq), (1, aData + v3ConsumedSeq), (1, aData + v3InboxSeq), (2, aData + 376), (2, aData + 304)]

open Watch in
def Watch.advanced (s : AccountScan.St) : Bool :=
  let fact (x : JmpCond × HV × HV) : Bool := s.facts.any fun y => decide (x = y)
  s.puts.contains (1, aData + v3BatchSeq, .succ 1 (aData + v3BatchSeq)) && s.puts.contains (1, aData + v3ConsumedSeq, .old 2 (aData + 376)) &&
    fact (.ne, .old 1 (aData + v3BatchSeq), .lit 0xffffffffffffffff) && fact (.le, .old 1 (aData + v3ConsumedSeq), .old 2 (aData + 376)) && fact (.le, .old 2 (aData + 376), .old 1 (aData + v3InboxSeq))

open Watch in
theorem Watch.advance_scan : ends (vault 7 (some 1) [] (.old 2 (aData + 304)) [] read false) statements Clean.settle advanced = true := by decide +kernel

open Watch in
/-- **What a settlement does to the cursor of its vault**: one more batch, without going round; the consumed cursor is the receipt's `consumed_to`, which is no less than it was and no more than the inbox has; and the
state root, which the receipt began from, is the receipt's new one. -/
theorem clean_vault_settle_advances {S : Runtime} {g₀ g m : GuestMem} {c D l : Nat} {A L : Nat → Nat} (H : Calls S) (B : Began g₀ g c A L D l) (r : Dispatched S g m opSettle) (v : IsVault g (D + l) (A 1)) :
    (∃ seq, wd g (A 1 + (aData + v3BatchSeq)) = some seq ∧ wd m (A 1 + (aData + v3BatchSeq)) = some (seq + 1) ∧ seq.toNat + 1 < 2 ^ 64) ∧
    (∃ was to tip, wd g (A 1 + (aData + v3ConsumedSeq)) = some was ∧ wd g (A 2 + (aData + 376)) = some to ∧ wd g (A 1 + (aData + v3InboxSeq)) = some tip ∧
      wd m (A 1 + (aData + v3ConsumedSeq)) = some to ∧ was.toNat ≤ to.toNat ∧ to.toNat ≤ tip.toNat) ∧
    rootWords g (A 2) 168 = rootWords g (A 1) v3StateRoot ∧ rootWords m (A 1) v3StateRoot = rootWords g (A 2) 200 := by
  have hc := r.counts B
  cases List.mem_singleton.1 hc
  cases r with
  | settle r =>
    obtain ⟨s, k, I⟩ := ran H B (i := 1) (by decide) v r advance_scan (fun _ q => by cases q; exact ⟨by decide, rfl⟩) (fun _ h => by cases h) (fun _ h => by cases h) old_amt
    simp only [advanced, Bool.and_eq_true] at k
    obtain ⟨⟨⟨⟨k1, k2⟩, k4⟩, k5⟩, k6⟩ := k
    have roots := (settled_roots H.tidy H.system B r).2
    have C := I.core
    have fact : ∀ {op : JmpCond} {x y : HV}, (s.facts.any fun z => decide ((op, x, y) = z)) = true → ∃ u v, x.ok (ctx S g 7 A L D l 1 _) m u ∧ y.ok (ctx S g 7 A L D l 1 _) m v ∧ evalJcc64 op u v = true := fun h => by
      obtain ⟨z, hz, e⟩ := List.any_eq_true.1 h
      have e := of_decide_eq_true e
      subst e
      exact (C.facts _ _ _ hz).2.2
    refine ⟨?_, ?_, roots.matched, roots.stored⟩
    · obtain ⟨-, -, -, x, hx, y, hy, rfl⟩ := C.puts _ _ _ (List.contains_iff_mem.mp k1)
      obtain ⟨u, w, hu, hw, e⟩ := fact k4
      cases hy.symm.trans hu
      cases hw
      refine ⟨y, hy, hx, ?_⟩
      have ne : y ≠ 0xffffffffffffffff := by simpa [evalJcc64] using e
      have : y.toNat ≠ 0xffffffffffffffff := fun h => ne (UInt64.toNat_inj.mp h)
      have := y.toNat_lt
      omega
    · obtain ⟨-, -, -, x, hx, hy⟩ := C.puts _ _ _ (List.contains_iff_mem.mp k2)
      obtain ⟨u, w, hu, hw, e⟩ := fact k5
      obtain ⟨u', w', hu', hw', e'⟩ := fact k6
      cases hy.symm.trans hw
      cases hy.symm.trans hu'
      exact ⟨u, x, w', hu, hy, hw', hx, by simpa [evalJcc64, UInt64.le_iff_toNat_le] using e, by simpa [evalJcc64, UInt64.le_iff_toNat_le] using e'⟩

#assert_std_axioms Watch.cursor_alias_refused Watch.cursor_result Watch.cursor_store_refused
  clean_vault_state_root_changes_only_on_settle clean_vault_settle_advances

end SolanaLift.Vault.Clean
